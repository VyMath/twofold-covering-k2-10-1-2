#!/usr/bin/env python3
"""Independent zero-dependency verifier for K_2(10, 1, 2) <= 212 and gamma_2(Q_9) <= 106.

Uses only the Python 3 standard library. Independently verifies:
  1. All three pairwise Aut(Q_10)-inequivalent simple binary 2-fold radius-1 covering
     codes of cardinality 212 in {0, 1}^10 over all 1,024 binary 10-tuples (both via
     explicit tuple enumeration over itertools.product((0, 1), repeat=10) and via
     bitwise incidence cross-check), plus pairwise Hamming distance distributions and
     translation-symmetry invariants proving mutual Aut(Q_10)-inequivalence.
  2. The projected 106-vertex self-complementary 2-dominating set (MCF code F(9, 1, 2))
     in Q_9 over all 512 binary 9-tuples, its exact 8-orbit (Z_8 x Z_2) closed-form
     generation, and its exact S x {0, 1} reconstruction of witness_212.json.
  3. Exact 1-to-1 witness parity between all four JSON files in witnesses/ and the
     hardcoded BitVec lists in lean/TwofoldCovering10.lean, plus a comment-stripped
     forbidden-token audit of lean/TwofoldCovering10.lean and lean/Solution.lean.
"""

from __future__ import annotations

import argparse
import itertools
import json
import pathlib
import re
import sys
import time
from collections import Counter


ROOT = pathlib.Path(__file__).resolve().parent.parent


def int_to_tuple(val: int, n: int) -> tuple[int, ...]:
    return tuple((val >> i) & 1 for i in range(n))


def tuple_hamming_dist(a: tuple[int, ...], b: tuple[int, ...]) -> int:
    return sum(x != y for x, y in zip(a, b))


def verify_twofold_q10(path: pathlib.Path, expected_size: int = 212) -> dict[str, object]:
    payload = json.loads(path.read_text(encoding="utf-8"))
    words = payload["words"]
    if not isinstance(words, list) or not all(
        isinstance(w, int) and not isinstance(w, bool) for w in words
    ):
        raise AssertionError(f"{path.name}: words must be a list of integers")

    assert payload.get("size") == expected_size, f"{path.name}: declared size mismatch"
    assert len(words) == expected_size, f"{path.name}: length {len(words)} != {expected_size}"
    assert words == sorted(words), f"{path.name}: words not sorted"
    assert len(set(words)) == expected_size, f"{path.name}: duplicate codewords present"
    assert all(0 <= w < 1024 for w in words), f"{path.name}: codeword out of range 0..1023"

    # Method A: Brute-force check over itertools.product((0, 1), repeat=10)
    code_tuples = [int_to_tuple(w, 10) for w in words]
    cov_tuple: dict[int, int] = {}
    for bits in itertools.product((0, 1), repeat=10):
        idx = sum(bit << i for i, bit in enumerate(bits))
        cnt = sum(tuple_hamming_dist(bits, c) <= 1 for c in code_tuples)
        cov_tuple[idx] = cnt

    # Method B: Independent ball-incidence accumulation
    cov_inc = [0] * 1024
    for w in words:
        cov_inc[w] += 1
        for b in range(10):
            cov_inc[w ^ (1 << b)] += 1

    for x in range(1024):
        assert cov_tuple[x] == cov_inc[x], f"{path.name}: cross-check mismatch at {x}"

    min_cov = min(cov_inc)
    max_cov = max(cov_inc)
    total_deficit = sum(max(0, 2 - c) for c in cov_inc)
    assert min_cov >= 2, f"{path.name}: undercovered vector(s), min_cov={min_cov}"
    assert total_deficit == 0, f"{path.name}: nonzero deficit {total_deficit}"
    assert sum(cov_inc) == 11 * expected_size, f"{path.name}: double-counting check failed"

    # Translation symmetry group and pairwise distance distribution (Aut(Q_10) invariants)
    word_set = set(words)
    translations = [t for t in range(1, 1024) if all((w ^ t) in word_set for w in words)]
    trans_weights = sorted((t.bit_count(), hex(t)) for t in translations)

    dist_dist: Counter[int] = Counter()
    for i in range(len(words)):
        wi = words[i]
        for j in range(i + 1, len(words)):
            dist_dist[(wi ^ words[j]).bit_count()] += 1
    assert sum(dist_dist.values()) == expected_size * (expected_size - 1) // 2

    hist = dict(sorted(Counter(cov_inc).items()))
    return {
        "file": path.name,
        "name": payload.get("name", ""),
        "size": len(words),
        "distinct": len(word_set),
        "min_cov": min_cov,
        "max_cov": max_cov,
        "total_deficit": total_deficit,
        "coverage_histogram": hist,
        "translation_weights": trans_weights,
        "distance_distribution": dict(sorted(dist_dist.items())),
        "words": words,
    }


def verify_two_dom_q9(
    q9_path: pathlib.Path, canonical_q10_words: list[int]
) -> dict[str, object]:
    payload = json.loads(q9_path.read_text(encoding="utf-8"))
    words = payload["words"]
    assert payload.get("size") == 106
    assert len(words) == 106
    assert words == sorted(words)
    assert len(set(words)) == 106
    assert all(0 <= w < 512 for w in words)

    word_set = set(words)
    # Method A: Brute-force check over itertools.product((0, 1), repeat=9)
    s_tuples = {int_to_tuple(w, 9) for w in words}
    outer_deg_counts: Counter[int] = Counter()
    for bits in itertools.product((0, 1), repeat=9):
        if bits in s_tuples:
            continue
        nbrs = sum(tuple_hamming_dist(bits, s) == 1 for s in s_tuples)
        outer_deg_counts[nbrs] += 1
    assert sum(outer_deg_counts.values()) == 512 - 106
    assert min(outer_deg_counts) >= 2, f"Q_9 under-dominated vertex: {outer_deg_counts}"

    # Method B: Bitwise neighbor cross-check
    outer_deg_bit: Counter[int] = Counter()
    for y in range(512):
        if y in word_set:
            continue
        nbrs = sum((y ^ (1 << i)) in word_set for i in range(9))
        outer_deg_bit[nbrs] += 1
    assert outer_deg_bit == outer_deg_counts

    # Check exact 8-orbit (Z_8 x Z_2) closed-form generation
    def rot8(w: int) -> int:
        low = w & 0xFF
        b8 = (w >> 8) & 1
        return (((low << 1) & 0xFF) | (low >> 7)) | (b8 << 8)

    gens = payload["orbit_generators"]
    assert gens == [0, 15, 19, 21, 25, 45, 119, 127]
    generated: set[int] = set()
    orbit_sizes: list[int] = []
    for g in gens:
        orb: set[int] = set()
        cur = g
        for _ in range(8):
            orb.add(cur)
            orb.add(cur ^ 0x1FF)
            cur = rot8(cur)
        assert orb.isdisjoint(generated), f"Overlapping orbit for generator {g}"
        generated |= orb
        orbit_sizes.append(len(orb))
    assert sorted(generated) == words, "8-orbit generation does not match witness_q9_2dom_106.json"
    assert sorted(orbit_sizes) == [2, 8, 16, 16, 16, 16, 16, 16]

    # Check exact S x {0, 1} reconstruction of canonical Q_10 witness (inserting bit 8)
    reconstructed = sorted(
        ((y & 0xFF) | (b << 8) | ((y >> 8) << 9)) for y in words for b in (0, 1)
    )
    assert reconstructed == canonical_q10_words, "S x {0, 1} reconstruction != witness_212.json"

    return {
        "file": q9_path.name,
        "size": len(words),
        "distinct": len(word_set),
        "self_complementary": all((w ^ 0x1FF) in word_set for w in words),
        "min_outer_neighbors": min(outer_deg_counts),
        "outer_neighbor_histogram": dict(sorted(outer_deg_counts.items())),
        "orbit_generators": gens,
        "orbit_sizes": orbit_sizes,
        "reconstructs_canonical_q10": True,
        "words": words,
    }


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i, depth, n = 0, 0, len(src)
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def extract_lean_bitvec_list(lean_src: str, def_name: str, bits: int) -> list[int]:
    m = re.search(
        rf"def\s+{re.escape(def_name)}\s*:\s*List\s*\(BitVec\s+{bits}\)\s*:=\s*\[(.*?)\]",
        lean_src,
        re.S,
    )
    if not m:
        raise AssertionError(f"Could not find `def {def_name} : List (BitVec {bits})` in Lean file")
    return [int(x) for x in re.findall(rf"(\d+)#{bits}\b", m.group(1))]


def verify_lean_parity_and_tokens(
    lean_dir: pathlib.Path, expected_lists: dict[tuple[str, int], list[int]]
) -> dict[str, object]:
    main_lean = (lean_dir / "TwofoldCovering10.lean").read_text(encoding="utf-8")
    sol_lean = (lean_dir / "Solution.lean").read_text(encoding="utf-8")

    matches = {}
    for (def_name, bits), exp_words in expected_lists.items():
        lean_words = extract_lean_bitvec_list(main_lean, def_name, bits)
        assert lean_words == exp_words, (
            f"Lean `{def_name}` does not match JSON witness "
            f"(len {len(lean_words)} vs {len(exp_words)})"
        )
        matches[def_name] = len(lean_words)

    forbidden = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b")
    for fname, src in [
        ("TwofoldCovering10.lean", main_lean),
        ("Solution.lean", sol_lean),
    ]:
        clean = strip_lean_comments(src)
        hits = forbidden.findall(clean)
        assert not hits, f"Forbidden tokens in {fname}: {hits}"

    return {"lean_witness_matches": matches, "forbidden_tokens": 0}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, default=ROOT)
    args = parser.parse_args()

    t0 = time.perf_counter()
    wdir = args.root / "witnesses"
    ldir = args.root / "lean"

    print("=== [Suite 1] Independent Brute-Force Verification of Size-212 Witnesses in Q_10 ===")
    w_canon = verify_twofold_q10(wdir / "witness_212.json", 212)
    w_z6 = verify_twofold_q10(wdir / "witness_sym_212_Z6_flip6789.json", 212)
    w_w2 = verify_twofold_q10(wdir / "witness_sym_212_Z8_flip89.json", 212)

    for rep in (w_canon, w_z6, w_w2):
        print(
            f"  PASS {rep['file']} ({rep['name']}): size={rep['size']}, distinct={rep['distinct']}, "
            f"min_cov={rep['min_cov']}, max_cov={rep['max_cov']}, deficit={rep['total_deficit']}"
        )
        print(f"       coverage_histogram   = {rep['coverage_histogram']}")
        print(f"       translation_weights  = {rep['translation_weights']}")
        print(f"       distance_dist (d=1,10) = (d1={rep['distance_distribution'][1]}, "
              f"d10={rep['distance_distribution'][10]})")

    # Verify pairwise Aut(Q_10)-inequivalence via distance distributions
    dds = [
        (w_canon["file"], w_canon["distance_distribution"]),
        (w_z6["file"], w_z6["distance_distribution"]),
        (w_w2["file"], w_w2["distance_distribution"]),
    ]
    assert dds[0][1] != dds[1][1] and dds[0][1] != dds[2][1] and dds[1][1] != dds[2][1], (
        "Expected three pairwise Aut(Q_10)-inequivalent witnesses!"
    )
    print("  PASS Pairwise Aut(Q_10)-inequivalence certified by distinct distance distributions:")
    print(f"       Z8_flip8    : d1={w_canon['distance_distribution'][1]}, d10={w_canon['distance_distribution'][10]}")
    print(f"       Z6_flip6789 : d1={w_z6['distance_distribution'][1]}, d10={w_z6['distance_distribution'][10]}")
    print(f"       Z8_flip89   : d1={w_w2['distance_distribution'][1]}, d10={w_w2['distance_distribution'][10]}")

    print("\n=== [Suite 2] Independent Verification of 106-Vertex 2-Dominating Set in Q_9 ===")
    q9_rep = verify_two_dom_q9(wdir / "witness_q9_2dom_106.json", w_canon["words"])
    print(
        f"  PASS {q9_rep['file']}: size={q9_rep['size']}, distinct={q9_rep['distinct']}, "
        f"self_complementary={q9_rep['self_complementary']}, "
        f"min_outer_neighbors={q9_rep['min_outer_neighbors']}"
    )
    print(f"       outer_neighbor_hist  = {q9_rep['outer_neighbor_histogram']}")
    print(f"       8-orbit generators   = {q9_rep['orbit_generators']} (sizes {q9_rep['orbit_sizes']})")
    print(f"       S x {{0, 1}} == witness_212.json: {q9_rep['reconstructs_canonical_q10']}")

    print("\n=== [Suite 3] Exact 1-to-1 Lean 4 Witness Parity & Forbidden-Token Audit ===")
    lean_rep = verify_lean_parity_and_tokens(
        ldir,
        {
            ("witnessCode", 10): w_canon["words"],
            ("witnessQ9", 9): q9_rep["words"],
            ("witnessCodeZ6", 10): w_z6["words"],
            ("witnessCodeW2", 10): w_w2["words"],
        },
    )
    for k, v in lean_rep["lean_witness_matches"].items():
        print(f"  PASS lean/TwofoldCovering10.lean::{k} matches JSON verbatim ({v} words)")
    print("  PASS 0 forbidden tokens (sorry/admit/native_decide/axiom/unsafe/implemented_by)")

    dt = time.perf_counter() - t0
    print(f"\nALL SUITES PASSED in {dt:.3f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
