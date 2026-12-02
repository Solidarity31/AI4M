#!/usr/bin/env python3
"""Exact image test and inverse for k^2 XOR (k+h)^2, for positive odd h.

The bit lift and divisibility criterion are proved in ShiftedSquaresXOR.lean.
This Python implementation is audited separately; Lean does not compile Python.
No third-party packages, network, multiprocessing, or large searches are used.
"""
import argparse
import json
import random
from pathlib import Path


def transform(h: int, k: int) -> int:
    if h < 0 or k < 0:
        raise ValueError("h and k must be nonnegative integers")
    return k * k ^ (k + h) * (k + h)


def certificate(h: int, target: int) -> dict:
    if h <= 0 or h % 2 != 1:
        raise ValueError("The exact inverse requires a positive odd step h")
    if target < h * h or target % 4 != 1:
        return {"h": h, "target": target, "preimage": None,
                "reason": "necessary range condition fails"}
    m = (target - h * h) // 2
    length = target.bit_length()
    residue = 0
    for r in range(1, length):
        modulus = 1 << (r + 1)
        if (h * residue + ((residue * residue) & target) - m) % modulus:
            residue += 1 << r
    numerator = m - ((residue * residue) & target)
    result = {"h": h, "target": target, "bits": length,
              "even_residue": residue, "numerator": numerator,
              "remainder_mod_h": numerator % h}
    if numerator % h:
        return dict(result, preimage=None, reason="divisibility obstruction")
    signed_root = numerator // h
    k = signed_root if signed_root >= 0 else -signed_root - h
    # These checks guard the implementation, not the mathematical proof.
    assert k >= 0 and transform(h, k) == target
    return dict(result, signed_root=signed_root, preimage=k)


def inverse(h: int, target: int):
    return certificate(h, target)["preimage"]


def audit() -> dict:
    max_target = 4096
    checked = 0
    image_count = 0
    for h in range(1, 32, 2):
        # T_h(k) >= h^2+2hk makes this brute-force oracle exhaustive.
        bound = (max_target - 1 - h * h) // (2 * h)
        oracle = {}
        for k in range(max(0, bound + 1)):
            target = transform(h, k)
            if target < max_target:
                assert target not in oracle
                oracle[target] = k
        for target in range(max_target):
            answer = inverse(h, target)
            assert answer == oracle.get(target), (h, target, answer, oracle.get(target))
            checked += 1
        image_count += len(oracle)
    rng = random.Random(20261201)
    large_cases = 0
    for bits in (16, 64, 128, 256):
        for _ in range(16):
            h = 2 * rng.randrange(1, 128) + 1
            k = rng.getrandbits(bits)
            assert inverse(h, transform(h, k)) == k
            large_cases += 1
    collision_examples = []
    for h in range(2, 65, 2):
        m = ((h + 1) ** 2).bit_length()
        for extra in range(4):
            b = 1 << (m + extra)
            k1, k2 = 2 * b - h - 1, 2 * b + 1
            expected = h * (4 * b + h + 2)
            assert k1 != k2
            assert transform(h, k1) == transform(h, k2) == expected
            if extra == 0 and h <= 6:
                collision_examples.append({"h": h, "B": b, "k1": k1,
                                           "k2": k2, "target": expected})
    assert transform(2, 5) == transform(2, 9) == 40
    return {
        "status": "PASS",
        "exhaustive_inverse_comparisons": checked,
        "steps": "odd h from 1 through 31",
        "targets": "all integers 0 through 4095",
        "oracle_image_count": image_count,
        "large_roundtrip_cases": large_cases,
        "large_k_bit_sizes": [16, 64, 128, 256],
        "seed": 20261201,
        "even_collision_formula_cases": 128,
        "collision_examples": collision_examples,
        "h3_examples": [certificate(3, s) for s in (5, 9, 13, 17, 21, 25, 29, 33, 45, 57)],
        "scope": "Empirical implementation audit; not a substitute for the universal proofs."
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int, nargs="?")
    parser.add_argument("target", type=int, nargs="?")
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.audit:
        result = audit()
    elif args.h is not None and args.target is not None:
        result = certificate(args.h, args.target)
    else:
        parser.error("provide h and target, or --audit")
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
