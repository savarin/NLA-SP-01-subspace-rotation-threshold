#!/usr/bin/env python3
"""Reproduce the numbers in the remark "What the proof does not give" in paper/paper.tex.

K(t) = 2 (sin t - t cos t) / t^3. Prints the integral of K (exactly pi), its L1 norm
||K||_1 (about 3.872), and the bound sqrt(1 - gamma^2), gamma = pi (1 - c^2) / (2 ||K||_1),
c = v / (d - v), at a few values of v/d. Pure Python; a few seconds at most.
Usage: python3 scripts/checks/kernel_l1_norm.py
"""

import math

T = 20000.0          # integrate over [-T, T]; K is even
STEPS = 4_000_000    # trapezoid steps on [0, T]


def kernel(t: float) -> float:
    if abs(t) < 1e-3:
        return 2 / 3 - t * t / 15          # Taylor series near 0
    return 2 * (math.sin(t) - t * math.cos(t)) / t ** 3


def main() -> None:
    h = T / STEPS
    total = 0.5 * (kernel(0.0) + kernel(T))
    total_abs = 0.5 * (abs(kernel(0.0)) + abs(kernel(T)))
    for i in range(1, STEPS):
        k = kernel(i * h)
        total += k
        total_abs += abs(k)
    integral = 2 * total * h
    # tail beyond T: |K(t)| ~ 2 |cos t| / t^2, and |cos t| averages 2/pi
    l1 = 2 * (total_abs * h + 4 / (math.pi * T))
    print(f"integral of K = {integral:.5f}   (pi = {math.pi:.5f})")
    print(f"||K||_1       = {l1:.4f}")
    for vd in (0.0, 0.25, 0.45):
        c = vd / (1 - vd)
        gamma = math.pi * (1 - c * c) / (2 * l1)
        print(f"v/d = {vd:4.2f}: gamma = {gamma:.3f}, bound sqrt(1 - gamma^2) = {math.sqrt(1 - gamma * gamma):.3f}")


if __name__ == "__main__":
    main()
