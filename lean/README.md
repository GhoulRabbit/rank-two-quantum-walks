# Separation of the quadratic blocks

[Packet/Signature.lean](Packet/Signature.lean) proves `TwoRows.signature_injective`. Its inputs are arbitrary natural numbers p and q and any distinguished character. They stand for k − 1 and r − k − 1, so the hypothesis 8H² ≤ L is exactly r ≥ 2k + 3. The result is injectivity of (absolute trace, discriminant) after applying the actual exceptional offset at that character. Both signs of the trace are covered.

## Correspondence

* [Lift](Packet/Lift.lean) encodes the four letters and the two different multipliers in equation (13). It proves the exclusions under each transition.
* [Seed](Packet/Seed.lean) evaluates the 64 Walsh sums from the three hexadecimal masks. The auxiliary five-bit coefficients use offset 16. The proof checks them in the kernel and then checks every pair.
* [Induction](Packet/Induction.lean) iterates the transitions for an arbitrary number of levels and proves Lemma 3.2.
* [Gap](Packet/Gap.lean) bounds the spread of the diagonal differences and proves discriminant separation for the first regime in Theorem 3.4.
* [Bounds](Packet/Bounds.lean) derives the ranges, parity and last-letter congruences.
* [Signature](Packet/Signature.lean) combines the magnitude test and signed decoding, with N/2 = 32L² at the distinguished character.
* [Residue](Packet/Residue.lean) recovers the signed seed value from the discriminant modulo 128 and gives the magnitude gap for the modified construction.
* [Marker](Packet/Marker.lean) proves `TwoRows.tail_injective`, the integer separation step in Theorem 3.6. Here T is the last-four-letter truncation V, e is the added Fourier coefficient and budget is 1,266,111. The hypotheses are H ≥ 2²², L ≥ 2²² H, 64 dividing H, the congruence b ≡ T modulo 16, the pointwise bound on e and the prescribed residue e ≡ β(2T² − 1 − 2d₀) modulo 64. The result includes the exceptional character.

* [Overlap](Packet/Overlap.lean) proves `TwoRows.overlap_decode` for the second construction in Theorem 4.2. The hypotheses include equal coupling magnitudes, the eight-bit residue in (23) and a common diagonal shift divisible by four. The first six bits in increasing order are the bits of the seed index, followed by the signs of α and β, with negative signs encoded as ones. Subtraction from 511 and division by four recover the eight-bit integer in the paper's formula. The argument allows any integer seed values a₀ with b₀ = −a₀ − 1.

The files start from the recursive integer formulas. The Fourier derivation, the implementation of the bounded offsets and their hypotheses, the coupling magnitude estimates, graph interpretation, divisor test, limits and structural graph results are in the [paper](../paper.pdf). The [integer checks](../verify_walk.py) independently reconstruct the connection sets at selected sizes. The [offset test](../marker.py) computes the actual new toggles and transforms.

## Verification

Use Lean 4.19.0 and the mathlib revision in [lakefile.toml](lakefile.toml). From this directory run

```
lake update
lake exe cache get
lake env python verify.py --report local-verification.txt
```

With an existing build of that revision you may instead set LEAN_PATH to the compiled library paths and use `python verify.py --lean /path/to/lean --report local-verification.txt`. The [verifier](verify.py) rebuilds the modules in fresh directories, rejects warnings and audits every named proof against the standard axioms of propositional extensionality, classical choice and quotient soundness. See the [48-statement report](verification.txt).
