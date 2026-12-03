# The decimal home-prime orbit from 49

The Lean theorem `HomePrime49.no_prime_through_118` proves that every iterate from index 0 through 118 is composite. Index 0 is 49. These are the 119 entries in Patrick De Geest's table. Each transition has a sorted list of proven prime factors, an exact product, and its decimal concatenation. The last term, with 257 digits, equals 73 × 16249 × C, where C is a 251-digit composite. A base-two Fermat witness certifies the compositeness of C. Whether the orbit eventually reaches a prime remains open. [OEIS table](https://oeis.org/A056938/b056938.txt) · [Factorization record](https://www.worldofnumbers.com/topic1.htm)

From a configured open-math-agents checkout with its pinned formal-conjectures dependency, run the following command.

```sh
python3 research/home-prime-49/replay.py
```

The replay uses Python's standard library, Lean, and the checkout's Mathlib. Run with `--output /path/to/build` to retain the expanded Lean files and compiled modules. An alternate formal-conjectures checkout can be supplied with `--formal-conjectures`.

`trajectory.json` contains the 119 integers and 118 factorizations as decimal strings. The templates contain the proof for every step. For larger primes they store an elliptic curve, a point and its proposed prime order. Python expands those witnesses into blocks of eight binary digits and checks the resulting source hashes. Lean then checks the curve arithmetic, each modular inverse, the primality of the proposed order, and the resulting primality proofs. The arithmetic used to generate the witnesses is independently checked by the kernel.

The elliptic curve and multiplicative-order checkers in `HomePrimeCertCore.lean` come from the accepted A231577 certificate. The source retains the original copyright and credits the HexECPP code by Kim Morrison. That A231577 proof also credits the repeated-squaring code to ehsanmok. [Accepted proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA231577.conjecture.R1.H1.R1.H2.R1.H1.lean)
