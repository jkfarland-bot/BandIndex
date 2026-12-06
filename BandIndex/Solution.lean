module

public import BandIndex

public section

/-!
# Proved solution

Every statement of `BandIndex/Challenge.lean` is proved, with the same name and type, in the development `BandIndex/`
that this module imports: `BandIndex/Elementary.lean` (reflection, the parity sum, the alternating sum of square roots),
`BandIndex/Half.lean` (splittings, quarter and half sums, the Bernoulli form of `H`), `BandIndex/Level.lean` (the
collapse, pairing, the fibre count, the class decomposition and the counts), `BandIndex/Main.lean` (the level-two
theorem) and `BandIndex/Jacobsthal.lean` (half-range Jacobsthal sums). The definitions are those of
`BandIndex/Defs.lean`, compared by Comparator with the copies in `BandIndex/Challenge.lean` through the theorems listed
in comparator.json whose statements use them.
-/
