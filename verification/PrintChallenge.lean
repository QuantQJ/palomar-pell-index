module

import Challenge

/-! Prints, fully elaborated, the definition and the types of the theorems of `Challenge.lean`.
Run: `lake env lean verification/PrintChallenge.lean`. The two printouts are compared in
`verification/README.md`. -/

set_option pp.all true
#print PellExponent.HasIndex
#check @PellExponent.smooth_index_le
#check @PellExponent.least_prime_index_eight
