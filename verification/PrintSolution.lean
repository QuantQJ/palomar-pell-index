module

import Solution

/-! Prints, fully elaborated, the definition and the types of the theorems of `Solution.lean`.
Run: `lake env lean verification/PrintSolution.lean`. The two printouts are compared in
`verification/README.md`. -/

set_option pp.all true
#print PellExponent.HasIndex
#check @PellExponent.smooth_index_le
#check @PellExponent.least_prime_index_eight
