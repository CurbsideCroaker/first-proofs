import FirstProofs.Classics
import FirstProofs.Ramsey
import FirstProofs.Schur
import FirstProofs.MirskyNewman

/-! On every build, print the axioms each theorem depends on. They should be only Lean's
standard axioms (propext, Classical.choice, Quot.sound); a `sorry` would show up as `sorryAx`. -/

#print axioms FirstProofs.sum_odd
#print axioms FirstProofs.primes_infinite
#print axioms FirstProofs.sq_eq_two_mul_sq
#print axioms FirstProofs.sum_two_sq_mod_four_ne_three
#print axioms FirstProofs.ramsey
#print axioms FirstProofs.friends_and_strangers
#print axioms FirstProofs.pentagon_no_mono_triangle
#print axioms FirstProofs.mono_triangle
#print axioms FirstProofs.schur
#print axioms FirstProofs.mirsky_newman
