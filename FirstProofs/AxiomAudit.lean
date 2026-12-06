import FirstProofs.Classics

/-! 각 정리가 Lean 표준 공리(propext, Classical.choice, Quot.sound) 말고는
아무것도 기대지 않는다는 것을 빌드할 때마다 출력해 보인다. `sorry`를 썼다면 `sorryAx`가 뜬다. -/

#print axioms FirstProofs.sum_odd
#print axioms FirstProofs.primes_infinite
#print axioms FirstProofs.sq_eq_two_mul_sq
#print axioms FirstProofs.sum_two_sq_mod_four_ne_three
