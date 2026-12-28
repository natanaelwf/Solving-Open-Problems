import Final44

/-! Statements over the natural numbers using Mathlib's IsSquare predicate. All entries are strictly positive. -/
namespace Dujella

private theorem of_sq {m n : ℕ} (h : IsSquare (m*n+1)) : D44.pair m n := by
  obtain ⟨r,hr⟩ := h
  have hp : 0<r := Nat.pos_of_ne_zero fun hz => by simp [hz] at hr
  exact ⟨r,by exact_mod_cast hp,by exact_mod_cast (show r^2=m*n+1 by rw [sq,←hr])⟩

/-- A Diophantine triple b < c < d admits at most one positive extension below b. The nine square conditions are explicit. -/
theorem problem_4_4 (u a b c d : ℕ)
    (hu : 0<u) (ub : u<b) (ha : 0<a) (ab : a<b) (bc : b<c) (cd : c<d)
    (sbc : IsSquare (b*c+1)) (sbd : IsSquare (b*d+1)) (scd : IsSquare (c*d+1))
    (sub : IsSquare (u*b+1)) (suc : IsSquare (u*c+1)) (sud : IsSquare (u*d+1))
    (sab : IsSquare (a*b+1)) (sac : IsSquare (a*c+1)) (sad : IsSquare (a*d+1)) :
    u = a := by
  have f : D44.quad u b c d := ⟨by omega,by omega,by omega,by omega,
    of_sq sub,of_sq suc,of_sq sud,of_sq sbc,of_sq sbd,of_sq scd⟩
  have g : D44.quad a b c d := ⟨by omega,by omega,by omega,by omega,
    of_sq sab,of_sq sac,of_sq sad,of_sq sbc,of_sq sbd,of_sq scd⟩
  exact_mod_cast D44.uniqueness44 u a b c d f g

/-- No strictly increasing positive quintuple satisfies all ten square conditions. -/
theorem no_quintuple (u a b c d : ℕ) (hu : 0<u) (ua : u<a) (ab : a<b) (bc : b<c) (cd : c<d)
    (_sua : IsSquare (u*a+1)) (sub : IsSquare (u*b+1)) (suc : IsSquare (u*c+1))
    (sud : IsSquare (u*d+1)) (sab : IsSquare (a*b+1)) (sac : IsSquare (a*c+1))
    (sad : IsSquare (a*d+1)) (sbc : IsSquare (b*c+1)) (sbd : IsSquare (b*d+1))
    (scd : IsSquare (c*d+1)) : False :=
  ua.ne (problem_4_4 u a b c d hu (ua.trans ab) (hu.trans ua) ab bc cd
    sbc sbd scd sub suc sud sab sac sad)

end Dujella

#check Dujella.problem_4_4
#print axioms Dujella.problem_4_4
#print axioms Dujella.no_quintuple
