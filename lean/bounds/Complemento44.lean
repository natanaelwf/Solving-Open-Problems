import Dujella44

/-! The common origin of the three rows necessarily has w = 0. -/
namespace D44

theorem forceZero {u a b c d z v w : ℤ} {i j k : ℕ} {U A T : ℕ → ℤ}
    (h : Bad u a b c d) (r : Row u c z v w i U) (s : Row a c z v w j A) (t : Row b c z v w k T) :
    w=0 := by
  rcases eq_or_lt_of_le r.hw with H|H
  · exact H.symm
  have hc := r.hp.trans r.pc
  have wc : w<c := by
    by_contra! n
    linarith only [r.ev,mul_le_mul_of_nonneg_left n hc.le,
      mul_pos (sub_pos.mpr r.hi) (show 0<c+v by have := r.lo;omega)]
  have pv : v≠0 := by intro e;have := r.ev;rw [e] at this;nlinarith
  have E : Extra u a b c w := ⟨H,wc,r.pairFirst,s.pairFirst,t.pairFirst,|v|,
    abs_pos.mpr pv,by rw [sq_abs,r.ev]⟩
  exact (noExtra h.1 h.2.1 h.2.2 (forcePair h).2.2.1 E).elim

end D44
