import Dujella.TwoSquares

/-! The triple invariant and its height inequality. All roots are nonnegative. -/
namespace D17
noncomputable section

def upper (n a b : ℤ) := a+b+2*rt (a*b+n)
def inv3 (n a b c : ℤ) :=
  n*(a+b+c)+2*a*b*c-2*rt (a*b+n)*rt (a*c+n)*rt (b*c+n)

structure Triple (n a b c : ℤ) : Prop where
  pos : 0 < a
  ab : a < b
  bc : b < c
  sab : Sq (a*b+n)
  sac : Sq (a*c+n)
  sbc : Sq (b*c+n)

variable {n a b c d r s t e : ℤ}

theorem Triple.bpos (h : Triple n a b c) : 0 < b := h.pos.trans h.ab
theorem Triple.cpos (h : Triple n a b c) : 0 < c := h.bpos.trans h.bc
theorem Triple.apos (h : Triple n a b c) : 0 < a*b := mul_pos h.pos h.bpos

private theorem first_id (hr : r^2 = a*b+n) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n) :
    (a*t-r*s)^2 = a*(n*(a+b+c)+2*a*b*c-2*r*s*t)+n^2 := by
  rw [sub_sq,mul_pow,mul_pow,hr,hs,ht]
  ring

theorem Triple.first (h : Triple n a b c) : Sq (a*inv3 n a b c+n^2) :=
  ⟨_,first_id h.sab.sq h.sac.sq h.sbc.sq⟩

theorem Triple.second (h : Triple n a b c) : Sq (b*inv3 n a b c+n^2) := by
  have hh := first_id (a:=b) (b:=a) (by rw [mul_comm b a]; exact h.sab.sq : rt (a*b+n)^2=b*a+n)
    h.sbc.sq h.sac.sq
  refine ⟨b*rt (a*c+n)-rt (a*b+n)*rt (b*c+n),?_⟩
  unfold inv3
  convert hh using 1
  ring

theorem Triple.third (h : Triple n a b c) : Sq (c*inv3 n a b c+n^2) := by
  have hh := first_id (a:=c) (b:=a) (c:=b)
    (by rw [mul_comm c a]; exact h.sac.sq : rt (a*c+n)^2=c*a+n)
    (by rw [mul_comm c b]; exact h.sbc.sq : rt (b*c+n)^2=c*b+n) h.sab.sq
  refine ⟨c*rt (a*b+n)-rt (a*c+n)*rt (b*c+n),?_⟩
  unfold inv3
  convert hh using 1
  ring

private theorem product_id (hr : r^2 = a*b+n) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n) :
    (n*(a+b+c)+2*a*b*c-2*r*s*t)*(n*(a+b+c)+2*a*b*c+2*r*s*t) =
    n^2*((c-a-b)^2-4*(a*b+n)) := by
  rw [mul_comm,← sq_sub_sq,mul_pow,mul_pow,mul_pow,hr,hs,ht]
  ring

theorem Triple.large (h : Triple n a b c) (hn : n ≠ 0)
    (hab : 3*|n| ≤ a*b) (hc : n^2 < c) (he : c ≠ upper n a b) :
    0 < inv3 n a b c ∧ inv3 n a b c * (a*b) ≤ n^2*c := by
  let r := rt (a*b+n)
  let s := rt (a*c+n)
  let t := rt (b*c+n)
  let P := n*(a+b+c)+2*a*b*c+2*r*s*t
  let E := inv3 n a b c
  have ha := h.pos
  have hb := h.bpos
  have hc' := h.cpos
  have h1 := h.ab
  have h2 := h.bc
  have hr : r^2=a*b+n := h.sab.sq
  have hr0 : 0 ≤ r := rt_nn _
  have hs0 : 0 ≤ s := rt_nn _
  have ht0 : 0 ≤ t := rt_nn _
  have hid : E*P = n^2*((c-a-b)^2-4*(a*b+n)) := product_id hr h.sac.sq h.sbc.sq
  have h0 : 0 ≤ E := by
    by_contra! hn'
    have hsq : 0 ≤ c*E+n^2 := by rw [← h.third.sq]; exact sq_nonneg _
    linarith only [hsq,hc,mul_le_mul_of_nonneg_left (show E ≤ -1 by omega) hc'.le]
  have hp : 0 < E := by
    by_contra! hz
    rw [show E = 0 by omega,zero_mul] at hid
    have hz' := (mul_eq_zero.mp hid.symm).resolve_left (pow_ne_zero 2 hn)
    have hf : (c-a-b-2*r)*(c-a-b+2*r) = 0 := by nlinarith only [hz',hr]
    rcases mul_eq_zero.mp hf with h3|h3
    · exact he (by change c=a+b+2*r; omega)
    · have h4 : 2*r < a := by omega
      have h5 := mul_lt_mul_of_pos_left h1 ha
      nlinarith only [h5,hr,hab,neg_le_abs n,
        mul_pos (sub_pos.mpr h4) (show 0 < a+2*r by omega),h.apos]
  have hP : a*b*c ≤ P := by
    unfold P
    have h3 := mul_le_mul_of_nonneg_right hab hc'.le
    have h4 := mul_le_mul_of_nonneg_right (neg_le_abs n) (show 0 ≤ a+b+c by omega)
    have h5 := mul_le_mul_of_nonneg_left (show a+b+c ≤ 3*c by omega) (abs_nonneg n)
    linarith only [h3,h4,h5,show 0 ≤ 2*r*s*t by positivity]
  have hN : (c-a-b)^2-4*(a*b+n) ≤ c^2 := by
    nlinarith only [hr,sq_nonneg r,
      mul_nonneg (show 0 ≤ a+b by omega) (show 0 ≤ 2*c-a-b by omega)]
  refine ⟨hp,le_of_mul_le_mul_right ?_ hc'⟩
  change E*(a*b)*c ≤ n^2*c*c
  linarith only [mul_le_mul_of_nonneg_left hP hp.le,hid,
    mul_le_mul_of_nonneg_left hN (sq_nonneg n)]

theorem Triple.gap (h : Triple n a b c) (hn : n ≠ 0)
    (hab : 3*|n| ≤ a*b) (hc : n^2 < c) (he : c ≠ upper n a b) :
    a*b ≤ n^2*c := by
  obtain ⟨h1,h2⟩ := h.large hn hab hc he
  exact (le_mul_of_one_le_left h.apos.le (show 1 ≤ inv3 n a b c from h1)).trans h2

theorem square_self_bound {z w : ℤ} (hz : 0 < z) (hw : 0 < w)
    (h : Sq (z^2+w)) : z ≤ w := by
  have h1 := h.sq
  have h2 := rt_nn (z^2+w)
  have h3 : z < rt (z^2+w) := by nlinarith
  nlinarith [mul_nonneg (show 0 ≤ rt (z^2+w)-z-1 by omega)
    (show 0 ≤ rt (z^2+w)+z+1 by omega)]

theorem Triple.degenerate {k : ℤ} (hk : 0 < k) (h : Triple (k^2) a b c)
    (he : inv3 (k^2) a b c = a*k^2) : a ≤ k^2 := by
  obtain ⟨w,hw⟩ := h.first
  rw [he] at hw
  have hh : w^2 = k^2*(a^2+k^2) := by linarith only [hw]
  obtain ⟨z,hz⟩ := (Int.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    (show k^2 ∣ w^2 from ⟨_,hh⟩)
  rw [hz,mul_pow] at hh
  exact square_self_bound h.pos (sq_pos_of_pos hk) ⟨z,mul_left_cancel₀ (pow_ne_zero 2 hk.ne') hh⟩
end
end D17
