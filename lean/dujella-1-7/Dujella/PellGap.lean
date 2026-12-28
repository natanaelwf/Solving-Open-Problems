import Dujella.PellClass

namespace D17.Pell
variable {D H x y u v : ℤ}

private lemma gap_arith {A B P Q S : ℤ} (hH : H ≠ 0) (ha : 0 ≤ A) (_hb : 0 ≤ B)
    (hs : 0 ≤ S) (hd : H ∣ 4*P) (hp : H^2 < P^2)
    (hq : 0 < Q*H) (hh : 0 < P*H) (he : P*A + S*Q = H*B) :
    5*A ≤ 4*B := by
  obtain ⟨k,hk⟩ := hd
  have hk1 : 4 < k := by
    have h2 : 0 < H^2*k := by linarith only [congrArg (· * H) hk,hh]
    have hk0 := pos_of_mul_pos_right h2 (sq_nonneg _)
    by_contra! hn
    have h3 := pow_le_pow_left₀ hk0.le hn 2
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg H)
    linarith only [h4,congrArg (· ^ 2) hk,hp]
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hH)
  have h3 := mul_le_mul_of_nonneg_right (show 5 ≤ k from hk1)
    (mul_nonneg ha (sq_nonneg H))
  linarith only [h3,mul_nonneg hs hq.le,congrArg (· * (A*H)) hk,congrArg (· * H) he]

theorem gap (hD : 0 < D) (hH : H ≠ 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : x^2-D*y^2=H) (hf : u^2-D*v^2=H)
    (hlt : y < v) (hd : H ∣ 4*(x*v-u*y)) : 5*(x+y) ≤ 4*(u+v) := by
  let P := x*u-D*y*v
  let Q := x*v-u*y
  have hvy : y^2 < v^2 := by nlinarith
  have hux : x^2 < u^2 := by linarith [mul_lt_mul_of_pos_left hvy hD]
  have hu0 : 0 < u := by nlinarith
  have hx0 : 0 < x ∨ 0 < y := by
    by_contra! hn
    have : x = 0 := by omega
    have : y = 0 := by omega
    simp_all
  have h1 : 0 < x*v+u*y := by
    have hv0 : 0 < v := by omega
    rcases hx0 with hi|hi <;> positivity
  have h2 : 0 < x*u+D*y*v := by
    have hv0 : 0 < v := by omega
    rcases hx0 with hi|hi <;> positivity
  have hq : 0 < Q*H := by
    apply pos_of_mul_pos_left _ h1.le
    have hq' : Q*(x*v+u*y) = H*(v^2-y^2) := by
      unfold Q
      linear_combination v^2*he - y^2*hf
    rw [mul_right_comm,hq']
    linarith only [mul_pos (sq_pos_of_ne_zero hH) (sub_pos.mpr hvy)]
  have hh : 0 < P*H := by
    apply pos_of_mul_pos_left _ h2.le
    have hh' : P*(x*u+D*y*v) = H*(u^2+D*y^2) := by
      unfold P
      linear_combination u^2*he + D*y^2*hf
    rw [mul_right_comm,hh']
    linarith only [mul_pos (sq_pos_of_ne_zero hH) (show 0 < u^2+D*y^2 by positivity)]
  have hp : P^2 = H^2+D*Q^2 := by
    unfold P Q
    linear_combination (u^2-D*v^2)*he+H*hf
  have hp' : H^2 < P^2 := by
    have hq0 : Q ≠ 0 := fun h => by rw [h,zero_mul] at hq; exact lt_irrefl _ hq
    linarith only [hp,mul_pos hD (sq_pos_of_ne_zero hq0)]
  have hd' : H ∣ 4*P := by
    apply (Int.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,hp,mul_add,mul_left_comm (4^2 : ℤ),← mul_pow (4:ℤ) Q]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd _) _)
  apply gap_arith hH (by omega) (by omega) (show 0 ≤ x+D*y by positivity) hd' hp' hq hh
  unfold P Q
  linear_combination (u+v)*he

def bucket (x y : ℤ) := Nat.log 2 ((x+y).toNat^4)

private lemma bucket_lt {a b : ℕ} (ha : 0 < a) (h : 5*a ≤ 4*b) :
    Nat.log 2 (a^4) < Nat.log 2 (b^4) := by
  have h1 := Nat.pow_le_pow_left h 4
  rw [mul_pow,mul_pow] at h1
  norm_num at h1
  have h2 := Nat.pow_log_le_self 2 (pow_ne_zero 4 ha.ne')
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_succ]
  omega

theorem bucket_unique (hD : 0 < D) (hH : H ≠ 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : x^2-D*y^2=H) (hf : u^2-D*v^2=H)
    (hd : H ∣ 4*(x*v-u*y)) (hb : bucket x y = bucket u v) : x = u ∧ y = v := by
  have hp : 0 < x+y := by
    by_contra! hm
    rw [show x = 0 by omega,show y = 0 by omega] at he
    simp [← he] at hH
  have hp' : 0 < u+v := by
    by_contra! hm
    rw [show u = 0 by omega,show v = 0 by omega] at hf
    simp [← hf] at hH
  rcases lt_trichotomy y v with h|h|h
  · have := gap hD hH hx hy hu hv he hf h hd
    exact False.elim ((bucket_lt (a:=(x+y).toNat) (b:=(u+v).toNat)
      (by omega) (by omega)).ne hb)
  · subst v
    exact ⟨by nlinarith,rfl⟩
  · have hd' : H ∣ 4*(u*y-x*v) := by convert dvd_neg.mpr hd using 1; ring
    have := gap hD hH hu hv hx hy hf he h hd'
    exact False.elim ((bucket_lt (a:=(u+v).toNat) (b:=(x+y).toNat)
      (by omega) (by omega)).ne hb.symm)

end D17.Pell
