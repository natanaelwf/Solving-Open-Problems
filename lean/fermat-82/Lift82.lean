import Kappa82

/-! Explicit norm lifting without any class group hypothesis. -/
noncomputable section
namespace F82
set_option maxHeartbeats 600000

lemma square_integer {a : ℤ} (ha : 0<a) (h : Good (a:K)) : (a:K) ≃₂ 1 := by
  have hg : Good (inc (algebraMap ℚ F (a:ℚ))) := by simpa [inc]
  have hr := Good.comap (Good.comap hg)
  simpa using lift_good_rat (q:=(a:ℚ)) (by exact_mod_cast ha) hr

lemma via_trace {x y : K} {t v : ℤ} (hx : Good x)
    (ht : 0<t) (hv : v ≠ 0) (hs : x+y = (t:K)) (hp : x*y = (v:K)^2) :
    x ≃₂ 1 := by
  have hn : x ≠ 0 := left_ne_zero_of_mul (hp ▸ pow_ne_zero 2 (show (v:K) ≠ 0 by exact_mod_cast hv) :
    x*y ≠ 0)
  have hu : 0<t+2*|v| := by linarith [abs_nonneg v]
  let w := (↑(t+2*|v|):K)
  have hw : w ≠ 0 := by unfold w;exact_mod_cast hu.ne'
  have hsq : (↑|v|:K)^2 = (v:K)^2 := by exact_mod_cast sq_abs v
  have hh : x*w = (x+↑|v|)^2 := by
    unfold w
    rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,←hs]
    linear_combination hp - hsq
  have he : x ≃₂ w := by
    exact ⟨(x+↑|v|)/w,by rw [div_pow,←hh];field_simp⟩
  exact he.trans (square_integer hu (Good.same discreteK hx hn he))

def bm := -3-alK

lemma square_b {m n v : ℤ} (hcop : IsCoprime m n) (ht : 0<2*m+7*n)
    (hv : v ≠ 0) (he : v^2=m^2+7*m*n+2*n^2) : (m:K)-b0*n ≃₂ 1 := by
  have huv : ((m:K)-b0*n)*(m-bm*n)=(v:K)^2 := by
    have h : (v:K)^2=(m:K)^2+7*m*n+2*n^2 := by exact_mod_cast he
    rw [h,b0,bm];linear_combination -(n:K)^2*alKsq
  have hn : (v:K) ≠ 0 := by exact_mod_cast hv
  have hu : UnitOut (b0-bm) := by rw [show b0-bm=r by decide +kernel];exact unit_r
  have hx : Good ((m:K)-b0*n) := by
    apply good_pair discreteK m n hcop hu _ _ hn huv
    · intro p hp a b g
      rw [b0,map_sub,map_ofNat];exact smallSub (smallAl a b g) (normN p 4)
    · intro p hp a b g
      rw [bm,map_sub,map_neg,map_ofNat]
      exact smallSub (by rw [norm_neg];exact normN p 3) (smallAl a b g)
  apply via_trace hx ht hv _ huv
  simp only [b0,bm,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring

lemma square_s {m n z : ℤ} (hcop : IsCoprime m n) (hm : 0<m)
    (hz : z ≠ 0) (he : z^2=m^2-2*n^2) : (m:K)-S*n ≃₂ 1 := by
  have huv : ((m:K)-S*n)*(m-(-S)*n)=(z:K)^2 := by
    have h : (z:K)^2=(m:K)^2-2*n^2 := by exact_mod_cast he
    rw [h];linear_combination -(n:K)^2*S_sq
  have hn : (z:K) ≠ 0 := by exact_mod_cast hz
  have hu : UnitOut (S-(-S)) := by rw [sub_neg_eq_add,←two_mul];exact unitTwo.mul unit_S
  have hx := good_pair discreteK m n hcop hu (fun p _ a b g => (unit_S p a b g).le)
    (fun p _ a b g => (unit_S.neg p a b g).le) hn huv
  apply via_trace hx (show 0<2*m by omega) hz _ huv
  rw [Int.cast_mul,Int.cast_ofNat];ring

lemma trace_bound {m n z v : ℤ} (hm : 0<m) (hv : v^2=m^2+7*m*n+2*n^2)
    (hz : z^2=m^2-2*n^2) : 0<2*m+7*n := by
  by_cases hn : 0≤n
  · omega
  have hl : 0<2*m+n := by
    by_contra! h
    nlinarith [sq_nonneg z,mul_nonneg (show 0 ≤ -2*m-n by omega) (show 0 ≤ -n+2*m by omega)]
  by_contra! h
  nlinarith [sq_nonneg v,mul_nonneg hl.le (show 0 ≤ -(2*m+7*n)-6*n by omega)]

lemma lift_pair {m n z v : ℤ} (hcop : IsCoprime m n) (hm : 0<m)
    (hn : z ≠ 0) (hvn : v ≠ 0) (hv : v^2=m^2+7*m*n+2*n^2)
    (hz : z^2=m^2-2*n^2) :
    ∃ t : K, t^2=den ((n:K)/m)*(1-S*(n/m)) := by
  obtain ⟨u,hu⟩ := (square_b hcop (trace_bound hm hv hz) hvn hv).sq
  obtain ⟨w,hw⟩ := (square_s hcop hm hn hz).sq
  have hm' : (m:K) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨u*w/m,?_⟩
  rw [div_pow,mul_pow,←hu,←hw,den]
  field_simp
end F82
