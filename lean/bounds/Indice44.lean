import Ponte44
/-! A sharper bound on the smaller index using residues modulo 4c². -/
namespace D44
set_option maxHeartbeats 1500000
variable {p q c z v : ℤ} {k l : ℕ} {V W : ℕ → ℤ}

theorem second_bound (hq : 0<q) (hc : 0<c) {x : ℤ} (ex : x^2=q*c+1)
    (L : 4*(l:ℤ)^2*q<c) : 2*(l:ℤ)*x<c := by
  by_contra! hh
  have h : c^2≤(2*(l:ℤ)*x)^2 := by gcongr
  rw [mul_pow (2*(l:ℤ)),ex] at h
  have n := le_mul_of_one_le_right (show 0≤4*(l:ℤ)^2 by positivity) (show 1≤q by omega)
  linarith only [h,n,L,mul_le_mul_of_nonneg_right (show 4*(l:ℤ)^2*q+1≤c by omega) hc.le]

theorem first_bound (hp : 0<p) {x : ℤ} (ex : x^2=p*c+1)
    (H : 4*(k:ℤ)^2*(p+1)≤c) : 2*(k:ℤ)*x≤c-2*(k:ℤ)^2 := by
  have A := le_mul_of_one_le_right (show 0≤4*(k:ℤ)^2 by positivity) (show 1≤p+1 by omega)
  have hc : 0≤c := by nlinarith
  by_contra! hh
  have h : (c-2*(k:ℤ)^2)^2<(2*(k:ℤ)*x)^2 := by
    have : 0≤c-2*(k:ℤ)^2 := by nlinarith
    gcongr
  rw [mul_pow (2*(k:ℤ)),ex] at h
  have he : (k:ℤ)^2≤(k:ℤ)^4 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    have : (1:ℤ)≤(k:ℤ)^2 := one_le_pow₀ (by omega)
    linarith only [mul_le_mul_of_nonneg_right this (sq_nonneg (k:ℤ))]
  linarith only [h,he,mul_le_mul_of_nonneg_right H hc]

theorem narrow_value (r : Row p c z v 0 k V) {x : ℤ} (f : init r x)
    (C : 4*(k:ℤ)^2*p≤c) (H : 2*(k:ℤ)*x≤c) :
    0<value p v x k ∧ value p v x k<c := by
  have hp := r.hp
  have hc := hp.trans r.pc
  have hv := r.ev
  have hx := f.1
  have ex : x^2=p*c+1 := by simpa using f.2.1
  have hk : 0<(k:ℤ) := by have := r.index;omega
  have g : p*k<x := by
    by_contra! hh
    have h : x^2≤(p*k)^2 := by gcongr
    linarith only [ex,h,mul_le_mul_of_nonneg_left C hp.le,show 0≤p^2*(k:ℤ)^2 by positivity]
  unfold value
  rcases (show v=1 ∨ v= -1 by simpa using hv) with rfl|rfl <;>
    constructor <;> linarith only [hc,H,C,mul_lt_mul_of_pos_left g hk,
      mul_pos hk hx,show 0<p*(k:ℤ)^2 by positivity]

theorem narrow_index (r : Row p c z v 0 k V) (s : Row q c z v 0 l W)
    (pq : p<q) (lk : l<k) : c<4*(k:ℤ)^2*q := by
  by_contra! C
  have hp := r.hp
  have hq := s.hp
  have hc := hq.trans s.pc
  have A : 4*(k:ℤ)^2*p≤c := le_trans (by gcongr) C
  have B : 4*(k:ℤ)^2*(p+1)≤c := le_trans (by gcongr;omega) C
  have L : 4*(l:ℤ)^2*q<c := lt_of_lt_of_le (by gcongr) C
  obtain ⟨x,f⟩ := hasInit r
  obtain ⟨y,g⟩ := hasInit s
  have ex : x^2=p*c+1 := by simpa using f.2.1
  have ey : y^2=q*c+1 := by simpa using g.2.1
  have hx := first_bound hp ex B
  have hy := second_bound hq hc ey L
  obtain ⟨px,bx⟩ := narrow_value r f A (by linarith [sq_nonneg (k:ℤ)])
  obtain ⟨py,by'⟩ := narrow_value s g L.le hy.le
  have eq := sameValue r s f g (by omega) (by omega)
  have x0 := f.1
  have y0 := g.1
  let D := p*(k:ℤ)^2-q*(l:ℤ)^2
  have I : D*(c+v*(k*x+l*y))=(l:ℤ)^2-(k:ℤ)^2 := by
    unfold D
    unfold value at eq
    linear_combination ((k:ℤ)*x+(l:ℤ)*y)*eq - (k:ℤ)^2*ex+(l:ℤ)^2*ey
  have J : (k:ℤ)^2<c+v*(k*x+l*y) := by
    rcases (show v=1 ∨ v= -1 by simpa using r.ev) with rfl|rfl <;>
      linarith only [hx,hy,hc,mul_nonneg (Int.natCast_nonneg k) x0.le,mul_nonneg (Int.natCast_nonneg l) y0.le]
  have m : (l:ℤ)^2<(k:ℤ)^2 := by gcongr
  have n := (sq_nonneg _).trans J.le
  rcases lt_or_ge D 0 with h|h
  · linarith only [I,J,sq_nonneg (l:ℤ),mul_le_mul_of_nonneg_right (show D≤ -1 by omega) n]
  · linarith only [I,m,mul_nonneg h n]

end D44
