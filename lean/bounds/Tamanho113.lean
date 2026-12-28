import Trio113
import Norma113

noncomputable section
namespace D113.Trio
open NumberField Real ATG44
open scoped Classical
variable {K L : Type} [Field K] [Field L] {H : ℝ} {P : Trio K}

structure Small (P : Trio K) (H : ℝ) : Prop where
  large : 1 ≤ H
  a : Box H P.a
  b : Box H P.b
  c : Box H P.c
  x : IsIntegral ℤ P.x

namespace Small
variable (h : P.Small H)
include h

lemma map (f : K →+* L) : (P.map f).Small H :=
  ⟨h.large,h.a.map f,h.b.map f,h.c.map f,map_isIntegral_int f h.x⟩

lemma r : IsIntegral ℤ P.r := IsIntegral.of_pow (n:=2) (by decide)
  (by rw [P.hr];exact (h.a.1.mul h.x).add isIntegral_one)
lemma y : IsIntegral ℤ P.y := IsIntegral.of_pow (n:=2) (by decide)
  (by rw [P.hy];exact (h.b.1.mul h.x).add isIntegral_one)
lemma z : IsIntegral ℤ P.z := IsIntegral.of_pow (n:=2) (by decide)
  (by rw [P.hz];exact (h.c.1.mul h.x).add isIntegral_one)

lemma B : Box (2*H) P.B := (h.b.mul h.c).mono (by linarith)
lemma D : Box (3*H) P.D := (h.a.mul (h.c.sub h.b)).mono (by linarith [h.large])
lemma G : Box (6*H) P.G :=
  ((h.B.mul (h.b.sub h.a)).mul (h.c.sub h.a)).mono (by linarith [h.large])

variable (Y : P.Cover)
lemma s : Box H Y.s := by
  have hs : Box (2*H) (Y.s^2) := Y.hs.symm ▸ h.B
  exact hs.root.mono (by linarith)
lemma t : Box (3*H) Y.t := by
  have ht : Box (6*H) (Y.t^2) := Y.ht.symm ▸ h.G
  exact ht.root.mono (by linarith)

lemma v : Box (5*H) P.v := by
  have h2 : Box 2 (2:K) := by simpa using (Box.nat (K:=K) 2)
  exact (((h2.mul h.B).mono (T:=4*H) (by linarith [h.large])).sub
    ((h.a.mul (h.b.add h.c)).mono (by linarith [h.large]))).mono (by linarith [h.large])

lemma V {t : K} (ht : Box (3*H) t) : Box (6*H) (P.V t) := by
  have h2 : Box 2 (2:K) := by simpa using (Box.nat (K:=K) 2)
  exact (h.v.neg.add ((h2.mul ht).mono (by linarith [h.large]))).mono (by linarith [h.large])

end Small

namespace Cover
variable {E : Type} [Field E] [NumberField E] {P : Trio E} (Y : P.Cover)
  (S : Selector E)

def factor := S.den * (4*Y.s) * (4*Y.t) * (4*P.B) * P.D^2

lemma factor_ne : Y.factor S ≠ 0 := by
  have h4 : (4:E) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero S.den_ne (mul_ne_zero h4 Y.sn)) (mul_ne_zero h4 Y.tn))
      (mul_ne_zero h4 P.Bn)) (pow_ne_zero _ P.Dn)

lemma factor_bound [IsGalois ℚ E] (h : P.Small H) (hs : ∀ φ ∈ S.bad, Box (2*H) (S.b φ)) :
    Box (40*deg E*H) (Y.factor S) := by
  have h4 : Box 4 (4:E) := by simpa using (Box.nat (K:=E) 4)
  refine (((((S.box_den h.large hs).mul (h4.mul (h.s Y))).mul (h4.mul (h.t Y))).mul
    (h4.mul h.B)).mul (h.D.pow 2)).mono ?_
  push_cast
  nlinarith only [h.large,mul_le_mul_of_nonneg_right (deg_one E) (show 0 ≤ H by linarith [h.large])]

end Cover
end D113.Trio
