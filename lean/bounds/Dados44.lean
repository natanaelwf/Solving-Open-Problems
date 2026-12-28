import JSP300.JetScalar
import JSP300.JetActive
import JSP300.JetFraction

/-! Arithmetic of the degree-twelve cover. Bo He's two reciprocal units have numerators A and V and common denominator D. -/
namespace ATG44
open Erdos364
structure Params where
  B : ℕ
  G : ℕ
  D : ℕ
  x : ℕ
  u : ℕ
  m : ℕ
  v : ℕ
  hD : 0 < D
  hG : 0 < G
  hB : 0 < B
  hx : 0 < x
  dv : B ∣ G
  eu : u^2 = m^2*B + D^2
  ev : v^2 = 4*G + D^2
  ex : u+v = 2*B*x^2

namespace Params
variable (P : Params)

def loss := 12^2 * 8 * P.G * P.D^2

lemma loss_pos : 0 < P.loss := by
  have := P.hD
  have := P.hG
  unfold loss
  positivity

variable {K : Type*} [Field K]

def A (s : K) : K := P.u + P.m*s
def V (t : K) : K := -(P.v:K) + 2*t

structure Data (K : Type*) [Field K] where
  s : K
  t : K
  r : K
  ζ : K
  w : K
  hs : s^2 = P.B
  ht : t^2 = P.G
  hr : r^2 = 3
  hz : ζ^2-r*ζ+1 = 0
  hw : w^12 * P.V t = P.A s

variable {P}
lemma pairA {s : K} (hs : s^2 = P.B) : P.A s * P.A (-s) = (P.D:K)^2 := by
  have h := congrArg (Nat.cast : ℕ → K) P.eu
  push_cast at h
  unfold A
  linear_combination h - (P.m:K)^2 * hs

lemma pairV {t : K} (ht : t^2 = P.G) : P.V t * P.V (-t) = (P.D:K)^2 := by
  have h := congrArg (Nat.cast : ℕ → K) P.ev
  push_cast at h
  unfold V
  linear_combination h - 4 * ht

lemma trace_eq (P : Params) (s t : K) :
    P.A s + P.A (-s) - (P.V t + P.V (-t)) = 4 * (P.B:K) * P.x^2 := by
  have h := congrArg (Nat.cast : ℕ → K) P.ex
  push_cast at h
  unfold A V
  linear_combination 2*h

lemma product {s t : K} (hs : s^2 = P.B) (ht : t^2 = P.G) :
    (P.A s-P.V t)*(P.A s-P.V (-t)) = 4 * (P.B:K) * P.x^2 * P.A s := by
  linear_combination P.A s * P.trace_eq s t + pairV ht - pairA hs

namespace Data
variable (X : P.Data K)

def Y := X.ζ * X.w + (X.r-X.ζ)
def Q := X.Y / (X.w+1)
def I := 2*X.ζ-X.r

lemma i2 : X.I^2 = -1 := by
  unfold I
  linear_combination 4*X.hz + X.hr

section
variable [CharZero K]
lemma pri : IsPrimitiveRoot X.ζ 12 := Directions.primitive (by norm_num) (by norm_num) X.hr X.hz

lemma An : P.A X.s ≠ 0 := by
  apply left_ne_zero_of_mul
  rw [pairA X.hs]
  have := P.hD
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr P.hD.ne')

lemma Vn : P.V X.t ≠ 0 := by
  apply left_ne_zero_of_mul
  rw [pairV X.ht]
  have := P.hD
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr P.hD.ne')

lemma wn : X.w ≠ 0 := by
  intro h
  exact X.An (by rw [← X.hw,h]; norm_num)

lemma off : X.w^12 ≠ 1 := by
  intro h
  have e : P.V X.t = P.A X.s := by simpa [h] using X.hw
  have hh := product X.hs X.ht
  rw [e,sub_self,zero_mul] at hh
  have := P.hB
  have := P.hx
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr P.hB.ne')) (pow_ne_zero _ (Nat.cast_ne_zero.mpr P.hx.ne'))) X.An) hh.symm

lemma denom : X.w+1 ≠ 0 := by
  intro h
  apply X.off
  rw [eq_neg_of_add_eq_zero_left h]
  norm_num

lemma off_pow (i : ℕ) : X.w-X.ζ^i ≠ 0 := by
  intro h
  apply X.off
  rw [sub_eq_zero.mp h,← pow_mul,Nat.mul_comm,pow_mul,X.pri.pow_eq_one,one_pow]

lemma diff : X.w^12-1 = (P.A X.s-P.V X.t)/P.V X.t := by
  rw [eq_div_iff X.Vn,sub_mul,X.hw,one_mul]
end

variable {L : Type*} [Field L]
def map (f : K →+* L) : P.Data L where
  s := f X.s
  t := f X.t
  r := f X.r
  ζ := f X.ζ
  w := f X.w
  hs := by rw [← map_pow,X.hs,map_natCast]
  ht := by rw [← map_pow,X.ht,map_natCast]
  hr := by rw [← map_pow,X.hr,map_ofNat]
  hz := by simpa using congrArg f X.hz
  hw := by simpa [A,V,map_ofNat] using congrArg f X.hw

@[simp] lemma map_Q (f : K →+* L) : (X.map f).Q = f X.Q := by simp [Q,Y,map]

end Data
end Params
end ATG44
