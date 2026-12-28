import Ponto113

/-! The three anchors a,b,c, the element x and the three square conditions. -/
noncomputable section
namespace D113
structure Trio (K : Type) [Field K] where
  a : K
  b : K
  c : K
  x : K
  r : K
  y : K
  z : K
  an : a ≠ 0
  bn : b ≠ 0
  cn : c ≠ 0
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  rn : r ≠ 0
  hr : r^2 = a*x+1
  hy : y^2 = b*x+1
  hz : z^2 = c*x+1

namespace Trio
variable {K L : Type} [Field K] [Field L] (P : Trio K)

def B := P.b*P.c
def G := P.B*(P.b-P.a)*(P.c-P.a)
def D := P.a*(P.c-P.b)
def U := P.a*(P.b+P.c+2*P.B*P.x)
def M := 2*P.a*P.y*P.z
def v := 2*P.B-P.a*(P.b+P.c)
def A (s : K) := P.U+P.M*s
def V (t : K) := -P.v+2*t

lemma Bn : P.B ≠ 0 := mul_ne_zero P.bn P.cn
lemma Gn : P.G ≠ 0 :=
  mul_ne_zero (mul_ne_zero P.Bn (sub_ne_zero.mpr P.ab.symm)) (sub_ne_zero.mpr P.ac.symm)
lemma Dn : P.D ≠ 0 := mul_ne_zero P.an (sub_ne_zero.mpr P.bc.symm)

lemma pairA {s : K} (hs : s^2=P.B) : P.A s*P.A (-s) = P.D^2 := by
  have he : P.A s*P.A (-s) = P.U^2-P.M^2*s^2 := by unfold A;ring
  rw [he,hs,M,mul_pow,mul_pow,P.hy,P.hz]
  unfold U D B
  ring

lemma pairV {t : K} (ht : t^2=P.G) : P.V t*P.V (-t) = P.D^2 := by
  have he : P.V t*P.V (-t) = P.v^2-4*t^2 := by unfold V;ring
  rw [he,ht]
  unfold v G D B
  ring

lemma diff (s t : K) :
    P.A s+P.A (-s)-(P.V t+P.V (-t)) = 4*P.B*P.r^2 := by
  rw [P.hr]
  unfold A V U v
  ring

lemma prod {s t : K} (hs : s^2=P.B) (ht : t^2=P.G) :
    (P.A s-P.V t)*(P.A s-P.V (-t)) = 4*P.B*P.r^2*P.A s := by
  linear_combination P.A s * P.diff s t + P.pairV ht - P.pairA hs

lemma An {s : K} (hs : s^2=P.B) : P.A s ≠ 0 :=
  left_ne_zero_of_mul (show P.A s*P.A (-s) ≠ 0 by rw [P.pairA hs];exact pow_ne_zero _ P.Dn)

lemma Vn {t : K} (ht : t^2=P.G) : P.V t ≠ 0 :=
  left_ne_zero_of_mul (show P.V t*P.V (-t) ≠ 0 by rw [P.pairV ht];exact pow_ne_zero _ P.Dn)

lemma gapV (t : K) : P.V t-P.V (-t) = 4*t := by unfold V;ring

def map (f : K →+* L) : Trio L where
  a := f P.a
  b := f P.b
  c := f P.c
  x := f P.x
  r := f P.r
  y := f P.y
  z := f P.z
  an := (map_ne_zero f).mpr P.an
  bn := (map_ne_zero f).mpr P.bn
  cn := (map_ne_zero f).mpr P.cn
  ab := f.injective.ne P.ab
  ac := f.injective.ne P.ac
  bc := f.injective.ne P.bc
  rn := (map_ne_zero f).mpr P.rn
  hr := by rw [← map_pow,P.hr,map_add,map_mul,map_one]
  hy := by rw [← map_pow,P.hy,map_add,map_mul,map_one]
  hz := by rw [← map_pow,P.hz,map_add,map_mul,map_one]

@[simp] lemma map_B (f : K →+* L) : (P.map f).B = f P.B := by simp [B,map]
@[simp] lemma map_G (f : K →+* L) : (P.map f).G = f P.G := by simp [G,B,map]
@[simp] lemma map_D (f : K →+* L) : (P.map f).D = f P.D := by simp [D,map]
@[simp] lemma map_A (f : K →+* L) (s : K) : (P.map f).A (f s) = f (P.A s) := by
  simp [A,M,U,B,map,map_ofNat]
@[simp] lemma map_V (f : K →+* L) (t : K) : (P.map f).V (f t) = f (P.V t) := by
  simp [V,v,B,map,map_ofNat]

structure Cover where
  s : K
  t : K
  o : K
  ζ : K
  w : K
  hs : s^2=P.B
  ht : t^2=P.G
  ho : o^2=3
  hz : ζ^2-o*ζ+1 = 0
  hw : w^12 * P.V t = P.A s

namespace Cover
variable {P} (Y : P.Cover)
lemma sn : Y.s ≠ 0 := fun h => P.Bn (by rw [← Y.hs,h];norm_num)
lemma tn : Y.t ≠ 0 := fun h => P.Gn (by rw [← Y.ht,h];norm_num)
lemma wn : Y.w ≠ 0 := fun h => P.An Y.hs (by rw [← Y.hw,h];norm_num)

lemma other : Y.w^12 * P.A (-Y.s) = P.V (-Y.t) := by
  apply mul_left_cancel₀ (P.Vn Y.ht)
  rw [←mul_assoc,mul_comm (P.V Y.t),Y.hw,P.pairA Y.hs,P.pairV Y.ht]

lemma contact : (Y.w^12-1)*(P.A Y.s-P.V (-Y.t)) = 4*P.B*P.r^2*Y.w^12 := by
  apply mul_right_cancel₀ (P.Vn Y.ht)
  rw [mul_assoc (4*P.B*P.r^2),Y.hw,← P.prod Y.hs Y.ht,mul_right_comm,sub_mul,one_mul,Y.hw]

lemma off [CharZero K] : Y.w^12 ≠ 1 := by
  intro h
  have ht := Y.contact
  rw [h,sub_self,zero_mul,mul_one] at ht
  exact mul_ne_zero (mul_ne_zero (by norm_num) P.Bn) (pow_ne_zero _ P.rn) ht.symm

def point [CharZero K] (N : ℕ) (hN : 0<N) (hd : 12 ∣ N) : Point K where
  r := Y.o
  ζ := Y.ζ
  w := Y.w
  hr := Y.ho
  hz := Y.hz
  wn := Y.wn
  off := Y.off
  loss := N^4
  loss_pos := pow_pos hN _
  dv := hd.trans (dvd_pow_self N (by decide : 4 ≠ 0))

def map (f : K →+* L) : (P.map f).Cover where
  s := f Y.s
  t := f Y.t
  o := f Y.o
  ζ := f Y.ζ
  w := f Y.w
  hs := by rw [←map_pow,Y.hs,map_B]
  ht := by rw [←map_pow,Y.ht,map_G]
  ho := by rw [←map_pow,Y.ho,map_ofNat]
  hz := by simpa using congrArg f Y.hz
  hw := by rw [map_V,←map_pow,←map_mul,Y.hw,map_A]

end Cover
end Trio
end D113
