import Classes82
import Tests82

noncomputable section
namespace F82
open QuadraticAlgebra

def D : K := -68+13*alK+(45-8*alK)*S
def e : K := D*(1+S)
def f : K := D*(-2-S)
def B : K := e*f
lemma ef : e+f = -D := by unfold e f;ring
lemma e_f : e-f = D*(1+S)^2 := by
  unfold e f;linear_combination -D*S_sq
lemma bD : B = D^2*(-4-3*S) := by unfold B e f;linear_combination -D^2*S_sq
lemma nD : norm D = 4100-2911*s := by
  rw [qform];ext <;> norm_num [D,alK,S,inc,s,root,sq]

variable {p : ℕ} [Fact p.Prime]
lemma smallMul {x y : PadicAlgCl p} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
  rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) a).trans b
lemma smallAdd {x y : PadicAlgCl p} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : ‖x+y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b)
lemma smallSub {x y : PadicAlgCl p} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : ‖x-y‖ ≤ 1 := by
  rw [sub_eq_add_neg];exact smallAdd a (by simpa)
lemma smallAl (a : p ≠ 2) (b : p ≠ 41) (g : K →+* PadicAlgCl p) : ‖g alK‖ ≤ 1 := by
  have h := congrArg g alK2
  rw [map_mul,map_ofNat,map_add,map_one] at h
  calc
    _ = ‖(2:PadicAlgCl p) * g alK‖ := by rw [norm_mul,p2 a,one_mul]
    _ ≤ 1 := by rw [h];exact smallAdd (by simp) (unit_r p a b g).le
lemma uD : UnitOut D := by
  apply good_integral_norm
  · rw [nD]
    apply good_integral_norm
    · have h : norm (4100-2911*s) = -(2*41*41*41) := by
        norm_num [s,root,qform]
      rw [h]
      exact (((unitTwo.mul unit41).mul unit41).mul unit41).neg
    intro p hp a b g
    rw [map_sub,map_mul,map_ofNat,map_ofNat]
    exact smallSub (normN p 4100) (smallMul (normN p 2911) (unit_s p a b g).le)
  intro p hp a b g
  simp only [D,map_add,map_mul,map_sub,map_neg,map_ofNat]
  have h := smallAl a b g
  exact smallAdd (smallAdd (by rw [_root_.norm_neg];exact normN p 68) (smallMul (normN p 13) h))
    (smallMul (smallSub (normN p 45) (smallMul (normN p 8) h)) (unit_S p a b g).le)

lemma u1S : UnitOut (1+S) := by
  have h : (1+S)^2 = inc a2 * inc a2 / 2 := by
    rw [a2_eq,map_add,map_ofNat,←S]
    linear_combination S_sq / 2
  exact UnitOut.of_square (by rw [h];exact ((unitA.map inc).mul (unitA.map inc)).div unitTwo)
lemma ue : UnitOut e := uD.mul u1S
lemma uf : UnitOut f := by
  rw [f,show -2-S = -inc a2 by rw [a2_eq,map_add,map_ofNat,←S];ring]
  exact uD.mul (unitA.map inc).neg
lemma uef : UnitOut (e-f) := by rw [e_f,sq];exact uD.mul (u1S.mul u1S)
lemma UnitOut.ne {x : K} (h : UnitOut x) : x ≠ 0 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 : PadicAlgCl 3) (by decide : 0 < 2)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (41 : PadicAlgCl 3) (by decide : 0 < 2)
  let g := liftQ (d:=(2:ℚ)) (Rat.castHom (PadicAlgCl 3)) u (by simpa using hu)
  let j := liftQ (d:=(41:F)) g v (by rw [map_ofNat];exact hv)
  intro hx
  have hh := h 3 (by decide) (by decide) j
  simp [hx] at hh

def scale41 := 2*inc gam/r
lemma scale41ne : scale41 ≠ 0 :=
  (UnitOut.div (unitTwo.mul (unitG.map inc)) unit_r).ne
lemma dscale : D*scale41^2 = 2*inc gam*(-7+2*S+r) := by
  unfold scale41
  rw [div_pow,r_sq]
  field_simp
  ext <;> norm_num [D,alK,S,inc,s,gam,r,root,sq]

def s' := co 41 (sig false)
def D' := 2*(13+8*s')*(-7+2*s'+piO 41)
def e' := D'*(1+s')
def f' := D'*(-2-s')
lemma Ds : d41 false (D*scale41^2) = jO 41 D' := by
  rw [dscale,gam_eq,map_add inc,map_mul inc,map_ofNat inc,map_ofNat inc,←S]
  simp only [D',s',map_add,map_mul,map_ofNat,map_neg,d41S,d41r]
lemma es : d41 false (e*scale41^2) = jO 41 e' := by
  rw [e,mul_right_comm, map_mul,Ds,e',map_mul,map_add,map_add,map_one,map_one,d41S];rfl
lemma fs : d41 false (f*scale41^2) = jO 41 f' := by
  rw [f,mul_right_comm,map_mul,Ds,f',map_mul,map_sub,map_sub,map_neg,map_neg,map_ofNat,map_ofNat,d41S];rfl
lemma redS' : red 41 s' = 17 := by rw [s',red_co,sig_mod];rfl
lemma ue' : IsUnit e' := by
  apply unit_iff.mpr
  simp only [e',D',map_mul,map_add,map_neg,map_ofNat,map_one,red_pi,redS'];decide
lemma uf' : IsUnit f' := by
  apply unit_iff.mpr
  simp only [f',D',map_mul,map_add,map_sub,map_neg,map_ofNat,red_pi,redS'];decide
lemma uef' : IsUnit (f'-e') := by
  apply unit_iff.mpr
  simp only [f',e',D',map_mul,map_add,map_sub,map_neg,map_ofNat,map_one,red_pi,redS'];decide
end F82
