import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.AlgHom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Fermat 82 in Lean 4
Single-file proof using Mathlib. The final statements are in the Fermat82 section.
Lean v4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
-/

/-! ## Base82 -/

/-! Quadratic fields, square classes and the norm. -/
noncomputable section
namespace F82
open QuadraticAlgebra
abbrev Ext {A : Type} [CommRing A] (d : A) := QuadraticAlgebra A d 0
def root {A : Type} [CommRing A] (d : A) : Ext d := ⟨0,1⟩

variable {A B : Type} [Field A] [Field B] {x y z u v : A}
def Same (x y : A) : Prop := ∃ t : A, x = y*t^2
infix:50 " ≃₂ " => Same

theorem Same.refl (x : A) : x ≃₂ x := ⟨1,by ring⟩
theorem Same.of_sq (t : A) : t^2 ≃₂ 1 := ⟨t,by ring⟩
theorem Same.symm (h : x ≃₂ y) (hx : x ≠ 0) : y ≃₂ x := by
  obtain ⟨t,rfl⟩ := h
  have ht : t ≠ 0 := by rintro rfl;simp at hx
  exact ⟨1/t,by field_simp⟩
theorem Same.trans (h : x ≃₂ y) (g : y ≃₂ z) : x ≃₂ z := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨s,rfl⟩ := g
  exact ⟨s*t,by ring⟩
theorem Same.mul (h : x ≃₂ y) (g : z ≃₂ v) : x*z ≃₂ y*v := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨s,rfl⟩ := g
  exact ⟨s*t,by ring⟩
theorem Same.map (h : x ≃₂ y) (f : A →+* B) : f x ≃₂ f y := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨f t,by rw [map_mul,map_pow]⟩
theorem Same.div (h : x ≃₂ y) (g : z ≃₂ v) : x/z ≃₂ y/v := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨s,rfl⟩ := g
  exact ⟨t/s,by rw [div_pow,mul_div_mul_comm]⟩
theorem Same.sq (h : x ≃₂ 1) : ∃ t, x = t^2 := by simpa [Same] using h
theorem Same.left (h : x ≃₂ y) : x*y ≃₂ 1 := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t*y,by ring⟩
theorem Same.cancel (h : x*y ≃₂ 1) (hy : y ≠ 0) : x ≃₂ y := by
  obtain ⟨t,ht⟩ := h.sq
  exact ⟨t/y,by rw [div_pow,←ht];field_simp⟩

variable {d : A}
theorem root_sq (d : A) : root d ^2 = algebraMap A (Ext d) d := by
  ext <;> simp [root,sq]
def liftQ (f : A →+* B) (s : B) (hs : s^2 = f d) : Ext d →+* B where
  toFun x := f x.re + f x.im * s
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp;ring
  map_mul' x y := by
    simp
    linear_combination -f x.im * f y.im * hs

@[simp] theorem liftQ_apply (f : A →+* B) (s : B) (hs : s^2 = f d) (x : Ext d) :
    liftQ f s hs x = f x.re + f x.im * s := rfl

lemma qform (x : Ext d) : norm x = x.re^2 - d*x.im^2 := by
  rw [norm_def];ring

lemma descent [CharZero A] [Fact (∀ t : A, t^2 ≠ d+0*t)] (x : Ext d)
    (hx : x ≠ 0) (h : norm x ≃₂ 1) : ∃ a : A, a ≠ 0 ∧ x ≃₂ algebraMap A (Ext d) a := by
  obtain ⟨t,ht⟩ := h.sq
  rw [qform] at ht
  have hit : ∃ w : A, x.re+w ≠ 0 ∧ x.re^2-d*x.im^2=w^2 := by
    by_cases h : x.re+t = 0
    · refine ⟨-t,?_,by rw [neg_sq];exact ht⟩
      intro h'
      have h0 : t = 0 := by linear_combination h / 2 - h' / 2
      have hn : norm x = 0 := by rw [qform,ht,h0];ring
      exact hx (norm_eq_zero_iff_eq_zero.mp hn)
    · exact ⟨t,h,ht⟩
  obtain ⟨w,hw,ht'⟩ := hit
  let a := 2*(x.re+w)
  have ha : a ≠ 0 := mul_ne_zero two_ne_zero hw
  let f := algebraMap A (Ext d)
  refine ⟨a,ha,(x+f w)/f a,?_⟩
  have hf : f a ≠ 0 := fun h => ha (f.injective (h.trans (map_zero f).symm))
  have he : x*f a = (x+f w)^2 := by
    ext <;> simp [f,a,sq] <;> first | ring1 | linear_combination ht'
  change x = f a * _
  rw [div_pow,←he]
  field_simp

abbrev F := Ext (2:ℚ)
instance twoIrr : Fact (∀ x : ℚ, x^2 ≠ 2 + 0*x) := by
  constructor
  intro x hx
  have he : IsSquare ((2:ℕ):ℚ) := ⟨x,by norm_num at hx ⊢;rw [←sq,hx]⟩
  obtain ⟨z,hz⟩ := Rat.isSquare_natCast_iff.mp he
  by_cases h : z ≤ 1 <;> nlinarith

abbrev K := Ext (41:F)
instance irr41 : Fact (∀ x : F, x^2 ≠ 41+0*x) := by
  constructor
  intro x hx
  have hi := congrArg im hx
  have hr := congrArg re hx
  simp [sq] at hi hr
  have aux (j : ℕ) (hj : j = 41 ∨ j = 82) (z : ℚ) (hz : (j:ℚ) = z^2) : False := by
    obtain ⟨n,hn⟩ := Rat.isSquare_natCast_iff.mp (show IsSquare (j:ℚ) from ⟨z,by rw [hz,sq]⟩)
    rcases hj with rfl|rfl
    · by_cases h : n ≤ 6 <;> nlinarith
    · by_cases h : n ≤ 9 <;> nlinarith
  rcases mul_eq_zero.mp (show x.re*x.im = 0 by linarith) with h|h
  · exact aux 82 (Or.inr rfl) (2*x.im) (by norm_num; rw [h] at hr; linarith)
  · exact aux 41 (Or.inl rfl) x.re (by norm_num;rw [h] at hr;linarith)

def s : F := root 2
def inc : F →+* K := algebraMap F K
def S : K := inc s
def r : K := root 41

theorem s_sq : s^2 = 2 := by simp [s,root_sq]
theorem S_sq : S^2 = 2 := by rw [S,←map_pow,s_sq];rw [map_ofNat]
theorem r_sq : r^2 = 41 := by rw [r,root_sq];rw [map_ofNat]

end F82
end

/-! ## Away82 -/

/-! Valuations away from 2 and 41 without a class group computation. -/
noncomputable section
namespace F82
variable {A B : Type} [Field A] [Field B] {p : ℕ} [hp : Fact p.Prime]

def UnitOut (x : A) := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 41 →
    ∀ f : A →+* PadicAlgCl p, ‖f x‖ = 1
def Good (x : A) := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 41 →
    ∀ f : A →+* PadicAlgCl p, ∃ n : ℤ, ‖f x‖ = (p:ℝ)^(2*n)
def Discrete (A : Type) [Field A] := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 41 →
    ∀ f : A →+* PadicAlgCl p, ∀ x, x ≠ 0 → ∃ n : ℤ, ‖f x‖ = (p:ℝ)^n

variable {x y : A}
lemma ppos (p : ℕ) [hp : Fact p.Prime] : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
lemma pNZ (p : ℕ) [Fact p.Prime] : (p:ℝ) ≠ 0 := (ppos p).ne'

lemma pnat {n : ℕ} (hc : p.Coprime n) : ‖(n : PadicAlgCl p)‖ = 1 := by
  rw [←map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.mpr hc

lemma p2 (h : p ≠ 2) : ‖(2:PadicAlgCl p)‖ = 1 :=
  pnat ((Nat.coprime_primes hp.out (by decide : Nat.Prime 2)).mpr h)
lemma p41 (h : p ≠ 41) : ‖(41:PadicAlgCl p)‖ = 1 :=
  pnat ((Nat.coprime_primes hp.out (by decide : Nat.Prime 41)).mpr h)

lemma unitTwo : UnitOut (2:A) := by
  intro p hp h _ f
  rw [map_ofNat,p2 h]
lemma unit41 : UnitOut (41:A) := by
  intro p hp _ h f
  rw [map_ofNat,p41 h]

lemma UnitOut.mul (h : UnitOut x) (g : UnitOut y) : UnitOut (x*y) := by
  intro p hp a b f
  rw [map_mul,norm_mul,h p a b,g p a b,one_mul]
lemma UnitOut.neg (h : UnitOut x) : UnitOut (-x) := by
  intro p hp a b f
  rw [map_neg,norm_neg,h p a b]
lemma UnitOut.good (h : UnitOut x) : Good x := by
  intro p hp a b f
  exact ⟨0,by simp [h p a b f]⟩

lemma Good.mul (h : Good x) (g : Good y) : Good (x*y) := by
  intro p hp a b f
  obtain ⟨m,hm⟩ := h p a b f
  obtain ⟨n,hn⟩ := g p a b f
  exact ⟨m+n,by rw [map_mul,norm_mul,hm,hn,mul_add,zpow_add₀ (pNZ p)]⟩
lemma Good.div (h : Good x) (g : Good y) : Good (x/y) := by
  intro p hp a b f
  obtain ⟨m,hm⟩ := h p a b f
  obtain ⟨n,hn⟩ := g p a b f
  exact ⟨m-n,by rw [map_div₀,norm_div,hm,hn,mul_sub,zpow_sub₀ (pNZ p)]⟩
lemma Good.map (h : Good x) (f : A →+* B) : Good (f x) :=
  fun p _ a b g => h p a b (g.comp f)
lemma Good.neg (h : Good x) : Good (-x) := by
  intro p hp a b f
  rw [map_neg,norm_neg];exact h _ a b f

lemma large_add {u v : PadicAlgCl p} (h : ‖v‖ < ‖u‖) : ‖u+v‖ = ‖u‖ := by
  apply le_antisymm ((IsUltrametricDist.norm_add_le_max u v).trans (max_le le_rfl h.le))
  have he := IsUltrametricDist.norm_add_le_max (u+v) (-v)
  rw [add_neg_cancel_right,norm_neg] at he
  exact (le_max_iff.mp he).resolve_right (not_le_of_gt h)

lemma large_sub {u v : PadicAlgCl p} (h : ‖v‖ < ‖u‖) : ‖u-v‖ = ‖u‖ := by
  rw [sub_eq_add_neg]
  exact large_add (by rwa [norm_neg])

lemma norm_rat (q : ℚ) (hq : q ≠ 0) : ‖(q : PadicAlgCl p)‖ = (p:ℝ)^(-padicValRat p q) := by
  rw [←map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p)),PadicAlgCl.norm_extends,
    Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hq),Padic.valuation_ratCast]

lemma discreteRat : Discrete ℚ := by
  intro p hp _ _ f q hq
  refine ⟨-padicValRat p q,?_⟩
  rw [show f q = (q : PadicAlgCl p) by simp]
  exact norm_rat q hq

variable {d : A} [Fact (∀ t : A, t^2 ≠ d+0*t)]
open QuadraticAlgebra

omit [Fact (∀ t : A, t^2 ≠ d+0*t)] in
lemma decomp (f : Ext d →+* B) (x : Ext d) :
    f x = f (algebraMap A (Ext d) x.re) + f (algebraMap A (Ext d) x.im) * f (root d) := by
  rw [←map_mul,←map_add]
  congr 1
  ext <;> simp [root]

lemma discreteExt (hd : Discrete A) (hu : UnitOut d) : Discrete (Ext d) := by
  intro p hp a b f x hx
  let g := f.comp (algebraMap A (Ext d))
  have hr : ‖f (root d)‖ = 1 := by
    have he : ‖f (root d)‖^2 = 1 := by rw [←norm_pow,←map_pow,root_sq]; exact hu p a b g
    nlinarith [norm_nonneg (f (root d))]
  let u := g x.re
  let v := g x.im*f (root d)
  have he : f x = u+v := decomp f x
  have normu (h : u ≠ 0) : ∃ n : ℤ, ‖u‖ = (p:ℝ)^n :=
    hd p a b g _ (fun e => h (by simp [u,e]))
  have hv : ‖v‖ = ‖g x.im‖ := by simp [v,norm_mul,hr]
  rcases lt_trichotomy ‖u‖ ‖v‖ with h|h|h
  · have hv' : x.im ≠ 0 := fun e => by simp [hv,e] at h;exact (norm_nonneg _).not_gt h
    rw [he,add_comm,large_add h,hv]
    exact hd _ a b g _ hv'
  · have hn : u ≠ 0 := by
      intro h0
      rw [h0,_root_.norm_zero] at h
      have := norm_eq_zero.mp h.symm
      exact hx (f.injective (by rw [he,h0,this,zero_add,map_zero]))
    obtain ⟨n,hn'⟩ := normu hn
    rcases (IsUltrametricDist.norm_add_le_max u v).trans (max_le le_rfl h.ge) |>.eq_or_lt with hh|hh
    · exact ⟨n,by rw [he,hh,hn']⟩
    have hc : ‖u-v‖ = ‖u‖ := by
      rw [show u-v=2*u-(u+v) by ring]
      have ht : ‖(2:PadicAlgCl p)*u‖ = ‖u‖ := by rw [norm_mul,p2 a,one_mul]
      rw [large_sub (by rwa [ht] : ‖u+v‖ < ‖(2:PadicAlgCl p)*u‖),ht]
    obtain ⟨m,hm⟩ := hd _ a b g _ (mt norm_eq_zero_iff_eq_zero.mp hx)
    have hq : f (star x) = u-v := by
      rw [decomp f (star x)]
      simp [u,v,g,sub_eq_add_neg]
    have he' : g (norm x) = f x * f (star x) := by
      simp only [g,RingHom.comp_apply,algebraMap_norm_eq_mul_star,map_mul]
    rw [he',norm_mul,hq,hc,hn'] at hm
    exact ⟨m-n,by rw [zpow_sub₀ (pNZ p),←hm,mul_div_cancel_right₀ _ (zpow_ne_zero _ (pNZ p))]⟩
  · rw [he,large_add h]
    exact normu (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))

lemma discreteF : Discrete F := discreteExt discreteRat unitTwo
lemma discreteK : Discrete K := discreteExt discreteF unit41

end F82
end

/-! ## Good82 -/

noncomputable section
namespace F82
variable {A B : Type} [Field A] [Field B] {x y z : A}
open QuadraticAlgebra

lemma UnitOut.map (h : UnitOut x) (f : A →+* B) : UnitOut (f x) :=
  fun p _ a b g => h p a b (g.comp f)

lemma UnitOut.of_square (h : UnitOut (x^2)) : UnitOut x := by
  intro p hp a b f
  have he := h _ a b f
  rw [map_pow,norm_pow] at he
  nlinarith [norm_nonneg (f x)]

lemma UnitOut.inv (h : UnitOut x) : UnitOut x⁻¹ := by
  intro p hp a b f
  rw [map_inv₀,norm_inv,h p a b,inv_one]

lemma UnitOut.div (h : UnitOut x) (g : UnitOut y) : UnitOut (x/y) := by
  rw [div_eq_mul_inv];exact h.mul g.inv

lemma goodOne : Good (1:A) := by
  intro p hp _ _ f
  exact ⟨0,by simp⟩
lemma goodSq (hd : Discrete A) (hx : x ≠ 0) : Good (x^2) := by
  intro p hp a b f
  obtain ⟨n,hn⟩ := hd _ a b f _ hx
  exact ⟨n,by rw [map_pow,norm_pow,hn,mul_comm (2:ℤ),zpow_mul];norm_num⟩

lemma Good.same (hd : Discrete A) (h : Good x) (hx : x ≠ 0) (he : x ≃₂ y) : Good y := by
  obtain ⟨t,rfl⟩ := he
  have ht : t ≠ 0 := by rintro rfl;simp at hx
  simpa [ht] using h.div (goodSq hd ht)

lemma Good.comap [Fact (∀ t : A, t^2 ≠ x+0*t)] (h : Good (algebraMap A (Ext x) y)) : Good y := by
  intro p hp a b f
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (f x) (by decide : 0 < 2)
  simpa using h p a b (liftQ f s hs)

section
variable {d : A} [Fact (∀ t : A, t^2 ≠ d+0*t)] {w : Ext d}

lemma Good.qnorm (h : Good w) : Good (norm w) := by
  have g := h.map (starRingEnd (Ext d))
  change Good (star w) at g
  have hh := h.mul g
  rw [←algebraMap_norm_eq_mul_star] at hh
  exact Good.comap hh

end

lemma good_curve (hd : Discrete A) {u v : A} (hu : UnitOut u) (hv : UnitOut v)
    (hx : x ≠ 0) (hy : y ≠ 0) (he : y^2 = x*(x-u)*(x-v)) : Good x := by
  intro p hp a b f
  have hh := congrArg (fun z => ‖f z‖) he
  simp only [map_pow,map_mul,map_sub,norm_pow,norm_mul] at hh
  have hxu := hu p a b f
  have hxv := hv p a b f
  rcases lt_trichotomy ‖f x‖ 1 with h|h|h
  · obtain ⟨n,hn⟩ := goodSq hd hy p a b f
    rw [map_pow,norm_pow,hh,norm_sub_rev (f x) (f u),norm_sub_rev (f x) (f v),
      large_sub (h.trans_eq hxu.symm),large_sub (h.trans_eq hxv.symm),hxu,hxv,mul_one,mul_one] at hn
    exact ⟨n,hn⟩
  · exact ⟨0,by simp [h]⟩
  · obtain ⟨n,hn⟩ := goodSq hd (div_ne_zero hy hx) p a b f
    rw [map_pow,norm_pow,map_div₀,norm_div,div_pow,hh,
      large_sub (hxu.trans_lt h),large_sub (hxv.trans_lt h)] at hn
    refine ⟨n,?_⟩
    rw [←hn]
    have := zero_lt_one.trans h
    field_simp

lemma norm_int_le {p : ℕ} [Fact p.Prime] (z : ℤ) : ‖(z : PadicAlgCl p)‖ ≤ 1 := by
  rw [←map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_int_le_one z

lemma good_pair [CharZero A] (hd : Discrete A) (m n : ℤ) (hcop : IsCoprime m n)
    (hc : UnitOut (x-y)) (hx : ∀ p [Fact (Nat.Prime p)], p ≠ 2 → p ≠ 41 →
      ∀ f : A →+* PadicAlgCl p, ‖f x‖ ≤ 1)
    (hy : ∀ p [Fact (Nat.Prime p)], p ≠ 2 → p ≠ 41 →
      ∀ f : A →+* PadicAlgCl p, ‖f y‖ ≤ 1)
    (hz : z ≠ 0) (he : ((m:A) - x*n) * (m-y*n) = z^2) : Good ((m:A)-x*n) := by
  intro p hp a b f
  have hu := hx p a b f
  have hv := hy p a b f
  let q := (m:PadicAlgCl p)-f x*n
  let w := (m:PadicAlgCl p)-f y*n
  have hsub (u v : PadicAlgCl p) : ‖u-v‖ ≤ max ‖u‖ ‖v‖ := by
    simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max u (-v)
  have hle (u : PadicAlgCl p) (h : ‖u‖ ≤ 1) : ‖m-u*n‖ ≤ 1 :=
    (hsub _ _).trans (max_le (norm_int_le _)
      (by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (norm_int_le _)))
  rw [map_sub,map_intCast,map_mul,map_intCast]
  change ∃ k : ℤ, ‖q‖ = (p:ℝ)^(2*k)
  rcases (hle _ hu).eq_or_lt with h|h
  · exact ⟨0,by rw [h];simp⟩
  have hn : ‖(n : PadicAlgCl p)‖ = 1 := by
    by_contra hn
    have hn' := lt_of_le_of_ne (norm_int_le (p:=p) n) hn
    have hm : ‖(m : PadicAlgCl p)‖ < 1 := by
      have hs := IsUltrametricDist.norm_add_le_max q (f x*n)
      rw [show q+f x*n=m by unfold q;ring,norm_mul] at hs
      exact hs.trans_lt (max_lt h ((mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt hn'))
    obtain ⟨c,d,hcd⟩ := hcop
    have heq : (c:PadicAlgCl p)*m+d*n=1 := by exact_mod_cast hcd
    have hh := IsUltrametricDist.norm_add_le_max ((c:PadicAlgCl p)*m) (d*n)
    rw [heq,NormOneClass.norm_one,norm_mul,norm_mul] at hh
    exact (not_lt_of_ge hh) (max_lt
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_int_le _)).trans_lt hm)
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_int_le _)).trans_lt hn'))
  have hw : ‖w‖ = 1 := by
    have hh := hsub w q
    rw [show w-q=f (x-y)*n by rw [map_sub];unfold w q;ring,norm_mul,hc p a b,hn,one_mul] at hh
    exact le_antisymm (hle _ hv) ((le_max_iff.mp hh).resolve_right (not_le_of_gt h))
  obtain ⟨k,hk⟩ := goodSq hd hz p a b f
  rw [←he,map_mul,norm_mul,map_sub,map_intCast,map_mul,map_intCast,map_sub,map_mul,map_intCast,map_intCast] at hk
  change ‖q‖*‖w‖ = _ at hk
  exact ⟨k,by rwa [hw,mul_one] at hk⟩

end F82
end

/-! ## Rational82 -/

namespace F82

lemma good_parity (n : ℕ) (hn : n ≠ 0) (h : Good (n:ℚ)) (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (h41 : p ≠ 41) : Even (n.factorization p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := h _ h2 h41 (Rat.castHom (PadicAlgCl p))
  rw [Rat.coe_castHom,norm_rat _ (by exact_mod_cast hn),padicValRat.of_nat] at hk
  have hh := (zpow_right_strictMono₀ (show (1:ℝ) < p by exact_mod_cast hp.one_lt)).injective hk
  rw [Nat.factorization_def n hp]
  change -(padicValNat p n:ℤ) = 2*k at hh
  exact ⟨(-k).toNat,by omega⟩

def opt {A : Type} [One A] (b : Bool) (x : A) := if b then x else 1

lemma good_nat {n : ℕ} (hn : n ≠ 0) (h : Good (n:ℚ)) :
    ∃ i j : Bool, (n:ℚ) ≃₂ opt i 2 * opt j 41 := by
  let a := n.factorization 2 % 2
  let b := n.factorization 41 % 2
  let m := 2^a * 41^b
  have h2 : Nat.Prime 2 := by decide
  have h41 : Nat.Prime 41 := by decide
  have hm : m ≠ 0 := by unfold m;positivity
  have he : IsSquare (n*m) := by
    apply Nat.isSquare_iff_even_factorization.mpr
    intro p hp
    rw [Nat.factorization_mul hn hm,Finsupp.add_apply]
    unfold m
    rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow,
      Nat.factorization_pow,h2.factorization,h41.factorization,Finsupp.add_apply,
      Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.single_apply,Finsupp.single_apply]
    by_cases h2p : p = 2
    · subst p
      simp [a,Nat.even_iff];omega
    by_cases h41p : p = 41
    · subst p
      simp [b,Nat.even_iff];omega
    simpa [Ne.symm h2p,Ne.symm h41p] using good_parity _ hn h _ hp h2p h41p
  have hs : (n:ℚ) ≃₂ (m:ℚ) := by
    apply Same.cancel _ (by exact_mod_cast hm)
    obtain ⟨t,ht⟩ := he
    exact ⟨t,by rw [one_mul,sq,←Nat.cast_mul,ht,Nat.cast_mul]⟩
  refine ⟨decide (a=1),decide (b=1),?_⟩
  have ha : a ≤ 1 := by unfold a;omega
  have hb : b ≤ 1 := by unfold b;omega
  have he' : (m:ℚ) = opt (decide (a=1)) (2:ℚ) * opt (decide (b=1)) 41 := by
    unfold m
    rcases (show a=0 ∨ a=1 by omega) with e|e <;>
      rcases (show b=0 ∨ b=1 by omega) with f|f <;> norm_num [e,f,opt]
  rwa [←he']

lemma good_rat {q : ℚ} (hq : 0 < q) (h : Good q) : ∃ i j : Bool,
    q ≃₂ opt i 2 * opt j 41 := by
  let n := q.num.toNat * q.den
  have hd : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : (n:ℚ) = q * (q.den:ℚ)^2 := by
    unfold n
    rw [Nat.cast_mul,←Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.le)]
    have he := Rat.num_div_den q
    rw [div_eq_iff hd] at he
    rw [he];ring
  have hn : n ≠ 0 := by rintro h0;rw [h0] at he;have := mul_ne_zero hq.ne' (pow_ne_zero 2 hd);simp_all
  have hg : Good (n:ℚ) := he.symm ▸ h.mul (goodSq discreteRat hd)
  obtain ⟨i,j,hi⟩ := good_nat hn hg
  exact ⟨i,j,Same.trans (Same.symm (show (n:ℚ) ≃₂ q from ⟨_,he⟩) (by exact_mod_cast hn)) hi⟩

lemma lift_good_rat {q : ℚ} (hq : 0 < q) (h : Good q) :
    (q:K) ≃₂ 1 := by
  obtain ⟨i,j,hi⟩ := good_rat hq h
  have hg := hi.map (Rat.castHom K)
  rw [map_mul] at hg
  apply hg.trans
  have h₁ : Rat.castHom K (opt i 2) ≃₂ 1 := by
    cases i with
    | false => simp [opt];exact Same.refl _
    | true => exact ⟨S,by simp [opt,S_sq]⟩
  have h₂ : Rat.castHom K (opt j 41) ≃₂ 1 := by
    cases j with
    | false => simp [opt];exact Same.refl _
    | true => exact ⟨r,by simp [opt,r_sq]⟩
  simpa using h₁.mul h₂

end F82

/-! ## Residues82 -/

namespace F82

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

lemma test32 : ∀ m n : ZMod 32, 16*m≠0 →
    (∃ u, u^2=4*m^2-13*m*n+8*n^2) → (∃ v, v^2=m^2+7*m*n+2*n^2) →
    (∃ z, z^2=m^2-2*n^2) → n=0 := by decide +kernel

lemma test3 : ∀ m n : ZMod 3, (∃ u, u^2=4*m^2-13*m*n+8*n^2) →
    (∃ v, v^2=m^2+7*m*n+2*n^2) → (∃ z, z^2=2*n^2-m^2) →
    m=0 ∧ n=0 := by decide +kernel

lemma unit_mod {p : ℕ} (x : ℤ) : (x:ZMod p)=0 ↔ (p:ℤ) ∣ x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _

variable {m n u v z : ℤ}
lemma not_both (h : IsCoprime m n) {p : ℕ} (hp : Nat.Prime p) (a : (p:ℤ) ∣ m)
    (b : (p:ℤ) ∣ n) : False :=
  (Nat.prime_iff_prime_int.mp hp).not_isUnit (h.isUnit_of_dvd' a b)

lemma plus_case (h : IsCoprime m n) (hu : u^2=4*m^2-13*m*n+8*n^2)
    (hv : v^2=m^2+7*m*n+2*n^2) (hz : z^2=2*n^2-m^2) : False := by
  obtain ⟨a,b⟩ := test3 m n ⟨u,by simpa only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 3) hu⟩
    ⟨v,by simpa only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 3) hv⟩
    ⟨z,by simpa only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 3) hz⟩
  exact not_both h (by decide : Nat.Prime 3) ((unit_mod _).mp a) ((unit_mod _).mp b)

lemma div32 (h : ¬2 ∣ m) (hu : u^2=4*m^2-13*m*n+8*n^2)
    (hv : v^2=m^2+7*m*n+2*n^2) (hz : z^2=m^2-2*n^2) : 32 ∣ n := by
  have hm : (16:ZMod 32)*m ≠ 0 := by
    intro hh
    have hd : ((16*m:ℤ):ZMod 32) = 0 := by push_cast;exact hh
    rw [unit_mod] at hd
    norm_num at hd
    omega
  have hh := test32 m n hm ⟨u,by simpa only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 32) hu⟩
    ⟨v,by simpa only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 32) hv⟩
    ⟨z,by simpa only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 32) hz⟩
  simpa using (unit_mod _).mp hh

lemma odd_part (n : ℤ) (hn : n ≠ 0) : ∃ k : ℕ, ∃ l : ℤ, ¬2∣l ∧ n=2^k*l := by
  by_cases hd : 2 ∣ n
  · obtain ⟨r,hr⟩ := hd
    obtain ⟨k,l,hl,hk⟩ := odd_part r (fun e => hn (by rw [hr,e,mul_zero]))
    exact ⟨k+1,l,hl,by rw [hr,hk,pow_succ',mul_assoc]⟩
  exact ⟨0,n,hd,by simp⟩
termination_by n.natAbs
decreasing_by omega

lemma decomp32 (h : 32∣n) (hn : n≠0) :
    ∃ a : ℕ, 3≤a ∧ ∃ l : ℤ, ¬2∣l ∧ n=4*(2^a*l) := by
  obtain ⟨j,rfl⟩ := h
  obtain ⟨k,l,hl,hk⟩ := odd_part j (right_ne_zero_of_mul hn)
  exact ⟨k+3,by omega,l,hl,by rw [hk,pow_add];ring⟩

lemma orient_u (hm : ¬2 ∣ m) (hn : 32∣n) (hu : u^2=4*m^2-13*m*n+8*n^2)
    (hv : v^2=m^2+7*m*n+2*n^2) :
    v ≠ 0 ∧ ∃ t c : ℤ, t^2=u^2 ∧ ¬2∣c ∧ t+2*m=4*c := by
  obtain ⟨k,hk⟩ := hn
  have ho : m%2=1 := by omega
  have hmod : (m:ZMod 8)^2=1 := by
    obtain ⟨a,ha⟩ : ∃ a, m=1+2*a := ⟨m/2,by omega⟩
    rw [ha];push_cast
    exact (by decide : ∀ x : ZMod 8, (1+2*x)^2=1) a
  have hu' := congrArg (Int.cast : ℤ → ZMod 8) hu
  have hv' := congrArg (Int.cast : ℤ → ZMod 8) hv
  rw [hk] at hu' hv'
  push_cast at hu' hv'
  rw [hmod,show (32:ZMod 8)=0 by decide] at hu' hv'
  simp only [zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero,mul_one] at hu' hv'
  have hvn : v ≠ 0 := fun e => by rw [e] at hv';norm_num at hv';exact (by decide : (0:ZMod 8) ≠ 1) hv'
  have hd : (u:ZMod 8)=2 ∨ (u:ZMod 8)=6 :=
    (by decide : ∀ y : ZMod 8, y^2=4 → y=2 ∨ y=6) _ hu'
  have ho' : 4 ∣ u-2 := by
    rcases hd with he|he
    · have hh : ((u-2:ℤ):ZMod 8)=0 := by push_cast;rw [he,sub_self]
      rw [unit_mod] at hh;norm_num at hh;omega
    · have hh : ((u-6:ℤ):ZMod 8)=0 := by push_cast;rw [he,sub_self]
      rw [unit_mod] at hh;norm_num at hh;omega
  refine ⟨hvn,?_⟩
  by_cases h : 8∣u+2*m
  · exact ⟨-u,(-u+2*m)/4,neg_sq _,by omega,by omega⟩
  exact ⟨u,(u+2*m)/4,rfl,by omega,by omega⟩
end F82

/-! ## Conic82 -/

namespace F82

variable {a b c L z : ℤ}
lemma oddCoprime (ha : ¬ 2 ∣ a) : IsCoprime a 2 := by
  obtain ⟨k,hk⟩ : ∃ k, a=1+2*k := ⟨a/2,by omega⟩
  exact ⟨1,-k,by rw [hk];ring⟩

lemma split_square (ha : 0≤a) (hc : IsCoprime a b) (he : a*b=c^2) :
    ∃ m : ℤ, 0≤m ∧ a=m^2 := by
  have hg : IsUnit (gcd a.natAbs b.natAbs) := by
    have h := (Int.isCoprime_iff_nat_coprime.mp hc).gcd_eq_one
    rw [Nat.isUnit_iff];exact h
  have h := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_pow] at h
  obtain ⟨m,hm⟩ := exists_eq_pow_of_mul_eq_pow hg h
  refine ⟨m,by omega,?_⟩
  have h' := congrArg (Nat.cast : ℕ → ℤ) hm
  rwa [Int.natAbs_of_nonneg ha,Nat.cast_pow] at h'

lemma factor_pair (ha : 0≤a) (hb : 0≤b) (hc : IsCoprime a b)
    (ho : ¬2∣a) (he : a*b=2*L^2) :
    ∃ m n : ℤ, 0<m ∧ ¬2∣m ∧ IsCoprime m n ∧ a=m^2 ∧ b=2*n^2 ∧ L=m*n := by
  have hd : 2∣b := by
    obtain ⟨x,y,hxy⟩ := oddCoprime ho
    exact ⟨x*L^2+y*b,by linear_combination x*he-b*hxy⟩
  obtain ⟨w,hw⟩ := hd
  have hw' : 0≤w := by omega
  have h : a*w=L^2 := by rw [hw] at he;linarith
  have co := hc.of_isCoprime_of_dvd_right (show w∣b from ⟨2,by rw [hw,mul_comm]⟩)
  obtain ⟨m,hm,hm'⟩ := split_square ha co h
  obtain ⟨n,_,hn⟩ := split_square hw' co.symm (by rw [mul_comm,h])
  have hd' : m ∣ a := by rw [hm',sq];exact dvd_mul_right _ _
  have hg : IsCoprime m n := (co.of_isCoprime_of_dvd_left hd').of_isCoprime_of_dvd_right
    (by rw [hn,sq];exact dvd_mul_right _ _)
  have he' : ¬2∣m := fun hh => ho (hh.trans hd')
  have hp : 0<m := by omega
  rw [hm',hn,←mul_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with h|h
  · exact ⟨m,n,hp,he',hg,hm',by rw [hw,hn],h⟩
  · exact ⟨m,-n,hp,he',hg.neg_right,hm',by rw [hw,hn,neg_sq],by rw [h,mul_neg]⟩

lemma conic (ha : 0<a) (ho : ¬2∣a) (hc : IsCoprime a L) (he : a^2-8*L^2=z^4) :
    ∃ m n : ℤ, 0<m ∧ ¬2∣m ∧ IsCoprime m n ∧ a=m^2+2*n^2 ∧ L=m*n ∧
      (z^2=m^2-2*n^2 ∨ z^2=2*n^2-m^2) := by
  have hl : z^2 ≤ a := by nlinarith [sq_nonneg L,sq_nonneg z]
  have hz : ¬2∣z^2 := by
    intro hh
    apply ho
    have hp : Prime (2:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 2)
    apply hp.dvd_of_dvd_pow (n:=2)
    obtain ⟨q,hq⟩ := hh
    exact ⟨4*L^2+2*q^2,by linear_combination he+(z^2+2*q)*hq⟩
  obtain ⟨x,y,hx,hy⟩ : ∃ x y : ℤ, 2*x=a+z^2 ∧ 2*y=a-z^2 :=
    ⟨(a+z^2)/2,(a-z^2)/2,by omega,by omega⟩
  have hs : a=x+y := by omega
  have hd : z^2=x-y := by omega
  have hxy : x*y=2*L^2 := by
    rw [hs,show z^4=(z^2)^2 by ring] at he
    rw [hd] at he;linarith
  have cc : IsCoprime a (2*L^2) := (oddCoprime ho).mul_right hc.pow_right
  rw [←hxy,hs] at cc
  have cx := cc.of_isCoprime_of_dvd_right (dvd_mul_right x y)
  have co : IsCoprime x y := by
    obtain ⟨u,v,hu⟩ := cx
    exact ⟨u+v,u,by linear_combination hu⟩
  have hz0 := sq_nonneg z
  by_cases h : 2 ∣ x
  · obtain ⟨m,n,hm,hm',g,h1,h2,h3⟩ :=
      factor_pair (a:=y) (by omega) (by omega) co.symm (by omega) (by rw [mul_comm,hxy])
    exact ⟨m,n,hm,hm',g,by rw [hs,h1,h2,add_comm],h3,Or.inr (by rw [hd,h1,h2])⟩
  obtain ⟨m,n,hm,hm',g,h1,h2,h3⟩ := factor_pair (by omega) (by omega) co h hxy
  exact ⟨m,n,hm,hm',g,by rw [hs,h1,h2],h3,Or.inl (by rw [hd,h1,h2])⟩
end F82

/-! ## Reduction82 -/

/-! Arithmetic reduction to coprime triples. -/
namespace F82

variable {x y z : ℤ}

def Pattern (x y z : ℤ) : Prop :=
  (|x|=|z| ∧ |y|=3*|z|) ∨ (|x|=3*|z| ∧ |y|=|z|)

lemma scale {a : ℤ} (h : Pattern x y z) : Pattern (a*x) (a*y) (a*z) := by
  unfold Pattern at *
  simp only [abs_mul]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · left;rw [h1,h2,mul_left_comm];simp
  · right;rw [h1,h2,mul_left_comm];simp

lemma odd_xy (h : x^4+y^4=82*z^4) (hc : IsCoprime x y) : ¬2∣x ∧ ¬2∣y := by
  have hu : ¬(2:ℤ)∣x ∨ ¬(2:ℤ)∣y := by
    by_contra! hh
    exact Int.prime_two.not_isUnit (hc.isUnit_of_dvd' hh.1 hh.2)
  constructor
  · intro a
    have h4 : 2 ∣ x^4 := a.trans (dvd_pow_self _ (by decide : 4≠0))
    exact hu.elim (fun h => h a) (fun hy => hy (Int.prime_two.dvd_of_dvd_pow (by omega : 2∣y^4)))
  · intro b
    have h4 : 2 ∣ y^4 := b.trans (dvd_pow_self _ (by decide : 4≠0))
    exact hu.elim (fun hx => hx (Int.prime_two.dvd_of_dvd_pow (by omega : 2∣x^4))) (fun h => h b)

def oriented (x y : ℤ) := 3*(x^2+y^2)-10*(x*y)

lemma sign41 (h : x^4+y^4=82*z^4) : 41 ∣ oriented x y ∨ 41 ∣ oriented x (-y) := by
  have hp : Prime (41:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 41)
  apply hp.dvd_or_dvd
  exact ⟨18*z^4-2*x^2*y^2,by unfold oriented;linear_combination 9*h⟩

lemma copSP (hc : IsCoprime x y) : IsCoprime (x^2+y^2) (x*y) := by
  have hx : IsCoprime (x^2+y^2) x := by
    rw [add_comm,sq x]
    exact (hc.symm.pow_left).add_mul_left_left x
  have hy : IsCoprime (x^2+y^2) y := by
    rw [sq y];exact hc.pow_left.add_mul_left_left y
  exact hx.mul_right hy

lemma arith (h : x^4+y^4=82*z^4) (hc : IsCoprime x y) (hd : 41∣oriented x y) :
    ∃ A L u v : ℤ, 0<A ∧ ¬2∣A ∧ IsCoprime A L ∧
      x^2+y^2=10*A-12*L ∧ x*y=3*A-20*L ∧
      u^2=4*A-13*L ∧ v^2=A+7*L ∧ A^2-8*L^2=z^4 := by
  obtain ⟨hx,hy⟩ := odd_xy h hc
  unfold oriented at hd
  obtain ⟨p,hp⟩ : ∃ p, x=1+2*p := ⟨x/2,by omega⟩
  obtain ⟨q,hq⟩ : ∃ q, y=1+2*q := ⟨y/2,by omega⟩
  have h4 : 4 ∣ 3*(x^2+y^2)-10*(x*y) :=
    ⟨-1-2*p-2*q+3*p^2+3*q^2-10*p*q,by rw [hp,hq];ring⟩
  obtain ⟨L,hL⟩ : ∃ L, 3*(x^2+y^2)-10*(x*y)=164*L :=
    ⟨(3*(x^2+y^2)-10*(x*y))/164,by omega⟩
  obtain ⟨A,hA⟩ : ∃ A, 5*(x^2+y^2)-3*(x*y)=41*A :=
    ⟨(5*(x^2+y^2)-3*(x*y))/41,by omega⟩
  have hS : x^2+y^2=10*A-12*L := by linarith
  have hP : x*y=3*A-20*L := by linarith
  have ha : 0<A := by
    have hx' : x≠0 := by omega
    nlinarith [sq_pos_of_ne_zero hx',sq_nonneg (x-y),sq_nonneg y]
  have ho : ¬2 ∣ A := by
    intro he
    have hxy : 2∣x*y := by omega
    exact (Int.prime_two.dvd_or_dvd hxy).elim hx hy
  have hl : IsCoprime A L := by
    obtain ⟨r,t,hg⟩ := copSP hc
    rw [hS,hP] at hg
    exact ⟨10*r+3*t,-12*r-20*t,by linear_combination hg⟩
  obtain ⟨u,hu⟩ : ∃ u, x+y=2*u := ⟨(x+y)/2,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, x-y=2*v := ⟨(x-y)/2,by omega⟩
  refine ⟨A,L,u,v,ha,ho,hl,hS,hP,?_,?_,?_⟩
  · have hh := congrArg (·^2) hu
    nlinarith
  · have hh := congrArg (·^2) hv
    nlinarith
  · have hh : (x^2+y^2)^2-2*(x*y)^2=82*z^4 := by linear_combination h
    rw [hS,hP] at hh;linarith

lemma pattern_of {A : ℤ} (hs : x^2+y^2=10*A) (hp : x*y=3*A) (ha : A=z^2) :
    Pattern x y z := by
  have hf : (3*x-y)*(x-3*y)=0 := by linear_combination 3*hs-10*hp
  rw [ha] at hs
  rcases mul_eq_zero.mp hf with h|h
  · have he : y=3*x := by linarith
    rw [he] at hs
    have hh := (sq_eq_sq_iff_abs_eq_abs x z).mp (by linarith)
    exact Or.inl ⟨hh,by rw [he,abs_mul,hh];norm_num⟩
  · have he : x=3*y := by linarith
    rw [he] at hs
    have hh := (sq_eq_sq_iff_abs_eq_abs y z).mp (by linarith)
    exact Or.inr ⟨by rw [he,abs_mul,hh];norm_num,hh⟩
end F82

/-! ## Chord82 -/

/-! Rational formulas in the chart t = -x/y, w = -1/y. -/
noncomputable section
namespace F82
section
variable {x y u v X Y m n d b : K}
def tc (x y : K) := -x/y
def wc (y : K) := -1/y
def numerator (d b t w q : K) := t^2+t*q+q^2+d*(t+q)*w+b*w^2
def denominator (d b q w z : K) := 1-(d*q^2+b*q*(w+z))
def divisor (d b l : K) := 1+(d*l+b*l^2)

lemma chart_eq (hy : y ≠ 0) (h : y^2=x^3+d*x^2+b*x) :
    wc y = tc x y^3+d*tc x y^2*wc y+b*tc x y*wc y^2 := by
  unfold wc tc
  field_simp
  linear_combination -h

lemma line_chart (hy : y ≠ 0) (h : y=m*x+n) :
    m*tc x y+n*wc y = -1 := by
  unfold tc wc
  field_simp
  linear_combination h

lemma den_relation (hy : y ≠ 0) (hv : v ≠ 0) (h : y^2=x^3+d*x^2+b*x) (g : v^2=u^3+d*u^2+b*u)
    (hm : y=m*x+n) (hn : v=m*u+n)
    (he : x=u → y=v → m*(2*y)=3*x^2+2*d*x+b)
    (hd : denominator d b (tc u v) (wc y) (wc v) ≠ 0) :
    m*denominator d b (tc u v) (wc y) (wc v) + n*numerator d b (tc x y) (wc y) (tc u v) = 0 := by
  have hh : (wc y-wc v)*denominator d b (tc u v) (wc y) (wc v) =
      (tc x y-tc u v)*numerator d b (tc x y) (wc y) (tc u v) := by
    unfold denominator numerator
    linear_combination chart_eq hy h - chart_eq hv g
  by_cases ht : tc x y=tc u v
  · rw [ht,sub_self,zero_mul] at hh
    have hw := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hd)
    have hy' : y=v := by
      unfold wc at hw;field_simp at hw;linear_combination hw
    rw [←hy'] at ht he ⊢
    have hx : x=u := by
      unfold tc at ht;field_simp at ht;linear_combination -ht
    subst u
    have hs := he rfl rfl
    rw [show n = y-m*x by rw [hm];ring]
    unfold denominator numerator tc wc
    field_simp
    linear_combination 3*m*h-y*hs
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
  linear_combination denominator d b (tc u v) (wc y) (wc v) *
    (line_chart hy hm - line_chart hv hn) - n*hh

theorem chart_vieta (hy : y ≠ 0) (hv : v ≠ 0) (hn : n ≠ 0)
    (h1 : x+u+X=m^2-d) (h2 : x*u+x*X+u*X+2*m*n=b) (h3 : x*u*X=n^2)
    (ey : y=m*x+n) (ev : v=m*u+n) (eY : -Y=m*X+n)
    (hd : divisor d b (-m/n) ≠ 0) :
    Y ≠ 0 ∧
    tc X Y = tc x y + tc u v + (d+2*b*(-m/n))*(-1/n) / divisor d b (-m/n) ∧
    wc Y = (-m/n)*tc X Y - (-1/n) := by
  have eq1 : y*v*(-Y)=n^3*divisor d b (-m/n) := by
    rw [ey,ev,eY]
    have he : n^3*divisor d b (-m/n) = n*(n^2-d*m*n+b*m^2) := by
      unfold divisor;field_simp;ring
    rw [he];linear_combination m^3*h3 + m^2*n*h2 + m*n^2*h1
  have nY : Y ≠ 0 := by
    intro h
    apply mul_ne_zero (pow_ne_zero 3 hn) hd
    rw [←eq1,h,neg_zero,mul_zero]
  refine ⟨nY,?_,?_⟩
  · have eq2 : x*v*(-Y)+u*y*(-Y)+X*y*v=n*(2*m*b-d*n) := by
      rw [ey,ev,eY]
      linear_combination 3*m^2*h3 + 2*m*n*h2+n^2*h1
    rw [←sub_eq_iff_eq_add',eq_div_iff hd]
    apply mul_left_cancel₀ (pow_ne_zero 3 hn)
    rw [mul_left_comm,←eq1]
    unfold tc;field_simp
    linear_combination eq2
  · unfold tc wc
    field_simp;linear_combination eY
end
end F82
end

/-! ## Positive82 -/

noncomputable section
namespace F82
open QuadraticAlgebra
variable {A B : Type} [Field A] [Field B] {x y : A}
def Pos (x : A) := ∀ f : A →+* ℝ, 0 < f x

lemma Pos.map (h : Pos x) (f : A →+* B) : Pos (f x) := fun g => h (g.comp f)
lemma Pos.mul (h : Pos x) (g : Pos y) : Pos (x*y) :=
  fun f => by rw [map_mul]; exact mul_pos (h f) (g f)
lemma Pos.div (h : Pos x) (g : Pos y) : Pos (x/y) :=
  fun f => by rw [map_div₀]; exact div_pos (h f) (g f)
lemma Pos.same (h : Pos x) (he : x ≃₂ y) : Pos y := by
  obtain ⟨t,rfl⟩ := he
  intro f
  have hh := h f
  rw [map_mul,map_pow] at hh
  exact pos_of_mul_pos_left hh (sq_nonneg _)
lemma Pos.ne (h : Pos x) (f : A →+* ℝ) : x ≠ 0 := fun e => (h f).ne' (by rw [e,map_zero])

def emb (d : A) (f : A →+* ℝ) (h : Pos d) :=
  liftQ f (Real.sqrt (f d)) (Real.sq_sqrt (h f).le)

variable {d : A} [Fact (∀ t : A, t^2 ≠ d+0*t)] {w : Ext d}
lemma Pos.comap (hd : Pos d) (h : Pos (algebraMap A (Ext d) x)) : Pos x := by
  intro f
  simpa [emb] using h (emb d f hd)
lemma Pos.qnorm (hd : Pos d) (h : Pos w) : Pos (norm w) := by
  apply Pos.comap hd
  rw [algebraMap_norm_eq_mul_star]
  exact h.mul (h.map (starRingEnd _))

lemma same_norm_lift [CharZero A] (hd : Pos d) (hdisc : Discrete (Ext d))
    (v : Ext d) (hw : Pos w) (hv : Pos v) (hw' : Good w) (hv' : Good v)
    (hne : w ≠ 0) (hne' : v ≠ 0)
    (hn : norm w ≃₂ norm v) :
    ∃ a : A, Pos a ∧ Good a ∧ w ≃₂ v * algebraMap A (Ext d) a := by
  obtain ⟨t,ht⟩ := hn
  have h : norm (w/v) ≃₂ 1 := by
    refine ⟨t,?_⟩
    apply mul_right_cancel₀ (mt norm_eq_zero_iff_eq_zero.mp hne')
    rw [←map_mul,div_mul_cancel₀ _ hne',ht,one_mul,mul_comm]
  have he := div_ne_zero hne hne'
  obtain ⟨x,_,hx⟩ := descent _ he h
  refine ⟨x,Pos.comap hd ((hw.div hv).same hx),
    Good.comap (Good.same hdisc (hw'.div hv') he hx),?_⟩
  obtain ⟨u,hu⟩ := hx
  rw [div_eq_iff hne'] at hu
  exact ⟨u,by rw [hu];ring⟩

lemma opt_pos (h : Pos x) (b : Bool) : Pos (opt b x) := by
  cases b <;> simp [opt]
  · intro f;simp
  · exact h

lemma opt_unit (h : UnitOut x) (b : Bool) : UnitOut (opt b x) := by
  cases b <;> simp [opt]
  · intro p hp a b f;simp
  · exact h

lemma opt_map (f : A →+* B) (b : Bool) (x : A) : f (opt b x) = opt b (f x) := by
  cases b <;> simp [opt]

lemma pos2 : Pos (2:A) := by intro f;rw [map_ofNat];norm_num
lemma pos41 : Pos (41:A) := by intro f;rw [map_ofNat];norm_num

def fReal := emb 2 (Rat.castHom ℝ) pos2
def kReal := emb 41 fReal pos41
def a2 : F := ⟨2,1⟩
def gam : F := ⟨13,8⟩

lemma good_integral_norm {x : Ext d} (hu : UnitOut (norm x))
    (hx : ∀ p [Fact p.Prime], p ≠ 2 → p ≠ 41 → ∀ f : Ext d →+* PadicAlgCl p, ‖f x‖ ≤ 1) :
    UnitOut x := by
  intro p hp a b f
  have h := hu p a b (f.comp (algebraMap A (Ext d)))
  rw [RingHom.comp_apply,algebraMap_norm_eq_mul_star,map_mul,norm_mul] at h
  have hle := hx _ a b (f.comp (starRingEnd _))
  change ‖f (star x)‖ ≤ 1 at hle
  exact le_antisymm (hx _ a b f) (h ▸ mul_le_of_le_one_right (norm_nonneg _) hle)

lemma nA : norm a2 = 2 := by norm_num [a2,qform]
lemma nG : norm gam = 41 := by norm_num [gam,qform]
lemma a2_eq : a2 = 2+s := by ext <;> norm_num [a2,s,root]
lemma gam_eq : gam = 13+8*s := by ext <;> norm_num [gam,s,root]

lemma posA : Pos a2 := by
  intro f
  have hs : f s^2 = 2 := by rw [←map_pow,s_sq,map_ofNat]
  rw [a2_eq,map_add,map_ofNat];nlinarith
lemma posG : Pos gam := by
  intro f
  have hs : f s^2 = 2 := by rw [←map_pow,s_sq,map_ofNat]
  rw [gam_eq,map_add,map_mul,map_ofNat,map_ofNat];nlinarith

lemma unit_s : UnitOut s := UnitOut.of_square (by rw [s_sq];exact unitTwo)
lemma unit_r : UnitOut r := UnitOut.of_square (by rw [r_sq];exact unit41)
lemma unit_S : UnitOut S := unit_s.map inc

lemma normN (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 := by
  simpa using norm_int_le (p:=p) n

lemma unitA : UnitOut a2 := by
  apply good_integral_norm (by rw [nA];exact unitTwo)
  intro p hp a b f
  rw [a2_eq,map_add,map_ofNat]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (p2 a).le (unit_s p a b f).le)
lemma unitG : UnitOut gam := by
  apply good_integral_norm (by rw [nG];exact unit41)
  intro p hp a b f
  rw [gam_eq,map_add,map_mul,map_ofNat,map_ofNat]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_mul,unit_s p a b, mul_one]
  exact max_le (normN p 13) (normN p 8)

theorem classesF (x : F) (hx : Pos x) (h : Good x) :
    ∃ i j k : Bool, x ≃₂ (opt i a2 * opt j gam)*opt k 41 := by
  have hn : 0 < norm x := by simpa using (Pos.qnorm pos2 hx) (Rat.castHom ℝ)
  obtain ⟨i,j,he⟩ := good_rat hn h.qnorm
  let v := opt i a2 * opt j gam
  have hv : Pos v := (opt_pos posA _).mul (opt_pos posG _)
  have hv' : Good v := ((opt_unit unitA _).mul (opt_unit unitG _)).good
  have hnv : norm x ≃₂ norm v := by
    unfold v
    rw [map_mul]
    cases i <;> cases j <;> simpa [opt,nA,nG] using he
  obtain ⟨q,hq,hq',hr⟩ := same_norm_lift pos2 discreteF v hx hv h hv'
    (hx.ne fReal) (hv.ne fReal) hnv
  obtain ⟨b,c,hbc⟩ := good_rat (show 0 < q by simpa using hq (Rat.castHom ℝ)) hq'
  have hqc := hbc.map (algebraMap ℚ F)
  rw [map_mul,opt_map,opt_map,map_ofNat,map_ofNat] at hqc
  have hh : opt b (2:F) ≃₂ 1 := by
    cases b
    · exact Same.refl 1
    · exact ⟨s,by simp [opt,s_sq]⟩
  refine ⟨i,j,c,hr.trans ((Same.refl v).mul (hqc.trans ?_))⟩
  simpa only [one_mul] using hh.mul (Same.refl (opt c (41:F)))

end F82
end

/-! ## Local82 -/

/-! Local rings and reduction maps. -/
noncomputable section
namespace F82
open QuadraticAlgebra
variable {p : ℕ} [hp : Fact p.Prime]
instance prime41 : Fact (Nat.Prime 41) := ⟨by decide⟩

abbrev O (p : ℕ) [Fact p.Prime] := Ext (p:ℤ_[p])
def piO (p : ℕ) [Fact p.Prime] : O p := root (p:ℤ_[p])
def co (p : ℕ) [Fact p.Prime] := algebraMap ℤ_[p] (O p)

lemma pi_sq (p : ℕ) [Fact p.Prime] : piO p ^2 = (p:O p) := by
  ext <;> simp [piO,root,sq]

lemma modzero {a : ℤ_[p]} : PadicInt.toZMod a = 0 ↔ (p:ℤ_[p]) ∣ a := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
lemma modunit {a : ℤ_[p]} : IsUnit a ↔ PadicInt.toZMod a ≠ 0 := by
  rw [←IsLocalRing.notMem_maximalIdeal,←PadicInt.ker_toZMod,RingHom.mem_ker]

def red (p : ℕ) [Fact p.Prime] : O p →+* ZMod p where
  toFun x := PadicInt.toZMod x.re
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := by simp

lemma red_co (a : ℤ_[p]) : red p (co p a) = PadicInt.toZMod a := rfl
lemma red_pi : red p (piO p) = 0 := by simp [red,piO,root]
lemma unit_iff {x : O p} : IsUnit x ↔ red p x ≠ 0 := by
  rw [isUnit_iff_norm_isUnit,modunit]
  change _ ↔ PadicInt.toZMod x.re ≠ 0
  simp [norm_def]
lemma dvd_pi {x : O p} : piO p ∣ x ↔ red p x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩;rw [map_mul,red_pi,zero_mul]
  intro h
  obtain ⟨a,ha⟩ := modzero.mp (show PadicInt.toZMod x.re = 0 from h)
  refine ⟨⟨x.im,a⟩,?_⟩
  ext <;> simp [piO,root,ha]

lemma onorm (x : O p) : norm x = x.re^2 - (p:ℤ_[p])*x.im^2 := by rw [norm_def];ring
lemma onorm_nz {x : O p} (h : x ≠ 0) : norm x ≠ 0 := by
  rw [onorm,sub_ne_zero]
  intro he
  by_cases hi : x.im = 0
  · have hr : x.re = 0 := by simpa [hi] using he
    exact h (by ext <;> simp [hr,hi])
  have hc := congrArg PadicInt.valuation he
  rw [PadicInt.valuation_pow,PadicInt.valuation_mul (NeZero.ne _) (pow_ne_zero _ hi),
    PadicInt.valuation_p,PadicInt.valuation_pow] at hc
  omega

instance domO : IsDomain (O p) := by
  let _ : NoZeroDivisors (O p) := ⟨by
    intro x y he
    by_contra! h
    exact mul_ne_zero (onorm_nz h.1) (onorm_nz h.2) (by rw [←map_mul,he,QuadraticAlgebra.norm_zero])⟩
  exact NoZeroDivisors.to_isDomain _

lemma pi_nz : piO p ≠ 0 := fun e => by
  have h := congrArg im e
  simp [piO,root] at h

lemma factorO (x : O p) (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ u : O p, IsUnit u ∧ x = piO p ^ n * u := by
  by_cases hu : IsUnit x
  · exact ⟨0,x,hu,by simp⟩
  obtain ⟨y,hy⟩ := dvd_pi.mpr (not_not.mp (mt unit_iff.mpr hu))
  have hny : y ≠ 0 := fun h => hx (by rw [hy,h,mul_zero])
  have hlt : (norm y).valuation < (norm x).valuation := by
    have he : norm (piO p) = -(p:ℤ_[p]) := by simp [onorm,piO,root]
    have hn (z : ℤ_[p]) : (-z).valuation = z.valuation := by
      have hh := congrArg PadicInt.valuation (neg_sq z)
      rw [PadicInt.valuation_pow,PadicInt.valuation_pow] at hh;omega
    rw [hy,map_mul,he,neg_mul,hn,
      PadicInt.valuation_mul (NeZero.ne _) (onorm_nz hny),PadicInt.valuation_p]
    omega
  obtain ⟨n,u,hu,he⟩ := factorO y hny
  exact ⟨n+1,u,hu,by rw [hy,he,pow_succ'];ring⟩
termination_by (norm x).valuation

abbrev L (p : ℕ) [Fact p.Prime] := FractionRing (O p)
def jO (p : ℕ) [Fact p.Prime] := algebraMap (O p) (L p)
lemma j_inj : Function.Injective (jO p) := IsFractionRing.injective _ _
@[simp] lemma j_zero {x : O p} : jO p x = 0 ↔ x = 0 := by
  rw [←map_zero (jO p),j_inj.eq_iff]
lemma j_nz {x : O p} (h : x ≠ 0) : jO p x ≠ 0 := mt j_zero.mp h

lemma coprime_rep (x : L p) :
    ∃ a b : O p, b ≠ 0 ∧ (IsUnit a ∨ IsUnit b) ∧ x * jO p b = jO p a := by
  by_cases hx : x = 0
  · exact ⟨0,1,one_ne_zero,Or.inr isUnit_one,by simp [hx]⟩
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (O p) x
  have hb' := nonZeroDivisors.ne_zero hb
  change jO p a / jO p b = x at he
  have ha : a ≠ 0 := fun h => hx (by rw [←he,h,map_zero,zero_div])
  rw [div_eq_iff (j_nz hb'),eq_comm] at he
  obtain ⟨n,u,hu,rfl⟩ := factorO _ ha
  obtain ⟨m,v,hv,rfl⟩ := factorO _ hb'
  by_cases h : n ≤ m
  · refine ⟨u,piO p ^ (m-n)*v,mul_ne_zero (pow_ne_zero _ pi_nz) hv.ne_zero,Or.inl hu,?_⟩
    apply mul_left_cancel₀ (j_nz (pow_ne_zero n pi_nz))
    rw [←map_mul,←he,mul_left_comm,←map_mul,←mul_assoc,←pow_add,Nat.add_sub_of_le h]
  · refine ⟨piO p ^ (n-m)*u,v,hv.ne_zero,Or.inr hv,?_⟩
    apply mul_left_cancel₀ (j_nz (pow_ne_zero m pi_nz))
    rw [mul_left_comm,←map_mul,he,←map_mul,←mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]

end F82
end

/-! ## Hensel82 -/

noncomputable section
namespace F82
open Polynomial
variable {p : ℕ} [Fact p.Prime]

lemma simple_root (d b t : ℤ_[p])
    (h0 : PadicInt.toZMod (t^2-b*t-d) = 0)
    (h1 : PadicInt.toZMod (2*t-b) ≠ 0) :
    ∃ u : ℤ_[p], u^2 = d+b*u ∧ PadicInt.toZMod u = PadicInt.toZMod t := by
  let f : ℤ_[p][X] := X^2 - C b * X - C d
  have he (z : ℤ_[p]) : aeval z f = z^2-b*z-d := by simp [f]
  have hd : aeval t (derivative f) = 2*t-b := by simp [f];left;ring
  have hu : ‖2*t-b‖ = 1 := PadicInt.isUnit_iff.mp (modunit.mpr h1)
  have hc : ‖aeval t f‖ < ‖aeval t (derivative f)‖^2 := by
    rw [he,hd,hu,one_pow]
    exact (PadicInt.norm_lt_one_iff_dvd _).mpr (modzero.mp h0)
  obtain ⟨u,he',hg,_⟩ := hensels_lemma hc
  rw [hd,hu] at hg
  rw [he] at he'
  refine ⟨u,by linear_combination he',?_⟩
  rw [← sub_eq_zero, ← map_sub]
  exact modzero.mpr ((PadicInt.norm_lt_one_iff_dvd _).mp hg)

lemma s41exists : ∃ u : ℤ_[41], u^2 = 2 ∧ PadicInt.toZMod u = 17 := by
  simpa [map_ofNat] using (simple_root 2 0 (17:ℤ_[41]) (by simp only [map_sub,map_mul,map_pow,map_zero,map_ofNat];decide) (by simp only [map_sub,map_mul,map_zero,map_ofNat];decide))

lemma alphaExists : ∃ u : ℤ_[2], u^2 = 10+u ∧ PadicInt.toZMod u = 0 := by
  simpa using (simple_root 10 1 (0:ℤ_[2]) (by simp only [map_sub,map_mul,map_pow,map_zero,map_ofNat,map_one];decide) (by simp only [map_sub,map_mul,map_zero,map_ofNat,map_one];decide))

def s41 := s41exists.choose
def alpha2 := alphaExists.choose
lemma s41_sq : s41^2 = 2 := s41exists.choose_spec.1
lemma alpha2_sq : alpha2^2 = 10+alpha2 := alphaExists.choose_spec.1
lemma s41_mod : PadicInt.toZMod s41 = 17 := s41exists.choose_spec.2
lemma alpha2_mod : PadicInt.toZMod alpha2 = 0 := alphaExists.choose_spec.2

def al (i : Bool) := if i then 1-alpha2 else alpha2
lemma al_sq (i : Bool) : al i ^2 = 10+al i := by
  cases i <;> simp only [al,Bool.false_eq_true,↓reduceIte] <;> linear_combination alpha2_sq

def ff (p : ℕ) [Fact p.Prime] (x : O p) (h : x^2=2) : F →+* L p :=
  liftQ (Rat.castHom (L p)) (jO p x) (by rw [←map_pow,h,map_ofNat,map_ofNat])

def fk (p : ℕ) [Fact p.Prime] (x y : O p) (h : x^2=2) (g : y^2=41) : K →+* L p :=
  liftQ (ff p x h) (jO p y) (by rw [←map_pow,g,map_ofNat,map_ofNat])

lemma fkS (x y : O p) (h : x^2=2) (g : y^2=41) :
    fk p x y h g S = jO p x := by simp [fk,S,inc,ff,s,root]
lemma fkr (x y : O p) (h : x^2=2) (g : y^2=41) :
    fk p x y h g r = jO p y := by simp [fk,r,root]

def rho (i : Bool) : O 2 := 2*co 2 (al i)-1
lemma rho_sq (i : Bool) : rho i ^2=41 := by
  have h := congrArg (co 2) (al_sq i)
  rw [map_pow,map_add,map_ofNat] at h
  unfold rho
  linear_combination 4*h

def d2 (i : Bool) := fk 2 (piO 2) (rho i) (by simpa using pi_sq 2) (rho_sq i)

def sig (i : Bool) : ℤ_[41] := if i then -s41 else s41
lemma sig_sq (i : Bool) : sig i ^2=2 := by cases i <;> simp [sig,s41_sq]
lemma sig_mod (i : Bool) : PadicInt.toZMod (sig i) = if i then 24 else 17 := by
  cases i <;> simp [sig,s41_mod] ;decide

def d41 (i : Bool) := fk 41 (co 41 (sig i)) (piO 41)
  (by rw [←map_pow,sig_sq,map_ofNat]) (by simpa using pi_sq 41)

lemma d2S (i : Bool) : d2 i S = jO 2 (piO 2) := fkS .. 
lemma d2r (i : Bool) : d2 i r = jO 2 (rho i) := fkr ..
lemma d41S (i : Bool) : d41 i S = jO 41 (co 41 (sig i)) := fkS ..
lemma d41r (i : Bool) : d41 i r = jO 41 (piO 41) := fkr ..

end F82
end

/-! ## Norm82 -/

noncomputable section
namespace F82
open QuadraticAlgebra

def tau41 : L 41 →+* L 41 :=
  IsFractionRing.lift (g := (jO 41).comp (starRingEnd _))
    (j_inj.comp (star_injective))

lemma tau41j (a : O 41) : tau41 (jO 41 a) = jO 41 (star a) :=
  IsFractionRing.lift_algebraMap _ _

lemma d41star (x : K) : tau41 (d41 false x) = d41 false (star x) := by
  have hp : star (piO 41) = -piO 41 := by ext <;> simp [piO,root]
  have hc : star (co 41 (sig false)) = co 41 (sig false) := by ext <;> simp [co]
  simp [d41,fk,ff,tau41j,hp,hc];ring

lemma redstar {p : ℕ} [Fact p.Prime] (a : O p) : red p (star a) = red p a := by
  simp [red]

theorem normred (x : K) (u : O 41) (h : d41 false (inc (norm x)) = jO 41 u) :
    ∃ z : ZMod 41, z^2 = red 41 u := by
  rw [inc,algebraMap_norm_eq_mul_star,map_mul,←d41star] at h
  obtain ⟨a,b,_,hab,he⟩ := coprime_rep (d41 false x)
  have te := congrArg tau41 he
  rw [map_mul,tau41j,tau41j] at te
  have hh : a * star a = u * (b * star b) := by
    apply j_inj
    rw [map_mul,map_mul,map_mul,←he,←te,←h];ring
  have hr := congrArg (red 41) hh
  simp only [map_mul,redstar,←sq] at hr
  have hb : red 41 b ≠ 0 := by
    rcases hab with ha|hb
    · intro hf
      apply unit_iff.mp ha
      simpa [hf] using hr
    exact unit_iff.mp hb
  exact ⟨red 41 a / red 41 b,by rw [div_pow,hr];field_simp⟩

lemma normred' (x : K) (hx : x ≠ 0) (v : F) (k : Bool)
    (he : norm x ≃₂ v * opt k 41) (u : O 41) (h : d41 false (inc v) = jO 41 u) :
    ∃ z : ZMod 41, z^2 = red 41 u ∨ z^2 = -red 41 u := by
  obtain ⟨t,ht⟩ := he
  have hn : norm x ≠ 0 := mt norm_eq_zero_iff_eq_zero.mp hx
  have ht' : t ≠ 0 := fun e => hn (by simp [ht,e])
  have nt : norm (inc t) = t^2 := norm_algebraMap _
  have hv : norm (x / inc t) = v * opt k 41 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ht')
    rw [←nt,←map_mul,div_mul_cancel₀ _ (show inc t ≠ 0 from fun e => ht' (inc.injective (e.trans (map_zero inc).symm))),ht,nt]
  cases k
  · obtain ⟨z,hz⟩ := normred (x / inc t) u (by simpa [hv,opt] using h)
    exact ⟨z,Or.inl hz⟩
  · have nr : norm r = -41 := by simp [r,root,qform]
    have hnr : r ≠ 0 := fun e => by rw [e,QuadraticAlgebra.norm_zero] at nr;norm_num at nr
    have hv' : norm (x / inc t / r) = -v := by
      apply mul_right_cancel₀ (mt norm_eq_zero_iff_eq_zero.mp hnr)
      rw [←map_mul,div_mul_cancel₀ _ hnr,hv,nr]
      simp [opt]
    obtain ⟨z,hz⟩ := normred (x / inc t / r) (-u) (by rw [hv',map_neg,map_neg,h,map_neg])
    exact ⟨z,Or.inr (by simpa using hz)⟩

set_option maxRecDepth 8000 in
lemma noSq41 : ∀ z : ZMod 41, (z^2 ≠ 19 ∧ z^2 ≠ -19) ∧ (z^2 ≠ 26 ∧ z^2 ≠ -26) := by
  decide +kernel

theorem normClasses (x : K) (h : Pos x) (g : Good x) :
    ∃ i k : Bool, norm x ≃₂ opt i (a2 * gam) * opt k 41 := by
  obtain ⟨i,j,k,he⟩ := classesF _ (Pos.qnorm pos41 h) g.qnorm
  cases i <;> cases j
  · exact ⟨false,k,by simpa [opt] using he⟩
  · simp only [opt,Bool.false_eq_true,↓reduceIte,one_mul] at he
    obtain ⟨z,hz⟩ := normred' x (h.ne kReal) gam k he (13+8*co 41 (sig false))
      (by rw [gam_eq,map_add,map_mul,map_ofNat,map_ofNat,←S,map_add,map_mul,map_ofNat,map_ofNat,
        d41S,map_add,map_mul,map_ofNat,map_ofNat])
    have hv : red 41 (13+8*co 41 (sig false)) = 26 := by
      rw [map_add,map_mul,map_ofNat,map_ofNat,red_co,sig_mod];decide
    rw [hv] at hz
    exact False.elim (hz.elim (noSq41 z).2.1 (noSq41 z).2.2)
  · simp only [opt,Bool.false_eq_true,↓reduceIte,mul_one] at he
    obtain ⟨z,hz⟩ := normred' x (h.ne kReal) a2 k he (2+co 41 (sig false))
      (by rw [a2_eq,map_add,map_ofNat,←S,map_add,map_ofNat,d41S,map_add,map_ofNat])
    rw [map_add,map_ofNat,red_co,sig_mod,show (2:ZMod 41)+(if false then 24 else 17) = 19 from by decide] at hz
    exact False.elim (hz.elim (noSq41 z).1.1 (noSq41 z).1.2)
  · exact ⟨true,k,he⟩

end F82
end

/-! ## Classes82 -/

/-! Totally positive generators from two norm descents. -/
noncomputable section
namespace F82
open QuadraticAlgebra

def alK : K := ⟨⟨1/2,0⟩,⟨1/2,0⟩⟩
def bst : K := 205+32*r
def eta : K := 9+alK*(S-1)
lemma alK2 : 2*alK = 1+r := by
  ext <;> norm_num [alK,r,root]
lemma alKsq : alK^2 = 10+alK := by
  ext <;> norm_num [alK,sq]
lemma nb : norm bst = 41 := by
  rw [qform];ext <;> norm_num [bst,r,root,sq]
lemma neeta : norm eta = a2*gam := by
  rw [qform];ext <;> norm_num [eta,alK,S,inc,s,root,a2,gam,sq]
lemma pos_trace {x : K} (hn : Pos (norm x)) (ht : Pos (x + star x)) : Pos x := by
  intro f
  have h := hn (f.comp inc)
  rw [RingHom.comp_apply,inc,algebraMap_norm_eq_mul_star,map_mul] at h
  have h' := ht f
  rw [map_add] at h'
  rcases mul_pos_iff.mp h with h|h
  · exact h.1
  · linarith [h.1,h.2]
lemma posb : Pos bst := by
  apply pos_trace (by rw [nb];exact pos41)
  have he : bst + star bst = 410 := by ext <;> norm_num [bst,r,root]
  intro f;rw [he,map_ofNat];norm_num
lemma poseta : Pos eta := by
  apply pos_trace (by rw [neeta];exact posA.mul posG)
  have he : eta + star eta = 17+S := by ext <;> norm_num [eta,alK,S,inc,s,root]
  intro f;rw [he,map_add,map_ofNat]
  have hs : f S ^2 = 2 := by rw [←map_pow,S_sq,map_ofNat]
  nlinarith

lemma ub : UnitOut bst := by
  apply good_integral_norm (by rw [nb];exact unit41)
  intro p hp a b f
  rw [bst,map_add,map_mul,map_ofNat,map_ofNat]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_mul,unit_r p a b, mul_one]
  exact max_le (normN p 205) (normN p 32)

lemma ueta : UnitOut eta := by
  apply good_integral_norm (by rw [neeta];exact unitA.mul unitG)
  intro p hp a b f
  have ha : ‖f alK‖ ≤ 1 := by
    have h := congrArg f alK2
    rw [map_mul,map_ofNat,map_add,map_one] at h
    calc
      _ = ‖(2:PadicAlgCl p) * f alK‖ := by rw [norm_mul,p2 a,one_mul]
      _ ≤ 1 := by
        rw [h]
        exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (by simp) (unit_r p a b f).le)
  rw [eta,map_add,map_ofNat,map_mul,map_sub,map_one]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  refine max_le (normN p 9) ?_
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) ha).trans
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (unit_S p a b f).le (by simp))

def rep (i k b c : Bool) : K := (opt i eta * opt k bst) * (opt b (inc a2) * opt c (inc gam))

theorem classesK (x : K) (hx : Pos x) (h : Good x) :
    ∃ i k b c : Bool, x ≃₂ rep i k b c := by
  obtain ⟨i,k,he⟩ := normClasses _ hx h
  let v := opt i eta * opt k bst
  have hv : Pos v := (opt_pos poseta _).mul (opt_pos posb _)
  have hv' : Good v := ((opt_unit ueta _).mul (opt_unit ub _)).good
  have hnv : norm x ≃₂ norm v := by
    unfold v
    rw [map_mul]
    cases i <;> cases k <;> simpa [opt,neeta,nb] using he
  obtain ⟨q,hq,hq',hr⟩ := same_norm_lift pos41 discreteK v hx hv h hv'
    (hx.ne kReal) (hv.ne kReal) hnv
  obtain ⟨b,c,l,hbc⟩ := classesF _ hq hq'
  have hqc := hbc.map inc
  rw [map_mul,map_mul,opt_map,opt_map,opt_map,map_ofNat] at hqc
  have hh : opt l (41:K) ≃₂ 1 := by
    cases l
    · exact Same.refl 1
    · exact ⟨r,by simp [opt,r_sq]⟩
  refine ⟨i,k,b,c,hr.trans ((Same.refl v).mul (hqc.trans ?_))⟩
  simpa only [mul_one] using (Same.refl (opt b (inc a2) * opt c (inc gam))).mul hh
end F82
end

/-! ## Tests82 -/

/-! Local criteria after clearing denominators. -/
noncomputable section
namespace F82
variable {p : ℕ} [Fact p.Prime]
variable {a b c e f : O p} {x : L p}

def Simple (a : O p) : Prop := ¬ piO p ^ 2 ∣ a

lemma no_pi {a : O p} (ha : IsUnit a) : ¬piO p ∣ a := mt dvd_pi.mp (unit_iff.mp ha)

lemma integral {a b : O p} (ha : Simple a) (he : jO p a * x^2 = jO p b) :
    ∃ t : O p, b = a*t^2 := by
  obtain ⟨u,v,_,huv,hx⟩ := coprime_rep x
  have h : a*u^2 = b*v^2 := by
    apply j_inj
    rw [map_mul,map_mul,map_pow,map_pow,←hx,mul_pow,←mul_assoc,he]
  have hv : IsUnit v := by
    by_contra hn
    have hd := dvd_pi.mpr (not_not.mp (mt unit_iff.mpr hn))
    apply ha
    rw [←((huv.resolve_right hn).pow 2).dvd_mul_right (b:=a),h]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _
  obtain ⟨t,ht⟩ := hv.dvd (a:=u)
  refine ⟨t,mul_right_cancel₀ (pow_ne_zero 2 hv.ne_zero) ?_⟩
  rw [←h,ht];ring

lemma norm_rep (v : L p) : ∃ u t : O p, (t = 1 ∨ u = 1) ∧ v * jO p t = jO p u := by
  obtain ⟨a,b,_,h,he⟩ := coprime_rep v
  rcases h with ha|hb
  · obtain ⟨c,hc⟩ := ha.dvd (a:=b)
    refine ⟨1,c,Or.inr rfl,mul_left_cancel₀ (j_nz ha.ne_zero) ?_⟩
    rw [mul_left_comm,←map_mul,←hc,he,map_one,mul_one]
  · obtain ⟨c,hc⟩ := hb.dvd (a:=a)
    refine ⟨c,1,Or.inl rfl,mul_right_cancel₀ (j_nz hb.ne_zero) ?_⟩
    rw [map_one,mul_one,he,hc,map_mul,mul_comm]

def Test (a b c e f : O p) : Prop :=
  ∃ t u v w : O p, (t = 1 ∨ u = 1) ∧
    a*u^2-e*t^2 = b*v^2 ∧ a*u^2-f*t^2 = c*w^2

lemma test_of (ha : x ≃₂ jO p a) (hb : x-jO p e ≃₂ jO p b)
    (hc : x-jO p f ≃₂ jO p c) (bs : Simple b) (cs : Simple c) : Test a b c e f := by
  obtain ⟨y,hy⟩ := ha
  obtain ⟨u,t,hh,he⟩ := norm_rep y
  have ht : x * jO p t ^ 2 = jO p (a*u^2) := by
    rw [hy,mul_assoc,←mul_pow,he,map_mul,map_pow]
  have aux (b e : O p) (h : x-jO p e ≃₂ jO p b) (hs : Simple b) :
      ∃ v : O p, a*u^2-e*t^2 = b*v^2 := by
    obtain ⟨z,hz⟩ := h
    apply integral (x:=z*jO p t) hs
    rw [mul_pow,←mul_assoc,←hz,sub_mul,ht,map_sub,map_mul (jO p) e,map_pow]
  obtain ⟨v,hv⟩ := aux _ _ hb bs
  obtain ⟨w,hw⟩ := aux _ _ hc cs
  exact ⟨t,u,v,w,hh,hv,hw⟩

lemma no_odd_square {u : O p} (hu : IsUnit u) (h : jO p (piO p * u) ≃₂ 1) : False := by
  obtain ⟨v,hv⟩ := h.sq
  have hs : Simple (1:O p) :=
    fun h => no_pi isUnit_one ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h)
  obtain ⟨w,hw⟩ := integral (x:=v) (b:=piO p*u) hs (by rw [map_one,one_mul,hv])
  have hh := congrArg (red p) hw
  simp [red_pi] at hh
  obtain ⟨k,hk⟩ := dvd_pi.mpr (eq_zero_of_pow_eq_zero hh.symm)
  apply no_pi hu
  refine ⟨k^2,mul_left_cancel₀ pi_nz ?_⟩
  rw [hw,hk];ring

theorem even_x (he : IsUnit e) (hf : IsUnit f) (ha : IsUnit a)
    (hx : x ≃₂ jO p (piO p * a)) (hx' : x ≠ 0)
    (h : x * (x-jO p e) * (x-jO p f) ≃₂ 1) : False := by
  obtain ⟨v,hv⟩ := hx
  have hv' : v ≠ 0 := fun g => hx' (by simp [hv,g])
  obtain ⟨u,t,ht,hut,heq⟩ := coprime_rep v
  have hu : u ≠ 0 := fun g => mul_ne_zero hv' (j_nz ht) (by rw [heq,g,map_zero])
  let y := piO p * a * u^2
  have hy : jO p y = x * jO p t ^ 2 := by
    unfold y
    rw [hv,mul_assoc _ (v^2),←mul_pow,heq,map_mul,map_pow]
  have hc : jO p (piO p * (a * (y-e*t^2) * (y-f*t^2))) ≃₂ 1 := by
    obtain ⟨w,hw⟩ := h.sq
    refine ⟨w * jO p t ^3 / jO p u,?_⟩
    rw [one_mul,div_pow,eq_div_iff (pow_ne_zero 2 (j_nz hu)),←map_pow,←map_mul]
    rw [show piO p * (a * (y-e*t^2) * (y-f*t^2))*u^2 =
      y*(y-e*t^2)*(y-f*t^2) by unfold y;ring]
    simp only [map_mul,map_pow,map_sub,hy]
    rw [mul_pow,←hw];ring
  by_cases htu : IsUnit t
  · have hunit (b : O p) (hb : IsUnit b) : IsUnit (y-b*t^2) := by
      apply unit_iff.mpr
      simp [y,red_pi,unit_iff.mp hb,unit_iff.mp htu]
    exact no_odd_square ((ha.mul (hunit e he)).mul (hunit f hf)) hc
  obtain ⟨z,hz⟩ := dvd_pi.mpr (not_not.mp (mt unit_iff.mpr htu))
  have hu' := hut.resolve_right htu
  let g := fun b : O p => a*u^2-b*piO p*z^2
  have hg (b : O p) : y-b*t^2 = piO p*g b := by unfold y g;rw [hz];ring
  have hg' (b : O p) : IsUnit (g b) := by
    apply unit_iff.mpr
    simp [g,red_pi,unit_iff.mp ha,unit_iff.mp hu']
  rw [hg,hg] at hc
  obtain ⟨w,hw⟩ := hc.sq
  apply no_odd_square ((ha.mul (hg' e)).mul (hg' f))
  refine ⟨w / jO p (piO p),?_⟩
  rw [one_mul,div_pow,←hw,eq_div_iff (pow_ne_zero 2 (j_nz pi_nz)),←map_pow,←map_mul]
  congr 1;ring

end F82
end

/-! ## Roots82 -/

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
end

/-! ## Curve82 -/

noncomputable section
namespace F82
open WeierstrassCurve Affine
set_option maxHeartbeats 2000000

def E : Affine K := ⟨0,-(e+f),0,e*f,0⟩
abbrev Pt := E.Point
abbrev pt {x y : K} (h : E.Nonsingular x y) : Pt := .some x y h

theorem e_ne : e ≠ 0 := ue.ne
theorem f_ne : f ≠ 0 := uf.ne
theorem ef_ne : e-f ≠ 0 := uef.ne

variable {x y u v : K}

theorem ns : E.Nonsingular x y ↔ y^2=x*(x-e)*(x-f) := by
  have hd : E.Δ = 16*(e*f*(e-f))^2 := by
    simp only [E,Δ,b₂,b₄,b₆,b₈];ring
  have hn : E.Δ ≠ 0 := by
    rw [hd];exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (mul_ne_zero e_ne f_ne) ef_ne))
  rw [←equation_iff_nonsingular_of_Δ_ne_zero hn,equation_iff]
  simp only [E,zero_mul,add_zero]
  ring_nf
theorem eqC (h : E.Nonsingular x y) : y^2 = x^3+D*x^2+B*x := by
  rw [ns.mp h,B,←neg_neg D,←ef];ring
theorem negY_eq (x y : K) : E.negY x y = -y := by simp [E,negY]
theorem nY (x : K) (hy : y ≠ 0) : y ≠ E.negY x y := by
  rw [negY_eq];intro h;exact hy (by linear_combination h/2)
theorem x_add (x u m : K) : E.addX x u m = m^2-D-x-u := by
  simp only [addX,E,ef];ring
theorem y_add (x u y m : K) : E.addY x u y m = m*(x-E.addX x u m)-y := by
  rw [addY,negY_eq,negAddY];ring
theorem m_dbl (x : K) (hy : y ≠ 0) : E.slope x x y y = (3*x^2+2*D*x+B)/(2*y) := by
  rw [slope_of_Y_ne rfl (nY x hy),negY_eq]
  simp only [E,B,ef];ring

lemma chord (h : E.Nonsingular x y) (g : E.Nonsingular u v)
    (ne : ¬(x=u ∧ y=E.negY u v)) :
    let m := E.slope x u y v
    let X := E.addX x u m
    x*u+x*X+u*X+2*m*(y-m*x)=B ∧ m*(x-u) = y-v := by
  intro m X
  have hx := eqC h
  have hu := eqC g
  by_cases he : x=u
  · subst u
    have hs : y=v := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hu.symm) with H|H
      · exact H
      · exact (ne ⟨rfl,by rw [negY_eq,H]⟩).elim
    subst v
    have hne := fun e => ne ⟨rfl,e⟩
    have hy : y ≠ 0 := fun eq => hne (by rw [negY_eq,eq,neg_zero])
    have h' : m*(2*y) = 3*x^2+2*D*x+B :=
      (eq_div_iff (mul_ne_zero two_ne_zero hy)).mp (m_dbl x hy)
    refine ⟨?_,by ring⟩
    unfold X;rw [x_add];linear_combination h'
  · have hs : m*(x-u)=y-v := (eq_div_iff (sub_ne_zero.mpr he)).mp (slope_of_X_ne he)
    refine ⟨?_,hs⟩
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    unfold X;rw [x_add]
    linear_combination hx - hu + (2*y-m*(x-u)+v-y)*hs

theorem halve (h : E.Nonsingular x y) {a b c : K}
    (ea : x=a^2) (eb : x-e=b^2) (ec : x-f=c^2) (ey : y=a*b*c) :
    ∃ Z : Pt, Z+Z=pt h := by
  let X := x+a*b+b*c+c*a
  let Y := (a+b)*(b+c)*(c+a)
  have Y0 : Y≠0 := by
    have he {s t : K} (H : s^2 ≠ t^2) : s+t≠0 := by
      intro hh
      exact H (by rw [eq_neg_of_add_eq_zero_left hh,neg_sq])
    unfold Y
    refine mul_ne_zero (mul_ne_zero (he ?_) (he ?_)) (he ?_)
    · intro hh;apply e_ne;linear_combination ea-eb+hh
    · intro hh;apply ef_ne;linear_combination ec-eb-hh
    · intro hh;apply f_ne;linear_combination ea-ec-hh
  have ev : e=x-b^2 := by linear_combination -eb
  have ew : f=x-c^2 := by linear_combination -ec
  have ne := nY X Y0
  have H : E.Nonsingular X Y := by
    rw [ns,ev,ew];unfold X Y;rw [ea];ring
  have hs : E.slope X X Y Y=a+b+c := by
    rw [slope_of_Y_ne rfl ne,div_eq_iff (sub_ne_zero.mpr ne),negY_eq]
    simp only [E,ev,ew,X,Y,ea];ring
  refine ⟨pt H,?_⟩
  unfold pt
  rw [Point.add_self_of_Y_ne ne,Point.some.injEq,hs]
  simp only [addY,negY,negAddY,addX,E,ev,ew,X,Y,ey,ea]
  constructor <;> ring

theorem halve_of (h : E.Nonsingular x y) (hx : x ≠ 0) (he : x-e ≠ 0)
    (ha : x ≃₂ 1) (hb : x-e ≃₂ 1) : ∃ Z : Pt, Z+Z=pt h := by
  have hc : x-f ≃₂ 1 := by
    have hh : (x-f)*(x*(x-e)) ≃₂ 1 := ⟨y,by rw [ns.mp h];ring⟩
    exact (hh.cancel (mul_ne_zero hx he)).trans (by simpa only [one_mul] using ha.mul hb)
  obtain ⟨a,ea⟩ := ha.sq
  obtain ⟨b,eb⟩ := hb.sq
  obtain ⟨c,ec⟩ := hc.sq
  have hn := ns.mp h
  rw [ec,eb,ea,←mul_pow,←mul_pow] at hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn with hh|hh
  · exact halve h ea eb ec hh
  · exact halve h (a:= -a) (by rw [neg_sq,ea]) eb ec (by rw [hh];ring)
end F82
end

/-! ## At41 -/

noncomputable section
namespace F82

lemma d41a : 2*d41 false alK = 1+jO 41 (piO 41) := by
  rw [←d41r,←map_one (d41 false),←map_add,←alK2,map_mul,map_ofNat]

def Eta41 := 18+(1+piO 41)*(s'-1)
def ba41 := piO 41 * 5+32
def aa41 := 2+s'
def gg41 := 13+8*s'

lemma d41eta : d41 false eta ≃₂ jO 41 (2*Eta41) := by
  refine ⟨1/2,?_⟩
  rw [eta,map_add,map_mul,map_sub,d41S,map_one,map_ofNat]
  simp only [Eta41,s',map_add,map_mul,map_sub,map_one,map_ofNat]
  linear_combination ((jO 41 (co 41 (sig false))-1)/2)*d41a
lemma d41b : d41 false bst = jO 41 (piO 41 * ba41) := by
  rw [ba41,mul_add,←mul_assoc,←sq,pi_sq]
  simp only [bst,map_add,map_mul,map_natCast,map_ofNat,d41r]
  norm_num;ring
lemma d41a2 : d41 false (inc a2) = jO 41 aa41 := by
  rw [a2_eq,map_add,map_ofNat,←S,map_add,map_ofNat,d41S,aa41,map_add,map_ofNat];rfl
lemma d41gam : d41 false (inc gam) = jO 41 gg41 := by
  rw [gam_eq,map_add,map_mul,map_ofNat,map_ofNat,←S,map_add,map_mul,map_ofNat,map_ofNat,
    d41S,gg41,map_add,map_mul,map_ofNat,map_ofNat];rfl
lemma odd41 (i b c : Bool) : ∃ u : O 41, IsUnit u ∧
    d41 false (rep i true b c) ≃₂ jO 41 (piO 41*u) := by
  refine ⟨opt i (2*Eta41)*ba41*(opt b aa41 * opt c gg41),?_,?_⟩
  · have op {x : O 41} (j : Bool) (hx : IsUnit x) : IsUnit (opt j x) := by
      cases j; exact isUnit_one;exact hx
    refine IsUnit.mul (IsUnit.mul (op _ ?_) ?_) (IsUnit.mul (op _ ?_) (op _ ?_)) <;>
      apply unit_iff.mpr <;>
      simp only [Eta41,ba41,aa41,gg41,map_add,map_mul,map_sub,map_one,map_ofNat,red_pi,redS'] <;>
      decide
  obtain ⟨t,ht⟩ : d41 false (opt i eta) ≃₂ jO 41 (opt i (2*Eta41)) := by
    cases i
    · simp [opt,Same.refl]
    · exact d41eta
  refine ⟨t,?_⟩
  have mp (j : Bool) (x : O 41) : jO 41 (opt j x) = opt j (jO 41 x) := by
    cases j <;> simp [opt]
  unfold rep
  rw [map_mul,map_mul,map_mul,ht,show opt true bst = bst from rfl,d41b,opt_map,opt_map,d41a2,d41gam]
  simp only [map_mul,mp]
  ring

abbrev Idx := Bool × Bool × Bool
def code (i : Idx) := rep i.1 false i.2.1 i.2.2

lemma class_after41 {x u v : K} {U V : O 41}
    (hu : UnitOut u) (hv : UnitOut v)
    (hsu : d41 false (u*scale41^2) = jO 41 U)
    (hsv : d41 false (v*scale41^2) = jO 41 V) (hU : IsUnit U) (hV : IsUnit V)
    (hx : Pos x) {y : K} (hy : y ≠ 0) (h : y^2=x*(x-u)*(x-v)) :
    ∃ i, x ≃₂ code i := by
  have hn := hx.ne kReal
  obtain ⟨i,k,b,c,he⟩ := classesK _ hx (good_curve discreteK hu hv hn hy h)
  cases k
  · exact ⟨(i,b,c),he⟩
  obtain ⟨a,ha,he'⟩ := odd41 i b c
  have hx' : x*scale41^2 ≃₂ rep i true b c := Same.trans ⟨scale41,rfl⟩ he
  have hn' : d41 false (x*scale41^2) ≠ 0 := by
    rw [←map_zero (d41 false),Ne,d41 false |>.injective.eq_iff]
    exact mul_ne_zero hn (pow_ne_zero 2 scale41ne)
  exfalso
  apply even_x hU hV ha ((hx'.map (d41 false)).trans he') hn'
  rw [←hsu,←hsv,←map_sub,←map_sub,←map_mul,←map_mul]
  rw [←map_one (d41 false)]
  apply Same.map
  exact ⟨y*scale41^3,by rw [one_mul,mul_pow,h];ring⟩
end F82
end

/-! ## Reduce82 -/

noncomputable section
namespace F82
open QuadraticAlgebra

abbrev OA (n : ℕ) := Ext (2:ZMod (2^n))
def redN (n : ℕ) : O 2 →+* OA n where
  toFun x := ⟨PadicInt.toZModPow n x.re,PadicInt.toZModPow n x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [map_ofNat]

lemma zero_modN {n : ℕ} (a : ℤ_[2]) :
    PadicInt.toZModPow n a = 0 ↔ (2:ℤ_[2])^n ∣ a := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton];norm_num
lemma redN_co (n : ℕ) (a : ℤ_[2]) : redN n (co 2 a) =
    ⟨PadicInt.toZModPow n a,0⟩ := by ext <;> simp [redN,co]
lemma redN_pi (n : ℕ) : redN n (piO 2) = ⟨0,1⟩ := by ext <;> simp [redN,piO,root]

lemma redN_zero {n : ℕ} (x : O 2) : redN n x = 0 ↔ (2:O 2)^n ∣ x := by
  constructor
  · intro h
    have hr := congrArg re h
    have hi := congrArg im h
    simp only [redN,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,re_zero,im_zero] at hr hi
    obtain ⟨a,ha⟩ := (zero_modN _).mp hr
    obtain ⟨b,hb⟩ := (zero_modN _).mp hi
    refine ⟨⟨a,b⟩,?_⟩
    rw [←map_ofNat (co 2) 2,←map_pow]
    ext <;> simp only [co,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,algebraMap_re,algebraMap_im,ha,hb] <;> ring
  rintro ⟨z,rfl⟩
  rw [map_mul,map_pow,map_ofNat]
  have hh : (2:OA n)^n = 0 := by
    rw [←map_ofNat (algebraMap (ZMod (2^n)) (OA n)) 2,←map_pow]
    have hl : (2:ZMod (2^n))^n = 0 := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^n))
    rw [hl,map_zero]
  rw [hh,zero_mul]

lemma simple1 (x : O 2) (h : redN 1 x ≠ 0) : Simple x := by
  unfold Simple;rw [pi_sq];norm_num
  simpa using mt (redN_zero x).mpr h

lemma al7 : ∃ k : ℤ_[2], al true = 7+32*k := by
  have hu : IsUnit (al true+6) := by
    rw [modunit]
    simp only [al,↓reduceIte,map_add,map_sub,map_one,map_ofNat,alpha2_mod];decide
  have hd : (32:ℤ_[2]) ∣ al true-7 := by
    apply hu.dvd_mul_right.mp
    exact ⟨-1,by linear_combination al_sq true⟩
  obtain ⟨k,hk⟩ := hd
  exact ⟨k,by linear_combination hk⟩
def k7 := al7.choose
lemma al7e : al true = 7+32*k7 := al7.choose_spec
lemma al26e : al false = -6-32*k7 := by
  have h : al false+al true = 1 := by simp [al]
  linear_combination h-al7e
def alO (i : Bool) := co 2 (al i)
def D2 (i : Bool) : O 2 := -68+13*alO i+(45-8*alO i)*piO 2
def e2 (i : Bool) := D2 i * (1+piO 2)
def f2 (i : Bool) := D2 i * (-2-piO 2)
def B2 (i : Bool) := e2 i * f2 i
lemma al_d2 (i : Bool) : d2 i alK = jO 2 (alO i) := by
  apply mul_left_cancel₀ (show (2:L 2) ≠ 0 by exact NeZero.ne _)
  rw [←map_ofNat (d2 i) 2,←map_mul,alK2,map_add,map_one,d2r,rho,map_sub,map_mul,map_ofNat,
    map_ofNat,map_one,alO];ring
lemma dD2 (i : Bool) : d2 i D = jO 2 (D2 i) := by
  simp only [D,D2,map_add,map_neg,map_sub,map_mul,map_ofNat,al_d2,d2S]
lemma de2 (i : Bool) : d2 i e = jO 2 (e2 i) := by
  simp only [e,e2,map_add,map_mul,map_one,dD2,d2S]
lemma df2 (i : Bool) : d2 i f = jO 2 (f2 i) := by
  simp only [f,f2,map_sub,map_mul,map_neg,map_ofNat,dD2,d2S]
lemma dB2 (i : Bool) : d2 i B = jO 2 (B2 i) := by rw [B,B2,map_mul,de2,df2,map_mul]

def base2 (o : Bool) (j : Idx) : O 2 := (if o && j.1 && j.2.1 then
    9 + co 2 (8+16*k7)*piO 2 else
    opt j.1 (9+alO o*(piO 2-1)) * opt j.2.1 (2+piO 2)) *
    opt j.2.2 (13+8*piO 2)

lemma base2map (o : Bool) (i : Idx) : d2 o (code i) ≃₂ jO 2 (base2 o i) := by
  have mp (j : Bool) (x : O 2) : jO 2 (opt j x) = opt j (jO 2 x) := by
    cases j <;> simp [opt]
  have hs : d2 o (code i) = jO 2
      (opt i.1 (9+alO o*(piO 2-1)) * opt i.2.1 (2+piO 2) * opt i.2.2 (13+8*piO 2)) := by
    rw [code,rep,show opt false bst = 1 from rfl,mul_one,←mul_assoc,eta,a2_eq,gam_eq,
      map_add inc,map_ofNat inc,←S,map_add inc,map_mul inc,map_ofNat inc,map_ofNat inc,←S]
    simp only [map_mul,opt_map,mp,map_add,map_sub,map_one,map_ofNat,al_d2,d2S]
  rw [hs,base2]
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have hc : piO 2 ^2 = 2 := by simpa using pi_sq 2
    rw [h.1.1,h.1.2,h.2]
    refine ⟨jO 2 (piO 2),?_⟩
    rw [←map_pow,←map_mul]
    congr 1
    simp only [opt,↓reduceIte,alO,al7e,map_add,map_ofNat,map_mul]
    ring_nf
    simp only [show piO 2 ^ 3 = 2*piO 2 by rw [pow_succ,hc],hc];ring
  exact Same.refl _
end F82
end

/-! ## Deep82 -/

noncomputable section
namespace F82

set_option maxHeartbeats 1000000
abbrev O2 := O 2
abbrev L2 := L 2
abbrev j2 := jO 2
def Deep (i : Bool) (n : ℕ) (x : K) := ∃ a : O2, d2 i x = j2 (2^n*a)
def LocalU (i : Bool) (x : K) := ∃ u : O2, IsUnit u ∧ d2 i x = j2 u
variable {i : Bool} {m n k : ℕ} {x y : K}

lemma deep0 : Deep i 0 x ↔ ∃ u, d2 i x = j2 u := by simp [Deep]
lemma deep_zero (i : Bool) (n : ℕ) : Deep i n 0 := ⟨0,by simp⟩
lemma deep_one (i : Bool) : Deep i 0 1 := ⟨1,by simp⟩
lemma deep_nat (i : Bool) (n : ℕ) : Deep i 0 n := ⟨n,by simp⟩
lemma deep_two (i : Bool) : Deep i 1 2 := ⟨1,by rw [map_ofNat,pow_one,mul_one,map_ofNat]⟩
lemma deep_pow (i : Bool) (n : ℕ) : Deep i n (2^n) := ⟨1,by rw [mul_one,map_pow,map_pow,map_ofNat,map_ofNat]⟩
lemma deepD (i : Bool) : Deep i 0 D := deep0.mpr ⟨_,dD2 i⟩
lemma deepB (i : Bool) : Deep i 0 B := deep0.mpr ⟨_,dB2 i⟩
lemma deepS (i : Bool) : Deep i 0 S := deep0.mpr ⟨_,d2S i⟩
lemma deepAl (i : Bool) : Deep i 0 alK := deep0.mpr ⟨_,al_d2 i⟩

lemma Deep.weaken (h : Deep i n x) (le : k ≤ n) : Deep i k x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨2^(n-k)*a,by rw [ha,←mul_assoc,←pow_add,Nat.add_sub_of_le le]⟩
lemma Deep.int (h : Deep i n x) : Deep i 0 x := h.weaken (Nat.zero_le _)
lemma Deep.add (h : Deep i n x) (g : Deep i n y) : Deep i n (x+y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b,by rw [map_add,ha,hb,mul_add,map_add]⟩
lemma Deep.neg (h : Deep i n x) : Deep i n (-x) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨-a,by rw [map_neg,ha,mul_neg,map_neg]⟩
lemma Deep.sub (h : Deep i n x) (g : Deep i n y) : Deep i n (x-y) := by
  rw [sub_eq_add_neg];exact h.add g.neg
lemma Deep.mul (h : Deep i n x) (g : Deep i m y) : Deep i (n+m) (x*y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a*b,by rw [map_mul,ha,hb,←map_mul,pow_add,mul_mul_mul_comm]⟩
lemma Deep.left (h : Deep i n x) (g : Deep i 0 y) : Deep i n (y*x) :=
  (g.mul h).weaken (by omega)
lemma Deep.right (h : Deep i n x) (g : Deep i 0 y) : Deep i n (x*y) := (h.mul g).weaken (by omega)
lemma Deep.pow (h : Deep i n x) (k : ℕ) : Deep i (n*k) (x^k) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a^k,by rw [map_pow,ha,←map_pow,mul_pow,pow_mul]⟩
lemma Deep.scale (h : Deep i n x) (h' : k ≤ n) : Deep i (n-k) (x/2^k) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  rw [map_div₀,map_pow,map_ofNat,div_eq_iff (pow_ne_zero k two_ne_zero),ha,←map_ofNat j2 2,←map_pow,←map_mul,mul_right_comm,←pow_add,Nat.sub_add_cancel h']

lemma LocalU.ne (h : LocalU i x) : x ≠ 0 := by
  obtain ⟨a,ha,he⟩ := h
  exact fun e => j_nz ha.ne_zero (by rw [←he,e,map_zero])
lemma LocalU.int (h : LocalU i x) : Deep i 0 x := by
  obtain ⟨a,_,ha⟩ := h
  exact deep0.mpr ⟨a,ha⟩
lemma LocalU.inv (h : LocalU i x) : LocalU i x⁻¹ := by
  obtain ⟨a,⟨u,rfl⟩,ha⟩ := h
  refine ⟨↑u⁻¹,u⁻¹ |>.isUnit,?_⟩
  rw [map_inv₀,ha]
  exact inv_eq_of_mul_eq_one_right (by rw [←map_mul];simp)
lemma Deep.divU (h : Deep i n x) (g : LocalU i y) : Deep i n (x/y) := by
  rw [div_eq_mul_inv];exact h.right g.inv.int
lemma LocalU.add (h : LocalU i x) (g : Deep i n y) (hn : 0<n) : LocalU i (x+y) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb⟩ := g.weaken (show 1 ≤ n by omega)
  refine ⟨a+2^1*b,?_,by rw [map_add,he,hb,map_add]⟩
  rw [unit_iff,map_add,map_mul,map_pow]
  have h2 : red 2 2 = 0 := by rw [map_ofNat];decide
  simpa [h2] using unit_iff.mp ha
lemma Deep.oneAdd (h : Deep i n x) (hn : 0<n) : LocalU i (1+x) :=
  LocalU.add ⟨1,isUnit_one,by simp⟩ h hn
lemma Deep.oneSub (h : Deep i n x) (hn : 0<n) : LocalU i (1-x) := by
  rw [sub_eq_add_neg];exact h.neg.oneAdd hn

lemma Deep.sqrt (h : Deep i (2*n) (x^2)) : Deep i n x := by
  obtain ⟨a,ha⟩ := h
  rw [map_pow,mul_comm 2 n,pow_mul,map_mul,map_pow,map_pow,map_ofNat] at ha
  have he : j2 1 * (d2 i (x/2^n))^2 = j2 a := by
    rw [map_one,one_mul,map_div₀,map_pow,map_ofNat,div_pow,ha]
    field_simp
  have hs : Simple (1:O2) := simple1 _ (by rw [map_one];decide)
  obtain ⟨w,hw⟩ := integral hs he
  rw [hw,one_mul,map_pow,←mul_pow] at ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with hh|hh
  · exact ⟨w,by rw [map_mul,map_pow,map_ofNat,hh]⟩
  · exact ⟨-w,by rw [map_mul,map_pow,map_ofNat,map_neg,mul_neg,hh]⟩

end F82
end

/-! ## ChartBase82 -/

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 240000
attribute [local irreducible] Deep LocalU d2 D B E

def tt : Pt → K
  | .zero => 0
  | .some x y _ => tc x y
def ww : Pt → K
  | .zero => 0
  | .some _ y _ => wc y
def regular : Pt → Prop
  | .zero => True
  | .some _ y _ => y ≠ 0

structure Small (i : Bool) (n : ℕ) (A : Pt) : Prop where
  reg : regular A
  dep : Deep i n (tt A)
  aux : Deep i (3*n) (ww A)

variable {i : Bool} {m n : ℕ} {A C : Pt} {x y u v : K}

lemma small_zero (i : Bool) (n : ℕ) : Small i n 0 :=
  ⟨trivial,deep_zero ..,deep_zero ..⟩
lemma Small.weaken (h : Small i n A) (hm : m ≤ n) : Small i m A :=
  ⟨h.reg,h.dep.weaken hm,h.aux.weaken (by omega)⟩

lemma num_deep {t w q : K} (a : Deep i n t) (b : Deep i (3*n) w) (c : Deep i n q) :
    Deep i (2*n) (numerator D B t w q) := by
  have h : Deep i (2*n) (t^2+t*q+q^2) :=
    (((a.pow 2).weaken (by omega)).add ((a.mul c).weaken (by omega))).add
      ((c.pow 2).weaken (by omega))
  exact (h.add (((a.add c).left (deepD i) |>.mul b).weaken (by omega))).add
    (((b.pow 2).left (deepB i)).weaken (by omega))

lemma den_unit {q w z : K} (hn : 0<n) (a : Deep i n q) (b : Deep i (3*n) w)
    (c : Deep i (3*n) z) : LocalU i (denominator D B q w z) := by
  have h := (a.pow 2).left (deepD i)
  exact (h.add (((a.left (deepB i)).mul (b.add c)).weaken (by omega))).oneSub (by omega)

lemma slope_local (hn : 0<n) (h : E.Nonsingular x y) (g : E.Nonsingular u v)
    (ha : Small i n (pt h)) (hc : Small i n (pt g))
    {m l : K} (hm : y=m*x+l) (hu : v=m*u+l)
    (he : x=u → y=v → m*(2*y)=3*x^2+2*D*x+B) :
    l ≠ 0 ∧ Deep i (2*n) (-m/l) ∧ Deep i (3*n) (-1/l) := by
  have hy : y ≠ 0 := ha.reg
  have hv : v ≠ 0 := hc.reg
  have ht : Deep i n (tc x y) := ha.dep
  have hw : Deep i (3*n) (wc y) := ha.aux
  have hq : Deep i n (tc u v) := hc.dep
  have hz : Deep i (3*n) (wc v) := hc.aux
  have hd := den_unit hn hq hw hz
  have heq := den_relation hy hv (eqC h) (eqC g) hm hu he hd.ne
  have hl := line_chart hy hm
  have hl' : l ≠ 0 := by
    intro e
    rw [e,zero_mul,add_zero] at heq
    have hh := (mul_eq_zero.mp heq).resolve_right hd.ne
    simp [e,hh] at hl
  have slope : Deep i (2*n) (-m/l) := by
    have hh := (num_deep ht hw hq).divU hd
    convert hh using 1
    rw [div_eq_div_iff hl' hd.ne]
    linear_combination -heq
  refine ⟨hl',slope,?_⟩
  rw [show -1/l = wc y - (-m/l)*tc x y by field_simp;linear_combination -hl]
  exact hw.sub ((slope.mul ht).weaken (by omega))

end F82
end

/-! ## Chart82 -/

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 450000
attribute [local irreducible] tc wc Deep LocalU d2 D B E
variable {i : Bool} {m n : ℕ} {A C : Pt} {x y u v : K}
lemma small_affine (hn : 0<n) (h : E.Nonsingular x y) (g : E.Nonsingular u v)
    (ha : Small i n (pt h)) (hc : Small i n (pt g)) (he : ¬(x=u ∧ y=E.negY u v)) :
    Small i n (pt h+pt g) ∧ Deep i (3*n) (tt (pt h+pt g)-(tt (pt h)+tt (pt g))) := by
  have hy : y ≠ 0 := ha.reg
  have hv : v ≠ 0 := hc.reg
  let m := E.slope x u y v
  let l := y-m*x
  let X := E.addX x u m
  let Y := E.addY x u y m
  have h1 : x+u+X=m^2-D := by unfold X;rw [x_add];ring
  have h2 : x*u+x*X+u*X+2*m*l=B := (chord h g he).1
  have h3 : x*u*X=l^2 := by
    unfold X l;unfold X l at h2;rw [x_add] at h2 ⊢
    linear_combination x*h2 - eqC h
  have hm : y=m*x+l := by unfold l;ring
  have hu : v=m*u+l := by
    have hs : m*(x-u)=y-v := (chord h g he).2
    unfold l;linear_combination hs
  have hY : -Y=m*X+l := by unfold X Y l;rw [y_add];ring
  have hder : x=u → y=v → m*(2*y)=3*x^2+2*D*x+B := by
    intro hh hj
    unfold m;rw [←hh,←hj]
    exact (eq_div_iff (mul_ne_zero two_ne_zero hy)).mp (m_dbl x hy)
  obtain ⟨hl,hs,hw⟩ := slope_local hn h g ha hc hm hu hder
  have hd : LocalU i (divisor D B (-m/l)) :=
    ((hs.left (deepD i)).add (((hs.pow 2).left (deepB i)).weaken (by omega))).oneAdd (by omega)
  obtain ⟨hY',hz,hb⟩ := chart_vieta hy hv hl h1 h2 h3 hm hu hY hd.ne
  have hcorr := (hw.left ((deepD i).add (hs.int.left ((deep_two i).int.right (deepB i))))).divU hd
  have ht := ha.dep.add hc.dep
  simp only [tt] at ht
  have hlow := hcorr.weaken (k:=n) (by omega)
  have hX := ht.add hlow
  rw [←hz] at hX
  have hW := ((hs.mul hX).weaken (k:=3*n) (by omega)).sub hw
  rw [←hb] at hW
  unfold pt;rw [Point.add_some he]
  refine ⟨?_,?_⟩
  · constructor <;> simp only [regular,tt,ww] <;> assumption
  change Deep i (3*n) (tc X Y - (tc x y + tc u v))
  rw [hz,add_sub_cancel_left]
  exact hcorr

lemma small_add (hn : 0<n) (ha : Small i n A) (hc : Small i n C) :
    Small i n (A+C) ∧ Deep i (3*n) (tt (A+C)-(tt A+tt C)) := by
  cases A with
  | zero =>
    rw [←Point.zero_def,zero_add,show tt 0 = 0 from rfl,zero_add,sub_self]
    exact ⟨hc,deep_zero ..⟩
  | some x y h =>
    cases C with
    | zero =>
      rw [←Point.zero_def,add_zero,show tt 0 = 0 from rfl,add_zero,sub_self]
      exact ⟨ha,deep_zero ..⟩
    | some u v g =>
      by_cases he : x=u ∧ y=E.negY u v
      · rw [Point.add_of_Y_eq he.1 he.2]
        refine ⟨small_zero ..,?_⟩
        change Deep i (3*n) (0-(tc x y+tc u v))
        rw [he.1,he.2,negY_eq,show tc u (-v)+tc u v = 0 by unfold tc;rw [div_neg];ring,sub_zero]
        exact deep_zero ..
      exact small_affine hn h g ha hc he

lemma Small.twice (ha : Small i n A) (hn : 0<n) : Small i (n+1) (A+A) := by
  obtain ⟨h,hc⟩ := small_add hn ha ha
  have ht : Deep i (n+1) (tt (A+A)) := by
    have g : Deep i (n+1) (tt A+tt A) := by
      rw [←two_mul];exact ((deep_two i).mul ha.dep).weaken (by omega)
    simpa only [sub_add_cancel] using (hc.weaken (show n+1 ≤ 3*n by omega)).add g
  refine ⟨h.reg,ht,?_⟩
  have haux : ∀ Z : Pt, regular Z → ww Z = tt Z^3+D*tt Z^2*ww Z+B*tt Z*ww Z^2 := by
    rintro (_|⟨x,y,hg⟩) hreg
    · simp [tt,ww]
    simp only [ww,tt]
    exact chart_eq (x:=x) (y:=y) (show y ≠ 0 from hreg) (eqC hg)
  rw [haux _ h.reg]
  exact (((ht.pow 3).weaken (k:=3*(n+1)) (by omega)).add
    ((((ht.pow 2).left (deepD i)).mul h.aux).weaken (by omega))).add
    (((ht.left (deepB i)).mul (h.aux.pow 2)).weaken (by omega))

end F82
end

/-! ## Enum82 -/

/-! Finite certificate over the two ramified extensions of ℚ₂. -/
noncomputable section
namespace F82
abbrev R16 := Ext (2:ZMod 16)

def squares16 : List R16 :=
  [⟨0,0⟩,⟨1,0⟩,⟨1,4⟩,⟨1,8⟩,⟨1,12⟩,⟨2,0⟩,⟨2,8⟩,⟨3,2⟩,⟨3,6⟩,⟨3,10⟩,⟨3,14⟩,⟨4,0⟩,
   ⟨6,4⟩,⟨6,12⟩,⟨8,0⟩,⟨9,0⟩,⟨9,4⟩,⟨9,8⟩,⟨9,12⟩,⟨11,2⟩,⟨11,6⟩,⟨11,10⟩,⟨11,14⟩,⟨12,8⟩]

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
lemma sq16 (x : R16) : x^2 ∈ squares16 := by
  have h : ∀ a b : ZMod 16, (⟨a,b⟩:R16)^2 ∈ squares16 := by decide +kernel
  exact h x.re x.im

def mix (j k : Idx) : Idx := (j.1 ^^ k.1,j.2.1 ^^ k.2.1,j.2.2 ^^ k.2.2)
def vals (o : Bool) (j : Idx) : R16 :=
  let p : R16 := ⟨0,1⟩
  (if o && j.1 && j.2.1 then 9+8*p else
    opt j.1 (9+(if o then 7 else -6)*(p-1))*opt j.2.1 (2+p))*opt j.2.2 (13+8*p)
def first16 (o : Bool) : R16 := if o then ⟨1,12⟩ else ⟨8,11⟩
def last16 (o : Bool) : R16 := if o then ⟨8,15⟩ else ⟨10,8⟩
def satisfies (a b c g h : R16) : Bool :=
  let ok := fun u t : R16 =>
    (squares16.any (fun v => a*u-g*t == b*v)) &&
    (squares16.any (fun w => a*u-h*t == c*w))
  squares16.any (fun z => ok z 1 || ok 1 z)
def sat (o : Bool) (i j : Idx) : Bool :=
  satisfies (vals o i) (vals o j) (vals o (mix i j)) (first16 o) (last16 o)

lemma cert16 : ∀ i j : Idx, sat false i j → sat true i j →
    (i = (false,false,false) ∧ j = (false,false,false)) ∨
    (i = (false,false,true) ∧ j = (true,true,false)) := by
  decide +kernel
end F82
end

/-! ## Dyadic82 -/

noncomputable section
namespace F82

variable {n : ℕ}
lemma alamod (hn : n ≤ 4) (o : Bool) :
    redN n (alO o) = if o then 7 else -6 := by
  have h : redN n (32:O 2) = 0 := by
    apply (redN_zero _).mpr
    exact (pow_dvd_pow _ (hn.trans (by decide : 4 ≤ 5))).trans (by norm_num)
  cases o <;> simp only [alO,al26e,al7e,↓reduceIte,Bool.false_eq_true,map_add,
    map_sub,map_neg,map_mul,map_ofNat (co 2),h,zero_mul,add_zero,sub_zero,map_ofNat]

lemma baseRed (hn : n ≤ 4) (o : Bool) (j : Idx) : redN n (base2 o j) =
    (if o && j.1 && j.2.1 then 9+8*root (2:ZMod (2^n)) else
    opt j.1 (9+(if o then 7 else -6)*(root (2:ZMod (2^n))-1)) *
    opt j.2.1 (2+root (2:ZMod (2^n)))) * opt j.2.2 (13+8*root (2:ZMod (2^n))) := by
  have h : redN n (16:O 2) = 0 := by
    apply (redN_zero _).mpr
    exact (pow_dvd_pow _ hn).trans (by norm_num)
  have ho (b : Bool) (x : O 2) : redN n (opt b x) = opt b (redN n x) := by
    cases b <;> simp [opt]
  simp only [base2,map_mul,apply_ite (redN n),map_add,ho,show (16:OA n) = 0 by rwa [map_ofNat] at h,zero_mul,add_zero,alamod hn,redN_pi,map_ofNat,map_sub,
    map_one,root]

lemma baseSim (o : Bool) (j : Idx) : Simple (base2 o j) := by
  apply simple1
  rw [baseRed (by decide)]
  revert o j
  decide +kernel

lemma redE2 (o : Bool) : redN 4 (e2 o) = first16 o := by
  simp only [e2,D2,map_mul,map_sub,map_add,map_neg,map_one,map_ofNat,redN_pi,alamod (by decide : 4 ≤ 4)]
  revert o;decide +kernel
lemma redF2 (o : Bool) : redN 4 (f2 o) = last16 o := by
  simp only [f2,D2,map_mul,map_sub,map_add,map_neg,map_ofNat,redN_pi,alamod (by decide : 4 ≤ 4)]
  revert o;decide +kernel

theorem sat_of {o : Bool} {i j : Idx}
    (h : Test (base2 o i) (base2 o j) (base2 o (mix i j)) (e2 o) (f2 o)) : sat o i j := by
  obtain ⟨t,u,v,w,ht,hv,hw⟩ := h
  have hr (k : Idx) : redN 4 (base2 o k) = vals o k := baseRed (by decide) _ _
  replace hv := congrArg (redN 4) hv
  replace hw := congrArg (redN 4) hw
  simp only [map_sub,map_mul,map_pow,redE2,redF2,hr] at hv hw
  unfold sat satisfies
  dsimp only
  rcases ht with ht|ht
  · rw [ht,map_one,one_pow] at hv hw
    refine List.any_eq_true.mpr ⟨_,sq16 (redN 4 u),?_ ⟩
    rw [Bool.or_eq_true];left;rw [Bool.and_eq_true]
    exact ⟨List.any_eq_true.mpr ⟨_,sq16 (redN 4 v),beq_iff_eq.mpr hv⟩,
       List.any_eq_true.mpr ⟨_,sq16 (redN 4 w),beq_iff_eq.mpr hw⟩⟩
  · rw [ht,map_one,one_pow] at hv hw
    refine List.any_eq_true.mpr ⟨_,sq16 (redN 4 t),?_ ⟩
    rw [Bool.or_eq_true];right;rw [Bool.and_eq_true]
    exact ⟨List.any_eq_true.mpr ⟨_,sq16 (redN 4 v),beq_iff_eq.mpr hv⟩,
       List.any_eq_true.mpr ⟨_,sq16 (redN 4 w),beq_iff_eq.mpr hw⟩⟩

lemma mix_same (i j : Idx) : code i * code j ≃₂ code (mix i j) := by
  have hm (a b : Bool) (x : K) : opt a x * opt b x ≃₂ opt (a ^^ b) x := by
    cases a <;> cases b <;> simp [opt,Same.refl]
    exact ⟨x,by ring⟩
  have h := (hm i.1 j.1 eta).mul ((hm i.2.1 j.2.1 (inc a2)).mul (hm i.2.2 j.2.2 (inc gam)))
  obtain ⟨t,ht⟩ := h
  refine ⟨t,?_⟩
  simp only [code,mix,rep,show opt false bst = 1 from rfl,mul_one]
  linear_combination ht

theorem pos_classes {x y : K} (hx : Pos x) (he : Pos (x-e))
    (hy : y ≠ 0) (h : y^2=x*(x-e)*(x-f)) :
    (x ≃₂ 1 ∧ x-e ≃₂ 1) ∨ (x ≃₂ inc gam ∧ x-e ≃₂ eta * inc a2) := by
  obtain ⟨i,hi⟩ := class_after41 ue uf es fs ue' uf' hx hy h
  obtain ⟨j,hj⟩ := class_after41 ue.neg (show UnitOut (f-e) by rw [←neg_sub];exact uef.neg) (U:=-e') (V:=f'-e')
    (by rw [neg_mul,map_neg,es,map_neg])
    (by rw [sub_mul,map_sub,fs,es,map_sub])
    ue'.neg uef' he hy (by rw [h];ring)
  have hf : x-f ≃₂ code (mix i j) := by
    have hn := mul_ne_zero (hx.ne kReal) (he.ne kReal)
    have g : (x-f)*(x*(x-e)) ≃₂ 1 := ⟨y,by rw [h];ring⟩
    exact (g.cancel hn).trans ((hi.mul hj).trans (mix_same i j))
  have hs (o : Bool) : sat o i j := by
    apply sat_of
    have he' := (hj.map (d2 o)).trans (base2map o _)
    have hf' := (hf.map (d2 o)).trans (base2map o _)
    rw [map_sub,de2] at he'
    rw [map_sub,df2] at hf'
    exact test_of ((hi.map (d2 o)).trans (base2map o _)) he' hf' (baseSim _ _) (baseSim _ _)
  rcases cert16 i j (hs false) (hs true) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left;simpa [code,rep,opt] using And.intro hi hj
  · right;simpa [code,rep,opt] using And.intro hi hj
end F82
end

/-! ## Divisibility82 -/

noncomputable section
namespace F82

abbrev p2r := piO 2
lemma p2rSq : p2r^2 = 2 := by simpa using pi_sq 2
lemma p2rNe : p2r ≠ 0 := pi_nz
lemma fe2 (i : Bool) : f2 i = -p2r*e2 i := by
  unfold f2 e2 p2r;linear_combination D2 i*p2rSq
lemma e2simple (i : Bool) : Simple (e2 i) := by
  apply simple1
  simp only [e2,D2,map_mul,map_add,map_sub,map_neg,map_ofNat,map_one,
    redN_pi,alamod (by decide : 1 ≤ 4)]
  revert i;decide +kernel

lemma dvd_odd {z : O2} (n : ℕ) (h : p2r^(2*n+1) ∣ z^2) : p2r^(n+1) ∣ z := by
  induction n generalizing z with
  | zero =>
    simp only [mul_zero,zero_add,pow_one] at h ⊢
    exact dvd_pi.mpr (eq_zero_of_pow_eq_zero (by rw [←map_pow];exact dvd_pi.mp h))
  | succ n ih =>
    have hz : p2r ∣ z^2 := (dvd_pow_self _ (by omega : 2*(n+1)+1 ≠ 0)).trans h
    obtain ⟨w,hw⟩ := dvd_pi.mpr (show red 2 z = 0 from
      eq_zero_of_pow_eq_zero (by rw [←map_pow];exact dvd_pi.mp hz))
    rw [hw,mul_pow,show 2*(n+1)+1 = 2+(2*n+1) by omega,pow_add] at h
    have ht := (mul_dvd_mul_iff_left (pow_ne_zero 2 p2rNe)).mp h
    rw [hw,pow_succ']
    exact mul_dvd_mul_left _ (ih ht)

lemma fac {a : O2} (h : ¬IsUnit a) : ∃ b, a = p2r*b :=
  dvd_pi.mpr (not_not.mp (mt unit_iff.mpr h))

lemma ucongr {a b : O2} (h : IsUnit a) : IsUnit (a^2+p2r*b) := by
  apply unit_iff.mpr
  simp [p2r,red_pi,unit_iff.mp h]

lemma byUnit {a b c : O2} (h : IsUnit b) (ha : a ∣ c) : a*b ∣ c :=
  (mul_dvd_mul_left a (h.dvd (a:=1))).trans (by rwa [mul_one])

lemma aux_div {a b z : O2} (hs : Simple b) (hz : z^2 = a*(a-b)*(a+p2r*b)) :
    a^2+p2r*b^2 ≠ 0 ∧ a^2+p2r*b^2 ∣ z := by
  by_cases hu : IsUnit a
  · exact ⟨(ucongr hu).ne_zero,(ucongr hu).dvd⟩
  obtain ⟨c,rfl⟩ := fac hu
  by_cases hv : IsUnit b
  · have hu' : IsUnit (b^2+p2r*c^2) := ucongr hv
    rw [show (p2r*c)^2+p2r*b^2=p2r*(b^2+p2r*c^2) by ring]
    refine ⟨mul_ne_zero p2rNe hu'.ne_zero,?_⟩
    apply byUnit hu'
    rw [←pow_one p2r];apply dvd_odd 0
    rw [hz];simp only [mul_zero,zero_add,pow_one]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  obtain ⟨d,rfl⟩ := fac hv
  have hd : IsUnit d := by
    by_contra bad
    obtain ⟨q,rfl⟩ := fac bad
    exact hs ⟨q,by rw [sq,p2r,mul_assoc]⟩
  by_cases hc : IsUnit c
  · rw [show (p2r*c)^2+p2r*(p2r*d)^2=p2r^2*(c^2+p2r*d^2) by ring]
    have h : IsUnit (c^2+p2r*d^2) := ucongr hc
    refine ⟨mul_ne_zero (pow_ne_zero _ p2rNe) h.ne_zero,?_⟩
    apply byUnit h
    exact dvd_odd 1 ⟨c*(c-d)*(c+p2r*d),by rw [hz];ring⟩
  obtain ⟨q,rfl⟩ := fac hc
  rw [show (p2r*(p2r*q))^2+p2r*(p2r*d)^2=p2r^3*(d^2+p2r*q^2) by ring]
  have h : IsUnit (d^2+p2r*q^2) := ucongr hd
  refine ⟨mul_ne_zero (pow_ne_zero _ p2rNe) h.ne_zero,?_⟩
  apply byUnit h
  exact dvd_odd 2 ⟨q*(p2r*q-d)*(q+d),by rw [hz];ring⟩

lemma frac_div {a b z t : O2} (hs : Simple b) (ht : t=1 ∨ a=1)
    (hz : z^2 = a*(a-b*t)*(a+p2r*(b*t))*t) :
    a^2+p2r*(b*t)^2 ≠ 0 ∧ a^2+p2r*(b*t)^2 ∣ z := by
  rcases ht with rfl|rfl
  · simp only [mul_one] at hz ⊢
    exact aux_div hs hz
  · exact ⟨(ucongr isUnit_one).ne_zero,(ucongr isUnit_one).dvd⟩
end F82
end

/-! ## Double82 -/

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 700000

variable {x y : K}
lemma inO {x : L2} {a : O2} (h : x^2=j2 a) :
    ∃ z : O2, x=j2 z ∧ z^2=a := by
  have hs : Simple (1:O2) := simple1 _ (by rw [map_one];decide)
  obtain ⟨u,hu⟩ := integral hs (show j2 1 * x^2 = j2 a by rw [map_one,one_mul,h])
  rw [one_mul] at hu
  rw [hu,map_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hh|hh
  · exact ⟨u,hh,hu.symm⟩
  · exact ⟨-u,by rw [map_neg,hh],by rw [neg_sq,hu]⟩

theorem dup_integral (i : Bool) (h : E.Nonsingular x y) :
    x^2-B ≠ 0 ∧ Deep i 0 (y/(x^2-B)) := by
  obtain ⟨a,t,hat,he⟩ := norm_rep (d2 i x)
  have ht : j2 t ≠ 0 := by
    rcases hat with hh|hh
    · rw [hh,map_one];exact one_ne_zero
    · intro hz
      rw [show jO 2 t = 0 from hz,hh,mul_zero,map_one] at he
      exact zero_ne_one he
  let b := e2 i
  let H := a^2+p2r*(b*t)^2
  have hu : (d2 i y * j2 t ^2)^2 = j2 (a*(a-b*t)*(a+p2r*(b*t))*t) := by
    rw [mul_pow,←map_pow,ns.mp h,map_mul,map_mul,map_sub,map_sub,de2,df2,fe2]
    simp only [b,p2r,map_mul,map_sub,map_neg,map_add,←he,j2]
    ring
  have hd : d2 i (x^2-B) * j2 t ^ 2 = j2 H := by
    rw [map_sub,map_pow,dB2,B2,fe2]
    simp only [H,b,p2r,map_mul,map_pow,map_neg,map_add,←he,j2]
    ring
  obtain ⟨z,hz,hz'⟩ := inO hu
  obtain ⟨hn,w,hw⟩ := frac_div (e2simple i) hat hz'
  have hg : d2 i (x^2-B) ≠ 0 :=
    left_ne_zero_of_mul (show d2 i (x^2-B)*j2 t^2 ≠ 0 by rw [hd];exact j_nz hn)
  refine ⟨fun e => hg (by rw [e,map_zero]),deep0.mpr ⟨w,?_⟩⟩
  have hwt : d2 i y * j2 t ^2 = d2 i (x^2-B)*j2 t^2 *j2 w := by
    rw [hz,hd,←map_mul,hw]
  rw [map_div₀,div_eq_iff hg]
  apply mul_right_cancel₀ (pow_ne_zero 2 ht)
  rw [hwt];ring

lemma xdbl {x y : K} (h : E.Nonsingular x y) (hy : y ≠ 0) :
    E.addX x x (E.slope x x y y) = (x^2-B)^2/(4*y^2) := by
  rw [x_add,m_dbl x hy]
  field_simp
  linear_combination -(16*D+32*x)*eqC h

theorem inv_dup (i : Bool) (h : E.Nonsingular x y) (hy : y ≠ 0) :
    let X := E.addX x x (E.slope x x y y)
    X ≠ 0 ∧ Deep i 2 (1/X) := by
  intro X
  obtain ⟨hn,hd⟩ := dup_integral i h
  unfold X;rw [xdbl h hy]
  refine ⟨div_ne_zero (pow_ne_zero _ hn) (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)),?_⟩
  rw [one_div,inv_div,show 4*y^2/(x^2-B)^2 = 2^2*(y/(x^2-B))^2 by rw [div_pow];ring]
  exact (deep_pow i 2).right (hd.pow 2).int
end F82
end

/-! ## Small82 -/

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 400000
attribute [local irreducible] Deep LocalU d2 D B E
variable {i : Bool} {n : ℕ} {x y : K}

lemma small_from_inv (hn : 0<n) (h : E.Nonsingular x y) (hx : x ≠ 0)
    (hinv : Deep i (2*n) (1/x)) : Small i n (pt h) := by
  let z := 1+(D*(1/x)+B*(1/x)^2)
  have hu : LocalU i z := ((hinv.left (deepD i)).add
    (((hinv.pow 2).left (deepB i)).weaken (k:=2*n) (by omega))).oneAdd (by omega)
  have he : y^2 = x^3*z := by rw [eqC h];unfold z;field_simp;ring
  have hy : y ≠ 0 := fun e => mul_ne_zero (pow_ne_zero 3 hx) hu.ne (by rw [←he,e];ring)
  have ht : Deep i n (tc x y) := by
    apply Deep.sqrt
    rw [show tc x y^2=(1/x)/z by unfold tc;rw [div_pow,neg_sq,he];have := hu.ne;field_simp]
    exact hinv.divU hu
  have hw : Deep i (3*n) (wc y) := by
    rw [show wc y=tc x y*(1/x) by unfold wc tc;field_simp]
    exact (ht.mul hinv).weaken (by omega)
  exact ⟨hy,ht,hw⟩

lemma small1 {x y : K} (h : E.Nonsingular x y) (hx : x ≠ 0 ∧ Deep i 2 (1/x)) : Small i 1 (pt h) := by
  apply small_from_inv (n:=1) (by decide) h hx.1
  rw [mul_one];exact hx.2

lemma small_two (i : Bool) (A : Pt) : Small i 1 (A+A) := by
  cases A with
  | zero => rw [←Point.zero_def,zero_add];exact small_zero ..
  | some x y h =>
    by_cases hy : y = 0
    · subst y;rw [Point.add_self_of_Y_eq (show (0:K) = E.negY x 0 by rw [negY_eq,neg_zero])]
      exact small_zero ..
    rw [Point.add_self_of_Y_ne (nY x hy)]
    exact small1 (x:=E.addX x x (E.slope x x y y)) _ (inv_dup i h hy)

def mult (k : ℕ) (P : Pt) := (2^k:ℕ) • P
lemma mult0 (P : Pt) : mult 0 P = P := by simp [mult]
lemma multSuc (k : ℕ) (P : Pt) : mult (k+1) P = mult k P + mult k P := by
  rw [mult,mult,pow_succ',mul_smul,two_smul]
lemma mult_add (n : ℕ) (A Z : Pt) : mult n (A+Z) = mult n A+mult n Z := by unfold mult;exact nsmul_add A Z (2^n)
lemma mult_neg (n : ℕ) (A : Pt) : mult n (-A) = -mult n A := by simp [mult]
lemma mult_kill (hn : 0<n) {A : Pt} (h : A+A=0) : mult n A=0 := by
  cases n with
  | zero => omega
  | succ k => rw [multSuc,←mult_add,h];simp [mult]

lemma small_mult (i : Bool) (A : Pt) (hn : 0<n) : Small i n (mult n A) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [multSuc]
    by_cases hk : k=0
    · rw [hk,mult0];exact small_two ..
    exact (ih (by omega)).twice (by omega)

end F82
end

/-! ## Coords82 -/

noncomputable section
namespace F82

def vec (a b c d : ℚ) : K := ⟨⟨a,c⟩,⟨b,d⟩⟩

def xp := vec (287/2) (-41/2) 0 0
def yp := vec (-1845) 287 (-287) 41
def xq := vec (634775/24) (-297329/72) (-168185/9) (8755/3)
def yq := vec (3710331799/432) (-579455603/432) (-1311792203/216) (204866999/216)
def xr := vec (125091/784) (-16673/784) (-41929/392) (6427/392)
def yr := vec (33065635/10976) (-5262449/10976) (-47113097/21952) (7268179/21952)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
lemma Pval : yp^2=xp*(xp-e)*(xp-f) := by decide +kernel
lemma Qval : yq^2=xq*(xq-e)*(xq-f) := by decide +kernel
lemma Rval : yr^2=xr*(xr-e)*(xr-f) := by decide +kernel
lemma Pgam : xp*xq ≃₂ inc gam :=
  ⟨vec (6187/6) (-323/2) (-2943/4) (1385/12),by decide +kernel⟩
lemma PH : (xp-e)*(xq-e) ≃₂ eta*inc a2 :=
  ⟨vec (-4525/12) (673/12) (3305/12) (-493/12),by decide +kernel⟩
lemma neP : yp ≠ 0 := by decide +kernel
lemma neQ : yq ≠ 0 := by decide +kernel
lemma neR : yr ≠ 0 := by decide +kernel

end F82
end

/-! ## Compute82 -/

noncomputable section
namespace F82

def dup (A : K × K) : K × K :=
  let m := (3*A.1^2+2*D*A.1+B)/(2*A.2)
  let X := m^2-D-A.1-A.1
  (X,m*(A.1-X)-A.2)
def iter (x y : K) : ℕ → K × K
  | 0 => (x,y)
  | k+1 => dup (iter x y k)
def init (x y : K) := -(iter x y 4).1 / (iter x y 4).2 / 16

def four (a b c d : K) := a+b*alK+c*S+d*(alK*S)
def cp := four 854 200 360 704
def cq := four 370 954 156 140
def cr := four 385 461 290 468

def isInt (q : ℚ) := q.den%2 = 1
def isOK (z : K) := isInt (z.re.re-z.im.re) ∧ isInt (2*z.im.re) ∧
  isInt (z.re.im-z.im.im) ∧ isInt (2*z.im.im)
def valid (x y c : K) := y ≠ 0 ∧ (iter x y 1).2 ≠ 0 ∧ (iter x y 2).2 ≠ 0 ∧
  (iter x y 3).2 ≠ 0 ∧ (iter x y 4).2 ≠ 0 ∧ isOK ((init x y-c)/128)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
theorem validP : valid xp yp cp := by unfold valid isOK isInt;decide +kernel
theorem validQ : valid xq yq cq := by unfold valid isOK isInt;decide +kernel
theorem validR : valid xr yr cr := by unfold valid isOK isInt;decide +kernel
end F82
end

/-! ## Initial82 -/

noncomputable section
namespace F82
open QuadraticAlgebra
set_option maxHeartbeats 400000

lemma odd_u (i : Bool) {x : ℤ} (hx : ¬2 ∣ x) : LocalU i (x:K) := by
  refine ⟨x,?_,by rw [map_intCast,map_intCast]⟩
  rw [unit_iff,map_intCast]
  intro h;apply hx
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp h

lemma rat_int (i : Bool) {q : ℚ} (h : isInt q) : Deep i 0 (q:K) := by
  have hn : Deep i 0 (q.num:K) := deep0.mpr ⟨q.num,by rw [map_intCast,map_intCast]⟩
  have hd : LocalU i ((q.den:ℤ):K) := odd_u i (by
    have h' : ¬ (2:ℕ) ∣ q.den := by unfold isInt at h;omega
    exact_mod_cast h')
  have he := hn.divU hd
  rw [Int.cast_natCast,←Rat.cast_def] at he
  exact he

lemma four_eq (x : K) : x =
    four (↑(x.re.re-x.im.re) : K) (↑(2*x.im.re) : K)
      (↑(x.re.im-x.im.im) : K) (↑(2*x.im.im) : K) := by
  ext <;> simp [four,alK,S,s,inc,root] <;> ring

lemma four_deep (i : Bool) (z : K) (h : isOK z) : Deep i 0 z := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  rw [four_eq z,four]
  exact (((rat_int i ha).add ((rat_int i hb).right (deepAl i))).add
    ((rat_int i hc).right (deepS i))).add
    ((rat_int i hd).right ((deepAl i).right (deepS i)))

lemma init_congr (i : Bool) {x y c : K} (h : valid x y c) : Deep i 7 (init x y-c) := by
  have g := four_deep i _ h.2.2.2.2.2
  have hh := (deep_pow i 7).right g
  rwa [show (2:K)^7=128 by norm_num,mul_div_cancel₀ _ (show (128:K) ≠ 0 by norm_num)] at hh
end F82
end

/-! ## Coordinates82 -/

noncomputable section
namespace F82
open scoped Classical
open QuadraticAlgebra
set_option maxHeartbeats 500000

abbrev V2 := Bool → O2
abbrev Z2 := ℤ_[2]
def integralPart (i : Bool) (x : K) : O2 :=
  if h : ∃ a, d2 i x = j2 a then h.choose else 0

variable {n : ℕ} {i : Bool} {x y : K} {a b : O2}
lemma part_spec (h : Deep i n x) : d2 i x = j2 (integralPart i x) := by
  have he := deep0.mp h.int
  rw [integralPart,dite_eq_left he];exact he.choose_spec
lemma part_eq (he : d2 i x = j2 a) : integralPart i x = a :=
  j_inj ((part_spec (deep0.mpr ⟨a,he⟩)).symm.trans he)
lemma part_zero (i : Bool) : integralPart i 0 = 0 := part_eq (by simp)
lemma part_dvd (h : Deep i n x) : (2:O2)^n ∣ integralPart i x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,part_eq ha⟩
lemma part_diff (hx : Deep i 0 x) (hy : Deep i 0 y) (h : Deep i n (x-y)) :
    (2:O2)^n ∣ integralPart i x-integralPart i y := by
  rw [←part_eq (i:=i) (a:=integralPart i x-integralPart i y) (x:=x-y) (by rw [map_sub,part_spec hx,part_spec hy,map_sub])]
  exact part_dvd h
lemma part_diff' (hx : d2 i x = j2 a) (hy : d2 i y = j2 b) (h : Deep i n (x-y)) :
    (2:O2)^n ∣ a-b := by
  rw [←part_eq hx,←part_eq hy]
  exact part_diff (deep0.mpr ⟨_,hx⟩) (deep0.mpr ⟨_,hy⟩) h

lemma repr_add (hx : d2 i x = j2 a) (hy : d2 i y = j2 b) : d2 i (x+y) = j2 (a+b) := by
  rw [map_add,hx,hy,map_add]
lemma repr_sub (hx : d2 i x = j2 a) (hy : d2 i y = j2 b) : d2 i (x-y) = j2 (a-b) := by
  rw [map_sub,hx,hy,map_sub]

def FR (a b c d : O2) (i : Bool) := a+b*alO i+c*piO 2+d*(alO i*piO 2)
def pR := FR 854 200 360 704
def qR := FR 370 954 156 140
def rR := FR 385 461 290 468
lemma map_cp (i : Bool) : d2 i cp = j2 (pR i) := by
  simp only [cp,four,pR,FR,map_add,map_mul,map_ofNat,al_d2,d2S,j2]
lemma map_cq (i : Bool) : d2 i cq = j2 (qR i) := by
  simp only [cq,four,qR,FR,map_add,map_mul,map_ofNat,al_d2,d2S,j2]
lemma map_cr (i : Bool) : d2 i cr = j2 (rR i) := by
  simp only [cr,four,rR,FR,map_add,map_mul,map_ofNat,al_d2,d2S,j2]

def m128 : Z2 →+* ZMod 128 := PadicInt.toZModPow 7
lemma m128_eq (z : Z2) : m128 z = 0 ↔ (2:Z2)^7 ∣ z := zero_modN z
lemma red7eq (h : (2:O2)^7 ∣ a-b) : redN 7 a = redN 7 b := by
  rw [←sub_eq_zero,←map_sub];exact (redN_zero _).mpr h
lemma m128_seven : m128 (2^7) = 0 := by rw [m128_eq]
lemma same128 {x y : Z2} (h : 2^7 ∣ x-y) : m128 x=m128 y := by
  rw [←sub_eq_zero,←map_sub];exact (m128_eq _).mpr h

lemma red7_al (i : Bool) : redN 7 (alO i) = if i then 103 else -102 := by
  have h : IsUnit (al true+102) := by
    rw [modunit]
    simp only [al,↓reduceIte,map_add,map_sub,map_one,map_ofNat,alpha2_mod];decide
  have hv : (2:Z2)^7 ∣ al true-103 := by
    apply h.dvd_mul_right.mp
    exact ⟨-82,by linear_combination al_sq true⟩
  obtain ⟨k,hk⟩ := hv
  have ha : al true = 103+2^7*k := by linear_combination hk
  have hb : al false = -102-2^7*k := by
    have j : al false+al true = 1 := by simp [al]
    linear_combination j-ha
  have hz : (2:OA 7)^7 = 0 := by decide +kernel
  cases i <;> simp only [alO,ha,hb,Bool.false_eq_true,↓reduceIte,map_add,map_sub,map_neg,
    map_mul,map_pow,map_ofNat,hz,zero_mul,add_zero,sub_zero]

end F82
end

/-! ## Functional82 -/

noncomputable section
namespace F82
open QuadraticAlgebra
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

abbrev VX (A : Type) [CommRing A] := Bool → Ext (2:A)
section
variable {A : Type} [CommRing A]
def c0 (x : VX A) := (x false).re
def c1 (x : VX A) := (x true).re
def c2 (x : VX A) := (x false).im
def c3 (x : VX A) := (x true).im
def mn (i j k : VX A → A) (p q r : VX A) : A :=
  i p*(j q*k r-k q*j r)-j p*(i q*k r-k q*i r)+k p*(i q*j r-j q*i r)
def ell (p q r x : VX A) : A :=
  -(mn c1 c2 c3 p q r)*c0 x + mn c0 c2 c3 p q r*c1 x -
  mn c0 c1 c3 p q r*c2 x + mn c0 c1 c2 p q r*c3 x

lemma ellP (p q r : VX A) : ell p q r p = 0 := by unfold ell mn;ring
lemma ellQ (p q r : VX A) : ell p q r q = 0 := by unfold ell mn;ring
lemma ellR (p q r : VX A) : ell p q r r = 0 := by unfold ell mn;ring
lemma ell_sub (p q r x y : VX A) : ell p q r (x-y) = ell p q r x - ell p q r y := by
  simp only [ell,c0,c1,c2,c3,Pi.sub_apply,re_sub,im_sub];ring
lemma ell_add (p q r x y : VX A) : ell p q r (x+y) = ell p q r x + ell p q r y := by
  simp only [ell,c0,c1,c2,c3,Pi.add_apply,re_add,im_add];ring
lemma ell0 (p q r : VX A) : ell p q r 0 = 0 := by simp [ell,c0,c1,c2,c3]
end

variable {p q r x y : V2} {n : ℕ}
lemma ell_dvd (p q r : V2) (h : ∀ i, (2:O2)^n ∣ x i) : (2:Z2)^n ∣ ell p q r x := by
  have he (i : Bool) : (2:Z2)^n ∣ (x i).re ∧ (2:Z2)^n ∣ (x i).im := by
    obtain ⟨w,hw⟩ := h i
    rw [hw,←map_ofNat (co 2) 2,←map_pow]
    simp only [co,re_mul,im_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero]
    exact ⟨dvd_mul_right ..,dvd_mul_right ..⟩
  unfold ell
  exact dvd_add (dvd_sub (dvd_add (dvd_mul_of_dvd_right (he false).1 _)
    (dvd_mul_of_dvd_right (he true).1 _)) (dvd_mul_of_dvd_right (he false).2 _))
    (dvd_mul_of_dvd_right (he true).2 _)

def vmod (x : V2) : VX (ZMod 128) := fun i => redN 7 (x i)
lemma map_ell (p q r x : V2) :
    m128 (ell p q r x) = ell (vmod p) (vmod q) (vmod r) (vmod x) := by
  simp only [ell,mn,map_mul,map_sub,map_add,map_neg];rfl

def p7 : VX (ZMod 128) := fun i => if i then ⟨78,40⟩ else ⟨38,104⟩
def q7 : VX (ZMod 128) := fun i => if i then ⟨72,112⟩ else ⟨86,84⟩
def r7 : VX (ZMod 128) := fun i => if i then ⟨124,110⟩ else ⟨83,42⟩
lemma vp : vmod pR = p7 := by
  funext i
  simp only [vmod,pR,FR,map_add,map_mul,map_ofNat,red7_al,redN_pi]
  revert i;decide +kernel
lemma vq : vmod qR = q7 := by
  funext i
  simp only [vmod,qR,FR,map_add,map_mul,map_ofNat,red7_al,redN_pi]
  revert i;decide +kernel
lemma vr : vmod rR = r7 := by
  funext i
  simp only [vmod,rR,FR,map_add,map_mul,map_ofNat,red7_al,redN_pi]
  revert i;decide +kernel

lemma ell128 (hp : vmod p=p7) (hq : vmod q=q7) (hr : vmod r=r7) (x : V2) :
    m128 (ell p q r x) = 112*m128 (c0 x)+48*m128 (c1 x)+88*m128 (c2 x) := by
  rw [map_ell,hp,hq,hr,ell]
  rw [show -mn c1 c2 c3 p7 q7 r7 = 112 by decide +kernel,
    show mn c0 c2 c3 p7 q7 r7 = 48 by decide +kernel,
    show mn c0 c1 c3 p7 q7 r7 = -88 by decide +kernel,
    show mn c0 c1 c2 p7 q7 r7 = 0 by decide +kernel]
  rw [zero_mul,add_zero,neg_mul,sub_neg_eq_add];rfl
def flipV (p : V2) : V2 := fun i => if i then -p i else p i
def flipV7 : VX (ZMod 128) := fun i => if i then -p7 i else p7 i
lemma flip_ell (hp : vmod p=p7) (hq : vmod q=q7) (hr : vmod r=r7) :
    m128 (ell p q r (flipV p)) = 64 := by
  have hf : vmod (flipV p) = flipV7 := by
    funext i
    have he := congrFun hp i
    cases i
    · exact he
    change redN 7 (-p true) = -p7 true
    rw [map_neg];exact congrArg Neg.neg he
  rw [map_ell,hp,hq,hr,hf];decide +kernel

end F82
end

/-! ## Places82 -/

noncomputable section
namespace F82
open QuadraticAlgebra
def rt (i : Bool) : ℝ := if i then -Real.sqrt 41 else Real.sqrt 41
def st (i : Bool) : ℝ := if i then -Real.sqrt 2 else Real.sqrt 2
def phiF (i : Bool) : F →+* ℝ := liftQ (Rat.castHom ℝ) (st i)
  (by cases i <;> simp [st])
def phi (i j : Bool) : K →+* ℝ := liftQ (phiF j) (rt i)
  (by rw [map_ofNat];cases i <;> simp [rt])

lemma phi_ex (g : K →+* ℝ) : ∃ i j, g = phi i j := by
  have hr : g r ^2 = Real.sqrt 41 ^2 := by rw [←map_pow,r_sq,map_ofNat,Real.sq_sqrt (by norm_num)]
  have hs : g S ^2 = Real.sqrt 2 ^2 := by rw [←map_pow,S_sq,map_ofNat,Real.sq_sqrt (by norm_num)]
  obtain ⟨i,hi⟩ : ∃ i, g r = rt i := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨j,hj⟩ : ∃ j, g S = st j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have hi' (z : F) : g (inc z) = phiF j z := by
    have he := decomp (g.comp inc) z
    have hR (a : ℚ) : (g.comp inc) (algebraMap ℚ F a) = (a:ℝ) := by
      exact DFunLike.congr_fun (RingHom.ext_rat ((g.comp inc).comp (algebraMap ℚ F)) (Rat.castHom ℝ)) a
    rw [hR,hR] at he
    change g (inc z) = _ + _ * g S at he
    rw [he,hj];rfl
  refine ⟨i,j,RingHom.ext fun x => ?_⟩
  rw [decomp g x]
  change g (inc _) + g (inc _) * g r = _
  rw [hi',hi',hi];rfl

lemma phi_vec (i j : Bool) (a b c d : ℚ) :
    phi i j (vec a b c d) = (a:ℝ) + b*rt i + c*st j + d*(rt i*st j) := by
  simp [phi,phiF,vec];ring
lemma evec : e = vec (41/2) (-3/2) (-41/2) (5/2) := by decide +kernel
lemma fvec : f = vec 41 (-5) (-41/2) (3/2) := by decide +kernel

lemma sq_bounds :
    64031/10000 < Real.sqrt 41 ∧ Real.sqrt 41 < 64032/10000 ∧
    14142/10000 < Real.sqrt 2 ∧ Real.sqrt 2 < 14143/10000 ∧
    90553/10000 < Real.sqrt 41 * Real.sqrt 2 ∧ Real.sqrt 41 * Real.sqrt 2 < 90554/10000 := by
  have a := Real.sq_sqrt (show (0:ℝ) ≤ 41 by norm_num)
  have b := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have c : (Real.sqrt 41 * Real.sqrt 2)^2 = 82 := by rw [mul_pow,a,b];norm_num
  have aux {x : ℝ} (h : 0 ≤ x) {a b : ℝ} (ha : a^2 < x^2) (hb : x^2 < b^2)
      (hp : 0 < b) : a < x ∧ x < b := by constructor <;> nlinarith
  have ar : 64031/10000 < Real.sqrt 41 ∧ Real.sqrt 41 < 64032/10000 :=
    aux (by positivity) (by rw [a];norm_num) (by rw [a];norm_num) (by norm_num)
  have br : 14142/10000 < Real.sqrt 2 ∧ Real.sqrt 2 < 14143/10000 :=
    aux (by positivity) (by rw [b];norm_num) (by rw [b];norm_num) (by norm_num)
  exact ⟨ar.1,ar.2,br.1,br.2,aux (by positivity) (by rw [c];norm_num) (by rw [c];norm_num) (by norm_num)⟩

abbrev g0 := phi false false
abbrev g1 := phi true true
abbrev g2 := phi false true
abbrev g3 := phi true false
lemma places :
    0 < g0 e ∧ g0 f < 0 ∧ 0 < g0 xp ∧ 0 < g0 xr ∧
    0 < g1 e ∧ g1 e < g1 f ∧ g1 e < g1 xp ∧ g1 e < g1 xr ∧
    0 < g2 e ∧ g2 xp < g2 e ∧ g2 e < g2 xr ∧
    g3 e < 0 ∧ g3 xr < 0 := by
  obtain ⟨a,b,c,d,h,j⟩ := sq_bounds
  rw [evec,fvec]
  norm_num [g0,g1,g2,g3,xp,xr,phi_vec,rt,st]
  all_goals constructor <;> first | linarith | skip
  all_goals repeat' first | constructor | linarith
end F82
end

/-! ## Kummer82 -/

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 1600000

def P : Pt := pt (ns.mpr Pval)
def Q : Pt := pt (ns.mpr Qval)
def R : Pt := pt (ns.mpr Rval)
def T : Pt := pt (ns.mpr (by simp : (0:K)^2=0*(0-e)*(0-f)))
def U : Pt := pt (ns.mpr (by simp : (0:K)^2=e*(e-e)*(e-f)))

theorem killed {x : K} (h : E.Nonsingular x 0) : pt h + pt h = 0 :=
  Point.add_of_Y_eq rfl (by rw [negY_eq,neg_zero])
theorem killT : T+T=0 := killed _
theorem killU : U+U=0 := killed _

def der (t : K) := 3*t^2+2*D*t+B
def adj (d x : K) : K := if x=0 then d else x
def mu (t : K) : Pt → K
  | .zero => 1
  | .some x _ _ => adj (der t) (x-t)

lemma dz : der 0 = e*f := by simp [der,B]
lemma de : der e = e*(e-f) := by
  unfold der B
  rw [←neg_neg D,←ef];ring

lemma der_ne {t : K} (ht : t=0 ∨ t=e) : der t ≠ 0 := by
  rcases ht with rfl|rfl
  · rw [dz];exact mul_ne_zero e_ne f_ne
  · rw [de];exact mul_ne_zero e_ne ef_ne

lemma mu_ne {t : K} (ht : t=0 ∨ t=e) (Z : Pt) : mu t Z ≠ 0 := by
  cases Z
  · exact one_ne_zero
  · rw [mu,adj]
    split
    · exact der_ne ht
    · assumption

lemma same_chord {a b c d z m : K} (hd : d ≠ 0) (h : a*b*c=z^2)
    (g : a*b+a*c+b*c+2*m*z=d) : adj d a * adj d b * adj d c ≃₂ 1 := by
  have ha (w : K) : w=0 → adj d w = d := fun hw => ite_eq_left hw
  have hb (w : K) : w≠0 → adj d w = w := fun hw => ite_eq_right hw
  have hz (h' : a*b*c=0) : z=0 := eq_zero_of_pow_eq_zero (h.symm.trans h')
  by_cases h1 : a=0
  · rw [hz (by rw [h1];ring),h1] at g
    have hh : b*c=d := by simpa using g
    have hn : b*c ≠ 0 := hh ▸ hd
    rw [ha _ h1,hb _ (left_ne_zero_of_mul hn),hb _ (right_ne_zero_of_mul hn)]
    exact ⟨d,by rw [mul_assoc,hh];ring⟩
  by_cases h2 : b=0
  · rw [hz (by rw [h2];ring),h2] at g
    have hh : a*c=d := by simpa using g
    have hn : a*c ≠ 0 := hh ▸ hd
    rw [hb _ h1,ha _ h2,hb _ (right_ne_zero_of_mul hn)]
    exact ⟨d,by rw [mul_right_comm,hh];ring⟩
  by_cases h3 : c=0
  · rw [hz (by rw [h3];ring),h3] at g
    have hh : a*b=d := by simpa using g
    rw [hb _ h1,hb _ h2,ha _ h3,hh];exact ⟨d,by ring⟩
  rw [hb _ h1,hb _ h2,hb _ h3];exact ⟨z,by rw [h,one_mul]⟩

theorem mu_add {t : K} (ht : t=0 ∨ t=e) (A C : Pt) :
    mu t (A+C) ≃₂ mu t A * mu t C := by
  cases A with
  | zero => rw [←Point.zero_def,zero_add,show mu t 0 = 1 from rfl,one_mul];exact Same.refl _
  | some x y h =>
    cases C with
    | zero => rw [←Point.zero_def,add_zero,show mu t 0 = 1 from rfl,mul_one];exact Same.refl _
    | some u v g =>
      have hn := mul_ne_zero (mu_ne ht (pt h)) (mu_ne ht (pt g))
      apply Same.cancel _ hn
      by_cases ne : x=u ∧ y=E.negY u v
      · rw [Point.add_of_Y_eq ne.1 ne.2,show mu t 0 = 1 from rfl,one_mul]
        change adj _ (x-t) * adj _ (u-t) ≃₂ 1
        rw [ne.1];exact ⟨_,by rw [one_mul,sq]⟩
      rw [Point.add_some ne,mul_comm]
      let m := E.slope x u y v
      let X := E.addX x u m
      let z := y-m*(x-t)
      have hm : x*u+x*X+u*X+2*m*(y-m*x)=B := (chord h g ne).1
      have he : (x-t)*(u-t)+(x-t)*(X-t)+(u-t)*(X-t)+2*m*z=der t := by
        unfold X z der;unfold X at hm;rw [x_add] at hm ⊢
        linear_combination hm
      have hr : t^3+D*t^2+B*t=0 := by
        rcases ht with rfl|rfl
        · ring
        · rw [←neg_neg D,←ef,B];ring
      have hh : (x-t)*(u-t)*(X-t)=z^2 := by
        unfold X z;unfold X at hm;rw [x_add] at hm ⊢
        linear_combination (x-t)*hm - eqC h - hr
      exact same_chord (der_ne ht) hh he

theorem plain {x y : K} (h : E.Nonsingular x y) (hy : y ≠ 0) :
    mu 0 (pt h) = x ∧ mu e (pt h) = x-e := by
  have hn : x*(x-e)*(x-f) ≠ 0 := (ns.mp h) ▸ pow_ne_zero _ hy
  have hl := left_ne_zero_of_mul hn
  simp only [mu,true_and,adj,sub_zero,ite_eq_right (left_ne_zero_of_mul hl),ite_eq_right (right_ne_zero_of_mul hl)]
lemma pq1 : mu 0 (P+Q) ≃₂ inc gam := by
  apply (mu_add (Or.inl rfl) P Q).trans
  rw [P,Q,(plain _ neP).1,(plain _ neQ).1];exact Pgam
lemma pq2 : mu e (P+Q) ≃₂ eta*inc a2 := by
  apply (mu_add (Or.inr rfl) P Q).trans
  rw [P,Q,(plain _ neP).2,(plain _ neQ).2];exact PH
end F82
end

/-! ## ModTwo82 -/

/-! Generation modulo doubling suffices for the argument. -/
noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 1600000

variable {t : K} {g : K →+* ℝ} {A Z : Pt}
def plus (g : K →+* ℝ) (t : K) (A : Pt) : Prop := 0 < g (mu t A)
lemma plus_add (ht : t=0 ∨ t=e) (h : 0 < g (mu t A) * g (mu t Z)) : plus g t (A+Z) := by
  obtain ⟨v,hv⟩ := mu_add ht A Z
  have hn : v ≠ 0 := fun he => mu_ne ht (A+Z) (by simp [hv,he])
  have hg : g v ≠ 0 := fun hv => hn (g.injective (hv.trans (map_zero g).symm))
  unfold plus;rw [hv,map_mul,map_mul,map_pow]
  exact mul_pos h (sq_pos_of_ne_zero hg)

lemma keep (ht : t=0 ∨ t=e) (h : plus g t A) (j : plus g t Z) : plus g t (A+Z) :=
  plus_add ht (mul_pos h j)

def Back (C : Pt → Prop) (Z : Pt) := ∀ A, C (A+Z) → C A
lemma move (C H : Pt → Prop) (A Z : Pt) (h : H A) (hZ : ∀ Y, H Y → H (Y+Z))
    (hc : Back C Z) (ht : t=0 ∨ t=e) (hg : g (mu t Z) < 0) :
    ∃ Y, H Y ∧ plus g t Y ∧ (C Y → C A) := by
  have hn := g.injective.ne (mu_ne ht A)
  rw [map_zero] at hn
  rcases lt_or_gt_of_ne hn with hh|hh
  · exact ⟨A+Z,hZ _ h,plus_add ht (mul_pos_of_neg_of_neg hh hg),hc _⟩
  exact ⟨A,h,hh,id⟩

def RealPos (Y : Pt) := ((plus g0 0 Y ∧ plus g1 e Y) ∧ plus g2 e Y) ∧ plus g3 0 Y

theorem adjust (C : Pt → Prop) (hT : Back C T) (hU : Back C U)
    (hP : Back C P) (hR : Back C R) (X : Pt) :
    ∃ Y, RealPos Y ∧ (C Y → C X) := by
  obtain ⟨h0,hf,hp,hr,h1,hl,ip,ir,h2,jp,jr,h3,kr⟩ := places
  have ht : g0 (mu 0 T) < 0 := by
    change g0 (adj (der 0) (0-0)) < 0
    rw [sub_zero,adj,ite_eq_left rfl,dz,map_mul]
    exact mul_neg_of_pos_of_neg h0 hf
  have hu : g1 (mu e U) < 0 := by
    change g1 (adj (der e) (e-e)) < 0
    rw [sub_self,adj,ite_eq_left rfl,de,map_mul,map_sub]
    exact mul_neg_of_pos_of_neg h1 (sub_neg.mpr hl)
  have gu : plus g0 0 U := by
    change 0 < g0 (adj (der 0) (e-0))
    rw [sub_zero,adj,ite_eq_right e_ne];exact h0
  have pp := plain (ns.mpr Pval) neP
  have rr := plain (ns.mpr Rval) neR
  have p0 : plus g0 0 P := by unfold plus P;rw [pp.1];exact hp
  have p1 : plus g1 e P := by unfold plus P;rw [pp.2,map_sub];exact sub_pos.mpr ip
  have p2 : g2 (mu e P) < 0 := by unfold P;rw [pp.2,map_sub];exact sub_neg.mpr jp
  have r0 : plus g0 0 R := by unfold plus R;rw [rr.1];exact hr
  have r1 : plus g1 e R := by unfold plus R;rw [rr.2,map_sub];exact sub_pos.mpr ir
  have r2 : plus g2 e R := by unfold plus R;rw [rr.2,map_sub];exact sub_pos.mpr jr
  have r3 : g3 (mu 0 R) < 0 := by unfold R;rw [rr.1];exact kr
  obtain ⟨X1,_,a,ca⟩ := move C (fun _ => True) X T trivial (fun _ h => h) hT (Or.inl rfl) ht
  obtain ⟨X2,b,c,cb⟩ := move C (plus g0 0) X1 U a
    (fun _ h => keep (Or.inl rfl) h gu) hU (Or.inr rfl) hu
  obtain ⟨X3,d,l,cc⟩ := move C (fun Y => plus g0 0 Y ∧ plus g1 e Y) X2 P ⟨b,c⟩
    (fun _ h => ⟨keep (Or.inl rfl) h.1 p0,keep (Or.inr rfl) h.2 p1⟩) hP (Or.inr rfl) p2
  obtain ⟨X4,k,j,cd⟩ := move C (fun Y => (plus g0 0 Y ∧ plus g1 e Y) ∧ plus g2 e Y) X3 R ⟨d,l⟩
    (fun _ h => ⟨⟨keep (Or.inl rfl) h.1.1 r0,keep (Or.inr rfl) h.1.2 r1⟩,
      keep (Or.inr rfl) h.2 r2⟩) hR (Or.inl rfl) r3
  exact ⟨X4,⟨k,j⟩,fun h => ca (cb (cc (cd h)))⟩

lemma toPos {x y : K} (h : E.Nonsingular x y) (hy : y ≠ 0) (hs : RealPos (pt h)) :
    Pos x ∧ Pos (x-e) := by
  obtain ⟨h0,hf,_,_,h1,_,_,_,h2,_,_,h3,_⟩ := places
  obtain ⟨hx,he⟩ := plain h hy
  simp only [RealPos,plus,hx,he,map_sub] at hs
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := hs
  have hh : 0 < g0 (x-e) := by
    have hm := congrArg g0 (ns.mp h)
    rw [map_pow,map_mul,map_mul,map_sub g0 x f] at hm
    have hn := g0.injective.ne hy
    rw [map_zero] at hn
    have hl := sq_pos_of_ne_zero hn
    rw [hm] at hl
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hl (sub_nonneg.mpr (hf.trans a).le)) a.le
  constructor
  · intro z;obtain ⟨i,j,rfl⟩ := phi_ex z
    cases i <;> cases j
    · exact a
    · exact h2.trans (sub_pos.mp c)
    · exact d
    · exact h1.trans (sub_pos.mp b)
  intro z;obtain ⟨i,j,rfl⟩ := phi_ex z
  rw [map_sub]
  cases i <;> cases j
  · rwa [map_sub] at hh
  · exact c
  · exact sub_pos.mpr (h3.trans d)
  · exact b

lemma byAffine (C : Pt → Prop) (hk : ∀ Z, Z+Z=0 → C Z) (X : Pt)
    (hh : ∀ {x y : K} (h : E.Nonsingular x y), y ≠ 0 → X = pt h → C X) : C X := by
  cases X with
  | zero => apply hk;rw [←Point.zero_def,zero_add]
  | some x y h =>
    by_cases hy : y=0
    · subst y;exact hk _ (killed h)
    exact hh h hy rfl

theorem modTwo (C : Pt → Prop) (hk : ∀ Z, Z+Z=0 → C Z)
    (hd : ∀ Z, C (Z+Z)) (hT : Back C T) (hU : Back C U)
    (hP : Back C P) (hQ : Back C Q) (hR : Back C R) (X : Pt) : C X := by
  have ker (V : Pt) (a : mu 0 V ≃₂ 1) (b : mu e V ≃₂ 1) : C V := by
    apply byAffine C hk
    rintro x y h hy rfl
    obtain ⟨h1,h2⟩ := plain h hy
    have hn := mu_ne (Or.inl rfl) (pt h)
    have hn' := mu_ne (Or.inr rfl) (pt h)
    rw [h1] at a hn
    rw [h2] at b hn'
    obtain ⟨Z,hz⟩ := halve_of h hn hn' a b
    rw [←hz];exact hd _
  obtain ⟨Y,hY,c⟩ := adjust _ hT hU hP hR X
  apply c
  apply byAffine C hk
  rintro x y h hy rfl
  obtain ⟨hx,he⟩ := toPos h hy hY
  obtain ⟨h1,h2⟩ := plain h hy
  rcases pos_classes hx he hy (ns.mp h) with ⟨a,b⟩|⟨a,b⟩
  · exact ker _ (by rw [h1];exact a) (by rw [h2];exact b)
  apply hP
  apply hQ
  rw [add_assoc]
  apply ker
  · apply (mu_add (Or.inl rfl) _ _).trans
    rw [h1]
    exact (a.trans (pq1.symm (mu_ne (Or.inl rfl) _))).left
  · apply (mu_add (Or.inr rfl) _ _).trans
    rw [h2]
    exact (b.trans (pq2.symm (mu_ne (Or.inr rfl) _))).left
end F82
end

/-! ## Rows82 -/

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 450000
attribute [local irreducible] tc wc Deep LocalU d2 D B E

variable {i : Bool} {k n : ℕ} {A C : Pt}

def rn (n : ℕ) (A : Pt) := tt (mult n A)/2^n
def row (n : ℕ) (A : Pt) : V2 := fun i => integralPart i (rn n A)

lemma rn_int (i : Bool) (A : Pt) (hn : 0<n) : Deep i 0 (rn n A) :=
  ((small_mult i A hn).dep.scale (k:=n) le_rfl).int
lemma row_spec (i : Bool) (A : Pt) (hn : 0<n) : d2 i (rn n A) = j2 (row n A i) :=
  part_spec (rn_int i A hn)

lemma rn_add (i : Bool) (hn : 0<n) (A C : Pt) :
    Deep i (2*n) (rn n (A+C)-(rn n A + rn n C)) := by
  have h := (small_add hn (small_mult i A hn) (small_mult i C hn)).2
  rw [rn,rn,rn,mult_add,←add_div,←sub_div]
  exact (h.scale (k:=n) (by omega)).weaken (by omega)
lemma row_add (i : Bool) (hn : 0<n) (A C : Pt) :
    (2:O2)^(2*n) ∣ row n (A+C) i - (row n A i + row n C i) :=
  part_diff' (row_spec i _ hn) (repr_add (row_spec i _ hn) (row_spec i _ hn))
    (rn_add i hn A C)

lemma rn_succ {a : ℕ} (hn : 0<a+n) (h : Small i (a+n) (mult n A)) :
    Deep i (3*a+2*n-1) (rn (n+1) A - rn n A) := by
  have hh := (small_add hn h h).2
  rw [rn,rn,multSuc]
  rw [show ∀ t z : K, z/2^(n+1)-t/2^n=(z-(t+t))/2^(n+1) by
    intro t z;rw [pow_succ];field_simp;ring]
  exact (hh.scale (k:=n+1) (by omega)).weaken (by omega)

lemma stable (i : Bool) (A : Pt) (hn : 4 ≤ n) :
    (2:O2)^7 ∣ row n A i - row 4 A i := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := rn_succ (i:=i) (n:=n) (a:=0) (A:=A) (by omega)
      (by rw [zero_add];exact small_mult i A (by omega))
    have hd := part_diff' (row_spec i A (show 0<n+1 by omega)) (row_spec i A (show 0<n by omega))
      (h.weaken (k:=7) (by omega))
    simpa only [sub_add_sub_cancel] using dvd_add hd ih

lemma ttneg (A : Pt) : tt (-A) = -tt A := by
  cases A with
  | zero => rw [←Point.zero_def,neg_zero,show tt 0=0 from rfl,neg_zero]
  | some x y h =>
    rw [Point.neg_some,tt,tt,negY_eq]
    unfold tc;rw [div_neg]
lemma row_neg (hn : 0<n) (A : Pt) : row n (-A) = -row n A := by
  funext i
  apply part_eq
  rw [show rn n (-A) = -rn n A by rw [rn,rn,mult_neg,ttneg,neg_div],
    map_neg,row_spec i A hn,Pi.neg_apply,map_neg]

lemma row_kill (hn : 0<n) (h : A+A=0) : row n A = 0 := by
  funext i
  rw [row,rn,mult_kill hn h,show tt 0=0 from rfl,zero_div,part_zero];rfl

end F82
end

/-! ## Annihilate82 -/

/-! At each precision we use an exact determinant over the 2-adic integers. Induction from generation modulo doubling gives divisibility for all points. -/
noncomputable section
namespace F82
set_option maxHeartbeats 500000
variable {k n : ℕ}

def Lk (k : ℕ) : V2 → Z2 := ell (row k P) (row k Q) (row k R)
def val (k : ℕ) (A : Pt) := Lk k (row k A)
lemma val_add (hk : 0<k) (A C : Pt) :
    (2:Z2)^(2*k) ∣ val k (A+C) - (val k A + val k C) := by
  unfold val Lk;rw [←ell_add,←ell_sub]
  exact ell_dvd _ _ _ (fun i => row_add i hk A C)
lemma val_tor (hk : 0<k) {A : Pt} (ha : A+A=0) : val k A = 0 := by
  rw [val,row_kill hk ha,Lk,ell0]

lemma unadd {a b : Z2} (h : (2:Z2)^n ∣ a-b) (g : (2:Z2)^n ∣ b) :
    (2:Z2)^n ∣ a := by simpa only [sub_add_cancel] using dvd_add h g
lemma zero_back (hk : 0<k) (hn : n ≤ 2*k) {C : Pt} (hz : val k C = 0) :
    Back (fun A => (2:Z2)^n ∣ val k A) C := by
  intro A ha
  have h := val_add hk A C
  rw [hz,add_zero] at h
  simpa only [sub_sub_cancel] using dvd_sub ha ((pow_dvd_pow _ hn).trans h)

theorem annihilate (hk : 0<k) (hn : n ≤ 2*k) (A : Pt) : (2:Z2)^n ∣ val k A := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    refine modTwo (fun Z => (2:Z2)^(n+1) ∣ val k Z) (fun Z h => ?_) (fun Z => ?_)
      (zero_back hk hn (val_tor hk killT)) (zero_back hk hn (val_tor hk killU))
      (zero_back hk hn (ellP _ _ _)) (zero_back hk hn (ellQ _ _ _))
      (zero_back hk hn (ellR _ _ _)) A
    · rw [val_tor hk h];exact dvd_zero _
    apply unadd ((pow_dvd_pow _ hn).trans (val_add hk Z Z))
    rw [pow_succ',←two_mul];exact mul_dvd_mul_left _ (ih (by omega) Z)

lemma vanish (hk : 0<k) (hn : n ≤ 2*k) (A : Pt) (v : V2)
    (h : ∀ i, (2:O2)^n ∣ v i-row k A i) : (2:Z2)^n ∣ Lk k v := by
  apply unadd (b:=val k A) _ (annihilate hk hn A)
  unfold val Lk;rw [←ell_sub]
  exact ell_dvd _ _ _ h
end F82
end

/-! ## Directions82 -/

noncomputable section
namespace F82
open QuadraticAlgebra
set_option maxHeartbeats 500000
attribute [local irreducible] tc wc Deep LocalU d2 D B E

variable {A : Pt} {i : Bool} {a n : ℕ}

def Close (i : Bool) (a : ℕ) (A : Pt) (d : Z2) : Prop :=
  Small i a A ∧ ∃ t : O2,
    d2 i (tt A) = j2 (2^a * (co 2 d + 8*t))

lemma close_of {d : Z2} {z : K} (h : Small i a A) (hd : d2 i z=j2 (co 2 d))
    (he : Deep i (a+3) (tt A-2^a*z)) : Close i a A d := by
  unfold Deep at he
  obtain ⟨t,ht⟩ := he
  refine ⟨h,t,?_⟩
  rw [map_sub,map_mul,hd,map_pow,map_ofNat,←map_ofNat j2 2,←map_pow,←map_mul] at ht
  rw [sub_eq_iff_eq_add.mp ht,←map_add,pow_add]
  congr 1;ring

lemma close_mult (ha : 3≤a) (h : Small i a A) (n : ℕ) : Small i (a+n) (mult n A) := by
  induction n with
  | zero => rwa [mult0,add_zero]
  | succ n ih =>
    rw [multSuc,←Nat.add_assoc]
    exact ih.twice (by omega)

lemma near_rn (ha : 3≤a) (h : Small i a A) (n : ℕ) : Deep i (a+3) (rn n A-tt A) := by
  induction n with
  | zero => rw [rn,mult0,pow_zero,div_one,sub_self];exact deep_zero ..
  | succ n ih =>
    have hg := rn_succ (by omega : 0<a+n) (close_mult ha h n)
    simpa only [sub_add_sub_cancel] using
      (hg.weaken (k:=a+3) (by omega)).add ih

lemma close_row {d : Z2} (ha : 3≤a) (hn : 0<n) (h : Close i a A d) :
    ∃ t : O2, row n A i = 2^a * (co 2 d + 8*t) := by
  obtain ⟨hs,t,ht⟩ := h
  obtain ⟨z,hz⟩ := part_diff' (row_spec i A hn) ht (near_rn ha hs n)
  exact ⟨t+z,by rw [sub_eq_iff_eq_add.mp hz,pow_add];ring⟩

def dirV (d : Z2) (t : V2) : V2 := fun i => co 2 d + 8*t i
def sc (n : ℕ) (t : V2) : V2 := fun i => 2^n * t i

lemma ell_sc (p q r t : V2) (n : ℕ) : ell p q r (sc n t) = 2^n*ell p q r t := by
  have he (i : Bool) : sc n t i = co 2 (2^n)*t i := by rw [sc,map_pow,map_ofNat]
  simp only [ell,c0,c1,c2,c3,he,co,re_mul,im_mul,algebraMap_re,algebraMap_im];ring

lemma cdir (d : Z2) (v : O2) :
    (co 2 d+8*v).re = d+8*v.re ∧ (co 2 d+8*v).im = 8*v.im := by
  rw [←map_ofNat (co 2) 8]
  simp only [co,re_add,im_add,re_mul,im_mul,algebraMap_re,algebraMap_im]
  constructor <;> ring

lemma dir_ell {p q r : V2} (hp : vmod p=p7) (hq : vmod q=q7) (hr : vmod r=r7)
    (d : Z2) (t : V2) :
    2*m128 (ell p q r (dirV d t)) = 64*m128 d ∧
    8*m128 (ell p q r (flipV (dirV d t))) = 0 := by
  have h : (128:ZMod 128) = 0 := by decide
  rw [ell128 hp hq hr,ell128 hp hq hr]
  simp only [c0,c1,c2,flipV,dirV,Bool.false_eq_true,↓reduceIte,re_neg,
    (cdir d (t false)).1,(cdir d (t true)).1,(cdir d (t false)).2,
    map_add,map_mul,map_ofNat,map_neg]
  constructor
  · linear_combination (2*m128 d+14*m128 (t false).re+6*m128 (t true).re+
        11*m128 (t false).im)*h
  · linear_combination (4*m128 d+56*m128 (t false).re-24*m128 (t true).re+
        44*m128 (t false).im)*h

end F82
end

/-! ## Certified82 -/

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 500000
attribute [local irreducible] Deep LocalU d2 D B E

def At (Z : Pt) (a : K × K) : Prop := ∃ h : E.Nonsingular a.1 a.2, Z = pt h

lemma at_pt {x y : K} (h : E.Nonsingular x y) {a : K × K} (hx : x=a.1) (hy : y=a.2) :
    At (pt h) a := by
  subst x;subst y;exact ⟨h,rfl⟩

lemma At.dbl {A : Pt} {a : K × K} (h : At A a) (hy : a.2 ≠ 0) :
    At (A+A) (dup a) := by
  obtain ⟨h,rfl⟩ := h
  unfold pt;rw [Point.add_self_of_Y_ne (nY _ hy)]
  apply at_pt (x:=E.addX a.1 a.1 (E.slope a.1 a.1 a.2 a.2)) (y:=E.addY a.1 a.1 a.2 (E.slope a.1 a.1 a.2 a.2))
  · simp only [dup,x_add,m_dbl _ hy]
  · simp only [dup,y_add,x_add,m_dbl _ hy]

lemma at4 {x y c : K} (h : E.Nonsingular x y) (v : valid x y c) :
    rn 4 (pt h) = init x y := by
  obtain ⟨hy,h1,h2,h3,_,_⟩ := v
  have g : At (pt h) (x,y) := ⟨h,rfl⟩
  have step {k : ℕ} (hh : At (mult k (pt h)) (iter x y k))
      (h' : (iter x y k).2 ≠ 0) : At (mult (k+1) (pt h)) (iter x y (k+1)) := by
    rw [multSuc,iter];exact hh.dbl h'
  have hh0 : At (mult 0 (pt h)) (iter x y 0) := by rw [mult0,iter];exact g
  obtain ⟨H,hH⟩ := step (step (step (step hh0 hy) h1) h2) h3
  rw [rn,hH,show (2:K)^4=16 by norm_num];rfl

lemma atMod {n : ℕ} (hn : 4 ≤ n) {x y c : K} {z : V2}
    (h : E.Nonsingular x y) (v : valid x y c) (hz : ∀ i, d2 i c=j2 (z i)) :
    vmod (row n (pt h)) = vmod z := by
  funext i
  apply red7eq
  have h4 := row_spec i (pt h) (show 0<4 by decide)
  rw [at4 h v] at h4
  have hi := part_diff' h4 (hz i) (init_congr i v)
  simpa only [sub_add_sub_cancel] using dvd_add (stable i (pt h) hn) hi

lemma certP {n : ℕ} (hn : 4 ≤ n) : vmod (row n P) = p7 :=
  (atMod hn (ns.mpr Pval) validP map_cp).trans vp
lemma certQ {n : ℕ} (hn : 4 ≤ n) : vmod (row n Q) = q7 :=
  (atMod hn (ns.mpr Qval) validQ map_cq).trans vq
lemma certR {n : ℕ} (hn : 4 ≤ n) : vmod (row n R) = r7 :=
  (atMod hn (ns.mpr Rval) validR map_cr).trans vr
end F82
end

/-! ## Obstruction82 -/

noncomputable section
namespace F82
set_option maxHeartbeats 500000

variable {A : Pt} {a k : ℕ} {d : Z2}

theorem same_sign (ha : 3 ≤ a) (hd : IsUnit d) (h : ∀ i, Close i a A d) : False := by
  let k := a+4
  have hk : 4 ≤ k := by omega
  have hk' : 0 < k := by omega
  have he := annihilate hk' (show a+7 ≤ 2*k by omega) A
  choose t ht using fun i => close_row ha hk' (h i)
  have hr : row k A = sc a (dirV d t) := funext ht
  rw [val,hr,Lk,ell_sc,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)] at he
  have hv := (dir_ell (certP hk) (certQ hk) (certR hk) d t).1
  rw [(m128_eq _).mpr he,mul_zero] at hv
  have hh := (hd.map m128).dvd_mul_right (a:=0) (b:=64)
  have hz := hh.mp (show (0:ZMod 128) ∣ 64*m128 d by rw [←hv])
  exact (show (64:ZMod 128) ≠ 0 by decide) (zero_dvd_iff.mp hz)

lemma close_shift {i : Bool} (hk : 4 ≤ k) (ha : 3 ≤ a) (h : Close i a (A + -P) d) :
    ∃ t : O2, (2:O2)^7 ∣ (row k P i + 2^a * (co 2 d + 8*t))-row k A i := by
  have hk' : 0 < k := by omega
  obtain ⟨t,ht⟩ := close_row ha hk' h
  have h' := row_add i hk' A (-P)
  rw [row_neg hk',Pi.neg_apply,ht] at h'
  refine ⟨t,?_⟩
  convert (pow_dvd_pow _ (show 7 ≤ 2*k by omega)).trans h' using 1
  ring

theorem opposite (ha : 3 ≤ a)
    (h : Close false a (A + -P) d) (h' : Close true a (-A + -P) d) : False := by
  have hk : 4 ≤ 4 := by decide
  obtain ⟨u,hu⟩ := close_shift hk ha h
  obtain ⟨v,hv⟩ := close_shift hk ha h'
  rw [row_neg (by decide),Pi.neg_apply] at hv
  let t : V2 := fun i => if i then v else u
  let w := flipV (row 4 P)+sc a (flipV (dirV d t))
  have he : ∀ i, (2:O2)^7 ∣ w i-row 4 A i := by
    intro i
    cases i
    · exact hu
    · simp only [w,Pi.add_apply,flipV,sc,dirV,t,↓reduceIte,mul_neg]
      convert dvd_neg.mpr hv using 1
      ring
  have hz := (m128_eq _).mpr (vanish (k:=4) (by decide) (by decide) A w he)
  have hl := (dir_ell (certP hk) (certQ hk) (certR hk) d t).2
  unfold w Lk at hz
  rw [ell_add,ell_sc,map_add,map_mul,map_pow,map_ofNat,flip_ell (certP hk) (certQ hk) (certR hk)] at hz
  have hpow : (2:ZMod 128)^a = 2^(a-3)*8 := by
    rw [show (8:ZMod 128)=2^3 by decide,←pow_add,Nat.sub_add_cancel ha]
  rw [hpow,mul_assoc,hl,mul_zero,add_zero] at hz
  exact (by decide : (64:ZMod 128) ≠ 0) hz

theorem obstruct (ha : 3 ≤ a) (hd : IsUnit d)
    (hs : ∀ i, Close i a (A + -P) d ∨ Close i a (-A + -P) d) : False := by
  rcases hs false with h|h <;> rcases hs true with h'|h'
  · exact same_sign ha hd (A:=A + -P) (by rintro (_|_) <;> assumption)
  · exact opposite ha h h'
  · exact opposite ha h (by rwa [neg_neg])
  · exact same_sign ha hd (A:=-A + -P) (by rintro (_|_) <;> assumption)
end F82
end

/-! ## Branches82 -/

noncomputable section
namespace F82
open QuadraticAlgebra
set_option maxHeartbeats 450000
set_option maxRecDepth 10000
variable {x y : K} {i : Bool} {n : ℕ}

lemma localM (h : LocalU i x) (g : LocalU i y) : LocalU i (x*y) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := g
  exact ⟨u*v,hu.mul hv,by rw [map_mul,he,hf,map_mul]⟩
lemma localD (h : LocalU i x) (g : LocalU i y) : LocalU i (x/y) := by
  rw [div_eq_mul_inv];exact localM h g.inv

lemma natD (i : Bool) (k : ℕ) [k.AtLeastTwo] : Deep i 0 (OfNat.ofNat k) :=
  deep0.mpr ⟨OfNat.ofNat k,by rw [map_ofNat,map_ofNat]⟩

lemma intD (i : Bool) (k : ℤ) : Deep i 0 k :=
  deep0.mpr ⟨k,by rw [map_intCast,map_intCast]⟩

lemma halfD (h : Deep i (n+1) x) : Deep i n (x/2) := by
  simpa only [pow_one,Nat.add_sub_cancel] using h.scale (k:=1) (by omega)
lemma oneU {x : K} (h : Deep i n (x-1)) (hn : 0<n) : LocalU i x := by
  simpa only [add_sub_cancel] using h.oneAdd hn

lemma product_integral {z : K} (h : Deep i 0 (z*(z+1))) : Deep i 0 z := by
  obtain ⟨w,hw⟩ := deep0.mp h
  obtain ⟨a,t,ht,hat⟩ := norm_rep (d2 i z)
  have he : a*(a+t) = w*t^2 := by
    apply j_inj
    rw [map_mul,map_add,map_mul,map_pow,←hat,←hw,map_mul,map_add,map_one]
    ring
  have hu : IsUnit t := by
    rcases ht with ht|ht
    · rw [ht];exact isUnit_one
    rw [ht] at he
    apply unit_iff.mpr
    intro hh
    have hf := congrArg (red 2) he
    simp [hh] at hf
  obtain ⟨b,hb⟩ := hu.dvd (a:=a)
  refine deep0.mpr ⟨b,mul_right_cancel₀ (j_nz hu.ne_zero) ?_⟩
  rw [hat,hb,map_mul,mul_comm]

attribute [local irreducible] Deep d2
set_option maxHeartbeats 180000 in
lemma branches (h : Deep i 5 (x^2-1)) : Deep i 4 (x-1) ∨ Deep i 4 (-x-1) := by
  let z := (x-1)/2
  have he : Deep i 3 (z*(z+1)) := by
    rw [show z*(z+1)=(x^2-1)/2^2 by unfold z;ring]
    exact (h.scale (k:=2) (by decide)).weaken (by decide)
  obtain ⟨u,hu⟩ := deep0.mp (product_integral he.int)
  by_cases hz : IsUnit u
  · right
    have hh := he.divU (show LocalU i z from ⟨u,hz,hu⟩)
    rw [mul_div_cancel_left₀ _ (LocalU.ne (show LocalU i z from ⟨u,hz,hu⟩))] at hh
    rw [show -x-1 = -(2*(z+1)) by unfold z;ring]
    exact ((deep_two i).mul hh).neg.weaken (by decide)
  left
  have hz' : LocalU i (z+1) := by
    have hr : red 2 u = 0 := not_not.mp (mt unit_iff.mpr hz)
    refine ⟨u+1,unit_iff.mpr ?_,by rw [map_add,map_one,hu,map_add,map_one]⟩
    rw [map_add,map_one,hr,zero_add];decide
  have hh := he.divU hz'
  rw [mul_div_cancel_right₀ _ hz'.ne] at hh
  rw [show x-1 = 2*z by unfold z;ring]
  exact ((deep_two i).mul hh).weaken (by decide)

lemma lift_odd_div {m l : ℤ} (hm : ¬2∣m) (hl : ¬2∣l) :
    ∃ d : Z2, IsUnit d ∧ ∀ i, d2 i ((l:K)/m)=j2 (co 2 d) := by
  have aux {a : ℤ} (ha : ¬2∣a) : IsUnit (a:Z2) := by
    rw [modunit,map_intCast]
    exact fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h)
  have hu := aux hm
  obtain ⟨d,hd⟩ := hu.dvd (a:=(l:Z2))
  have hg : IsUnit d := isUnit_of_mul_isUnit_right (hd ▸ aux hl : IsUnit ((m:Z2)*d))
  refine ⟨d,hg,fun i => ?_⟩
  rw [map_div₀,div_eq_iff (show d2 i (m:K) ≠ 0 by
    rw [map_intCast,←map_intCast (j2.comp (co 2)),RingHom.comp_apply]
    exact j_nz (hu.map (co 2)).ne_zero)]
  have he := congrArg (j2.comp (co 2)) hd
  rw [map_mul,map_intCast,map_intCast,RingHom.comp_apply] at he
  rw [map_intCast,map_intCast,he,mul_comm]

end F82
end

/-! ## Delta82 -/

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 480000
attribute [local irreducible] Deep LocalU d2 D B E tc wc
variable {i : Bool} {a : ℕ} {x y z κ : K} {d : Z2}

lemma xp_eq : xp = 164-41*alK := by decide +kernel
def b0 := alK-4
lemma yp_eq : yp = 2*(b0-S)*xp := by decide +kernel
lemma xpInt (i : Bool) : Deep i 0 xp := by
  rw [xp_eq];exact (natD i 164).sub ((natD i 41).right (deepAl i))
lemma bInt (i : Bool) : Deep i 0 b0 := (deepAl i).sub (natD i 4)
lemma ypInt (i : Bool) : Deep i 0 yp := by
  rw [yp_eq]
  exact ((deep_two i).int.right ((bInt i).sub (deepS i))).right (xpInt i)

lemma delta_aux {X Y : K} (ha : 3 ≤ a) (h : E.Nonsingular X Y)
    (hx : Deep i 0 x) (hy : Deep i 0 y) (hk : Deep i a κ) (hk' : κ ≠ 0)
    (hX : X*κ^2 = 1-(D+x+xp)*κ^2) (hY : Y*κ= x-X-y*κ) :
    Small i a (pt h) ∧ Deep i (a+3) (tt (pt h)-κ) := by
  let N := 1-(D+x+xp)*κ^2
  let M := N-(x-y*κ)*κ^2
  have hM : -Y*κ^3=M := by
    unfold M N;linear_combination hX-κ^2*hY
  have hc := (hk.pow 2).left (hx.sub (hk.int.left hy))
  have hd := (hk.pow 2).left (((deepD i).add hx).add (xpInt i))
  have hN : Deep i 0 N := (deep_one i).sub hd.int
  have hm : LocalU i M := by
    unfold M N;rw [sub_sub]
    exact (hd.add hc).oneSub (by omega)
  have hy' : Y≠0 := fun hz => hm.ne (by rw [←hM,hz];ring)
  have ht : tc X Y = κ*N/M := by
    unfold tc
    change X*κ^2 = N at hX
    rw [←hX,←hM];field_simp
  have hw : wc Y = κ^3/M := by
    unfold wc;rw [←hM];field_simp
  refine ⟨⟨hy',?_,?_⟩,?_⟩
  · rw [show tt (pt h) = tc X Y from rfl,ht];exact (hk.right hN).divU hm
  · rw [show ww (pt h) = wc Y from rfl,hw];exact ((hk.pow 3).divU hm).weaken (by omega)
  · rw [show tt (pt h) = tc X Y from rfl,ht]
    have he : κ*N/M-κ=κ*((x-y*κ)*κ^2)/M := by
      have han := hm.ne
      field_simp;unfold M;ring
    rw [he];exact ((hk.mul hc).divU hm).weaken (by omega)

theorem delta_close (ha : 3 ≤ a) (h : E.Nonsingular x y)
    (hx : Deep i 0 x) (hy : Deep i 0 y) (hk : Deep i a κ) (hk' : κ ≠ 0)
    (he : (y+yp)*κ=x-xp) (hne : x ≠ xp)
    (hd : d2 i z=j2 (co 2 d)) (hz : Deep i (a+3) (κ-2^a*z)) :
    Close i a (pt h + -P) d := by
  let m := E.slope x xp y (E.negY xp yp)
  have hm : m*κ=1 := by
    unfold m
    rw [slope_of_X_ne hne,negY_eq,sub_neg_eq_add,div_mul_eq_mul_div,he,div_self (sub_ne_zero.mpr hne)]
  let X := E.addX x xp m
  let Y := E.addY x xp y m
  have hX : X*κ^2 = 1-(D+x+xp)*κ^2 := by
    unfold X;rw [x_add];linear_combination (m*κ+1)*hm
  have hY : Y*κ=x-X-y*κ := by
    unfold Y X;rw [y_add];linear_combination (x-E.addX x xp m)*hm
  have ns' : E.Nonsingular X Y :=
    nonsingular_add h ((nonsingular_neg ..).mpr (ns.mpr Pval)) (fun h => hne h.1)
  obtain ⟨hs,hc⟩ := delta_aux ha ns' hx hy hk hk' hX hY
  have ht := close_of hs hd (by simpa only [sub_add_sub_cancel] using hc.add hz)
  unfold P pt
  rw [Point.neg_some,Point.add_of_X_ne hne];exact ht
end F82
end

/-! ## Kappa82 -/

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 400000
attribute [local irreducible] Deep LocalU d2 D B E tc wc

def den (w : K) := 1-b0*w
def qx (w : K) := xp*(1-S*w)/den w
def qy (w q z : K) := yp*q*z/(den w)^2
def mid (w q z : K) := (q*z+(den w)^2)/2
variable {a : ℕ} {i : Bool} {w q z c l : K}

lemma den_small (h : Deep i 5 w) : Deep i 5 (den w-1) := by
  rw [den,sub_right_comm,sub_self,zero_sub]
  exact (h.left (bInt i)).neg
lemma den_u (h : Deep i 5 w) : LocalU i (den w) := oneU (den_small h) (by decide)
lemma den_sq (h : Deep i 5 w) : Deep i 5 (den w ^2-1) := by
  rw [show den w ^2-1 = (den w-1)*(den w+1) by ring]
  exact (den_small h).right ((den_u h).int.add (deep_one i))

lemma mid_depth (h : Deep i 5 w) (hq : Deep i 0 q) (hc : q+1=2*c)
    (hz : Deep i 4 (z-1)) : Deep i 3 (mid w q z-c) := by
  rw [show mid w q z-c=(q*(z-1)+(den w^2-1))/2 by unfold mid;linear_combination hc/2]
  exact halfD ((hz.left hq).add ((den_sq h).weaken (by decide)))

lemma delta_equation (w q z t : K) (ht : w=4*t) (hden : den w ≠ 0)
    (hm : mid w q z ≠ 0) :
    (qy w q z+yp)*(t*den w/mid w q z) = qx w-xp := by
  have hi : qy w q z+yp=yp*(2*mid w q z)/(den w)^2 := by
    unfold qy mid;field_simp
  rw [hi,qx,yp_eq]
  field_simp
  unfold den;rw [ht];ring

lemma nearby (ha : 3≤a) (hl : LocalU i l) (hw : w = 4*(2^a*l))
    (hq : Deep i 0 q) (hc : q+1=2*c) (hu : LocalU i c)
    (hz : Deep i 4 (z-1)) (d : Z2) (hd : d2 i (l/c) = j2 (co 2 d))
    (h : E.Nonsingular (qx w) (qy w q z)) :
    Close i a (pt h + -P) d := by
  have hlt := (deep_pow i a).right hl.int
  have hh : Deep i 5 w := by
    rw [hw,show (4:K)=2^2 by norm_num]
    exact ((deep_pow i 2).mul hlt).weaken (by omega)
  have hden := den_u hh
  have hg := mid_depth hh hq hc hz
  have hm : LocalU i (mid w q z) := by
    have he := hu.add hg (by decide)
    rwa [add_sub_cancel] at he
  let κ := (2^a*l)*den w/mid w q z
  have hk : Deep i a κ := (hlt.right hden.int).divU hm
  have hn : κ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
    hl.ne) hden.ne) hm.ne
  have he : (qy w q z+yp)*κ = qx w-xp := delta_equation w q z _ hw hden.ne hm.ne
  have hx : qx w ≠ xp := by
    have hn' : qy w q z+yp ≠ 0 := by
      rw [show qy w q z+yp=yp*(2*mid w q z)/(den w)^2 by
        unfold qy mid;have := hden.ne;field_simp]
      exact div_ne_zero (mul_ne_zero neP (mul_ne_zero two_ne_zero hm.ne)) (pow_ne_zero _ hden.ne)
    exact sub_ne_zero.mp (he ▸ mul_ne_zero hn' hn)
  have xint : Deep i 0 (qx w) :=
    ((xpInt i).right ((deep_one i).sub (hh.int.left (deepS i)))).divU hden
  have yint : Deep i 0 (qy w q z) := (((ypInt i).right hq).right
    (oneU hz (by decide)).int).divU (by rw [sq];exact localM hden hden)
  apply delta_close ha h xint yint hk hn he hx hd
  have hb : Deep i 3 (c*den w-mid w q z) := by
    rw [show c*den w-mid w q z=c*(den w-1)-(mid w q z-c) by ring]
    exact (((den_small hh).left hu.int).weaken (by decide)).sub hg
  rw [show κ-2^a*(l/c) = (2^a*l)*(c*den w-mid w q z)/(mid w q z*c) by
    have := hm.ne;have hc' := hu.ne;unfold κ;field_simp]
  exact (hlt.mul hb).divU (localM hm hu)
end F82
end

/-! ## Cover82 -/

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 500000
set_option maxRecDepth 16000
attribute [local irreducible] Deep LocalU d2
variable {w q z c l : K} {a : ℕ}

def offset (x : K) := xp*S-x*b0
lemma coeff1 : xp*((xp-e)*offset f+(xp-f)*offset e)=yp^2*(13/4) := by decide +kernel
lemma coeff2 : xp*offset e*offset f=yp^2*2 := by decide +kernel

lemma cover_id (w : K) :
    xp*((xp-e)-offset e*w)*((xp-f)-offset f*w) =
      yp^2*(1-13/4*w+2*w^2) := by
  linear_combination -Pval - w*coeff1 + w^2*coeff2

lemma cover_ns (hw : den w ≠ 0) (hq : q^2=1-13/4*w+2*w^2)
    (hz : z^2=den w*(1-S*w)) : E.Nonsingular (qx w) (qy w q z) := by
  have ht (t : K) : qx w-t=((xp-t)-offset t*w)/den w := by
    unfold qx offset
    field_simp;unfold den;ring
  rw [ns,qy,div_pow,mul_pow,mul_pow,hq,hz,ht,ht,qx]
  have h := congrArg (fun t => (1-S*w)*t/(den w)^3) (cover_id w)
  rw [show yp^2*(1-13/4*w+2*w^2)*(den w*(1-S*w))/(den w^2)^2 =
      (1-S*w)*(yp^2*(1-13/4*w+2*w^2))/den w^3 by field_simp]
  rw [←h];ring

theorem no_cover (ha : 3≤a) (hl : ∀ i, LocalU i l) (hw : w=4*(2^a*l))
    (hq : q^2=1-13/4*w+2*w^2) (hi : ∀ i, Deep i 0 q)
    (hc : q+1=2*c) (hu : ∀ i, LocalU i c)
    {d : Z2} (hd : IsUnit d) (hld : ∀ i, d2 i (l/c) = j2 (co 2 d))
    (hz : z^2=den w*(1-S*w)) : False := by
  have h5 (i : Bool) : Deep i 5 w := by
    rw [hw,show (4:K)=2^2 by norm_num]
    exact ((deep_pow i 2).mul ((deep_pow i a).right (hl i).int)).weaken (by omega)
  have hn := (den_u (h5 false)).ne
  have h := cover_ns hn hq hz
  apply obstruct (A:=pt h) ha hd
  intro i
  have hb : Deep i 5 (z^2-1) := by
    rw [hz,show den w*(1-S*w)-1=(den w-1)-den w*(S*w) by ring]
    exact (den_small (h5 i)).sub (((h5 i).left (deepS i)).left (den_u (h5 i)).int)
  rcases branches hb with h1|h2
  · left;exact nearby ha (hl i) hw (hi i) hc (hu i) h1 _ (hld i) h
  right
  have h' := cover_ns hn hq (z:=-z) (by rwa [neg_sq])
  have he : -pt h = pt h' := by
    unfold pt
    rw [Point.neg_some,Point.some.injEq,negY_eq]
    exact ⟨rfl,by unfold qy;ring⟩
  rw [he];exact nearby ha (hl i) hw (hi i) hc (hu i) h2 _ (hld i) h'
end F82
end

/-! ## Lift82 -/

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
end

/-! ## Exclude82 -/

noncomputable section
namespace F82

set_option maxHeartbeats 500000
variable {m n z v u : ℤ}

lemma exclude_n (hm : 0<m) (hodd : ¬2 ∣ m) (hcop : IsCoprime m n)
    (hzn : z ≠ 0) (hu : u^2=4*m^2-13*m*n+8*n^2)
    (hv : v^2=m^2+7*m*n+2*n^2) (hz : z^2=m^2-2*n^2) : n=0 := by
  by_contra hn
  have h32 := div32 hodd hu hv hz
  obtain ⟨hv',t,c,ht,hc,he⟩ := orient_u hodd h32 hu hv
  obtain ⟨a,ha,l,hl,hw⟩ := decomp32 h32 hn
  obtain ⟨y,hy⟩ := lift_pair hcop hm hzn hv' hv hz
  obtain ⟨d,hd,hf⟩ := lift_odd_div hc hl
  have hm' : (m:K) ≠ 0 := by exact_mod_cast hm.ne'
  have hq : (t:K)^2 = 4*(m:K)^2-13*m*n+8*n^2 := by exact_mod_cast ht.trans hu
  have hn' : (n:K)=4*(2^a*l) := by exact_mod_cast hw
  have ht' : (t:K)+2*m=4*c := by exact_mod_cast he
  apply no_cover (q:=(t:K)/(2*m)) (l:=(l:K)/m) (c:=(c:K)/m) ha
    (fun i => localD (odd_u i hl) (odd_u i hodd)) _ _ _ _
    (fun i => localD (odd_u i hc) (odd_u i hodd)) hd _ hy
  · rw [hn'];ring
  · rw [div_pow,hq]
    field_simp;ring
  · intro i
    have hh : (t:K)/(2*m) = 2*((c:K)/m)-1 := by field_simp;linear_combination ht'
    rw [hh]
    exact ((deep_two i).int.right (localD (odd_u i hc) (odd_u i hodd)).int).sub (deep_one i)
  · field_simp;linear_combination ht'
  · intro i
    rw [div_div_div_cancel_right₀ hm']
    exact hf i

end F82
end

/-! ## AllIntegers82 -/

/-! Classification with arbitrary signs and common factors. -/
namespace F82
set_option maxHeartbeats 500000
variable {x y z : ℤ}

lemma oriented_solution (h : x^4+y^4=82*z^4) (hc : IsCoprime x y) (hz : z ≠ 0)
    (hd : 41∣oriented x y) : Pattern x y z := by
  obtain ⟨A,L,u,v,ha,ho,hc',hs,hp,hu,hv,he⟩ := arith h hc hd
  obtain ⟨m,n,hm,hodd,hcop,hA,hL,hsign⟩ := conic ha ho hc' he
  rw [hA,hL] at hu hv
  have hu' : u^2=4*m^2-13*m*n+8*n^2 := by linear_combination hu
  have hv' : v^2=m^2+7*m*n+2*n^2 := by linear_combination hv
  rcases hsign with he'|he'
  · have hn := exclude_n hm hodd hcop hz hu' hv' he'
    rw [hn] at he' hA hL
    simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero,sub_zero] at he' hA hL
    rw [hL,mul_zero,sub_zero] at hs hp
    exact pattern_of hs hp (hA.trans he'.symm)
  · exact False.elim (plus_case hcop hu' hv' he')

lemma coprime_solution (h : x^4+y^4=82*z^4) (hc : IsCoprime x y) (hz : z ≠ 0) :
    Pattern x y z := by
  rcases sign41 h with a|b
  · exact oriented_solution h hc hz a
  have he : x^4+(-y)^4=82*z^4 := by linear_combination h
  simpa only [Pattern,abs_neg] using oriented_solution he hc.neg_right hz b

lemma noFourth {p : ℕ} (hp : Nat.Prime p) (hd : (p:ℤ)^4 ∣ 82) : False := by
  have hh : p^4 ∣ 82 := by exact_mod_cast hd
  have hb := Nat.le_of_dvd (by decide : 0<82) hh
  have h0 := hp.two_le
  have hu : p ≤ 3 := by
    by_contra! g
    have h4 := Nat.pow_le_pow_left (show 4 ≤ p by omega) 4
    omega
  interval_cases p <;> norm_num at hh

lemma common_factor (h : x^4+y^4=82*z^4) (hc : ¬IsCoprime x y) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ)∣x ∧ (p:ℤ)∣y ∧ (p:ℤ)∣z := by
  rw [Int.isCoprime_iff_nat_coprime] at hc
  have hh := mt Nat.coprime_of_dvd hc
  push Not at hh
  obtain ⟨p,hp,hx,hy⟩ := hh
  have hx' := Int.natCast_dvd.mpr hx
  have hy' := Int.natCast_dvd.mpr hy
  refine ⟨p,hp,hx',hy',?_⟩
  by_contra hn
  have hz : IsCoprime (p:ℤ) z := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hn)
  have hd := dvd_add (pow_dvd_pow_of_dvd hx' 4) (pow_dvd_pow_of_dvd hy' 4)
  rw [h] at hd
  exact noFourth hp (hz.pow_left.pow_right.dvd_of_dvd_mul_right hd)

lemma all_solutions (x y z : ℤ) (h : x^4+y^4=82*z^4) : Pattern x y z := by
  by_cases hz : z=0
  · subst z
    have he : (x^2)^2+(y^2)^2=0 := by linear_combination h
    have hx : x=0 := eq_zero_of_pow_eq_zero (n:=2)
      (eq_zero_of_pow_eq_zero (show (x^2)^2=0 by nlinarith [sq_nonneg (y^2)]))
    have hy : y=0 := eq_zero_of_pow_eq_zero (n:=2)
      (eq_zero_of_pow_eq_zero (show (y^2)^2=0 by nlinarith [sq_nonneg (x^2)]))
    simp [Pattern,hx,hy]
  by_cases hc : IsCoprime x y
  · exact coprime_solution h hc hz
  obtain ⟨p,hp,⟨a,ha⟩,⟨b,hb⟩,⟨c,hh⟩⟩ := common_factor h hc
  have he : a^4+b^4=82*c^4 := by
    rw [ha,hb,hh,mul_pow,mul_pow,mul_pow] at h
    apply mul_left_cancel₀ (pow_ne_zero 4 (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero))
    linear_combination h
  have hc' : c ≠ 0 := right_ne_zero_of_mul (show (p:ℤ)*c ≠ 0 from hh ▸ hz)
  rw [ha,hb,hh]
  exact scale (all_solutions a b c he)
termination_by z.natAbs
decreasing_by
  rw [hh,Int.natAbs_mul,Int.natAbs_natCast]
  exact lt_mul_of_one_lt_left (by omega) hp.one_lt
end F82

/-! ## Fermat82 -/

/-!
# Fermat 82
Classification of all integer solutions to x⁴ + y⁴ = 82z⁴, including the primitive positive case and the normalized rational form. Auxiliary definitions are in F82.
-/
namespace F82

/-- Integer classification in both directions. -/
theorem fermat82 (x y z : ℤ) :
    x^4 + y^4 = 82*z^4 ↔
    (|x|=|z| ∧ |y|=3*|z|) ∨ (|x|=3*|z| ∧ |y|=|z|) := by
  refine ⟨all_solutions x y z,?_⟩
  intro h
  have fourth (n : ℤ) : |n|^4=n^4 := by
    rw [show 4=2*2 by rfl,pow_mul,pow_mul,sq_abs]
  rw [←fourth x,←fourth y,←fourth z]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> ring

/-- The three coordinates have greatest common divisor one. -/
def Primitive (x y z : ℤ) : Prop := Nat.gcd (Int.gcd x y) z.natAbs = 1

/-- A positive primitive solution is precisely one of the two listed triples. -/
theorem primitive_positive {x y z : ℤ} (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    (x^4 + y^4 = 82*z^4 ∧ Primitive x y z) ↔
    ((x,y,z)=(1,3,1) ∨ (x,y,z)=(3,1,1)) := by
  constructor
  · rintro ⟨he,hp⟩
    rw [fermat82,abs_of_pos hx,abs_of_pos hy,abs_of_pos hz] at he
    have ha : z ∣ x ∧ z ∣ y := by
      rcases he with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> simp
    have hd : z.natAbs ∣ Nat.gcd (Int.gcd x y) z.natAbs := by
      rw [Int.gcd_eq_natAbs]
      exact Nat.dvd_gcd (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ha.1)
        (Int.natAbs_dvd_natAbs.mpr ha.2)) (dvd_refl _)
    rw [show Nat.gcd (Int.gcd x y) z.natAbs = 1 from hp] at hd
    have ha' := Nat.eq_one_of_dvd_one hd
    simp only [Prod.mk.injEq];omega
  intro h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold Primitive <;> decide

/-- The two positive rational pairs with all choices of signs. -/
theorem rational82 (x y : ℚ) :
    x^4 + y^4 = 82 ↔ (|x|=1 ∧ |y|=3) ∨ (|x|=3 ∧ |y|=1) := by
  constructor
  · intro h
    let a : ℤ := x.num*y.den
    let b : ℤ := y.num*x.den
    let c : ℤ := (x.den:ℤ)*y.den
    have hc : 0 < (c:ℚ) := by
      have h1 := x.den_pos
      have h2 := y.den_pos
      unfold c;positivity
    have ha : (a:ℚ)=x*c := by
      have hx := (div_eq_iff (show (x.den:ℚ) ≠ 0 by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
      unfold a c;push_cast;rw [hx];ring
    have hb : (b:ℚ)=y*c := by
      have hy := (div_eq_iff (show (y.den:ℚ) ≠ 0 by exact_mod_cast y.den_ne_zero)).mp y.num_div_den
      unfold b c;push_cast;rw [hy];ring
    have he : (a:ℚ)^4+(b:ℚ)^4=82*(c:ℚ)^4 := by rw [ha,hb,mul_pow,mul_pow,←add_mul,h]
    have hl := (fermat82 a b c).mp (by exact_mod_cast he)
    have hq : (|(a:ℚ)|=|(c:ℚ)| ∧ |(b:ℚ)|=3*|(c:ℚ)|) ∨
        (|(a:ℚ)|=3*|(c:ℚ)| ∧ |(b:ℚ)|=|(c:ℚ)|) := by exact_mod_cast hl
    rw [ha,hb,abs_mul,abs_mul,abs_of_pos hc] at hq
    simpa only [mul_left_inj' hc.ne',mul_eq_right₀ hc.ne'] using hq
  intro h
  have fourth (n : ℚ) : |n|^4=n^4 := by
    rw [show 4=2*2 by rfl,pow_mul,pow_mul,sq_abs]
  rw [←fourth x,←fourth y]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> norm_num
end F82

#print axioms F82.fermat82
#print axioms F82.primitive_positive
#print axioms F82.rational82
