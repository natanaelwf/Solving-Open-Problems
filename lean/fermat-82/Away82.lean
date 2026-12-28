import Base82
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Data.Nat.Factorization.Defs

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
