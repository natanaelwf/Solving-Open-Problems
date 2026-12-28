import Positive82
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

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
