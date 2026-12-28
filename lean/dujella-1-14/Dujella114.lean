import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Degree-uniform bounds for polynomial Diophantine tuples

Problem 1.14 in the polynomial convention of Natanael Wildner Fraga's paper.
The height estimate and degree gap give a direct proof over polynomial rings.

* D114.problem_1_14 and D114.problem_1_14_cubic state the bounds with explicit hypotheses.
* D114.estimateStrong gives the general bound. D114.cubic99 uses only DataSet and degree three.
* D114.theorem_1_2, D114.equation_1_3 and D114.corollary_1_3 recover the original bounds.
* D114.proposition_7_1 treats the unrestricted interpretation in each fixed even degree.
-/

/-! ## Definitions -/

open Polynomial Filter Finset
namespace D114
abbrev Poly := Polynomial ℤ
def DataSet (n : Poly) (s : Finset Poly) :=
  n ≠ 0 ∧ (∀ p ∈ s, p ≠ 0) ∧
    ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ∃ r : Poly, p*q+n=r^2

def ND (n : Poly) (s : Finset Poly) := ¬∃ p : Poly, p ≠ 0 ∧
    (∀ a ∈ s, ∃ k : ℤ, a = C k * p) ∧ (∃ k : ℤ, n = C k * p^2)

end D114

/-! ## Square roots of reversed polynomials -/

open Finset Polynomial
namespace D114
abbrev CP := Polynomial ℂ

theorem conv (p q : CP) (j : ℕ) :
    (p*q).coeff j = ∑ i ∈ range (j+1), p.coeff i * q.coeff (j-i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => p.coeff i * q.coeff k)]

theorem firstTerm (p q : CP) (j : ℕ) (h : ∀ i < j, p.coeff i = 0) :
    (p*q).coeff j = p.coeff j*q.coeff 0 := by
  rw [conv, sum_range_succ, Nat.sub_self, sum_eq_zero,zero_add]
  intro i hi; rw [h i (mem_range.mp hi),zero_mul]

theorem sqDiff (p q : CP) (j : ℕ) (h : ∀ i < j, p.coeff i = q.coeff i) :
    (p^2).coeff j - (q^2).coeff j = (p.coeff j-q.coeff j)*(p.coeff 0+q.coeff 0) := by
  have hh : ∀ i < j, (p-q).coeff i = 0 := by intro i hi; simp [h i hi]
  rw [←coeff_sub,show p^2-q^2 = (p-q)*(p+q) by ring,firstTerm _ _ _ hh,coeff_sub,coeff_add]

/-- Square root through order j. No infinite series is required. -/
theorem sqrtJet (p : CP) (hp : p.coeff 0 ≠ 0) (j : ℕ) :
    ∃ s : CP, s.coeff 0 ≠ 0 ∧ ∀ i ≤ j, (s^2).coeff i = p.coeff i := by
  induction j with
  | zero =>
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (p.coeff 0) (n := 2) (by decide)
    refine ⟨C r, ?_, ?_⟩
    · simp only [coeff_C_zero]; intro e; rw [e] at hr; simp [← hr] at hp
    · intro i hi; obtain rfl : i=0 := (by omega); rw [← map_pow, coeff_C_zero,hr]
  | succ j ih =>
    obtain ⟨s,hs,h⟩ := ih
    let d := (p.coeff (j+1) - (s^2).coeff (j+1))/(2*s.coeff 0)
    let t := s + C d * X^(j+1)
    have e (i : ℕ) (hi : i < j+1) : t.coeff i = s.coeff i := by
      unfold t; rw [coeff_add,coeff_mul_X_pow',if_neg (by omega),add_zero]
    have e0 := e 0 (by omega)
    refine ⟨t, by rwa [e0], ?_⟩
    intro i hi
    have eq := sqDiff t s i (fun k hk => e k (by omega))
    rw [e0] at eq
    by_cases low : i < j+1
    · rw [e i low,h i (by omega),sub_self,zero_mul] at eq
      exact sub_eq_zero.mp eq
    obtain rfl : i = j+1 := by omega
    have ej : t.coeff (j+1) = s.coeff (j+1) + d := by
      unfold t; simp [coeff_mul_X_pow']
    rw [ej] at eq
    have ed : d*(2*s.coeff 0) = p.coeff (j+1) - (s^2).coeff (j+1) :=
      div_mul_cancel₀ _ (by simp [hs])
    linear_combination eq + ed

theorem correction {p q : CP} {j : ℕ} (hp : p.coeff 0 ≠ 0)
    (h : ∀ i < j, (p^2).coeff i = (q^2).coeff i) (hj : 0 < j) (hq : q.coeff j = 0) :
    (p^2).coeff j - (q^2).coeff j = 2*p.coeff 0*p.coeff j := by
  have aux (r : CP) (e : r.coeff 0 = p.coeff 0) (er : r^2 = q^2) (hz : r.coeff j = 0) :
      (p^2).coeff j - (q^2).coeff j = 2*p.coeff 0*p.coeff j := by
    have same : ∀ i < j, p.coeff i = r.coeff i := by
      intro i hi
      induction i using Nat.strong_induction_on with
      | h i ih =>
        have he := sqDiff p r i (fun k hk => ih k hk (by omega))
        rw [h i hi,er,sub_self,e,←two_mul] at he
        exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right (by simp [hp]))
    have he := sqDiff p r j same
    rw [er,hz,e] at he
    rw [he]; ring
  have hc := h 0 hj
  simp [sq] at hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show p.coeff 0 ^ 2 = q.coeff 0 ^ 2 by simpa [sq] using hc) with e|e
  · exact aux q e.symm rfl hq
  · exact aux (-q) (by simp [e]) (by ring) (by simp [hq])
end D114

/-! ## Gram bound for a fixed degree -/

namespace D114
open Polynomial Finset

theorem gramBound {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (V : Matrix ι (Fin k) ℂ) (W : Matrix (Fin k) ι ℂ)
    {c : ℂ} (hc : c ≠ 0) (hk : 0 < k)
    (h : ∀ i j, (V*W) i j = if i=j then 0 else c) : Fintype.card ι ≤ k := by
  by_cases one : Fintype.card ι = 1
  · omega
  let d : ℂ := Fintype.card ι - (1:ℂ)
  have hd : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast one)
  let B : Matrix ι ι ℂ := fun i j => (d⁻¹ - if i=j then 1 else 0)/c
  have eq : (V*W)*B = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    have f (r : ι) : (V*W) i r*B r j =
        (d⁻¹-(if r=j then 1 else 0)) -
        (if i=r then d⁻¹-(if i=j then 1 else 0) else 0) := by
      rw [h]; unfold B
      by_cases he : i=r
      · subst r; simp
      · simp [he]; field_simp
    simp_rw [f]
    rw [sum_sub_distrib,sum_sub_distrib]
    simp only [sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true,sum_ite_eq]
    have hd' : (Fintype.card ι : ℂ) = d+1 := by unfold d; ring
    rw [hd']; field_simp; ring
  have hh := (Matrix.rank_mul_le_left (V*W) B).trans
    ((Matrix.rank_mul_le_left V W).trans V.rank_le_card_width)
  rwa [eq,Matrix.rank_one,Fintype.card_fin] at hh

def Jet (p v : CP) (k j : ℕ) :=
  v.coeff 0 ≠ 0 ∧ ∀ i ≤ j, (v^2).coeff i = (reflect k p).coeff i

theorem offDiag {p q n r u v : CP} {k j : ℕ} (hd : n.natDegree < k)
    (hj : j = k+k-n.natDegree) (hp : p.natDegree = k) (hq : q.natDegree = k)
    (hu : Jet p u k j) (hv : Jet q v k j) (he : p*q+n = r^2) :
    2*u.coeff 0*v.coeff 0*(u*v).coeff j = -n.leadingCoeff := by
  have pn : p ≠ 0 := by intro h; simp [h] at hp; omega
  have qn : q ≠ 0 := by intro h; simp [h] at hq; omega
  have hpq : (p*q).natDegree = k+k := by rw [natDegree_mul pn qn,hp,hq]
  have hr : r.natDegree = k := by
    have eq := congrArg natDegree he
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega),hpq,natDegree_pow] at eq
    omega
  have hjet (i : ℕ) (hi : i ≤ j) :
      ((reflect k r)^2).coeff i = ((u*v)^2).coeff i + (reflect (k+k) n).coeff i := by
    have eq := congrArg (reflect (k+k)) he
    rw [reflect_add,sq,reflect_mul p q hp.le hq.le,reflect_mul r r hr.le hr.le] at eq
    rw [sq,←eq,coeff_add, mul_pow,conv,conv (u^2) (v^2)]
    congr 1
    apply sum_congr rfl
    intro a ha
    rw [hu.2 a (by have := mem_range.mp ha; omega),hv.2 (i-a) (by omega)]
  have hh : ∀ i < j, ((u*v)^2).coeff i = ((reflect k r)^2).coeff i := by
    intro i hi
    rw [hjet i hi.le,coeff_reflect,revAt_le (by omega),
      coeff_eq_zero_of_natDegree_lt (p := n) (by omega),add_zero]
  have hn : (u*v).coeff 0 ≠ 0 := by simp [hu.1,hv.1]
  have hrr : (reflect k r).coeff j = 0 := by
    have er : reflect k r = r.reverse := by unfold Polynomial.reverse; rw [hr]
    rw [er]
    exact coeff_eq_zero_of_natDegree_lt (by have := reverse_natDegree_le r; omega)
  have h := correction hn hh (by omega) hrr
  rw [hjet j le_rfl,coeff_reflect,revAt_le (by omega),
    show k+k-j = n.natDegree by omega] at h
  have h0 : (u*v).coeff 0 = u.coeff 0*v.coeff 0 := by simp
  rw [h0] at h
  unfold leadingCoeff
  linear_combination -h

theorem fixed {ι : Type} [Fintype ι] (p : ι → CP) {k : ℕ} {n : CP}
    (hn : n ≠ 0) (hd : n.natDegree < k) (hp : ∀ i, (p i).natDegree = k)
    (pair : ∀ i l, i ≠ l → ∃ r, p i*p l+n=r^2) :
    Fintype.card ι ≤ 2*k-n.natDegree+1 := by
  classical
  let j := 2*k-n.natDegree
  have jets (i : ι) : ∃ v, Jet (p i) v k j := by
    apply sqrtJet
    rw [coeff_reflect,revAt_le (by omega),Nat.sub_zero,←hp i]
    exact leadingCoeff_ne_zero.mpr (by intro e; have := hp i; rw [e,natDegree_zero] at this; omega)
  choose v hv using jets
  let V : Matrix ι (Fin (j+1)) ℂ := fun i r => 2*(v i).coeff 0*(v i).coeff r.val
  let W : Matrix (Fin (j+1)) ι ℂ := fun r i => (v i).coeff 0*(v i).coeff (j-r.val)
  apply gramBound V W (c := -n.leadingCoeff) (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)) (by omega)
  intro i l
  have e : (V*W) i l = 2*(v i).coeff 0*(v l).coeff 0*(v i*v l).coeff j := by
    rw [Matrix.mul_apply,conv,←Fin.sum_univ_eq_sum_range,mul_sum]
    apply sum_congr rfl
    intro a _
    unfold V W; ring
  rw [e]
  split
  · next he =>
      subst l
      rw [←sq,(hv i).2 j le_rfl]
      have er : reflect k (p i) = (p i).reverse := by unfold Polynomial.reverse; rw [hp]
      rw [er,coeff_eq_zero_of_natDegree_lt (p := (p i).reverse) (by
        have := reverse_natDegree_le (p i); have := hp i; unfold j; omega),mul_zero]
  · next he =>
      obtain ⟨r,hr⟩ := pair i l he
      exact offDiag hd (by unfold j; omega) (hp i) (hp l) (hv i) (hv l) hr
end D114

/-! ## Change of scalars and the original intermediate bound -/

open Polynomial Finset
namespace D114
noncomputable def up : Poly →+* CP := mapRingHom (Int.castRingHom ℂ)
theorem upDeg (a : Poly) : (up a).natDegree = a.natDegree :=
  natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective a
theorem upNZ {p : Poly} (h : p ≠ 0) : up p ≠ 0 := by
  intro e
  exact h (map_injective (Int.castRingHom ℂ) Int.cast_injective
    (show up p = up 0 by rw [e,map_zero]))

theorem subdata {n : Poly} {s t : Finset Poly} (h : DataSet n s) (ht : t ⊆ s) :
    DataSet n t :=
  ⟨h.1,fun a ha => h.2.1 a (ht ha),fun a ha b hb => h.2.2 a (ht ha) b (ht hb)⟩

theorem fixedInt {n : Poly} {s : Finset Poly} (h : DataSet n s) {k : ℕ}
    (hk : n.natDegree < k) (hs : ∀ p ∈ s, p.natDegree = k) :
    s.card ≤ 2*k-n.natDegree+1 := by
  have e := fixed (fun p : s => up p) (upNZ h.1) (k := k) (by rwa [upDeg])
    (fun p => by rw [upDeg,hs _ p.property])
    (by
      intro i j hne
      obtain ⟨r,hr⟩ := h.2.2 i i.property j j.property (fun he => hne (Subtype.ext he))
      exact ⟨up r, by rw [← map_mul,←map_add,hr,map_pow]⟩)
  simpa [upDeg] using e

theorem mid {n : Poly} {s : Finset Poly} (h : DataSet n s)
    (deg : ∀ a ∈ s, n.natDegree < a.natDegree ∧ a.natDegree ≤ 3*n.natDegree) :
    s.card ≤ 6*n.natDegree^2+4*n.natDegree := by
  let d := n.natDegree
  let f := fun a : Poly => a.natDegree-(d+1)
  have hf : Set.MapsTo f s (range (2*d)) := by
    intro a ha
    have := deg _ ha
    rw [mem_coe,mem_range]
    unfold f d; omega
  rw [card_eq_sum_card_fiberwise hf]
  calc
    _ ≤ ∑ i ∈ range (2*d), (d+3+2*i) := by
      apply sum_le_sum
      intro i hi
      have hh := fixedInt (subdata h (filter_subset (fun a => f a = i) s)) (k := d+1+i)
        (by unfold d; omega) (by
          intro a ha
          obtain ⟨hm,he⟩ := mem_filter.mp ha
          have := deg _ hm
          unfold f d at he; unfold d; omega)
      unfold d at *; omega
    _ = 6*n.natDegree^2+4*n.natDegree := by
      rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum]
      have eq : ∀ m : ℕ, 2*∑ i ∈ range m, i + m = m^2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [sum_range_succ]; nlinarith
      unfold d; nlinarith [eq (2*n.natDegree)]

theorem splitCard {s : Finset Poly} (p : Poly → Prop) [DecidablePred p] {u v : ℕ}
    (h : (s.filter p).card ≤ u) (k : (s.filter fun a => ¬p a).card ≤ v) :
    s.card ≤ u+v := by
  rw [←filter_card_add_filter_neg_card_eq_card p]
  exact Nat.add_le_add h k

theorem constPair {p r t : CP} {a b m : ℂ} (hm : m ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : a ≠ b) (hr : C a * p+C m = r^2) (ht : C b*p+C m=t^2) :
    p.natDegree = 0 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq b (n:=2) (by decide)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq a (n:=2) (by decide)
  have e : (C u*r-C v*t)*(C u*r+C v*t) = C (m*(b-a)) := by
    rw [mul_comm, ←sq_sub_sq,mul_pow,mul_pow,← map_pow,←map_pow,hu,hv,←hr,←ht,map_mul,map_sub]
    ring
  have nz : C (m*(b-a)) ≠ 0 := C_ne_zero.mpr (mul_ne_zero hm (sub_ne_zero.mpr hne.symm))
  have small {x y : CP} (e : x*y=C (m*(b-a))) : x.natDegree=0 ∧ y.natDegree=0 := by
    have hh : x*y ≠ 0 := by rw [e]; exact nz
    have h := congrArg natDegree e
    rw [natDegree_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh),natDegree_C] at h
    omega
  obtain ⟨h1,h2⟩ := small e
  have hvn : v ≠ 0 := by intro h; rw [h,zero_pow (by decide : 2 ≠ 0)] at hv; exact ha hv.symm
  have h3 := natDegree_sub_le (C u*r+C v*t) (C u*r-C v*t)
  rw [h1,h2,show C u*r+C v*t-(C u*r-C v*t)=C (2*v)*t by rw [map_mul,map_ofNat]; ring,
    natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by simp [hvn]))] at h3
  have h4 := natDegree_sub_le (t^2) (C m)
  rw [←ht,add_sub_cancel_right] at h4
  rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hb),ht,natDegree_pow,natDegree_C] at h4
  omega
end D114

/-! ## Homogeneous coordinate spaces -/

open Submodule Module
namespace D114
section
variable {I J : Type} (z : I → J → ℂ)
noncomputable def mono (k : ℕ) (s : Sym I k) : J → ℂ := (s.val.map z).prod
noncomputable def part (k : ℕ) := span ℂ (Set.range (mono z k))
theorem singleMul (i : I) {k : ℕ} {g : J → ℂ} (hg : g ∈ part z k) :
    z i * g ∈ part z (k+1) := by
  induction hg using span_induction with
  | mem x hx =>
    obtain ⟨s,rfl⟩ := hx
    apply subset_span
    exact ⟨Sym.cons i s,by simp [mono,Sym.cons]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact (part z _).smul_mem c hx

theorem linearMul {f : J → ℂ} (hf : f ∈ span ℂ (Set.range z)) {k : ℕ} {g : J → ℂ}
    (hg : g ∈ part z k) : f * g ∈ part z (k+1) := by
  induction hf using span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact singleMul z i hg
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact (part z _).smul_mem c hx

theorem productMem {α : Type} (s : Finset α) (f : α → J → ℂ)
    (hf : ∀ i, f i ∈ span ℂ (Set.range z)) : (∏ i ∈ s, f i) ∈ part z s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.card_empty]
    apply subset_span
    exact ⟨⟨0,rfl⟩,by simp [mono]⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha]
    exact linearMul z (hf a) ih

theorem detMem {n : ℕ} (M : J → Matrix (Fin n) (Fin n) ℂ)
    (hm : ∀ i k, (fun j => M j i k) ∈ span ℂ (Set.range z)) :
    (fun j => (M j).det) ∈ part z n := by
  have e : (fun j => (M j).det) =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        ∏ i, (fun j => M j (σ i) i) := by
    ext j; simp [Matrix.det_apply,Finset.sum_apply,Finset.prod_apply]
  rw [e]
  apply (part z n).sum_mem
  intro σ _
  have h := productMem z Finset.univ (fun i j => M j (σ i) i) (fun i => hm _ _)
  rw [Finset.card_univ,Fintype.card_fin] at h
  exact (part z n).toAddSubgroup.zsmul_mem h (Equiv.Perm.sign σ)

theorem monoBound [Fintype I] [Fintype J] [DecidableEq J] (k : ℕ)
    (h : ∀ i : J, Pi.single i (1:ℂ) ∈ part z k) :
    Fintype.card J ≤ (Fintype.card I + k - 1).choose k := by
  classical
  have he : part z k = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℂ J).span_eq]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [Pi.basisFun_apply]
    exact h i
  have hh : finrank ℂ (part z k) ≤ Fintype.card (Sym I k) :=
    finrank_range_le_card (R:=ℂ) (mono z k)
  rwa [he,finrank_top,finrank_pi,Sym.card_sym_eq_choose] at hh
end
end D114

/-! ## Differential square detector -/

open Polynomial
namespace D114
theorem eulerTop (p : CP) :
    (X * derivative p).coeff p.natDegree = p.leadingCoeff * p.natDegree := by
  rw [←coeff_natDegree]
  cases p.natDegree with
  | zero => simp
  | succ n => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

theorem eulerDeg (p : CP) : (X * derivative p).natDegree ≤ p.natDegree := by
  by_cases h : p.natDegree=0
  · simp [derivative_of_natDegree_zero h]
  have h1 := natDegree_mul_le (p:= (X:CP)) (q:=derivative p)
  rw [natDegree_X] at h1
  have := natDegree_derivative_le p
  omega

theorem sameDegree {p q : CP} (hp : p ≠ 0) (hq : q ≠ 0)
    (e : derivative p*q = p*derivative q) : p.natDegree=q.natDegree := by
  have he : (X*derivative p)*q = p*(X*derivative q) := by
    rw [mul_assoc,e]; ring
  have hh := congrArg (fun r : CP => r.coeff (p.natDegree+q.natDegree)) he
  dsimp only at hh
  rw [coeff_mul_add_eq_of_natDegree_le (eulerDeg p) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (eulerDeg q),eulerTop,eulerTop,
    coeff_natDegree,coeff_natDegree] at hh
  have h := mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp) ((mul_assoc _ _ _).symm.trans hh)
  rw [mul_comm q.leadingCoeff] at h
  exact_mod_cast mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hq) h

theorem proportional {p q : CP} (hq : q ≠ 0)
    (e : derivative p*q = p*derivative q) : ∃ c : ℂ, p=C c*q := by
  by_cases hp : p=0
  · exact ⟨0,by simp [hp]⟩
  have hd := sameDegree hp hq e
  let c := p.leadingCoeff/q.leadingCoeff
  refine ⟨c,?_⟩
  by_contra bad
  have hz := sub_ne_zero.mpr bad
  have h := sameDegree hz hq (by
    rw [map_sub,derivative_C_mul,sub_mul,e]; ring)
  apply leadingCoeff_ne_zero.mpr hz
  rw [←coeff_natDegree,h,coeff_sub,coeff_C_mul,coeff_natDegree,←hd,coeff_natDegree]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq)).symm

noncomputable def op (f : CP) : CP →ₗ[ℂ] CP where
  toFun r := 2*f*derivative r - derivative f*r
  map_add' r t := by rw [map_add]; ring
  map_smul' c r := by
    simp only [derivative_C_mul,RingHom.id_apply,smul_eq_C_mul]; ring

theorem detect {f r : CP} (hr : r ≠ 0) (h : op f r = 0) : ∃ t : CP, f=t^2 := by
  change 2*f*derivative r - derivative f*r = 0 at h
  obtain ⟨c,hc⟩ := proportional (p:=f) (pow_ne_zero 2 hr) (by
    rw [derivative_pow]; push_cast; rw [map_ofNat]; linear_combination -r*h)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c (n:=2) (by decide)
  exact ⟨C b*r,by rw [mul_pow,←map_pow,hb,hc]⟩

abbrev V (d : ℕ) := Fin (d+1) → ℂ
noncomputable def A (d : ℕ) (f : CP) : V d →ₗ[ℂ] CP :=
  (op f).comp ((degreeLT ℂ (d+1)).subtype.comp (degreeLTEquiv ℂ (d+1)).symm.toLinearMap)

theorem inject {d : ℕ} {f : CP} (h : ¬∃ t : CP, f=t^2) :
    ∃ B : CP →ₗ[ℂ] V d, B.comp (A d f) = LinearMap.id := by
  apply LinearMap.exists_leftInverse_of_injective
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hn
  exact h (detect (r:=((degreeLTEquiv ℂ (d+1)).symm x).val)
    (fun e => hn ((degreeLTEquiv ℂ (d+1)).symm.map_eq_zero_iff.mp (Subtype.ext e))) hx)

theorem singular {d : ℕ} {f : CP} (hf : f.natDegree ≤ 2*d)
    (h : ∃ t : CP, f=t^2) (B : CP →ₗ[ℂ] V d) :
    (LinearMap.toMatrix' (B.comp (A d f))).det=0 := by
  obtain ⟨t,rfl⟩ := h
  rw [natDegree_pow] at hf
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  have hex : ∃ r : CP, r ≠ 0 ∧ r.natDegree ≤ d ∧ op (t^2) r = 0 := by
    by_cases ht : t=0
    · exact ⟨1,one_ne_zero,by simp,by simp [ht,op]⟩
    exact ⟨t,ht,by omega,by change 2*t^2*derivative t-derivative (t^2)*t=0
                            rw [derivative_pow]; push_cast; rw [map_ofNat]; ring⟩
  obtain ⟨r,hr,hd,e⟩ := hex
  let v : degreeLT ℂ (d+1) := ⟨r,mem_degreeLT.mpr
    (degree_lt_degree (q:= (X:CP)^(d+1)) (by simp; omega) |>.trans_le (by simp))⟩
  refine ⟨degreeLTEquiv ℂ (d+1) v,?_,?_⟩
  · exact fun hh => hr (congrArg Subtype.val ((degreeLTEquiv ℂ (d+1)).map_eq_zero_iff.mp hh))
  · rw [LinearMap.toMatrix'_mulVec,LinearMap.comp_apply]
    have eq : A d (t^2) (degreeLTEquiv ℂ (d+1) v) = 0 := by
      simpa [A,v] using e
    rw [eq,map_zero]
end D114

/-! ## Polynomial separators -/

open Polynomial Submodule
namespace D114
noncomputable def entry {d : ℕ} (B : CP →ₗ[ℂ] V d) (i j : Fin (d+1)) : CP →ₗ[ℂ] ℂ where
  toFun f := (LinearMap.toMatrix' (B.comp (A d f))) i j
  map_add' f g := by
    simp only [LinearMap.toMatrix'_apply,LinearMap.comp_apply,A]
    have he (p : CP) : op (f+g) p = op f p + op g p := by simp [op]; ring
    rw [he,map_add,Pi.add_apply]
  map_smul' c f := by
    simp only [LinearMap.toMatrix'_apply,LinearMap.comp_apply,A]
    have he (p : CP) : op (c • f) p = c • op f p := by
      simp only [op,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_C_mul,derivative_C_mul]; ring
    rw [he,map_smul,Pi.smul_apply,RingHom.id_apply]

noncomputable def coords {J : Type} (a : J → CP) (d : ℕ) : Option (Fin (d+1)) → J → ℂ
  | none => fun _ => 1
  | some i => fun j => (a j).coeff i

theorem affine {J : Type} (a : J → CP) {d : ℕ} (hd : ∀ j, (a j).natDegree ≤ d)
    (u n : CP) (L : CP →ₗ[ℂ] ℂ) :
    (fun j => L (u*a j+n)) ∈ span ℂ (Set.range (coords a d)) := by
  have e : (fun j => L (u*a j+n)) =
      (∑ i : Fin (d+1), L (u*X^i.val) • coords a d (some i)) + L n • coords a d none := by
    funext j
    have hj : a j = ∑ i : Fin (d+1), (a j).coeff i • (X:CP)^i.val := by
      simp only [smul_eq_C_mul]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => C ((a j).coeff i) * X^i) (d+1)]
      exact as_sum_range_C_mul_X_pow' (a j) (Nat.lt_succ_of_le (hd j))
    conv => lhs; rw [hj]
    rw [map_add,Finset.mul_sum,map_sum]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,coords,smul_eq_mul,mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm,map_smul,smul_eq_mul,mul_comm]
  rw [e]
  apply add_mem
  · apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (subset_span ⟨some i,rfl⟩)
  · exact Submodule.smul_mem _ _ (subset_span ⟨none,rfl⟩)

theorem nonsquare {J : Type} [Fintype J] {a : J → CP} {n : CP} {d : ℕ}
    (hd : ∀ j, (a j).natDegree ≤ d) (hn : n.natDegree ≤ 2*d)
    (diag : ∀ j, ¬ ∃ t : CP, a j ^ 2 + n=t^2)
    (off : ∀ i j, i ≠ j → ∃ t : CP, a i*a j+n=t^2) :
    Fintype.card J ≤ (2*d+2).choose (d+1) := by
  classical
  have card := monoBound (coords a d) (d+1)
  rw [Fintype.card_option,Fintype.card_fin,show d+1+1+(d+1)-1=2*d+2 by omega] at card
  apply card
  intro i
  obtain ⟨B,hB⟩ := inject (d:=d) (diag i)
  let M (j : J) := LinearMap.toMatrix' (B.comp (A d (a i*a j+n)))
  have e : Pi.single i (1:ℂ) = (fun j => (M j).det) := by
    funext j
    by_cases he : j=i
    · subst j; simp [M,←sq,hB]
    rw [Pi.single_eq_of_ne he]
    have h := natDegree_mul_le (p:=a i) (q:=a j)
    exact (singular ((natDegree_add_le _ _).trans
      (max_le (h.trans (by linarith [hd i,hd j])) hn)) (off i j (Ne.symm he)) B).symm
  rw [e]
  exact detMem _ M (fun j k => affine a hd (a i) n (entry B j k))

theorem low {n : Poly} {s : Finset Poly} (h : DataSet n s)
    (hd : ∀ p ∈ s, p.natDegree ≤ n.natDegree ∧ ¬∃ t : CP, (up p)^2+up n=t^2) :
    s.card ≤ (2*n.natDegree+2).choose (n.natDegree+1) := by
  have he := nonsquare (a:=fun p : s => up p) (n:=up n) (d:=n.natDegree)
    (fun p => by rw [upDeg]; exact (hd p p.property).1) (by rw [upDeg];omega)
    (fun p => (hd p p.property).2) (by
      intro i j ne
      obtain ⟨r,hr⟩ := h.2.2 i i.property j j.property (fun e => ne (Subtype.ext e))
      exact ⟨up r,by rw [←map_mul,←map_add,hr,map_pow]⟩)
  simpa using he
end D114

/-! ## Rigidity of quadratic pencils -/

open Polynomial
namespace D114

theorem twoRoots {a b c u v w : ℂ} (ha : a ≠ 0) (hd : b^2-a*c ≠ 0)
    (h : ∀ z : ℂ, a*z^2+2*b*z+c=0 → u*z^2+2*v*z+w=0) : u*c=a*w := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-a*c) (n:=2) (by decide)
  have hn : t ≠ 0 := fun e => hd (by rw [←ht,e];ring)
  have hp := h ((-b+t)/a) (by field_simp; linear_combination ht)
  have hm := h ((-b-t)/a) (by field_simp; linear_combination ht)
  field_simp at hp hm
  have hh : a*v=u*b := by
    apply mul_left_cancel₀ (show 4*t ≠ 0 by simp [hn])
    linear_combination hp - hm
  apply mul_left_cancel₀ ha
  linear_combination -hp + u*ht + 2*(-b+t)*hh

noncomputable def quadP (p q r : CP) (z : ℂ) := C (z^2)*p + C z*q + r

theorem rigid {p q r : CP} (hp : p ≠ 0)
    (hd : q^2-4*p*r ≠ 0) (hw : derivative p*r-p*derivative r ≠ 0) :
    ∃ z : ℂ, ¬∃ s : CP, quadP p q r z = s^2 := by
  by_contra! allsq
  apply mul_ne_zero (mul_ne_zero hp hd) hw
  apply Polynomial.funext
  intro x
  simp only [eval_mul,eval_sub,eval_pow,eval_ofNat,eval_zero]
  by_cases ha : eval x p = 0
  · simp [ha]
  by_cases hh : eval x q ^ 2 - 4 * eval x p * eval x r = 0
  · simp [hh]
  have h : eval x (derivative p) * eval x r = eval x p * eval x (derivative r) := by
    apply twoRoots (b:=eval x q / 2) (v:=eval x (derivative q) / 2) ha
    · intro e
      apply hh
      linear_combination 4*e
    intro z hz
    obtain ⟨s,hs⟩ := allsq z
    have he := congrArg (eval x) hs
    simp only [quadP,eval_add,eval_mul,eval_C,eval_pow] at he
    have h0 : eval x s = 0 := by
      apply sq_eq_zero_iff.mp
      linear_combination hz - he
    have h1 := congrArg (fun f : CP => eval x (derivative f)) hs
    simp only [quadP,map_add,derivative_C_mul,derivative_pow,eval_add,eval_mul,eval_C,
      eval_pow,h0] at h1
    norm_num at h1
    linear_combination h1
  rw [h,sub_self,mul_zero]

theorem finiteSq {p q r : CP} {d : ℕ}
    (h : ∃ z : ℂ, ¬∃ s : CP, quadP p q r z = s^2) :
    ∃ R : Finset ℂ, R.card ≤ 2*(d+1) ∧ ∀ z : ℂ,
      (quadP p q r z).natDegree ≤ 2*d → (∃ t : CP, quadP p q r z=t^2) → z ∈ R := by
  classical
  obtain ⟨z,hz⟩ := h
  obtain ⟨B,hB⟩ := inject (d:=d) hz
  let M : Matrix (Fin (d+1)) (Fin (d+1)) CP :=
    fun i j => C (entry B i j p)*X^2+C (entry B i j q)*X+C (entry B i j r)
  have ev (t : ℂ) :
      eval t M.det = (LinearMap.toMatrix' (B.comp (A d (quadP p q r t)))).det := by
    rw [←coe_evalRingHom,(evalRingHom t).map_det]
    congr 1
    ext i j
    change eval t (M i j) = entry B i j (quadP p q r t)
    unfold M quadP
    conv => rhs; rw [←smul_eq_C_mul,←smul_eq_C_mul,map_add,map_add,map_smul,map_smul]
    simp; ring
  have nz : M.det ≠ 0 := by
    intro he
    have hn := ev z
    rw [he,eval_zero,hB,LinearMap.toMatrix'_id,Matrix.det_one] at hn
    exact zero_ne_one hn
  refine ⟨M.det.roots.toFinset,?_,?_⟩
  · apply (Multiset.toFinset_card_le _).trans
    apply (card_roots' _).trans
    rw [Matrix.det_apply]
    apply natDegree_sum_le_of_forall_le
    intro σ _
    change (↑(Equiv.Perm.sign σ) • (∏ i, M (σ i) i) : CP).natDegree ≤ _
    apply (natDegree_smul_le _ _).trans
    apply (natDegree_prod_le _ _).trans
    have he (i : Fin (d+1)) : (M (σ i) i).natDegree ≤ 2 := by
      apply (natDegree_add_le _ _).trans
      apply max_le _ (by simp)
      apply (natDegree_add_le _ _).trans
      exact max_le ((natDegree_mul_le).trans (by simp)) ((natDegree_mul_le).trans (by simp))
    simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)
  · intro t ht he
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def,ev]
    exact singular ht he B
end D114

/-! ## Complementary divisors -/

open Polynomial Finset
namespace D114

/-- A common finite set covering all parameters in a complementary family. -/
theorem family {n b f : CP} {d : ℕ} (hn : n ≠ 0) (hb : b ≠ 0)
    (_hd : n.natDegree = d) (hdisc : n+b^2 ≠ 0) (hf : ∀ g : CP, n=f*g → ¬∃ c : ℂ, f=C c*g) :
    ∃ U : Finset CP, U.card ≤ 2*(d+1) ∧
      ∀ a : CP, (b*a+n).natDegree ≤ 2*d → (∃ t : CP, b*a+n=t^2) →
        (∃ (z : ℂ) (l : CP), C z*f*l=n ∧ 2*a=C z*f-l) → a ∈ U := by
  classical
  by_cases he : f ∣ n
  case neg =>
    refine ⟨∅,by simp,?_⟩
    rintro a _ _ ⟨z,l,e,_⟩
    exact (he ⟨C z*l,by rw [←e];ring⟩).elim
  obtain ⟨g,eg⟩ := he
  have hn' : f*g ≠ 0 := eg ▸ hn
  have hf0 := left_ne_zero_of_mul hn'
  have hg := right_ne_zero_of_mul hn'
  have ex := rigid (p:=b*f) (q:=2*n) (r:=-(b*g)) (mul_ne_zero hb hf0)

    (by
      rw [show (2*n)^2-4*(b*f)* -(b*g)=4*n*(n+b^2) by rw [eg]; ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hn) hdisc)
    (by
      intro hz
      obtain ⟨c,hc⟩ := proportional (neg_ne_zero.mpr (mul_ne_zero hb hg)) (sub_eq_zero.mp hz)
      exact hf g eg ⟨-c,mul_left_cancel₀ hb (by rw [hc,map_neg];ring)⟩)
  obtain ⟨R,hR,mem⟩ := finiteSq (d:=d) ex
  let v := fun z : ℂ => C (1/2 : ℂ)*(C z*f-C z⁻¹*g)
  refine ⟨R.image v,card_image_le.trans hR,?_⟩
  rintro a ha ⟨t,ht⟩ ⟨z,l,he,he'⟩
  have hz : z ≠ 0 := by intro h; rw [h,map_zero,zero_mul,zero_mul] at he; exact hn he.symm
  have el : C z*l = g := by
    apply mul_left_cancel₀ hf0
    rw [←eg,←he];ring
  have il : C z⁻¹*g = l := by
    rw [←el,←mul_assoc,←map_mul,inv_mul_cancel₀ hz,map_one,one_mul]
  have e : quadP (b*f) (2*n) (-(b*g)) z = C (2*z)*(b*a+n) := by
    unfold quadP
    rw [map_mul,map_ofNat,map_pow,←el]
    linear_combination -C z*b*he'
  refine mem_image.mpr ⟨z,mem z ?_ ?_,?_⟩
  · rw [e]
    exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact ha)
  · obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (2*z) (n:=2) (by decide)
    exact ⟨C w*t,by rw [e,ht,mul_pow,←map_pow,hw]⟩
  · unfold v
    rw [il,←he',←mul_assoc,show C (1/2:ℂ)*(2:CP)=1 by rw [←map_ofNat C 2,←map_mul];norm_num,one_mul]

theorem smallFactors {n : CP} (hn : n ≠ 0) (hd : n.natDegree = 3) :
    ∃ S : Finset CP, S.card ≤ 4 ∧ (∀ f ∈ S, f.natDegree ≤ 1) ∧
    ∀ a : CP, (∃ t : CP, a^2+n=t^2) →
      ∃ f ∈ S, ∃ (z : ℂ) (l : CP), C z*f*l=n ∧ 2*a=C z*f-l := by
  classical
  let S := insert (1:CP) (n.roots.toFinset.image fun z => X-C z)
  have hc : S.card ≤ 4 := by
    apply (card_insert_le _ _).trans
    have h := card_roots' n
    have h1 := Multiset.toFinset_card_le n.roots
    have h2 := card_image_le (s:=n.roots.toFinset) (f:=fun z => X-C z)
    omega
  refine ⟨S,hc,?_,?_⟩
  · intro f hf
    rcases mem_insert.mp hf with rfl | h
    · simp
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h; simp
  rintro a ⟨t,ht⟩
  have pair : ∃ p l : CP, p.natDegree ≤ 1 ∧ p*l=n ∧ 2*a=p-l := by
    have h : (a+t)*(t-a)=n := by linear_combination -ht
    have h0 : (a+t)*(t-a) ≠ 0 := h.symm ▸ hn
    have he := congrArg natDegree h
    rw [natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),hd] at he
    by_cases h1 : (a+t).natDegree ≤ 1
    · exact ⟨_,_,h1,h,by ring⟩
    exact ⟨-(t-a),-(a+t),by rw [natDegree_neg];omega,by rw [neg_mul_neg,mul_comm,h],by ring⟩
  obtain ⟨p,l,hp,he,he'⟩ := pair
  have h0 : p ≠ 0 := by intro e; rw [e,zero_mul] at he; exact hn he.symm
  by_cases hh : p.natDegree=0
  · exact ⟨1,mem_insert_self ..,p.coeff 0,l,by rw [mul_one,←eq_C_of_natDegree_eq_zero hh,he],
      by rw [mul_one,←eq_C_of_natDegree_eq_zero hh,he']⟩
  have h1 : p.degree=1 := by rw [degree_eq_natDegree h0,show p.natDegree=1 by omega];rfl
  let z := -p.coeff 0/p.leadingCoeff
  have e : C p.leadingCoeff*(X-C z)=p := by
    rw [mul_sub,←map_mul,show p.leadingCoeff*z = -p.coeff 0 by
      unfold z; field_simp [leadingCoeff_ne_zero.mpr h0],map_neg,sub_neg_eq_add]
    exact (eq_X_add_C_of_degree_eq_one h1).symm
  refine ⟨X-C z,mem_insert_of_mem (mem_image.mpr ⟨z,?_,rfl⟩),p.leadingCoeff,l,
    by rw [e,he],by rw [e,he']⟩
  rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def,←he,←e]
  simp

theorem exceptionalCubic {n : Poly} {s : Finset Poly} (h : DataSet n s)
    (hd : n.natDegree = 3) (hs : ∀ p ∈ s, p.natDegree ≤ 3 ∧ ∃ t : CP, (up p)^2+up n=t^2) :
    s.card ≤ 32 := by
  classical
  rcases s.eq_empty_or_nonempty with he|⟨a,ha⟩
  · simp [he]
  have hd' := (upDeg n).trans hd
  have hdsc : up n+(up a)^2 ≠ 0 := by
    intro e
    have he := congrArg natDegree (eq_neg_of_add_eq_zero_left e)
    rw [hd',natDegree_neg,natDegree_pow] at he
    omega
  obtain ⟨S,hS,_,mem⟩ := smallFactors (upNZ h.1) hd'
  choose U hu hv using fun f (_ : f ∈ S) =>
    family (upNZ h.1) (upNZ (h.2.1 a ha)) hd' hdsc (f:=f) (by
      rintro g e ⟨c,hc⟩
      rw [hc,show C c*g*g=C c*g^2 by ring] at e
      have hn : C c ≠ (0:CP) := by intro hz;rw [hz,zero_mul] at e;exact upNZ h.1 e
      rw [e,natDegree_C_mul (C_ne_zero.mp hn),natDegree_pow] at hd'
      omega)
  let V := fun f : S => U f f.property
  have hinj : Function.Injective up :=
    map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [←card_image_of_injective s hinj]
  apply le_trans (card_le_card (t := univ.biUnion V) ?_)
  · apply card_biUnion_le.trans
    have h' := sum_le_sum (s:=univ) (fun i (_ : i ∈ (univ : Finset S)) => hu i i.property)
    simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at h'
    exact h'.trans (by omega)
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf',hf''⟩ := mem _ (hs p hp).2
    apply mem_biUnion.mpr
    refine ⟨⟨f,hf'⟩,mem_univ _,hv f hf' _ ?_ ?_ hf''⟩
    · apply (natDegree_add_le _ _).trans
      apply max_le (natDegree_mul_le.trans ?_) (by omega)
      rw [upDeg,upDeg]; have := (hs a ha).1;have := (hs p hp).1;omega
    · by_cases he : a=p
      · rw [he,←sq];exact (hs p hp).2
      obtain ⟨t,ht⟩ := h.2.2 a ha p hp he
      exact ⟨up t,by rw [←map_mul,←map_add,ht,map_pow]⟩
end D114

/-! ## Squares on a line -/

open Polynomial
namespace D114
noncomputable def wr (u v : CP) := derivative u*v-u*derivative v

theorem wrsmall {u v : CP} (hu : u ≠ 0) (hv : v ≠ 0) (hw : wr u v ≠ 0) :
    (wr u v).natDegree < u.natDegree+v.natDegree := by
  have h : (wr u v).degree < u.degree+v.degree := by
    apply (degree_sub_le _ _).trans_lt
    rw [degree_mul,degree_mul]
    apply max_lt
    · exact WithBot.add_lt_add_right (degree_ne_bot.mpr hv) (degree_derivative_lt hu)
    · exact WithBot.add_lt_add_left (degree_ne_bot.mpr hu) (degree_derivative_lt hv)
  rw [degree_eq_natDegree hw,degree_eq_natDegree hu,degree_eq_natDegree hv] at h
  exact_mod_cast h

theorem wrPair {p q r s : CP} {x y : ℂ} (hx : p+C x*q=r^2) (hy : p+C y*q=s^2)
    (hxy : x ≠ y) (hw : wr p q ≠ 0) :
    r*s ∣ wr p q ∧ (wr p q).natDegree < 2*(r*s).natDegree := by
  have h : C (y-x)*wr p q = r*s*(2*wr r s) := by
    have e : wr (p+C x*q) (p+C y*q) = C (y-x)*wr p q := by
      unfold wr; rw [map_add,map_add,derivative_C_mul,derivative_C_mul,map_sub];ring
    rw [←e,hx,hy]
    unfold wr
    rw [derivative_pow,derivative_pow];push_cast;rw [map_ofNat];ring
  have hn := sub_ne_zero.mpr (Ne.symm hxy)
  have nz : r*s*(2*wr r s) ≠ 0 := h ▸ mul_ne_zero (C_ne_zero.mpr hn) hw
  have h1 := left_ne_zero_of_mul nz
  have h2 := right_ne_zero_of_mul nz
  refine ⟨(isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn)).dvd_mul_left.mp ⟨_,h⟩,?_⟩
  have e := congrArg natDegree h
  rw [natDegree_C_mul hn,natDegree_mul h1 h2,←map_ofNat C 2,natDegree_C_mul (by norm_num)] at e
  have hh := wrsmall (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h1) (right_ne_zero_of_mul h2)
  rw [←natDegree_mul (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h1)] at hh
  omega

theorem four {p q : CP} {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : ∃ t : CP, p=t^2) (ex : ∃ t : CP, p+C x*q=t^2)
    (ey : ∃ t : CP, p+C y*q=t^2) (ez : ∃ t : CP, p+C z*q=t^2) :
    wr p q = 0 := by
  induction p using WellFounded.induction (measure (fun u : CP => u.natDegree)).wf generalizing q with
  | h p ih =>
    by_contra hw
    have hn : p ≠ 0 := by intro e; simp [wr,e] at hw
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := ex
    obtain ⟨c,hc⟩ := ey
    obtain ⟨d,hd⟩ := ez
    have ha' : p+C (0:ℂ)*q=a^2 := by simpa
    by_cases cop : IsCoprime p q
    · have co {i j : ℂ} {u v : CP} (hi : p+C i*q=u^2) (hj : p+C j*q=v^2)
          (ne : i ≠ j) : IsCoprime u v := by
        rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
        intro t
        by_contra! bad
        have e := congrArg (aeval t) hi
        have f := congrArg (aeval t) hj
        simp only [map_add,map_mul,aeval_C,Algebra.algebraMap_self_apply,map_pow,
          bad.1,bad.2,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at e f
        have g : aeval t q = 0 := by
          apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
          linear_combination e-f
        rw [g,mul_zero,add_zero] at e
        exact ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mp cop t).elim
          (fun h => h e) (fun h => h g)
      have hco := ((co ha' hc hy.symm).mul_right (co ha' hd hz.symm)).mul_left
        ((co hb hc hxy).mul_right (co hb hd hxz))
      obtain ⟨e,h⟩ := wrPair ha' hb hx.symm hw
      obtain ⟨f,k⟩ := wrPair hc hd hyz hw
      have hh := natDegree_le_of_dvd (hco.mul_dvd e f) hw
      have he := ne_zero_of_dvd_ne_zero hw e
      have hf := ne_zero_of_dvd_ne_zero hw f
      rw [natDegree_mul he hf] at hh
      omega
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ] at cop
    push Not at cop
    obtain ⟨t,ht,ht'⟩ := cop
    let l := X-C t
    simp at ht ht'
    have div {u : CP} {i : ℂ} (e : p+C i*q = u^2) : l^2 ∣ u^2 := by
      apply pow_dvd_pow_of_dvd
      apply dvd_iff_isRoot.mpr
      have he := congrArg (aeval t) e
      simp [ht,ht'] at he
      exact sq_eq_zero_iff.mp he.symm
    obtain ⟨P,hP⟩ : l^2 ∣ p := ha.symm ▸ div ha'
    have hq : l^2 ∣ C x*q := by
      rw [←add_sub_cancel_left p (C x*q),hb]
      exact dvd_sub (div hb) ⟨P,hP⟩
    obtain ⟨Q,hQ⟩ := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hx)).dvd_mul_left.mp hq
    have hl : l ≠ 0 := X_sub_C_ne_zero t
    have rem {i : ℂ} {u : CP} (e : p+C i*q = u^2) : ∃ v : CP, P+C i*Q=v^2 := by
      have hv : l ∣ u := by
        apply dvd_iff_isRoot.mpr
        have he := congrArg (aeval t) e
        simp [ht,ht'] at he
        exact sq_eq_zero_iff.mp he.symm
      obtain ⟨v,rfl⟩ := hv
      refine ⟨v,mul_left_cancel₀ (pow_ne_zero 2 hl) ?_⟩
      rw [hP,hQ,mul_pow] at e
      linear_combination e
    have hlt : P.natDegree < p.natDegree := by
      rw [hP] at hn ⊢
      rw [natDegree_mul (pow_ne_zero _ hl) (right_ne_zero_of_mul hn),natDegree_pow]
      simp [l]
    have H := ih P hlt (q:=Q) (by simpa using rem ha') (rem hb) (rem hc) (rem hd)
    apply hw
    rw [hP,hQ]
    unfold wr at *
    rw [derivative_mul,derivative_mul]
    linear_combination (l^2)^2*H
end D114

/-! ## The scalar class -/

open Polynomial Finset
namespace D114

theorem upC (k : ℤ) : up (C k) = C (k:ℂ) := map_C (Int.castRingHom ℂ)
theorem injUp : Function.Injective up := map_injective (Int.castRingHom ℂ) Int.cast_injective

theorem integral {p a : Poly} (hp : p ≠ 0) (h : p.IsPrimitive)
    {z : ℂ} (e : up a=C z*up p) : ∃ k : ℤ, a=C k*p := by
  let m := p.coeff p.natDegree
  let n := a.coeff p.natDegree
  have hm : m ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hn : (n:ℂ) = z*(m:ℂ) := by
    have hh := congrArg (fun t : CP => t.coeff p.natDegree) e
    change (a.map (Int.castRingHom ℂ)).coeff p.natDegree =
      (C z*p.map (Int.castRingHom ℂ)).coeff p.natDegree at hh
    rw [coeff_C_mul,coeff_map,coeff_map] at hh
    exact hh
  have eq : C m*a=C n*p := by
    apply injUp
    rw [map_mul,map_mul,upC,upC,e,hn,map_mul]
    ring
  have hh := congrArg content eq
  rw [content_C_mul,content_C_mul,h.content_eq_one,mul_one,←Int.abs_eq_normalize,
    ←Int.abs_eq_normalize] at hh
  have hdiv : m ∣ n := by
    rw [←abs_dvd,←dvd_abs,←hh]
    exact dvd_mul_right _ _
  obtain ⟨k,hk⟩ := hdiv
  refine ⟨k,mul_left_cancel₀ (C_ne_zero.mpr hm) ?_⟩
  rw [eq,hk,map_mul,mul_assoc]

def scalar (n a : CP) := ∃ z : ℂ, a^2=C z*n

theorem scalarLine {p n a : CP} {z : ℂ} (he : n=C z*p^2)
    (ha : scalar n a) : ∃ c : ℂ, a=C c*p := by
  obtain ⟨w,hw⟩ := ha
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (w*z) (n:=2) (by decide)
  have eq : a^2=(C b*p)^2 := by rw [hw,he,mul_pow,←map_pow,hb,map_mul,mul_assoc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
  · exact ⟨b,h⟩
  · exact ⟨-b,by rw [map_neg,neg_mul,h]⟩

theorem scalarModel {n a : Poly} (ha : a ≠ 0) (hs : scalar (up n) (up a)) :
    ∃ z : ℂ, up n = C z*(up a.primPart)^2 := by
  obtain ⟨w,hw⟩ := hs
  have hn : w ≠ 0 := by
    intro e; rw [e,map_zero,zero_mul] at hw;exact pow_ne_zero 2 (upNZ ha) hw
  refine ⟨w⁻¹*(a.content:ℂ)^2,?_⟩
  rw [map_mul,map_pow,←upC,mul_assoc,←mul_pow,←map_mul,←a.eq_C_content_mul_primPart,
    hw,←mul_assoc,←map_mul,inv_mul_cancel₀ hn,map_one,one_mul]

theorem notAll {n : Poly} {s : Finset Poly} (h : ND n s)
    {p : Poly} (hp : p ≠ 0) (pr : p.IsPrimitive)
    {z : ℂ} (e : up n=C z*(up p)^2) :
    ∃ b ∈ s, ¬∃ w : ℂ, up b=C w*up p := by
  by_contra! bad
  apply h
  refine ⟨p,hp,?_,?_⟩
  · intro a ha
    obtain ⟨w,hw⟩ := bad a ha
    exact integral hp pr hw
  · exact integral (pow_ne_zero _ hp) (by rw [sq];exact pr.mul pr) (z:=z) (by rw [map_pow,e])

theorem scalarBound {n : Poly} {s t : Finset Poly} (h : DataSet n s) (nd : ND n s)
    (ht : t ⊆ s) (hs : ∀ a ∈ t, scalar (up n) (up a)) : t.card ≤ 2 := by
  classical
  by_contra! bad
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp bad
  obtain ⟨z,he⟩ := scalarModel (h.2.1 a (ht ha)) (hs a ha)
  let p := a.primPart
  have hp : up p ≠ 0 := upNZ a.primPart_ne_zero
  obtain ⟨d,hd,hn⟩ := notAll nd a.primPart_ne_zero a.isPrimitive_primPart he
  have H (i : Poly) (hi : i ∈ t) :
      ∃ x : ℂ, x ≠ 0 ∧ up i=C x*up p ∧ ∃ r : CP, up n+C x*(up d*up p)=r^2 := by
    obtain ⟨x,hx⟩ := scalarLine he (hs i hi)
    have ne : d ≠ i := by rintro rfl;exact hn ⟨x,hx⟩
    obtain ⟨r,hr⟩ := h.2.2 d hd i (ht hi) ne
    refine ⟨x,?_,hx,up r,?_⟩
    · intro e;rw [e,map_zero,zero_mul] at hx;exact upNZ (h.2.1 i (ht hi)) hx
    · rw [←map_pow,←hr,map_add,map_mul,hx];unfold p;ring
  obtain ⟨x,hx,ex,sx⟩ := H a ha
  obtain ⟨y,hy,ey,sy⟩ := H b hb
  obtain ⟨w,hw,ew,sw⟩ := H c hc
  have ns : ∃ r : CP, up n=r^2 := by
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq z (n:=2) (by decide)
    exact ⟨C u*up p,by rw [he,mul_pow,←map_pow C u,hu]⟩
  have hw' := four hx hy hw (fun e => hab (injUp (by rw [ex,ey,e])))
    (fun e => hac (injUp (by rw [ex,ew,e]))) (fun e => hbc (injUp (by rw [ey,ew,e]))) ns sx sy sw
  obtain ⟨v,hv⟩ := proportional (p:=up d*up p) (q:=up n) (upNZ h.1) (sub_eq_zero.mp
    (show wr (up d*up p) (up n)=0 by unfold wr at *;linear_combination -hw'))
  apply hn
  refine ⟨v*z,mul_right_cancel₀ hp ?_⟩
  rw [hv,he,map_mul];unfold p;ring
end D114

/-! ## The exceptional diagonal -/

open Polynomial Finset
namespace D114
def good (n f : CP) := ∀ g : CP, n=f*g → ¬∃ c : ℂ, f=C c*g

theorem allFactors {n : CP} (hn : n ≠ 0) :
    ∃ S : Finset CP, S.card ≤ 2^n.natDegree ∧ (∀ f ∈ S, good n f) ∧
      ∀ a : CP, ¬scalar n a → (∃ t : CP, a^2+n=t^2) →
      ∃ f ∈ S, ∃ (z : ℂ) (l : CP), C z*f*l=n ∧ 2*a=C z*f-l := by
  classical
  let F := fun t : Multiset ℂ => (t.map fun x => X-C x).prod
  let S := (n.roots.powerset.toFinset.image F).filter (good n)
  refine ⟨S,?_,fun _ h => (mem_filter.mp h).2,?_⟩
  · apply (card_filter_le _ _).trans
    apply card_image_le.trans
    apply (Multiset.toFinset_card_le _).trans
    rw [Multiset.card_powerset,splits_iff_card_roots.mp (IsAlgClosed.splits n)]
  rintro a ha ⟨t,ht⟩
  let p := a+t
  let l := t-a
  have he : p*l=n := by unfold p l;linear_combination -ht
  have hn' : p*l ≠ 0 := he.symm ▸ hn
  have hp := left_ne_zero_of_mul hn'
  have e : C p.leadingCoeff * F p.roots = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (splits_iff_card_roots.mp (IsAlgClosed.splits p))
  refine ⟨F p.roots,mem_filter.mpr ⟨mem_image.mpr ⟨p.roots,?_,rfl⟩,?_⟩,p.leadingCoeff,l,
    by rw [e,he],by rw [e];unfold p l;ring⟩
  · rw [Multiset.mem_toFinset,Multiset.mem_powerset]
    exact roots.le_of_dvd hn ⟨l,he.symm⟩
  · rintro g h ⟨c,hc⟩
    have hf : F p.roots ≠ 0 := by intro hz;rw [hz,zero_mul] at h;exact hn h
    have hg : g=C p.leadingCoeff*l := by
      apply mul_left_cancel₀ hf
      rw [←h,←he,←mul_assoc,mul_comm (F p.roots),e]
    have eq : p=C (p.leadingCoeff*c*p.leadingCoeff)*l := by
      calc
        _ = C p.leadingCoeff*F p.roots := e.symm
        _ = _ := by rw [hc,hg,map_mul,map_mul];ring
    let u := p.leadingCoeff*c*p.leadingCoeff
    have hu : u ≠ 0 := by intro hz;change p=C u*l at eq;rw [hz,map_zero,zero_mul] at eq;exact hp eq
    have h2 : 2*a=(C u-1)*l := by rw [sub_mul,one_mul,←eq];unfold p l;ring
    apply ha
    refine ⟨((u-1)^2/(4*u)),?_⟩
    apply mul_left_cancel₀ (C_ne_zero.mpr (show 4*u ≠ 0 by simp [hu]))
    rw [←mul_assoc (C (4*u)),←map_mul,mul_div_cancel₀ _ (show 4*u ≠ 0 by simp [hu]),
      map_pow,map_sub,map_one,map_mul,map_ofNat,←he,eq]
    change 4 * C u * a^2 = (C u-1)^2*(C u*l*l)
    linear_combination C u*(2*a+(C u-1)*l)*h2

theorem nonscalarBound {n : Poly} {s : Finset Poly} (h : DataSet n s)
    (hs : ∀ p ∈ s, p.natDegree ≤ n.natDegree ∧ ¬scalar (up n) (up p) ∧
      ∃ t : CP, (up p)^2+up n=t^2) :
    s.card ≤ 2^n.natDegree * (2*(n.natDegree+1)) := by
  classical
  rcases s.eq_empty_or_nonempty with he|⟨a,ha⟩
  · simp [he]
  have hdsc : up n+(up a)^2 ≠ 0 := by
    intro e
    exact (hs a ha).2.1 ⟨-1,by rw [map_neg,map_one,neg_one_mul];exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)⟩
  obtain ⟨S,hS,hf,mem⟩ := allFactors (upNZ h.1)
  rw [upDeg] at hS
  choose U hu hv using fun f (hh : f ∈ S) =>
    family (upNZ h.1) (upNZ (h.2.1 a ha)) (upDeg n) hdsc (f:=f) (hf f hh)
  let V := fun f : S => U f f.property
  rw [←card_image_of_injective s injUp]
  apply le_trans (card_le_card (t := univ.biUnion V) ?_)
  · apply card_biUnion_le.trans
    have h' := sum_le_sum (s:=univ) (fun i (_ : i ∈ (univ : Finset S)) => hu i i.property)
    simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at h'
    exact h'.trans (Nat.mul_le_mul_right _ hS)
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf',hf''⟩ := mem _ (hs p hp).2.1 (hs p hp).2.2
    apply mem_biUnion.mpr
    refine ⟨⟨f,hf'⟩,mem_univ _,hv f hf' _ ?_ ?_ hf''⟩
    · apply (natDegree_add_le _ _).trans
      apply max_le (natDegree_mul_le.trans ?_) (by rw [upDeg];omega)
      rw [upDeg,upDeg];have := (hs a ha).1;have := (hs p hp).1;omega
    · by_cases he : a=p
      · rw [he,←sq];exact (hs p hp).2.2
      obtain ⟨t,ht⟩ := h.2.2 a ha p hp he
      exact ⟨up t,by rw [←map_mul,←map_add,ht,map_pow]⟩
end D114
namespace D114
def exceptional (n p : Poly) := ∃ r : CP, (up p)^2+up n=r^2
def width (d : ℕ) := Nat.choose (2*d+2) (d+1)
def bound (d : ℕ) := if d=0 then 22 else
  width d + (2^d * (2*(d+1)) + 2) + (6*d^2+4*d) + 21

end D114

/-! ## A height estimate over the polynomial ring
The operator E = X d/dX preserves the degree bound of its argument.
All the expressions used below are polynomials, with no extraction of
square roots of leading coefficients or division in a function field.
-/

namespace D114.Height
open Polynomial
noncomputable section

def E (p : CP) : CP := X * derivative p
def W (p q : CP) : CP := E p * q - p * E q

lemma E_mul (p q : CP) : E (p*q) = E p*q + p*E q := by
  unfold E
  rw [derivative_mul]
  ring

lemma E_sub (p q : CP) : E (p-q) = E p - E q := by
  unfold E
  rw [map_sub,mul_sub]

lemma w_degree {p q : CP} (hp : p ≠ 0) (hq : q ≠ 0)
    (hd : p.natDegree ≠ q.natDegree) :
    W p q ≠ 0 ∧ (W p q).natDegree = p.natDegree + q.natDegree := by
  have hc : (W p q).coeff (p.natDegree+q.natDegree) ≠ 0 := by
    unfold W E
    rw [coeff_sub,coeff_mul_add_eq_of_natDegree_le (eulerDeg p) le_rfl,
      coeff_mul_add_eq_of_natDegree_le le_rfl (eulerDeg q),eulerTop,eulerTop,
      coeff_natDegree,coeff_natDegree]
    intro h
    have e := sub_eq_zero.mp h
    have z := mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp) ((mul_assoc _ _ _).symm.trans e)
    rw [mul_comm q.leadingCoeff] at z
    exact hd (by exact_mod_cast mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hq) z)
  refine ⟨fun hz => hc (by rw [hz,coeff_zero]),le_antisymm ?_ (le_natDegree_of_ne_zero hc)⟩
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le_of_le (eulerDeg p) le_rfl)
    (natDegree_mul_le_of_le le_rfl (eulerDeg q)))

def B (a r : CP) := 2*a*E r - E a*r

/-- A corrected minor formed from two polynomial square roots. -/
def L (a r c t : CP) := B a r * (c*t) - (a*r) * B c t

lemma minor_identity {a c r t x n : CP}
    (hr : a*x+n=r^2) (ht : c*x+n=t^2) :
    W ((c-a)*n) (a*t^2) = L a r c t * r * t := by
  have he : (c-a)*n = c*(r*r) - a*(t*t) := by
    rw [←sq,←sq,←hr,←ht]
    ring
  rw [he,sq]
  unfold W L B
  simp only [E_mul,E_sub]
  ring

lemma root_degree {a x n r : CP} (ha : a ≠ 0) (hx : x ≠ 0)
    (hd : n.natDegree < x.natDegree) (hr : a*x+n=r^2) :
    r ≠ 0 ∧ 2*r.natDegree = a.natDegree+x.natDegree := by
  have hh := congrArg natDegree hr
  have hm := natDegree_mul ha hx
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega),hm,natDegree_pow] at hh
  exact ⟨fun h => by rw [h,natDegree_zero] at hh; omega,hh.symm⟩

lemma minor_degree {a c r t x n : CP}
    (ha : a ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) (hn : n ≠ 0)
    (hd : n.natDegree < x.natDegree) (hac : a.natDegree < c.natDegree)
    (hr : a*x+n=r^2) (ht : c*x+n=t^2) :
    L a r c t ≠ 0 ∧ 2*(L a r c t).natDegree =
      a.natDegree+3*c.natDegree+2*n.natDegree := by
  obtain ⟨hr0,dr⟩ := root_degree ha hx hd hr
  obtain ⟨ht0,dt⟩ := root_degree hc hx hd ht
  have hca : c-a ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at hac; omega)
  have h₁ : ((c-a)*n).natDegree = c.natDegree+n.natDegree := by
    rw [natDegree_mul hca hn,natDegree_sub_eq_left_of_natDegree_lt hac]
  have h₂ : (a*t^2).natDegree = a.natDegree+2*t.natDegree := by
    rw [natDegree_mul ha (pow_ne_zero 2 ht0),natDegree_pow]
  have h := w_degree (mul_ne_zero hca hn) (mul_ne_zero ha (pow_ne_zero 2 ht0)) (by omega)
  rw [minor_identity hr ht] at h
  have hl := left_ne_zero_of_mul (left_ne_zero_of_mul h.1)
  have d := h.2
  rw [natDegree_mul (mul_ne_zero hl hr0) ht0,natDegree_mul hl hr0] at d
  exact ⟨hl,by omega⟩

/-- The first order differential expression with the weight of the anchor. -/
def M (a u : CP) := 2*a*E u - 3*E a*u

def K (a b u v : CP) := b*M a u*v - a*M b v*u

lemma outer_identity (a b u v : CP) :
    W (u^2*b^3) (v^2*a^3) = (a^2*b^2*u*v)*K a b u v := by
  unfold W K M
  simp only [pow_succ,pow_zero,one_mul,E_mul]
  ring

lemma outer_degree {a b u v : CP} (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hd : 2*u.natDegree+3*b.natDegree ≠ 2*v.natDegree+3*a.natDegree) :
    K a b u v ≠ 0 ∧ (K a b u v).natDegree =
      a.natDegree+b.natDegree+u.natDegree+v.natDegree := by
  have h₁ := mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 3 hb)
  have h₂ := mul_ne_zero (pow_ne_zero 2 hv) (pow_ne_zero 3 ha)
  have d₁ := natDegree_mul (pow_ne_zero 2 hu) (pow_ne_zero 3 hb)
  have d₂ := natDegree_mul (pow_ne_zero 2 hv) (pow_ne_zero 3 ha)
  rw [natDegree_pow,natDegree_pow] at d₁ d₂
  have h := w_degree h₁ h₂ (by omega)
  rw [outer_identity] at h
  have hk := right_ne_zero_of_mul h.1
  have dd := h.2
  have hp := mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)
  rw [natDegree_mul (left_ne_zero_of_mul h.1) hk, natDegree_mul (mul_ne_zero hp hu) hv,
    natDegree_mul hp hu, natDegree_mul (pow_ne_zero 2 ha) (pow_ne_zero 2 hb),
    natDegree_pow,natDegree_pow] at dd
  exact ⟨hk,by omega⟩

def H (a r c : CP) :=
  2*a*c*E (B a r) + (3*a*E c-3*c*E a)*B a r

lemma reduction (a r c t : CP) :
    M a (L a r c t) = t*H a r c - 2*a^2*r*E (B c t) := by
  unfold M L H
  rw [E_sub,E_mul,E_mul (c:CP),E_mul (a*r),E_mul a r]
  unfold B
  ring

/-- Cancellation makes the large square root a divisor of the outer minor. -/
lemma root_dvd (a b c r s t : CP) :
    t ∣ K a b (L a r c t) (L b s c t) := by
  refine ⟨b*H a r c*L b s c t - a*H b s c*L a r c t +
    2*a*b*c*E (B c t)*(b*s*B a r - a*r*B b s), ?_⟩
  unfold K
  rw [reduction,reduction]
  unfold L
  ring

/-- Three anchors of strictly increasing degrees control a simultaneous extension. -/
theorem extension {a b c r s t x n : CP}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) (hn : n ≠ 0)
    (hd : n.natDegree < x.natDegree) (hab : a.natDegree < b.natDegree)
    (hbc : b.natDegree < c.natDegree)
    (hr : a*x+n=r^2) (hs : b*x+n=s^2) (ht : c*x+n=t^2) :
    x.natDegree ≤ 3*a.natDegree+3*b.natDegree+5*c.natDegree+4*n.natDegree := by
  obtain ⟨hu,du⟩ := minor_degree ha hc hx hn hd (hab.trans hbc) hr ht
  obtain ⟨hv,dv⟩ := minor_degree hb hc hx hn hd hbc hs ht
  obtain ⟨hk,dk⟩ := outer_degree ha hb hu hv (by omega)
  have h := natDegree_le_of_dvd (root_dvd a b c r s t) hk
  have dt := (root_degree hc hx hd ht).2
  omega

end
end D114.Height

namespace D114
open Polynomial Finset

lemma extend_high {n : Poly} {S : Finset Poly} (h : DataSet n S)
    {a b c x : Poly} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hx : x ∈ S)
    (hd : n.natDegree < x.natDegree) (hab : a.natDegree < b.natDegree)
    (hbc : b.natDegree < c.natDegree) (hcx : c ≠ x)
    (dcx : c.natDegree ≤ x.natDegree) :
    x.natDegree ≤ 3*a.natDegree+3*b.natDegree+5*c.natDegree+4*n.natDegree := by
  obtain ⟨r,hr⟩ := h.2.2 _ ha _ hx (by rintro rfl; omega)
  obtain ⟨s,hs⟩ := h.2.2 _ hb _ hx (by rintro rfl; omega)
  obtain ⟨t,ht⟩ := h.2.2 _ hc _ hx hcx
  have z := Height.extension (upNZ (h.2.1 _ ha)) (upNZ (h.2.1 _ hb))
    (upNZ (h.2.1 _ hc)) (upNZ (h.2.1 _ hx)) (upNZ h.1)
    (by simpa only [upDeg] using hd) (by simpa only [upDeg] using hab)
    (by simpa only [upDeg] using hbc) (r:=up r) (s:=up s) (t:=up t)
    (by rw [←map_mul,←map_add,hr,map_pow]) (by rw [←map_mul,←map_add,hs,map_pow])
    (by rw [←map_mul,←map_add,ht,map_pow])
  simpa only [upDeg] using z

end D114

/-! ## The gap in polynomial degree
The product of the two conjugate expressions is controlled by the
regular-triple equation.  No ordering of the coefficients is required.
-/
namespace D114.Gap
open Polynomial
noncomputable def reg (a c x n : Poly) : Poly := (x-c-a)^2-4*(a*c+n)
noncomputable def core (a c x n : Poly) : Poly := 2*(a*c*x)+n*(a+c+x)

lemma factor {a c x n r s t : Poly}
    (hr : a*c+n=r^2) (hs : a*x+n=s^2) (ht : c*x+n=t^2) :
    (core a c x n + 2*(r*s*t)) * (core a c x n - 2*(r*s*t)) =
      n^2*reg a c x n := by
  rw [←sq_sub_sq, mul_pow, mul_pow, mul_pow, ←hr, ←hs, ←ht]
  unfold core reg
  ring

lemma reg_bound {a c x n : Poly}
    (ha : a.natDegree ≤ x.natDegree) (hc : c.natDegree ≤ x.natDegree)
    (hn : n.natDegree ≤ x.natDegree) :
    (reg a c x n).natDegree ≤ 2*x.natDegree := by
  unfold reg
  have p := natDegree_sub_le (x-c) a
  have q := natDegree_sub_le x c
  have r := natDegree_add_le (a*c) n
  have u := natDegree_mul_le (p:=a) (q:=c)
  have v := natDegree_mul_le (p:=(4:Poly)) (q:=a*c+n)
  rw [natDegree_ofNat] at v
  apply (natDegree_sub_le _ _).trans
  rw [natDegree_pow]
  omega

lemma core_degree {a c x n : Poly} (ha : a ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0)
    (da : n.natDegree < a.natDegree)
    (hac : a.natDegree ≤ c.natDegree) (hcx : c.natDegree ≤ x.natDegree) :
    (core a c x n).natDegree = a.natDegree+c.natDegree+x.natDegree := by
  have he : (2*(a*c*x)).natDegree = a.natDegree+c.natDegree+x.natDegree := by
    rw [natDegree_mul (by norm_num : (2:Poly) ≠ 0) (mul_ne_zero (mul_ne_zero ha hc) hx),
      natDegree_ofNat,zero_add,natDegree_mul (mul_ne_zero ha hc) hx,natDegree_mul ha hc]
  have h1 := natDegree_add_le a c
  have h2 := natDegree_add_le (a+c) x
  have h3 := natDegree_mul_le (p:=n) (q:=a+c+x)
  unfold core
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega),he]

lemma deg_prod {p q : Poly} (h : (p+q)*(p-q) ≠ 0) :
    p.natDegree ≤ ((p+q)*(p-q)).natDegree := by
  by_cases hp : p=0
  · simp [hp]
  have he := natDegree_add_le (p+q) (p-q)
  rw [show p+q+(p-q) = 2*p by ring,
    natDegree_mul (by norm_num : (2:Poly) ≠ 0) hp,natDegree_ofNat] at he
  rw [natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  omega

lemma growth {a c x n r s t : Poly}
    (ha : a ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) (hn : n ≠ 0)
    (da : n.natDegree < a.natDegree)
    (hac : a.natDegree ≤ c.natDegree) (hcx : c.natDegree ≤ x.natDegree)
    (hr : a*c+n=r^2) (hs : a*x+n=s^2) (ht : c*x+n=t^2)
    (hz : reg a c x n ≠ 0) :
    a.natDegree+c.natDegree ≤ x.natDegree+2*n.natDegree := by
  have hp := mul_ne_zero (pow_ne_zero 2 hn) hz
  have hh := factor hr hs ht
  have hd := deg_prod (show (core a c x n + 2*(r*s*t))*(core a c x n - 2*(r*s*t)) ≠ 0
    from hh.symm ▸ hp)
  rw [core_degree ha hc hx da hac hcx,hh,natDegree_mul (pow_ne_zero 2 hn) hz,
    natDegree_pow] at hd
  have := reg_bound (hac.trans hcx) hcx (da.le.trans (hac.trans hcx))
  omega

lemma three {a b f c x n : Poly} (hab : a ≠ b) (haf : a ≠ f) (hbf : b ≠ f) :
    reg a c x n ≠ 0 ∨ reg b c x n ≠ 0 ∨ reg f c x n ≠ 0 := by
  by_contra! h
  have eq (u v : Poly) (hn : u ≠ v) (hu : reg u c x n = 0) (hv : reg v c x n = 0) :
      u+v-2*x-2*c = 0 := by
    apply (mul_eq_zero.mp (show (u-v)*(u+v-2*x-2*c)=0 by
      rw [show (u-v)*(u+v-2*x-2*c) = reg u c x n - reg v c x n by unfold reg;ring,
        hu,hv,sub_zero])).resolve_left (sub_ne_zero.mpr hn)
  have h1 := eq a b hab h.1 h.2.1
  have h2 := eq a f haf h.1 h.2.2
  exact hbf (by linear_combination h1 - h2)

lemma strict {a c x n : Poly} (da : n.natDegree < a.natDegree)
    (hac : a.natDegree ≤ c.natDegree) (hcx : c.natDegree < x.natDegree) :
    reg a c x n ≠ 0 := by
  intro h
  have e := congrArg natDegree (sub_eq_zero.mp h)
  have h₁ := natDegree_sub_eq_left_of_natDegree_lt (p:=x) (q:=c) hcx
  rw [natDegree_pow,natDegree_sub_eq_left_of_natDegree_lt (by omega),h₁] at e
  have hm := natDegree_mul_le (p:=(4:Poly)) (q:=a*c+n)
  rw [natDegree_ofNat] at hm
  have h₂ := natDegree_mul_le (p:=a) (q:=c)
  have h₃ := natDegree_add_le (a*c) n
  omega

end D114.Gap

/-! ## Degree growth and the finite bound for large entries -/
namespace D114
open Polynomial Finset

private theorem one_gap {n : Poly} {S : Finset Poly} (h : DataSet n S)
    {a c x : Poly} (ha : a ∈ S) (hc : c ∈ S) (hx : x ∈ S)
    (ac : a ≠ c) (ax : a ≠ x) (cx : c ≠ x)
    (da : n.natDegree < a.natDegree)
    (hac : a.natDegree ≤ c.natDegree) (hcx : c.natDegree ≤ x.natDegree)
    (hne : Gap.reg a c x n ≠ 0) :
    a.natDegree + c.natDegree ≤ x.natDegree + 2*n.natDegree := by
  obtain ⟨r,hr⟩ := h.2.2 _ ha _ hc ac
  obtain ⟨s,hs⟩ := h.2.2 _ ha _ hx ax
  obtain ⟨t,ht⟩ := h.2.2 _ hc _ hx cx
  exact Gap.growth (h.2.1 _ ha) (h.2.1 _ hc) (h.2.1 _ hx) h.1 da hac hcx hr hs ht hne

/-- Sort a finite set by degree, retaining distinct elements even at tied degrees. -/
theorem byDegree (S : Finset Poly) {k : ℕ} (hk : k ≤ S.card) :
    ∃ p : Fin k → Poly, Function.Injective p ∧ (∀ i, p i ∈ S) ∧
      Monotone (fun i => (p i).natDegree) := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = S.card from Fintype.card_coe S)).symm
  let g (i : Fin k) : S := e (Fin.castLEEmb hk i)
  let d (i : Fin k) := (g i).val.natDegree
  refine ⟨fun i => (g (Tuple.sort d i)).val, ?_,fun i => (g _).property,Tuple.monotone_sort d⟩
  intro i j hij
  exact (Tuple.sort d).injective ((Fin.castLEEmb hk).injective (e.injective (Subtype.ext hij)))

/-- Once three smaller entries are available, two consecutive large
degrees must be strictly increasing and a Fibonacci inequality holds. -/
theorem sequence_gap {n : Poly} {S : Finset Poly} (h : DataSet n S)
    {k : ℕ} {p : Fin k → Poly} (inj : Function.Injective p)
    (mem : ∀ i, p i ∈ S) (ord : Monotone (fun i => (p i).natDegree))
    (big : ∀ i, 2*n.natDegree < (p i).natDegree)
    {i j l m o : Fin k} (ij : i < j) (jl : j < l) (lm : l < m) (mo : m < o) :
    (p l).natDegree+(p m).natDegree ≤ (p o).natDegree+2*n.natDegree := by
  have next (u : Fin k) (h₁ : u < m) (hr : Gap.reg (p u) (p m) (p o) n ≠ 0) :
      (p u).natDegree+(p m).natDegree ≤ (p o).natDegree+2*n.natDegree :=
    one_gap h (mem u) (mem m) (mem o) (inj.ne h₁.ne) (inj.ne (h₁.trans mo).ne)
      (inj.ne mo.ne) (by have := big u; omega) (ord h₁.le) (ord mo.le) hr
  have strict : (p m).natDegree < (p o).natDegree := by
    rcases Gap.three (c:=p m) (x:=p o) (n:=n) (inj.ne ij.ne) (inj.ne (ij.trans jl).ne)
        (inj.ne jl.ne) with h₁|h₂|h₃
    · have := next i ((ij.trans jl).trans lm) h₁
      have := big i
      omega
    · have := next j (jl.trans lm) h₂
      have := big j
      omega
    · have := next l lm h₃
      have := big l
      omega
  exact next l lm (Gap.strict (by have := big l; omega) (ord lm.le) strict)

/-- The original proof needed a bound of 21 here. Eleven suffice. -/
theorem high11 {n : Poly} {S : Finset Poly} (h : DataSet n S)
    (hs : ∀ a ∈ S, 3*n.natDegree < a.natDegree) : S.card ≤ 11 := by
  by_contra! bad
  obtain ⟨p,inj,mem,ord⟩ := byDegree S (k:=12) bad
  let d := fun i => (p i).natDegree
  have big : ∀ i, 2*n.natDegree < d i := by
    intro i
    have hv := hs _ (mem i)
    unfold d
    omega
  have step (l m o : Fin 12) (hl : 1 < l) (hm : l < m) (ho : m < o) :
      d l + d m ≤ d o + 2*n.natDegree :=
    sequence_gap h inj mem ord big (by decide : (0:Fin 12) < 1) hl hm ho
  have g4 := step 2 3 4 (by decide) (by decide) (by decide)
  have g5 := step 3 4 5 (by decide) (by decide) (by decide)
  have g6 := step 4 5 6 (by decide) (by decide) (by decide)
  have g7 := step 5 6 7 (by decide) (by decide) (by decide)
  have g8 := step 6 7 8 (by decide) (by decide) (by decide)
  have g9 := step 7 8 9 (by decide) (by decide) (by decide)
  have g10 := step 8 9 10 (by decide) (by decide) (by decide)
  have g11 := step 9 10 11 (by decide) (by decide) (by decide)
  have h₀ : 3*n.natDegree < d 0 := hs _ (mem 0)
  have h₂ : d 0 ≤ d 2 := ord (by decide : (0:Fin 12) ≤ 2)
  have h₃ : d 0 ≤ d 3 := ord (by decide : (0:Fin 12) ≤ 3)
  have hlast : d 5 ≤ d 11 := ord (by decide : (5:Fin 12) ≤ 11)
  have h₄ : d 0 < d 4 := by omega
  have h₅ : d 4 < d 5 := by omega
  have hu : d 11 ≤ 3*d 0 + 3*d 4 + 5*d 5 + 4*n.natDegree :=
    extend_high h (mem 0) (mem 4) (mem 5) (mem 11)
      (show n.natDegree < d 11 by omega) h₄ h₅ (inj.ne (by decide)) hlast
  omega

/-- More inclusive cut at twice the parameter degree for small parameters. -/
theorem high13 {n : Poly} {S : Finset Poly} (h : DataSet n S) (hd : n.natDegree ≤ 4)
    (hs : ∀ a ∈ S, 2*n.natDegree < a.natDegree) : S.card ≤ 13 := by
  by_contra! bad
  obtain ⟨p,inj,mem,ord⟩ := byDegree S (k:=14) bad
  let d := fun i => (p i).natDegree
  have big : ∀ i, 2*n.natDegree < d i := by
    intro i
    have hv := hs _ (mem i)
    unfold d
    omega
  have step (l m o : Fin 14) (hl : 1 < l) (hm : l < m) (ho : m < o) :
      d l + d m ≤ d o + 2*n.natDegree :=
    sequence_gap h inj mem ord big (by decide : (0:Fin 14) < 1) hl hm ho
  have g4 := step 2 3 4 (by decide) (by decide) (by decide)
  have g5 := step 3 4 5 (by decide) (by decide) (by decide)
  have g6 := step 4 5 6 (by decide) (by decide) (by decide)
  have g7 := step 5 6 7 (by decide) (by decide) (by decide)
  have g8 := step 6 7 8 (by decide) (by decide) (by decide)
  have g9 := step 7 8 9 (by decide) (by decide) (by decide)
  have g10 := step 8 9 10 (by decide) (by decide) (by decide)
  have g11 := step 9 10 11 (by decide) (by decide) (by decide)
  have g12 := step 10 11 12 (by decide) (by decide) (by decide)
  have g13 := step 11 12 13 (by decide) (by decide) (by decide)
  have h₀ : 2*n.natDegree < d 0 := big 0
  have h₂ : d 0 ≤ d 2 := ord (by decide : (0:Fin 14) ≤ 2)
  have h₃ : d 0 ≤ d 3 := ord (by decide : (0:Fin 14) ≤ 3)
  have hlast : d 5 ≤ d 13 := ord (by decide : (5:Fin 14) ≤ 13)
  have h₄ : d 0 < d 4 := by omega
  have h₅ : d 4 < d 5 := by omega
  have hu : d 13 ≤ 3*d 0 + 3*d 4 + 5*d 5 + 4*n.natDegree :=
    extend_high h (mem 0) (mem 4) (mem 5) (mem 13)
      (show n.natDegree < d 13 by omega) h₄ h₅ (inj.ne (by decide)) hlast
  omega

end D114

/-! ## Pair the intermediate degrees -/
namespace D114
open Polynomial Finset

lemma pair_even {n : Poly} {S : Finset Poly} (h : DataSet n S)
    {p q : Poly} (hp : p ∈ S) (hq : q ∈ S) (hd : n.natDegree < p.natDegree) :
    p.natDegree % 2 = q.natDegree % 2 := by
  by_cases he : p=q
  · rw [he]
  obtain ⟨r,hr⟩ := h.2.2 _ hp _ hq he
  have H := congrArg natDegree hr
  have eq := natDegree_mul (h.2.1 _ hp) (h.2.1 _ hq)
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega),eq,natDegree_pow] at H
  omega

lemma paired {n : Poly} {S : Finset Poly} (h : DataSet n S) {k : ℕ}
    (big : ∀ p ∈ S, n.natDegree < p.natDegree)
    (win : ∀ p ∈ S, p.natDegree ≤ k ∧ k ≤ p.natDegree+1) :
    S.card ≤ 2*k-n.natDegree+1 := by
  rcases S.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · simp [he]
  have hd := big _ hp
  have eq (q) (hq : q ∈ S) : q.natDegree = p.natDegree := by
    have := pair_even h hp hq hd
    have := win p hp
    have := win q hq
    omega
  have := fixedInt h hd eq
  have := win p hp
  omega

theorem midPaired {n : Poly} {s : Finset Poly} (h : DataSet n s)
    (deg : ∀ a ∈ s, n.natDegree < a.natDegree ∧ a.natDegree ≤ 3*n.natDegree) :
    s.card ≤ 3*n.natDegree^2+3*n.natDegree := by
  let d := n.natDegree
  let f := fun a : Poly => (a.natDegree-(d+1))/2
  have hf : Set.MapsTo f s (range d) := by
    intro a ha
    have := deg _ ha
    rw [mem_coe,mem_range]
    unfold f d; omega
  rw [card_eq_sum_card_fiberwise hf]
  calc
    _ ≤ ∑ i ∈ range d, (d+5+4*i) := by
      apply sum_le_sum
      intro i hi
      have hh := paired (subdata h (filter_subset (fun a => f a = i) s)) (k:=d+2+2*i)
        (fun a ha => (deg _ (mem_filter.mp ha).1).1) (by
          intro a ha
          obtain ⟨hm,he⟩ := mem_filter.mp ha
          have := deg _ hm
          unfold f d at he; unfold d; omega)
      unfold d at *; omega
    _ = 3*n.natDegree^2+3*n.natDegree := by
      rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum]
      have eq : ∀ m : ℕ, 2*∑ i ∈ range m, i + m = m^2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [sum_range_succ]; nlinarith
      unfold d; nlinarith [eq n.natDegree]

theorem cubicMiddle {n : Poly} {s : Finset Poly} (h : DataSet n s)
    (hd : n.natDegree = 3)
    (deg : ∀ a ∈ s, 3 < a.natDegree ∧ a.natDegree ≤ 6) : s.card ≤ 16 := by
  apply splitCard (fun p => p.natDegree = 4) (u:=6) (v:=10)
  · have hl := fixedInt (subdata h (filter_subset (fun p => p.natDegree = 4) s))
      (k:=4) (by omega) (fun a ha => (mem_filter.mp ha).2)
    omega
  · have hr := paired (subdata h (filter_subset (fun p => ¬p.natDegree = 4) s)) (k:=6)
      (fun a ha => hd.symm ▸ (deg _ (mem_filter.mp ha).1).1) (by
        intro a ha
        obtain ⟨ha,ne⟩ := mem_filter.mp ha
        have := deg _ ha
        omega)
    omega

end D114

namespace D114
open Polynomial Finset
/-! ## Separating the two cubic cases -/

/-- If degree 3 occurs, degree 2 is impossible. This also confines every
intermediate degree (4 through 6) to the single value 5. -/
lemma withThree {n : Poly} {s : Finset Poly} (h : DataSet n s)
    (hd : n.natDegree = 3) {p : Poly} (hp : p ∈ s) (dp : p.natDegree = 3)
    (q : Poly) (hq : q ∈ s) :
    q.natDegree = 0 ∨ q.natDegree % 2 = 1 := by
  by_cases he : p=q
  · subst q; omega
  obtain ⟨r,hr⟩ := h.2.2 p hp q hq he
  by_cases hz : q.natDegree = 0
  · exact Or.inl hz
  have e := congrArg natDegree hr
  have eq := natDegree_mul (h.2.1 _ hp) (h.2.1 _ hq)
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega),eq,natDegree_pow] at e
  omega

lemma cubicExceptionalDegree {n p : Poly} (hd : n.natDegree = 3)
    (he : exceptional n p) : 2 ≤ p.natDegree := by
  by_contra! bad
  obtain ⟨r,hr⟩ := he
  have eq := congrArg natDegree hr
  have h₁ := upDeg p
  have h₂ := upDeg n
  have h₃ := natDegree_pow (up p) 2
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega),natDegree_pow] at eq
  omega

lemma constant_factor {a n : CP} (hn : n ≠ 0)
    (hd : n.natDegree = 3) (da : a.natDegree = 3) (he : ∃ t : CP, a^2+n=t^2) :
    ∃ (z : ℂ) (l : CP), C z*1*l=n ∧ 2*a=C z*1-l := by
  obtain ⟨t,ht⟩ := he
  have h : (a+t)*(t-a)=n := by linear_combination -ht
  have h0 : (a+t)*(t-a) ≠ 0 := h.symm ▸ hn
  have deg := congrArg natDegree h
  rw [natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),hd] at deg
  have ha : a ≠ 0 := by intro e; simp [e] at da
  have bound := natDegree_sub_le (a+t) (t-a)
  rw [show a+t-(t-a)=2*a by ring,
    natDegree_mul (by norm_num : (2:CP) ≠ 0) ha,natDegree_ofNat,da] at bound
  by_cases hz : (a+t).natDegree=0
  · exact ⟨(a+t).coeff 0,t-a,by rw [mul_one,←eq_C_of_natDegree_eq_zero hz,h],
      by rw [mul_one,←eq_C_of_natDegree_eq_zero hz];ring⟩
  have hy : (-(t-a)).natDegree = 0 := by rw [natDegree_neg];omega
  exact ⟨(-(t-a)).coeff 0,-(a+t),
    by rw [mul_one,←eq_C_of_natDegree_eq_zero hy,neg_mul_neg,mul_comm,h],
    by rw [mul_one,←eq_C_of_natDegree_eq_zero hy];ring⟩

theorem exceptionalThree {n : Poly} {s : Finset Poly} (h : DataSet n s)
    (hd : n.natDegree = 3)
    (hs : ∀ p ∈ s, p.natDegree = 3 ∧ exceptional n p) :
    s.card ≤ 8 := by
  classical
  rcases s.eq_empty_or_nonempty with he|⟨a,ha⟩
  · simp [he]
  have hd' := (upDeg n).trans hd
  have hdisc : up n+(up a)^2 ≠ 0 := by
    intro e
    have he := congrArg natDegree (eq_neg_of_add_eq_zero_left e)
    rw [hd',natDegree_neg,natDegree_pow] at he
    omega
  obtain ⟨U,hu,hm⟩ := family (upNZ h.1) (upNZ (h.2.1 a ha)) hd' hdisc (f:=1) (by
    rintro g e ⟨c,hc⟩
    rw [one_mul] at e
    have hn : C c ≠ (0:CP) := by intro hz;rw [hz,zero_mul] at hc;exact one_ne_zero hc
    have dd := congrArg natDegree hc
    rw [natDegree_one,natDegree_C_mul (C_ne_zero.mp hn),←e,hd'] at dd
    omega)
  rw [←card_image_of_injective s injUp]
  apply le_trans (card_le_card (t:=U) ?_) hu
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  apply hm
  · apply (natDegree_add_le _ _).trans
    apply max_le (natDegree_mul_le.trans ?_) (by omega)
    rw [upDeg,upDeg,(hs _ ha).1,(hs _ hp).1]
  · by_cases he : a=p
    · rw [he,←sq];exact (hs p hp).2
    obtain ⟨t,ht⟩ := h.2.2 a ha p hp he
    exact ⟨up t,by rw [←map_mul,←map_add,ht,map_pow]⟩
  · exact constant_factor (upNZ h.1) hd' ((upDeg p).trans (hs p hp).1) (hs p hp).2

theorem cubicSmallOdd {n : Poly} {s : Finset Poly} (h : DataSet n s)
    (hd : n.natDegree = 3)
    (hs : ∀ p ∈ s, p.natDegree ≤ 3 ∧ (p.natDegree = 0 ∨ p.natDegree % 2 = 1)) :
    s.card ≤ 78 := by
  classical
  apply splitCard (fun p => ¬exceptional n p) (u:=70) (v:=8)
  · have hl := low (subdata h (filter_subset (fun p => ¬exceptional n p) s)) (by
      intro p hp
      obtain ⟨hp,hn⟩ := mem_filter.mp hp
      exact ⟨by rw [hd];exact (hs p hp).1,hn⟩)
    exact hl.trans (by rw [hd];decide)
  · apply exceptionalThree (subdata h (filter_subset _ _)) hd
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    have he := not_not.mp hn
    have := cubicExceptionalDegree hd he
    have := hs p hp
    exact ⟨by omega,he⟩

theorem cubicSmallTwo {n : Poly} {s : Finset Poly} (h : DataSet n s)
    (hd : n.natDegree = 3) (hs : ∀ p ∈ s, p.natDegree ≤ 2) :
    s.card ≤ 52 := by
  classical
  apply splitCard (fun p => ¬exceptional n p) (u:=20) (v:=32)
  · let T := s.filter (fun p => ¬exceptional n p)
    have he := nonsquare (a:=fun p : T => up p) (n:=up n) (d:=2)
      (fun p => by rw [upDeg]; exact hs p (mem_filter.mp p.property).1)
      (by rw [upDeg];omega)
      (fun p => (mem_filter.mp p.property).2) (by
        intro i j ne
        obtain ⟨r,hr⟩ := h.2.2 i (mem_filter.mp i.property).1 j (mem_filter.mp j.property).1
          (fun e => ne (Subtype.ext e))
        exact ⟨up r,by rw [←map_mul,←map_add,hr,map_pow]⟩)
    rw [Fintype.card_coe] at he
    exact he
  · apply exceptionalCubic (subdata h (filter_subset _ _)) hd
    intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact ⟨(hs a ha).trans (by decide),not_not.mp he⟩

/-- Cubic parameter, separated by the presence of an entry of degree three. -/
theorem cubic99 {n : Poly} {s : Finset Poly}
    (h : DataSet n s) (hd : n.natDegree = 3) : s.card ≤ 99 := by
  apply splitCard (fun a => a.natDegree ≤ 6) (u:=86) (v:=13)
  · by_cases ex : ∃ p ∈ s, p.natDegree = 3
    · obtain ⟨p,hp,dp⟩ := ex
      have H := withThree h hd hp dp
      apply splitCard (fun a => a.natDegree ≤ 3) (u:=78) (v:=8)
      · apply cubicSmallOdd (n:=n) _ hd
        · intro q hq
          exact ⟨(mem_filter.mp hq).2,H q (mem_filter.mp (mem_filter.mp hq).1).1⟩
        exact subdata h (by intro q hq;exact (mem_filter.mp (mem_filter.mp hq).1).1)
      · refine le_trans (fixedInt (n:=n) (k:=5) ?_ (by omega) ?_) (by rw [hd])
        · exact subdata h (by intro q hq;exact (mem_filter.mp (mem_filter.mp hq).1).1)
        intro q hq
        obtain ⟨hq,hm⟩ := mem_filter.mp hq
        obtain ⟨hq,hl⟩ := mem_filter.mp hq
        have := H q hq
        omega
    · push_neg at ex
      apply le_trans (b:=52+16)
      · apply splitCard (fun a => a.natDegree ≤ 3)
        · apply cubicSmallTwo (n:=n) _ hd
          · intro q hq
            have := ex q (mem_filter.mp (mem_filter.mp hq).1).1
            have := (mem_filter.mp hq).2
            omega
          exact subdata h (by intro q hq;exact (mem_filter.mp (mem_filter.mp hq).1).1)
        · apply cubicMiddle (n:=n) _ hd
          · intro q hq
            exact ⟨lt_of_not_ge (mem_filter.mp hq).2,(mem_filter.mp (mem_filter.mp hq).1).2⟩
          exact subdata h (by intro q hq;exact (mem_filter.mp (mem_filter.mp hq).1).1)
      · decide
  · apply high13 (subdata h (filter_subset _ _)) (by omega)
    intro a ha
    have := (mem_filter.mp ha).2
    omega

end D114

/-! ## Unconditional bounds -/
open Polynomial Finset
namespace D114

theorem degreeZeroStrong {n : Poly} {s : Finset Poly}
    (h : DataSet n s) (nd : ND n s) (hd : n.natDegree = 0) : s.card ≤ 12 := by
  have ex : ∃ b ∈ s, b.natDegree ≠ 0 := by
    by_contra! bad
    apply nd
    exact ⟨1,one_ne_zero,fun p hp => ⟨_,by rw [mul_one]; exact eq_C_of_natDegree_eq_zero (bad p hp)⟩,
      _,by rw [one_pow,mul_one]; exact eq_C_of_natDegree_eq_zero hd⟩
  obtain ⟨b,hb,db⟩ := ex
  apply splitCard (fun a => a.natDegree = 0) (u:=1) (v:=11)
  · apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,dp⟩ := mem_filter.mp hp
    obtain ⟨hq,dq⟩ := mem_filter.mp hq
    by_contra ne
    obtain ⟨r,hr⟩ := h.2.2 p hp b hb (by rintro rfl; contradiction)
    obtain ⟨t,ht⟩ := h.2.2 q hq b hb (by rintro rfl; contradiction)
    have ep := eq_C_of_natDegree_eq_zero ((upDeg p).trans dp)
    have eq := eq_C_of_natDegree_eq_zero ((upDeg q).trans dq)
    have en := eq_C_of_natDegree_eq_zero ((upDeg n).trans hd)
    apply db
    rw [←upDeg]
    apply constPair (r:=up r) (t:=up t) (a:=(up p).coeff 0) (b:=(up q).coeff 0)
      (m:=(up n).coeff 0)
    · exact fun e => upNZ h.1 (en.trans (by rw [e,map_zero]))
    · exact fun e => upNZ (h.2.1 p hp) (ep.trans (by rw [e,map_zero]))
    · exact fun e => upNZ (h.2.1 q hq) (eq.trans (by rw [e,map_zero]))
    · intro e
      exact ne (map_injective (Int.castRingHom ℂ) Int.cast_injective
        (show up p = up q by rw [ep,e,←eq]))
    · rw [←ep,←en,←map_mul,←map_add,hr,map_pow]
    · rw [←eq,←en,←map_mul,←map_add,ht,map_pow]
  · apply high11 (subdata h (filter_subset _ _))
    intro a ha
    have := (mem_filter.mp ha).2
    omega

/-- Stronger numerical bound. The original function is kept as D114.bound. -/
def strongBound (d : ℕ) := if d=0 then 12 else
  width d + (2^d * (2*(d+1)) + 2) + (3*d^2+3*d) + 11

theorem estimateStrong
    {n : Poly} {s : Finset Poly} (h : DataSet n s) (nd : ND n s) :
    s.card ≤ strongBound n.natDegree := by
  classical
  unfold strongBound
  split
  · exact degreeZeroStrong h nd ‹_›
  apply splitCard (fun a => a.natDegree ≤ 3*n.natDegree)
  · apply splitCard (fun a => a.natDegree ≤ n.natDegree)
    · apply splitCard (fun a => ¬exceptional n a)
      · apply low (n:=n)
        · exact subdata h (by intro a ha; exact (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1)
        intro a ha
        exact ⟨(mem_filter.mp (mem_filter.mp ha).1).2,(mem_filter.mp ha).2⟩
      · apply splitCard (fun a => ¬scalar (up n) (up a))
        · apply nonscalarBound (n:=n)
          · exact subdata h (by
              intro a ha
              exact (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).1)
          intro a ha
          obtain ⟨h1,h2⟩ := mem_filter.mp ha
          obtain ⟨h3,h4⟩ := mem_filter.mp h1
          exact ⟨(mem_filter.mp h3).2,h2,not_not.mp h4⟩
        · apply scalarBound h nd
          · intro a ha
            exact (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).1
          exact fun a ha => not_not.mp (mem_filter.mp ha).2
    · apply midPaired (n:=n)
      · exact subdata h (by intro a ha; exact (mem_filter.mp (mem_filter.mp ha).1).1)
      intro a ha
      exact ⟨lt_of_not_ge (mem_filter.mp ha).2,(mem_filter.mp (mem_filter.mp ha).1).2⟩
  · apply high11 (subdata h (filter_subset _ _))
    exact fun a ha => lt_of_not_ge (mem_filter.mp ha).2

theorem high {n : Poly} {s : Finset Poly} (h : DataSet n s)
    (hs : ∀ p ∈ s, 3*n.natDegree < p.natDegree) : s.card ≤ 21 :=
  (high11 h hs).trans (by decide)

theorem degreeZero {n : Poly} {s : Finset Poly} (h : DataSet n s)
    (nd : ND n s) (hd : n.natDegree = 0) : s.card ≤ 22 :=
  (degreeZeroStrong h nd hd).trans (by decide)

theorem compare_bounds (d : ℕ) : strongBound d ≤ bound d := by
  unfold strongBound bound
  split <;> omega

/-- The original conclusion, with no external integer theorem. -/
theorem estimate {n : Poly} {s : Finset Poly} (h : DataSet n s) (nd : ND n s) :
    s.card ≤ bound n.natDegree :=
  (estimateStrong h nd).trans (compare_bounds _)

theorem cubicTruncated {n : Poly} {s : Finset Poly} (h : DataSet n s)
    (hd : n.natDegree = 3) (hs : ∀ p ∈ s, p.natDegree ≤ 9) : s.card ≤ 168 := by
  classical
  have hh : s.card ≤ (2*n.natDegree+2).choose (n.natDegree+1) + 32 +
      (6*n.natDegree^2+4*n.natDegree) := by
    apply splitCard (fun a => a.natDegree ≤ n.natDegree)
    · apply splitCard (fun a => ¬exceptional n a)
      · apply low (n:=n)
        · exact subdata h (by intro a ha; exact (mem_filter.mp (mem_filter.mp ha).1).1)
        intro a ha
        exact ⟨(mem_filter.mp (mem_filter.mp ha).1).2,(mem_filter.mp ha).2⟩
      · apply exceptionalCubic _ hd
        · intro a ha
          exact ⟨hd ▸ (mem_filter.mp (mem_filter.mp ha).1).2,not_not.mp (mem_filter.mp ha).2⟩
        exact subdata h (by intro a ha; exact (mem_filter.mp (mem_filter.mp ha).1).1)
    · apply mid (n:=n)
      · exact subdata h (filter_subset _ _)
      intro a ha
      exact ⟨lt_of_not_ge (mem_filter.mp ha).2,by rw [hd];exact hs _ (mem_filter.mp ha).1⟩
  rw [hd] at hh
  exact hh

/-- Cubic upper bound in the first Lean submission. -/
theorem cubic {n : Poly} {s : Finset Poly}
    (h : DataSet n s) (hd : n.natDegree = 3) : s.card ≤ 189 :=
  (cubic99 h hd).trans (by decide)

end D114

/-! ## The exact statements in the paper -/
namespace D114
open Finset Polynomial

/-- Equation (1.2) in the October paper. -/
def paperBound (d : ℕ) := if d=0 then 22 else
  (2^d+d+1).choose (d+1)+2^(2*d+1)+6*d^2+4*d+23

theorem compare_paper (d : ℕ) :
    strongBound d ≤ (2^d+d+1).choose (d+1)+2^(2*d+1)+6*d^2+4*d+21 := by
  have hl : d+1 ≤ 2^d := Nat.lt_two_pow_self
  have hc := Nat.choose_le_choose (d+1) (show 2*d+2 ≤ 2^d+d+1 by omega)
  have hc' : 2^d * (2*(d+1)) ≤ 2^(2*d+1) := by
    calc
      _ ≤ 2^d*(2*2^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hl)
      _ = 2^(2*d+1) := by rw [show 2*d+1=d+1+d by omega,pow_add,pow_succ,mul_assoc]
  unfold strongBound width
  split <;> omega

/-- Theorem 1.2, with the original bound. -/
theorem theorem_1_2 {n : Poly} {s : Finset Poly} (h : DataSet n s) (nd : ND n s) :
    s.card ≤ paperBound n.natDegree := by
  have h₀ := degreeZero h nd
  have h₁ := (estimateStrong h nd).trans (compare_paper _)
  unfold paperBound
  split
  · exact h₀ ‹_›
  · omega

noncomputable def delta (n : Poly) : ℕ := by
  classical
  exact if ∃ r : CP, up n = r^2 then 1 else 0

/-- Equation (1.3), including the square correction. -/
theorem equation_1_3 {n : Poly} {s : Finset Poly} (h : DataSet n s) (nd : ND n s) :
    let d := n.natDegree
    s.card ≤ (2^d+d+1).choose (d+1)+2^(2*d+1)+6*d^2+4*d+21+2*delta n := by
  exact (estimateStrong h nd).trans ((compare_paper _).trans (Nat.le_add_right _ _))

theorem corollary_1_3 {n : Poly} {s : Finset Poly}
    (h : DataSet n s) (hd : n.natDegree = 3) : s.card ≤ 646 :=
  (cubic99 h hd).trans (by decide)

theorem odd_nondegenerate {n : Poly} (hn : n ≠ 0) (hd : Odd n.natDegree)
    (s : Finset Poly) : ND n s := by
  rintro ⟨p,hp,_,k,hk⟩
  have hc : (C k : Poly) ≠ 0 := fun e => hn (hk.trans (by rw [e,zero_mul]))
  rw [hk,natDegree_mul hc (pow_ne_zero 2 hp),natDegree_C,natDegree_pow] at hd
  rw [Nat.odd_iff] at hd
  omega

theorem odd_estimate {n : Poly} {s : Finset Poly}
    (h : DataSet n s) (hd : Odd n.natDegree) : s.card ≤ strongBound n.natDegree :=
  estimateStrong h (odd_nondegenerate h.1 hd _)

/-- The two quantifiers in the unrestricted variant, Proposition 7.1. -/
def PositiveIntegerBound (M : ℕ) : Prop :=
  ∀ (N : ℤ), N ≠ 0 → ∀ T : Finset ℤ, (∀ b ∈ T, 0 < b) →
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ r : ℤ, a*b+N = r^2) → T.card ≤ M

def Unrestricted (d B : ℕ) : Prop :=
  ∀ (n : Poly) (s : Finset Poly), DataSet n s → n.natDegree = d → s.card ≤ B

lemma integer_root {p r : Poly} {z : ℤ} (hp : p ≠ 0) (he : C z * p^2 = r^2) :
    ∃ k : ℤ, z=k^2 := by
  have eq := congrArg leadingCoeff he
  rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow,leadingCoeff_pow] at eq
  obtain ⟨k,hk⟩ := (Int.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    (show p.leadingCoeff^2 ∣ r.leadingCoeff^2 from ⟨z,by rw [mul_comm,eq]⟩)
  rw [hk,mul_pow,mul_comm z] at eq
  exact ⟨k,mul_left_cancel₀ (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hp)) eq⟩

lemma signed_integer_bound {M : ℕ} (hm : PositiveIntegerBound M)
    {N : ℤ} (hn : N ≠ 0) (T : Finset ℤ) (hT : ∀ a ∈ T, a ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ r : ℤ, a*b+N=r^2) :
    T.card ≤ M+M := by
  rw [←filter_card_add_filter_neg_card_eq_card (fun x : ℤ => 0 < x)]
  apply Nat.add_le_add
  · exact hm N hn _ (fun _ ha => (mem_filter.mp ha).2)
      (fun _ ha _ hb => hs _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1)
  · rw [←card_image_of_injective _ (neg_injective (G:=ℤ))]
    apply hm N hn
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨ha,na⟩ := mem_filter.mp ha
      have := hT a ha
      omega
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [neg_mul_neg]
    exact hs a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (fun he => ne (congrArg Neg.neg he))

theorem unrestricted_of_integer {M : ℕ} (hm : PositiveIntegerBound M) (d : ℕ) :
    Unrestricted d (max (strongBound d) (M+M)) := by
  intro n s h hd
  by_cases nd : ND n s
  · exact le_max_of_le_left (hd ▸ estimateStrong h nd)
  apply le_max_of_le_right
  obtain ⟨p,hp,ha,N,hn⟩ := not_not.mp nd
  have hN : N ≠ 0 := fun e => h.1 (hn.trans (by rw [e,map_zero,zero_mul]))
  choose! b hb using ha
  have bi : Set.InjOn b ↑s := by
    intro x hx y hy be
    exact (hb x hx).trans (by rw [be,←hb y hy])
  rw [←card_image_of_injOn bi]
  apply signed_integer_bound hm hN
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    intro e
    exact h.2.1 x hx ((hb x hx).trans (by rw [e,map_zero,zero_mul]))
  · intro a ha b' hb' ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
    obtain ⟨r,hr⟩ := h.2.2 x hx y hy (fun e => ne (congrArg b e))
    apply integer_root (r:=r) hp
    rw [hb x hx,hb y hy,hn] at hr
    rw [←hr,map_add,map_mul]
    ring

theorem integer_of_unrestricted {e B : ℕ} (hu : Unrestricted (2*e) B) :
    PositiveIntegerBound B := by
  intro N hn T ht hs
  let p := (X:Poly)^e
  have hp : p ≠ 0 := pow_ne_zero _ X_ne_zero
  let F : ℤ → Poly := fun x => C x*p
  have hf : Function.Injective F := fun _ _ h => C_injective (mul_right_cancel₀ hp h)
  rw [←card_image_of_injective T hf]
  apply hu (C N*p^2)
  · refine ⟨mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ hp),?_,?_⟩
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact mul_ne_zero (C_ne_zero.mpr (ht x hx).ne') hp
    intro a ha b hb ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨r,hr⟩ := hs x hx y hy (fun e => ne (congrArg F e))
    have eq := congrArg (C : ℤ →+* Poly) hr
    rw [map_add,map_mul,map_pow] at eq
    refine ⟨C r*p,?_⟩
    unfold F
    linear_combination p^2*eq
  · rw [natDegree_mul (C_ne_zero.mpr hn) (pow_ne_zero _ hp),natDegree_C,natDegree_pow,
      zero_add,show p.natDegree = e from natDegree_X_pow _]

/-- The equivalence makes no assertion that an absolute integer bound exists. -/
theorem proposition_7_1 (e : ℕ) :
    (∃ M, PositiveIntegerBound M) ↔ (∃ B, Unrestricted (2*e) B) :=
  ⟨fun ⟨_,h⟩ => ⟨_,unrestricted_of_integer h _⟩,fun ⟨_,h⟩ => ⟨_,integer_of_unrestricted h⟩⟩

end D114

/-! ## The two main conclusions with the hypotheses written out -/
namespace D114
open Polynomial Finset

theorem problem_1_14 {n : Polynomial ℤ} {s : Finset (Polynomial ℤ)}
    (hn : n ≠ 0) (hs : ∀ p ∈ s, p ≠ 0)
    (hp : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ∃ r : Polynomial ℤ, p*q+n=r^2)
    (nd : ¬∃ p : Polynomial ℤ, p ≠ 0 ∧
      (∀ a ∈ s, ∃ k : ℤ, a = C k*p) ∧ (∃ k : ℤ, n = C k*p^2)) :
    let d := n.natDegree
    s.card ≤ if d=0 then 12 else
      (2*d+2).choose (d+1) + 2^(d+1)*(d+1) + 3*d^2 + 3*d + 13 := by
  have H := estimateStrong (n:=n) (s:=s) ⟨hn,hs,hp⟩ nd
  dsimp only
  unfold strongBound width at H
  split at H <;> rename_i he
  · rw [if_pos he]; exact H
  · rw [if_neg he,pow_succ,mul_assoc];omega

theorem problem_1_14_cubic {n : Polynomial ℤ} {s : Finset (Polynomial ℤ)}
    (hd : n.natDegree = 3)
    (hs : ∀ p ∈ s, p ≠ 0)
    (hp : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ∃ r : Polynomial ℤ, p*q+n=r^2) :
    s.card ≤ 99 :=
  cubic99 ⟨fun e => by simp [e] at hd,hs,hp⟩ hd

end D114
