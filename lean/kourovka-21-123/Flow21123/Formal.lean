import Flow21123.Words
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Rational word polynomials

`Poly ι` is the free associative algebra over `ℚ`. `Hi i f` says that `f` has no word of
length `< i`; `EqLow N f g` is congruence in lengths `< N`. The predicate `Adm p i f`
controls denominators: a coefficient of `w` may have the denominator `p^s` only if
`(p-1)s + i ≤ |w|`. Exponentials, logarithms and all the identities used below stay in this
class.
-/

namespace Flow
noncomputable section
open Finset
open scoped Classical

abbrev Poly (ι : Type*) := MonoidAlgebra ℚ (FreeMonoid ι)
variable {ι κ : Type*}
abbrev mon (w : FreeMonoid ι) (q : ℚ) : Poly ι := MonoidAlgebra.single w q
def X (a : ι) : Poly ι := mon (FreeMonoid.of a) 1

lemma mon_apply (w v : FreeMonoid ι) (q : ℚ) : mon w q v = if w = v then q else 0 :=
  MonoidAlgebra.single_apply
lemma add_app (f g : Poly ι) (w : FreeMonoid ι) : (f+g) w = f w + g w := rfl
lemma sub_app (f g : Poly ι) (w : FreeMonoid ι) : (f-g) w = f w - g w := rfl
lemma neg_app (f : Poly ι) (w : FreeMonoid ι) : (-f) w = - f w := rfl
lemma smul_app (q : ℚ) (f : Poly ι) (w : FreeMonoid ι) : (q • f) w = q * f w := rfl
lemma mon_mul (u v : FreeMonoid ι) (q r : ℚ) : mon u q * mon v r = mon (u*v) (q*r) :=
  MonoidAlgebra.single_mul_single ..
lemma smul_mon (w : FreeMonoid ι) (q r : ℚ) : q • mon w r = mon w (q*r) := by
  rw [mon,MonoidAlgebra.smul_single,smul_eq_mul]
lemma mon_one_one : mon (1 : FreeMonoid ι) 1 = 1 := rfl

lemma indPoly {R : Poly ι → Prop} (f : Poly ι) (hz : R 0)
    (ha : ∀ f g, R f → R g → R (f+g)) (hs : ∀ w q, R (mon w q)) : R f :=
  Finsupp.induction_linear (motive := R) f hz ha hs

lemma indSupport {R : Poly ι → Prop} (f : Poly ι) (hz : R 0)
    (ha : ∀ f g, R f → R g → R (f+g)) (hs : ∀ w, f w ≠ 0 → R (mon w (f w))) : R f := by
  have he : (∑ w ∈ f.support, mon w (f w)) = f := Finsupp.sum_single f
  suffices ∀ s : Finset (FreeMonoid ι), s ⊆ f.support → R (∑ w ∈ s, mon w (f w)) by
    exact he ▸ this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp [hz]
  | @insert a s h ih =>
    intro h'
    rw [sum_insert h]
    exact ha _ _ (hs a (Finsupp.mem_support_iff.mp (h' (mem_insert_self _ _))))
      (ih (fun _ hw => h' (mem_insert_of_mem hw)))

/-! ## Order in word length -/

def Hi (i : ℕ) (f : Poly ι) : Prop := ∀ w, len w < i → f w = 0
variable {i j k N : ℕ} {f g h : Poly ι}
lemma Hi.low (f : Poly ι) : Hi 0 f := fun w hw => by omega
lemma Hi.mono (hf : Hi i f) (h : j ≤ i) : Hi j f := fun w hw => hf w (by omega)
lemma Hi.zero (i : ℕ) : Hi i (0 : Poly ι) := fun _ _ => rfl
lemma Hi.term {w : FreeMonoid ι} (h : i ≤ len w) (q : ℚ) : Hi i (mon w q) := by
  intro v hv
  rw [mon_apply, if_neg (by intro he; subst v; omega)]
lemma Hi.letter (b : ι) : Hi 1 (X b) := Hi.term (w:=FreeMonoid.of b) (by simp) 1
lemma Hi.add (hf : Hi i f) (hg : Hi i g) : Hi i (f+g) := fun w hw => by
  rw [add_app,hf _ hw,hg _ hw,add_zero]
lemma Hi.sub (hf : Hi i f) (hg : Hi i g) : Hi i (f-g) := fun w hw => by
  rw [sub_app,hf _ hw,hg _ hw,sub_zero]
lemma Hi.neg (hf : Hi i f) : Hi i (-f) := fun w hw => by rw [neg_app,hf _ hw,neg_zero]
lemma Hi.scale (hf : Hi i f) (q : ℚ) : Hi i (q • f) := fun w hw => by
  rw [smul_app,hf _ hw,mul_zero]
lemma Hi.sum {α : Type*} {s : Finset α} {a : α → Poly ι} (h : ∀ j ∈ s, Hi i (a j)) :
    Hi i (∑ j ∈ s, a j) := by
  induction s using Finset.induction_on with
  | empty => simp [Hi.zero]
  | @insert j s hj ih =>
    rw [sum_insert hj]
    exact (h _ (mem_insert_self _ _)).add (ih fun z hz => h _ (mem_insert_of_mem hz))
lemma Hi.mul (hf : Hi i f) (hg : Hi j g) : Hi (i+j) (f*g) := by
  refine indSupport (R:=fun a => Hi (i+j) (a*g)) f (by dsimp only; rw [zero_mul]; exact Hi.zero _)
    (fun x y hx hy => by dsimp only; rw [add_mul]; exact hx.add hy) fun w hw => ?_
  refine indSupport (R:=fun a => Hi (i+j) (mon w (f w)*a)) g
    (by dsimp only; rw [mul_zero]; exact Hi.zero _)
    (fun x y hx hy => by dsimp only; rw [mul_add]; exact hx.add hy) fun v hv => ?_
  dsimp only
  rw [mon_mul]
  have h₁ : i ≤ len w := le_of_not_gt fun h => hw (hf w h)
  have h₂ : j ≤ len v := le_of_not_gt fun h => hv (hg v h)
  exact Hi.term (w:=w*v) (by rw [len_mul]; exact Nat.add_le_add h₁ h₂) _
lemma Hi.right (hf : Hi i f) (g : Poly ι) : Hi i (f*g) := hf.mul (Hi.low g) |>.mono (by omega)
lemma Hi.left (hf : Hi i f) (g : Poly ι) : Hi i (g*f) := ((Hi.low g).mul hf).mono (by omega)
lemma Hi.pow (hf : Hi 1 f) (a : ℕ) : Hi a (f^a) := by
  induction a with
  | zero => exact Hi.low _
  | succ a ih => rw [pow_succ]; exact ih.mul hf

/-- Equality in all word lengths below `N`. -/
def EqLow (N : ℕ) (f g : Poly ι) := Hi N (f-g)

namespace EqLow
lemma iff : EqLow N f g ↔ ∀ w, len w < N → f w = g w := by
  change (∀ w, len w < N → f w - g w = 0) ↔ _
  simp only [sub_eq_zero]
@[refl] lemma refl (f : Poly ι) : EqLow N f f := iff.mpr (by simp)
@[symm] lemma symm (h : EqLow N f g) : EqLow N g f :=
  iff.mpr fun w hw => (iff.mp h w hw).symm
@[trans] lemma trans (h₁ : EqLow N f g) (h₂ : EqLow N g h) : EqLow N f h :=
  iff.mpr fun w hw => (iff.mp h₁ w hw).trans (iff.mp h₂ w hw)
lemma mono (h : EqLow i f g) (hj : j ≤ i) : EqLow j f g := Hi.mono h hj
lemma add {f' g' : Poly ι} (h : EqLow N f g) (h' : EqLow N f' g') :
    EqLow N (f+f') (g+g') := by
  unfold EqLow at *
  rw [add_sub_add_comm]; exact h.add h'
lemma sub {f' g' : Poly ι} (h : EqLow N f g) (h' : EqLow N f' g') :
    EqLow N (f-f') (g-g') := by
  unfold EqLow at *
  rw [sub_sub_sub_comm]; exact Hi.sub h h'
lemma mul {f' g' : Poly ι} (h : EqLow N f g) (h' : EqLow N f' g') :
    EqLow N (f*f') (g*g') := by
  unfold EqLow at *
  rw [show f*f'-g*g'=(f-g)*f'+g*(f'-g') by noncomm_ring]
  exact (h.right _).add (h'.left _)
lemma pow (h : EqLow N f g) (j : ℕ) : EqLow N (f^j) (g^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul h
lemma of_hi (hf : Hi N f) (hg : Hi N g) : EqLow N f g := hf.sub hg
end EqLow

/-! ## Substitution of polynomials for letters -/

/-- The algebra homomorphism sending the letter `a` to `σ a`. -/
def subst (σ : ι → Poly κ) : Poly ι →ₐ[ℚ] Poly κ :=
  MonoidAlgebra.lift ℚ (FreeMonoid ι) (Poly κ) (FreeMonoid.lift σ)

lemma subst_mon (σ : ι → Poly κ) (w : FreeMonoid ι) (q : ℚ) :
    subst σ (mon w q) = q • FreeMonoid.lift σ w := by
  rw [subst,mon,MonoidAlgebra.lift_single]
@[simp] lemma subst_X (σ : ι → Poly κ) (a : ι) : subst σ (X a) = σ a := by
  rw [X,subst_mon,one_smul,FreeMonoid.lift_eval_of]

lemma hi_lift {σ : ι → Poly κ} (h : ∀ a, Hi 1 (σ a)) (w : FreeMonoid ι) :
    Hi (len w) (FreeMonoid.lift σ w) := by
  induction w using FreeMonoid.recOn with
  | h0 => exact Hi.low _
  | ih a w ih =>
    rw [map_mul,FreeMonoid.lift_eval_of,len_mul,len_letter]
    exact (h a).mul ih

lemma Hi.subst (hf : Hi N f) {σ : ι → Poly κ} (h : ∀ a, Hi 1 (σ a)) : Hi N (subst σ f) := by
  refine indSupport (R:=fun a => Hi N (Flow.subst σ a)) f (by dsimp only; rw [map_zero]; exact Hi.zero _)
    (fun x y hx hy => by dsimp only; rw [map_add]; exact hx.add hy) fun w hw => ?_
  dsimp only
  rw [subst_mon]
  exact ((hi_lift h w).mono (le_of_not_gt fun hl => hw (hf w hl))).scale _

lemma EqLow.subst (he : EqLow N f g) {σ : ι → Poly κ} (h : ∀ a, Hi 1 (σ a)) :
    EqLow N (subst σ f) (subst σ g) := by
  unfold EqLow at *
  rw [← map_sub]; exact Hi.subst he h

/-! ## Denominators -/

/-- Rational numbers whose denominator is prime to `p`. -/
def Zp (p : ℕ) : Subring ℚ where
  carrier := {q | ∃ (u : ℕ) (z : ℤ), u.Coprime p ∧ q * u = z}
  mul_mem' := by
    rintro a b ⟨u,z,hu,h⟩ ⟨v,y,hv,h'⟩
    exact ⟨u*v,z*y,hu.mul_left hv,by push_cast; rw [← h,← h']; ring⟩
  one_mem' := ⟨1,1,by simp,by simp⟩
  add_mem' := by
    rintro a b ⟨u,z,hu,h⟩ ⟨v,y,hv,h'⟩
    exact ⟨u*v,z*v+y*u,hu.mul_left hv,by push_cast; rw [← h,← h']; ring⟩
  zero_mem' := ⟨1,0,by simp,by simp⟩
  neg_mem' := by
    rintro a ⟨u,z,hu,h⟩
    exact ⟨u,-z,hu,by push_cast; rw [← h]; ring⟩

variable {p : ℕ}
lemma Zp.nat (k : ℕ) : (k:ℚ) ∈ Zp p := natCast_mem _ k
lemma Zp.unit {u : ℕ} (hu : u.Coprime p) (h0 : u ≠ 0) : (u:ℚ)⁻¹ ∈ Zp p :=
  ⟨u,1,hu,by rw [inv_mul_cancel₀ (by exact_mod_cast h0)]; simp⟩
lemma Zp.powp (s : ℕ) : (p:ℚ)^s ∈ Zp p := pow_mem (Zp.nat p) s

/-- After multiplication by the `p`-part of `d`, the reciprocal of `d` is `p`-integral. -/
lemma Zp.recip (hp : p.Prime) {d : ℕ} (hd : d ≠ 0) :
    (p:ℚ)^padicValNat p d * (d:ℚ)⁻¹ ∈ Zp p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdiv : p^padicValNat p d ∣ d := pow_padicValNat_dvd
  let v := d / p^padicValNat p d
  have hv : v.Coprime p := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,Nat.dvd_div_iff_mul_dvd hdiv,← pow_succ]
    exact pow_succ_padicValNat_not_dvd hd
  have heq : (d:ℚ) = v * (p:ℚ)^padicValNat p d := by
    exact_mod_cast (Nat.div_mul_cancel hdiv).symm
  have h0 : v ≠ 0 := by intro h; rw [h] at heq; simp at heq; exact hd heq
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : (p:ℚ)^padicValNat p d * (d:ℚ)⁻¹ = (v:ℚ)⁻¹ := by
    have hv0 : (v:ℚ) ≠ 0 := by exact_mod_cast h0
    have hd0 : (d:ℚ) ≠ 0 := by exact_mod_cast hd
    rw [eq_comm,inv_eq_iff_eq_inv,mul_inv,inv_inv,eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hp0),mul_comm,heq]
  rw [this]
  exact Zp.unit hv h0

/-- Coefficients with denominator `p^s` are allowed on words of length at least `(p-1)s+i`. -/
def Adm (p i : ℕ) (f : Poly ι) : Prop :=
  ∀ w, f w = 0 ∨ ∃ s, (p-1)*s+i ≤ len w ∧ (p:ℚ)^s * f w ∈ Zp p

namespace Adm
lemma zero : Adm p i (0 : Poly ι) := fun _ => Or.inl rfl
lemma mono (hf : Adm p i f) (h : j ≤ i) : Adm p j f := fun w =>
  (hf w).imp_right fun ⟨s,h1,h2⟩ => ⟨s,by omega,h2⟩
lemma high (hf : Adm p i f) : Hi i f := fun w hw =>
  (hf w).resolve_right fun ⟨s,h1,_⟩ => by omega
lemma neg (hf : Adm p i f) : Adm p i (-f) := fun w =>
  (hf w).imp (fun h => by rw [neg_app,h,neg_zero]) fun ⟨s,h1,h2⟩ =>
    ⟨s,h1,by rw [neg_app,mul_neg]; exact neg_mem h2⟩
lemma up {q : ℚ} {s t : ℕ} (h : s ≤ t) (hq : (p:ℚ)^s*q ∈ Zp p) : (p:ℚ)^t*q ∈ Zp p := by
  rw [← Nat.sub_add_cancel h,pow_add,mul_assoc]
  exact mul_mem (Zp.powp _) hq
lemma add (hf : Adm p i f) (hg : Adm p i g) : Adm p i (f+g) := by
  intro w
  rcases hf w with h|⟨s,h1,h2⟩
  · rcases hg w with h'|⟨t,h1',h2'⟩
    · left; rw [add_app,h,h',add_zero]
    · right; exact ⟨t,h1',by rw [add_app,h,zero_add]; exact h2'⟩
  rcases hg w with h'|⟨t,h1',h2'⟩
  · right; exact ⟨s,h1,by rw [add_app,h',add_zero]; exact h2⟩
  right
  refine ⟨max s t,?_,?_⟩
  · rcases max_choice s t with h|h <;> rw [h] <;> assumption
  · rw [add_app,mul_add]
    exact add_mem (up (le_max_left _ _) h2) (up (le_max_right _ _) h2')
lemma sub (hf : Adm p i f) (hg : Adm p i g) : Adm p i (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg
lemma sum {α : Type*} {s : Finset α} {a : α → Poly ι} (h : ∀ j ∈ s, Adm p i (a j)) :
    Adm p i (∑ j ∈ s, a j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert j s hj ih =>
    rw [sum_insert hj]
    exact (h _ (mem_insert_self _ _)).add (ih fun z hz => h _ (mem_insert_of_mem hz))
lemma term {w : FreeMonoid ι} {q : ℚ} {s : ℕ} (h : (p-1)*s+i ≤ len w) (hq : (p:ℚ)^s*q ∈ Zp p) :
    Adm p i (mon w q) := by
  intro v
  rw [mon_apply]
  split
  · rename_i he; subst v; exact Or.inr ⟨s,h,hq⟩
  · exact Or.inl rfl
lemma one : Adm p 0 (1 : Poly ι) := by
  rw [← mon_one_one]; exact term (s:=0) (by simp) (by simp [one_mem])
lemma X (a : ι) : Adm p 1 (X a) := term (s:=0) (by simp) (by simp [one_mem])
lemma scale (hf : Adm p i f) {q : ℚ} {t : ℕ} (hq : (p:ℚ)^t*q ∈ Zp p) (h : (p-1)*t+j ≤ i) :
    Adm p j (q • f) := fun w =>
  (hf w).imp (fun h => by rw [smul_app,h,mul_zero]) fun ⟨s,h1,h2⟩ =>
    ⟨s+t,by rw [Nat.mul_add]; omega,by
      rw [smul_app,pow_add,show (p:ℚ)^s*p^t*(q*f w) = (p^t*q)*(p^s*f w) by ring]
      exact mul_mem hq h2⟩
lemma mul (hf : Adm p i f) (hg : Adm p j g) : Adm p (i+j) (f*g) := by
  refine indSupport (R:=fun a => Adm p (i+j) (a*g)) f (by dsimp only; rw [zero_mul]; exact zero)
    (fun x y hx hy => by dsimp only; rw [add_mul]; exact hx.add hy) fun w hw => ?_
  refine indSupport (R:=fun a => Adm p (i+j) (mon w (f w)*a)) g
    (by dsimp only; rw [mul_zero]; exact zero)
    (fun x y hx hy => by dsimp only; rw [mul_add]; exact hx.add hy) fun v hv => ?_
  dsimp only
  obtain ⟨s,h1,h2⟩ := (hf w).resolve_left hw
  obtain ⟨t,h3,h4⟩ := (hg v).resolve_left hv
  rw [mon_mul]
  exact term (s:=s+t) (by rw [len_mul,Nat.mul_add]; omega)
    (by rw [pow_add,show (p:ℚ)^s*p^t*(f w*g v) = (p^s*f w)*(p^t*g v) by ring]; exact mul_mem h2 h4)
lemma pow (hf : Adm p i f) (k : ℕ) : Adm p (i*k) (f^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one
  | succ k ih => rw [pow_succ]; exact ih.mul hf
end Adm

end
end Flow
