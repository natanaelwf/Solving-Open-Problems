import Flow21123.Series
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.Module.ZMod

/-!
# The series need `2m ≤ p-1`

For `2m ≥ p+1` there is a finite pre-Lie ring satisfying the two length conditions in which the
term of degree `p` of the orbit series has no well-defined value: wherever a division by `p` is
possible, its result depends on the choice of the root.
-/

namespace Flow.Domain
noncomputable section
open Finset
variable (p k : ℕ)

/-- Coefficients. -/
abbrev R := ZMod (p^2)

/-- Shift of a vector of length `k+2`. -/
def shift : (Fin (k+2) → R p) →+ (Fin (k+2) → R p) where
  toFun f i := if i.1 = 0 then 0 else f ⟨i.1-1,by omega⟩
  map_zero' := by funext i; simp
  map_add' f g := by
    funext i
    change (if i.1 = 0 then (0:R p) else f _ + g _) = (if i.1 = 0 then 0 else f _) + if i.1 = 0 then 0 else g _
    split_ifs <;> simp

/-- The vectors whose coordinates, except the last one, are killed by `p`. -/
def K : AddSubgroup (Fin (k+2) → R p) where
  carrier := {f | ∀ i, i.1 < k+1 → (p:R p) * f i = 0}
  zero_mem' := fun _ _ => mul_zero _
  add_mem' := fun ha hb i h => by rw [Pi.add_apply,mul_add,ha i h,hb i h,add_zero]
  neg_mem' := fun ha i h => by rw [Pi.neg_apply,mul_neg,ha i h,neg_zero]

variable {p k}
/-- The additive group of the example. -/
abbrev A (p k : ℕ) := R p × K p k

/-- `r · D(f)`. -/
def act (r : R p) (f : K p k) : K p k := ⟨r • shift p k f.1,fun i hi => by
  rw [Pi.smul_apply,smul_eq_mul]
  change (p:R p) * (r * if i.1 = 0 then 0 else f.1 ⟨i.1-1,_⟩) = 0
  split
  · simp
  · rw [mul_left_comm,f.2 _ (by simp; omega),mul_zero]⟩
lemma act_apply (r : R p) (f : K p k) (i : Fin (k+2)) :
    (act r f).1 i = r * if i.1 = 0 then 0 else f.1 ⟨i.1-1,by omega⟩ := rfl

/-- The product `(r,f)(s,g) = (0, r · D(g))`. -/
def P (p k : ℕ) : Product (A p k) := ofProduct (fun a b => (0,act a.1 b.2))
  (fun a b c => Prod.ext (by simp) (Subtype.ext (by
    funext i; change (act (a.1+b.1) c.2).1 i = (act a.1 c.2).1 i + (act b.1 c.2).1 i
    simp only [act_apply]; ring)))
  (fun a b c => Prod.ext (by simp) (Subtype.ext (by
    funext i; change (act a.1 (b.2+c.2)).1 i = (act a.1 b.2).1 i + (act a.1 c.2).1 i
    simp only [act_apply]; split
    · simp
    · exact mul_add _ _ _)))
  (fun a b c => Prod.ext (by simp) (Subtype.ext (by
    funext i
    change (act 0 c.2).1 i - (act a.1 (act b.1 c.2)).1 i = (act 0 c.2).1 i - (act b.1 (act a.1 c.2)).1 i
    simp only [act_apply]; split
    · simp
    · simp only [mul_ite,mul_zero]; split
      · rfl
      · ring)))
lemma P_apply (a b : A p k) : (P p k).L a b = (0,act a.1 b.2) := rfl

/-- The coordinates of a word. -/
lemma word_apply (w : List (A p k)) (hw : w ≠ []) (x : A p k) : (word (P p k).L w x).1 = 0 ∧
    ∃ r : R p, ∀ i : Fin (k+2), (word (P p k).L w x).2.1 i =
      if h : i.1 < w.length then 0 else r * x.2.1 ⟨i.1-w.length,by omega⟩ := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a w ih =>
    rw [word_cons,Module.End.mul_apply,P_apply]
    refine ⟨rfl,?_⟩
    rcases eq_or_ne w [] with rfl|hw'
    · refine ⟨a.1,fun i => ?_⟩
      rw [act_apply]
      by_cases h : i.1 = 0 <;> simp [h]
    · obtain ⟨-,r,hr⟩ := ih hw'
      refine ⟨a.1*r,fun i => ?_⟩
      rw [act_apply]
      change _ = if h : i.1 < w.length+1 then 0 else a.1*r * x.2.1 ⟨i.1-(w.length+1),by omega⟩
      by_cases h : i.1 = 0
      · simp [h]
      · rw [if_neg h,hr]
        by_cases h' : i.1 < w.length + 1
        · rw [dif_pos h',dif_pos (by simp; omega),mul_zero]
        · rw [dif_neg h',dif_neg (by simp; omega),mul_assoc]
          exact congrArg (fun j => a.1 * (r * x.2.1 j)) (Fin.ext (by simp; omega))

lemma divide [NeZero p] {r : R p} (h : (p:R p) * r = 0) : ∃ s : R p, r = p * s := by
  have h1 : ((p * r.val : ℕ) : R p) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; exact h
  obtain ⟨s,hs⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h1
  have hs : r.val = p * s := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne p))
    (by rw [hs]; ring)
  exact ⟨s,by rw [← ZMod.natCast_zmod_val r,hs]; push_cast; rfl⟩
lemma p_ne (hp : p.Prime) : (p:R p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd hp.pos h
  nlinarith [hp.two_le]
lemma p_sq (p : ℕ) : (p:R p) * p = 0 := by
  rw [← Nat.cast_mul,← pow_two]; exact ZMod.natCast_self _
lemma one_ne (hp : p.Prime) (s : R p) : (1:R p) ≠ p * s := by
  intro h
  exact p_ne hp (by rw [← mul_one (p:R p),h,← mul_assoc,p_sq,zero_mul])

lemma exp2 (x : A p k) : p^2 • x = 0 := by
  have h (r : R p) : p^2 • r = 0 := by
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  exact Prod.ext (h _) (Subtype.ext (funext fun i => h _))

lemma bounds [NeZero p] : Bounds p (k+2) (P p k).L := by
  rw [bounds_iff (by omega)]
  constructor
  · intro w x hw
    have hl : w.length = k+1 := by omega
    obtain ⟨h1,r,h2⟩ := word_apply w (by rintro rfl; simp at hl) x
    obtain ⟨s,hs⟩ := divide (x.2.2 ⟨0,by omega⟩ (by simp))
    refine ⟨(0,⟨fun i => if i.1 < k+1 then 0 else r*s,fun i hi => by simp [hi]⟩),?_⟩
    refine Prod.ext (by rw [h1]; simp) (Subtype.ext (funext fun i => ?_))
    rw [h2]
    change p • (if i.1 < k+1 then (0:R p) else r*s) = _
    by_cases hi : i.1 < k+1
    · simp [hi,hl]
    · have : (⟨i.1-w.length,by omega⟩ : Fin (k+2)) = ⟨0,by omega⟩ := by ext; simp; omega
      rw [dif_neg (by omega),if_neg hi,this,hs,nsmul_eq_mul]; ring
  · intro w x hw _
    obtain ⟨h1,r,h2⟩ := word_apply w (by rintro rfl; simp at hw) x
    refine Prod.ext h1 (Subtype.ext (funext fun i => ?_))
    rw [h2,dif_pos (by omega)]; rfl

/-- The first basis vector, multiplied by `p`. -/
def t (p k : ℕ) : K p k := ⟨fun i => if i.1 = 0 then (p:R p) else 0,fun i _ => by
  change (p:R p) * (if i.1 = 0 then _ else 0) = 0
  split
  · exact p_sq p
  · exact mul_zero _⟩
/-- The element whose orbit series is studied. -/
def x (p k : ℕ) : A p k := (1,t p k)

lemma pow_x (j : ℕ) (r : R p) (h : j = 0 → r = 0) :
    ((P p k).L (x p k) ^ j) (r,t p k) =
      (0,⟨fun i => if i.1 = j then (p:R p) else 0,fun i _ => by
        change (p:R p) * (if i.1 = j then _ else 0) = 0
        split
        · exact p_sq p
        · exact mul_zero _⟩) := by
  induction j with
  | zero => rw [h rfl]; rfl
  | succ j ih =>
    cases j with
    | zero =>
      rw [zero_add,pow_one,P_apply]
      refine Prod.ext rfl (Subtype.ext (funext fun i => ?_))
      change (act (1:R p) (t p k)).1 i = _
      rw [act_apply,one_mul]
      change (if i.1 = 0 then (0:R p) else if i.1-1 = 0 then (p:R p) else 0) = if i.1 = 1 then (p:R p) else 0
      split_ifs <;> first | rfl | omega
    | succ j =>
      rw [pow_succ' ((P p k).L (x p k)),Module.End.mul_apply,ih (by simp),P_apply]
      refine Prod.ext rfl (Subtype.ext (funext fun i => ?_))
      rw [act_apply]
      change (1:R p) * (if i.1 = 0 then (0:R p) else if i.1-1 = j+1 then (p:R p) else 0) =
        if i.1 = j+1+1 then (p:R p) else 0
      rw [one_mul]
      split_ifs <;> first | rfl | omega

/-- **No division is well defined.** In degree `p`, for every position of the division and every
root there is a second root with a different value. -/
theorem ambiguous (hp : p.Prime) (h2 : p+1 ≤ 2*(k+2)) (i : ℕ) (hi : i ≤ p-1) (y : A p k)
    (hy : p • y = ((P p k).L (x p k) ^ i) (x p k)) :
    ∃ y', p • y' = ((P p k).L (x p k) ^ i) (x p k) ∧
      ((P p k).L (x p k) ^ (p-1-i)) y' ≠ ((P p k).L (x p k) ^ (p-1-i)) y := by
  have hi' : k+1 ≤ i := by
    by_contra hlt
    rcases Nat.eq_zero_or_pos i with rfl|h0
    · have := congrArg Prod.fst hy
      change p • y.1 = 1 at this
      rw [nsmul_eq_mul] at this
      exact one_ne hp _ this.symm
    · rw [show x p k = (1,t p k) from rfl] at hy
      have h3 := pow_x (p:=p) (k:=k) i 1 (by omega)
      rw [show x p k = (1,t p k) from rfl] at h3
      rw [h3] at hy
      have h4 := congrArg (fun z : A p k => z.2.1 ⟨i,by omega⟩) hy
      change p • y.2.1 ⟨i,_⟩ = if i = i then (p:R p) else 0 at h4
      rw [if_pos rfl,nsmul_eq_mul,y.2.2 _ (by simpa using by omega)] at h4
      exact p_ne hp h4.symm
  refine ⟨y+(0,t p k),?_,?_⟩
  · rw [smul_add,hy,add_eq_left]
    refine Prod.ext (smul_zero _) (Subtype.ext (funext fun j => ?_))
    change p • (if j.1 = 0 then (p:R p) else 0) = 0
    split
    · rw [nsmul_eq_mul]; exact p_sq p
    · exact smul_zero _
  · rw [map_add,Ne,add_eq_left,pow_x _ 0 (fun _ => rfl)]
    intro h
    have h4 := congrArg (fun z : A p k => z.2.1 ⟨p-1-i,by omega⟩) h
    change (if p-1-i = p-1-i then (p:R p) else 0) = 0 at h4
    rw [if_pos rfl] at h4
    exact p_ne hp h4

/-- The degree `p` part of the series has no admissible term. -/
theorem no_term (hp : p.Prime) (h2 : p+1 ≤ 2*(k+2)) (z : A p k) :
    ¬ Allowed (P p k) p (k+2) (val p) (x p k) (x p k) p z := by
  haveI : Fact p.Prime := ⟨hp⟩
  rintro ⟨i,y,h3,h4,-⟩
  have hv : val p p = 1 := by
    rw [val,← Nat.mul_factorial_pred hp.ne_zero,padicValNat.mul hp.ne_zero (Nat.factorial_ne_zero _),
      padicValNat_self,padicValNat.eq_zero_of_not_dvd]
    rw [hp.dvd_factorial]; have := hp.pos; omega
  rw [hv,pow_one] at h4
  rw [hv] at h3
  -- a root exists only after `k+1` multiplications
  by_cases hi' : k+1 ≤ i
  · omega
  · rcases Nat.eq_zero_or_pos i with rfl|h0
    · have := congrArg Prod.fst h4
      change p • y.1 = 1 at this
      rw [nsmul_eq_mul] at this
      exact one_ne hp _ this.symm
    · have h5 := pow_x (p:=p) (k:=k) i 1 (by omega)
      rw [show ((1:R p),t p k) = x p k from rfl] at h5
      rw [h5] at h4
      have h6 := congrArg (fun z : A p k => z.2.1 ⟨i,by omega⟩) h4
      change p • y.2.1 ⟨i,_⟩ = if i = i then (p:R p) else 0 at h6
      rw [if_pos rfl,nsmul_eq_mul,y.2.2 _ (by simpa using by omega)] at h6
      exact p_ne hp h6.symm

end
end Flow.Domain
