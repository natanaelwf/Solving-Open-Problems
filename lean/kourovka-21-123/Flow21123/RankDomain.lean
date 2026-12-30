import Flow21123.Main

/-!
# The precise domain of the prescribed cuts in rank r
This concerns existence of all terms for m = r+1. It gives an upper
bound, not an assertion that every alternative formula must fail.
-/
namespace Flow
noncomputable section
variable {p r n : ℕ} {A : Type*} [AddCommGroup A]

namespace Shift
abbrev V (p k : ℕ) := Fin (k+1) → ZMod p
variable {k : ℕ}

def act (a b : V p k) (i : Fin (k+1)) : ZMod p :=
  a 0 * if i.val = 0 then 0 else b ⟨i.val-1,by omega⟩

def P (p k : ℕ) : Product (V p k) := ofProduct act
  (by intro a b c; funext i; simp only [act,Pi.add_apply,add_mul])
  (by
    intro a b c; funext i
    simp only [act,Pi.add_apply]
    split <;> simp [mul_add])
  (by
    intro a b c; funext i
    simp only [act,Pi.sub_apply,Fin.val_zero,if_true,mul_zero,zero_mul]
    split
    · simp
    · simp only [mul_left_comm (b 0) (a 0)])

lemma kills (w : List (V p k)) (x : V p k) (i : Fin (k+1)) (hi : i.val < w.length) :
    word (P p k).L w x i = 0 := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    rw [word_cons,Module.End.mul_apply]
    change act a _ i = _
    rw [act]
    rw [List.length_cons] at hi
    split
    · exact mul_zero _
    · rw [ih _ (by simp; omega),mul_zero]

lemma nil (p k : ℕ) : LeftNil (P p k).L :=
  ⟨k+1,fun w x hw => funext fun i => kills w x i (by omega)⟩

def a (p k : ℕ) : V p k := fun _ => 1

lemma at_diag (i : ℕ) (hi : i < k+1) :
    ((P p k).L (a p k) ^ i) (a p k) ⟨i,hi⟩ = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply]
    change act (a p k) _ _ = _
    rw [act,if_neg (by simp)]
    change (1:ZMod p) * _ = _
    rw [one_mul]
    exact ih (by omega)

lemma killed (x : V p k) : p • x = 0 := by
  funext i
  simp [nsmul_eq_mul]

lemma no_term (hp : p.Prime) (h : p ≤ 2*(k+1)+1) (z : V p k) :
    ¬ Allowed (P p k) p (k+2) (val p) (a p k) (a p k) p z := by
  haveI : Fact p.Prime := ⟨hp⟩
  rintro ⟨i,y,h3,h4,-⟩
  have hv : val p p = 1 := by
    rw [val,← Nat.mul_factorial_pred hp.ne_zero,padicValNat.mul hp.ne_zero (Nat.factorial_ne_zero _),
      padicValNat_self,padicValNat.eq_zero_of_not_dvd]
    rw [hp.dvd_factorial]; have := hp.pos; omega
  rw [hv,pow_one,killed] at h4
  rw [hv] at h3
  have e := at_diag (p:=p) (k:=k) i (by omega)
  rw [← h4,Pi.zero_apply] at e
  exact zero_ne_one e

lemma card (hp : p.Prime) (k : ℕ) : Nat.card (V p k) = p^(k+1) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  simp [V,Nat.card_eq_fintype_card,ZMod.card]

lemma torsion (hp : p.Prime) (k : ℕ) : Nat.card {x : V p k // p • x = 0} = p^(k+1) := by
  let e : {x : V p k // p • x = 0} ≃ V p k := ⟨Subtype.val,fun x => ⟨x,killed x⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Nat.card_congr e).trans (card hp k)
end Shift

def RankTerms (p r : ℕ) := ∀ (A : Type) [AddCommGroup A] (n : ℕ), Nat.card A = p^n →
  Nat.card {x : A // p • x = 0} = p^r → ∀ P : Product A, LeftNil P.L →
    ∃ W V, Flexible P p (r+1) (val p) (val p) W V

theorem rank_domain (hp : p.Prime) (h2 : 2 < p) : RankTerms p r ↔ 2*r+3 ≤ p := by
  constructor
  · intro h
    by_contra! hf
    obtain ⟨k,rfl⟩ : ∃ k, r = k+1 := ⟨r-1,by omega⟩
    obtain ⟨W,V,B,C,hB,-⟩ := h _ _ (Shift.card hp k) (Shift.torsion hp k) _ (Shift.nil p k)
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two h2.ne'
    exact Shift.no_term hp (by omega) _ (hB _ p hp.pos)
  · intro h A _ n hn hr P hl
    let D : Defined P p (r+1) n :=
      ⟨⟨hp,Nat.succ_pos _,by omega,exponent hn hp.pos⟩,bounds_of_nil hp hn hr hl⟩
    exact ⟨D.W,D.V,D.canonical.mpr ⟨rfl,rfl⟩⟩

theorem rank_hom (hp : p.Prime) (h2 : 2 < p) (hA : Nat.card A = p^n)
    (hr : Nat.card {x : A // p • x = 0} = p^r) (h3 : 3*r+1 ≤ p)
    (P Q : {P : Product A // LeftNil P.L}) (f : A →+ A) :
    let e := rankCorrespondence hp h2 hA hr h3
    (∀ a b, f (P.1.L a b) = Q.1.L (f a) (f b)) ↔
      ∀ a b, f ((e P).1 a b) = (e Q).1 (f a) (f b) := by
  haveI : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact pow_ne_zero _ hp.ne_zero)
  let D (R : {P : Product A // LeftNil P.L}) : Setup R.1 p (r+1) (n+1) :=
    ⟨⟨rank_base hp h2 hA h3,bounds_of_nil hp hA hr R.2⟩,rank_capacity hp hA hr h3⟩
  exact hom_iff (D P) (D Q) f

end
end Flow
