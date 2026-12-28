import Std

/-!
Positive primitive vectors are in bijection with finite binary words.
We will use both the column sums and the row sums of the associated
unimodular matrices. Transposition reverses a word and exchanges the letters.
-/
namespace D17
abbrev Vec := Nat × Nat
abbrev Word := List Bool

def Pos (p : Vec) : Prop := 0 < p.1 ∧ 0 < p.2
def Prim (p : Vec) : Prop := Pos p ∧ p.1.gcd p.2 = 1

def addTo : Bool → Vec → Vec
  | false, p => (p.1, p.1 + p.2)
  | true,  p => (p.1 + p.2, p.2)

def transform : Word → Vec → Vec
  | [], p => p
  | b :: w, p => addTo b (transform w p)

def vec (w : Word) : Vec := transform w (1,1)
def dual (w : Word) : Word := (w.map Bool.not).reverse
def row (w : Word) : Vec := vec (dual w)
def lower (w : Word) : Vec := transform w (0,1)

@[simp] theorem vec_nil : vec [] = (1,1) := rfl
@[simp] theorem vec_cons (b : Bool) (w : Word) : vec (b::w) = addTo b (vec w) := rfl
@[simp] theorem lower_cons (b : Bool) (w : Word) : lower (b::w) = addTo b (lower w) := rfl

theorem primitive (w : Word) : Prim (vec w) := by
  induction w with
  | nil => exact ⟨⟨by decide, by decide⟩, by decide⟩
  | cons b w ih =>
    obtain ⟨⟨ha,hb⟩,hg⟩ := ih
    cases b
    · exact ⟨⟨ha,Nat.add_pos_left ha _⟩, (Nat.gcd_self_add_right _ _).trans hg⟩
    · exact ⟨⟨Nat.add_pos_right _ hb,hb⟩, (Nat.gcd_add_self_left _ _).trans hg⟩

theorem vec_inj {w v : Word} (h : vec w = vec v) : w = v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      have hp := (primitive v).1
      cases b <;> simp only [Pos, vec_nil, vec_cons, addTo, Prod.mk.injEq] at * <;> omega
  | cons b w ih =>
    have hp := (primitive w).1
    cases v with
    | nil =>
      cases b <;> simp only [Pos, vec_nil, vec_cons, addTo, Prod.mk.injEq] at h hp <;> omega
    | cons c v =>
      have hq := (primitive v).1
      cases b <;> cases c <;> simp only [Pos, vec_cons, addTo, Prod.mk.injEq] at h hp hq
      · exact congrArg (List.cons false) (ih (Prod.ext (by omega) (by omega)))
      · omega
      · omega
      · exact congrArg (List.cons true) (ih (Prod.ext (by omega) (by omega)))

theorem vec_surjAux (a b : Nat) (h : Prim (a,b)) : ∃ w : Word, vec w = (a,b) := by
  obtain ⟨⟨ha,hb⟩,hg⟩ := h
  change a.gcd b = 1 at hg
  change 0 < a at ha
  change 0 < b at hb
  by_cases he : a = b
  · subst b
    rw [Nat.gcd_self] at hg
    subst a
    exact ⟨[], rfl⟩
  by_cases hl : a < b
  · have ht : a.gcd (b-a) = 1 := by
      rw [← Nat.gcd_self_add_right, Nat.add_sub_of_le (Nat.le_of_lt hl), hg]
    obtain ⟨w,hw⟩ := vec_surjAux a (b-a) ⟨⟨ha,Nat.sub_pos_of_lt hl⟩,ht⟩
    exact ⟨false::w, by rw [vec_cons, hw]; exact Prod.ext rfl (Nat.add_sub_of_le (Nat.le_of_lt hl))⟩
  · have hl' : b < a := by omega
    have ht : (a-b).gcd b = 1 := by
      rw [← Nat.gcd_add_self_left, Nat.sub_add_cancel (Nat.le_of_lt hl'), hg]
    obtain ⟨w,hw⟩ := vec_surjAux (a-b) b ⟨⟨Nat.sub_pos_of_lt hl',hb⟩,ht⟩
    exact ⟨true::w, by rw [vec_cons, hw]; exact Prod.ext (Nat.sub_add_cancel (Nat.le_of_lt hl')) rfl⟩
termination_by a + b
decreasing_by all_goals omega

theorem vec_surj (p : Vec) (h : Prim p) : ∃ w : Word, vec w = p := vec_surjAux p.1 p.2 h

theorem transform_append (w v : Word) (p : Vec) :
    transform (w ++ v) p = transform w (transform v p) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append, transform, ih]

@[simp] theorem dual_dual (w : Word) : dual (dual w) = w := by
  simp [dual, Function.comp_def]

theorem row_prim (w : Word) : Prim (row w) := primitive _
theorem row_inj {w v : Word} (h : row w = row v) : w = v := by
  simpa only [dual_dual] using congrArg dual (vec_inj h : dual w = dual v)

theorem row_surj (p : Vec) (h : Prim p) : ∃ w : Word, row w = p := by
  obtain ⟨w,rfl⟩ := vec_surj p h
  exact ⟨dual w, by rw [row,dual_dual]⟩

theorem lower_le (w : Word) :
    (lower w).1 ≤ (vec w).1 ∧ (lower w).2 ≤ (vec w).2 := by
  induction w with
  | nil => exact ⟨by decide,by decide⟩
  | cons b w ih =>
    cases b <;> simp only [lower_cons,vec_cons,addTo] <;> constructor <;> omega

end D17
