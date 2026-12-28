import Mathlib.Data.Finite.Prod
import Dujella.Nodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Interval

/-!
The forest of oriented pairs. Unlike a reduction of positive definite forms,
this also handles positive nonsquare discriminants and the split case.
-/

namespace D17.Node
variable {p q : Node} {n k : ℤ}

theorem good.step_good (hp : p.good n) (b : Bool) : (p.step b).good n := by
  obtain ⟨ha,hb,hr,he⟩ := hp
  cases b <;> simp only [good,step,top] <;>
    refine ⟨by omega,by omega,by omega,?_⟩ <;> nlinarith

theorem good.walk_good (hp : p.good n) (w : Word) : (p.walk w).good n := by
  induction w with
  | nil => exact hp
  | cons b w ih => exact ih.step_good b

theorem good.flip_good (hp : p.good n) : p.flip.good n :=
  ⟨hp.2.1,hp.1,hp.2.2.1,by simpa only [flip,mul_comm p.b p.a] using hp.2.2.2⟩

theorem root.flip_root (hp : p.root n) : p.flip.root n := by
  refine ⟨hp.1.flip_good,?_⟩
  have := hp.2
  simp only [flip,base] at *
  omega

theorem origin (p : Node) (h : p.good n) :
    ∃ q : Node, q.root n ∧ ∃ w : Word, q.walk w = p := by
  by_cases hb : p.base
  · exact ⟨p,⟨h,hb⟩,[],rfl⟩
  obtain ⟨ha,hb',hr,he⟩ := h
  unfold base at hb
  by_cases hs : p.a ≤ p.r
  · let z : Node := ⟨p.a,p.a+p.b-2*p.r,p.r-p.a⟩
    have hz : z.good n := ⟨ha,by dsimp [z]; omega,by dsimp [z]; omega,
      by dsimp [z]; nlinarith⟩
    obtain ⟨q,hq,w,hw⟩ := origin z hz
    refine ⟨q,hq,false::w,?_⟩
    rw [walk_cons,hw]
    cases p
    simp only [z, step, top, Node.mk.injEq,true_and,and_true]
    omega
  · let z : Node := ⟨p.a+p.b-2*p.r,p.b,p.r-p.b⟩
    have hz : z.good n := ⟨by dsimp [z]; omega,hb',by dsimp [z]; omega,
      by dsimp [z]; nlinarith⟩
    obtain ⟨q,hq,w,hw⟩ := origin z hz
    refine ⟨q,hq,true::w,?_⟩
    rw [walk_cons,hw]
    cases p
    simp only [z, step, top, Node.mk.injEq,true_and,and_true]
    omega
termination_by p.r.toNat
decreasing_by all_goals unfold base at hb; omega

theorem unique_origin (hp : p.root n) (hq : q.root n) {w v : Word}
    (he : p.walk w = q.walk v) : p = q ∧ w = v :=
  walk_inj (fun hz b => hz.step_good b) hp hq he

/-- The only possibly infinite source of roots is the equality case. -/
def core (n : ℤ) := {p : Node | p.root n ∧ p.a + p.b ≠ 2*p.r}

theorem core_finite (n : ℤ) : (core n).Finite := by
  let B := 4*|n| + 2
  have hf := Set.finite_Icc (0 : ℤ) B
  apply ((hf.prod (hf.prod hf)).image fun t => Node.mk t.1 t.2.1 t.2.2).subset
  rintro p ⟨⟨⟨ha,hb,hr,he⟩,hbse⟩,hne⟩
  have h : p.a + p.b ≤ B ∧ p.r ≤ B := by
    dsimp [B]
    rcases hbse with hl|⟨hl,hm⟩
    · have h1 : 0 ≤ (2*p.r - (p.a+p.b)) * (2*p.r + (p.a+p.b)) -
          (2*p.r + (p.a+p.b)) := by
        nlinarith only [mul_nonneg (show 0 ≤ 2*p.r - (p.a+p.b) - 1 by omega)
          (show 0 ≤ 2*p.r + (p.a+p.b) by omega)]
      have h2 := sq_nonneg (p.a-p.b)
      constructor <;> nlinarith [le_abs_self n, abs_nonneg n]
    · have h1 := mul_le_mul (show p.r ≤ p.a-1 by omega) (show p.r ≤ p.b-1 by omega)
        hr (show 0 ≤ p.a-1 by omega)
      constructor <;> nlinarith [neg_le_abs n, abs_nonneg n]
  refine ⟨(p.a,p.b,p.r),?_,rfl⟩
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

theorem root.square (h : p.root n) (he : p.a+p.b = 2*p.r) :
    ∃ t : ℤ, t^2 = n := by
  refine ⟨p.r-p.a,?_⟩
  nlinarith [h.1.2.2.2,congrArg (p.a * ·) he]

theorem ns_core (hn : ∀ t : ℤ, t^2 ≠ n) (h : p.root n) : p ∈ core n := by
  refine ⟨h,fun he => ?_⟩
  obtain ⟨t,ht⟩ := h.square he
  exact hn t ht

/-- Value of the binary quadratic form attached to the root. -/
def form (p : Node) (v : Vec) : ℤ :=
  p.a*v.1^2 + 2*p.r*v.1*v.2 + p.b*v.2^2

theorem step_form (p : Node) (b : Bool) (v : Vec) :
    (p.step b).form v = p.form (addTo (!b) v) := by
  cases b <;> simp only [step,form,addTo,Bool.not_false,Bool.not_true,top] <;>
    push_cast <;> ring

theorem walk_form (p : Node) (w : Word) (v : Vec) :
    (p.walk w).form v = p.form (transform (dual w) v) := by
  induction w generalizing v with
  | nil => rfl
  | cons b w ih =>
    rw [walk_cons,step_form,ih]
    simp only [dual,List.map_cons,List.reverse_cons,transform_append,transform]

theorem walk_top (p : Node) (w : Word) :
    (p.walk w).top = p.form (row w) := by
  rw [row,vec,← walk_form]
  simp [form,top]
  ring

def source (k t : ℤ) : Node := ⟨t,t+2*k,t+k⟩

theorem source_root (hk : 0 < k) {t : ℤ} (ht : 0 < t) : (source k t).root (k^2) := by
  simp only [source,root,good,base]
  exact ⟨⟨ht,by omega,by omega,by ring⟩,Or.inl (by omega)⟩

theorem root_cases (_hk : 0 < k) (h : p.root (k^2)) :
    p ∈ core (k^2) ∨ ∃ t : ℕ, 0 < t ∧ (p = source k t ∨ p = (source k t).flip) := by
  by_cases he : p.a+p.b = 2*p.r
  · right
    have h1 : (p.r-p.a)^2 = k^2 := by nlinarith [h.1.2.2.2,congrArg (p.a * ·) he]
    have ha := h.1.ab
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h1 with hh|hh
    · refine ⟨p.a.toNat, by omega, Or.inl ?_⟩
      cases p
      simp only [source,Node.mk.injEq] at *
      omega
    · refine ⟨p.b.toNat, by omega, Or.inr ?_⟩
      cases p
      simp only [source,flip,Node.mk.injEq] at *
      omega
  exact Or.inl ⟨h,he⟩

end D17.Node
