import Dujella.Words

namespace D17
/-- The oriented pair and the chosen nonnegative square root. -/
structure Node where
  a : Int
  b : Int
  r : Int
  deriving DecidableEq, Repr

namespace Node
variable (p : Node)
def top := p.a + p.b + 2*p.r
def vol := 4*p.r*(p.a+p.r)*(p.b+p.r)
def flip : Node := ⟨p.b,p.a,p.r⟩
def good (n : Int) := 0 < p.a ∧ 0 < p.b ∧ 0 ≤ p.r ∧ p.r^2 = p.a*p.b+n
def base := p.a + p.b ≤ 2*p.r ∨ (p.r < p.a ∧ p.r < p.b)
def root (n : Int) := p.good n ∧ p.base
def step : Bool → Node
  | false => ⟨p.a,p.top,p.a+p.r⟩
  | true  => ⟨p.top,p.b,p.b+p.r⟩
def walk (p : Node) : Word → Node
  | [] => p
  | b :: w => (p.walk w).step b

@[simp] theorem walk_nil : p.walk [] = p := rfl
@[simp] theorem walk_cons (b : Bool) (w : Word) :
    p.walk (b :: w) = (p.walk w).step b := rfl
@[simp] theorem flip_flip : p.flip.flip = p := rfl
theorem flip_walk (w : Word) : (p.walk w).flip = p.flip.walk (w.map Bool.not) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [walk_cons, List.map_cons, ← ih]
    cases b <;> simp [step,flip,top] <;> omega

variable {p} {q : Node} {n : Int}
theorem good.ab (h : p.good n) : 0 < p.a ∧ 0 < p.b ∧ 0 ≤ p.r := ⟨h.1,h.2.1,h.2.2.1⟩
theorem good.child_lt (h : p.good n) : p.a < p.top ∧ p.b < p.top := by
  unfold top
  have := h.ab
  omega

theorem good.nonbase (h : p.good n) (b : Bool) : ¬ (p.step b).base := by
  have := h.ab
  cases b <;> simp only [base,step,top] <;> omega

theorem step_inj (hp : p.good n) (hq : q.good n) {b c : Bool}
    (he : p.step b = q.step c) : p = q ∧ b = c := by
  have := hp.ab
  have := hq.ab
  cases p; cases q
  cases b <;> cases c <;> simp only [step,top,Node.mk.injEq] at * <;>
    first | (refine ⟨?_, trivial⟩; omega) | omega

theorem walk_inj (hstep : ∀ {z : Node}, z.good n → ∀ b, (z.step b).good n)
    (hp : p.root n) (hq : q.root n) {v w : Word}
    (he : p.walk v = q.walk w) : p = q ∧ v = w := by
  have hw {z : Node} (hz : z.root n) (u : Word) : (z.walk u).good n := by
    induction u with
    | nil => exact hz.1
    | cons b u ih => exact hstep ih b
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => exact ⟨he,rfl⟩
    | cons c w =>
      change p = (q.walk w).step c at he
      exact False.elim ((hw hq w).nonbase c (he ▸ hp.2))
  | cons b v ih =>
    cases w with
    | nil =>
      change (p.walk v).step b = q at he
      exact False.elim ((hw hp v).nonbase b (he.symm ▸ hq.2))
    | cons c w =>
      obtain ⟨he',rfl⟩ := step_inj (hw hp v) (hw hq w) (b:=b) (c:=c) he
      obtain ⟨h1,h2⟩ := ih he'
      exact ⟨h1,congrArg _ h2⟩

end Node
end D17
