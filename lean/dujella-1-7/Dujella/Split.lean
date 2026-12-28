import Dujella.Tree
import Mathlib.Algebra.Ring.Divisibility.Basic
import Dujella.Blocks
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
In a split tree the column sums are the two primitive coordinates.
The shifts in the height are uniformly bounded. The congruence that enforces
integrality of the fourth entry only sees the unshifted leading term.
-/
namespace D17

def line (p : Vec) := p.1+p.2
def cubic (p : Vec) := p.1*p.2*line p
def pass (k t : ℕ) (p : Vec) := k^2 ∣ 4*t^3*cubic p^2

namespace Node
def model (t : ℤ) (v : Vec) : Node :=
  ⟨t*v.1^2,t*v.2^2,t*v.1*v.2⟩

def offset (k t : ℤ) (v z : Vec) : Node :=
  ⟨t*v.1^2+2*k*v.1*z.1,t*v.2^2+2*k*v.2*z.2,
    t*v.1*v.2 + k*(v.1*z.2+v.2*z.1 : ℤ)⟩

theorem model_step (t : ℤ) (v : Vec) (b : Bool) :
    (model t v).step b = model t (addTo b v) := by
  cases b <;> simp only [step,model,addTo,top,Node.mk.injEq] <;>
    push_cast <;> simp only [true_and,and_true] <;> constructor <;> ring

theorem offset_step (k t : ℤ) (v z : Vec) (b : Bool) :
    (offset k t v z).step b = offset k t (addTo b v) (addTo b z) := by
  cases b <;> simp only [step,offset,addTo,top,Node.mk.injEq] <;>
    push_cast <;> simp only [true_and,and_true] <;> constructor <;> ring

theorem source_walk (k t : ℤ) (w : Word) :
    (source k t).walk w = offset k t (vec w) (lower w) := by
  induction w with
  | nil => simp [source,offset,lower,transform]
  | cons b w ih => rw [walk_cons,ih,offset_step,vec_cons,lower_cons]

def below (p q : Node) := p.a ≤ q.a ∧ p.b ≤ q.b ∧ p.r ≤ q.r
variable {p q : Node} {k t : ℤ}

theorem below.step (h : p.below q) (b : Bool) : (p.step b).below (q.step b) := by
  cases b <;> simp only [below,Node.step,top] at * <;> omega
theorem below.walk (h : p.below q) (w : Word) : (p.walk w).below (q.walk w) := by
  induction w with
  | nil => exact h
  | cons b w ih => exact ih.step b

theorem below.top (h : p.below q) : p.top ≤ q.top := by unfold below at h; unfold Node.top; omega
theorem below.vol (h : p.below q) (hp : 0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.r) :
    p.vol ≤ q.vol := by
  obtain ⟨ha,hb,hr⟩ := h
  obtain ⟨ha',hb',hr'⟩ := hp
  unfold Node.vol
  have hq := hr'.trans hr
  have hu := ha'.trans ha
  exact mul_le_mul (mul_le_mul (by linarith) (add_le_add ha hr)
    (by positivity) (by positivity)) (add_le_add hb hr) (by positivity) (by positivity)

theorem model_nonneg (ht : 0 ≤ t) (v : Vec) :
    0 ≤ (model t v).a ∧ 0 ≤ (model t v).b ∧ 0 ≤ (model t v).r := by
  simp only [model]; exact ⟨by positivity,by positivity,by positivity⟩

theorem model_top (t : ℤ) (v : Vec) : (model t v).top = t*(line v:ℤ)^2 := by
  simp only [model,top,line]; push_cast; ring
theorem model_vol (t : ℤ) (v : Vec) :
    (model t v).vol = 4*t^3*(cubic v:ℤ)^2 := by
  simp only [model,vol,cubic,line]; push_cast; ring

theorem bracket (hk : 0 < k) (w : Word) :
    (model t (vec w)).below ((source k t).walk w) ∧
    ((source k t).walk w).below (model (t+2*k) (vec w)) := by
  have aux (s : ℤ) : (model s (1,1)).walk w = model s (vec w) := by
    induction w with
    | nil => rfl
    | cons b w ih => rw [walk_cons,ih,model_step,vec_cons]
  rw [← aux,← aux]
  constructor <;> apply below.walk <;> simp [below,model,source] <;> omega

theorem baseline {n : ℤ} (h : p.good n) (hr : 0 < p.r) (w : Word) :
    (model 1 (vec w)).below (p.walk w) := by
  induction w with
  | nil => have := h.ab; simp [below,model]; omega
  | cons b w ih => rw [walk_cons,vec_cons,← model_step]; exact ih.step b

/-- Completing the square removes the linear perturbation even at the prime two. -/
theorem perturb {m A B C D Z T : ℤ} (e : Z^2 = T*A)
    (h : B = A + 2*m*Z*C + m^2*D) : m^2 ∣ B ↔ m^2 ∣ A := by
  constructor
  · rintro ⟨b,hb⟩
    have he : m^2 ∣ (Z + m*T*C)^2 := by
      refine ⟨T*(b-D)+T^2*C^2,?_⟩
      linear_combination e + T*hb - T*h
    obtain ⟨w,hw⟩ := (Int.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp he
    refine ⟨b-D-2*(w-T*C)*C,?_⟩
    linear_combination hb - h - 2*m*C*hw
  · rintro ⟨a,ha⟩
    have he : m^2 ∣ Z^2 := by rw [e,ha]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    obtain ⟨w,hw⟩ := (Int.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp he
    refine ⟨a+2*w*C+D,?_⟩
    rw [h,hw,ha]
    ring

theorem three_factors (m t u v w x y z : ℤ) :
    m^2 ∣ 4*(t*u^2+2*m*u*x)*(t*v^2+2*m*v*y)*(t*w^2+2*m*w*z) ↔
      m^2 ∣ 4*t^3*(u*v*w)^2 := by
  apply perturb (Z:=2*t^2*u*v*w) (T:=t) (C:=2*(x*v*w+y*u*w+z*u*v))
    (D:=16*u*v*w*(t*(x*y*w+x*z*v+y*z*u)+2*m*x*y*z)) <;> ring

theorem vol_identity (h : p.good (k^2)) :
    p.vol = 4*p.a*p.b*p.top + k^2*(4*(p.top-p.r)) := by
  unfold vol top
  linear_combination 4*(p.a+p.b+p.r)*h.2.2.2

theorem vol_dvd (h : p.good (k^2)) :
    k^2 ∣ p.vol ↔ k^2 ∣ 4*p.a*p.b*p.top := by
  rw [vol_identity h, dvd_add_left (dvd_mul_right _ _)]

theorem offset_top (k t : ℤ) (v z : Vec) :
    (offset k t v z).top = t*(line v:ℤ)^2 + 2*k*(line v:ℤ)*(line z:ℤ) := by
  simp only [offset,top,line]; push_cast; ring

theorem exact_pass {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (w : Word) :
    (a:ℤ)^2 ∣ ((source a b).walk w).vol ↔ pass a b (vec w) := by
  have hh := (source_root (k:=(a:ℤ)) (t:=(b:ℤ))
    (by exact_mod_cast ha) (by exact_mod_cast hb)).1.walk_good w
  rw [vol_dvd hh,source_walk,offset_top]
  simp only [offset,three_factors,pass,cubic]
  norm_cast

end Node

theorem pass_period (k t : ℕ) : Period (k^2) (pass k t) := by
  intro u v h
  have h1 : Nat.ModEq (k^2) u.1 v.1 := congrArg Prod.fst h
  have h2 : Nat.ModEq (k^2) u.2 v.2 := congrArg Prod.snd h
  have h3 : Nat.ModEq (k^2) (cubic u) (cubic v) := (h1.mul h2).mul (h1.add h2)
  exact ((h3.pow 2).mul_left (4*t^3)).dvd_iff dvd_rfl

theorem pass_time (k t s : ℕ) (v : Vec) (h : Nat.ModEq (k^2) t s) :
    pass k t v ↔ pass k s v :=
  (((h.pow 3).mul_left 4).mul_right (cubic v^2)).dvd_iff dvd_rfl

theorem pass_full (k : ℕ) (v : Vec) : pass k (k^2) v := by
  unfold pass
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _
end D17
