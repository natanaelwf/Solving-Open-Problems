import Flow21123.Model
import Mathlib.Data.Nat.Choose.Dvd

/-!
# The obstruction ring

For a prime `p` and `m = k+2` with `2m ≤ p-1` and `3m ≥ p+2` this file constructs a pre-Lie ring
satisfying the two length conditions. It is graded, with generators `x, w, y`. The left
multiplication by `x` acts by shifts, the left multiplications by the elements of the `y`-chain
act by (signed) divided derivatives.
-/

namespace Flow.Obstruction
noncomputable section
open Finset

/-! ### Divisibility of rational numbers -/

/-- `q` is divisible by `p^k` in the ring of `p`-integral rational numbers, for `k ∈ ℤ`. -/
def Div (p : ℕ) (k : ℤ) (q : ℚ) : Prop := ∃ z ∈ Zp p, q = (p:ℚ)^k * z

namespace Div
variable {p : ℕ} {k l : ℤ} {q r : ℚ}
lemma zero : Div p k 0 := ⟨0,zero_mem _,by simp⟩
lemma add (h : Div p k q) (h' : Div p k r) : Div p k (q+r) := by
  obtain ⟨z,hz,rfl⟩ := h; obtain ⟨y,hy,rfl⟩ := h'
  exact ⟨z+y,add_mem hz hy,by ring⟩
lemma neg (h : Div p k q) : Div p k (-q) := by
  obtain ⟨z,hz,rfl⟩ := h; exact ⟨-z,neg_mem hz,by ring⟩
lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℚ} (h : ∀ i ∈ s, Div p k (f i)) :
    Div p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
lemma of_int (h : q ∈ Zp p) : Div p 0 q := ⟨q,h,by simp⟩
lemma int (h : Div p 0 q) : q ∈ Zp p := by obtain ⟨z,hz,rfl⟩ := h; simpa using hz
variable (hp : p.Prime)
include hp
lemma mul (h : Div p k q) (h' : Div p l r) : Div p (k+l) (q*r) := by
  obtain ⟨z,hz,rfl⟩ := h; obtain ⟨y,hy,rfl⟩ := h'
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact ⟨z*y,mul_mem hz hy,by rw [zpow_add₀ hp0]; ring⟩
lemma mono (h : Div p k q) (hl : l ≤ k) : Div p l q := by
  obtain ⟨z,hz,rfl⟩ := h
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨t,rfl⟩ := Int.le.dest hl
  exact ⟨(p:ℚ)^t*z,mul_mem (Zp.powp t) hz,by rw [zpow_add₀ hp0,zpow_natCast]; ring⟩
lemma smul (h : Div p k q) (hr : r ∈ Zp p) : Div p k (r*q) := by
  simpa using (of_int hr).mul hp h
lemma mul' (h : Div p k q) (h' : Div p l r) {j : ℤ} (hj : j ≤ k+l) : Div p j (q*r) :=
  (h.mul hp h').mono hp hj
end Div

/-! ### The rational product -/

/-- The five chains. `x n` stands for `x(x(⋯x))` with `n+1` factors, `o 0` for `w`, `o n` for
`(x n) w`, `y n` for `xⁿy`, `e n` for `xⁿt` with `t = (y (k+1)) (x k)`, and `f n` for `(e n) w`. -/
inductive Ix | x | o | y | e | f
deriving DecidableEq
instance : Fintype Ix := ⟨{.x,.o,.y,.e,.f},by intro i; cases i <;> simp⟩

abbrev V := Ix → ℕ → ℚ

/-- Shift of a sequence. -/
def sh (g : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => g n
/-- A sequence without its first term. -/
def pos (g : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => g (n+1)
@[simp] lemma sh_zero (g : ℕ → ℚ) : sh g 0 = 0 := rfl
@[simp] lemma sh_succ (g : ℕ → ℚ) (n : ℕ) : sh g (n+1) = g n := rfl
@[simp] lemma pos_zero (g : ℕ → ℚ) : pos g 0 = 0 := rfl
@[simp] lemma pos_succ (g : ℕ → ℚ) (n : ℕ) : pos g (n+1) = g (n+1) := rfl

/-- `Σ_{s<r} (-1)^s ∂^{[s]} g · B(s)`, where `∂^{[s]}` is the divided derivative. The sequence `g` is
read from its term `k+1` on. -/
def star (k r : ℕ) (g B : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ s ∈ range r, (-1)^s * ((n+s).choose s) * g (n+s+k+1) * B s

lemma star_succ (k r : ℕ) (g B : ℕ → ℚ) (n : ℕ) : star k (r+1) g B n =
    star k r g B n + (-1)^r * ((n+r).choose r) * g (n+r+k+1) * B r := sum_range_succ _ _
lemma star_congr {k r : ℕ} {g B C : ℕ → ℚ} {n : ℕ} (h : ∀ s < r, B s = C s) :
    star k r g B n = star k r g C n := sum_congr rfl fun s hs => by rw [h s (mem_range.mp hs)]

/-- The derivation rule for the shift. It holds up to one boundary term. -/
lemma star_shift (k r : ℕ) (g B : ℕ → ℚ) (n : ℕ) :
    star k (r+1) (sh g) B n + star k r g (fun s => B (s+1)) n - sh (star k (r+1) g B) n =
      if n = 0 then g k * B 0 else 0 := by
  induction r with
  | zero => cases n <;> simp [star,show ∀ n, n+1+k = n+k+1 by omega]
  | succ r ih =>
    rw [← ih]
    cases n with
    | zero =>
      rw [star_succ k (r+1) (sh g),star_succ k r g]
      simp only [sh_zero,zero_add,Nat.choose_self]
      rw [show r+1+k+1 = (r+k+1)+1 by ring,sh_succ]
      push_cast; ring
    | succ n =>
      rw [star_succ k (r+1) (sh g),star_succ k r g]
      simp only [sh_succ]
      rw [star_succ k (r+1) g,show n+1+(r+1)+k = n+r+k+2 by ring,
        show n+1+r+k+1 = n+r+k+2 by ring,show n+(r+1)+k+1 = n+r+k+2 by ring,
        show n+1+(r+1) = (n+(r+1))+1 by ring,Nat.choose_succ_succ,show n+1+r = n+(r+1) by ring]
      push_cast; ring

/-- The product. -/
def act (k : ℕ) (a b : V) : V
  | .x, n => a .x 0 * sh (b .x) n
  | .o, n => pos (a .x) n * b .o 0 + a .x 0 * sh (pos (b .o)) n
  | .y, n => a .x 0 * sh (b .y) n
  | .e, n => a .x 0 * sh (b .e) n + star k (k+1) (a .y) (fun s => b .x (k-s)) n
  | .f, n => a .x 0 * sh (b .f) n + a .e n * b .o 0 +
      (-1)^k * ((n+k+1).choose (k+1)) * a .y (n+2*k+2) * b .o 0 +
      star k k (a .y) (fun s => b .o (k-s)) n

section linear
lemma sh_add (g h : ℕ → ℚ) (n : ℕ) : sh (g+h) n = sh g n + sh h n := by cases n <;> simp
lemma sh_smul (c : ℚ) (g : ℕ → ℚ) (n : ℕ) : sh (c•g) n = c * sh g n := by cases n <;> simp
lemma pos_add (g h : ℕ → ℚ) : pos (g+h) = pos g + pos h := by funext n; cases n <;> simp
lemma pos_smul (c : ℚ) (g : ℕ → ℚ) : pos (c•g) = c • pos g := by funext n; cases n <;> simp
lemma star_add (k r : ℕ) (g h B : ℕ → ℚ) (n : ℕ) :
    star k r (g+h) B n = star k r g B n + star k r h B n := by
  rw [star,star,star,← sum_add_distrib]; exact sum_congr rfl fun s _ => by rw [Pi.add_apply]; ring
lemma star_smul (k r : ℕ) (c : ℚ) (g B : ℕ → ℚ) (n : ℕ) : star k r (c•g) B n = c * star k r g B n := by
  rw [star,star,mul_sum]; exact sum_congr rfl fun s _ => by rw [Pi.smul_apply,smul_eq_mul]; ring
lemma star_add' (k r : ℕ) (g B C : ℕ → ℚ) (n : ℕ) :
    star k r g (fun s => B s + C s) n = star k r g B n + star k r g C n := by
  rw [star,star,star,← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
lemma star_smul' (k r : ℕ) (c : ℚ) (g B : ℕ → ℚ) (n : ℕ) :
    star k r g (fun s => c * B s) n = c * star k r g B n := by
  rw [star,star,mul_sum]; exact sum_congr rfl fun s _ => by ring
end linear

/-- The product as a bilinear map. -/
def μ (k : ℕ) : V →ₗ[ℚ] Module.End ℚ V := LinearMap.mk₂ ℚ (act k)
  (fun a b c => by
    funext i n
    cases i <;> simp only [act,Pi.add_apply,pos_add,star_add] <;> ring)
  (fun c a b => by
    funext i n
    cases i <;> simp only [act,Pi.smul_apply,pos_smul,star_smul,smul_eq_mul] <;> ring)
  (fun a b c => by
    funext i n
    cases i <;> simp only [act,Pi.add_apply,pos_add,sh_add,star_add'] <;> ring)
  (fun c a b => by
    funext i n
    cases i <;> simp only [act,Pi.smul_apply,pos_smul,sh_smul,star_smul',smul_eq_mul] <;> ring)
lemma μ_apply (k : ℕ) (a b : V) : μ k a b = act k a b := rfl

/-! ### The pre-Lie identity -/

/-- The correction term in the pre-Lie identity. -/
def defect (k : ℕ) (a b c : V) : V
  | .e, 0 => (a .x 0 * b .y k - b .x 0 * a .y k) * c .x k
  | .f, 0 => (a .x 0 * b .y k - b .x 0 * a .y k) * c .o k
  | _, _ => 0

@[simp] lemma defect_x (k : ℕ) (a b c : V) (n : ℕ) : defect k a b c .x n = 0 := rfl
@[simp] lemma defect_o (k : ℕ) (a b c : V) (n : ℕ) : defect k a b c .o n = 0 := rfl
@[simp] lemma defect_y (k : ℕ) (a b c : V) (n : ℕ) : defect k a b c .y n = 0 := rfl
@[simp] lemma defect_e (k : ℕ) (a b c : V) :
    defect k a b c .e 0 = (a .x 0 * b .y k - b .x 0 * a .y k) * c .x k := rfl
@[simp] lemma defect_f (k : ℕ) (a b c : V) :
    defect k a b c .f 0 = (a .x 0 * b .y k - b .x 0 * a .y k) * c .o k := rfl
@[simp] lemma defect_e_succ (k : ℕ) (a b c : V) (n : ℕ) : defect k a b c .e (n+1) = 0 := rfl
@[simp] lemma defect_f_succ (k : ℕ) (a b c : V) (n : ℕ) : defect k a b c .f (n+1) = 0 := rfl

lemma sh_sh (l : ℚ) (g h : ℕ → ℚ) (n : ℕ) : sh (fun j => l * g j + h j) n = l * sh g n + sh h n := by
  cases n <;> simp

/-- The part of the associator that comes from the divided derivatives. -/
lemma star_x (k : ℕ) (g u : ℕ → ℚ) (n : ℕ) :
    star k (k+1) (sh g) (fun s => u (k-s)) n + star k (k+1) g (fun s => sh u (k-s)) n -
      sh (star k (k+1) g fun s => u (k-s)) n = if n = 0 then g k * u k else 0 := by
  have h := star_shift k k g (fun s => u (k-s)) n
  rw [Nat.sub_zero] at h
  rw [← h,star_succ k k g fun s => sh u (k-s),Nat.sub_self,sh_zero,mul_zero,add_zero]
  congr 2
  exact star_congr fun s hs => by
    obtain ⟨t,ht⟩ : ∃ t, k-s = t+1 := ⟨k-s-1,by omega⟩
    rw [ht,sh_succ,show k-(s+1) = t by omega]
lemma star_o {k : ℕ} (hk : 1 ≤ k) (g u : ℕ → ℚ) (n : ℕ) :
    star k k (sh g) (fun s => u (k-s)) n + star k k g (fun s => sh (pos u) (k-s)) n -
      sh (star k k g fun s => u (k-s)) n = if n = 0 then g k * u k else 0 := by
  obtain ⟨r,rfl⟩ : ∃ r, k = r+1 := ⟨k-1,by omega⟩
  have h := star_shift (r+1) r g (fun s => u (r+1-s)) n
  rw [Nat.sub_zero] at h
  rw [← h,star_succ (r+1) r g fun s => sh (pos u) (r+1-s),show r+1-r = 0+1 by omega,sh_succ,pos_zero,
    mul_zero,add_zero]
  congr 2
  exact star_congr fun s hs => by
    obtain ⟨t,ht⟩ : ∃ t, r+1-s = t+2 := ⟨r-1-s,by omega⟩
    rw [ht,sh_succ,pos_succ,show r+1-(s+1) = t+1 by omega]

/-- Pascal's rule for the action on `w`. -/
lemma pascal (k : ℕ) (g : ℕ → ℚ) (n : ℕ) :
    (((n+k+1).choose (k+1) : ℕ):ℚ) * sh g (n+2*k+2) -
      sh (fun n => (((n+k+1).choose (k+1) : ℕ):ℚ) * g (n+2*k+2)) n = ((n+k).choose k) * g (n+2*k+1) := by
  cases n with
  | zero => simp [show 2*k+2 = (2*k+1)+1 by ring]
  | succ n =>
    rw [show n+1+2*k+2 = (n+1+2*k+1)+1 by ring,sh_succ,sh_succ,show n+1+k+1 = (n+k+1)+1 by ring,
      Nat.choose_succ_succ,show n+1+2*k+1 = n+2*k+2 by ring,show n+1+k = n+k+1 by ring]
    push_cast; ring

theorem act_symm {k : ℕ} (hk : 1 ≤ k) (a b c : V) :
    (act k (act k a b) c - act k a (act k b c)) - (act k (act k b a) c - act k b (act k a c)) =
      defect k a b c := by
  -- the values of the inner products which are used
  have x0 (u v : V) : act k u v .x 0 = 0 := by simp [act]
  have o0 (u v : V) : act k u v .o 0 = 0 := by simp [act]
  funext i n
  cases i with
  | x =>
    change (act k a b .x 0 * sh (c .x) n - a .x 0 * sh (act k b c .x) n) -
      (act k b a .x 0 * sh (c .x) n - b .x 0 * sh (act k a c .x) n) = 0
    rw [x0,x0]
    cases n with
    | zero => simp
    | succ n => simp only [sh_succ,act]; ring
  | y =>
    change (act k a b .x 0 * sh (c .y) n - a .x 0 * sh (act k b c .y) n) -
      (act k b a .x 0 * sh (c .y) n - b .x 0 * sh (act k a c .y) n) = 0
    rw [x0,x0]
    cases n with
    | zero => simp
    | succ n => simp only [sh_succ,act]; ring
  | o =>
    change (pos (act k a b .x) n * c .o 0 + act k a b .x 0 * _ -
        (pos (a .x) n * act k b c .o 0 + a .x 0 * sh (pos (act k b c .o)) n)) -
      (pos (act k b a .x) n * c .o 0 + act k b a .x 0 * _ -
        (pos (b .x) n * act k a c .o 0 + b .x 0 * sh (pos (act k a c .o)) n)) = 0
    rw [x0,x0,o0,o0]
    rcases n with _|_|n
    · simp
    · simp [act]; ring
    · simp only [pos_succ,sh_succ,act]; ring
  | e =>
    have h1 (u v : V) : star k (k+1) (act k u v .y) (fun s => c .x (k-s)) n =
        u .x 0 * star k (k+1) (sh (v .y)) (fun s => c .x (k-s)) n := by
      rw [← star_smul]; rfl
    have h2 (u v : V) : star k (k+1) (u .y) (fun s => act k v c .x (k-s)) n =
        v .x 0 * star k (k+1) (u .y) (fun s => sh (c .x) (k-s)) n := by
      rw [← star_smul']; rfl
    have h3 (u : V) : sh (act k u c .e) n =
        u .x 0 * sh (sh (c .e)) n + sh (star k (k+1) (u .y) fun s => c .x (k-s)) n := sh_sh _ _ _ _
    have e : defect k a b c .e n = a .x 0 * (if n = 0 then b .y k * c .x k else 0) -
        b .x 0 * (if n = 0 then a .y k * c .x k else 0) := by
      cases n <;> simp; ring
    rw [e,← star_x k (a .y) (c .x) n,← star_x k (b .y) (c .x) n]
    change (act k a b .x 0 * sh (c .e) n + star k (k+1) (act k a b .y) _ n -
        (a .x 0 * sh (act k b c .e) n + star k (k+1) (a .y) (fun s => act k b c .x (k-s)) n)) -
      (act k b a .x 0 * sh (c .e) n + star k (k+1) (act k b a .y) _ n -
        (b .x 0 * sh (act k a c .e) n + star k (k+1) (b .y) (fun s => act k a c .x (k-s)) n)) = _
    rw [x0,x0,h1,h1,h2,h2,h3,h3]; ring
  | f =>
    let wt (g : ℕ → ℚ) (n : ℕ) : ℚ := ((n+k+1).choose (k+1) : ℕ) * g (n+2*k+2)
    have h1 (u v : V) : star k k (act k u v .y) (fun s => c .o (k-s)) n =
        u .x 0 * star k k (sh (v .y)) (fun s => c .o (k-s)) n := by
      rw [← star_smul]; rfl
    have h2 (u v : V) : star k k (u .y) (fun s => act k v c .o (k-s)) n =
        c .o 0 * star k k (u .y) (fun s => v .x (k-s)) n +
        v .x 0 * star k k (u .y) (fun s => sh (pos (c .o)) (k-s)) n := by
      rw [← star_smul',← star_smul',← star_add']
      exact star_congr fun s hs => by
        obtain ⟨t,ht⟩ : ∃ t, k-s = t+1 := ⟨k-s-1,by omega⟩
        rw [ht]; simp only [act,pos_succ]; ring
    have h3 (u : V) : sh (act k u c .f) n = u .x 0 * sh (sh (c .f)) n + sh (u .e) n * c .o 0 +
        (-1)^k * sh (wt (u .y)) n * c .o 0 + sh (star k k (u .y) fun s => c .o (k-s)) n := by
      cases n with
      | zero => simp
      | succ n => simp only [sh_succ,act,wt]; ring
    have h4 (u v : V) : act k u v .y (n+2*k+2) = u .x 0 * sh (v .y) (n+2*k+2) := rfl
    have h5 (u v : V) : act k u v .e n = u .x 0 * sh (v .e) n +
        (star k k (u .y) (fun s => v .x (k-s)) n + (-1)^k * ((n+k).choose k) * u .y (n+2*k+1) * v .x 0) := by
      change _ + star k (k+1) _ _ n = _
      rw [star_succ,Nat.sub_self,show n+k+k+1 = n+2*k+1 by ring]
    have h6 (u : V) := pascal k (u .y) n
    have e : defect k a b c .f n = a .x 0 * (if n = 0 then b .y k * c .o k else 0) -
        b .x 0 * (if n = 0 then a .y k * c .o k else 0) := by
      cases n <;> simp; ring
    rw [e,← star_o hk (a .y) (c .o) n,← star_o hk (b .y) (c .o) n]
    change (act k a b .x 0 * sh (c .f) n + act k a b .e n * c .o 0 +
        (-1)^k * ((n+k+1).choose (k+1)) * act k a b .y (n+2*k+2) * c .o 0 + star k k (act k a b .y) _ n -
        (a .x 0 * sh (act k b c .f) n + a .e n * act k b c .o 0 +
          (-1)^k * ((n+k+1).choose (k+1)) * a .y (n+2*k+2) * act k b c .o 0 +
          star k k (a .y) (fun s => act k b c .o (k-s)) n)) -
      (act k b a .x 0 * sh (c .f) n + act k b a .e n * c .o 0 +
        (-1)^k * ((n+k+1).choose (k+1)) * act k b a .y (n+2*k+2) * c .o 0 + star k k (act k b a .y) _ n -
        (b .x 0 * sh (act k a c .f) n + b .e n * act k a c .o 0 +
          (-1)^k * ((n+k+1).choose (k+1)) * b .y (n+2*k+2) * act k a c .o 0 +
          star k k (b .y) (fun s => act k a c .o (k-s)) n)) = _
    rw [x0,x0,o0,o0,h1,h1,h2,h2,h3,h3,h4,h4,h5,h5]
    simp only [wt]
    linear_combination (-1)^k * a .x 0 * c .o 0 * h6 b - (-1)^k * b .x 0 * c .o 0 * h6 a

end
end Flow.Obstruction
