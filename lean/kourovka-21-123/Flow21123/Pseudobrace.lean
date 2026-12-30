import Flow21123.Structure
import Flow21123.Rank
import Mathlib.Algebra.Field.ZMod

/-!
# Pseudobraces

A pseudobrace is a weakening of a left brace in which associativity is only required for powers. The
operation of the group of flows is a pseudobrace whenever the orbit map is bijective, without the
condition `3m ≤ p+1`. A pseudobrace need not be a brace: there is an example of order `p²` for every
prime `p`.
-/

namespace Flow
noncomputable section
open Finset
variable {A : Type*} [AddCommGroup A] {p m n k : ℕ}

/-- The definition of a pseudobrace of order `p^k`. The element `pw a i` is the power `a^{∘i}`. -/
structure IsPseudobrace (p k : ℕ) (op : A → A → A) : Prop where
  card : Nat.card A = p^k
  powers : ∃ pw : A → ℤ → A, ∀ a, pw a 1 = a ∧ op a (pw a (-1)) = 0 ∧
    (∀ i : ℕ, 0 < i → pw a (i+1) = op a (pw a i) ∧ pw a (-(i+1)) = op (pw a (-1)) (pw a (-i))) ∧
    (∀ i j, op (pw a i) (pw a j) = pw a (i+j)) ∧
    (∀ i j b, op (op (pw a i) (pw a j)) b = op (pw a (i+j)) b) ∧
    ∀ (i : ℕ) b, 0 < i → op (pw a i) b = (op a)^[i] b
  additive : ∀ a b c, op a (b+c) - a - (b+c) = (op a b - a - b) + (op a c - a - c)
  /-- `A^{k+1} = 0`, where `A^{i+1} = A * A^i` -/
  nil : ∀ (w : List A) (x : A), w.length = k → w.foldr (fun a y => op a y - a - y) x = 0

namespace Defined
variable {P : Product A} (D : Defined P p m n) {Ω : A → A}

lemma law_apply (D : Defined P p m n) (hr : Function.RightInverse Ω D.W) (a x : A) :
    D.H (Ω a) (1,x) = (1,law Ω D.V a x) := by
  rw [show ((1,x) : Space A p n) = pt A p n + (0,x) by ext <;> simp [pt],map_add,H_pt,H_vec,hr a,law]
  ext <;> simp [add_assoc]

lemma H_zsmul (D : Defined P p m n) (u : A) (i j : ℤ) : D.H (i • u) * D.H (j • u) = D.H ((i+j) • u) := by
  have red (i : ℤ) : ∃ k : ℕ, i • u = k • u ∧ (p^n : ℤ) ∣ i - k := by
    haveI := D.ne
    have h0 : ((p^n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne (p^n))
    have h1 := Int.emod_nonneg i h0
    have h2 : (p^n : ℤ) ∣ i - ((i % ((p^n : ℕ) : ℤ)).toNat : ℕ) := by
      rw [Int.toNat_of_nonneg h1]
      exact ⟨i / ((p^n : ℕ) : ℤ),by have := Int.emod_add_mul_ediv i ((p^n : ℕ) : ℤ); push_cast at this ⊢; linarith⟩
    refine ⟨_,?_,h2⟩
    obtain ⟨t,ht⟩ := h2
    rw [← sub_eq_zero,← natCast_zsmul,← sub_smul,ht,mul_comm,mul_smul,
      show ((p^n : ℤ)) • u = p^n • u by rw [← natCast_zsmul]; push_cast; rfl,D.exponent,smul_zero]
  obtain ⟨a,ha,-⟩ := red i
  obtain ⟨b,hb,-⟩ := red j
  rw [add_smul,ha,hb,← add_smul,H_nsmul,H_nsmul,H_nsmul,pow_add]

/-- The action series as an additive map. -/
def act (D : Defined P p m n) (a : A) : Module.End ℤ A :=
  (AddMonoidHom.mk' (D.V a) (D.V_add a)).toIntLinearMap

/-- **The group of flows is a pseudobrace** whenever the orbit map is bijective. -/
theorem pseudobrace (D : Defined P p m n) (hA : Nat.card A = p^k) (hl : Function.LeftInverse Ω D.W)
    (hr : Function.RightInverse Ω D.W) : IsPseudobrace p k (law Ω D.V) := by
  have star (a x : A) : law Ω D.V a x - a - x = D.V (Ω a) x := by rw [law]; abel
  have hop (u x : A) : D.H u (1,x) = (1,law Ω D.V (D.W u) x) := by
    have := D.law_apply hr (D.W u) x; rwa [hl u] at this
  have hW (u v : A) : (1,law Ω D.V (D.W u) (D.W v)) = (D.H u * D.H v) (pt A p n) := by
    rw [Module.End.mul_apply,H_pt,hop]
  have hmul (u : A) (i j : ℤ) : law Ω D.V (D.W (i • u)) (D.W (j • u)) = D.W ((i+j) • u) := by
    have := hW (i • u) (j • u)
    rw [H_zsmul,H_pt] at this
    exact congrArg Prod.snd this
  have hz : D.W 0 = 0 := by rw [W,H_zero]; rfl
  refine ⟨hA,⟨fun a i => D.W (i • Ω a),fun a => ⟨?_,?_,fun i hi => ⟨?_,?_⟩,hmul _,?_,?_⟩⟩,?_,?_⟩
  · dsimp only; rw [one_smul,hr a]
  · have := hmul (Ω a) 1 (-1)
    rwa [one_smul,hr a,add_neg_cancel,zero_smul,hz] at this
  · have := hmul (Ω a) 1 i
    rw [one_smul,hr a] at this
    rw [this,add_comm]
  · rw [hmul,neg_add,add_comm]
  · intro i j b; rw [hmul]
  · intro i b hi
    have key (i : ℕ) : D.H (i • Ω a) (1,b) = (1,(law Ω D.V a)^[i] b) := by
      induction i with
      | zero => rw [zero_smul,H_zero]; rfl
      | succ i ih =>
        rw [succ_nsmul',H_nsmul_succ,Module.End.mul_apply,ih,D.law_apply hr,Function.iterate_succ_apply']
    have h1 := hop (i • Ω a) b
    rw [key] at h1
    dsimp only
    rw [natCast_zsmul]; exact (congrArg Prod.snd h1).symm
  · intro a b c; rw [star,star,star,V_add]
  · intro w x hw
    have e (w : List A) (x : A) : w.foldr (fun a y => law Ω D.V a y - a - y) x =
        word (fun a => D.act (Ω a)) w x := by
      induction w with
      | nil => rfl
      | cons a w ih => rw [List.foldr_cons,ih,word_cons,star]; rfl
    rw [e]
    have ev (a : A) : D.S.Eval 1 (plusP (top m n) (X (Ω a))) (aff D.exponent a (D.act (Ω a))) := by
      haveI := D.ne
      have : aff D.exponent a (D.act (Ω a)) = D.base.plusV (D.Λ (Ω a)) := by
        have h : D.base.plusV (D.Λ (Ω a)) = D.H (Ω a) - 1 := by rw [H,Base.Exp,add_sub_cancel_left]
        rw [h]
        refine space_ext ?_ fun x => ?_
        · rw [aff_pt,LinearMap.sub_apply,H_pt,hr a]
          exact Prod.ext (by simp [pt]) (by simp [pt])
        · rw [aff_vec,LinearMap.sub_apply,H_vec,Module.End.one_apply]
          exact Prod.ext (by simp) (by simp [act])
      rw [this]; exact D.base.eval_plus (D.eval_X _)
    refine word_transfer (S:=D.S) (f:=fun a => plusP (top m n) (X (Ω a))) D.exponent
      (fun a => D.base.sys_letter D.smallSet D.Λ _ a) ev (i:=k) (fun v hv => ?_) w hw
    exact (D.bounds.nil D.pos D.exponent).length D.prime hA v x hv
end Defined

/-! ### A pseudobrace of order `p²` -/

namespace Pseudo
variable (p)

/-- `x ∘ y = x + y + (x₁ y₂, 0)` if `x₂ = 0`, and `x ∘ y = x + y` otherwise. -/
def op (x y : ZMod p × ZMod p) : ZMod p × ZMod p :=
  if x.2 = 0 then (x.1+y.1+x.1*y.2,y.2) else x+y

variable {p}
lemma op_zero {x : ZMod p × ZMod p} (h : x.2 = 0) (y : ZMod p × ZMod p) :
    op p x y = (x.1+y.1+x.1*y.2,y.2) := if_pos h
lemma op_ne {x : ZMod p × ZMod p} (h : x.2 ≠ 0) (y : ZMod p × ZMod p) : op p x y = x+y := if_neg h

/-- **A pseudobrace of order `p²` which is not a brace**, for every prime `p`. -/
theorem example_of_order_sq (hp : p.Prime) : IsPseudobrace p 2 (op p) ∧ ¬ IsBrace (op p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 {a : ZMod p × ZMod p} (h : a.2 = 0) (i : ℤ) : (i • a).2 = 0 := by
    rw [Prod.smul_snd,h,smul_zero]
  have h1 (a : ZMod p × ZMod p) (i : ℤ) : i • a = ((i:ZMod p)*a.1,(i:ZMod p)*a.2) := by
    ext <;> simp [zsmul_eq_mul]
  -- powers are multiples
  have hmul (a : ZMod p × ZMod p) (i j : ℤ) : op p (i • a) (j • a) = (i+j) • a := by
    by_cases h : (i • a).2 = 0
    · rw [op_zero h]
      by_cases h2 : a.2 = 0
      · rw [h1,h1,h1,h2]; ext <;> simp; ring
      · have hi : (i:ZMod p) = 0 := by
          rw [h1] at h; exact (mul_eq_zero.mp h).resolve_right h2
        rw [h1,h1,h1,Int.cast_add,hi]; ext <;> simp
    · rw [op_ne h,add_smul]
  have hit (a b : ZMod p × ZMod p) (i : ℕ) : op p ((i:ℤ) • a) b = (op p a)^[i] b := by
    induction i with
    | zero => rw [op_zero (by simp)]; ext <;> simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',← ih]
      by_cases h2 : a.2 = 0
      · rw [op_zero (h0 h2 _),op_zero (h0 h2 _),op_zero h2,h1,h1]
        ext
        · simp; ring
        · rfl
      · rw [op_ne h2]
        have split (k : ℕ) : op p ((k:ℤ) • a) b = (k:ℤ) • a + b := by
          by_cases hk : (k:ZMod p) = 0
          · have h3 : (k:ℤ) • a = 0 := by rw [h1]; simp [hk]
            rw [h3,op_zero rfl]; ext <;> simp
          · refine op_ne ?_ b
            rw [h1]; simpa using ⟨hk,h2⟩
        rw [split,split]; push_cast; rw [add_smul,one_smul]; abel
  constructor
  · refine ⟨by rw [Nat.card_prod,Nat.card_zmod,pow_two],⟨fun a i => i • a,fun a =>
      ⟨one_smul _ _,?_,fun i _ => ⟨?_,?_⟩,hmul a,fun i j b => by rw [hmul],fun i b _ => hit a b i⟩⟩,?_,?_⟩
    · have := hmul a 1 (-1); rwa [one_smul,add_neg_cancel,zero_smul] at this
    · have := hmul a 1 i; rw [one_smul] at this; rw [this,add_comm]
    · rw [hmul,neg_add,add_comm]
    · intro a b c
      by_cases h : a.2 = 0
      · rw [op_zero h,op_zero h,op_zero h]
        ext
        · simp; ring
        · simp [h]
      · rw [op_ne h,op_ne h,op_ne h]; abel
    · intro w x hw
      have hs (a y : ZMod p × ZMod p) : op p a y - a - y = (if a.2 = 0 then a.1*y.2 else 0,0) := by
        split
        · rename_i h
          rw [op_zero h]
          ext
          · simp; ring
          · simp [h]
        · rename_i h; rw [op_ne h]; ext <;> simp
      match w with
      | [a,b] =>
        rw [List.foldr_cons,List.foldr_cons,List.foldr_nil,hs b,hs a]
        ext <;> simp
      | [] | [_] | _::_::_::_ => simp at hw
  · intro B
    have h := B.assoc (0,1) (1,-1) (0,1)
    have h1 : (1:ZMod p) ≠ 0 := one_ne_zero
    have h2 : (-1:ZMod p) ≠ 0 := neg_ne_zero.mpr h1
    have e1 : op p (0,1) (1,-1) = (1,0) := by rw [op_ne h1]; ext <;> simp
    have e2 : op p (1,-1) (0,1) = (1,0) := by rw [op_ne h2]; ext <;> simp
    rw [e1,e2,op_zero rfl,op_ne h1] at h
    simpa using congrArg Prod.fst h
end Pseudo

end
end Flow
