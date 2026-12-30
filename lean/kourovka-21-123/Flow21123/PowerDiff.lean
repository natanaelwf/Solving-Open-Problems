import Flow21123.Logarithm

/-! # Divisibility of affine differences with control of the word length -/
namespace Flow
noncomputable section
open Finset
variable {A : Type*} [AddCommGroup A] {p m n : ℕ} {op : A → A → A}

namespace LogInput
variable {B : IsBrace op} (D : LogInput B p m n)

abbrev sys (D : LogInput B p m n) := D.family.sys D.base

def layer (D : LogInput B p m n) (i : ℕ) (U : EndZ (Space A p n)) :=
  ∃ f, D.sys.Eval i f U

lemma product_layer {i j : ℕ} {U V : EndZ (Space A p n)}
    (h : D.layer i U) (g : D.layer j V) : D.layer (i+j) (U*V) := by
  obtain ⟨_,hf⟩ := h
  obtain ⟨_,hg⟩ := g
  exact ⟨_,hf.mul hg⟩

lemma exp_layer (a : A) : D.layer 0 (D.ρ a) := by
  have he := D.base.eval_exp (D.family.eval_X D.base a)
  rw [D.family.Exp_lg] at he
  exact ⟨_,he⟩

lemma T_layer (a : A) : D.layer 1 (D.T a) := by
  have hx := D.family.eval_X D.base a
  rw [D.ℓ_eq] at hx
  have h := D.base.eval_plus hx
  rw [ℓ,D.base.plus_log (D.small a)] at h
  exact ⟨_,h⟩

lemma scaled_power (a : A) (q : ℕ) :
    ∃ U, D.layer 1 U ∧ D.ρ a ^ q - 1 = q • U := by
  let X₀ := GroupFamily.lg D.base D.ρ a
  have hX : D.sys.Eval 1 (X a) X₀ := D.family.eval_X D.base a
  have hY := hX.nsmul q
  let Y := (q:ℚ) • X (show Circ B from a)
  let F : Poly (Circ B) := ∑ i ∈ range (top m n), ((i+1).factorial:ℚ)⁻¹ • Y^i
  have hF : Adm p 0 F := Adm.sum fun i _ => by
    have h : Adm p 1 Y := (Adm.X _).scale (t:=0) (by simp) (by simp)
    have hi := h.pow i
    rw [one_mul] at hi
    exact hi.scale (Zp.recip D.prime (Nat.factorial_ne_zero _))
      (by have := budget D.prime (Nat.succ_pos i); simp only [Nat.succ_eq_add_one] at this; omega)
  obtain ⟨Z,hZ⟩ := D.sys.exists_eval D.two hF
  have e : plusP (top m n) Y = F * Y := by
    simp only [plusP,expTerm,F,sum_mul,smul_mul_assoc,← pow_succ]
  have h := (D.base.eval_plus hY).unique (i:=1) (j:=0+1)
    (show D.sys.Eval (0+1) (plusP (top m n) Y) (Z*(q • X₀)) by rw [e]; exact hZ.mul hY)
  have hx' : D.ρ a ^ q = D.base.Exp (q • X₀) := by
    rw [D.base.Exp_nsmul (D.family.small_lg D.base a),D.family.Exp_lg]
  exact ⟨_,⟨_,hZ.mul hX⟩,by rw [hx',Base.Exp,add_sub_cancel_left,h,mul_smul_comm]⟩

lemma delta {s : ℕ} {a b : A} (h : ∃ t, p^s • t = b - a) :
    ∃ U, D.layer 1 U ∧ D.T b - D.T a = p^s • U := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨c,ha,hc⟩ := B.inverse a
  have hz : p^s • (t + B.star c t) = op c b := by
    rw [smul_add,← map_nsmul,ht,map_sub]
    rw [B.star_apply,B.star_apply,hc]; abel
  obtain ⟨g,hg⟩ := D.power (op c b) s ⟨_,hz⟩
  obtain ⟨U,hU,hq⟩ := D.scaled_power g (p^s)
  refine ⟨D.ρ a * U, D.product_layer (D.exp_layer a) hU,?_⟩
  have ha' : D.ρ a * D.ρ (op c b) = D.ρ b := by
    rw [← map_mul]
    change D.ρ (op a (op c b)) = _
    rw [← B.assoc,ha,B.idL]
  rw [← D.ρ_sub,← D.ρ_sub,← mul_smul_comm,← hq,← hg,mul_sub,ha',mul_one]
  abel

end LogInput
end
end Flow
