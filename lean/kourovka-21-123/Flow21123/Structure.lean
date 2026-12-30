import Flow21123.Series
import Flow21123.YangBaxter

/-!
# Structure of the brace of a pre-Lie ring

Powers, orders of elements, the socle and the annihilator filtration are read off from the
operators `H a`.
-/

namespace Flow
noncomputable section
open Finset
variable {A : Type*} [AddCommGroup A] {p m n : ℕ}

/-- If the operators of the family `L'` are values of polynomials without constant term in the
operators of `L`, then words of length `i` in `L'` kill what words of length `i` in `L` kill. -/
lemma word_transfer {L L' : A → Module.End ℤ A} (hk : ∀ x : A, p^n • x = 0)
    {S : System A (Space A p n) p m n} (hS : ∀ a, S.L a = aff hk a (L a)) {f : A → Poly A}
    (hf : ∀ a, S.Eval 1 (f a) (aff hk a (L' a))) {i : ℕ} {x : A}
    (h : ∀ w : List A, w.length = i → word L w x = 0) :
    ∀ w : List A, w.length = i → word L' w x = 0 := by
  intro w hw
  have hE (v : FreeMonoid A) : S.E v = (v.toList.map fun a => aff hk a (L a)).prod := by
    induction v using FreeMonoid.recOn with
    | h0 => simp
    | ih a v ih => rw [map_mul,ih,show S.E (FreeMonoid.of a) = _ from hS a]; rfl
  have h1 := System.eval_lift hf (FreeMonoid.ofList w)
  have h2 := h1.annihilate (x:=(0,x)) fun v hv => by
    rw [hE,prod_vec,h v.toList (hv.trans hw)]; rfl
  rw [FreeMonoid.lift_apply] at h2
  have h3 := prod_vec (L:=L') hk (n:=n) (p:=p) w x
  exact congrArg Prod.snd (h3.symm.trans h2)

namespace Setup
open Defined
variable {P : Product A} (D : Setup P p m n)

lemma aff_star (a : A) : aff D.exponent a (D.brace.star a) = D.base.plusV (D.Λ (D.Ω a)) := by
  haveI := D.ne
  have h : D.base.plusV (D.Λ (D.Ω a)) = D.Φ a - 1 := by rw [Φ,H,Base.Exp,add_sub_cancel_left]
  rw [h]
  refine space_ext ?_ fun x => ?_
  · rw [aff_pt,LinearMap.sub_apply,Φ_pt]
    exact Prod.ext (by simp [pt]) (by simp [pt])
  · rw [aff_vec,LinearMap.sub_apply,Φ_vec,Module.End.one_apply,IsBrace.star_apply]
    exact Prod.ext (by simp) (by simp)

/-- **The annihilator filtrations coincide.** An element is killed by all products of `i` left
multiplications of the pre-Lie ring if and only if it is killed by all products of `i` maps
`x ↦ a * x` of the brace. -/
theorem same_layers (i : ℕ) (x : A) :
    (∀ w : List A, w.length = i → word P.L w x = 0) ↔
      ∀ w : List A, w.length = i → word D.brace.star w x = 0 := by
  have ev (a : A) : D.S.Eval 1 (plusP (top m n) (X (D.Ω a))) (aff D.exponent a (D.brace.star a)) := by
    rw [aff_star]; exact D.base.eval_plus (D.eval_X _)
  constructor
  · exact word_transfer D.exponent (fun a => D.base.sys_letter D.smallSet D.Λ _ a) ev
  · let S := D.S.derive (fun a : A => plusP (top m n) (X (D.Ω a))) _ ev
    refine word_transfer (S:=S) (f:=fun a => logP (top m n) (X (D.W a))) D.exponent
      (System.derive_letter ev) fun a => ?_
    have h1 : S.Eval 1 (X (D.W a)) (D.base.plusV (D.Λ a)) := by
      have := S.letter (D.W a)
      rwa [show S.E (FreeMonoid.of (D.W a)) = _ from System.derive_letter ev _,aff_star,
        D.Ω_left a] at this
    have := D.base.eval_log h1
    rwa [D.base.log_plus (D.small a)] at this

/-! ### Powers and orders -/

lemma Φ_W (a : A) : D.Φ (D.W a) = D.H a := by rw [Φ,D.Ω_left]
lemma Φ_apply (a x : A) : D.Φ a (1,x) = (1,D.op a x) := by
  rw [show ((1,x) : Space A p n) = pt A p n + (0,x) by ext <;> simp [pt],map_add,Φ_pt,Φ_vec]
  ext <;> simp

/-- `W(k a) ∘ x` is obtained by applying `W(a) ∘ -` to `x` exactly `k` times. -/
theorem powers (a x : A) (k : ℕ) : D.op (D.W (k • a)) x = (D.op (D.W a))^[k] x := by
  have h (k : ℕ) : (D.H a ^ k) (1,x) = (1,(D.op (D.W a))^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply,ih,← Φ_W,Φ_apply,Function.iterate_succ_apply']
  have := h k
  rw [← H_nsmul,← Φ_W,Φ_apply] at this
  exact congrArg Prod.snd this
lemma W_zero : D.W 0 = 0 := by rw [W,H_zero]; rfl

/-- `W` is a homomorphism on cyclic subgroups. -/
theorem cyclic (a : A) (i j : ℕ) : D.op (D.W (i • a)) (D.W (j • a)) = D.W ((i+j) • a) := by
  have h : ∀ k, (D.op (D.W a))^[k] 0 = D.W (k • a) := fun k => by
    rw [← powers]; exact D.brace.idR _
  rw [powers,← h j,← Function.iterate_add_apply,h]

/-- **Every element has the same additive and multiplicative order.** -/
theorem same_order (x : A) (k : ℕ) : (D.op x)^[k] 0 = 0 ↔ k • x = 0 := by
  have h1 : (D.op x)^[k] 0 = D.W (k • D.Ω x) := by
    have := D.powers (D.Ω x) 0 k
    rw [D.Ω_right x] at this
    rw [← this]; exact D.brace.idR _
  have h2 : D.W (k • D.Ω x) = 0 ↔ k • D.Ω x = 0 :=
    ⟨fun h => D.W_inj (h.trans D.W_zero.symm),fun h => by rw [h,D.W_zero]⟩
  have h3 := D.fixed (D.Ω x) (k • pt A p n)
  have e1 : D.H (D.Ω x) (k • pt A p n) = k • pt A p n + (0,k • x) := by
    rw [map_nsmul,H_pt,D.Ω_right x]; ext <;> simp [pt]
  have e2 : D.Λ (D.Ω x) (k • pt A p n) = (0,k • D.Ω x) := by
    rw [map_nsmul,Λ_pt]; ext <;> simp
  rw [e1,e2,add_eq_left] at h3
  rw [h1,h2]
  constructor
  · intro h; exact congrArg Prod.snd (h3.mpr (by rw [h]; rfl))
  · intro h; exact congrArg Prod.snd (h3.mp (by rw [h]; rfl))

/-! ### The socle -/

/-- The socle of the brace is the set of elements acting trivially in the pre-Lie ring. -/
theorem socle (a : A) : (∀ x, D.brace.star a x = 0) ↔ ∀ x, P.L a x = 0 := by
  have hv (x : A) : D.brace.star a x = 0 ↔ P.L (D.Ω a) x = 0 := by rw [star_eq,D.V_zero]
  simp_rw [hv]
  constructor
  · intro h
    have h1 := D.W_fixed (h (D.Ω a))
    rw [D.Ω_right a] at h1
    rwa [← h1] at h
  · intro h
    have h1 := D.W_fixed (h a)
    have h2 := D.Ω_left a
    rw [h1] at h2
    rwa [h2]

end Setup
end
end Flow
