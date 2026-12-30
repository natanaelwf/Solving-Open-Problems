import Flow21123.Series

/-!
# Pre-Lie rings presented by a lattice

Let `V` be a rational vector space with a bilinear product, `Λ ⊆ V` a `ℤ_(p)`-lattice closed under
the product and `I` an ideal of `Λ`. If the pre-Lie identity holds modulo `I` and the length
conditions hold for `Λ` and `I`, the quotient `Λ/I` satisfies the hypotheses `Defined`, and its two
series are the classes of the usual rational series computed in `V`.
-/

namespace Flow
noncomputable section
open Finset

/-- A lattice presentation of a pre-Lie ring with the two length conditions. -/
structure Model (p m n : ℕ) (V : Type*) [AddCommGroup V] [Module ℚ V] where
  μ : V →ₗ[ℚ] Module.End ℚ V
  Λ : AddSubgroup V
  I : AddSubgroup V
  le : I ≤ Λ
  smul_mem : ∀ {c : ℚ} {v : V}, c ∈ Zp p → v ∈ Λ → c • v ∈ Λ
  mul_mem : ∀ {a b : V}, a ∈ Λ → b ∈ Λ → μ a b ∈ Λ
  mul_right : ∀ {a b : V}, a ∈ Λ → b ∈ I → μ a b ∈ I
  mul_left : ∀ {a b : V}, a ∈ I → b ∈ Λ → μ a b ∈ I
  symm : ∀ {a b c : V}, a ∈ Λ → b ∈ Λ → c ∈ Λ →
    (μ (μ a b) c - μ a (μ b c)) - (μ (μ b a) c - μ b (μ a c)) ∈ I
  range : ∀ (w : List V) (v : V), w.length + 1 = m → (∀ a ∈ w, a ∈ Λ) → v ∈ Λ →
    (p:ℚ)⁻¹ • (w.map μ).prod v ∈ Λ
  torsion : ∀ (w : List V) (v : V), w.length = m → (∀ a ∈ w, a ∈ Λ) → v ∈ Λ → p • v ∈ I →
    (w.map μ).prod v ∈ I
  exponent : ∀ v ∈ Λ, p^n • v ∈ I

namespace Model
variable {p m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V] (M : Model p m n V)

/-- The quotient `Λ/I`. -/
abbrev Ring := M.Λ ⧸ M.I.addSubgroupOf M.Λ

open Classical in
/-- The class of an element of `Λ`, extended by zero. -/
def cls (v : V) : M.Ring := if h : v ∈ M.Λ then QuotientAddGroup.mk ⟨v,h⟩ else 0

variable {M}
lemma cls_of {v : V} (h : v ∈ M.Λ) : M.cls v = QuotientAddGroup.mk ⟨v,h⟩ := dif_pos h
lemma surj (x : M.Ring) : ∃ v ∈ M.Λ, M.cls v = x := by
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨v.1,v.2,cls_of v.2⟩
lemma cls_add {a b : V} (ha : a ∈ M.Λ) (hb : b ∈ M.Λ) : M.cls (a+b) = M.cls a + M.cls b := by
  rw [cls_of ha,cls_of hb,cls_of (add_mem ha hb)]; rfl
lemma cls_sub {a b : V} (ha : a ∈ M.Λ) (hb : b ∈ M.Λ) : M.cls (a-b) = M.cls a - M.cls b := by
  rw [cls_of ha,cls_of hb,cls_of (sub_mem ha hb)]; rfl
lemma cls_eq_zero {a : V} (ha : a ∈ M.Λ) : M.cls a = 0 ↔ a ∈ M.I := by
  rw [cls_of ha,QuotientAddGroup.eq_zero_iff]; rfl
lemma cls_eq {a b : V} (ha : a ∈ M.Λ) (hb : b ∈ M.Λ) : M.cls a = M.cls b ↔ a - b ∈ M.I := by
  rw [← sub_eq_zero,← cls_sub ha hb,cls_eq_zero (sub_mem ha hb)]
lemma cls_zero : M.cls 0 = 0 := (cls_eq_zero (zero_mem _)).mpr (zero_mem _)
lemma nsmul_mem' {a : V} (ha : a ∈ M.Λ) (k : ℕ) : k • a ∈ M.Λ := nsmul_mem ha k
lemma cls_nsmul {a : V} (ha : a ∈ M.Λ) (k : ℕ) : M.cls (k • a) = k • M.cls a := by
  induction k with
  | zero => rw [zero_smul,zero_smul,cls_zero]
  | succ k ih => rw [succ_nsmul,succ_nsmul,cls_add (nsmul_mem' ha k) ha,ih]
lemma cls_sum {ι : Type*} (s : Finset ι) {f : ι → V} (h : ∀ i ∈ s, f i ∈ M.Λ) :
    M.cls (∑ i ∈ s, f i) = ∑ i ∈ s, M.cls (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cls_zero]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,cls_add (h i (mem_insert_self _ _))
      (sum_mem fun j hj => h j (mem_insert_of_mem hj)),ih fun j hj => h j (mem_insert_of_mem hj)]

variable (M) in
/-- The product of `Λ/I`. -/
def op (x y : M.Ring) : M.Ring := M.cls (M.μ (surj x).choose (surj y).choose)
lemma op_cls {a b : V} (ha : a ∈ M.Λ) (hb : b ∈ M.Λ) : M.op (M.cls a) (M.cls b) = M.cls (M.μ a b) := by
  obtain ⟨h1,h2⟩ := (surj (M.cls a)).choose_spec
  obtain ⟨h3,h4⟩ := (surj (M.cls b)).choose_spec
  rw [op,cls_eq (M.mul_mem h1 h3) (M.mul_mem ha hb)]
  rw [cls_eq h1 ha] at h2
  rw [cls_eq h3 hb] at h4
  have := add_mem (M.mul_left h2 h3) (M.mul_right ha h4)
  convert this using 1
  rw [map_sub,map_sub,LinearMap.sub_apply]; abel

variable (M) in
/-- The pre-Lie ring `Λ/I`. -/
def product : Product M.Ring := ofProduct M.op
  (fun x y z => by
    obtain ⟨a,ha,rfl⟩ := surj x; obtain ⟨b,hb,rfl⟩ := surj y; obtain ⟨c,hc,rfl⟩ := surj z
    rw [← cls_add ha hb,op_cls (add_mem ha hb) hc,op_cls ha hc,op_cls hb hc,map_add,
      LinearMap.add_apply,cls_add (M.mul_mem ha hc) (M.mul_mem hb hc)])
  (fun x y z => by
    obtain ⟨a,ha,rfl⟩ := surj x; obtain ⟨b,hb,rfl⟩ := surj y; obtain ⟨c,hc,rfl⟩ := surj z
    rw [← cls_add hb hc,op_cls ha (add_mem hb hc),op_cls ha hc,op_cls ha hb,map_add,
      cls_add (M.mul_mem ha hb) (M.mul_mem ha hc)])
  (fun x y z => by
    obtain ⟨a,ha,rfl⟩ := surj x; obtain ⟨b,hb,rfl⟩ := surj y; obtain ⟨c,hc,rfl⟩ := surj z
    have h1 := M.mul_mem ha hb
    have h2 := M.mul_mem hb hc
    have h3 := M.mul_mem hb ha
    have h4 := M.mul_mem ha hc
    rw [op_cls ha hb,op_cls hb hc,op_cls hb ha,op_cls ha hc,op_cls h1 hc,op_cls ha h2,op_cls h3 hc,
      op_cls hb h4,← cls_sub (M.mul_mem h1 hc) (M.mul_mem ha h2),
      ← cls_sub (M.mul_mem h3 hc) (M.mul_mem hb h4),
      cls_eq (sub_mem (M.mul_mem h1 hc) (M.mul_mem ha h2))
        (sub_mem (M.mul_mem h3 hc) (M.mul_mem hb h4))]
    exact M.symm ha hb hc)

lemma product_cls {a b : V} (ha : a ∈ M.Λ) (hb : b ∈ M.Λ) :
    M.product.L (M.cls a) (M.cls b) = M.cls (M.μ a b) := op_cls ha hb

lemma word_mem {w : List V} (hw : ∀ a ∈ w, a ∈ M.Λ) {v : V} (hv : v ∈ M.Λ) :
    (w.map M.μ).prod v ∈ M.Λ := by
  induction w with
  | nil => exact hv
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply]
    exact M.mul_mem (hw a (by simp)) (ih fun b hb => hw b (by simp [hb]))
lemma word_cls {w : List V} (hw : ∀ a ∈ w, a ∈ M.Λ) {v : V} (hv : v ∈ M.Λ) :
    word M.product.L (w.map M.cls) (M.cls v) = M.cls ((w.map M.μ).prod v) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : ∀ b ∈ w, b ∈ M.Λ := fun b hb => hw b (by simp [hb])
    rw [List.map_cons,word_cons,Module.End.mul_apply,ih h,product_cls (hw a (by simp)) (word_mem h hv),
      List.map_cons,List.prod_cons,Module.End.mul_apply]
lemma list_surj (w : List M.Ring) : ∃ u : List V, (∀ a ∈ u, a ∈ M.Λ) ∧ u.map M.cls = w := by
  induction w with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x w ih =>
    obtain ⟨u,hu,rfl⟩ := ih
    obtain ⟨a,ha,rfl⟩ := surj x
    exact ⟨a::u,by simpa using ⟨ha,hu⟩,rfl⟩

/-- `Λ/I` satisfies the hypotheses of the group of flows. -/
theorem defined (hp : p.Prime) (hm : 1 ≤ m) (h2 : 2*m ≤ p-1) : Defined M.product p m n where
  prime := hp
  pos := hm
  two := h2
  exponent x := by
    obtain ⟨a,ha,rfl⟩ := surj x
    rw [← cls_nsmul ha,cls_eq_zero (nsmul_mem' ha _)]
    exact M.exponent a ha
  bounds := by
    rw [bounds_iff hm]
    constructor
    · intro w x hw
      obtain ⟨u,hu,rfl⟩ := list_surj w
      obtain ⟨a,ha,rfl⟩ := surj x
      have h := M.range u a (by simpa using hw) hu ha
      refine ⟨M.cls ((p:ℚ)⁻¹ • (u.map M.μ).prod a),?_⟩
      rw [word_cls hu ha,← cls_nsmul h]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero),one_smul]
    · intro w x hw hx
      obtain ⟨u,hu,rfl⟩ := list_surj w
      obtain ⟨a,ha,rfl⟩ := surj x
      rw [← cls_nsmul ha,cls_eq_zero (nsmul_mem' ha _)] at hx
      rw [word_cls hu ha,cls_eq_zero (word_mem hu ha)]
      exact M.torsion u a (by simpa using hw) hu ha hx

/-! ### The series -/

lemma pow_mem {a x : V} (ha : a ∈ M.Λ) (hx : x ∈ M.Λ) (i : ℕ) : (M.μ a ^ i) x ∈ M.Λ := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [pow_succ',Module.End.mul_apply]; exact M.mul_mem ha ih
lemma pow_cls {a x : V} (ha : a ∈ M.Λ) (hx : x ∈ M.Λ) (i : ℕ) :
    (M.product.L (M.cls a) ^ i) (M.cls x) = M.cls ((M.μ a ^ i) x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ',Module.End.mul_apply,ih,product_cls ha (pow_mem ha hx i),pow_succ',
      Module.End.mul_apply]
lemma root_mem (hm : 1 ≤ m) {a x : V} (ha : a ∈ M.Λ) (hx : x ∈ M.Λ) (s : ℕ) :
    ((p:ℚ)^s)⁻¹ • (M.μ a ^ ((m-1)*s)) x ∈ M.Λ := by
  induction s with
  | zero => simpa using hx
  | succ s ih =>
    have := M.range (List.replicate (m-1) a) _ (by rw [List.length_replicate]; omega)
      (fun b hb => by rw [List.eq_of_mem_replicate hb]; exact ha) ih
    rw [List.map_replicate,List.prod_replicate,map_smul,smul_smul,← Module.End.mul_apply,← pow_add] at this
    convert this using 2
    · rw [pow_succ,mul_inv]; ring
    · rw [Nat.mul_succ,add_comm]

variable (M) in
/-- The rational series `Σ_{j<N} μ(a)^j x / (j+1)!`. -/
def ser (N : ℕ) (a x : V) : V := ∑ j ∈ Finset.range N, ((j+1).factorial:ℚ)⁻¹ • (M.μ a ^ j) x

lemma term_mem (hp : p.Prime) (hm : 1 ≤ m) (h2 : 2*m ≤ p-1) {a x : V} (ha : a ∈ M.Λ) (hx : x ∈ M.Λ)
    (j : ℕ) : ((j+1).factorial:ℚ)⁻¹ • (M.μ a ^ j) x ∈ M.Λ ∧
      Allowed M.product p m (val p) (M.cls a) (M.cls x) (j+1)
        (M.cls (((j+1).factorial:ℚ)⁻¹ • (M.μ a ^ j) x)) := by
  set s := val p (j+1) with hs
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hf : ((j+1).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h1 : 2*(m*s) ≤ j := two_val (M.defined hp hm h2).toBase (Nat.succ_pos j)
  have h3 : (m-1)*s ≤ m*s := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hr := root_mem hm ha hx s
  have e : (M.μ a ^ (j-(m-1)*s)) (((p:ℚ)^s)⁻¹ • (M.μ a ^ ((m-1)*s)) x) =
      ((p:ℚ)^s)⁻¹ • (M.μ a ^ j) x := by
    rw [map_smul,← Module.End.mul_apply,← pow_add]; congr 3; omega
  have hz : ((j+1).factorial:ℚ)⁻¹ • (M.μ a ^ j) x ∈ M.Λ := by
    have h4 := M.smul_mem (Zp.recip hp (Nat.factorial_ne_zero (j+1))) (pow_mem ha hr (j-(m-1)*s))
    rw [e,smul_smul] at h4
    convert h4 using 2
    change _ = (p:ℚ)^s * _ * _
    field_simp
  refine ⟨hz,(m-1)*s,M.cls (((p:ℚ)^s)⁻¹ • (M.μ a ^ ((m-1)*s)) x),?_,?_,?_⟩
  · rw [← hs]; omega
  · rw [← cls_nsmul hr,pow_cls ha hx]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,Nat.cast_pow,mul_inv_cancel₀ (pow_ne_zero _ hp0),one_smul]
  · rw [← cls_nsmul hz,pow_cls ha hr,show j+1-1-(m-1)*s = j-(m-1)*s by omega,e]
    congr 1
    have hd : p^val p (j+1) ∣ (j+1).factorial := pow_padicValNat_dvd
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,Nat.cast_div hd (by push_cast; exact pow_ne_zero _ hp0)]
    congr 1
    push_cast
    change _ / (p:ℚ)^s * _ = _
    field_simp

lemma ser_mem (hp : p.Prime) (hm : 1 ≤ m) (h2 : 2*m ≤ p-1) {a x : V} (ha : a ∈ M.Λ) (hx : x ∈ M.Λ)
    (N : ℕ) : M.ser N a x ∈ M.Λ := sum_mem fun j _ => (term_mem hp hm h2 ha hx j).1

/-- The orbit map of `Λ/I` is given by the rational series. -/
theorem W_cls (D : Defined M.product p m n) {a : V} (ha : a ∈ M.Λ) {N : ℕ} (hN : 2*(m*n) ≤ N) :
    D.W (M.cls a) = M.cls (M.ser N a a) := by
  have h := D.sum_terms (D.Λ_pt (M.cls a)) (z := fun j => M.cls (((j-1+1).factorial:ℚ)⁻¹ •
    (M.μ a ^ (j-1)) a)) (fun j hj => by
      obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
      exact (term_mem D.prime D.pos D.two ha ha i).2) hN
  rw [show (pt M.Ring p n).2 = 0 from rfl,sub_zero] at h
  rw [Defined.W,← h,ser,cls_sum _ fun j _ => (term_mem D.prime D.pos D.two ha ha j).1]
  rfl

/-- The action of `Λ/I` is given by the rational series. -/
theorem V_cls (D : Defined M.product p m n) {a b : V} (ha : a ∈ M.Λ) (hb : b ∈ M.Λ) {N : ℕ}
    (hN : 2*(m*n) ≤ N) : D.V (M.cls a) (M.cls b) = M.cls (M.ser N a (M.μ a b)) := by
  have hx := M.mul_mem ha hb
  have h := D.sum_terms (w := (0,M.cls b)) (x := M.cls (M.μ a b))
    (by rw [D.Λ_vec,product_cls ha hb]) (z := fun j => M.cls (((j-1+1).factorial:ℚ)⁻¹ •
    (M.μ a ^ (j-1)) (M.μ a b))) (fun j hj => by
      obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
      exact (term_mem D.prime D.pos D.two ha hx i).2) hN
  rw [Defined.V,← h,ser,cls_sum _ fun j _ => (term_mem D.prime D.pos D.two ha hx j).1]
  rfl

/-- The orbit map is injective when the product raises a filtration that ends in `I`. -/
theorem W_inj (D : Defined M.product p m n) (F : ℕ → Submodule ℚ V) (h0 : F 0 = ⊤)
    (hanti : ∀ d, F (d+1) ≤ F d) (hl : ∀ d a b, a ∈ F d → M.μ a b ∈ F (d+1))
    (hr : ∀ d a b, b ∈ F d → M.μ a b ∈ F (d+1)) {T : ℕ} (hT : ∀ v ∈ F T, v ∈ M.I) :
    Function.Injective D.W := by
  intro x y hxy
  obtain ⟨a,ha,rfl⟩ := surj x
  obtain ⟨b,hb,rfl⟩ := surj y
  set N := 2*(m*n)+1 with hN
  -- the series is the identity up to the next step of the filtration
  have key (d : ℕ) (u v : V) (h : u - v ∈ F d) : M.ser N u u - M.ser N v v - (u-v) ∈ F (d+1) := by
    have hj (j : ℕ) : (M.μ u ^ (j+1)) u - (M.μ v ^ (j+1)) v ∈ F (d+1) := by
      have aux (j : ℕ) : (M.μ u ^ j) u - (M.μ v ^ j) v ∈ F d → 
          (M.μ u ^ (j+1)) u - (M.μ v ^ (j+1)) v ∈ F (d+1) := by
        intro h1
        have e : (M.μ u ^ (j+1)) u - (M.μ v ^ (j+1)) v =
            M.μ u ((M.μ u ^ j) u - (M.μ v ^ j) v) + M.μ (u-v) ((M.μ v ^ j) v) := by
          rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,map_sub,map_sub,
            LinearMap.sub_apply]; abel
        rw [e]; exact add_mem (hr _ _ _ h1) (hl _ _ _ h)
      induction j with
      | zero => exact aux 0 h
      | succ j ih => exact aux (j+1) (hanti d ih)
    have e : M.ser N u u - M.ser N v v - (u-v) = ∑ j ∈ Finset.range (2*(m*n)),
        ((j+1+1).factorial:ℚ)⁻¹ • ((M.μ u ^ (j+1)) u - (M.μ v ^ (j+1)) v) := by
      rw [ser,ser,hN,sum_range_succ',sum_range_succ']
      simp only [smul_sub,sum_sub_distrib,zero_add,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,
        pow_zero,Module.End.one_apply]
      abel
    rw [e]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (hj j)
  have step (d : ℕ) : ∃ i ∈ M.I, a - b - i ∈ F d := by
    induction d with
    | zero => exact ⟨0,zero_mem _,by rw [h0]; trivial⟩
    | succ d ih =>
      obtain ⟨i,hi,h1⟩ := ih
      have hb' := add_mem hb (M.le hi)
      have h2 : M.cls (b+i) = M.cls b := by rw [cls_eq hb' hb]; simpa using hi
      have hN' : 2*(m*n) ≤ N := by omega
      rw [← h2,W_cls D ha hN',W_cls D hb' hN',
        cls_eq (ser_mem D.prime D.pos D.two ha ha _) (ser_mem D.prime D.pos D.two hb' hb' _)] at hxy
      refine ⟨i + (M.ser N a a - M.ser N (b+i) (b+i)),add_mem hi hxy,?_⟩
      have h3 := key d a (b+i) (by convert h1 using 1; abel)
      convert neg_mem h3 using 1; abel
  obtain ⟨i,hi,h1⟩ := step T
  rw [cls_eq ha hb]
  convert add_mem (hT _ h1) hi using 1; abel

end Model
end
end Flow
