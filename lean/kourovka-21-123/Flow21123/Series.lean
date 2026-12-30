import Flow21123.Correspondence

/-!
# The two series of the group of flows

This file connects the operators `H a` with the displayed series
`W(a) = Σ_j σ_j E_{j,a}(1)` and `V(a,b) = Σ_j σ_j E_{j,a}(b)`, where `j! = p^{s_j} γ_j`,
`σ_j γ_j ≡ 1` and `E_{j,a}` is the composite of `j` multiplications by `a` and `s_j` divisions
by `p`. A term is specified by an arbitrary admissible position of the division and an
arbitrary root (`Allowed`). All choices give the same series. The logarithm has a similar
expansion (`AllowedLog`), which gives explicit formulas for `Ω` and for the pre-Lie product.
-/

namespace Flow
noncomputable section
open Finset
variable {A : Type*} [AddCommGroup A] {p m n : ℕ}

/-- The exponent of `p` in `j!`. -/
def val (p j : ℕ) := padicValNat p j.factorial

/-- `z` is a weighted term of degree `j` with `r j` divisions by `p`. Here `x` is the result of
the first multiplication, after `i` further multiplications a `p^{r j}`-th root `y` is chosen,
and at least `m r(j)` multiplications remain. The unit part of `j!` is on the left. -/
def Allowed (P : Product A) (p m : ℕ) (r : ℕ → ℕ) (a x : A) (j : ℕ) (z : A) : Prop :=
  ∃ (i : ℕ) (y : A), i + m * r j ≤ j-1 ∧ p^r j • y = (P.L a ^ i) x ∧
    (j.factorial / p^val p j) • z = (P.L a ^ (j-1-i)) y

/-- `W` and `V` are the sums of two series whose terms are chosen separately for each input and
each degree, with `r j` divisions in the first and `t j` divisions in the second one. -/
def Flexible (P : Product A) (p m : ℕ) (r t : ℕ → ℕ) (W : A → A) (V : A → A → A) : Prop :=
  ∃ (B : A → ℕ → A) (C : A → A → ℕ → A),
    (∀ a j, 0 < j → Allowed P p m r a a j (B a j)) ∧
    (∀ a b j, 0 < j → Allowed P p m t a (P.L a b) j (C a b j)) ∧
    ∃ N, ∀ k ≥ N, ∀ a b, (∑ i ∈ range k, B a (i+1)) = W a ∧ (∑ i ∈ range k, C a b (i+1)) = V a b

/-- A weighted term of degree `j` of the logarithm of an additive map `T`. -/
def AllowedLog (T : Module.End ℤ A) (p m : ℕ) (x : A) (j : ℕ) (z : A) : Prop :=
  ∃ (i : ℕ) (y : A), i + m * padicValNat p j ≤ j-1 ∧ p^padicValNat p j • y = (T^i) x ∧
    (j / p^padicValNat p j) • z = (-1:ℤ)^(j-1) • (T^(j-1-i)) y

section terms
variable (B : Base (Space A p n) p m n) {U : EndZ (Space A p n)} {T : Module.End ℤ A}

lemma pow_vec (hU : ∀ x, U (0,x) = (0,T x)) (k : ℕ) (x : A) : (U^k) (0,x) = (0,(T^k) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Module.End.mul_apply,ih,hU,pow_succ',Module.End.mul_apply]
lemma pow_first (hU : ∀ x, U (0,x) = (0,T x)) {w : Space A p n} {x : A} (hw : U w = (0,x)) (k : ℕ) :
    (U^(k+1)) w = (0,(T^k) x) := by
  rw [pow_succ,Module.End.mul_apply,hw,pow_vec hU]

include B in
lemma unit_cancel {d : ℕ} (hd : 0 < d) {x y : Space A p n}
    (h : (d/p^padicValNat p d) • x = (d/p^padicValNat p d) • y) : x = y := by
  haveI : Fact p.Prime := ⟨B.prime⟩
  have hc : (d/p^padicValNat p d).Coprime (p^n) := by
    refine Nat.Coprime.pow_right n (Nat.Coprime.symm ?_)
    rw [B.prime.coprime_iff_not_dvd,Nat.dvd_div_iff_mul_dvd pow_padicValNat_dvd,← pow_succ]
    exact pow_succ_padicValNat_not_dvd hd.ne'
  rw [← sub_eq_zero] at h ⊢
  rw [← smul_sub] at h
  have h1 : addOrderOf (x-y) ∣ d/p^padicValNat p d := addOrderOf_dvd_of_nsmul_eq_zero h
  have h2 : addOrderOf (x-y) ∣ p^n := addOrderOf_dvd_of_nsmul_eq_zero (B.exponent _)
  have h3 : addOrderOf (x-y) = 1 := Nat.eq_one_of_dvd_coprimes hc h1 h2
  exact AddMonoid.addOrderOf_eq_one_iff.mp h3

/-- The value of `d⁻¹ U^j` at `w` computed on the component `A`. -/
lemma term_vec (h : Small p m U) (hU : ∀ x, U (0,x) = (0,T x)) {d j : ℕ} (hd : 0 < d) (hj : 0 < j)
    (hdj : 2*(m*padicValNat p d) ≤ j) {Y : EndZ (Space A p n)} {k : ℕ}
    (hY : (B.sys1 U h).Eval k ((d:ℚ)⁻¹ • (X ())^j) Y) {w : Space A p n} {x : A} (hw : U w = (0,x))
    {i : ℕ} {y z : A} (hi : i + m*padicValNat p d ≤ j-1) (hy : p^padicValNat p d • y = (T^i) x)
    (hz : (d/p^padicValNat p d) • z = (T^(j-1-i)) y) : Y w = (0,z) := by
  apply unit_cancel B hd
  rw [B.term_value h hd hdj hY (i:=i+1) (y:=(0,y)) (by omega) (by
    rw [pow_first hU hw,← hy]; ext <;> simp),
    show j-(i+1) = j-1-i by omega,pow_vec hU,← hz]
  ext <;> simp
end terms

lemma two_val {M : Type*} [AddCommGroup M] (B : Base M p m n) {j : ℕ} (hj : 0 < j) :
    2*(m*val p j) ≤ j-1 := by
  have h1 := budget B.prime hj
  have h2 := Nat.mul_le_mul_right (val p j) B.two
  rw [mul_assoc] at h2
  unfold val at *; omega
lemma two_val' {M : Type*} [AddCommGroup M] (B : Base M p m n) {j : ℕ} (hj : 0 < j) :
    2*(m*padicValNat p j) ≤ j-1 := by
  have h1 := Nat.mul_le_mul_left m (val_le B.prime hj)
  have h2 := two_val B hj
  unfold val at h2; omega

namespace Defined
variable {P : Product A} (D : Defined P p m n)

/-- Any allowed terms of the exponential series sum to the operator `H a`. -/
theorem sum_terms {a x : A} {w : Space A p n} (hw : D.Λ a w = (0,x)) {z : ℕ → A}
    (hz : ∀ j, 0 < j → Allowed P p m (val p) a x j (z j)) {N : ℕ} (hN : 2*(m*n) ≤ N) :
    (∑ i ∈ range N, z (i+1)) = (D.H a w).2 - w.2 := by
  have hB := D.base
  have hs := D.small a
  have hX := hB.eval_X (D.Λ a) hs
  choose Y hY using fun i : ℕ => (hB.sys1 (D.Λ a) hs).exists_eval hB.two
    ((Adm.X (p:=p) ()).expTerm hB.prime (Nat.succ_pos i))
  have h1 : hB.plusV (D.Λ a) = ∑ i ∈ range N, Y i :=
    (hB.eval_plus_of hN hX).unique (System.Eval.sum fun i _ => hY i)
  have h2 (i : ℕ) : Y i w = (0,z (i+1)) := by
    obtain ⟨k,y,h3,h4,h5⟩ := hz (i+1) (Nat.succ_pos i)
    exact term_vec hB hs (D.Λ_vec a) (Nat.factorial_pos _) (Nat.succ_pos i)
      ((two_val hB (Nat.succ_pos i)).trans (by omega)) (hY i) hw h3 h4 h5
  rw [H,Base.Exp,LinearMap.add_apply,Module.End.one_apply,Prod.snd_add,add_sub_cancel_left,h1,
    LinearMap.sum_apply,Prod.snd_sum]
  exact sum_congr rfl fun i _ => by rw [h2]

/-- Terms exist in every degree. -/
theorem terms_exist {a x : A} {w : Space A p n} (hw : D.Λ a w = (0,x)) {j : ℕ} (hj : 0 < j) :
    ∃ z, Allowed P p m (val p) a x j z := by
  have hB := D.base
  have hs := D.small a
  have h2 := two_val hB hj
  obtain ⟨Y,hY⟩ := (hB.sys1 (D.Λ a) hs).exists_eval hB.two ((Adm.X (p:=p) ()).expTerm hB.prime hj)
  -- a root at the standard position
  obtain ⟨i,y,h3,h4⟩ : ∃ (i : ℕ) (y : A), i + m*val p j ≤ j-1 ∧ p^val p j • y = (P.L a ^ i) x := by
    by_cases h0 : val p j = 0
    · exact ⟨0,x,by simp [h0],by simp [h0]⟩
    have hpos := Nat.mul_pos D.pos (Nat.pos_of_ne_zero h0)
    have e := (hB.eval_X (D.Λ a) hs).pow (m*val p j)
    obtain ⟨y,hy⟩ := e.deep w
    obtain ⟨k,hk⟩ : ∃ k, m*val p j = k+1 := ⟨m*val p j-1,by omega⟩
    rw [hk,pow_first (D.Λ_vec a) hw] at hy
    exact ⟨k,y.2,by omega,congrArg Prod.snd hy⟩
  refine ⟨(Y w).2,i,y,h3,h4,?_⟩
  have := hB.term_value hs (Nat.factorial_pos j) (h2.trans (by omega)) hY (i:=i+1) (y:=(0,y))
    (x:=w) (by unfold val at h3; omega) (by rw [pow_first (D.Λ_vec a) hw]; exact Prod.ext (by simp) h4)
  rw [show j-(i+1) = j-1-i by omega,pow_vec (D.Λ_vec a)] at this
  exact congrArg Prod.snd this

/-- **Independence of all choices.** Terms exist, and the two series with `v_p(j!)` divisions
in degree `j` have the sums `W` and `V`, whatever roots and positions are used. -/
theorem canonical {W : A → A} {V : A → A → A} :
    Flexible P p m (val p) (val p) W V ↔ W = D.W ∧ V = D.V := by
  have hW (a : A) : (D.H a (pt A p n)).2 - (pt A p n).2 = D.W a := sub_zero _
  have hV (a b : A) : (D.H a (0,b)).2 - ((0,b) : Space A p n).2 = D.V a b := rfl
  constructor
  · rintro ⟨B,C,hB,hC,N,hN⟩
    have h (a b : A) := hN (max N (2*(m*n))) (le_max_left _ _) a b
    constructor
    · funext a
      rw [← (h a a).1,D.sum_terms (D.Λ_pt a) (hB a) (le_max_right _ _),hW]
    · funext a b
      rw [← (h a b).2,D.sum_terms (D.Λ_vec a b) (hC a b) (le_max_right _ _),hV]
  · rintro ⟨rfl,rfl⟩
    have h1 (a : A) : ∀ j, ∃ z, 0 < j → Allowed P p m (val p) a a j z := fun j => by
      by_cases hj : 0 < j
      · obtain ⟨z,hz⟩ := D.terms_exist (D.Λ_pt a) hj
        exact ⟨z,fun _ => hz⟩
      · exact ⟨0,fun h => absurd h hj⟩
    have h2 (a b : A) : ∀ j, ∃ z, 0 < j → Allowed P p m (val p) a (P.L a b) j z := fun j => by
      by_cases hj : 0 < j
      · obtain ⟨z,hz⟩ := D.terms_exist (D.Λ_vec a b) hj
        exact ⟨z,fun _ => hz⟩
      · exact ⟨0,fun h => absurd h hj⟩
    choose B hB using h1
    choose C hC using h2
    exact ⟨B,C,hB,hC,2*(m*n),fun k hk a b =>
      ⟨by rw [D.sum_terms (D.Λ_pt a) (hB a) hk,hW],
       by rw [D.sum_terms (D.Λ_vec a b) (hC a b) hk,hV]⟩⟩

/-- An element with `a · a = 0` is fixed by the orbit map. -/
lemma W_fixed {a : A} (h : P.L a a = 0) : D.W a = a := by
  have hB := D.base
  have hz : ∀ j, 0 < j → Allowed P p m (val p) a a j (if j = 1 then a else 0) := by
    intro j hj
    split
    · rename_i h1
      subst h1
      exact ⟨0,a,by simp [val],by simp [val],by simp [val]⟩
    · rename_i h1
      have h2 := two_val hB hj
      refine ⟨1,0,?_,by rw [pow_one,h,smul_zero],by rw [smul_zero,map_zero]⟩
      rcases Nat.eq_zero_or_pos (val p j) with h0|h0
      · rw [h0]; omega
      · have := Nat.mul_pos D.pos h0; omega
  have := D.sum_terms (D.Λ_pt a) hz (N:=2*(m*n)+1) (by omega)
  rw [show (pt A p n).2 = 0 from rfl,sub_zero] at this
  rw [W,← this,sum_eq_single 0]
  · simp
  · intro i _ hi; rw [if_neg (by omega)]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

end Defined

/-! ## The logarithmic series -/

section
variable (hB : Base (Space A p n) p m n) {U : EndZ (Space A p n)}
  {T : EndZ A} (hs : Small p m U) (hv : ∀ x, U (0,x) = (0,T x))
  {w : Space A p n} {x : A} (hw : U w = (0,x))

include hB hs hv hw

/-- Logarithms have terms in every degree before any closure argument. -/
theorem log_term {j : ℕ} (hj : 0 < j) :
    ∃ z, AllowedLog T p m x j z := by
  have h2 := two_val' hB hj
  have adm : Adm p 0 (((j:ℕ):ℚ)⁻¹ • (X ())^j : Poly Unit) := by
    have := (Adm.X (p:=p) ()).pow j
    rw [one_mul] at this
    refine this.scale (Zp.recip hB.prime hj.ne') ?_
    have h1 := Nat.mul_le_mul_left (p-1) (val_le hB.prime hj)
    have h3 := budget hB.prime hj
    omega
  obtain ⟨Y,hY⟩ := (hB.sys1 U hs).exists_eval hB.two adm
  -- a root at the standard position
  obtain ⟨i,y,h3,h4⟩ : ∃ (i : ℕ) (y : A), i + m*padicValNat p j ≤ j-1 ∧ p^padicValNat p j • y = (T ^ i) x := by
    by_cases h0 : padicValNat p j = 0
    · exact ⟨0,x,by simp [h0],by simp [h0]⟩
    have hpos := Nat.mul_pos hB.pos (Nat.pos_of_ne_zero h0)
    have e := (hB.eval_X U hs).pow (m*padicValNat p j)
    obtain ⟨y,hy⟩ := e.deep w
    obtain ⟨k,hk⟩ : ∃ k, m*padicValNat p j = k+1 := ⟨m*padicValNat p j-1,by omega⟩
    rw [hk,pow_first hv hw] at hy
    exact ⟨k,y.2,by omega,congrArg Prod.snd hy⟩
  refine ⟨(-1:ℤ)^(j-1) • (Y w).2,i,y,h3,h4,?_⟩
  have := hB.term_value hs (hj) (h2.trans (by omega)) hY (i:=i+1) (y:=(0,y))
    (x:=w) (by omega) (by rw [pow_first hv hw]; exact Prod.ext (by simp) h4)
  rw [show j-(i+1) = j-1-i by omega,pow_vec hv] at this
  rw [smul_comm]
  exact congrArg (fun v : Space A p n => (-1:ℤ)^(j-1) • v.2) this

theorem log_sum {z : ℕ → A}
    (hz : ∀ j, 0 < j → AllowedLog T p m x j (z j)) {N : ℕ} (hN : 2*(m*n) ≤ N) :
    (∑ i ∈ range N, z (i+1)) = (hB.logV U w).2 := by
  have hX := hB.eval_X U hs
  have hadm (i : ℕ) : Adm p 0 (((i+1:ℕ):ℚ)⁻¹ • (X ())^(i+1) : Poly Unit) := by
    have := (Adm.X (p:=p) ()).pow (i+1)
    rw [one_mul] at this
    refine this.scale (Zp.recip hB.prime (Nat.succ_ne_zero i)) ?_
    have h1 := Nat.mul_le_mul_left (p-1) (val_le hB.prime (Nat.succ_pos i))
    have h2 := budget hB.prime (Nat.succ_pos i)
    simp only [Nat.succ_eq_add_one] at h1 h2; omega
  choose Y hY using fun i : ℕ => (hB.sys1 U hs).exists_eval hB.two (hadm i)
  have h1 : hB.logV U = ∑ i ∈ range N, (-1:ℤ)^i • Y i := by
    refine (hB.eval_log_of hN hX).unique (j:=0) (System.Eval.sum fun i _ => ?_)
    have := (hY i).smul_res (d:=(-1)^i) (Res.int _)
    convert this using 1
    rw [logTerm,mul_smul]; push_cast; rfl
  have h2 (i : ℕ) : Y i w = (0,(-1:ℤ)^i • z (i+1)) := by
    obtain ⟨k,y,h3,h4,h5⟩ := hz (i+1) (Nat.succ_pos i)
    refine term_vec hB hs hv (Nat.succ_pos i) (Nat.succ_pos i)
      ((two_val' hB (Nat.succ_pos i)).trans (by omega)) (hY i) hw h3 h4 ?_
    rw [smul_comm,h5,Nat.add_sub_cancel,← mul_smul,← mul_pow]
    simp
  rw [h1,LinearMap.sum_apply,Prod.snd_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply,h2,Prod.smul_snd,← mul_smul,← mul_pow]
  simp

end

namespace BraceSetup
variable {op : A → A → A} {B : IsBrace op} (D : BraceSetup B p m n)

/-- Any allowed terms of the logarithmic series sum to the logarithm. -/
theorem sum_log {a x : A} {w : Space A p n} (hw : D.T a w = (0,x)) {z : ℕ → A}
    (hz : ∀ j, 0 < j → AllowedLog (B.star a) p m x j (z j)) {N : ℕ} (hN : 2*(m*n) ≤ N) :
    (∑ i ∈ range N, z (i+1)) = (D.ℓ a w).2 := by
  exact log_sum D.base (D.small a) (D.T_vec a) hw hz hN

/-- `Ω(a) = Σ_j (-1)^{j-1} j⁻¹ a*(a*(⋯*a))`. -/
theorem Log_series {a : A} {z : ℕ → A} (hz : ∀ j, 0 < j → AllowedLog (B.star a) p m a j (z j))
    {N : ℕ} (hN : 2*(m*n) ≤ N) : (∑ i ∈ range N, z (i+1)) = D.Log a :=
  D.sum_log (D.T_pt a) hz hN

/-- `Ω(a) · b = Σ_j (-1)^{j-1} j⁻¹ a*(a*(⋯*b))`. -/
theorem product_series {a b : A} {z : ℕ → A}
    (hz : ∀ j, 0 < j → AllowedLog (B.star a) p m (B.star a b) j (z j)) {N : ℕ} (hN : 2*(m*n) ≤ N) :
    (∑ i ∈ range N, z (i+1)) = D.product.L (D.Log a) b := by
  rw [D.sum_log (D.T_vec a b) hz hN]
  change _ = (D.M (D.Log a) (0,b)).2
  rw [D.M_of (D.ℓ_pt a)]

end BraceSetup
end
end Flow
