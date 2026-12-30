import Flow21123.Gap

/-! # The logarithmic translation can still be a permutation -/
namespace Flow.Obstruction
noncomputable section

variable {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (h1 : 2*k+5 ≤ p) (h2 : p ≤ 3*k+4)

def tail (p k : ℕ) (a : V) := (p.factorial:ℚ)⁻¹ • (μ k a ^ (p-1)) a

include h1 in
lemma after_last (a : V) (j : ℕ) (hj : p ≤ j) (i : Ix) (n : ℕ) (hn : n < cut p k i) :
    (μ k a ^ j) a i n = 0 := by
  let w := List.replicate j a
  have hw : w.length = j := List.length_replicate
  rw [show μ k a ^ j = (w.map (μ k)).prod by simp [w]]
  rcases long_index (w:=w) h1 (by omega) hn with h|⟨-,e,e'⟩
  · exact shallow _ _ _ _ h
  · omega

include h1 in
lemma tail_first (a : V) (i : Ix) (hi : i = .x ∨ i = .y) : tail p k a i 0 = 0 := by
  let w := List.replicate (p-1) a
  rw [tail,Pi.smul_apply,Pi.smul_apply,show μ k a ^ (p-1) = (w.map (μ k)).prod by simp [w],
    shallow _ _ _ _ (by rcases hi with rfl|rfl <;> simp [w,depth] <;> omega),smul_zero]

lemma tail_term {a : V} (ha : a ∈ (M hp hk h1 h2).Λ) :
    tail p k a ∈ (M hp hk h1 h2).Λ ∧
    Allowed (P hp hk h1 h2) p (k+2) (val p) ((M hp hk h1 h2).cls a)
      ((M hp hk h1 h2).cls a) p ((M hp hk h1 h2).cls (tail p k a)) := by
  have h := Model.term_mem hp (by omega) (by omega) ha ha (p-1)
  rw [Nat.sub_add_cancel hp.pos] at h
  exact h

lemma tail_shift {a : V} (ha : a ∈ (M hp hk h1 h2).Λ) :
    (M hp hk h1 h2).cls (tail p k (a + tail p k a)) = (M hp hk h1 h2).cls (tail p k a) := by
  have ht := (tail_term hp hk h1 h2 ha).1
  rw [Model.cls_eq (tail_term hp hk h1 h2 (add_mem ha ht)).1 ht]
  intro i n hn
  suffices e : tail p k (a + tail p k a) i n = tail p k a i n by
    rw [Pi.sub_apply,Pi.sub_apply,e,sub_self]; exact Div.zero
  have hw (v : V) : (List.replicate (p-1) v).length = p-1 := List.length_replicate
  have key (v : V) : tail p k v i n =
      (p.factorial:ℚ)⁻¹ * (if i = .y ∧ n = p-1 then (v .x 0)^(p-1) * v .y 0 else 0) := by
    let w := List.replicate (p-1) v
    rw [tail,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
      show μ k v ^ (p-1) = (w.map (μ k)).prod by simp [w]]
    split
    · rename_i h
      rw [h.1,h.2,← show w.length = p-1 from hw v,last_y]
      simp [w]
    · rename_i h
      rw [shallow _ _ _ _ (by
        rcases long_index (w:=w) h1 (by simp [w]; omega) hn with h'|⟨hi,_,hn⟩
        · exact h'
        · exact (h ⟨hi,hn⟩).elim)]
  rw [key,key a]
  simp only [Pi.add_apply,tail_first h1 a .x (Or.inl rfl),tail_first h1 a .y (Or.inr rfl),add_zero]

lemma orbit_diff {a : V} (ha : a ∈ (M hp hk h1 h2).Λ) :
    let D := defined hp hk h1 h2
    let O := D.shortOrbit (stop hp hk h1 h2)
    let R := M hp hk h1 h2
    D.W (R.cls a) - O.W (R.cls a) = R.cls (tail p k a) := by
  intro D O R
  refine D.orbit_gap (tail_term hp hk h1 h2 ha).2 ?_
  intro i hi
  obtain ⟨hl,he⟩ := Model.term_mem hp (by omega) (by omega) ha ha i
  have hz : (R.cls (((i+1).factorial:ℚ)⁻¹ • (μ k a ^ i) a)) = 0 := by
    apply (Model.cls_eq_zero hl).mpr
    intro l n hn
    rw [Pi.smul_apply,Pi.smul_apply,show (R.μ a ^ i) a l n = 0 from after_last h1 a i hi l n hn,smul_zero]
    exact Div.zero
  exact hz ▸ he

lemma log_param {a : V} (ha : a ∈ (M hp hk h1 h2).Λ) :
    let D := defined hp hk h1 h2
    let h := stop hp hk h1 h2
    let O := D.shortOrbit h
    let R := M hp hk h1 h2
    translation D.toBase (O.brace (D.short_onto h)) (O.W (R.cls a)) =
      R.cls a - R.cls (tail p k a) := by
  intro D h O R
  haveI := D.ne
  have hv (x : R.Ring) : D.shortH (R.cls a) (0,x) = D.H (R.cls a) (0,x) := by
    obtain ⟨b,hb,rfl⟩ := Model.surj (M:=R) x
    apply D.short_apply (D.Λ_vec _ _)
    change ∀ i, p ≤ i+1 → Allowed R.product p (k+2) _ _ (R.product.L (R.cls a) (R.cls b)) _ _
    rw [Model.product_cls ha hb]
    exact no_tail hp hk h1 h2 ha (R.mul_mem ha hb) (Or.inr (mul_zero _))
  have he : R.product.L (R.cls a) (D.W (R.cls a) - O.W (R.cls a)) = 0 := by
    have ht := (tail_term hp hk h1 h2 ha).1
    rw [orbit_diff hp hk h1 h2 ha,Model.product_cls ha ht,Model.cls_eq_zero (R.mul_mem ha ht)]
    intro i n hn
    change Div _ _ (μ k a (tail p k a) i n)
    rw [tail,map_smul,← Module.End.mul_apply,← pow_succ',Nat.sub_add_cancel hp.pos,
      Pi.smul_apply,Pi.smul_apply,after_last h1 a p le_rfl i n hn,smul_zero]
    exact Div.zero
  rw [translation,O.aff_eq (D.short_onto h),O.on_W,← orbit_diff hp hk h1 h2 ha]
  exact D.log_short_pt h hv he

theorem log_permutation :
    let D := defined hp hk h1 h2
    let h := stop hp hk h1 h2
    Function.Bijective (translation D.toBase ((D.shortOrbit h).brace (D.short_onto h))) := by
  intro D h
  let R := M hp hk h1 h2
  apply Finite.surjective_iff_bijective.mp
  intro x
  obtain ⟨a,ha,rfl⟩ := Model.surj (M:=R) x
  have ht := (tail_term hp hk h1 h2 ha).1
  refine ⟨(D.shortOrbit h).W (R.cls (a+tail p k a)),?_⟩
  rw [log_param hp hk h1 h2 (add_mem ha ht),tail_shift hp hk h1 h2 ha,Model.cls_add ha ht,
    add_sub_cancel_right]
end
end Flow.Obstruction

namespace Flow
noncomputable section
variable {p m : ℕ}

/-- Even restricting to braces with bijective logarithmic translation
does not enlarge the universal inverse range. -/
theorem inverse_permutation (hp : p.Prime) (h2 : 2*m ≤ p-1) (h3 : p+2 ≤ 3*m) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A) (N : Base A p m 5)
      (op : A → A → A) (B : IsBrace op), Bounds p m B.star ∧
      Function.Bijective (translation N B) ∧ ∀ L, ¬ LogGraph N B L := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by have := hp.two_le; omega⟩
  have hk : 1 ≤ k := by have := hp.two_le; omega
  have h1 : 2*k+5 ≤ p := by omega
  have h4 : p ≤ 3*k+4 := by omega
  let D := Obstruction.defined hp hk h1 h4
  let h := Obstruction.stop hp hk h1 h4
  exact ⟨_,_,Obstruction.finite hp hk h1 h4,D.toBase,_,((D.shortOrbit h).brace (D.short_onto h)),
    D.short_bounds h,Obstruction.log_permutation hp hk h1 h4,Obstruction.dual_fails hp hk h1 h4⟩
end
end Flow
