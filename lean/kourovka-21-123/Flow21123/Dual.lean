import Flow21123.Orbit
import Flow21123.Threshold

/-!
# The same obstruction works in the reverse direction

Every p-fold affine word in the obstruction ring vanishes. Use the ordinary
exponential of degree < p to make a brace. Its *divided* logarithms cannot be
the graph of a biadditive multiplication.
-/

namespace Flow.Obstruction
noncomputable section
open Finset
variable {p k : ℕ}

/-- Weight for multiplication on the left only. -/
def depth (k : ℕ) : Ix → ℕ → ℕ
  | .x, n | .o, n | .y, n => n
  | .e, n | .f, n => n+k+1

lemma shallow (w : List V) (v : V) (i : Ix) (n : ℕ) (h : depth k i n < w.length) :
    (w.map (μ k)).prod v i n = 0 := by
  induction w generalizing i n with
  | nil => simp at h
  | cons a w ih =>
    rw [List.length_cons] at h
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply,μ_apply]
    let b := (w.map (μ k)).prod v
    have hs : sh (b i) n = 0 := by
      cases n with
      | zero => rfl
      | succ n =>
        have e : depth k i (n+1) = depth k i n + 1 := by cases i <;> simp [depth] <;> omega
        exact ih _ _ (by omega)
    have ht (i : Ix) (hi : i = .x ∨ i = .o) (r : ℕ) (hn : n+k+1 < w.length+1) :
        star k r (a .y) (fun s => b i (k-s)) n = 0 := by
      refine sum_eq_zero fun s _ => ?_
      dsimp only
      rw [show b i (k-s) = 0 from ih _ _ (by rcases hi with rfl|rfl <;> simp only [depth] <;> omega)]
      ring
    cases i with
    | x => change _ * sh (b .x) n = 0; rw [hs,mul_zero]
    | y => change _ * sh (b .y) n = 0; rw [hs,mul_zero]
    | o =>
      simp only [depth] at h
      cases n with
      | zero => simp [act]
      | succ n =>
        change _ * b .o 0 + _ * pos (b .o) n = 0
        rw [show b .o 0 = 0 from ih _ _ (by simp only [depth]; omega)]
        have : pos (b .o) n = 0 := by cases n with
          | zero => rfl
          | succ n => exact hs
        rw [this]; ring
    | e =>
      change _ * sh (b .e) n + star k (k+1) (a .y) (fun s => b .x (k-s)) n = 0
      rw [hs,ht .x (Or.inl rfl) _ h]; ring
    | f =>
      change _ * sh (b .f) n + _ * b .o 0 + _ * b .o 0 +
        star k k (a .y) (fun s => b .o (k-s)) n = 0
      simp only [depth] at h
      rw [hs,ht .o (Or.inr rfl) _ h,show b .o 0 = 0 from ih _ _ (by simp only [depth]; omega)]
      ring

lemma last_y (k : ℕ) (w : List V) (v : V) :
    (w.map (μ k)).prod v .y w.length = (w.map (fun a => a .x 0)).prod * v .y 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Module.End.mul_apply,μ_apply,act,sh_succ]
    rw [ih,mul_assoc]

lemma long_index (h1 : 2*k+5 ≤ p) {w : List V} {i : Ix} {n : ℕ}
    (h : p ≤ w.length+1) (hn : n < cut p k i) :
    depth k i n < w.length ∨ (i = .y ∧ n = w.length ∧ n = p-1) := by
  cases i <;> simp only [depth,cut] at * <;> simp <;> omega

variable (hp : p.Prime) (hk : 1 ≤ k) (h1 : 2*k+5 ≤ p) (h2 : p ≤ 3*k+4)

theorem stop : (defined hp hk h1 h2).Stops := by
  apply Defined.stops_of
  intro w x hw
  let R := M hp hk h1 h2
  obtain ⟨v,hv,rfl⟩ := Model.surj (M:=R) x
  obtain ⟨u,hu,rfl⟩ := Model.list_surj (M:=R) w
  rw [List.length_map] at hw
  change word R.product.L (u.map R.cls) (R.cls v) = 0
  rw [Model.word_cls hu hv,Model.cls_eq_zero (Model.word_mem hu hv)]
  intro i n hn
  change Div p (tor k (k+2) i n) ((u.map (μ k)).prod v i n)
  rcases long_index h1 hw.ge hn with h|⟨rfl,rfl,he⟩
  · rw [shallow _ _ _ _ h]; exact Div.zero
  rw [last_y]
  have int (v : V) (hv : v ∈ R.Λ) (i : Ix) (hi : i = .x ∨ i = .y) : v i 0 ∈ Zp p := by
    have h := hv i 0 (by rcases hi with rfl|rfl <;> simp [cut]; omega)
    apply Div.int
    convert h using 1
    rcases hi with rfl|rfl <;> simp [lat]
  have ha : (u.map (fun a => a .x 0)).prod ∈ Zp p := by
    apply list_prod_mem
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact int _ (hu _ ha) _ (Or.inl rfl)
  apply (Div.of_int (mul_mem ha (int v hv _ (Or.inr rfl)))).mono hp
  rw [tor,tor_top]
  have h := fl_le (K:=(k:ℤ)+2) (a:=u.length) (c:=2) (by omega) (by omega)
  omega

lemma no_tail {a v : V} (ha : a ∈ (M hp hk h1 h2).Λ) (hv : v ∈ (M hp hk h1 h2).Λ)
    (h : a .x 0 = 0 ∨ v .y 0 = 0) (j : ℕ) (hj : p ≤ j+1) :
    Allowed (P hp hk h1 h2) p (k+2) (val p) ((M hp hk h1 h2).cls a)
      ((M hp hk h1 h2).cls v) (j+1) 0 := by
  obtain ⟨hm,ht⟩ := Model.term_mem hp (by omega) (by omega) ha hv j
  have hz := (Model.cls_eq_zero hm).mpr
  suffices hz' : ((j+1).factorial:ℚ)⁻¹ • (μ k a ^ j) v ∈ (M hp hk h1 h2).I by
    rw [hz hz'] at ht
    exact ht
  intro i n hn
  rw [Pi.smul_apply,Pi.smul_apply]
  have e : (μ k a ^ j) v i n = 0 := by
    let w := List.replicate j a
    have ew : w.length = j := List.length_replicate
    rw [show (μ k a ^ j) = (w.map (μ k)).prod by simp [w]]
    rcases long_index (w:=w) h1 (by omega) hn with hl|⟨rfl,rfl,-⟩
    · exact shallow _ _ _ _ hl
    rw [last_y]
    rcases h with h|h
    · simp [w,h,zero_pow (show j ≠ 0 by omega)]
    · rw [h,mul_zero]
  rw [e,smul_zero]; exact Div.zero

lemma short_agrees {a : V} (ha : a ∈ (M hp hk h1 h2).Λ) (h : a .x 0 = 0 ∨ a .y 0 = 0) :
    (defined hp hk h1 h2).shortH ((M hp hk h1 h2).cls a) =
    (defined hp hk h1 h2).H ((M hp hk h1 h2).cls a) := by
  let R := M hp hk h1 h2
  let D := defined hp hk h1 h2
  haveI := D.ne
  refine space_ext (D.short_apply (D.Λ_pt _) (no_tail hp hk h1 h2 ha ha h)) fun x => ?_
  obtain ⟨b,hb,rfl⟩ := Model.surj (M:=R) x
  apply D.short_apply (D.Λ_vec _ _)
  change ∀ i, p ≤ i+1 → Allowed R.product p (k+2) _ _ (R.product.L (R.cls a) (R.cls b)) _ _
  rw [Model.product_cls ha hb]
  exact no_tail hp hk h1 h2 ha (R.mul_mem ha hb) (Or.inr (mul_zero _))
end
end Flow.Obstruction
