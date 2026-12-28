import Colunas113

noncomputable section
namespace D113
open NumberField Real Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {x : K}
  {A : Finset K} {H t : ℝ}

def code (t : ℝ) (x : K) (σ : K →+* ℂ) : ℕ := ⌊log (max 1 ‖σ x‖)/t⌋₊

omit [NumberField K] in
lemma bin_code (ht : 0 < t) (x : K) :
    FitsBin (fun σ => (code t x σ : ℝ)*t) t x := by
  intro σ
  have hn := log_nonneg (le_max_left 1 ‖σ x‖)
  have hp : 0 < max 1 ‖σ x‖ := by positivity
  unfold InBin code
  rw [←le_log_iff_exp_le hp,←log_le_iff_le_exp hp]
  refine ⟨(le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hn ht.le)),?_⟩
  have he := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (log (max 1 ‖σ x‖)/t))
  linarith

lemma code_upper (ht : 0 < t) (hs : (2*deg K:ℝ)*t = H)
    (hx : Box (2*H) x) (σ : K →+* ℂ) : code t x σ ≤ 4*deg K := by
  have h0 : 0 ≤ H := hs ▸ (by positivity : 0 ≤ (2*deg K:ℝ)*t)
  have h₁ : max 1 ‖σ x‖ ≤ exp (2*H) := max_le (one_le_exp (by linarith)) (hx.2 σ)
  have hh := (log_le_iff_le_exp (by positivity : 0 < max 1 ‖σ x‖)).mpr h₁
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ ht]
  push_cast
  linarith

lemma code_high (ht : 0 < t) (hs : (2*deg K:ℝ)*t = H)
    (hx : ¬ Box H x) (hi : IsIntegral ℤ x) :
    ∃ σ : K →+* ℂ, H ≤ (code t x σ:ℝ)*t := by
  have hn : ¬∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp H := fun h => hx ⟨hi,h⟩
  push Not at hn
  obtain ⟨σ,hσ⟩ := hn
  have h₁ := (le_log_iff_exp_le (by positivity : 0 < max 1 ‖σ x‖)).mpr
    (hσ.le.trans (le_max_right _ _))
  have h₂ : ((2*deg K:ℕ):ℝ) ≤ log (max 1 ‖σ x‖)/t := by
    rw [le_div_iff₀ ht];push_cast;exact hs.le.trans h₁
  have h₃ := Nat.floor_mono h₂
  rw [Nat.floor_natCast] at h₃
  refine ⟨σ,?_⟩
  rw [←hs]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₃) ht.le

def layer (d : ℕ) := perBin d * (4*d+1)^d

lemma Tuple.layer_count (h : Tuple A) (hH : 8*(deg K:ℝ) ≤ H)
    (hh : ∀ x ∈ A, ¬Box H x ∧ Box (2*H) x) : A.card ≤ layer (deg K) := by
  let t := H/(2*deg K)
  have hd : (0:ℝ) < deg K := Nat.cast_pos.mpr (deg_pos K)
  have h0 : 0 < H := by linarith
  have ht : 0 < t := by unfold t;positivity
  have hs : (2*deg K:ℝ)*t = H := mul_div_cancel₀ _ (by positivity)
  let T := (univ : Finset ((K →+* ℂ) → Fin (4*deg K+1))).image
    (fun i σ => (i σ).val)
  have hc : T.card ≤ (4*deg K+1)^deg K := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Embeddings.card]
  have hf (x : K) (hx : x ∈ A) : code t x ∈ T := by
    exact mem_image.mpr ⟨fun σ => ⟨_,Nat.lt_succ_of_le (code_upper ht hs (hh x hx).2 σ)⟩,
      mem_univ _,rfl⟩
  refine le_trans (card_le_mul_card_image_of_maps_to hf (perBin (deg K)) ?_)
    (Nat.mul_le_mul_left _ hc)
  intro i _
  let B := A.filter (fun x => code t x=i)
  by_cases hn : B.Nonempty
  swap
  · change B.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _
  obtain ⟨x,hx⟩ := hn
  obtain ⟨ha,hc⟩ := mem_filter.mp hx
  have he := code_high ht hs (hh _ ha).1 (h.int _ ha)
  rw [hc] at he
  have hb : Strip K (fun σ => (i σ:ℝ)*t) t H :=
    ⟨fun _ => by positivity,ht.le,hH,by linarith,he⟩
  apply (h.subset (filter_subset _ _)).bin_count hb
  intro y hy
  rw [← (mem_filter.mp hy).2]
  exact bin_code ht y

end D113
