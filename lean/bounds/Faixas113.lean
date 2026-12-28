import Ancora113

/-! A large gap between occupied intervals either increases the number of small elements up to d+3 or separates another pair of embeddings. -/
noncomputable section
namespace D113
open NumberField Real Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {A : Finset K} {x : K}

def threshold (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ := 8*deg K*2^n

lemma threshold_one (K : Type) [Field K] [NumberField K] (n : ℕ) :
    8*(deg K:ℝ) ≤ threshold K n :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

lemma threshold_pos (K : Type) [Field K] [NumberField K] (n : ℕ) :
    1 ≤ threshold K n := (show 1 ≤ 8*(deg K:ℝ) by linarith [deg_one K]).trans (threshold_one K n)

lemma threshold_mono (K : Type) [Field K] [NumberField K] : Monotone (threshold K) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
    (by positivity)

lemma eventual_box (hx : IsIntegral ℤ x) : ∃ n, Box (threshold K n) x := by
  obtain ⟨σ,_,hσ⟩ := exists_max_image univ (fun τ : K →+* ℂ => ‖τ x‖) univ_nonempty
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖σ x‖ (by norm_num : (1:ℝ)<2)
  refine ⟨n,hx,fun τ => ?_⟩
  have h0 : (2:ℝ)^n ≤ threshold K n :=
    le_mul_of_one_le_left (by positivity) (by linarith [deg_one K])
  exact (hσ τ (mem_univ _)).trans (hn.le.trans (h0.trans (by linarith [add_one_le_exp (threshold K n)])))

def level (x : K) : ℕ :=
  if hx : IsIntegral ℤ x then Nat.find (eventual_box hx) else 0

lemma at_level (hx : IsIntegral ℤ x) : Box (threshold K (level x)) x := by
  rw [level,dite_eq_left hx]
  exact Nat.find_spec (eventual_box hx)

lemma level_le {n : ℕ} (hx : Box (threshold K n) x) : level x ≤ n := by
  rw [level,dite_eq_left hx.1]
  exact Nat.find_min' (eventual_box hx.1) hx

def apart (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  univ.filter (fun e : (K →+* ℂ) × (K →+* ℂ) => ¬Agree (threshold K n) e.1 e.2)

lemma apart_mono {m n : ℕ} (hm : m ≤ n) : apart K m ⊆ apart K n := by
  intro e h
  exact mem_filter.mpr ⟨mem_univ _,fun ha => (mem_filter.mp h).2 (ha.mono (threshold_mono K hm))⟩

def score (A : Finset K) (n : ℕ) :=
  min (deg K+3) (below A (threshold K n)).card + (apart K n).card

lemma score_bound (A : Finset K) (n : ℕ) : score A n < deg K+4+(deg K)^2 := by
  have h := card_le_univ (apart K n)
  rw [Fintype.card_prod,Embeddings.card,←sq] at h
  change (apart K n).card ≤ (deg K)^2 at h
  unfold score
  omega

lemma score_jump (hu : Tuple A) (hx : x ∈ A) {m : ℕ} (hlt : m < level x)
    (he : score A m = score A (level x)) : level x ≤ m+span (deg K) := by
  have ht := threshold_mono K hlt.le
  have ha := apart_mono (K:=K) hlt.le
  have hb := below_mono (A:=A) ht
  have hu' := at_level (hu.int _ hx)
  have hb' : (below A (threshold K m)).card < (below A (threshold K (level x))).card :=
    card_lt_card ⟨hb,fun h => hlt.not_ge (level_le
      (below_mem.mp (h (below_mem.mpr ⟨hx,hu'⟩))).2)⟩
  have hle := card_le_card ha
  unfold score at he
  have hc : deg K+3 ≤ (below A (threshold K m)).card := by omega
  have eq := eq_of_subset_of_card_le ha (by omega)
  have hag (σ τ : K →+* ℂ) (h : Agree (threshold K m) σ τ) : Agree (threshold K (level x)) σ τ := by
    by_contra hh
    have hp : (σ,τ) ∈ apart K (level x) := mem_filter.mpr ⟨mem_univ _,hh⟩
    rw [←eq] at hp
    exact (mem_filter.mp hp).2 h
  apply level_le
  rw [show threshold K (m+span (deg K)) = 2^span (deg K)*threshold K m by
    unfold threshold;rw [pow_add];ring]
  exact hu.gap (threshold_pos K _) ht hc hag hx hu'

def ranges (d : ℕ) := (span d+1)*(d+4+d^2)

lemma Tuple.levels (hu : Tuple A) : (A.image level).card ≤ ranges (deg K) := by
  let g (n : ℕ) := (n%(span (deg K)+1),score A n)
  have hn {m n : ℕ} (h : m<n) (he : g m = g n) (hn : n ∈ A.image level) : False := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    have hmod : m ≡ level x [MOD span (deg K)+1] := congrArg Prod.fst he
    have h1 := hmod.add_le_of_lt h
    have h2 := score_jump hu hx h (congrArg Prod.snd he)
    omega
  have hi : Set.InjOn g ↑(A.image level) := by
    intro m hm n hn' he
    rcases lt_trichotomy m n with h|h|h
    · exact (hn h he hn').elim
    · exact h
    · exact (hn h he.symm hm).elim
  have hc := card_le_card_of_injOn (t:=(range (span (deg K)+1)) ×ˢ (range (deg K+4+(deg K)^2))) g
    (fun i _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),mem_range.mpr
      (score_bound A i)⟩) hi
  rwa [card_product,card_range,card_range] at hc

end D113
