import Flow21123.Inverse

/-! # A graph criterion in terms of actual sums at every input -/
namespace Flow
noncomputable section
open Finset
variable {A : Type*} [AddCommGroup A] {p m n : ℕ} {op : A → A → A}

def LogTerms (T : EndZ A) (p m : ℕ) (x : A) (z : ℕ → A) :=
  ∀ j, 0 < j → AllowedLog T p m x j (z j)

variable (N : Base A p m n) (B : IsBrace op) (hb : Bounds p m B.star)
include hb

theorem log_series (a x : A) {w : Space A p n}
    (hw : aff N.exponent a (B.star a) w = (0,x)) :
    (∃ z, LogTerms (B.star a) p m x z) ∧
      ∀ z, LogTerms (B.star a) p m x z → ∀ k ≥ 2*(m*n),
        N.space.logV (aff N.exponent a (B.star a)) w = (0,∑ i ∈ range k, z (i+1)) := by
  have h := affine_small N.exponent N.prime.pos N.pos hb
  have hs := Base.small_of_eval (N.space.eval_letter h
    (fun a => aff N.exponent a (B.star a)) (fun a => ⟨a,rfl⟩) a)
  constructor
  · have ex (j : ℕ) : ∃ z, 0 < j → AllowedLog (B.star a) p m x j z := by
      by_cases hj : 0 < j
      · obtain ⟨z,hz⟩ := log_term N.space hs (aff_vec _ _ _) hw hj
        exact ⟨z,fun _ => hz⟩
      · exact ⟨0,fun h => (hj h).elim⟩
    choose z hz using ex
    exact ⟨z,hz⟩
  · intro z hz k hk
    refine Prod.ext ?_ (log_sum N.space hs (aff_vec _ _ _) hw hz hk).symm
    obtain ⟨Z,-,he⟩ := N.space.log_factor hs
    rw [he]; rfl

theorem log_graph_iff (L : A →+ EndZ A) :
    LogGraph N B L ↔ ∀ (a b : A) (x y : ℕ → A),
      LogTerms (B.star a) p m a x → LogTerms (B.star a) p m (B.star a b) y →
      ∀ k ≥ 2*(m*n), L (∑ i ∈ range k, x (i+1)) b = ∑ i ∈ range k, y (i+1) := by
  haveI : NeZero (p^n) := ⟨pow_ne_zero _ N.prime.ne_zero⟩
  have ptv (a : A) := log_series N B hb a a (aff_pt N.exponent a (B.star a))
  have vec (a b : A) := log_series N B hb a (B.star a b) (aff_vec N.exponent a (B.star a) b)
  constructor
  · intro h a b x y hx hy k hk
    obtain ⟨c,hc⟩ := h a
    have h1 := (ptv a).2 x hx k hk
    have h2 := (vec a b).2 y hy k hk
    rw [hc,aff_pt] at h1
    rw [hc,aff_vec] at h2
    rw [← show c = ∑ i ∈ range k, x (i+1) from congrArg Prod.snd h1]
    exact congrArg Prod.snd h2
  · intro h a
    obtain ⟨x,hx⟩ := (ptv a).1
    refine ⟨∑ i ∈ range (2*(m*n)), x (i+1),space_ext ?_ ?_⟩
    · rw [aff_pt]
      exact (ptv a).2 x hx _ le_rfl
    · intro b
      obtain ⟨y,hy⟩ := (vec a b).1
      rw [aff_vec,h a b x y hx hy _ le_rfl]
      exact (vec a b).2 y hy _ le_rfl
end
end Flow
