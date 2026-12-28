import Separacao113

/-! Each embedding rules out at most one anchor. -/
noncomputable section
namespace D113
open NumberField Real Finset
open scoped Classical

structure Tuple {K : Type} [Field K] (A : Finset K) : Prop where
  int : ∀ x ∈ A, IsIntegral ℤ x
  nz : ∀ x ∈ A, x ≠ 0
  pair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ r : K, r^2 = a*b+1

variable {K : Type} [Field K] {A B : Finset K} {x a b : K} {H T : ℝ}

lemma Tuple.subset (h : Tuple A) (hb : B ⊆ A) : Tuple B :=
  ⟨fun _ hx => h.int _ (hb hx),fun _ hx => h.nz _ (hb hx),
   fun _ ha _ hc => h.pair _ (hb ha) _ (hb hc)⟩

def below (A : Finset K) (H : ℝ) := A.filter fun x => Box H x

lemma below_mem : x ∈ below A H ↔ x ∈ A ∧ Box H x := mem_filter

lemma below_mono (ht : H ≤ T) : below A H ⊆ below A T := by
  intro x hx
  obtain ⟨ha,hb⟩ := below_mem.mp hx
  exact below_mem.mpr ⟨ha,hb.mono ht⟩

variable [NumberField K]

lemma bad_unique (ha : Box H a) (hb : Box H b) (hH : 1 ≤ H) (σ : K →+* ℂ)
    (ha' : ‖σ (a*x+1)‖ < exp (-5*deg K*H)) (hb' : ‖σ (b*x+1)‖ < exp (-5*deg K*H)) :
    a = b := by
  by_contra hne
  have hd := deg_one K
  have hD : H ≤ (deg K:ℝ)*H := le_mul_of_one_le_left (by linarith) hd
  have hL := ((ha.sub hb).mono (by linarith : H+1 ≤ 2*H)).lower
    (by linarith) (sub_ne_zero.mpr hne) σ
  have hU : ‖σ (a-b)‖ < 2*(exp H*exp (-5*deg K*H)) := by
    rw [show a-b = a*(b*x+1)-b*(a*x+1) by ring,map_sub,map_mul,map_mul,two_mul]
    apply (norm_sub_le _ _).trans_lt
    rw [norm_mul,norm_mul]
    exact add_lt_add (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (ha.2 σ) hb' (norm_nonneg _) (exp_pos _))
      (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hb.2 σ) ha' (norm_nonneg _) (exp_pos _))
  apply (hL.trans_lt hU).not_ge
  apply le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
    (by positivity : 0 ≤ exp H * exp (-5*deg K*H)))
  rw [←exp_add,←exp_add]
  exact exp_monotone (by linarith only [hH,hD])

lemma anchor (B : Finset K) (hB : deg K < B.card) (h : ∀ a ∈ B, Box H a)
    (hH : 1 ≤ H) (x : K) :
    ∃ a ∈ B, ∀ σ : K →+* ℂ, exp (-5*deg K*H) ≤ ‖σ (a*x+1)‖ := by
  by_contra! hb
  choose σ hσ using (fun a : B => hb a a.property)
  have hc : Fintype.card (K →+* ℂ) < Fintype.card B := by
    rw [Embeddings.card,Fintype.card_coe];exact hB
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt σ hc
  have ha := hσ a
  rw [he] at ha
  exact hne (Subtype.ext (bad_unique (h a a.property) (h b b.property) hH _ ha (hσ b)))

theorem Tuple.gap (hu : Tuple A) (hH : 1 ≤ H) (ht : H ≤ T)
    (hc : deg K+3 ≤ (below A H).card) (ha : ∀ σ τ : K →+* ℂ, Agree H σ τ → Agree T σ τ)
    (hx : x ∈ A) (hxt : Box T x) : Box (2^span (deg K)*H) x := by
  by_cases hx' : Box H x
  · exact hx'.mono (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)))
  obtain ⟨a,hA,hg⟩ := anchor (below A H) (by omega) (fun _ hm => (below_mem.mp hm).2) hH x
  have hl : 1 < ((below A H).erase a).card := by rw [card_erase_of_mem hA];omega
  obtain ⟨b,hB⟩ := card_pos.mp (by omega : 0 < ((below A H).erase a).card)
  obtain ⟨c,hC,hcb⟩ := exists_mem_ne hl b
  obtain ⟨hba,hb⟩ := mem_erase.mp hB
  obtain ⟨hca,hc'⟩ := mem_erase.mp hC
  obtain ⟨ha₁,ha₂⟩ := below_mem.mp hA
  obtain ⟨hb₁,hb₂⟩ := below_mem.mp hb
  obtain ⟨hc₁,hc₂⟩ := below_mem.mp hc'
  obtain ⟨r,hr⟩ := hu.pair a ha₁ x hx (fun e => hx' (e ▸ ha₂))
  obtain ⟨y,hy⟩ := hu.pair b hb₁ x hx (fun e => hx' (e ▸ hb₂))
  obtain ⟨z,hz⟩ := hu.pair c hc₁ x hx (fun e => hx' (e ▸ hc₂))
  have hn : r ≠ 0 := by
    intro e
    have h0 := hg (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
    rw [←hr,e] at h0
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,map_zero,norm_zero] at h0
    exact (exp_pos _).not_ge h0
  let P : Trio K := ⟨a,b,c,x,r,y,z,hu.nz a ha₁,hu.nz b hb₁,hu.nz c hc₁,
    hba.symm,hca.symm,hcb.symm,hn,hr,hy,hz⟩
  have hs : P.Safe H := by intro σ;rw [P.hr];exact hg σ
  exact Trio.height_box (P:=P) ⟨hH,ha₂,hb₂,hc₂,hu.int _ hx⟩ hs ht hxt ha

end D113
