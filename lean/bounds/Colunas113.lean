import Produto113

noncomputable section
namespace D113
open NumberField Real Finset
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K]
  {A : Finset K} {u : (K →+* ℂ) → ℝ} {t H : ℝ}

def perBin (d : ℕ) := 3+2*2^(3*d)

omit [Field K] [NumberField K] in
lemma three_rows (hc : 2 < A.card) :
    ∃ a : Fin 3 → K, Function.Injective a ∧ ∀ i, a i ∈ A := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hc
  refine ⟨![x,y,z],?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [hxy.symm,hxz.symm,hyz.symm]
  · intro i
    fin_cases i <;> simp [hx,hy,hz]

omit [NumberField K] in
lemma Tuple.columns (h : Tuple A) {a : Fin 3 → K} (ha : ∀ i, a i ∈ A) :
    ∃ p : K → Fin 3 → K, ∀ x ∈ A \ (univ.image a), ∀ i, p x i ^ 2 = a i*x+1 := by
  have hp (x : K) (i : Fin 3) : ∃ r : K, x ∈ A \ (univ.image a) → r^2=a i*x+1 := by
    by_cases hx : x ∈ A \ (univ.image a)
    · obtain ⟨hx',hx''⟩ := mem_sdiff.mp hx
      obtain ⟨r,hr⟩ := h.pair (a i) (ha i) x hx'
        (fun he => hx'' (mem_image.mpr ⟨i,mem_univ _,he⟩))
      exact ⟨r,fun _ => hr⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose p hp' using hp
  exact ⟨p,fun x hx i => hp' x i hx⟩

theorem Tuple.bin_count (h : Tuple A) (hs : Strip K u t H)
    (ha : ∀ x ∈ A, FitsBin u t x) : A.card ≤ perBin (deg K) := by
  by_cases hc : 2 < A.card
  swap
  · unfold perBin;omega
  obtain ⟨a,hi,hm⟩ := three_rows hc
  obtain ⟨p,hp⟩ := h.columns hm
  let B := A \ (univ.image a)
  let f := fun x => colors a x (p x)
  have hb (s : (K →+* ℂ) → Fin 3 → Bool) : (B.filter (fun x => f x = s)).card ≤ 2 := by
    by_contra! hn
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hn
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    have hA : B ⊆ A := sdiff_subset
    exact hs.exclude hi (fun i => ha _ (hm i)) (fun i => h.int _ (hm i))
      (ha x (hA hx)) (ha y (hA hy)) (ha z (hA hz))
      (h.int x (hA hx)) (h.int y (hA hy)) (h.int z (hA hz)) hxy hxz hyz
      (hp x hx) (hp y hy) (hp z hz) hx' hy' hz'
  have hb' := card_le_mul_card_image_of_maps_to (s:=B) (f:=f) (t:=univ)
    (fun _ _ => mem_univ _) 2 (fun s _ => hb s)
  rw [card_univ,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Embeddings.card,←pow_mul] at hb'
  have h3 : (univ.image a).card ≤ 3 :=
    card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  exact card_le_card_sdiff_add_card.trans ((Nat.add_le_add hb' h3).trans
    (by unfold perBin;rw [Nat.add_comm]))

end D113
