import Good82
namespace F82

lemma good_parity (n : ℕ) (hn : n ≠ 0) (h : Good (n:ℚ)) (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (h41 : p ≠ 41) : Even (n.factorization p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := h _ h2 h41 (Rat.castHom (PadicAlgCl p))
  rw [Rat.coe_castHom,norm_rat _ (by exact_mod_cast hn),padicValRat.of_nat] at hk
  have hh := (zpow_right_strictMono₀ (show (1:ℝ) < p by exact_mod_cast hp.one_lt)).injective hk
  rw [Nat.factorization_def n hp]
  change -(padicValNat p n:ℤ) = 2*k at hh
  exact ⟨(-k).toNat,by omega⟩

def opt {A : Type} [One A] (b : Bool) (x : A) := if b then x else 1

lemma good_nat {n : ℕ} (hn : n ≠ 0) (h : Good (n:ℚ)) :
    ∃ i j : Bool, (n:ℚ) ≃₂ opt i 2 * opt j 41 := by
  let a := n.factorization 2 % 2
  let b := n.factorization 41 % 2
  let m := 2^a * 41^b
  have h2 : Nat.Prime 2 := by decide
  have h41 : Nat.Prime 41 := by decide
  have hm : m ≠ 0 := by unfold m;positivity
  have he : IsSquare (n*m) := by
    apply Nat.isSquare_iff_even_factorization.mpr
    intro p hp
    rw [Nat.factorization_mul hn hm,Finsupp.add_apply]
    unfold m
    rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow,
      Nat.factorization_pow,h2.factorization,h41.factorization,Finsupp.add_apply,
      Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.single_apply,Finsupp.single_apply]
    by_cases h2p : p = 2
    · subst p
      simp [a,Nat.even_iff];omega
    by_cases h41p : p = 41
    · subst p
      simp [b,Nat.even_iff];omega
    simpa [Ne.symm h2p,Ne.symm h41p] using good_parity _ hn h _ hp h2p h41p
  have hs : (n:ℚ) ≃₂ (m:ℚ) := by
    apply Same.cancel _ (by exact_mod_cast hm)
    obtain ⟨t,ht⟩ := he
    exact ⟨t,by rw [one_mul,sq,←Nat.cast_mul,ht,Nat.cast_mul]⟩
  refine ⟨decide (a=1),decide (b=1),?_⟩
  have ha : a ≤ 1 := by unfold a;omega
  have hb : b ≤ 1 := by unfold b;omega
  have he' : (m:ℚ) = opt (decide (a=1)) (2:ℚ) * opt (decide (b=1)) 41 := by
    unfold m
    rcases (show a=0 ∨ a=1 by omega) with e|e <;>
      rcases (show b=0 ∨ b=1 by omega) with f|f <;> norm_num [e,f,opt]
  rwa [←he']

lemma good_rat {q : ℚ} (hq : 0 < q) (h : Good q) : ∃ i j : Bool,
    q ≃₂ opt i 2 * opt j 41 := by
  let n := q.num.toNat * q.den
  have hd : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : (n:ℚ) = q * (q.den:ℚ)^2 := by
    unfold n
    rw [Nat.cast_mul,←Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.le)]
    have he := Rat.num_div_den q
    rw [div_eq_iff hd] at he
    rw [he];ring
  have hn : n ≠ 0 := by rintro h0;rw [h0] at he;have := mul_ne_zero hq.ne' (pow_ne_zero 2 hd);simp_all
  have hg : Good (n:ℚ) := he.symm ▸ h.mul (goodSq discreteRat hd)
  obtain ⟨i,j,hi⟩ := good_nat hn hg
  exact ⟨i,j,Same.trans (Same.symm (show (n:ℚ) ≃₂ q from ⟨_,he⟩) (by exact_mod_cast hn)) hi⟩

lemma lift_good_rat {q : ℚ} (hq : 0 < q) (h : Good q) :
    (q:K) ≃₂ 1 := by
  obtain ⟨i,j,hi⟩ := good_rat hq h
  have hg := hi.map (Rat.castHom K)
  rw [map_mul] at hg
  apply hg.trans
  have h₁ : Rat.castHom K (opt i 2) ≃₂ 1 := by
    cases i with
    | false => simp [opt];exact Same.refl _
    | true => exact ⟨S,by simp [opt,S_sq]⟩
  have h₂ : Rat.castHom K (opt j 41) ≃₂ 1 := by
    cases j with
    | false => simp [opt];exact Same.refl _
    | true => exact ⟨r,by simp [opt,r_sq]⟩
  simpa using h₁.mul h₂

end F82
