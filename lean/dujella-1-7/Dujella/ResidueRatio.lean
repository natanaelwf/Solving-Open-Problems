import Dujella.Limits
import Dujella.Archimedean

/-! Removing the infinite series from the main term.
On primitive residue classes the mask is invariant under scalar units. -/
noncomputable section
namespace D17

def restricted (q : ℕ) (P : Mask) : Mask :=
  fun u => P u ∧ Nat.Coprime (content u) q

variable {q m : ℕ} {P : Mask} {f : Cost}

theorem restricted_period (h : Period q P) : Period q (restricted q P) := by
  intro u v he
  have h1 : Nat.ModEq q u.1 v.1 := congrArg Prod.fst he
  have h2 : Nat.ModEq q u.2 v.2 := congrArg Prod.snd he
  have hh := (h1.of_dvd (Nat.gcd_dvd_right u.2 q)).gcd_eq
  rw [restricted,restricted,h u v he,Nat.coprime_iff_gcd_eq_one,
    Nat.coprime_iff_gcd_eq_one,content,content,Nat.gcd_assoc,Nat.gcd_assoc,hh,h2.gcd_eq]

theorem restricted_density (hf : Shape f) (hq : 0 < q) (h : Period q P) :
    density f q P = density f q (restricted q P) := by
  have he : cop (restricted q P) = cop P := by
    funext v
    apply propext
    exact ⟨fun ⟨⟨hp,_⟩,hg⟩ => ⟨hp,hg⟩,
      fun ⟨hp,hg⟩ => ⟨⟨hp,by rw [hg]; simp⟩,hg⟩⟩
  have hh := hf.primitive_periodic hq (restricted_period h)
  rw [he] at hh
  exact tendsto_nhds_unique (hf.primitive_periodic hq h) hh

theorem res_nonzero (hq : 0 < q) :
    0 < size (residues q (restricted q full)) :=
  size_pos (res_fin _ _) ⟨(0,0),⟨hq,hq⟩,trivial,by simp [content]⟩

theorem res_scale (hu : ∀ m, Nat.Coprime m q → ∀ v, P (scale m v) ↔ P v) (m : ℕ) :
    size (residues q (fun v => restricted q P (scale m v))) =
      if Nat.Coprime m q then size (residues q (restricted q P)) else 0 := by
  by_cases hm : Nat.Coprime m q
  · rw [if_pos hm]
    have he : (fun v => restricted q P (scale m v)) = restricted q P := by
      funext v
      simp only [restricted,hu m hm v,scale_content,Nat.coprime_mul_iff_left]
      exact propext ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hm,h.2⟩⟩
    rw [he]
  · rw [if_neg hm]
    have he : residues q (fun v => restricted q P (scale m v)) = ∅ := by
      apply Set.eq_empty_of_forall_not_mem
      rintro v ⟨_,_,hc⟩
      rw [scale_content,Nat.coprime_mul_iff_left] at hc
      exact hm hc.1
    rw [he,size_empty]

theorem density_ratio (hf : Shape f) (hq : 0 < q) (hp : Period q P)
    (hu : ∀ m, Nat.Coprime m q → ∀ v, P (scale m v) ↔ P v) :
    density f q P = primitiveArea f *
      (size (residues q (restricted q P)) / size (residues q (restricted q full))) := by
  have he : Period q full := fun _ _ _ => Iff.rfl
  rw [restricted_density hf hq hp,← density_full hf hq,restricted_density hf hq he,
    density,density,← tsum_mul_right]
  apply tsum_congr
  intro m
  have h0 := res_nonzero hq
  rw [localArea,localArea,res_scale hu,res_scale (P:=full) (q:=q)
    (fun _ _ _ => Iff.rfl)]
  split
  · apply mul_right_cancel₀ h0.ne'
    rw [mul_assoc _ (_ / size _) _,div_mul_cancel₀ _ h0.ne']
    ring
  · simp

theorem pass_units (k t m : ℕ) (hm : Nat.Coprime m (k^2)) (v : Vec) :
    pass k t (scale m v) ↔ pass k t v := by
  have he : 4*t^3*cubic (scale m v)^2 = 4*t^3*cubic v^2*m^6 := by
    unfold cubic line scale
    dsimp only
    ring
  rw [pass,pass,he]
  exact ⟨hm.symm.pow_right 6 |>.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩

theorem primitive_cusp : primitiveArea cusp = 4 / Real.Gamma (2/3)^3 := by
  have h := cusp_shape.mass
  rw [cusp_area,show basel = Real.pi^2/6 from hasSum_zeta_two.tsum_eq] at h
  rw [← Slice.gamma_identity,h]
  field_simp

end D17
