import Away82

noncomputable section
namespace F82
variable {A B : Type} [Field A] [Field B] {x y z : A}
open QuadraticAlgebra

lemma UnitOut.map (h : UnitOut x) (f : A →+* B) : UnitOut (f x) :=
  fun p _ a b g => h p a b (g.comp f)

lemma UnitOut.of_square (h : UnitOut (x^2)) : UnitOut x := by
  intro p hp a b f
  have he := h _ a b f
  rw [map_pow,norm_pow] at he
  nlinarith [norm_nonneg (f x)]

lemma UnitOut.inv (h : UnitOut x) : UnitOut x⁻¹ := by
  intro p hp a b f
  rw [map_inv₀,norm_inv,h p a b,inv_one]

lemma UnitOut.div (h : UnitOut x) (g : UnitOut y) : UnitOut (x/y) := by
  rw [div_eq_mul_inv];exact h.mul g.inv

lemma goodOne : Good (1:A) := by
  intro p hp _ _ f
  exact ⟨0,by simp⟩
lemma goodSq (hd : Discrete A) (hx : x ≠ 0) : Good (x^2) := by
  intro p hp a b f
  obtain ⟨n,hn⟩ := hd _ a b f _ hx
  exact ⟨n,by rw [map_pow,norm_pow,hn,mul_comm (2:ℤ),zpow_mul];norm_num⟩

lemma Good.same (hd : Discrete A) (h : Good x) (hx : x ≠ 0) (he : x ≃₂ y) : Good y := by
  obtain ⟨t,rfl⟩ := he
  have ht : t ≠ 0 := by rintro rfl;simp at hx
  simpa [ht] using h.div (goodSq hd ht)

lemma Good.comap [Fact (∀ t : A, t^2 ≠ x+0*t)] (h : Good (algebraMap A (Ext x) y)) : Good y := by
  intro p hp a b f
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (f x) (by decide : 0 < 2)
  simpa using h p a b (liftQ f s hs)

section
variable {d : A} [Fact (∀ t : A, t^2 ≠ d+0*t)] {w : Ext d}

lemma Good.qnorm (h : Good w) : Good (norm w) := by
  have g := h.map (starRingEnd (Ext d))
  change Good (star w) at g
  have hh := h.mul g
  rw [←algebraMap_norm_eq_mul_star] at hh
  exact Good.comap hh

end

lemma good_curve (hd : Discrete A) {u v : A} (hu : UnitOut u) (hv : UnitOut v)
    (hx : x ≠ 0) (hy : y ≠ 0) (he : y^2 = x*(x-u)*(x-v)) : Good x := by
  intro p hp a b f
  have hh := congrArg (fun z => ‖f z‖) he
  simp only [map_pow,map_mul,map_sub,norm_pow,norm_mul] at hh
  have hxu := hu p a b f
  have hxv := hv p a b f
  rcases lt_trichotomy ‖f x‖ 1 with h|h|h
  · obtain ⟨n,hn⟩ := goodSq hd hy p a b f
    rw [map_pow,norm_pow,hh,norm_sub_rev (f x) (f u),norm_sub_rev (f x) (f v),
      large_sub (h.trans_eq hxu.symm),large_sub (h.trans_eq hxv.symm),hxu,hxv,mul_one,mul_one] at hn
    exact ⟨n,hn⟩
  · exact ⟨0,by simp [h]⟩
  · obtain ⟨n,hn⟩ := goodSq hd (div_ne_zero hy hx) p a b f
    rw [map_pow,norm_pow,map_div₀,norm_div,div_pow,hh,
      large_sub (hxu.trans_lt h),large_sub (hxv.trans_lt h)] at hn
    refine ⟨n,?_⟩
    rw [←hn]
    have := zero_lt_one.trans h
    field_simp

lemma norm_int_le {p : ℕ} [Fact p.Prime] (z : ℤ) : ‖(z : PadicAlgCl p)‖ ≤ 1 := by
  rw [←map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_int_le_one z

lemma good_pair [CharZero A] (hd : Discrete A) (m n : ℤ) (hcop : IsCoprime m n)
    (hc : UnitOut (x-y)) (hx : ∀ p [Fact (Nat.Prime p)], p ≠ 2 → p ≠ 41 →
      ∀ f : A →+* PadicAlgCl p, ‖f x‖ ≤ 1)
    (hy : ∀ p [Fact (Nat.Prime p)], p ≠ 2 → p ≠ 41 →
      ∀ f : A →+* PadicAlgCl p, ‖f y‖ ≤ 1)
    (hz : z ≠ 0) (he : ((m:A) - x*n) * (m-y*n) = z^2) : Good ((m:A)-x*n) := by
  intro p hp a b f
  have hu := hx p a b f
  have hv := hy p a b f
  let q := (m:PadicAlgCl p)-f x*n
  let w := (m:PadicAlgCl p)-f y*n
  have hsub (u v : PadicAlgCl p) : ‖u-v‖ ≤ max ‖u‖ ‖v‖ := by
    simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max u (-v)
  have hle (u : PadicAlgCl p) (h : ‖u‖ ≤ 1) : ‖m-u*n‖ ≤ 1 :=
    (hsub _ _).trans (max_le (norm_int_le _)
      (by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (norm_int_le _)))
  rw [map_sub,map_intCast,map_mul,map_intCast]
  change ∃ k : ℤ, ‖q‖ = (p:ℝ)^(2*k)
  rcases (hle _ hu).eq_or_lt with h|h
  · exact ⟨0,by rw [h];simp⟩
  have hn : ‖(n : PadicAlgCl p)‖ = 1 := by
    by_contra hn
    have hn' := lt_of_le_of_ne (norm_int_le (p:=p) n) hn
    have hm : ‖(m : PadicAlgCl p)‖ < 1 := by
      have hs := IsUltrametricDist.norm_add_le_max q (f x*n)
      rw [show q+f x*n=m by unfold q;ring,norm_mul] at hs
      exact hs.trans_lt (max_lt h ((mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt hn'))
    obtain ⟨c,d,hcd⟩ := hcop
    have heq : (c:PadicAlgCl p)*m+d*n=1 := by exact_mod_cast hcd
    have hh := IsUltrametricDist.norm_add_le_max ((c:PadicAlgCl p)*m) (d*n)
    rw [heq,NormOneClass.norm_one,norm_mul,norm_mul] at hh
    exact (not_lt_of_ge hh) (max_lt
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_int_le _)).trans_lt hm)
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_int_le _)).trans_lt hn'))
  have hw : ‖w‖ = 1 := by
    have hh := hsub w q
    rw [show w-q=f (x-y)*n by rw [map_sub];unfold w q;ring,norm_mul,hc p a b,hn,one_mul] at hh
    exact le_antisymm (hle _ hv) ((le_max_iff.mp hh).resolve_right (not_le_of_gt h))
  obtain ⟨k,hk⟩ := goodSq hd hz p a b f
  rw [←he,map_mul,norm_mul,map_sub,map_intCast,map_mul,map_intCast,map_sub,map_mul,map_intCast,map_intCast] at hk
  change ‖q‖*‖w‖ = _ at hk
  exact ⟨k,by rwa [hw,mul_one] at hk⟩

end F82
