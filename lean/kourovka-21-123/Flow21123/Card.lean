import Flow21123.Threshold

/-! # Coordinate representatives and the order of the obstruction ring -/
namespace Flow.Obstruction
noncomputable section
variable {p k : ℕ}

lemma digit (hp : p.Prime) (l : ℤ) (d : ℕ) {q : ℚ} (h : Div p l q) :
    ∃ r : Fin (p^d), Div p (l+d) (q - (p:ℚ)^l * r.val) := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨c,u,t,hu,e⟩ := Res.exists_of hz d
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hP : (0:ℤ) < (p:ℤ)^d := by have := hp.pos; positivity
  have hu0 : u ≠ 0 := by
    rintro rfl; rw [Nat.coprime_zero_left] at hu; exact hp.one_lt.ne' hu
  have m0 := Int.emod_nonneg c hP.ne'
  have m1 := Int.emod_lt_of_pos c hP
  refine ⟨⟨(c % (p:ℤ)^d).toNat,by zify; rw [Int.toNat_of_nonneg m0]; exact m1⟩,
    t*(u:ℚ)⁻¹ + (c / (p:ℤ)^d : ℤ),add_mem (mul_mem (intCast_mem _ t) (Zp.unit hu hu0)) (intCast_mem _ _),?_⟩
  have e1 : (((c % (p:ℤ)^d).toNat : ℕ):ℚ) = c - p^d * (c / (p:ℤ)^d : ℤ) := by
    have h1 := Int.emod_add_mul_ediv c ((p:ℤ)^d)
    have h2 : (((c % (p:ℤ)^d).toNat : ℕ):ℤ) = c - p^d * (c / (p:ℤ)^d) := by
      rw [Int.toNat_of_nonneg m0]; linarith
    exact_mod_cast h2
  have e2 : z - c = p^d*t*(u:ℚ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (by exact_mod_cast hu0)]; exact e
  dsimp only
  rw [e1,show z = c + p^d*t*(u:ℚ)⁻¹ by linarith,zpow_add₀ hp0,zpow_natCast]
  ring

lemma digit_inj (hp : p.Prime) (l : ℤ) (d : ℕ) (a b : Fin (p^d))
    (h : Div p (l+d) ((p:ℚ)^l * a.val - (p:ℚ)^l * b.val)) : a = b := by
  obtain ⟨z,⟨u,v,hu,he⟩,h⟩ := h
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← mul_sub,zpow_add₀ hp0,zpow_natCast,mul_assoc] at h
  have e := mul_left_cancel₀ (zpow_ne_zero l hp0) h
  have hres : Res p d 0 ((a.val:ℤ) - b.val) := by
    refine ⟨u,-v,hu,?_⟩
    push_cast
    rw [e,← he]; ring
  have hz := hres.dvd
  have hmod : (a.val : ZMod (p^d)) = b.val := by
    rw [← sub_eq_zero,← Int.cast_natCast,← Int.cast_natCast (R:=ZMod (p^d)) b.val,← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; exact hz
  haveI : NeZero (p^d) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have e' := congrArg ZMod.val hmod
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] at e'
  exact Fin.ext e'

def width (k : ℕ) (i : Ix) (j : ℕ) := (tor k (k+2) i j - lat k 0 i j).toNat
abbrev Digits (p k : ℕ) := (i : Ix) → (j : Fin (cut p k i)) → Fin (p^width k i j)

def reprV (c : Digits p k) : V := fun i j =>
  if h : j < cut p k i then (p:ℚ)^(lat k 0 i j) * (c i ⟨j,h⟩).val else 0

variable (hp : p.Prime) (hk : 1 ≤ k) (h1 : 2*k+5 ≤ p) (h2 : p ≤ 3*k+4)

include hk h2 in
lemma width_eq (i : Ix) (n : ℕ) (hn : n < cut p k i) :
    tor k (k+2) i n = lat k 0 i n + (width k i n : ℤ) := by
  have le : lat k 0 i n ≤ tor k (k+2) i n := by
    have hK : (0:ℤ) < k+1 := by omega
    have hM : (0:ℤ) < k+2 := by omega
    have l1 : 0 ≤ (n:ℤ)/(k+1) := fl_le hK (by omega)
    have l3 : 0 ≤ ((n:ℤ)+1)/(k+1) := fl_le hK (by omega)
    cases i <;> simp only [tor,tor_top,lat,sub_zero,cut] at hn ⊢
    · have : (n:ℤ)/(k+2) < 1 := fl_lt hM (by omega)
      omega
    · have : (n:ℤ)/(k+2) < 1 := fl_lt hM (by omega)
      omega
    · have : (n:ℤ)/(k+2) < 3 := fl_lt hM (by omega)
      omega
    · have : (n:ℤ)/(k+2) < 1 := fl_lt hM (by omega)
      omega
    · have : (n:ℤ)/(k+2) < 1 := fl_lt hM (by omega)
      omega
  rw [width,Int.toNat_of_nonneg (sub_nonneg.mpr le)]
  omega

lemma repr_mem (c : Digits p k) : reprV c ∈ (M hp hk h1 h2).Λ := by
  intro i j hj
  rw [reprV,dif_pos hj]
  exact ⟨_,Zp.nat _,rfl⟩

theorem digit_bij : Function.Bijective (fun c : Digits p k => (M hp hk h1 h2).cls (reprV c)) := by
  constructor
  · intro c e he
    have h := (Model.cls_eq (repr_mem hp hk h1 h2 c) (repr_mem hp hk h1 h2 e)).mp he
    funext i j
    have a := h i j j.isLt
    simp only [Pi.sub_apply,reprV,dif_pos j.isLt,width_eq hk h2 i _ j.isLt] at a
    exact digit_inj hp (lat k 0 i j) _ _ _ a
  · intro x
    obtain ⟨a,ha,rfl⟩ := Model.surj x
    choose c hc using fun i (j : Fin (cut p k i)) => digit hp _ (width k i j) (ha i j j.isLt)
    refine ⟨c,Eq.symm ((Model.cls_eq ha (repr_mem hp hk h1 h2 c)).mpr ?_)⟩
    intro i j hj
    rw [Pi.sub_apply,Pi.sub_apply,reprV,dif_pos hj,width_eq hk h2 i j hj]
    exact hc i ⟨j,hj⟩

theorem order_formula :
    Nat.card (M hp hk h1 h2).Ring = p ^ (∑ i : Ix, ∑ j : Fin (cut p k i), width k i j.val) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (digit_bij hp hk h1 h2)),Nat.card_eq_fintype_card]
  simp only [Digits,Fintype.card_pi,Fintype.card_fin,Finset.prod_pow_eq_pow_sum]

theorem order_seven :
    Nat.card (M (p:=7) (k:=1) (by decide) (by decide) (by decide) (by decide)).Ring = 7^53 := by
  rw [order_formula]
  congr 1

end
end Flow.Obstruction
