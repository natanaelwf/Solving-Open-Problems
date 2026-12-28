import Enum82
import Reduce82

noncomputable section
namespace F82

variable {n : ℕ}
lemma alamod (hn : n ≤ 4) (o : Bool) :
    redN n (alO o) = if o then 7 else -6 := by
  have h : redN n (32:O 2) = 0 := by
    apply (redN_zero _).mpr
    exact (pow_dvd_pow _ (hn.trans (by decide : 4 ≤ 5))).trans (by norm_num)
  cases o <;> simp only [alO,al26e,al7e,↓reduceIte,Bool.false_eq_true,map_add,
    map_sub,map_neg,map_mul,map_ofNat (co 2),h,zero_mul,add_zero,sub_zero,map_ofNat]

lemma baseRed (hn : n ≤ 4) (o : Bool) (j : Idx) : redN n (base2 o j) =
    (if o && j.1 && j.2.1 then 9+8*root (2:ZMod (2^n)) else
    opt j.1 (9+(if o then 7 else -6)*(root (2:ZMod (2^n))-1)) *
    opt j.2.1 (2+root (2:ZMod (2^n)))) * opt j.2.2 (13+8*root (2:ZMod (2^n))) := by
  have h : redN n (16:O 2) = 0 := by
    apply (redN_zero _).mpr
    exact (pow_dvd_pow _ hn).trans (by norm_num)
  have ho (b : Bool) (x : O 2) : redN n (opt b x) = opt b (redN n x) := by
    cases b <;> simp [opt]
  simp only [base2,map_mul,apply_ite (redN n),map_add,ho,show (16:OA n) = 0 by rwa [map_ofNat] at h,zero_mul,add_zero,alamod hn,redN_pi,map_ofNat,map_sub,
    map_one,root]

lemma baseSim (o : Bool) (j : Idx) : Simple (base2 o j) := by
  apply simple1
  rw [baseRed (by decide)]
  revert o j
  decide +kernel

lemma redE2 (o : Bool) : redN 4 (e2 o) = first16 o := by
  simp only [e2,D2,map_mul,map_sub,map_add,map_neg,map_one,map_ofNat,redN_pi,alamod (by decide : 4 ≤ 4)]
  revert o;decide +kernel
lemma redF2 (o : Bool) : redN 4 (f2 o) = last16 o := by
  simp only [f2,D2,map_mul,map_sub,map_add,map_neg,map_ofNat,redN_pi,alamod (by decide : 4 ≤ 4)]
  revert o;decide +kernel

theorem sat_of {o : Bool} {i j : Idx}
    (h : Test (base2 o i) (base2 o j) (base2 o (mix i j)) (e2 o) (f2 o)) : sat o i j := by
  obtain ⟨t,u,v,w,ht,hv,hw⟩ := h
  have hr (k : Idx) : redN 4 (base2 o k) = vals o k := baseRed (by decide) _ _
  replace hv := congrArg (redN 4) hv
  replace hw := congrArg (redN 4) hw
  simp only [map_sub,map_mul,map_pow,redE2,redF2,hr] at hv hw
  unfold sat satisfies
  dsimp only
  rcases ht with ht|ht
  · rw [ht,map_one,one_pow] at hv hw
    refine List.any_eq_true.mpr ⟨_,sq16 (redN 4 u),?_ ⟩
    rw [Bool.or_eq_true];left;rw [Bool.and_eq_true]
    exact ⟨List.any_eq_true.mpr ⟨_,sq16 (redN 4 v),beq_iff_eq.mpr hv⟩,
       List.any_eq_true.mpr ⟨_,sq16 (redN 4 w),beq_iff_eq.mpr hw⟩⟩
  · rw [ht,map_one,one_pow] at hv hw
    refine List.any_eq_true.mpr ⟨_,sq16 (redN 4 t),?_ ⟩
    rw [Bool.or_eq_true];right;rw [Bool.and_eq_true]
    exact ⟨List.any_eq_true.mpr ⟨_,sq16 (redN 4 v),beq_iff_eq.mpr hv⟩,
       List.any_eq_true.mpr ⟨_,sq16 (redN 4 w),beq_iff_eq.mpr hw⟩⟩

lemma mix_same (i j : Idx) : code i * code j ≃₂ code (mix i j) := by
  have hm (a b : Bool) (x : K) : opt a x * opt b x ≃₂ opt (a ^^ b) x := by
    cases a <;> cases b <;> simp [opt,Same.refl]
    exact ⟨x,by ring⟩
  have h := (hm i.1 j.1 eta).mul ((hm i.2.1 j.2.1 (inc a2)).mul (hm i.2.2 j.2.2 (inc gam)))
  obtain ⟨t,ht⟩ := h
  refine ⟨t,?_⟩
  simp only [code,mix,rep,show opt false bst = 1 from rfl,mul_one]
  linear_combination ht

theorem pos_classes {x y : K} (hx : Pos x) (he : Pos (x-e))
    (hy : y ≠ 0) (h : y^2=x*(x-e)*(x-f)) :
    (x ≃₂ 1 ∧ x-e ≃₂ 1) ∨ (x ≃₂ inc gam ∧ x-e ≃₂ eta * inc a2) := by
  obtain ⟨i,hi⟩ := class_after41 ue uf es fs ue' uf' hx hy h
  obtain ⟨j,hj⟩ := class_after41 ue.neg (show UnitOut (f-e) by rw [←neg_sub];exact uef.neg) (U:=-e') (V:=f'-e')
    (by rw [neg_mul,map_neg,es,map_neg])
    (by rw [sub_mul,map_sub,fs,es,map_sub])
    ue'.neg uef' he hy (by rw [h];ring)
  have hf : x-f ≃₂ code (mix i j) := by
    have hn := mul_ne_zero (hx.ne kReal) (he.ne kReal)
    have g : (x-f)*(x*(x-e)) ≃₂ 1 := ⟨y,by rw [h];ring⟩
    exact (g.cancel hn).trans ((hi.mul hj).trans (mix_same i j))
  have hs (o : Bool) : sat o i j := by
    apply sat_of
    have he' := (hj.map (d2 o)).trans (base2map o _)
    have hf' := (hf.map (d2 o)).trans (base2map o _)
    rw [map_sub,de2] at he'
    rw [map_sub,df2] at hf'
    exact test_of ((hi.map (d2 o)).trans (base2map o _)) he' hf' (baseSim _ _) (baseSim _ _)
  rcases cert16 i j (hs false) (hs true) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left;simpa [code,rep,opt] using And.intro hi hj
  · right;simpa [code,rep,opt] using And.intro hi hj
end F82
