import Norm82

/-! Totally positive generators from two norm descents. -/
noncomputable section
namespace F82
open QuadraticAlgebra

def alK : K := ⟨⟨1/2,0⟩,⟨1/2,0⟩⟩
def bst : K := 205+32*r
def eta : K := 9+alK*(S-1)
lemma alK2 : 2*alK = 1+r := by
  ext <;> norm_num [alK,r,root]
lemma alKsq : alK^2 = 10+alK := by
  ext <;> norm_num [alK,sq]
lemma nb : norm bst = 41 := by
  rw [qform];ext <;> norm_num [bst,r,root,sq]
lemma neeta : norm eta = a2*gam := by
  rw [qform];ext <;> norm_num [eta,alK,S,inc,s,root,a2,gam,sq]
lemma pos_trace {x : K} (hn : Pos (norm x)) (ht : Pos (x + star x)) : Pos x := by
  intro f
  have h := hn (f.comp inc)
  rw [RingHom.comp_apply,inc,algebraMap_norm_eq_mul_star,map_mul] at h
  have h' := ht f
  rw [map_add] at h'
  rcases mul_pos_iff.mp h with h|h
  · exact h.1
  · linarith [h.1,h.2]
lemma posb : Pos bst := by
  apply pos_trace (by rw [nb];exact pos41)
  have he : bst + star bst = 410 := by ext <;> norm_num [bst,r,root]
  intro f;rw [he,map_ofNat];norm_num
lemma poseta : Pos eta := by
  apply pos_trace (by rw [neeta];exact posA.mul posG)
  have he : eta + star eta = 17+S := by ext <;> norm_num [eta,alK,S,inc,s,root]
  intro f;rw [he,map_add,map_ofNat]
  have hs : f S ^2 = 2 := by rw [←map_pow,S_sq,map_ofNat]
  nlinarith

lemma ub : UnitOut bst := by
  apply good_integral_norm (by rw [nb];exact unit41)
  intro p hp a b f
  rw [bst,map_add,map_mul,map_ofNat,map_ofNat]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_mul,unit_r p a b, mul_one]
  exact max_le (normN p 205) (normN p 32)

lemma ueta : UnitOut eta := by
  apply good_integral_norm (by rw [neeta];exact unitA.mul unitG)
  intro p hp a b f
  have ha : ‖f alK‖ ≤ 1 := by
    have h := congrArg f alK2
    rw [map_mul,map_ofNat,map_add,map_one] at h
    calc
      _ = ‖(2:PadicAlgCl p) * f alK‖ := by rw [norm_mul,p2 a,one_mul]
      _ ≤ 1 := by
        rw [h]
        exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (by simp) (unit_r p a b f).le)
  rw [eta,map_add,map_ofNat,map_mul,map_sub,map_one]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  refine max_le (normN p 9) ?_
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) ha).trans
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (unit_S p a b f).le (by simp))

def rep (i k b c : Bool) : K := (opt i eta * opt k bst) * (opt b (inc a2) * opt c (inc gam))

theorem classesK (x : K) (hx : Pos x) (h : Good x) :
    ∃ i k b c : Bool, x ≃₂ rep i k b c := by
  obtain ⟨i,k,he⟩ := normClasses _ hx h
  let v := opt i eta * opt k bst
  have hv : Pos v := (opt_pos poseta _).mul (opt_pos posb _)
  have hv' : Good v := ((opt_unit ueta _).mul (opt_unit ub _)).good
  have hnv : norm x ≃₂ norm v := by
    unfold v
    rw [map_mul]
    cases i <;> cases k <;> simpa [opt,neeta,nb] using he
  obtain ⟨q,hq,hq',hr⟩ := same_norm_lift pos41 discreteK v hx hv h hv'
    (hx.ne kReal) (hv.ne kReal) hnv
  obtain ⟨b,c,l,hbc⟩ := classesF _ hq hq'
  have hqc := hbc.map inc
  rw [map_mul,map_mul,opt_map,opt_map,opt_map,map_ofNat] at hqc
  have hh : opt l (41:K) ≃₂ 1 := by
    cases l
    · exact Same.refl 1
    · exact ⟨r,by simp [opt,r_sq]⟩
  refine ⟨i,k,b,c,hr.trans ((Same.refl v).mul (hqc.trans ?_))⟩
  simpa only [mul_one] using (Same.refl (opt b (inc a2) * opt c (inc gam))).mul hh
end F82
