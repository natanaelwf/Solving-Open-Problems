import Rational82

noncomputable section
namespace F82
open QuadraticAlgebra
variable {A B : Type} [Field A] [Field B] {x y : A}
def Pos (x : A) := ∀ f : A →+* ℝ, 0 < f x

lemma Pos.map (h : Pos x) (f : A →+* B) : Pos (f x) := fun g => h (g.comp f)
lemma Pos.mul (h : Pos x) (g : Pos y) : Pos (x*y) :=
  fun f => by rw [map_mul]; exact mul_pos (h f) (g f)
lemma Pos.div (h : Pos x) (g : Pos y) : Pos (x/y) :=
  fun f => by rw [map_div₀]; exact div_pos (h f) (g f)
lemma Pos.same (h : Pos x) (he : x ≃₂ y) : Pos y := by
  obtain ⟨t,rfl⟩ := he
  intro f
  have hh := h f
  rw [map_mul,map_pow] at hh
  exact pos_of_mul_pos_left hh (sq_nonneg _)
lemma Pos.ne (h : Pos x) (f : A →+* ℝ) : x ≠ 0 := fun e => (h f).ne' (by rw [e,map_zero])

def emb (d : A) (f : A →+* ℝ) (h : Pos d) :=
  liftQ f (Real.sqrt (f d)) (Real.sq_sqrt (h f).le)

variable {d : A} [Fact (∀ t : A, t^2 ≠ d+0*t)] {w : Ext d}
lemma Pos.comap (hd : Pos d) (h : Pos (algebraMap A (Ext d) x)) : Pos x := by
  intro f
  simpa [emb] using h (emb d f hd)
lemma Pos.qnorm (hd : Pos d) (h : Pos w) : Pos (norm w) := by
  apply Pos.comap hd
  rw [algebraMap_norm_eq_mul_star]
  exact h.mul (h.map (starRingEnd _))

lemma same_norm_lift [CharZero A] (hd : Pos d) (hdisc : Discrete (Ext d))
    (v : Ext d) (hw : Pos w) (hv : Pos v) (hw' : Good w) (hv' : Good v)
    (hne : w ≠ 0) (hne' : v ≠ 0)
    (hn : norm w ≃₂ norm v) :
    ∃ a : A, Pos a ∧ Good a ∧ w ≃₂ v * algebraMap A (Ext d) a := by
  obtain ⟨t,ht⟩ := hn
  have h : norm (w/v) ≃₂ 1 := by
    refine ⟨t,?_⟩
    apply mul_right_cancel₀ (mt norm_eq_zero_iff_eq_zero.mp hne')
    rw [←map_mul,div_mul_cancel₀ _ hne',ht,one_mul,mul_comm]
  have he := div_ne_zero hne hne'
  obtain ⟨x,_,hx⟩ := descent _ he h
  refine ⟨x,Pos.comap hd ((hw.div hv).same hx),
    Good.comap (Good.same hdisc (hw'.div hv') he hx),?_⟩
  obtain ⟨u,hu⟩ := hx
  rw [div_eq_iff hne'] at hu
  exact ⟨u,by rw [hu];ring⟩

lemma opt_pos (h : Pos x) (b : Bool) : Pos (opt b x) := by
  cases b <;> simp [opt]
  · intro f;simp
  · exact h

lemma opt_unit (h : UnitOut x) (b : Bool) : UnitOut (opt b x) := by
  cases b <;> simp [opt]
  · intro p hp a b f;simp
  · exact h

lemma opt_map (f : A →+* B) (b : Bool) (x : A) : f (opt b x) = opt b (f x) := by
  cases b <;> simp [opt]

lemma pos2 : Pos (2:A) := by intro f;rw [map_ofNat];norm_num
lemma pos41 : Pos (41:A) := by intro f;rw [map_ofNat];norm_num

def fReal := emb 2 (Rat.castHom ℝ) pos2
def kReal := emb 41 fReal pos41
def a2 : F := ⟨2,1⟩
def gam : F := ⟨13,8⟩

lemma good_integral_norm {x : Ext d} (hu : UnitOut (norm x))
    (hx : ∀ p [Fact p.Prime], p ≠ 2 → p ≠ 41 → ∀ f : Ext d →+* PadicAlgCl p, ‖f x‖ ≤ 1) :
    UnitOut x := by
  intro p hp a b f
  have h := hu p a b (f.comp (algebraMap A (Ext d)))
  rw [RingHom.comp_apply,algebraMap_norm_eq_mul_star,map_mul,norm_mul] at h
  have hle := hx _ a b (f.comp (starRingEnd _))
  change ‖f (star x)‖ ≤ 1 at hle
  exact le_antisymm (hx _ a b f) (h ▸ mul_le_of_le_one_right (norm_nonneg _) hle)

lemma nA : norm a2 = 2 := by norm_num [a2,qform]
lemma nG : norm gam = 41 := by norm_num [gam,qform]
lemma a2_eq : a2 = 2+s := by ext <;> norm_num [a2,s,root]
lemma gam_eq : gam = 13+8*s := by ext <;> norm_num [gam,s,root]

lemma posA : Pos a2 := by
  intro f
  have hs : f s^2 = 2 := by rw [←map_pow,s_sq,map_ofNat]
  rw [a2_eq,map_add,map_ofNat];nlinarith
lemma posG : Pos gam := by
  intro f
  have hs : f s^2 = 2 := by rw [←map_pow,s_sq,map_ofNat]
  rw [gam_eq,map_add,map_mul,map_ofNat,map_ofNat];nlinarith

lemma unit_s : UnitOut s := UnitOut.of_square (by rw [s_sq];exact unitTwo)
lemma unit_r : UnitOut r := UnitOut.of_square (by rw [r_sq];exact unit41)
lemma unit_S : UnitOut S := unit_s.map inc

lemma normN (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 := by
  simpa using norm_int_le (p:=p) n

lemma unitA : UnitOut a2 := by
  apply good_integral_norm (by rw [nA];exact unitTwo)
  intro p hp a b f
  rw [a2_eq,map_add,map_ofNat]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (p2 a).le (unit_s p a b f).le)
lemma unitG : UnitOut gam := by
  apply good_integral_norm (by rw [nG];exact unit41)
  intro p hp a b f
  rw [gam_eq,map_add,map_mul,map_ofNat,map_ofNat]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_mul,unit_s p a b, mul_one]
  exact max_le (normN p 13) (normN p 8)

theorem classesF (x : F) (hx : Pos x) (h : Good x) :
    ∃ i j k : Bool, x ≃₂ (opt i a2 * opt j gam)*opt k 41 := by
  have hn : 0 < norm x := by simpa using (Pos.qnorm pos2 hx) (Rat.castHom ℝ)
  obtain ⟨i,j,he⟩ := good_rat hn h.qnorm
  let v := opt i a2 * opt j gam
  have hv : Pos v := (opt_pos posA _).mul (opt_pos posG _)
  have hv' : Good v := ((opt_unit unitA _).mul (opt_unit unitG _)).good
  have hnv : norm x ≃₂ norm v := by
    unfold v
    rw [map_mul]
    cases i <;> cases j <;> simpa [opt,nA,nG] using he
  obtain ⟨q,hq,hq',hr⟩ := same_norm_lift pos2 discreteF v hx hv h hv'
    (hx.ne fReal) (hv.ne fReal) hnv
  obtain ⟨b,c,hbc⟩ := good_rat (show 0 < q by simpa using hq (Rat.castHom ℝ)) hq'
  have hqc := hbc.map (algebraMap ℚ F)
  rw [map_mul,opt_map,opt_map,map_ofNat,map_ofNat] at hqc
  have hh : opt b (2:F) ≃₂ 1 := by
    cases b
    · exact Same.refl 1
    · exact ⟨s,by simp [opt,s_sq]⟩
  refine ⟨i,j,c,hr.trans ((Same.refl v).mul (hqc.trans ?_))⟩
  simpa only [one_mul] using hh.mul (Same.refl (opt c (41:F)))

end F82
