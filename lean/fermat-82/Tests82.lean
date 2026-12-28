import Hensel82

/-! Local criteria after clearing denominators. -/
noncomputable section
namespace F82
variable {p : ℕ} [Fact p.Prime]
variable {a b c e f : O p} {x : L p}

def Simple (a : O p) : Prop := ¬ piO p ^ 2 ∣ a

lemma no_pi {a : O p} (ha : IsUnit a) : ¬piO p ∣ a := mt dvd_pi.mp (unit_iff.mp ha)

lemma integral {a b : O p} (ha : Simple a) (he : jO p a * x^2 = jO p b) :
    ∃ t : O p, b = a*t^2 := by
  obtain ⟨u,v,_,huv,hx⟩ := coprime_rep x
  have h : a*u^2 = b*v^2 := by
    apply j_inj
    rw [map_mul,map_mul,map_pow,map_pow,←hx,mul_pow,←mul_assoc,he]
  have hv : IsUnit v := by
    by_contra hn
    have hd := dvd_pi.mpr (not_not.mp (mt unit_iff.mpr hn))
    apply ha
    rw [←((huv.resolve_right hn).pow 2).dvd_mul_right (b:=a),h]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _
  obtain ⟨t,ht⟩ := hv.dvd (a:=u)
  refine ⟨t,mul_right_cancel₀ (pow_ne_zero 2 hv.ne_zero) ?_⟩
  rw [←h,ht];ring

lemma norm_rep (v : L p) : ∃ u t : O p, (t = 1 ∨ u = 1) ∧ v * jO p t = jO p u := by
  obtain ⟨a,b,_,h,he⟩ := coprime_rep v
  rcases h with ha|hb
  · obtain ⟨c,hc⟩ := ha.dvd (a:=b)
    refine ⟨1,c,Or.inr rfl,mul_left_cancel₀ (j_nz ha.ne_zero) ?_⟩
    rw [mul_left_comm,←map_mul,←hc,he,map_one,mul_one]
  · obtain ⟨c,hc⟩ := hb.dvd (a:=a)
    refine ⟨c,1,Or.inl rfl,mul_right_cancel₀ (j_nz hb.ne_zero) ?_⟩
    rw [map_one,mul_one,he,hc,map_mul,mul_comm]

def Test (a b c e f : O p) : Prop :=
  ∃ t u v w : O p, (t = 1 ∨ u = 1) ∧
    a*u^2-e*t^2 = b*v^2 ∧ a*u^2-f*t^2 = c*w^2

lemma test_of (ha : x ≃₂ jO p a) (hb : x-jO p e ≃₂ jO p b)
    (hc : x-jO p f ≃₂ jO p c) (bs : Simple b) (cs : Simple c) : Test a b c e f := by
  obtain ⟨y,hy⟩ := ha
  obtain ⟨u,t,hh,he⟩ := norm_rep y
  have ht : x * jO p t ^ 2 = jO p (a*u^2) := by
    rw [hy,mul_assoc,←mul_pow,he,map_mul,map_pow]
  have aux (b e : O p) (h : x-jO p e ≃₂ jO p b) (hs : Simple b) :
      ∃ v : O p, a*u^2-e*t^2 = b*v^2 := by
    obtain ⟨z,hz⟩ := h
    apply integral (x:=z*jO p t) hs
    rw [mul_pow,←mul_assoc,←hz,sub_mul,ht,map_sub,map_mul (jO p) e,map_pow]
  obtain ⟨v,hv⟩ := aux _ _ hb bs
  obtain ⟨w,hw⟩ := aux _ _ hc cs
  exact ⟨t,u,v,w,hh,hv,hw⟩

lemma no_odd_square {u : O p} (hu : IsUnit u) (h : jO p (piO p * u) ≃₂ 1) : False := by
  obtain ⟨v,hv⟩ := h.sq
  have hs : Simple (1:O p) :=
    fun h => no_pi isUnit_one ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h)
  obtain ⟨w,hw⟩ := integral (x:=v) (b:=piO p*u) hs (by rw [map_one,one_mul,hv])
  have hh := congrArg (red p) hw
  simp [red_pi] at hh
  obtain ⟨k,hk⟩ := dvd_pi.mpr (eq_zero_of_pow_eq_zero hh.symm)
  apply no_pi hu
  refine ⟨k^2,mul_left_cancel₀ pi_nz ?_⟩
  rw [hw,hk];ring

theorem even_x (he : IsUnit e) (hf : IsUnit f) (ha : IsUnit a)
    (hx : x ≃₂ jO p (piO p * a)) (hx' : x ≠ 0)
    (h : x * (x-jO p e) * (x-jO p f) ≃₂ 1) : False := by
  obtain ⟨v,hv⟩ := hx
  have hv' : v ≠ 0 := fun g => hx' (by simp [hv,g])
  obtain ⟨u,t,ht,hut,heq⟩ := coprime_rep v
  have hu : u ≠ 0 := fun g => mul_ne_zero hv' (j_nz ht) (by rw [heq,g,map_zero])
  let y := piO p * a * u^2
  have hy : jO p y = x * jO p t ^ 2 := by
    unfold y
    rw [hv,mul_assoc _ (v^2),←mul_pow,heq,map_mul,map_pow]
  have hc : jO p (piO p * (a * (y-e*t^2) * (y-f*t^2))) ≃₂ 1 := by
    obtain ⟨w,hw⟩ := h.sq
    refine ⟨w * jO p t ^3 / jO p u,?_⟩
    rw [one_mul,div_pow,eq_div_iff (pow_ne_zero 2 (j_nz hu)),←map_pow,←map_mul]
    rw [show piO p * (a * (y-e*t^2) * (y-f*t^2))*u^2 =
      y*(y-e*t^2)*(y-f*t^2) by unfold y;ring]
    simp only [map_mul,map_pow,map_sub,hy]
    rw [mul_pow,←hw];ring
  by_cases htu : IsUnit t
  · have hunit (b : O p) (hb : IsUnit b) : IsUnit (y-b*t^2) := by
      apply unit_iff.mpr
      simp [y,red_pi,unit_iff.mp hb,unit_iff.mp htu]
    exact no_odd_square ((ha.mul (hunit e he)).mul (hunit f hf)) hc
  obtain ⟨z,hz⟩ := dvd_pi.mpr (not_not.mp (mt unit_iff.mpr htu))
  have hu' := hut.resolve_right htu
  let g := fun b : O p => a*u^2-b*piO p*z^2
  have hg (b : O p) : y-b*t^2 = piO p*g b := by unfold y g;rw [hz];ring
  have hg' (b : O p) : IsUnit (g b) := by
    apply unit_iff.mpr
    simp [g,red_pi,unit_iff.mp ha,unit_iff.mp hu']
  rw [hg,hg] at hc
  obtain ⟨w,hw⟩ := hc.sq
  apply no_odd_square ((ha.mul (hg' e)).mul (hg' f))
  refine ⟨w / jO p (piO p),?_⟩
  rw [one_mul,div_pow,←hw,eq_div_iff (pow_ne_zero 2 (j_nz pi_nz)),←map_pow,←map_mul]
  congr 1;ring

end F82
