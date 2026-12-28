import Hensel82

noncomputable section
namespace F82
open QuadraticAlgebra

def tau41 : L 41 →+* L 41 :=
  IsFractionRing.lift (g := (jO 41).comp (starRingEnd _))
    (j_inj.comp (star_injective))

lemma tau41j (a : O 41) : tau41 (jO 41 a) = jO 41 (star a) :=
  IsFractionRing.lift_algebraMap _ _

lemma d41star (x : K) : tau41 (d41 false x) = d41 false (star x) := by
  have hp : star (piO 41) = -piO 41 := by ext <;> simp [piO,root]
  have hc : star (co 41 (sig false)) = co 41 (sig false) := by ext <;> simp [co]
  simp [d41,fk,ff,tau41j,hp,hc];ring

lemma redstar {p : ℕ} [Fact p.Prime] (a : O p) : red p (star a) = red p a := by
  simp [red]

theorem normred (x : K) (u : O 41) (h : d41 false (inc (norm x)) = jO 41 u) :
    ∃ z : ZMod 41, z^2 = red 41 u := by
  rw [inc,algebraMap_norm_eq_mul_star,map_mul,←d41star] at h
  obtain ⟨a,b,_,hab,he⟩ := coprime_rep (d41 false x)
  have te := congrArg tau41 he
  rw [map_mul,tau41j,tau41j] at te
  have hh : a * star a = u * (b * star b) := by
    apply j_inj
    rw [map_mul,map_mul,map_mul,←he,←te,←h];ring
  have hr := congrArg (red 41) hh
  simp only [map_mul,redstar,←sq] at hr
  have hb : red 41 b ≠ 0 := by
    rcases hab with ha|hb
    · intro hf
      apply unit_iff.mp ha
      simpa [hf] using hr
    exact unit_iff.mp hb
  exact ⟨red 41 a / red 41 b,by rw [div_pow,hr];field_simp⟩

lemma normred' (x : K) (hx : x ≠ 0) (v : F) (k : Bool)
    (he : norm x ≃₂ v * opt k 41) (u : O 41) (h : d41 false (inc v) = jO 41 u) :
    ∃ z : ZMod 41, z^2 = red 41 u ∨ z^2 = -red 41 u := by
  obtain ⟨t,ht⟩ := he
  have hn : norm x ≠ 0 := mt norm_eq_zero_iff_eq_zero.mp hx
  have ht' : t ≠ 0 := fun e => hn (by simp [ht,e])
  have nt : norm (inc t) = t^2 := norm_algebraMap _
  have hv : norm (x / inc t) = v * opt k 41 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ht')
    rw [←nt,←map_mul,div_mul_cancel₀ _ (show inc t ≠ 0 from fun e => ht' (inc.injective (e.trans (map_zero inc).symm))),ht,nt]
  cases k
  · obtain ⟨z,hz⟩ := normred (x / inc t) u (by simpa [hv,opt] using h)
    exact ⟨z,Or.inl hz⟩
  · have nr : norm r = -41 := by simp [r,root,qform]
    have hnr : r ≠ 0 := fun e => by rw [e,QuadraticAlgebra.norm_zero] at nr;norm_num at nr
    have hv' : norm (x / inc t / r) = -v := by
      apply mul_right_cancel₀ (mt norm_eq_zero_iff_eq_zero.mp hnr)
      rw [←map_mul,div_mul_cancel₀ _ hnr,hv,nr]
      simp [opt]
    obtain ⟨z,hz⟩ := normred (x / inc t / r) (-u) (by rw [hv',map_neg,map_neg,h,map_neg])
    exact ⟨z,Or.inr (by simpa using hz)⟩

set_option maxRecDepth 8000 in
lemma noSq41 : ∀ z : ZMod 41, (z^2 ≠ 19 ∧ z^2 ≠ -19) ∧ (z^2 ≠ 26 ∧ z^2 ≠ -26) := by
  decide +kernel

theorem normClasses (x : K) (h : Pos x) (g : Good x) :
    ∃ i k : Bool, norm x ≃₂ opt i (a2 * gam) * opt k 41 := by
  obtain ⟨i,j,k,he⟩ := classesF _ (Pos.qnorm pos41 h) g.qnorm
  cases i <;> cases j
  · exact ⟨false,k,by simpa [opt] using he⟩
  · simp only [opt,Bool.false_eq_true,↓reduceIte,one_mul] at he
    obtain ⟨z,hz⟩ := normred' x (h.ne kReal) gam k he (13+8*co 41 (sig false))
      (by rw [gam_eq,map_add,map_mul,map_ofNat,map_ofNat,←S,map_add,map_mul,map_ofNat,map_ofNat,
        d41S,map_add,map_mul,map_ofNat,map_ofNat])
    have hv : red 41 (13+8*co 41 (sig false)) = 26 := by
      rw [map_add,map_mul,map_ofNat,map_ofNat,red_co,sig_mod];decide
    rw [hv] at hz
    exact False.elim (hz.elim (noSq41 z).2.1 (noSq41 z).2.2)
  · simp only [opt,Bool.false_eq_true,↓reduceIte,mul_one] at he
    obtain ⟨z,hz⟩ := normred' x (h.ne kReal) a2 k he (2+co 41 (sig false))
      (by rw [a2_eq,map_add,map_ofNat,←S,map_add,map_ofNat,d41S,map_add,map_ofNat])
    rw [map_add,map_ofNat,red_co,sig_mod,show (2:ZMod 41)+(if false then 24 else 17) = 19 from by decide] at hz
    exact False.elim (hz.elim (noSq41 z).1.1 (noSq41 z).1.2)
  · exact ⟨true,k,he⟩

end F82
