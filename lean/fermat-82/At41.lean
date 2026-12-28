import Roots82

noncomputable section
namespace F82

lemma d41a : 2*d41 false alK = 1+jO 41 (piO 41) := by
  rw [←d41r,←map_one (d41 false),←map_add,←alK2,map_mul,map_ofNat]

def Eta41 := 18+(1+piO 41)*(s'-1)
def ba41 := piO 41 * 5+32
def aa41 := 2+s'
def gg41 := 13+8*s'

lemma d41eta : d41 false eta ≃₂ jO 41 (2*Eta41) := by
  refine ⟨1/2,?_⟩
  rw [eta,map_add,map_mul,map_sub,d41S,map_one,map_ofNat]
  simp only [Eta41,s',map_add,map_mul,map_sub,map_one,map_ofNat]
  linear_combination ((jO 41 (co 41 (sig false))-1)/2)*d41a
lemma d41b : d41 false bst = jO 41 (piO 41 * ba41) := by
  rw [ba41,mul_add,←mul_assoc,←sq,pi_sq]
  simp only [bst,map_add,map_mul,map_natCast,map_ofNat,d41r]
  norm_num;ring
lemma d41a2 : d41 false (inc a2) = jO 41 aa41 := by
  rw [a2_eq,map_add,map_ofNat,←S,map_add,map_ofNat,d41S,aa41,map_add,map_ofNat];rfl
lemma d41gam : d41 false (inc gam) = jO 41 gg41 := by
  rw [gam_eq,map_add,map_mul,map_ofNat,map_ofNat,←S,map_add,map_mul,map_ofNat,map_ofNat,
    d41S,gg41,map_add,map_mul,map_ofNat,map_ofNat];rfl
lemma odd41 (i b c : Bool) : ∃ u : O 41, IsUnit u ∧
    d41 false (rep i true b c) ≃₂ jO 41 (piO 41*u) := by
  refine ⟨opt i (2*Eta41)*ba41*(opt b aa41 * opt c gg41),?_,?_⟩
  · have op {x : O 41} (j : Bool) (hx : IsUnit x) : IsUnit (opt j x) := by
      cases j; exact isUnit_one;exact hx
    refine IsUnit.mul (IsUnit.mul (op _ ?_) ?_) (IsUnit.mul (op _ ?_) (op _ ?_)) <;>
      apply unit_iff.mpr <;>
      simp only [Eta41,ba41,aa41,gg41,map_add,map_mul,map_sub,map_one,map_ofNat,red_pi,redS'] <;>
      decide
  obtain ⟨t,ht⟩ : d41 false (opt i eta) ≃₂ jO 41 (opt i (2*Eta41)) := by
    cases i
    · simp [opt,Same.refl]
    · exact d41eta
  refine ⟨t,?_⟩
  have mp (j : Bool) (x : O 41) : jO 41 (opt j x) = opt j (jO 41 x) := by
    cases j <;> simp [opt]
  unfold rep
  rw [map_mul,map_mul,map_mul,ht,show opt true bst = bst from rfl,d41b,opt_map,opt_map,d41a2,d41gam]
  simp only [map_mul,mp]
  ring

abbrev Idx := Bool × Bool × Bool
def code (i : Idx) := rep i.1 false i.2.1 i.2.2

lemma class_after41 {x u v : K} {U V : O 41}
    (hu : UnitOut u) (hv : UnitOut v)
    (hsu : d41 false (u*scale41^2) = jO 41 U)
    (hsv : d41 false (v*scale41^2) = jO 41 V) (hU : IsUnit U) (hV : IsUnit V)
    (hx : Pos x) {y : K} (hy : y ≠ 0) (h : y^2=x*(x-u)*(x-v)) :
    ∃ i, x ≃₂ code i := by
  have hn := hx.ne kReal
  obtain ⟨i,k,b,c,he⟩ := classesK _ hx (good_curve discreteK hu hv hn hy h)
  cases k
  · exact ⟨(i,b,c),he⟩
  obtain ⟨a,ha,he'⟩ := odd41 i b c
  have hx' : x*scale41^2 ≃₂ rep i true b c := Same.trans ⟨scale41,rfl⟩ he
  have hn' : d41 false (x*scale41^2) ≠ 0 := by
    rw [←map_zero (d41 false),Ne,d41 false |>.injective.eq_iff]
    exact mul_ne_zero hn (pow_ne_zero 2 scale41ne)
  exfalso
  apply even_x hU hV ha ((hx'.map (d41 false)).trans he') hn'
  rw [←hsu,←hsv,←map_sub,←map_sub,←map_mul,←map_mul]
  rw [←map_one (d41 false)]
  apply Same.map
  exact ⟨y*scale41^3,by rw [one_mul,mul_pow,h];ring⟩
end F82
