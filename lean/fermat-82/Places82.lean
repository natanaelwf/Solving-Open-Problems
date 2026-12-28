import Coords82

noncomputable section
namespace F82
open QuadraticAlgebra
def rt (i : Bool) : ℝ := if i then -Real.sqrt 41 else Real.sqrt 41
def st (i : Bool) : ℝ := if i then -Real.sqrt 2 else Real.sqrt 2
def phiF (i : Bool) : F →+* ℝ := liftQ (Rat.castHom ℝ) (st i)
  (by cases i <;> simp [st])
def phi (i j : Bool) : K →+* ℝ := liftQ (phiF j) (rt i)
  (by rw [map_ofNat];cases i <;> simp [rt])

lemma phi_ex (g : K →+* ℝ) : ∃ i j, g = phi i j := by
  have hr : g r ^2 = Real.sqrt 41 ^2 := by rw [←map_pow,r_sq,map_ofNat,Real.sq_sqrt (by norm_num)]
  have hs : g S ^2 = Real.sqrt 2 ^2 := by rw [←map_pow,S_sq,map_ofNat,Real.sq_sqrt (by norm_num)]
  obtain ⟨i,hi⟩ : ∃ i, g r = rt i := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨j,hj⟩ : ∃ j, g S = st j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have hi' (z : F) : g (inc z) = phiF j z := by
    have he := decomp (g.comp inc) z
    have hR (a : ℚ) : (g.comp inc) (algebraMap ℚ F a) = (a:ℝ) := by
      exact DFunLike.congr_fun (RingHom.ext_rat ((g.comp inc).comp (algebraMap ℚ F)) (Rat.castHom ℝ)) a
    rw [hR,hR] at he
    change g (inc z) = _ + _ * g S at he
    rw [he,hj];rfl
  refine ⟨i,j,RingHom.ext fun x => ?_⟩
  rw [decomp g x]
  change g (inc _) + g (inc _) * g r = _
  rw [hi',hi',hi];rfl

lemma phi_vec (i j : Bool) (a b c d : ℚ) :
    phi i j (vec a b c d) = (a:ℝ) + b*rt i + c*st j + d*(rt i*st j) := by
  simp [phi,phiF,vec];ring
lemma evec : e = vec (41/2) (-3/2) (-41/2) (5/2) := by decide +kernel
lemma fvec : f = vec 41 (-5) (-41/2) (3/2) := by decide +kernel

lemma sq_bounds :
    64031/10000 < Real.sqrt 41 ∧ Real.sqrt 41 < 64032/10000 ∧
    14142/10000 < Real.sqrt 2 ∧ Real.sqrt 2 < 14143/10000 ∧
    90553/10000 < Real.sqrt 41 * Real.sqrt 2 ∧ Real.sqrt 41 * Real.sqrt 2 < 90554/10000 := by
  have a := Real.sq_sqrt (show (0:ℝ) ≤ 41 by norm_num)
  have b := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have c : (Real.sqrt 41 * Real.sqrt 2)^2 = 82 := by rw [mul_pow,a,b];norm_num
  have aux {x : ℝ} (h : 0 ≤ x) {a b : ℝ} (ha : a^2 < x^2) (hb : x^2 < b^2)
      (hp : 0 < b) : a < x ∧ x < b := by constructor <;> nlinarith
  have ar : 64031/10000 < Real.sqrt 41 ∧ Real.sqrt 41 < 64032/10000 :=
    aux (by positivity) (by rw [a];norm_num) (by rw [a];norm_num) (by norm_num)
  have br : 14142/10000 < Real.sqrt 2 ∧ Real.sqrt 2 < 14143/10000 :=
    aux (by positivity) (by rw [b];norm_num) (by rw [b];norm_num) (by norm_num)
  exact ⟨ar.1,ar.2,br.1,br.2,aux (by positivity) (by rw [c];norm_num) (by rw [c];norm_num) (by norm_num)⟩

abbrev g0 := phi false false
abbrev g1 := phi true true
abbrev g2 := phi false true
abbrev g3 := phi true false
lemma places :
    0 < g0 e ∧ g0 f < 0 ∧ 0 < g0 xp ∧ 0 < g0 xr ∧
    0 < g1 e ∧ g1 e < g1 f ∧ g1 e < g1 xp ∧ g1 e < g1 xr ∧
    0 < g2 e ∧ g2 xp < g2 e ∧ g2 e < g2 xr ∧
    g3 e < 0 ∧ g3 xr < 0 := by
  obtain ⟨a,b,c,d,h,j⟩ := sq_bounds
  rw [evec,fvec]
  norm_num [g0,g1,g2,g3,xp,xr,phi_vec,rt,st]
  all_goals constructor <;> first | linarith | skip
  all_goals repeat' first | constructor | linarith
end F82
