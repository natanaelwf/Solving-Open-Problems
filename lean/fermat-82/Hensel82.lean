import Local82

noncomputable section
namespace F82
open Polynomial
variable {p : ℕ} [Fact p.Prime]

lemma simple_root (d b t : ℤ_[p])
    (h0 : PadicInt.toZMod (t^2-b*t-d) = 0)
    (h1 : PadicInt.toZMod (2*t-b) ≠ 0) :
    ∃ u : ℤ_[p], u^2 = d+b*u ∧ PadicInt.toZMod u = PadicInt.toZMod t := by
  let f : ℤ_[p][X] := X^2 - C b * X - C d
  have he (z : ℤ_[p]) : aeval z f = z^2-b*z-d := by simp [f]
  have hd : aeval t (derivative f) = 2*t-b := by simp [f];left;ring
  have hu : ‖2*t-b‖ = 1 := PadicInt.isUnit_iff.mp (modunit.mpr h1)
  have hc : ‖aeval t f‖ < ‖aeval t (derivative f)‖^2 := by
    rw [he,hd,hu,one_pow]
    exact (PadicInt.norm_lt_one_iff_dvd _).mpr (modzero.mp h0)
  obtain ⟨u,he',hg,_⟩ := hensels_lemma hc
  rw [hd,hu] at hg
  rw [he] at he'
  refine ⟨u,by linear_combination he',?_⟩
  rw [← sub_eq_zero, ← map_sub]
  exact modzero.mpr ((PadicInt.norm_lt_one_iff_dvd _).mp hg)

lemma s41exists : ∃ u : ℤ_[41], u^2 = 2 ∧ PadicInt.toZMod u = 17 := by
  simpa [map_ofNat] using (simple_root 2 0 (17:ℤ_[41]) (by simp only [map_sub,map_mul,map_pow,map_zero,map_ofNat];decide) (by simp only [map_sub,map_mul,map_zero,map_ofNat];decide))

lemma alphaExists : ∃ u : ℤ_[2], u^2 = 10+u ∧ PadicInt.toZMod u = 0 := by
  simpa using (simple_root 10 1 (0:ℤ_[2]) (by simp only [map_sub,map_mul,map_pow,map_zero,map_ofNat,map_one];decide) (by simp only [map_sub,map_mul,map_zero,map_ofNat,map_one];decide))

def s41 := s41exists.choose
def alpha2 := alphaExists.choose
lemma s41_sq : s41^2 = 2 := s41exists.choose_spec.1
lemma alpha2_sq : alpha2^2 = 10+alpha2 := alphaExists.choose_spec.1
lemma s41_mod : PadicInt.toZMod s41 = 17 := s41exists.choose_spec.2
lemma alpha2_mod : PadicInt.toZMod alpha2 = 0 := alphaExists.choose_spec.2

def al (i : Bool) := if i then 1-alpha2 else alpha2
lemma al_sq (i : Bool) : al i ^2 = 10+al i := by
  cases i <;> simp only [al,Bool.false_eq_true,↓reduceIte] <;> linear_combination alpha2_sq

def ff (p : ℕ) [Fact p.Prime] (x : O p) (h : x^2=2) : F →+* L p :=
  liftQ (Rat.castHom (L p)) (jO p x) (by rw [←map_pow,h,map_ofNat,map_ofNat])

def fk (p : ℕ) [Fact p.Prime] (x y : O p) (h : x^2=2) (g : y^2=41) : K →+* L p :=
  liftQ (ff p x h) (jO p y) (by rw [←map_pow,g,map_ofNat,map_ofNat])

lemma fkS (x y : O p) (h : x^2=2) (g : y^2=41) :
    fk p x y h g S = jO p x := by simp [fk,S,inc,ff,s,root]
lemma fkr (x y : O p) (h : x^2=2) (g : y^2=41) :
    fk p x y h g r = jO p y := by simp [fk,r,root]

def rho (i : Bool) : O 2 := 2*co 2 (al i)-1
lemma rho_sq (i : Bool) : rho i ^2=41 := by
  have h := congrArg (co 2) (al_sq i)
  rw [map_pow,map_add,map_ofNat] at h
  unfold rho
  linear_combination 4*h

def d2 (i : Bool) := fk 2 (piO 2) (rho i) (by simpa using pi_sq 2) (rho_sq i)

def sig (i : Bool) : ℤ_[41] := if i then -s41 else s41
lemma sig_sq (i : Bool) : sig i ^2=2 := by cases i <;> simp [sig,s41_sq]
lemma sig_mod (i : Bool) : PadicInt.toZMod (sig i) = if i then 24 else 17 := by
  cases i <;> simp [sig,s41_mod] ;decide

def d41 (i : Bool) := fk 41 (co 41 (sig i)) (piO 41)
  (by rw [←map_pow,sig_sq,map_ofNat]) (by simpa using pi_sq 41)

lemma d2S (i : Bool) : d2 i S = jO 2 (piO 2) := fkS .. 
lemma d2r (i : Bool) : d2 i r = jO 2 (rho i) := fkr ..
lemma d41S (i : Bool) : d41 i S = jO 41 (co 41 (sig i)) := fkS ..
lemma d41r (i : Bool) : d41 i r = jO 41 (piO 41) := fkr ..

end F82
