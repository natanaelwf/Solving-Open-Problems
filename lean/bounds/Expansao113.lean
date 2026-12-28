import Determinante113

/-! Three columns close to a common direction. -/
noncomputable section
namespace D113
open Real
variable {K : Type} [Field K] {p q r : Fin 3 → K}

lemma int_det (hp : ∀ i, IsIntegral ℤ (p i)) (hq : ∀ i, IsIntegral ℤ (q i))
    (hr : ∀ i, IsIntegral ℤ (r i)) : IsIntegral ℤ (det p q r) :=
  ((((hp 1).mul (hq 2)).sub ((hp 2).mul (hq 1))).mul (hr 0) |>.add
    ((((hp 2).mul (hq 0)).sub ((hp 0).mul (hq 2))).mul (hr 1))).add
      ((((hp 0).mul (hq 1)).sub ((hp 1).mul (hq 0))).mul (hr 2))

lemma map_det (σ : K →+* ℂ) (p q r : Fin 3 → K) :
    σ (det p q r) = det (σ ∘ p) (σ ∘ q) (σ ∘ r) := by simp [det]

lemma det_norm {p q r : Fin 3 → ℂ} {A B C : ℝ} (hp : ∀ i, ‖p i‖ ≤ A)
    (hq : ∀ i, ‖q i‖ ≤ B) (hr : ∀ i, ‖r i‖ ≤ C) : ‖det p q r‖ ≤ 6*A*B*C := by
  have hA := (norm_nonneg _).trans (hp 0)
  have hB := (norm_nonneg _).trans (hq 0)
  have h (i j k : Fin 3) : ‖(p i*q j-p j*q i)*r k‖ ≤ (A*B+A*B)*C := by
    rw [norm_mul]
    refine mul_le_mul ((norm_sub_le _ _).trans ?_) (hr _) (norm_nonneg _) (by positivity)
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (hp _) (hq _) (norm_nonneg _) hA)
      (mul_le_mul (hp _) (hq _) (norm_nonneg _) hA)
  unfold det
  apply (norm_add_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add (h 1 2 0) (h 2 0 1))) (h 0 1 2)).trans
    (by linarith)

def col (a : Fin 3 → ℂ) (x : ℂ) := fun i => a i*x

lemma expand_det (a e f g : Fin 3 → ℂ) (x y z : ℂ) :
    det (col a x+e) (col a y+f) (col a z+g) =
      det (col a x) f g + det e (col a y) g + det e f (col a z) + det e f g := by
  simp only [det,Pi.add_apply,col]
  ring

def Approx (a : Fin 3 → ℂ) (x : ℂ) (p : Fin 3 → ℂ) (u t : ℝ) :=
  (∀ i, ‖col a x i‖ ≤ exp (u+t)) ∧ ∀ i, ‖p i-col a x i‖ ≤ exp (-u)

lemma approx_det {a p q r : Fin 3 → ℂ} {x y z : ℂ} {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hp : Approx a x p u t) (hq : Approx a y q u t) (hr : Approx a z r u t) :
    ‖det p q r‖ ≤ 24*exp (-u+t) := by
  let e := p-col a x
  let f := q-col a y
  let g := r-col a z
  have he : ∀ i, ‖e i‖ ≤ exp (-u) := hp.2
  have hf : ∀ i, ‖f i‖ ≤ exp (-u) := hq.2
  have hg : ∀ i, ‖g i‖ ≤ exp (-u) := hr.2
  have hh := det_norm he hf (fun i => (hg i).trans (exp_monotone
    (show -u ≤ u+t by linarith)))
  have h1 := det_norm hp.1 hf hg
  have h2 := det_norm he hq.1 hg
  have h3 := det_norm he hf hr.1
  have h4 : exp (-u+t) = exp (u+t)*exp (-u)*exp (-u) := by
    rw [←exp_add,←exp_add];congr 1;ring
  rw [show p = col a x+e from (add_sub_cancel _ _).symm,
      show q = col a y+f from (add_sub_cancel _ _).symm,
      show r = col a z+g from (add_sub_cancel _ _).symm,
      expand_det,h4]
  apply (norm_add_le _ _).trans
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) hh).trans ?_
  linarith

end D113
