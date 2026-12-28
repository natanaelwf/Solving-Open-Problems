import Arco113
import Certificado113
import Aplicacao113

/-! Vertical estimates before bounding the degree of the auxiliary extension. -/
noncomputable section
namespace D113
open ATG44 NumberField Real
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {H : ℝ}

lemma Point.arch_bound {X : Point E} (h : X.Certified) (hH : 1 ≤ H)
    (hg : X.Gap (20*((deg E:ℝ)*H))) (hl : log X.loss ≤ 48+160*(deg E:ℝ)^2*H)
    (σ : E →+* ℂ) : |log ‖σ X.w‖| ≤ 2200*(deg E:ℝ)^3*H := by
  have hh : 0 ≤ H := by linarith
  have he := deg_one E
  by_cases hf : X.Far
  · have hb := X.height_bound h hf hg (by positivity) (le_refl (deg E))
    have ha : (deg E:ℝ) ≤ deg E*H := le_mul_of_one_le_right (by positivity) hH
    have hd : (deg E:ℝ)*H ≤ (deg E:ℝ)^2*H :=
      mul_le_mul_of_nonneg_right (by nlinarith) hh
    have hr := log_le_sub_one_of_pos (by linarith : 0 < (deg E:ℝ))
    have ht : height X.w ≤ 1100*(deg E:ℝ)^2*H := by
      unfold Limit at hb
      linarith only [hb,hr,ha,hd,he,hl]
    refine (abs_log_le X.wn σ).trans ?_
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (deg E:ℝ))]
  · rw [show ‖σ X.w‖ = 1 from by_contra fun h' => hf ⟨σ,h'⟩,log_one,abs_zero]
    positivity

lemma Trio.Cover.vertical {P : Trio E} (Y : P.Cover) {S : Selector E}
    (h : P.Small H) (hs : P.Safe H) (hf : P.Seen S)
    (hb : ∀ φ ∈ S.bad, Box (2*H) (S.b φ)) :
    Box (30000*(deg E:ℝ)^3*H) P.x := by
  obtain ⟨X,hx,hc,hl⟩ := Y.certify hf h hb
  have hu := Point.arch_bound hc h.large (Y.arch_gap h hs hx) hl
  rw [hx] at hu
  have hh : 0 ≤ H := by linarith [h.large]
  refine (Y.upper_x h (by positivity) hu).mono ?_
  have hi : (deg E:ℝ) ≤ (deg E:ℝ)^3 := le_self_pow₀ (deg_one E) (by decide)
  linarith only [mul_le_mul_of_nonneg_right hi hh,show 0 ≤ (deg E:ℝ)*H by positivity]

end D113
