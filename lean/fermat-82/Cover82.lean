import Kappa82

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 500000
set_option maxRecDepth 16000
attribute [local irreducible] Deep LocalU d2
variable {w q z c l : K} {a : ℕ}

def offset (x : K) := xp*S-x*b0
lemma coeff1 : xp*((xp-e)*offset f+(xp-f)*offset e)=yp^2*(13/4) := by decide +kernel
lemma coeff2 : xp*offset e*offset f=yp^2*2 := by decide +kernel

lemma cover_id (w : K) :
    xp*((xp-e)-offset e*w)*((xp-f)-offset f*w) =
      yp^2*(1-13/4*w+2*w^2) := by
  linear_combination -Pval - w*coeff1 + w^2*coeff2

lemma cover_ns (hw : den w ≠ 0) (hq : q^2=1-13/4*w+2*w^2)
    (hz : z^2=den w*(1-S*w)) : E.Nonsingular (qx w) (qy w q z) := by
  have ht (t : K) : qx w-t=((xp-t)-offset t*w)/den w := by
    unfold qx offset
    field_simp;unfold den;ring
  rw [ns,qy,div_pow,mul_pow,mul_pow,hq,hz,ht,ht,qx]
  have h := congrArg (fun t => (1-S*w)*t/(den w)^3) (cover_id w)
  rw [show yp^2*(1-13/4*w+2*w^2)*(den w*(1-S*w))/(den w^2)^2 =
      (1-S*w)*(yp^2*(1-13/4*w+2*w^2))/den w^3 by field_simp]
  rw [←h];ring

theorem no_cover (ha : 3≤a) (hl : ∀ i, LocalU i l) (hw : w=4*(2^a*l))
    (hq : q^2=1-13/4*w+2*w^2) (hi : ∀ i, Deep i 0 q)
    (hc : q+1=2*c) (hu : ∀ i, LocalU i c)
    {d : Z2} (hd : IsUnit d) (hld : ∀ i, d2 i (l/c) = j2 (co 2 d))
    (hz : z^2=den w*(1-S*w)) : False := by
  have h5 (i : Bool) : Deep i 5 w := by
    rw [hw,show (4:K)=2^2 by norm_num]
    exact ((deep_pow i 2).mul ((deep_pow i a).right (hl i).int)).weaken (by omega)
  have hn := (den_u (h5 false)).ne
  have h := cover_ns hn hq hz
  apply obstruct (A:=pt h) ha hd
  intro i
  have hb : Deep i 5 (z^2-1) := by
    rw [hz,show den w*(1-S*w)-1=(den w-1)-den w*(S*w) by ring]
    exact (den_small (h5 i)).sub (((h5 i).left (deepS i)).left (den_u (h5 i)).int)
  rcases branches hb with h1|h2
  · left;exact nearby ha (hl i) hw (hi i) hc (hu i) h1 _ (hld i) h
  right
  have h' := cover_ns hn hq (z:=-z) (by rwa [neg_sq])
  have he : -pt h = pt h' := by
    unfold pt
    rw [Point.neg_some,Point.some.injEq,negY_eq]
    exact ⟨rfl,by unfold qy;ring⟩
  rw [he];exact nearby ha (hl i) hw (hi i) hc (hu i) h2 _ (hld i) h'
end F82
