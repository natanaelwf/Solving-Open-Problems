import Trio113

namespace Erdos364.Jet
open ATG44 IsUltrametricDist
variable {K L : Type} [NormedField K] [NormedField L]
  [IsUltrametricDist K] [IsUltrametricDist L]
  {J : Jet K L} {x : K} {ρ τ : ℝ}

omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma Controlled.mono (h : J.Controlled ρ x) (ht : τ ≤ ρ) : J.Controlled τ x :=
  ⟨h.1,(mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans h.2⟩

lemma ctrl_nat (J : Jet K L) (h : ρ ≤ 1) (n : ℕ) : J.Controlled ρ (n:K) :=
  Good.controlled (show J.Good (n:K) from natCast_mem J.integral n) h

lemma Controlled.root2 (h : J.Controlled ρ (x^2)) (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (hx : ρ ≤ ‖4*x‖) : J.Controlled (ρ^2) x := by
  have hi := h.1
  rw [norm_pow] at hi
  have h4 : ‖4*x‖ ≤ ‖2*x‖ := by
    rw [show (4:K)*x = 2*(2*x) by ring,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using nat_norm K 2)
  have he := Rel.power_error J x 1
  norm_num at he
  have h₁ := (mul_le_of_le_one_right (norm_nonneg _) hr').trans (he.trans hi)
  have hd := (mul_le_mul_of_nonneg_right (norm_add_le_max (J.D (x^2))
    (-(J.D (x^2)-J.f (2*x)*J.D x))) hr.le)
  rw [max_mul_of_nonneg _ _ hr.le,norm_neg,←sub_eq_add_neg,sub_sub_cancel,
    norm_mul,J.iso] at hd
  rw [map_mul] at hd
  have h₂ := hd.trans (max_le h.2 h₁)
  refine ⟨by nlinarith,?_⟩
  rw [sq,←mul_assoc,mul_comm ‖_‖ ρ]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hx.trans h4)
    (norm_nonneg _)) hr.le).trans h₂
end Erdos364.Jet

namespace D113.Trio
open ATG44 Erdos364 IsUltrametricDist
variable {K L : Type} [NormedField K] [NormedField L]
  [IsUltrametricDist K] [IsUltrametricDist L] {J : Jet K L} {ρ : ℝ}
  {P : Trio K}

structure Smooth (P : Trio K) (J : Jet K L) (ρ : ℝ) : Prop where
  a : J.Controlled ρ P.a
  b : J.Controlled ρ P.b
  c : J.Controlled ρ P.c
  x : J.Controlled ρ P.x
  r : J.Controlled ρ P.r
  y : J.Controlled ρ P.y
  z : J.Controlled ρ P.z

namespace Smooth
variable (h : P.Smooth J ρ) (h0 : 0 < ρ) (h1 : ρ ≤ 1)
omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma mono (h : P.Smooth J ρ) {τ : ℝ} (ht : τ ≤ ρ) : P.Smooth J τ :=
  ⟨h.a.mono ht,h.b.mono ht,h.c.mono ht,h.x.mono ht,h.r.mono ht,h.y.mono ht,h.z.mono ht⟩

include h h0 h1
omit [IsUltrametricDist K] in
lemma B : J.Controlled ρ P.B := h.b.mul h.c h0 h1
lemma G : J.Controlled ρ P.G :=
  ((h.B h0 h1).mul (h.b.sub h.a h0 h1) h0 h1).mul (h.c.sub h.a h0 h1) h0 h1
lemma fourB : J.Controlled ρ (4*P.B) :=
  (show J.Controlled ρ 4 by simpa using J.ctrl_nat h1 4).mul (h.B h0 h1) h0 h1

lemma A {s : K} (hs : J.Controlled ρ s) : J.Controlled ρ (P.A s) := by
  have h2 : J.Controlled ρ 2 := by simpa using J.ctrl_nat h1 2
  have hm : J.Controlled ρ P.M :=
    ((h2.mul h.a h0 h1).mul h.y h0 h1).mul h.z h0 h1
  have hu : J.Controlled ρ P.U := h.a.mul
    ((h.b.add h.c h0 h1).add ((h2.mul (h.B h0 h1) h0 h1).mul h.x h0 h1) h0 h1) h0 h1
  exact hu.add (hm.mul hs h0 h1) h0 h1

lemma V {t : K} (ht : J.Controlled ρ t) : J.Controlled ρ (P.V t) := by
  have h2 : J.Controlled ρ 2 := by simpa using J.ctrl_nat h1 2
  have hv : J.Controlled ρ P.v :=
    (h2.mul (h.B h0 h1) h0 h1).sub (h.a.mul (h.b.add h.c h0 h1) h0 h1) h0 h1
  exact (hv.neg h0 h1).add (h2.mul ht h0 h1) h0 h1

end Smooth
end D113.Trio
