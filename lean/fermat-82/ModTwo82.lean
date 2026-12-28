import Places82
import Kummer82

/-! Generation modulo doubling suffices for the argument. -/
noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 1600000

variable {t : K} {g : K →+* ℝ} {A Z : Pt}
def plus (g : K →+* ℝ) (t : K) (A : Pt) : Prop := 0 < g (mu t A)
lemma plus_add (ht : t=0 ∨ t=e) (h : 0 < g (mu t A) * g (mu t Z)) : plus g t (A+Z) := by
  obtain ⟨v,hv⟩ := mu_add ht A Z
  have hn : v ≠ 0 := fun he => mu_ne ht (A+Z) (by simp [hv,he])
  have hg : g v ≠ 0 := fun hv => hn (g.injective (hv.trans (map_zero g).symm))
  unfold plus;rw [hv,map_mul,map_mul,map_pow]
  exact mul_pos h (sq_pos_of_ne_zero hg)

lemma keep (ht : t=0 ∨ t=e) (h : plus g t A) (j : plus g t Z) : plus g t (A+Z) :=
  plus_add ht (mul_pos h j)

def Back (C : Pt → Prop) (Z : Pt) := ∀ A, C (A+Z) → C A
lemma move (C H : Pt → Prop) (A Z : Pt) (h : H A) (hZ : ∀ Y, H Y → H (Y+Z))
    (hc : Back C Z) (ht : t=0 ∨ t=e) (hg : g (mu t Z) < 0) :
    ∃ Y, H Y ∧ plus g t Y ∧ (C Y → C A) := by
  have hn := g.injective.ne (mu_ne ht A)
  rw [map_zero] at hn
  rcases lt_or_gt_of_ne hn with hh|hh
  · exact ⟨A+Z,hZ _ h,plus_add ht (mul_pos_of_neg_of_neg hh hg),hc _⟩
  exact ⟨A,h,hh,id⟩

def RealPos (Y : Pt) := ((plus g0 0 Y ∧ plus g1 e Y) ∧ plus g2 e Y) ∧ plus g3 0 Y

theorem adjust (C : Pt → Prop) (hT : Back C T) (hU : Back C U)
    (hP : Back C P) (hR : Back C R) (X : Pt) :
    ∃ Y, RealPos Y ∧ (C Y → C X) := by
  obtain ⟨h0,hf,hp,hr,h1,hl,ip,ir,h2,jp,jr,h3,kr⟩ := places
  have ht : g0 (mu 0 T) < 0 := by
    change g0 (adj (der 0) (0-0)) < 0
    rw [sub_zero,adj,ite_eq_left rfl,dz,map_mul]
    exact mul_neg_of_pos_of_neg h0 hf
  have hu : g1 (mu e U) < 0 := by
    change g1 (adj (der e) (e-e)) < 0
    rw [sub_self,adj,ite_eq_left rfl,de,map_mul,map_sub]
    exact mul_neg_of_pos_of_neg h1 (sub_neg.mpr hl)
  have gu : plus g0 0 U := by
    change 0 < g0 (adj (der 0) (e-0))
    rw [sub_zero,adj,ite_eq_right e_ne];exact h0
  have pp := plain (ns.mpr Pval) neP
  have rr := plain (ns.mpr Rval) neR
  have p0 : plus g0 0 P := by unfold plus P;rw [pp.1];exact hp
  have p1 : plus g1 e P := by unfold plus P;rw [pp.2,map_sub];exact sub_pos.mpr ip
  have p2 : g2 (mu e P) < 0 := by unfold P;rw [pp.2,map_sub];exact sub_neg.mpr jp
  have r0 : plus g0 0 R := by unfold plus R;rw [rr.1];exact hr
  have r1 : plus g1 e R := by unfold plus R;rw [rr.2,map_sub];exact sub_pos.mpr ir
  have r2 : plus g2 e R := by unfold plus R;rw [rr.2,map_sub];exact sub_pos.mpr jr
  have r3 : g3 (mu 0 R) < 0 := by unfold R;rw [rr.1];exact kr
  obtain ⟨X1,_,a,ca⟩ := move C (fun _ => True) X T trivial (fun _ h => h) hT (Or.inl rfl) ht
  obtain ⟨X2,b,c,cb⟩ := move C (plus g0 0) X1 U a
    (fun _ h => keep (Or.inl rfl) h gu) hU (Or.inr rfl) hu
  obtain ⟨X3,d,l,cc⟩ := move C (fun Y => plus g0 0 Y ∧ plus g1 e Y) X2 P ⟨b,c⟩
    (fun _ h => ⟨keep (Or.inl rfl) h.1 p0,keep (Or.inr rfl) h.2 p1⟩) hP (Or.inr rfl) p2
  obtain ⟨X4,k,j,cd⟩ := move C (fun Y => (plus g0 0 Y ∧ plus g1 e Y) ∧ plus g2 e Y) X3 R ⟨d,l⟩
    (fun _ h => ⟨⟨keep (Or.inl rfl) h.1.1 r0,keep (Or.inr rfl) h.1.2 r1⟩,
      keep (Or.inr rfl) h.2 r2⟩) hR (Or.inl rfl) r3
  exact ⟨X4,⟨k,j⟩,fun h => ca (cb (cc (cd h)))⟩

lemma toPos {x y : K} (h : E.Nonsingular x y) (hy : y ≠ 0) (hs : RealPos (pt h)) :
    Pos x ∧ Pos (x-e) := by
  obtain ⟨h0,hf,_,_,h1,_,_,_,h2,_,_,h3,_⟩ := places
  obtain ⟨hx,he⟩ := plain h hy
  simp only [RealPos,plus,hx,he,map_sub] at hs
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := hs
  have hh : 0 < g0 (x-e) := by
    have hm := congrArg g0 (ns.mp h)
    rw [map_pow,map_mul,map_mul,map_sub g0 x f] at hm
    have hn := g0.injective.ne hy
    rw [map_zero] at hn
    have hl := sq_pos_of_ne_zero hn
    rw [hm] at hl
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hl (sub_nonneg.mpr (hf.trans a).le)) a.le
  constructor
  · intro z;obtain ⟨i,j,rfl⟩ := phi_ex z
    cases i <;> cases j
    · exact a
    · exact h2.trans (sub_pos.mp c)
    · exact d
    · exact h1.trans (sub_pos.mp b)
  intro z;obtain ⟨i,j,rfl⟩ := phi_ex z
  rw [map_sub]
  cases i <;> cases j
  · rwa [map_sub] at hh
  · exact c
  · exact sub_pos.mpr (h3.trans d)
  · exact b

lemma byAffine (C : Pt → Prop) (hk : ∀ Z, Z+Z=0 → C Z) (X : Pt)
    (hh : ∀ {x y : K} (h : E.Nonsingular x y), y ≠ 0 → X = pt h → C X) : C X := by
  cases X with
  | zero => apply hk;rw [←Point.zero_def,zero_add]
  | some x y h =>
    by_cases hy : y=0
    · subst y;exact hk _ (killed h)
    exact hh h hy rfl

theorem modTwo (C : Pt → Prop) (hk : ∀ Z, Z+Z=0 → C Z)
    (hd : ∀ Z, C (Z+Z)) (hT : Back C T) (hU : Back C U)
    (hP : Back C P) (hQ : Back C Q) (hR : Back C R) (X : Pt) : C X := by
  have ker (V : Pt) (a : mu 0 V ≃₂ 1) (b : mu e V ≃₂ 1) : C V := by
    apply byAffine C hk
    rintro x y h hy rfl
    obtain ⟨h1,h2⟩ := plain h hy
    have hn := mu_ne (Or.inl rfl) (pt h)
    have hn' := mu_ne (Or.inr rfl) (pt h)
    rw [h1] at a hn
    rw [h2] at b hn'
    obtain ⟨Z,hz⟩ := halve_of h hn hn' a b
    rw [←hz];exact hd _
  obtain ⟨Y,hY,c⟩ := adjust _ hT hU hP hR X
  apply c
  apply byAffine C hk
  rintro x y h hy rfl
  obtain ⟨hx,he⟩ := toPos h hy hY
  obtain ⟨h1,h2⟩ := plain h hy
  rcases pos_classes hx he hy (ns.mp h) with ⟨a,b⟩|⟨a,b⟩
  · exact ker _ (by rw [h1];exact a) (by rw [h2];exact b)
  apply hP
  apply hQ
  rw [add_assoc]
  apply ker
  · apply (mu_add (Or.inl rfl) _ _).trans
    rw [h1]
    exact (a.trans (pq1.symm (mu_ne (Or.inl rfl) _))).left
  · apply (mu_add (Or.inr rfl) _ _).trans
    rw [h2]
    exact (b.trans (pq2.symm (mu_ne (Or.inr rfl) _))).left
end F82
