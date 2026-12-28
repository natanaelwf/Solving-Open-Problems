import Dujella.Forest

noncomputable section
namespace D17
open Set Filter Topology Real
variable {f : Cost} {P : ℕ → Mask} {x : ℝ} {k q : ℕ} {A : ℝ → Set Node}

theorem Forest.comparison (H : Forest k f P A) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in atTop,
      size (hyper f P x) - B*x ≤ size (inc (A x)) ∧
      size (inc (A x)) ≤ size (hyper f P x) + B*x := by
  obtain ⟨L,hL,hb⟩ := H.shape.bound
  let n := (k:ℤ)^2
  let c := size (Node.core n)
  let d : ℝ := n.natAbs
  let r : ℝ := (2*k^2:ℕ)
  have hk := H.hk
  have hn : n ≠ 0 := by unfold n; positivity
  have hc : 0 ≤ c := size_nn _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hr : 0 ≤ r := Nat.cast_nonneg _
  refine ⟨r*L+c*L+d,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hx0 := zero_le_one.trans hx
  let D := {p ∈ A x | p.a = p.b}
  have he : size (A x) = 2*size (inc (A x)) + size D :=
    Node.half_count (H.finite x) (H.symm x)
  have he' : size D ≤ d := Node.diag_est hn (fun _ hp => H.good hp)
  have hu : size (A x) ≤ 2*size (hyper f P x) + c*count f full x := H.high hx0
  have hl : 2*size (hyper f P x) - 2*r*count f full x ≤ size (A x) := H.low hx0
  have h1 := mul_le_mul_of_nonneg_left (hb x hx0) hr
  have h2 := mul_le_mul_of_nonneg_left (hb x hx0) hc
  have h3 := mul_le_mul_of_nonneg_left hx hd
  have h4 := mul_nonneg hc (count_nn f full x)
  have h5 := mul_nonneg hr (count_nn f full x)
  constructor <;> linarith only [h1,h2,h3,h4,h5,hl,hu,he,he',hd,size_nn D]

theorem Forest.limit (H : Forest k f P A) :
    LogLimit (fun x => size (inc (A x))) (average f (k^2) P) := by
  obtain ⟨B,hB⟩ := H.comparison
  exact (H.shape.hyper_limit (pow_pos H.hk 2) H.time H.masks).transfer hB

theorem density_full (hf : Shape f) (hq : 0 < q) :
    density f q full = primitiveArea f :=
  tendsto_nhds_unique (hf.primitive_periodic (P:=full) hq (fun _ _ _ => Iff.rfl)) hf.primitive

theorem average_full (hf : Shape f) (hq : 0 < q) :
    average f q (fun _ => full) = primitiveArea f := by
  unfold average
  simp only [density_full hf hq,Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact mul_div_cancel₀ _ (by positivity)

theorem cube_average_pos (hk : 0 < k) : 0 < average cusp (k^2) (pass k) := by
  have hq : 0 < k^2 := by positivity
  have hq' : 0 < (↑(k^2:ℕ):ℝ) := by positivity
  have he : pass k (k^2) = full :=
    funext fun v => propext ⟨fun _ => trivial,fun _ => pass_full k v⟩
  refine Finset.sum_pos' (fun i _ =>
    div_nonneg (cusp_shape.density_nn hq (pass_period k i)) hq'.le) ?_
  exact ⟨k^2, Finset.mem_Icc.mpr ⟨hq,le_rfl⟩,
    by rw [he,density_full cusp_shape hq]; exact div_pos cusp_shape.primitive_pos hq'⟩

namespace Node
variable {p : Node} {t : ℤ} {v : Vec}

theorem top_criterion : ((model t v).top:ℝ) ≤ x ↔ (t:ℝ)*triangle v ≤ x := by
  rw [model_top,triangle]; push_cast; rfl

theorem vol_criterion (ht : 0 ≤ t) (hx : 0 ≤ x) :
    ((model t v).vol:ℝ) ≤ 4*x^3 ↔ (t:ℝ)*cusp v ≤ x := by
  have h0 : (0:ℝ) ≤ t := by exact_mod_cast ht
  rw [model_vol,← pow_le_pow_iff_left₀ (mul_nonneg h0 (cusp_nn v)) hx (by decide : (3:ℕ) ≠ 0),
    mul_pow,cusp_pow]
  push_cast
  rw [mul_assoc]
  constructor <;> intro h <;> linarith only [h]

theorem triangle_forest (hk : 0 < k) :
    Forest k triangle (fun _ => full) (triplesBase ((k:ℤ)^2)) := by
  have hk' : 0 < (k:ℤ) := by positivity
  refine ⟨hk,triangle_shape,(fun _ _ _ => rfl),(fun _ _ _ _ => Iff.rfl),
    fin_triples _,(fun h => h.1),symm_triples _,?_,?_,?_⟩
  · intro x _ p w hp hw
    have ht := (baseline hp.1 hp.1.rpos w).top
    have hh := top_criterion.mp (le_trans (show ((model 1 (vec w)).top:ℝ) ≤
      ((p.walk w).top:ℝ) by exact_mod_cast ht) hw.2)
    simpa using hh
  · intro x _ z ht hh
    have hl := (bracket (t:=(z.1:ℤ)) hk' z.2).1.top
    have he := top_criterion.mp (le_trans (show ((model z.1 (vec z.2)).top:ℝ) ≤
      ((generate k z).top:ℝ) by exact_mod_cast hl) hh.2)
    exact ⟨ht,(primitive z.2).1,⟨trivial,(primitive z.2).2⟩,by simpa using he⟩
  · intro x _ z ht _ hh
    refine ⟨(source_root hk' (by exact_mod_cast ht)).1.walk_good z.2,?_⟩
    have hu := (bracket (t:=(z.1:ℤ)) hk' z.2).2.top
    apply le_trans (show ((generate k z).top:ℝ) ≤ ((model ((z.1:ℤ)+2*k) (vec z.2)).top:ℝ)
      by exact_mod_cast hu)
    rw [top_criterion]
    push_cast
    exact hh

theorem cusp_forest (hk : 0 < k) : Forest k cusp (pass k) (quadsBase k) := by
  have hk' : 0 < (k:ℤ) := by positivity
  refine ⟨hk,cusp_shape,(fun a b h => funext fun v => propext (pass_time k a b v h)),
    pass_period k,fin_quads k,(fun h => h.1),symm_quads k,?_,?_,?_⟩
  · intro x hx p w hp hw
    have ht := (baseline hp.1 hp.1.rpos w).vol (model_nonneg zero_le_one _)
    have hh := (vol_criterion zero_le_one hx).mp (le_trans (show ((model 1 (vec w)).vol:ℝ) ≤
      ((p.walk w).vol:ℝ) by exact_mod_cast ht) hw.2.2)
    simpa using hh
  · intro x hx z ht hh
    have hz := Int.natCast_nonneg z.1
    have hl := (bracket (t:=(z.1:ℤ)) hk' z.2).1.vol (model_nonneg hz _)
    have he := (vol_criterion hz hx).mp (le_trans (show ((model z.1 (vec z.2)).vol:ℝ) ≤
      ((generate k z).vol:ℝ) by exact_mod_cast hl) hh.2.2)
    exact ⟨ht,(primitive z.2).1,⟨(exact_pass hk ht _).mp hh.2.1,(primitive z.2).2⟩,
      by simpa using he⟩
  · intro x hx z ht hh hl
    have hv : (generate k z).good ((k:ℤ)^2) :=
      (source_root hk' (by exact_mod_cast ht)).1.walk_good z.2
    refine ⟨hv,(exact_pass hk ht _).mpr hh,?_⟩
    have hu := (bracket (t:=(z.1:ℤ)) hk' z.2).2.vol
      ⟨hv.1.le,hv.2.1.le,hv.2.2.1⟩
    apply le_trans (show ((generate k z).vol:ℝ) ≤ ((model ((z.1:ℤ)+2*k) (vec z.2)).vol:ℝ)
      by exact_mod_cast hu)
    rw [vol_criterion (by positivity) hx]
    push_cast
    exact hl

end Node

theorem square_principal (hk : 0 < k) :
    LogLimit (fun x => size (inc (triplesBase ((k:ℤ)^2) x))) (primitiveArea triangle) := by
  simpa only [average_full triangle_shape (pow_pos hk 2)] using (Node.triangle_forest hk).limit

theorem quad_principal (hk : 0 < k) :
    LogLimit (fun x => size (inc (quadsBase k x))) (average cusp (k^2) (pass k)) :=
  (Node.cusp_forest hk).limit
end D17
