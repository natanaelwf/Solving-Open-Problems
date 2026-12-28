import Dujella.QuadHeight

/-! Two projections of the exceptional set and uniform bounds on their fibres. -/
noncomputable section
namespace D17
open Dn Set

def front (q : Quad) := (q.a,q.b)
def auxPair (n : ℤ) (q : Quad) := (q.a,invariant4 n q)

namespace Large
variable {a b e n k U : ℤ} {S : Set Quad} (hu : Large U)
include hu

theorem front_fibre (hn : n ≠ 0) (hm : |n| ≤ U) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ U^240)
    (hv : ∀ q ∈ S, Valid n q ∧ q.d ≤ U^240 ∧ q.a = a ∧ q.b = b) :
    size S ≤ (U:ℝ)^6 := by
  let T := {x : ℤ | 0 < x ∧ x ≤ U^240 ∧ Sq (a*x+n) ∧ Sq (b*x+n)}
  have ht : T.Finite := (finite_Ioc (0:ℤ) (U^240)).subset (fun _ h => ⟨h.1,h.2.1⟩)
  have h1 := hu.extensions hn hm ha hab hb ht (fun _ h => h)
  have h2 : size S ≤ size (T ×ˢ T) := by
    refine size_inj (ht.prod ht) (fun q => (q.c,q.d)) ?_ ?_
    · intro q hq
      obtain ⟨h,hd,rfl,rfl⟩ := hv q hq
      exact ⟨⟨(initial3 h).cpos,h.cd.le.trans hd,h.sac,h.sbc⟩,
        ⟨(final3 h).cpos,hd,h.sad,h.sbd⟩⟩
    · intro p hp q hq he
      obtain ⟨_,_,hp1,hp2⟩ := hv p hp
      obtain ⟨_,_,hq1,hq2⟩ := hv q hq
      cases p
      cases q
      exact (Quad.mk.injEq _ _ _ _ _ _ _ _).mpr
        ⟨hp1.trans hq1.symm,hp2.trans hq2.symm,Prod.mk.inj he⟩
  rw [size_prod] at h2
  exact h2.trans ((mul_le_mul h1 h1 (size_nn T) (pow_nonneg hu.rpos.le _)).trans_eq
    (pow_add (U:ℝ) 3 3).symm)

theorem small_count (hn : n ≠ 0) (hm : |n| ≤ U) (hs : S.Finite)
    (hv : ∀ q ∈ S, Valid n q ∧ q.d ≤ U^240 ∧ small4 n U q) :
    size S ≤ (U:ℝ)^72 := by
  refine project_pow hs front hu (i:=66) (j:=6) ?_ ?_
  · apply hu.pairs (hs.image front) n (i:=64)
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨h,hd,hl⟩ := hv q hq
    have hb := h.bc.le.trans (h.cd.le.trans hd)
    have t := initial3 h
    exact ⟨t.pos,t.bpos,hu.pair_bound t.pos t.bpos (t.ab.le.trans hb) hb,t.sab,hl⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨h,hd,_⟩ := hv p hp
    refine hu.front_fibre hn hm h.pos h.ab (h.bc.le.trans (h.cd.le.trans hd)) ?_
    rintro q ⟨hq,he⟩
    exact ⟨(hv q hq).1,(hv q hq).2.1,Prod.mk.inj he⟩

theorem aux_fibre (hn : n ≠ 0) (hm : |n| ≤ U) (hs : S.Finite)
    (ha : 0 < a) (he : 0 < e) (hne : e ≠ a*n) (hp : a*e ≤ U^125)
    (hv : ∀ q ∈ S, Valid n q ∧ q.d ≤ U^240 ∧ q.a = a ∧ invariant4 n q = e) :
    size S ≤ (U:ℝ)^9 := by
  refine project_pow hs Quad.b hu (i:=3) (j:=6) ?_ ?_
  · have h1 := hp.trans (hu.grow (by decide : 125 ≤ 240))
    have h2 := (le_mul_of_one_le_right ha.le (show 1 ≤ e from he)).trans h1
    have h3 := (le_mul_of_one_le_left he.le (show 1 ≤ a from ha)).trans h1
    refine hu.two_squares ha he (hu.abs_bound ha.le h2) (hu.abs_bound he.le h3)
      (hm.trans (hu.cast_up (by decide))) (hu.abs_bound (sq_nonneg n)
        ((small_bound hm).trans (hu.grow (by decide)))) ?_ (hs.image _) ?_
    · intro hh
      apply hne
      exact mul_right_cancel₀ hn (show e*n=a*n*n by linarith only [hh])
    · rintro _ ⟨q,hq,rfl⟩
      obtain ⟨h,hd,hq1,hq2⟩ := hv q hq
      have t := initial3 h
      rw [← hq1,← hq2,mul_comm (invariant4 n q)]
      exact ⟨hu.abs_bound t.bpos.le (h.bc.le.trans (h.cd.le.trans hd)),t.sab,t.second⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨h,hd,hp1,_⟩ := hv p hp
    refine hu.front_fibre hn hm h.pos h.ab (h.bc.le.trans (h.cd.le.trans hd)) ?_
    rintro q ⟨hq,he⟩
    obtain ⟨hh,hd',hq1,_⟩ := hv q hq
    exact ⟨hh,hd',hq1.trans hp1.symm,he⟩

theorem large_count (hk : 0 < k) (hm : |k^2| ≤ U) (hs : S.Finite)
    (hv : ∀ q ∈ S, Valid (k^2) q ∧ q.d ≤ U^240 ∧ ¬main4 (k^2) q ∧ ¬small4 (k^2) U q) :
    size S ≤ (U:ℝ)^75 := by
  refine project_pow hs (auxPair (k^2)) hu (i:=66) (j:=9) ?_ ?_
  · apply hu.pairs (hs.image _) ((k^2)^2) (i:=64)
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨h,hd,he,hl⟩ := hv q hq
    obtain ⟨h1,_,h2⟩ := hu.invariant_bound hk hm h hd he hl
    have ht := (initial3 h).first
    have h3 := (small_bound hm).trans (hu.grow (by decide : 2 ≤ 125))
    exact ⟨h.pos,h1,h2.trans (hu.grow (by decide)),ht,
      hu.root_bound ht (hu.plus h2 h3) (by decide)⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨h,hd,he,hl⟩ := hv p hp
    obtain ⟨h1,h2,h3⟩ := hu.invariant_bound hk hm h hd he hl
    refine hu.aux_fibre (sq_pos_of_pos hk).ne' hm (hs.subset (fun _ h => h.1))
      h.pos h1 h2 h3 ?_
    rintro q ⟨hq,he⟩
    exact ⟨(hv q hq).1,(hv q hq).2.1,Prod.mk.inj he⟩

theorem quad_error {N : ℕ} (hk : 0 < k) (hm : |k^2| ≤ U) (hN : (N:ℤ) ≤ U^240) :
    size (irregular4 (k^2) N) ≤ (U:ℝ)^76 := by
  have hs : (irregular4 (k^2) N).Finite := (finite_window _ _).subset (fun _ h => h.1)
  rw [size_split hs (small4 (k^2) U)]
  refine hu.rplus (i:=75) ?_ ?_
  · refine le_trans (hu.small_count (sq_pos_of_pos hk).ne' hm
      (hs.subset (fun _ h => h.1)) ?_) (hu.rgrow (by decide))
    rintro q ⟨⟨⟨h,hd⟩,_⟩,hl⟩
    exact ⟨h,hd.trans hN,hl⟩
  · refine hu.large_count hk hm (hs.subset (fun _ h => h.1)) ?_
    rintro q ⟨⟨⟨h,hd⟩,he⟩,hl⟩
    exact ⟨h,hd.trans hN,he,hl⟩

end Large
end D17
