import Dujella.Fibres
import Dujella.Windows

/-! Counting strictly increasing triples is the unordered convention. -/
noncomputable section
namespace D17
open Set
abbrev Three := ℤ × ℤ × ℤ
def window3 (n : ℤ) (N : ℕ) :=
  {p : Three | Triple n p.1 p.2.1 p.2.2 ∧ p.2.2 ≤ (N:ℤ)}
def D3 (n : ℤ) (N : ℕ) := (window3 n N).ncard
def irregular3 (n : ℤ) (N : ℕ) :=
  {p ∈ window3 n N | p.2.2 ≠ upper n p.1 p.2.1}

variable {a b c n U : ℤ} {N : ℕ}
theorem fin3 (n : ℤ) (N : ℕ) : (window3 n N).Finite := by
  have h := finite_Icc (1:ℤ) (N:ℤ)
  apply (h.prod (h.prod h)).subset
  rintro ⟨a,b,c⟩ ⟨⟨ha,hab,hbc,_⟩,hc⟩
  simp only [mem_prod,mem_Icc] at *
  omega

theorem node_extension {p : Node} (h : p.good n) (hi : p.a < p.b) :
    Triple n p.a p.b p.top ∧ p.top = upper n p.a p.b := by
  have he := h.2.2.2
  refine ⟨⟨h.1,hi,h.child_lt.2,⟨p.r,he⟩,⟨p.a+p.r,?_⟩,⟨p.b+p.r,?_⟩⟩,?_⟩
  · unfold Node.top; nlinarith
  · unfold Node.top; nlinarith
  · rw [upper,rt_eq h.2.2.1 he]; rfl

theorem regular3_exact (n : ℤ) (N : ℕ) :
    size {p ∈ window3 n N | p.2.2 = upper n p.1 p.2.1} =
      size (inc (triplesBase n N)) := by
  symm
  refine size_bij (fun p : Node => (p.a,p.b,p.top)) ?_ ?_ ?_
  · rintro p ⟨⟨h,hl⟩,hi⟩
    have he := node_extension h hi
    exact ⟨⟨he.1,by exact_mod_cast hl⟩,he.2⟩
  · rintro ⟨a,b,r⟩ _ ⟨d,e,s⟩ _ he
    simp only [Prod.mk.injEq,Node.top,Node.mk.injEq] at *
    omega
  · rintro ⟨a,b,c⟩ ⟨⟨h,hc⟩,he⟩
    change Triple n a b c at h
    change c = upper n a b at he
    let p : Node := ⟨a,b,rt (a*b+n)⟩
    have hh : p.good n := ⟨h.pos,h.bpos,rt_nn _,h.sab.sq⟩
    have hl : p.top = c := he.symm
    refine ⟨p,⟨⟨hh,?_⟩,h.ab⟩,?_⟩
    · rw [hl]; change c ≤ (N:ℤ) at hc; exact_mod_cast hc
    · dsimp only; rw [hl]

theorem triple_decomposition (n : ℤ) (N : ℕ) :
    (D3 n N:ℝ) = size (inc (triplesBase n N)) + size (irregular3 n N) := by
  change size (window3 n N) = _
  rw [size_split (fin3 n N) (fun p => p.2.2 = upper n p.1 p.2.1),regular3_exact]
  rfl

namespace Large
variable (hu : Large U)
include hu

theorem root_bound {z : ℤ} {i j : ℕ} (hz : Sq z) (h : z ≤ U^i) (hij : i ≤ j*2) :
    rt z ≤ U^j := by
  apply le_of_sq_le_sq _ (pow_nonneg hu.pos.le _)
  rw [hz.sq,← pow_mul]
  exact h.trans (hu.grow hij)

omit hu in
theorem small_bound (hm : |n| ≤ U) : n^2 ≤ U^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hm 2

theorem small_three (hm : |n| ≤ U) : 3*|n| ≤ U^2 := by
  rw [sq]
  exact mul_le_mul (by have := hu.bot; omega) hm (abs_nonneg _) hu.pos.le

theorem irr3_root (hn : n ≠ 0) (hm : |n| ≤ U) (h : Triple n a b c)
    (hc : c ≤ U^240) (he : c ≠ upper n a b) : rt (a*b+n) ≤ U^122 := by
  have hpair : a*b ≤ U^242 := by
    by_cases hab : 3*|n| ≤ a*b
    · by_cases hl : n^2 < c
      · exact (h.gap hn hab hl he).trans
          (mul_cap (i:=2) (j:=240) (sq_nonneg n) h.cpos.le (small_bound hm) hc)
      · have h1 := (le_of_not_gt hl).trans (small_bound hm)
        have h2 := h.bc.le.trans h1
        exact (mul_cap h.pos.le h.bpos.le (h.ab.le.trans h2) h2).trans (hu.grow (by decide))
    · exact ((le_of_not_ge hab).trans (hu.small_three hm)).trans (hu.grow (by decide))
  exact hu.root_bound h.sab (hu.plus hpair
    (((le_abs_self _).trans hm).trans (hu.cast_up (by decide)))) (by decide)

theorem pair_bound (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ U^240) (hb' : b ≤ U^240) :
    a*b ≤ U^5000 :=
  (mul_cap ha.le hb.le ha' hb').trans (hu.grow (by decide))

theorem triple_error (hn : n ≠ 0) (hm : |n| ≤ U) (hN : (N:ℤ) ≤ U^240) :
    size (irregular3 n N) ≤ (U:ℝ)^127 := by
  let S := irregular3 n N
  let f (z : Three) := (z.1,z.2.1)
  have hs : S.Finite := (fin3 n N).subset (fun _ h => h.1)
  refine project_pow hs f hu (i:=124) (j:=3) ?_ ?_
  · apply hu.pairs (hs.image f) n (i:=122)
    rintro _ ⟨z,⟨⟨h,hc⟩,he⟩,rfl⟩
    have hb := h.bc.le.trans (hc.trans hN)
    exact ⟨h.pos,h.bpos,hu.pair_bound h.pos h.bpos (h.ab.le.trans hb) hb,
      h.sab,hu.irr3_root hn hm h (hc.trans hN) he⟩
  · rintro ⟨a,b⟩ ⟨⟨a',b',c⟩,⟨⟨h,hc⟩,_⟩,he⟩
    simp only [f,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    let T := {z ∈ S | f z = (a',b')}
    have ht : T.Finite := hs.subset (fun _ hz => hz.1)
    let g (z : Three) := z.2.2
    have hi : InjOn g T := by
      intro u hu' v hv he'
      exact Prod.ext (Prod.mk.inj (hu'.2.trans hv.2.symm)).1
        (Prod.ext (Prod.mk.inj (hu'.2.trans hv.2.symm)).2 he')
    change size T ≤ _
    rw [← size_image g hi]
    refine hu.extensions hn hm h.pos h.ab (h.bc.le.trans (hc.trans hN)) (ht.image g) ?_
    rintro _ ⟨⟨x,y,z⟩,⟨⟨⟨hh,hl⟩,_⟩,eq⟩,rfl⟩
    simp only [f,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨hh.cpos,hl.trans hN,hh.sac,hh.sbc⟩
end Large
end D17
