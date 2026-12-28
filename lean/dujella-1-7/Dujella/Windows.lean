import Dujella.Hyperbola
import Dujella.Cubic
import Mathlib.Algebra.BigOperators.Field

noncomputable section
namespace D17
open Set Filter Topology Real

def triplesBase (n : ℤ) (x : ℝ) := {p : Node | p.good n ∧ (p.top:ℝ) ≤ x}
def quadsBase (k : ℕ) (x : ℝ) :=
  {p : Node | p.good ((k:ℤ)^2) ∧ (k:ℤ)^2 ∣ p.vol ∧ (p.vol:ℝ) ≤ 4*x^3}
def inc (S : Set Node) := {p ∈ S | p.a < p.b}
def symmSet (S : Set Node) := ∀ p ∈ S, p.flip ∈ S

namespace Node
variable {p q : Node} {k : ℕ} {x : ℝ} {n : ℤ}

theorem flip_inj : Function.Injective flip := fun _ _ he => congrArg flip he
@[simp] theorem flip_top (p : Node) : p.flip.top = p.top := by simp [flip,top,add_comm p.a p.b]
@[simp] theorem flip_vol (p : Node) : p.flip.vol = p.vol := by simp only [flip,vol]; ring

theorem symm_triples (n : ℤ) (x : ℝ) : symmSet (triplesBase n x) := by
  rintro p ⟨h,hx⟩
  exact ⟨h.flip_good,by rwa [flip_top]⟩

theorem symm_quads (k : ℕ) (x : ℝ) : symmSet (quadsBase k x) := by
  rintro p ⟨h,hd,hx⟩
  exact ⟨h.flip_good,by rwa [flip_vol],by rwa [flip_vol]⟩

theorem diagonal_bound (hn : n ≠ 0) (h : p.good n) (he : p.a = p.b) : p.a ≤ |n| := by
  have hp : (p.r-p.a)*(p.r+p.a) = n := by
    have hh := h.2.2.2
    rw [← he] at hh
    nlinarith
  have hd : p.r+p.a ∣ |n| := by
    rw [dvd_abs]
    exact ⟨_,by rw [mul_comm]; exact hp.symm⟩
  have := Int.le_of_dvd (abs_pos.mpr hn) hd
  have := h.ab
  omega

theorem diag_est {S : Set Node} (hn : n ≠ 0) (hg : ∀ p ∈ S, p.good n) :
    size {p ∈ S | p.a = p.b} ≤ n.natAbs := by
  rw [← size_Icc]
  refine size_inj (finite_Icc _ _) (fun p => p.a.toNat) ?_ ?_
  · rintro p ⟨hp,he⟩
    have := (hg p hp).1
    have := diagonal_bound hn (hg p hp) he
    have := Int.natCast_natAbs n
    change 1 ≤ p.a.toNat ∧ p.a.toNat ≤ n.natAbs
    exact ⟨by omega,by omega⟩
  · rintro ⟨a,b,r⟩ ⟨hp,he⟩ ⟨u,v,s⟩ ⟨hq,hf⟩ hh
    obtain ⟨ha,_,hr,hr'⟩ := hg _ hp
    obtain ⟨hu,_,hs,hs'⟩ := hg _ hq
    dsimp only at *
    have eax : a=u := by omega
    have ebx : b=v := by omega
    rw [eax,ebx] at hr'
    exact Node.mk.injEq _ _ _ _ _ _ |>.mpr ⟨eax,ebx,by nlinarith⟩

theorem half_count {S : Set Node} (hf : S.Finite) (hs : symmSet S) :
    size S = 2*size (inc S) + size {p ∈ S | p.a=p.b} := by
  have hi : (inc S).Finite := hf.subset (fun _ h => h.1)
  have hj : (flip '' inc S).Finite := hi.image _
  have hd : {p ∈ S | p.a=p.b}.Finite := hf.subset (fun _ h => h.1)
  have h1 : Disjoint (inc S) (flip '' inc S) := by
    apply disjoint_left.mpr
    rintro _ h ⟨p,hp,rfl⟩
    exact (not_lt.mpr hp.2.le) h.2
  have h2 : Disjoint (inc S ∪ flip '' inc S) {p ∈ S | p.a=p.b} := by
    apply disjoint_left.mpr
    rintro _ (h|⟨p,hp,rfl⟩) hd'
    · exact h.2.ne hd'.2
    · exact hp.2.ne hd'.2.symm
  have he : inc S ∪ flip '' inc S ∪ {p ∈ S | p.a=p.b} = S := by
    apply Set.Subset.antisymm
    · rintro _ ((h|⟨p,hp,rfl⟩)|h)
      · exact h.1
      · exact hs _ hp.1
      · exact h.1
    · intro p hp
      rcases lt_trichotomy p.a p.b with h|h|h
      · exact Or.inl (Or.inl ⟨hp,h⟩)
      · exact Or.inr ⟨hp,h⟩
      · exact Or.inl (Or.inr ⟨p.flip,⟨hs p hp,h⟩,rfl⟩)
  have hh := size_union (hi.union hj) hd h2
  rw [he,size_union hi hj h1,size_image _ flip_inj.injOn,← two_mul] at hh
  exact hh

theorem fin_triples (n : ℤ) (x : ℝ) : (triplesBase n x).Finite := by
  have hi := finite_Icc (0:ℤ) (⌊x⌋₊:ℤ)
  apply ((hi.prod (hi.prod hi)).image (fun z => mk z.1 z.2.1 z.2.2)).subset
  rintro p ⟨h,hx⟩
  have ht : p.top ≤ (⌊x⌋₊:ℤ) := by
    have := h.ab
    have hp : 0 ≤ p.top := by unfold top; omega
    have hh : (p.top.toNat:ℝ) ≤ x := by
      simpa only [Int.cast_natCast] using
        (show ((p.top.toNat:ℤ):ℝ) ≤ x by rwa [Int.toNat_of_nonneg hp])
    exact Int.toNat_le.mp (Nat.le_floor hh)
  have := h.ab
  unfold top at ht
  refine ⟨(p.a,p.b,p.r),?_,rfl⟩
  simp only [mem_prod,mem_Icc]
  omega

theorem good.rpos (hp : p.good ((k:ℤ)^2)) : 0 < p.r := by
  have ⟨ha,hb,hr,he⟩ := hp
  nlinarith [mul_pos ha hb,sq_nonneg (k:ℤ)]

theorem fin_quads (k : ℕ) (x : ℝ) : (quadsBase k x).Finite := by
  apply (fin_triples ((k:ℤ)^2) (4*x^3)).subset
  rintro p ⟨h,_,hx⟩
  have hp : p.top ≤ p.vol := by
    have hr := h.rpos
    obtain ⟨ha,hb,_⟩ := h.ab
    unfold top vol
    have h1 : 1 ≤ p.a+p.r := by omega
    have h2 : 1 ≤ p.b+p.r := by omega
    have h3 := le_mul_of_one_le_right (show 0 ≤ p.a+p.r by omega) h2
    have h4 := le_mul_of_one_le_left (show 0 ≤ p.b+p.r by omega) h1
    have h5 := mul_le_mul_of_nonneg_right (show 1 ≤ p.r from hr)
      (show 0 ≤ (p.a+p.r)*(p.b+p.r) by positivity)
    linarith only [h3,h4,h5,ha,hb,hr]
  exact ⟨h,(show (p.top:ℝ) ≤ p.vol by exact_mod_cast hp).trans hx⟩

end Node
end D17
