import Dujella.Unordered
import Dujella.QuadExtension

/-! Separate treatment of the degenerate parameter 0. The usual D(n)
problem excludes it. Here every entry has the same squarefree part. -/
noncomputable section
namespace Dujella.Zero
open D17 Set Real

def length (d N : ℕ) := ⌊√((N:ℝ)/d)⌋₊
def entry (d i : ℕ) : ℤ := ↑(i^2*d)
def row (d N : ℕ) := (Finset.Icc 1 (length d N)).image (entry d)
def group (m N d : ℕ) := (row d N).powersetCard m

variable {d e i j m N : ℕ} {a b : ℤ} {s : Finset ℤ}

theorem entry_pos (hd : 0 < d) (hi : 0 < i) : 0 < entry d i := by
  unfold entry
  positivity

theorem entry_sq (d i j : ℕ) : Sq (entry d i * entry d j + 0) :=
  ⟨(i:ℤ)*j*d,by unfold entry; push_cast; ring⟩

theorem common (hd : 0 < d) (he : 0 < e) (sd : Squarefree d) (se : Squarefree e)
    (hi : 0 < i) (hj : 0 < j) (h : Sq (entry d i * entry e j + 0)) : d=e := by
  have hk : 0 < (i:ℤ)*j := by positivity
  obtain ⟨w,hw⟩ := sq_of_sq_mul hk (show Sq (((i:ℤ)*j)^2*(↑(d*e:ℕ))) by
    convert h using 1; unfold entry; push_cast; ring)
  have h1 : w.natAbs*w.natAbs=d*e := by
    have h' := congrArg Int.natAbs hw
    simpa [sq,Int.natAbs_mul] using h'
  have h2 := Nat.le_of_dvd he (sd.dvd_of_squarefree_of_mul_dvd_mul_right h1.dvd)
  have h3 := Nat.le_of_dvd hd (se.dvd_of_squarefree_of_mul_dvd_mul_left h1.dvd)
  rcases lt_trichotomy d e with hl|hl|hl
  · nlinarith [Nat.mul_lt_mul_of_pos_left hl hd, Nat.mul_le_mul h3 h3]
  · exact hl
  · nlinarith [Nat.mul_lt_mul_of_pos_right hl he,Nat.mul_le_mul h2 h2]

theorem length_iff (hd : 0 < d) : i ≤ length d N ↔ entry d i ≤ (N:ℤ) := by
  rw [length,Nat.le_floor_iff (by positivity),Real.le_sqrt (by positivity) (by positivity),
    le_div_iff₀ (by positivity : (0:ℝ)<d),entry]
  norm_cast

theorem row_mem (hd : 0 < d) :
    a ∈ row d N ↔ (∃ i : ℕ, 0 < i ∧ entry d i = a) ∧ a ≤ (N:ℤ) := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hi,hl⟩ := Finset.mem_Icc.mp hi
    exact ⟨⟨i,hi,rfl⟩,(length_iff hd).mp hl⟩
  · rintro ⟨⟨i,hi,rfl⟩,hl⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨hi,(length_iff hd).mpr hl⟩,rfl⟩

theorem row_card (hd : 0 < d) : (row d N).card = length d N := by
  have hi : Function.Injective (entry d) := by
    intro i j he
    have hh : i^2*d = j^2*d := Int.ofNat_inj.mp he
    exact (pow_left_inj₀ (Nat.zero_le i) (Nat.zero_le j) (by decide : (2:ℕ) ≠ 0)).mp
      (Nat.eq_of_mul_eq_mul_right hd hh)
  rw [row,Finset.card_image_of_injective _ hi,Nat.card_Icc,Nat.add_sub_cancel]

theorem member (hd : 0 < d) (h : s ∈ group m N d) : s ∈ tuples m 0 N := by
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp h
  have h1 (a) (ha : a ∈ s) := (row_mem hd).mp (hs ha)
  refine ⟨⟨hc,?_,?_⟩,fun a ha => (h1 a ha).2⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := (h1 a ha).1
    exact entry_pos hd hi
  · intro a ha b hb _
    obtain ⟨i,hi,rfl⟩ := (h1 a ha).1
    obtain ⟨j,hj,rfl⟩ := (h1 b hb).1
    exact entry_sq d i j

theorem choose_part (ha : 0 < a) :
    ∃ d i : ℕ, 0 < d ∧ Squarefree d ∧ 0 < i ∧ entry d i = a := by
  obtain ⟨d,i,hd,hi,h,hs⟩ :=
    Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr ha.ne')
  exact ⟨d,i,hd,hs,hi,by rw [entry,h,Int.natCast_natAbs,abs_of_pos ha]⟩

theorem exists_group (hm : 0 < m) (h : s ∈ tuples m 0 N) :
    ∃ d : ℕ, 0 < d ∧ d ≤ N ∧ Squarefree d ∧ s ∈ group m N d := by
  obtain ⟨⟨hc,hpos,hsq⟩,hl⟩ := h
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (hc.symm ▸ hm : 0 < s.card)
  obtain ⟨d,i,hd,sd,hi,rfl⟩ := choose_part (hpos a ha)
  have hd' : d ≤ N := by
    have h1 : i^2*d ≤ N := Int.ofNat_le.mp (hl _ ha)
    exact (Nat.le_of_dvd (by positivity) (dvd_mul_left d (i^2))).trans h1
  refine ⟨d,hd,hd',sd,Finset.mem_powersetCard.mpr ⟨?_,hc⟩⟩
  intro b hb
  obtain ⟨e,j,he,se,hj,rfl⟩ := choose_part (hpos b hb)
  have hh : Sq (entry d i * entry e j + 0) := by
    by_cases h' : entry d i = entry e j
    · rw [h']; exact entry_sq e j j
    · exact hsq _ ha _ hb h'
  obtain rfl := common hd he sd se hi hj hh
  exact (row_mem hd).mpr ⟨⟨j,hj,rfl⟩,hl _ hb⟩

theorem separate (hm : 0 < m) (hd : 0 < d) (he : 0 < e)
    (sd : Squarefree d) (se : Squarefree e) (hne : d ≠ e) :
    Disjoint (group m N d) (group m N e) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  obtain ⟨h1,hc⟩ := Finset.mem_powersetCard.mp hs
  have h2 := (Finset.mem_powersetCard.mp ht).1
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (hc.symm ▸ hm : 0 < s.card)
  obtain ⟨i,hi,rfl⟩ := ((row_mem hd).mp (h1 ha)).1
  obtain ⟨j,hj,hh⟩ := ((row_mem he).mp (h2 ha)).1
  exact hne (common hd he sd se hi hj (by rw [hh]; exact entry_sq d i i))

open Classical in
theorem count_formula (hm : 0 < m) (N : ℕ) :
    (D m 0 N:ℝ) = ∑' d : ℕ, if Squarefree d then ((length d N).choose m:ℝ) else 0 := by
  classical
  let S := (Finset.Icc 1 N).filter Squarefree
  have he : tuples m 0 N = ↑(S.biUnion (group m N)) := by
    ext s
    rw [Finset.mem_coe,Finset.mem_biUnion]
    constructor
    · intro h
      obtain ⟨d,hd,hd',sd,hs⟩ := exists_group hm h
      exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd,hd'⟩,sd⟩,hs⟩
    · rintro ⟨d,hd,hs⟩
      exact member (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1 hs
  have hp : (↑S : Set ℕ).PairwiseDisjoint (group m N) := by
    intro d hd e he hne
    obtain ⟨hd,sd⟩ := Finset.mem_filter.mp hd
    obtain ⟨he,se⟩ := Finset.mem_filter.mp he
    exact separate hm (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1 sd se hne
  rw [D,he,Set.ncard_coe_Finset,Finset.card_biUnion hp,Nat.cast_sum,
    tsum_eq_sum (s:=S) (fun d hd => ?_)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd,sd⟩ := Finset.mem_filter.mp hd
    rw [group,Finset.card_powersetCard,row_card (Finset.mem_Icc.mp hd).1,if_pos sd]
  · by_cases sd : Squarefree d
    · have hd0 := Nat.pos_of_ne_zero sd.ne_zero
      have hh : length d N < 1 := by
        by_contra! h
        have hl := (length_iff hd0).mp h
        simp [entry] at hl
        exact hd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd0,hl⟩,sd⟩)
      rw [if_pos sd,Nat.choose_eq_zero_of_lt (hh.trans_le hm),Nat.cast_zero]
    · rw [if_neg sd]

end Dujella.Zero
