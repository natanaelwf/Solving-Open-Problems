import Dujella.Delta

/-! Multiplicativity and the lower bound for the finite correction factor. -/
noncomputable section
namespace Dujella
open D17 Set

variable {q r k l : ℕ}

private theorem crt_inj (h : Nat.Coprime q r) {x y : ℕ}
    (hx : x < q*r) (hy : y < q*r) (h1 : x%q = y%q) (h2 : x%r = y%r) : x=y :=
  ((Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h1,h2⟩).eq_of_lt_of_lt hx hy

private theorem crt_surj (h : Nat.Coprime q r) {x y : ℕ} (hx : x < q) (hy : y < r) :
    ∃ a < q*r, a%q = x ∧ a%r = y := by
  let a := Nat.chineseRemainder h x y
  exact ⟨a,Nat.chineseRemainder_lt_mul h x y (by omega) (by omega),
    (show a.val%q=x%q from a.prop.1).trans (Nat.mod_eq_of_lt hx),
    (show a.val%r=y%r from a.prop.2).trans (Nat.mod_eq_of_lt hy)⟩

private theorem res_red {P : Mask} (h : Period q P) (hq : 0 < q) (v : Vec) :
    remPair q v ∈ residues q P ↔ P (v.1+1,v.2+1) := by
  have he : remPair q ((remPair q v).1+1,(remPair q v).2+1) = remPair q (v.1+1,v.2+1) :=
    Prod.ext ((Nat.mod_modEq _ _).add_right 1) ((Nat.mod_modEq _ _).add_right 1)
  exact (and_iff_right (show box q (remPair q v) from
    ⟨Nat.mod_lt _ hq,Nat.mod_lt _ hq⟩)).trans (h _ _ he)

theorem res_crt (hq : 0 < q) (hr : 0 < r) (h : Nat.Coprime q r)
    {P Q : Mask} (hp : Period q P) (ht : Period r Q) :
    size (residues (q*r) (fun v => P v ∧ Q v)) =
      size (residues q P) * size (residues r Q) := by
  rw [← size_prod]
  refine size_bij (fun v => (remPair q v,remPair r v)) ?_ ?_ ?_
  · rintro v ⟨_,h1,h2⟩
    exact ⟨(res_red hp hq v).mpr h1,(res_red ht hr v).mpr h2⟩
  · intro u hu v hv he
    have h1 := Prod.mk.inj (Prod.mk.inj he).1
    have h2 := Prod.mk.inj (Prod.mk.inj he).2
    exact Prod.ext (crt_inj h hu.1.1 hv.1.1 h1.1 h2.1) (crt_inj h hu.1.2 hv.1.2 h1.2 h2.2)
  · rintro ⟨v,w⟩ ⟨hv,hw⟩
    obtain ⟨a,ha,hav,haw⟩ := crt_surj h hv.1.1 hw.1.1
    obtain ⟨b,hb,hbv,hbw⟩ := crt_surj h hv.1.2 hw.1.2
    have hv' : remPair q (a,b) = v := Prod.ext hav hbv
    have hw' : remPair r (a,b) = w := Prod.ext haw hbw
    exact ⟨(a,b),⟨⟨ha,hb⟩,(res_red hp hq (a,b)).mp (hv'.symm ▸ hv),
      (res_red ht hr (a,b)).mp (hw'.symm ▸ hw)⟩,Prod.ext hv' hw'⟩

def share (k i : ℕ) : ℚ := ((accepted k i).card:ℚ) / (localPairs (k^2)).card

private theorem share_eq (k t : ℕ) :
    (share k t:ℝ) = size (residues (k^2) (restricted (k^2) (pass k t))) /
      size (residues (k^2) (restricted (k^2) full)) := by
  rw [pairs_size,accepted_size,share]
  push_cast
  rfl

theorem share_mul (hk : 0 < k) (hl : 0 < l) (h : Nat.Coprime k l) (t : ℕ) :
    share (k*l) t = share k t * share l t := by
  have hh := (h.pow_left 2).pow_right 2
  have he : restricted ((k*l)^2) (pass (k*l) t) =
      (fun v => restricted (k^2) (pass k t) v ∧ restricted (l^2) (pass l t) v) := by
    funext v
    simp only [restricted,pass,mul_pow,Nat.coprime_mul_iff_right]
    apply propext
    exact ⟨fun ⟨hd,h1,h2⟩ =>
      ⟨⟨dvd_trans (dvd_mul_right _ _) hd,h1⟩,⟨dvd_trans (dvd_mul_left _ _) hd,h2⟩⟩,
      fun ⟨⟨h1,h2⟩,h3,h4⟩ => ⟨hh.mul_dvd_of_dvd_of_dvd h1 h3,h2,h4⟩⟩
  have hf : restricted (k^2*l^2) full =
      (fun v => restricted (k^2) full v ∧ restricted (l^2) full v) := by
    funext v
    simp [restricted,full,Nat.coprime_mul_iff_right]
  suffices h' : (share (k*l) t:ℝ) = (share k t:ℝ) * (share l t:ℝ) by exact_mod_cast h'
  have hp (s : ℕ) : Period s (restricted s full) :=
    restricted_period (fun _ _ _ => Iff.rfl)
  rw [share_eq,share_eq,share_eq,he,mul_pow,hf,
    res_crt (pow_pos hk 2) (pow_pos hl 2) hh
      (restricted_period (pass_period k t)) (restricted_period (pass_period l t)),
    res_crt (pow_pos hk 2) (pow_pos hl 2) hh (hp _) (hp _),div_mul_div_comm]

theorem share_slot (k i : ℕ) (hi : 0 < i) : share k (slot (k^2) i) = share k i := by
  have hs : Nat.ModEq (k^2) (slot (k^2) i) i := by
    show slot (k^2) i % (k^2) = i % (k^2)
    conv_rhs => rw [← recombine (k^2) hi,Nat.mul_add_mod_self_left]
  have he : pass k (slot (k^2) i) = pass k i :=
    funext (fun v => propext (pass_time k _ _ v hs))
  suffices h : (share k (slot (k^2) i):ℝ) = (share k i:ℝ) by exact_mod_cast h
  rw [share_eq,share_eq,he]

theorem delta_mul (hk : 0 < k) (hl : 0 < l) (h : Nat.Coprime k l) :
    delta (k*l) = delta k * delta l := by
  let q := k^2
  let r := l^2
  have hq : 0 < q := pow_pos hk 2
  have hr : 0 < r := pow_pos hl 2
  have hh : Nat.Coprime q r := (h.pow_left 2).pow_right 2
  change (∑ i ∈ Finset.Icc 1 ((k*l)^2), share (k*l) i) / (↑((k*l)^2:ℕ):ℚ) =
    ((∑ i ∈ Finset.Icc 1 q, share k i) / (q:ℚ)) * ((∑ i ∈ Finset.Icc 1 r, share l i) / (r:ℚ))
  rw [mul_pow,Nat.cast_mul,div_mul_div_comm,Finset.sum_mul_sum]
  congr 1
  rw [← Finset.sum_product (f:=fun v : Vec => share k v.1 * share l v.2)]
  refine Finset.sum_bij (fun i _ => (slot q i,slot r i)) ?_ ?_ ?_ ?_
  · exact fun i _ => Finset.mem_product.mpr ⟨slot_range hq i,slot_range hr i⟩
  · intro a ha b hb he
    have h1 : 1 ≤ a ∧ a ≤ q*r := Finset.mem_Icc.mp ha
    have h2 : 1 ≤ b ∧ b ≤ q*r := Finset.mem_Icc.mp hb
    have h3 : a-1=b-1 := crt_inj hh (by omega) (by omega)
      (Nat.succ.inj (Prod.mk.inj he).1) (Nat.succ.inj (Prod.mk.inj he).2)
    omega
  · rintro ⟨a,b⟩ hv
    simp only [Finset.mem_product,Finset.mem_Icc] at hv
    obtain ⟨z,hz,hz1,hz2⟩ := crt_surj hh (show a-1 < q by omega) (show b-1 < r by omega)
    refine ⟨z+1,Finset.mem_Icc.mpr ⟨by omega,hz⟩,?_⟩
    simp [slot,hz1,hz2,Nat.sub_add_cancel hv.1.1,Nat.sub_add_cancel hv.2.1]
  · intro i hi
    have h1 := (Finset.mem_Icc.mp hi).1
    exact (share_mul hk hl h i).trans (congrArg₂ (· * ·) (share_slot k i h1) (share_slot l i h1)).symm


theorem share_multiple (hk : 0 < k) (j : ℕ) : share k (k*j) = 1 := by
  have he : accepted k (k*j) = localPairs (k^2) := by
    apply Finset.filter_true_of_mem
    intro v _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_trans (pow_dvd_pow k (by decide : 2 ≤ 3)) (pow_dvd_pow_of_dvd (dvd_mul_right k j) 3))
      _) _
  have hn := res_nonzero (pow_pos hk 2)
  rw [pairs_size] at hn
  have hc : 0 < (localPairs (k^2)).card := Nat.cast_pos.mp hn
  rw [share,he,div_self (by positivity)]

theorem delta_lower (k : ℕ) (hk : 0 < k) : 1 / (k:ℚ) ≤ delta k := by
  let s := Finset.Icc 1 k
  let f (j : ℕ) := k*j
  have hs : s.image f ⊆ Finset.Icc 1 (k^2) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hk hj,by rw [sq]; exact Nat.mul_le_mul_left k hj'⟩
  have h1 : (∑ i ∈ s.image f, share k i) = (k:ℚ) := by
    rw [Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hk he)]
    simp [s,f,share_multiple hk]
  change 1 / (k:ℚ) ≤ (∑ i ∈ Finset.Icc 1 (k^2), share k i) / (↑(k^2:ℕ):ℚ)
  rw [Nat.cast_pow,le_div_iff₀ (by positivity : 0 < (k:ℚ)^2)]
  have h2 : (1:ℚ) / k * k^2 = k := by field_simp; ring
  rw [h2,← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold share; positivity)

theorem delta_one : delta 1 = 1 := by
  have h := delta_lower 1 (by decide)
  exact le_antisymm (delta_le_one _ (by decide)) (by simpa using h)

end Dujella
