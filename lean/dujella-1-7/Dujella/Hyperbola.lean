import Dujella.Harmonic

noncomputable section
namespace D17
open Set Real Filter Topology
abbrev Index := ℕ × Vec
def hyper (f : Cost) (P : ℕ → Mask) (x : ℝ) :=
  {z : Index | 0 < z.1 ∧ Pos z.2 ∧ cop (P z.1) z.2 ∧ (z.1:ℝ)*f z.2 ≤ x}
def PeriodicMasks (q : ℕ) (P : ℕ → Mask) :=
  ∀ a b, Nat.ModEq q a b → P a = P b

variable {f : Cost} {x : ℝ} {P : ℕ → Mask} {q : ℕ}

theorem Shape.hyper_sub (h : Shape f) :
    hyper f P x ⊆ (Set.Icc 1 ⌊x⌋₊ ×ˢ grid f full x) := by
  rintro z ⟨ht,hv,_,hx⟩
  have h1 : 1 ≤ (z.1:ℝ) := by exact_mod_cast (show 1 ≤ z.1 from ht)
  exact ⟨⟨ht,Nat.le_floor ((le_mul_of_one_le_right (Nat.cast_nonneg _) (h.one hv)).trans hx)⟩,
    hv,trivial,(le_mul_of_one_le_left (zero_le_one.trans (h.one hv)) h1).trans hx⟩

theorem Shape.hyper_fin (h : Shape f) (P : ℕ → Mask) (x : ℝ) :
    (hyper f P x).Finite :=
  ((finite_Icc _ _).prod (h.fin x)).subset h.hyper_sub

theorem Shape.hyper_size (h : Shape f) (P : ℕ → Mask) (x : ℝ) :
    size (hyper f P x) = ∑ t ∈ Finset.Icc 1 ⌊x⌋₊, count f (cop (P t)) (x/t) := by
  rw [size_fibers (h.hyper_fin P x) Prod.fst (Finset.Icc 1 ⌊x⌋₊)
    (fun z hz => Finset.mem_Icc.mpr (h.hyper_sub hz).1)]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht1 : 0 < t := (Finset.mem_Icc.mp ht).1
  have ht0 : (0:ℝ) < t := by positivity
  refine size_bij Prod.snd ?_ ?_ ?_
  · rintro ⟨s,v⟩ ⟨⟨_,hv,hc,hx⟩,he⟩
    change s=t at he
    subst s
    exact ⟨hv,hc,(le_div_iff₀' ht0).mpr hx⟩
  · exact fun _ hi _ hj he => Prod.ext (hi.2.trans hj.2.symm) he
  · rintro v ⟨hv,hc,hx⟩
    exact ⟨(t,v),⟨⟨ht1,hv,hc,(le_div_iff₀' ht0).mp hx⟩,rfl⟩,rfl⟩

theorem Shape.constant_hyper (h : Shape f) {R : Mask} (hq : 0 < q) (hp : Period q R) :
    LogLimit (fun x => size (hyper f (fun _ => R) x)) (density f q R) := by
  have he : (fun x => size (hyper f (fun _ => R) x)) =
      harmonicSum (count f (cop R)) := by
    funext x
    exact h.hyper_size _ _
  rw [he]
  obtain ⟨L,hL,hb⟩ := h.bound
  exact harmonic_limit (h.primitive_periodic hq hp) (h.density_nn hq hp) hL
    (fun x hx => ⟨count_nn _ _ _,(h.count_le _ le_rfl).trans (hb x hx)⟩)

def slot (q t : ℕ) := (t-1)%q+1
def block (q t : ℕ) := (t-1)/q
def part (f : Cost) (P : ℕ → Mask) (x : ℝ) (q i : ℕ) :=
  {z ∈ hyper f P x | slot q z.1 = i}

theorem slot_range (hq : 0 < q) (t : ℕ) : slot q t ∈ Finset.Icc 1 q :=
  Finset.mem_Icc.mpr ⟨Nat.succ_pos _,Nat.mod_lt _ hq⟩

theorem recombine (q : ℕ) {t : ℕ} (ht : 0 < t) :
    q * block q t + slot q t = t := by
  unfold block slot
  have := Nat.mod_add_div (t-1) q
  omega

theorem index_slot (q b : ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 q) :
    slot q (q*b+i) = i := by
  rw [Finset.mem_Icc] at hi
  unfold slot
  rw [show q*b+i-1 = q*b+(i-1) by omega,Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (show i-1 < q by omega)]
  omega

theorem mask_slot (hp : PeriodicMasks q P) {t : ℕ} (ht : 0 < t) :
    P t = P (slot q t) := by
  apply hp
  show t%q = slot q t % q
  conv_lhs => rw [← recombine q ht,Nat.mul_add_mod_self_left]

theorem part_fin (h : Shape f) (P : ℕ → Mask) (x : ℝ) (q i : ℕ) :
    (part f P x q i).Finite := (h.hyper_fin P x).subset (fun _ hz => hz.1)

theorem part_lo (h : Shape f) (hq : 0 < q) (hp : PeriodicMasks q P)
    (x : ℝ) {i} (hi : i ∈ Finset.Icc 1 q) :
    size (hyper f (fun _ => P i) (x/q)) ≤ size (part f P x q i) := by
  have hi' := Finset.mem_Icc.mp hi
  refine size_inj (part_fin h P x q i) (fun z => (q*(z.1-1)+i,z.2)) ?_ ?_
  · rintro ⟨t,v⟩ ⟨ht,hv,hc,hx⟩
    change 0 < t at ht
    have ht' : 0 < q*(t-1)+i := by omega
    have hs := index_slot q (t-1) hi
    refine ⟨⟨ht',hv,?_,?_⟩,hs⟩
    · dsimp only
      rw [mask_slot hp ht',hs]
      exact hc
    · have hh : q*(t-1)+i ≤ q*t := by
        rw [Nat.mul_sub,Nat.mul_one]
        have := Nat.le_mul_of_pos_right q ht
        omega
      calc
        _ ≤ ((q*t:ℕ):ℝ)*f v := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh)
          (zero_le_one.trans (h.one hv))
        _ ≤ x := by rw [Nat.cast_mul,mul_assoc]; exact (le_div_iff₀' (by positivity : (0:ℝ)<q)).mp hx
  · rintro ⟨t,v⟩ ht ⟨s,w⟩ hs he
    change (q*(t-1)+i,v) = (q*(s-1)+i,w) at he
    have ht' : 0 < t := ht.1
    have hs' : 0 < s := hs.1
    have he' := Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel (Prod.mk.inj he).1)
    exact Prod.ext (by dsimp; omega) (Prod.mk.inj he).2

theorem part_hi (h : Shape f) (hq : 0 < q) (hp : PeriodicMasks q P)
    (x : ℝ) (i : ℕ) :
    size (part f P x q i) ≤ size (hyper f (fun _ => P i) (x/q)) + count f full x := by
  rw [size_split (part_fin h P x q i) (fun z => 0 < block q z.1)]
  apply add_le_add
  · refine size_inj (h.hyper_fin _ _) (fun z => (block q z.1,z.2)) ?_ ?_
    · rintro z ⟨⟨⟨ht,hv,hc,hx⟩,he⟩,hb⟩
      refine ⟨hb,hv,?_,(le_div_iff₀' (by positivity : (0:ℝ) < q)).mpr ?_⟩
      · rw [mask_slot hp ht,he] at hc
        exact hc
      · rw [← mul_assoc,← Nat.cast_mul]
        have hh : q*block q z.1 ≤ z.1 := by have := recombine q ht; omega
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh)
          (zero_le_one.trans (h.one hv))).trans hx
    · intro u hu v hv he
      have h1 := recombine q hu.1.1.1
      have h2 := recombine q hv.1.1.1
      rw [hu.1.2,(Prod.mk.inj he).1] at h1
      rw [hv.1.2] at h2
      exact Prod.ext (h1.symm.trans h2) (Prod.mk.inj he).2
  · refine size_inj (h.fin x) Prod.snd (fun _ hz => (h.hyper_sub hz.1.1).2) ?_
    intro u hu v hv he
    have h1 := recombine q hu.1.1.1
    have h2 := recombine q hv.1.1.1
    rw [hu.1.2,Nat.eq_zero_of_not_pos hu.2] at h1
    rw [hv.1.2,Nat.eq_zero_of_not_pos hv.2] at h2
    exact Prod.ext (h1.symm.trans h2) he

def average (f : Cost) (q : ℕ) (P : ℕ → Mask) :=
  ∑ i ∈ Finset.Icc 1 q, density f q (P i) / (q:ℝ)

theorem Shape.hyper_limit (h : Shape f) (hq : 0 < q) (hp : PeriodicMasks q P)
    (hm : ∀ t, Period q (P t)) :
    LogLimit (fun x => size (hyper f P x)) (average f q P) := by
  have aux (i : ℕ) (hi : i ∈ Finset.Icc 1 q) :
      LogLimit (fun x => size (part f P x q i)) (density f q (P i) / (q:ℝ)) := by
    obtain ⟨L,hL,hb⟩ := h.bound
    apply ((h.constant_hyper hq (hm i)).rescale (by positivity : (0:ℝ)<q)).transfer (C:=L)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact ⟨(sub_le_self _ (mul_nonneg hL.le hx)).trans (part_lo h hq hp x hi),
      (part_hi h hq hp x i).trans (add_le_add (le_refl _) (hb x hx))⟩
  unfold LogLimit at *
  unfold average
  refine (tendsto_finset_sum _ aux).congr' (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [size_fibers (h.hyper_fin P x) (fun z => slot q z.1) (Finset.Icc 1 q)
    (fun _ _ => slot_range hq _)]
  simp only [div_eq_mul_inv,Finset.sum_mul,part]

end D17
