import Flow21123.Obstruction

/-!
# The lattice and the ideal of the obstruction ring

A level is a lattice in the rational space given by one divisibility condition for each coordinate
below a cut-off. A left multiplication moves the levels `lat r` and `tor r` up by one step. After
`m-1` steps the levels `lat` are divided by `p`. After `m` steps the levels `tor` pass from the
elements killed by `p` to the ideal.
-/

namespace Flow.Obstruction
noncomputable section
open Finset

/-- The ranges of the coordinates. -/
def cut (p k : ℕ) : Ix → ℕ
  | .x => k+1
  | .o => k+1
  | .y => p
  | .e => p-2*k-2
  | .f => p-2*k-2

/-- The elements whose coordinates satisfy given divisibility conditions. -/
def Level (p k : ℕ) (φ : Ix → ℕ → ℤ) : AddSubgroup V where
  carrier := {v | ∀ i n, n < cut p k i → Div p (φ i n) (v i n)}
  zero_mem' := fun _ _ _ => Div.zero
  add_mem' := fun ha hb i n h => (ha i n h).add (hb i n h)
  neg_mem' := fun ha i n h => (ha i n h).neg

variable {p k : ℕ}

lemma Level.mono (hp : p.Prime) {φ ψ : Ix → ℕ → ℤ} (h : ∀ i n, n < cut p k i → φ i n ≤ ψ i n) :
    Level p k ψ ≤ Level p k φ := fun _ hv i n hn => (hv i n hn).mono hp (h i n hn)

/-- A bound for the divisibility of a product. -/
lemma act_level (hp : p.Prime) {φ ψ χ : Ix → ℕ → ℤ}
    (hD : ∀ i n, n+1 < cut p k i → χ i (n+1) ≤ φ .x 0 + ψ i n)
    (ho : ∀ n, n+1 < k+1 → χ .o (n+1) ≤ φ .x (n+1) + ψ .o 0)
    (he : ∀ n j, n < p-2*k-2 → j ≤ k → χ .e n ≤ φ .y (n+2*k+1-j) + ψ .x j)
    (h1 : ∀ n, n < p-2*k-2 → χ .f n ≤ φ .e n + ψ .o 0)
    (h2 : ∀ n, n < p-2*k-2 → χ .f n ≤ φ .y (n+2*k+2) + ψ .o 0)
    (h3 : ∀ n j, n < p-2*k-2 → j ≤ k → χ .f n ≤ φ .y (n+2*k+1-j) + ψ .o j)
    {a b : V} (ha : a ∈ Level p k φ) (hb : b ∈ Level p k ψ) : μ k a b ∈ Level p k χ := by
  rw [μ_apply]
  have hx0 : Div p (φ .x 0) (a .x 0) := ha .x 0 (Nat.succ_pos k)
  have hs (i : Ix) (n : ℕ) (hn : n < cut p k i) : Div p (χ i n) (a .x 0 * sh (b i) n) := by
    cases n with
    | zero => rw [sh_zero,mul_zero]; exact Div.zero
    | succ n => exact hx0.mul' hp (hb i n (by omega)) (hD i n hn)
  have hb0 : Div p (ψ .o 0) (b .o 0) := hb .o 0 (Nat.succ_pos k)
  have hc (n s : ℕ) : (-1:ℚ)^s * ((n:ℕ):ℚ) ∈ Zp p :=
    mul_mem (pow_mem (neg_mem (one_mem _)) _) (Zp.nat _)
  intro i n hn
  cases i with
  | x => exact hs .x n hn
  | y => exact hs .y n hn
  | o =>
    refine Div.add ?_ ?_
    · cases n with
      | zero => rw [pos_zero,zero_mul]; exact Div.zero
      | succ n => exact (ha .x (n+1) hn).mul' hp hb0 (ho n hn)
    · rcases n with _|_|n
      · simpa using Div.zero
      · simpa using Div.zero
      · exact hs .o (n+2) hn
  | e =>
    refine (hs .e n hn).add (Div.sum fun s hs' => ?_)
    have hs' : s < k+1 := mem_range.mp hs'
    have hn' : n < p-2*k-2 := hn
    rw [mul_assoc]
    refine Div.smul hp ?_ (hc _ _)
    refine (ha .y (n+s+k+1) (by change _ < p; omega)).mul' hp (hb .x (k-s) (by change _ < k+1; omega)) ?_
    have := he n (k-s) hn' (Nat.sub_le _ _)
    rwa [show n+2*k+1-(k-s) = n+s+k+1 by omega] at this
  | f =>
    have hn' : n < p-2*k-2 := hn
    refine Div.add (Div.add ((hs .f n hn).add ?_) ?_) (Div.sum fun s hs' => ?_)
    · exact (ha .e n hn).mul' hp hb0 (h1 n hn')
    · rw [mul_assoc]
      exact Div.smul hp ((ha .y (n+2*k+2) (by change _ < p; omega)).mul' hp hb0 (h2 n hn')) (hc _ _)
    · have hs' : s < k := mem_range.mp hs'
      rw [mul_assoc]
      refine Div.smul hp ?_ (hc _ _)
      refine (ha .y (n+s+k+1) (by change _ < p; omega)).mul' hp
        (hb .o (k-s) (by change _ < k+1; omega)) ?_
      have := h3 n (k-s) hn' (Nat.sub_le _ _)
      rwa [show n+2*k+1-(k-s) = n+s+k+1 by omega] at this

/-! ### The two families of levels -/

/-- Levels for the range condition. -/
def lat (k : ℕ) (r : ℤ) : Ix → ℕ → ℤ
  | .x, n => -((n-r)/(k+1))
  | .o, n => -((n-r)/(k+1))
  | .y, n => -((n-r)/(k+1))
  | .e, n => -(2+(n-r)/(k+1))
  | .f, n => -(2+(n+1-r)/(k+1))
/-- Levels for the torsion condition. -/
def tor (k : ℕ) (r : ℤ) : Ix → ℕ → ℤ
  | .x, n => 4-(n-r)/(k+2)
  | .o, n => 4-(n-r)/(k+2)
  | .y, n => 1-(n-r)/(k+2)
  | .e, n => -1-(n-r)/(k+2)
  | .f, n => -1-(n-r)/(k+2)

section floor
variable {a b c K : ℤ}
lemma fl_add (hK : 0 < K) : a/K + b/K ≤ (a+b)/K := by
  rw [Int.le_ediv_iff_mul_le hK,add_mul]
  exact add_le_add (Int.ediv_mul_le a hK.ne') (Int.ediv_mul_le b hK.ne')
lemma fl_shift (hK : 0 < K) (c : ℤ) : (a+c*K)/K = a/K+c := Int.add_mul_ediv_right a c hK.ne'
lemma fl_lt (hK : 0 < K) (h : a < c*K) : a/K < c := Int.ediv_lt_of_lt_mul hK h
lemma fl_le (hK : 0 < K) (h : c*K ≤ a) : c ≤ a/K := (Int.le_ediv_iff_mul_le hK).mpr h
end floor

lemma lat_step (hp : p.Prime) (r : ℤ) {a b : V} (ha : a ∈ Level p k (lat k 0))
    (hb : b ∈ Level p k (lat k r)) : μ k a b ∈ Level p k (lat k (r+1)) := by
  have hK : (0:ℤ) < k+1 := by omega
  have z : (0:ℤ)/((k:ℤ)+1) = 0 := Int.zero_ediv _
  refine act_level hp ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · intro i n _
    cases i <;> simp only [lat] <;> push_cast <;> rw [z]
    · rw [show (n:ℤ)+1-(r+1) = n-r by ring]; simp
    · rw [show (n:ℤ)+1-(r+1) = n-r by ring]; simp
    · rw [show (n:ℤ)+1-(r+1) = n-r by ring]; simp
    · rw [show (n:ℤ)+1-(r+1) = n-r by ring]; simp
    · rw [show (n:ℤ)+1+1-(r+1) = n+1-r by ring]; simp
  · intro n hn
    simp only [lat]
    have h1 : ((n+1:ℕ):ℤ)/(k+1) < 1 := fl_lt hK (by push_cast; omega)
    have h2 : (-r)/((k:ℤ)+1) ≤ (n-r)/(k+1) := Int.ediv_le_ediv hK (by omega)
    push_cast at h1 ⊢
    rw [sub_zero,zero_sub,show (n:ℤ)+1-(r+1) = n-r by ring]; omega
  · intro n j hn hj
    simp only [lat]
    have h1 := fl_shift (a:=n-1-j) hK 2
    have h2 := fl_add (a:=n-1-j) (b:=j-r) hK
    rw [show (n:ℤ)-1-j+(j-r) = n-(r+1) by ring] at h2
    rw [show ((n+2*k+1-j:ℕ):ℤ)-0 = n-1-j+2*(k+1) by omega,h1]; omega
  · intro n hn
    simp only [lat]
    have h2 := fl_add (a:=n) (b:=-r) hK
    push_cast
    rw [sub_zero,zero_sub,show (n:ℤ)+1-(r+1) = n+-r by ring]; omega
  · intro n hn
    simp only [lat]
    have h1 := fl_shift (a:=n) hK 2
    have h2 := fl_add (a:=n) (b:=-r) hK
    rw [show ((n+2*k+2:ℕ):ℤ)-0 = n+2*(k+1) by push_cast; ring,h1,
      show (n:ℤ)+1-(r+1) = n+-r by ring]
    push_cast; rw [zero_sub]; omega
  · intro n j hn hj
    simp only [lat]
    have h1 := fl_shift (a:=n-1-j) hK 2
    have h2 := fl_add (a:=n-1-j) (b:=j-r) hK
    have h3 : ((n:ℤ)-1-j+(j-r))/(k+1) ≤ (n+1-(r+1))/(k+1) := Int.ediv_le_ediv hK (by omega)
    rw [show ((n+2*k+1-j:ℕ):ℤ)-0 = n-1-j+2*(k+1) by omega,h1]; omega

section range
variable (hk : 1 ≤ k) (h2 : p ≤ 3*k+4)
include h2 in
lemma lat_y {n : ℕ} (hn : n < p) : -3 ≤ lat k 0 .y n := by
  have : ((n:ℤ)-0)/(k+1) < 4 := fl_lt (by omega) (by omega)
  simp only [lat]; omega

include hk h2 in
lemma tor_step (hp : p.Prime) {r : ℤ} (hr : 0 ≤ r) (hr' : r ≤ k+2) {a b : V}
    (ha : a ∈ Level p k (lat k 0)) (hb : b ∈ Level p k (tor k r)) :
    μ k a b ∈ Level p k (tor k (r+1)) := by
  have hK : (0:ℤ) < k+1 := by omega
  have hM : (0:ℤ) < k+2 := by omega
  have z : (0:ℤ)/((k:ℤ)+1) = 0 := Int.zero_ediv _
  have low (n : ℕ) : -2 ≤ ((n:ℤ)-(r+1))/(k+2) := fl_le hM (by omega)
  have up (j : ℕ) (hj : j ≤ k) : ((j:ℤ)-r)/(k+2) < 1 := fl_lt hM (by omega)
  refine act_level hp ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · intro i n _
    cases i <;> simp only [tor,lat] <;> push_cast <;>
      rw [z,show (n:ℤ)+1-(r+1) = n-r by ring] <;> simp
  · intro n hn
    simp only [tor,lat]
    have h1 : ((n+1:ℕ):ℤ)/(k+1) < 1 := fl_lt hK (by push_cast; omega)
    have h2 : (-r)/((k:ℤ)+2) ≤ (n-r)/(k+2) := Int.ediv_le_ediv hM (by omega)
    push_cast at h1 ⊢
    rw [sub_zero,zero_sub,show (n:ℤ)+1-(r+1) = n-r by ring]; omega
  · intro n j hn hj
    have h3 := lat_y (n:=n+2*k+1-j) h2 (by omega)
    have h4 := low n
    have h5 := up j hj
    simp only [tor]; omega
  · intro n hn
    have h3 : ((n:ℤ)-0)/(k+1) < 2 := fl_lt hK (by omega)
    have h4 := low n
    have h5 := up 0 (Nat.zero_le _)
    simp only [tor,lat]; omega
  · intro n hn
    have h3 := lat_y (n:=n+2*k+2) h2 (by omega)
    have h4 := low n
    have h5 := up 0 (Nat.zero_le _)
    simp only [tor]; omega
  · intro n j hn hj
    have h3 := lat_y (n:=n+2*k+1-j) h2 (by omega)
    have h4 := low n
    have h5 := up j hj
    simp only [tor]; omega

/-- The coordinates of the ideal. -/
lemma tor_top (k n : ℕ) : ((n:ℤ)-(k+2))/((k:ℤ)+2) = n/(k+2) - 1 := by
  have := fl_shift (a:=n) (K:=(k:ℤ)+2) (by omega) (-1)
  rw [show (n:ℤ)-(k+2) = n+-1*(k+2) by ring,this]; omega

include hk h2 in
lemma ideal_left (hp : p.Prime) {a b : V} (ha : a ∈ Level p k (tor k (k+2)))
    (hb : b ∈ Level p k (lat k 0)) : μ k a b ∈ Level p k (tor k (k+2)) := by
  have hK : (0:ℤ) < k+1 := by omega
  have hM : (0:ℤ) < k+2 := by omega
  have z : (0:ℤ)/((k:ℤ)+1) = 0 := Int.zero_ediv _
  have z' : (0:ℤ)/((k:ℤ)+2) = 0 := Int.zero_ediv _
  have low (n : ℕ) : 0 ≤ (n:ℤ)/(k+2) := fl_le hM (by omega)
  have up (n : ℕ) (hn : n < p) : (n:ℤ)/(k+2) < 3 := fl_lt hM (by omega)
  have small (n : ℕ) (hn : n ≤ k) : (n:ℤ)/(k+1) < 1 := fl_lt hK (by omega)
  refine act_level hp ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · intro i n hn
    have h3 := low (n+1)
    cases i <;> simp only [tor,tor_top,lat,cut] at hn ⊢ <;> rw [Nat.cast_zero,z',sub_zero]
    · have := small n (by omega); omega
    · have := small n (by omega); omega
    · have : (n:ℤ)/(k+1) < 4 := fl_lt hK (by omega)
      omega
    · have : (n:ℤ)/(k+1) < 4 := fl_lt hK (by omega)
      omega
    · have : ((n:ℤ)+1)/(k+1) < 4 := fl_lt hK (by omega)
      omega
  · intro n hn
    simp only [tor,lat]; rw [Nat.cast_zero,sub_zero,z]; omega
  · intro n j hn hj
    have h3 := up (n+2*k+1-j) (by omega)
    have h4 := low n
    have h5 := small j hj
    simp only [tor,tor_top,lat,sub_zero]; omega
  · intro n hn
    simp only [tor,lat]; rw [Nat.cast_zero,sub_zero,z]; omega
  · intro n hn
    have h3 := up (n+2*k+2) (by omega)
    have h4 := low n
    simp only [tor,tor_top,lat]; rw [Nat.cast_zero,sub_zero,z]; omega
  · intro n j hn hj
    have h3 := up (n+2*k+1-j) (by omega)
    have h4 := low n
    have h5 := small j hj
    simp only [tor,tor_top,lat,sub_zero]; omega

/-! ### The model -/

lemma word_level (hp : p.Prime) {w : List V} (hw : ∀ a ∈ w, a ∈ Level p k (lat k 0)) {v : V} {r : ℤ}
    (hv : v ∈ Level p k (lat k r)) : (w.map (μ k)).prod v ∈ Level p k (lat k (r+w.length)) := by
  induction w with
  | nil => simpa using hv
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply,List.length_cons]
    have := lat_step hp _ (hw a (by simp)) (ih fun b hb => hw b (by simp [hb]))
    rwa [show r+(w.length:ℤ)+1 = r+((w.length+1:ℕ):ℤ) by push_cast; ring] at this

include hk h2 in
lemma word_tor (hp : p.Prime) {w : List V} (hw : ∀ a ∈ w, a ∈ Level p k (lat k 0)) {v : V}
    (hv : v ∈ Level p k (tor k 0)) (hl : w.length ≤ k+2) :
    (w.map (μ k)).prod v ∈ Level p k (tor k w.length) := by
  induction w with
  | nil => simpa using hv
  | cons a w ih =>
    rw [List.length_cons] at hl
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply,List.length_cons]
    have := tor_step hk h2 hp (r:=w.length) (by omega) (by omega) (hw a (by simp))
      (ih (fun b hb => hw b (by simp [hb])) (by omega))
    convert this using 2

end range

/-- The obstruction ring as a lattice model, with `m = k+2`. -/
def model (hp : p.Prime) (hk : 1 ≤ k) (h1 : k < p) (h2 : p ≤ 3*k+4) : Model p (k+2) 5 V where
  μ := μ k
  Λ := Level p k (lat k 0)
  I := Level p k (tor k (k+2))
  le := Level.mono hp fun i n hn => by
    have hK : (0:ℤ) < k+1 := by omega
    have hM : (0:ℤ) < k+2 := by omega
    have l1 : 0 ≤ (n:ℤ)/(k+1) := fl_le hK (by omega)
    have l3 : 0 ≤ ((n:ℤ)+1)/(k+1) := fl_le hK (by omega)
    cases i <;> simp only [tor,tor_top,lat,sub_zero,cut] at hn ⊢
    · have : (n:ℤ)/(k+2) < 1 := fl_lt hM (by omega)
      omega
    · have : (n:ℤ)/(k+2) < 1 := fl_lt hM (by omega)
      omega
    · have : (n:ℤ)/(k+2) < 3 := fl_lt hM (by omega)
      omega
    · have : (n:ℤ)/(k+2) < 1 := fl_lt hM (by omega)
      omega
    · have : (n:ℤ)/(k+2) < 1 := fl_lt hM (by omega)
      omega
  smul_mem := fun hc hv i n hn => (hv i n hn).smul hp hc
  mul_mem := fun {a b} ha hb => by
    refine Level.mono hp (fun i n _ => ?_) (lat_step hp 0 ha hb)
    have hK : (0:ℤ) < k+1 := by omega
    have h3 : ((n:ℤ)-(0+1))/(k+1) ≤ (n-0)/(k+1) := Int.ediv_le_ediv hK (by omega)
    have h4 : ((n:ℤ)+1-(0+1))/(k+1) ≤ (n+1-0)/(k+1) := Int.ediv_le_ediv hK (by omega)
    cases i <;> simp only [lat] <;> omega
  mul_right := fun {a b} ha hb => by
    refine Level.mono hp (fun i n _ => ?_) (tor_step hk h2 hp (by omega) le_rfl ha hb)
    have h3 : ((n:ℤ)-(k+2+1))/(k+2) ≤ (n-(k+2))/(k+2) := Int.ediv_le_ediv (by omega) (by omega)
    cases i <;> simp only [tor] <;> omega
  mul_left := fun ha hb => ideal_left hk h2 hp ha hb
  symm := fun {a b c} ha hb hc => by
    simp only [μ_apply]
    rw [act_symm hk]
    have small : (k:ℤ)/(k+1) < 1 := fl_lt (by omega) (by omega)
    have int {v : V} (hv : v ∈ Level p k (lat k 0)) (i : Ix) (hi : lat k 0 i = lat k 0 .x) (n : ℕ)
        (hn : n ≤ k) (hc : n < cut p k i) : v i n ∈ Zp p := by
      have := hv i n hc
      rw [hi] at this
      refine (this.mono hp ?_).int
      have : ((n:ℤ)-0)/(k+1) < 1 := fl_lt (by omega) (by omega)
      simp only [lat]; omega
    have key : (a .x 0 * b .y k - b .x 0 * a .y k) ∈ Zp p :=
      sub_mem (mul_mem (int ha .x rfl 0 (Nat.zero_le _) (Nat.succ_pos k))
          (int hb .y rfl k le_rfl (by change _ < p; omega)))
        (mul_mem (int hb .x rfl 0 (Nat.zero_le _) (Nat.succ_pos k))
          (int ha .y rfl k le_rfl (by change _ < p; omega)))
    have z : ((0:ℕ):ℤ)/((k:ℤ)+2) = 0 := Int.zero_ediv _
    intro i n hn
    cases i <;> cases n <;> simp only [defect_x,defect_o,defect_y,defect_e,defect_f,defect_e_succ,defect_f_succ] <;> try exact Div.zero
    · refine (Div.of_int (mul_mem key (int hc .x rfl k le_rfl (Nat.lt_succ_self k)))).mono hp ?_
      simp only [tor,tor_top,z]; omega
    · refine (Div.of_int (mul_mem key (int hc .o rfl k le_rfl (Nat.lt_succ_self k)))).mono hp ?_
      simp only [tor,tor_top,z]; omega
  range := fun w v hw hA hv => by
    have h := word_level hp hA hv
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    intro i n hn
    obtain ⟨z,hz,e⟩ := h i n hn
    refine ⟨z,hz,?_⟩
    rw [Pi.smul_apply,Pi.smul_apply,e,smul_eq_mul]
    have : lat k (0+(w.length:ℤ)) i n = lat k 0 i n + 1 := by
      have e1 := fl_shift (a:=n) (K:=(k:ℤ)+1) (by omega) (-1)
      have e2 := fl_shift (a:=n+1) (K:=(k:ℤ)+1) (by omega) (-1)
      rw [show 0+(w.length:ℤ) = k+1 by omega]
      cases i <;> simp only [lat,sub_zero]
      · rw [show (n:ℤ)-(k+1) = n+-1*(k+1) by ring,e1]; omega
      · rw [show (n:ℤ)-(k+1) = n+-1*(k+1) by ring,e1]; omega
      · rw [show (n:ℤ)-(k+1) = n+-1*(k+1) by ring,e1]; omega
      · rw [show (n:ℤ)-(k+1) = n+-1*(k+1) by ring,e1]; omega
      · rw [show (n:ℤ)+1-(k+1) = n+1+-1*(k+1) by ring,e2]; omega
    rw [this,zpow_add₀ hp0,zpow_one]; field_simp
  torsion := fun w v hw hA hv hpv => by
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h0 : v ∈ Level p k (tor k 0) := by
      intro i n hn
      obtain ⟨z,hz,e⟩ := hpv i n hn
      refine ⟨z,hz,?_⟩
      have : tor k (k+2) i n = tor k 0 i n + 1 := by
        cases i <;> simp only [tor,tor_top,sub_zero] <;> omega
      rw [this,zpow_add₀ hp0,zpow_one] at e
      rw [Pi.smul_apply,Pi.smul_apply,nsmul_eq_mul] at e
      exact mul_left_cancel₀ hp0 (by rw [e]; ring)
    have := word_tor hk h2 hp hA h0 hw.le
    rwa [hw,show ((k+2:ℕ):ℤ) = k+2 by push_cast; ring] at this
  exponent := fun v hv i n hn => by
    have hK : (0:ℤ) < k+1 := by omega
    have hM : (0:ℤ) < k+2 := by omega
    have hp5 : Div p 5 ((p:ℚ)^5) := ⟨1,one_mem _,by rw [mul_one]; norm_cast⟩
    have l2 : 0 ≤ (n:ℤ)/(k+2) := fl_le hM (by omega)
    have e : (p^5 • v) i n = (p:ℚ)^5 * v i n := by
      rw [Pi.smul_apply,Pi.smul_apply,nsmul_eq_mul]; push_cast; ring
    rw [e]
    refine hp5.mul' hp (hv i n hn) ?_
    cases i <;> simp only [tor,tor_top,lat,sub_zero,cut] at hn ⊢
    · have : (n:ℤ)/(k+1) < 1 := fl_lt hK (by omega)
      omega
    · have : (n:ℤ)/(k+1) < 1 := fl_lt hK (by omega)
      omega
    · have : (n:ℤ)/(k+1) < 4 := fl_lt hK (by omega)
      omega
    · have : (n:ℤ)/(k+1) < 4 := fl_lt hK (by omega)
      omega
    · have : ((n:ℤ)+1)/(k+1) < 4 := fl_lt hK (by omega)
      omega

end
end Flow.Obstruction
