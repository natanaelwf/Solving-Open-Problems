import Flow21123.Levels

/-!
# The group of flows needs `3m ≤ p+1`

For `3m ≥ p+2` the obstruction ring satisfies the length conditions, the two series are defined
and independent of all choices, and the orbit map is bijective. The operation obtained from them is
not associative. Together with `Setup.brace` this shows that `3m ≤ p+1` is the exact condition.
-/

namespace Flow.Obstruction
noncomputable section
open Finset
variable {p k : ℕ}

/-! ### The logarithmic coefficients -/

/-- The coefficients of `t e^t / (e^t - 1)`. -/
def γ : ℕ → ℚ
  | n => (n.factorial:ℚ)⁻¹ - ∑ j : Fin n, ((j.1+2).factorial:ℚ)⁻¹ * γ (n-1-j.1)
decreasing_by omega

lemma γ_eq (n : ℕ) : γ n = (n.factorial:ℚ)⁻¹ - ∑ j ∈ range n, ((j+2).factorial:ℚ)⁻¹ * γ (n-1-j) := by
  rw [γ,Fin.sum_univ_eq_sum_range fun j => ((j+2).factorial:ℚ)⁻¹ * γ (n-1-j)]
lemma γ_zero : γ 0 = 1 := by rw [γ_eq]; simp
lemma γ_sum (n : ℕ) : ∑ j ∈ range (n+1), ((j+1).factorial:ℚ)⁻¹ * γ (n-j) = (n.factorial:ℚ)⁻¹ := by
  rw [sum_range_succ']
  simp only [Nat.sub_zero,zero_add,Nat.factorial_one,Nat.cast_one,inv_one,one_mul]
  rw [γ_eq n]
  rw [sum_congr rfl fun j _ => by rw [show n-(j+1) = n-1-j by omega]]; ring

lemma unit_fact (hp : p.Prime) {n : ℕ} (hn : n < p) : (n.factorial:ℚ)⁻¹ ∈ Zp p :=
  Zp.unit ((Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr fun h =>
    absurd ((hp.dvd_factorial).mp h) (by omega)))) (Nat.factorial_ne_zero n)

lemma γ_int (hp : p.Prime) (n : ℕ) (hn : n + 2 ≤ p) : γ n ∈ Zp p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [γ_eq]
    refine sub_mem (unit_fact hp (by omega)) (sum_mem fun j hj => ?_)
    have hj := mem_range.mp hj
    exact mul_mem (unit_fact hp (by omega)) (ih _ (by omega) (by omega))
/-- The coefficient of degree `p-1` has denominator `p`. -/
lemma γ_top (hp : p.Prime) : γ (p-1) + (p.factorial:ℚ)⁻¹ ∈ Zp p := by
  obtain ⟨q,hq⟩ : ∃ q, p = q+2 := ⟨p-2,by have := hp.two_le; omega⟩
  rw [γ_eq,hq,show q+2-1 = q+1 by omega,sum_range_succ,show q+1-1-q = 0 by omega,γ_zero,← hq]
  have h : ∑ j ∈ range q, ((j+2).factorial:ℚ)⁻¹ * γ (q+1-1-j) ∈ Zp p := sum_mem fun j hj => by
    have hj := mem_range.mp hj
    exact mul_mem (unit_fact hp (by omega)) (γ_int hp _ (by omega))
  convert sub_mem (unit_fact hp (n:=q+1) (by omega)) h using 1; ring

/-- A binomial coefficient times the top coefficient is not integral. -/
lemma not_int (hp : p.Prime) {a b : ℕ} (hb : b ≤ a) (ha : a < p) :
    ((a.choose b : ℕ):ℚ) * γ (p-1) ∉ Zp p := by
  intro h
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 := sub_mem (mul_mem (Zp.nat (p:=p) (a.choose b)) (γ_top hp)) h
  have h2 := mul_mem (Zp.nat (p:=p) (p-1).factorial) h1
  have e : ((p-1).factorial:ℚ) * ((a.choose b : ℕ) * (γ (p-1) + (p.factorial:ℚ)⁻¹) -
      (a.choose b : ℕ) * γ (p-1)) = (a.choose b : ℕ) / p := by
    have : (p.factorial:ℚ) = p * (p-1).factorial := by
      exact_mod_cast (Nat.mul_factorial_pred hp.ne_zero).symm
    have h0 : ((p-1).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [this]; field_simp; ring
  rw [e] at h2
  obtain ⟨u,z,hu,hz⟩ := h2
  have h3 : ((a.choose b * u : ℕ):ℤ) = p * z := by
    have : ((a.choose b : ℕ):ℚ) * u = p * z := by rw [← hz]; field_simp
    exact_mod_cast this
  have h4 : p ∣ a.choose b * u := by exact_mod_cast (Dvd.intro z h3.symm)
  have h5 := (hu.symm.dvd_of_dvd_mul_right h4)
  have h6 : p ∣ a.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hb]
    exact (h5.mul_right _).mul_right _
  exact absurd ((hp.dvd_factorial).mp h6) (by omega)

/-! ### The elements -/

/-- The generators `x`, `y`, `w`. -/
def ex : V
  | .x, 0 => 1
  | _, _ => 0
def ey : V
  | .y, 0 => 1
  | _, _ => 0
def ew : V
  | .o, 0 => 1
  | _, _ => 0
/-- The element with `W(c) = W(x) ∘ y`. -/
def ec : V
  | .x, 0 => 1
  | .y, n => γ n
  | _, _ => 0

section
variable (hp : p.Prime) (hk : 1 ≤ k) (h1 : 2*k+5 ≤ p) (h2 : p ≤ 3*k+4)

lemma lat_nonpos (i : Ix) (n : ℕ) : lat k 0 i n ≤ 0 := by
  have l1 : 0 ≤ (n:ℤ)/((k:ℤ)+1) := fl_le (by omega) (by omega)
  have l2 : 0 ≤ ((n:ℤ)+1)/((k:ℤ)+1) := fl_le (by omega) (by omega)
  cases i <;> simp only [lat,sub_zero] <;> omega

include hp in
lemma mem_of_int {v : V} (h : ∀ i n, v i n ∈ Zp p) : v ∈ Level p k (lat k 0) :=
  fun i n _ => (Div.of_int (h i n)).mono hp (lat_nonpos i n)
include hp in
lemma ex_mem : ex ∈ Level p k (lat k 0) := mem_of_int hp fun i n => by
  cases i <;> cases n <;> simp [ex]
include hp in
lemma ey_mem : ey ∈ Level p k (lat k 0) := mem_of_int hp fun i n => by
  cases i <;> cases n <;> simp [ey]
include hp in
lemma ew_mem : ew ∈ Level p k (lat k 0) := mem_of_int hp fun i n => by
  cases i <;> cases n <;> simp [ew]
include hp h1 in
lemma ec_mem : ec ∈ Level p k (lat k 0) := by
  intro i n hn
  cases i with
  | y =>
    have hn : n < p := hn
    rcases Nat.lt_or_ge (n+1) p with h|h
    · exact (Div.of_int (γ_int hp n (by omega))).mono hp (lat_nonpos .y n)
    · obtain rfl : n = p-1 := by omega
      have h3 : Div p (-1) (p.factorial:ℚ)⁻¹ := by
        refine ⟨((p-1).factorial:ℚ)⁻¹,unit_fact hp (by omega),?_⟩
        rw [zpow_neg_one,← mul_inv]
        congr 1; exact_mod_cast (Nat.mul_factorial_pred hp.ne_zero).symm
      have h4 := ((Div.of_int (γ_top hp)).mono hp (l:=-1) (by omega)).add h3.neg
      rw [add_neg_cancel_right] at h4
      refine h4.mono hp ?_
      have : (1:ℤ) ≤ ((p-1:ℕ):ℤ)/((k:ℤ)+1) := fl_le (by omega) (by omega)
      simp only [lat,sub_zero]; omega
  | x =>
    have : ec .x n = ex .x n := by cases n <;> rfl
    rw [this]; exact ex_mem hp .x n hn
  | o => exact Div.zero
  | e => exact Div.zero
  | f => exact Div.zero
end

/-! ### The iterates -/

lemma pow_succ_act (a v : V) (j : ℕ) : (μ k a ^ (j+1)) v = act k a ((μ k a ^ j) v) := by
  rw [pow_succ',Module.End.mul_apply,μ_apply]

lemma pos_zero' : pos (0 : ℕ → ℚ) = 0 := by funext n; cases n <;> rfl
lemma sh_zero' : sh (0 : ℕ → ℚ) = 0 := by funext n; cases n <;> rfl
lemma star_zero (r : ℕ) (g : ℕ → ℚ) (n : ℕ) : star k r g (fun _ => 0) n = 0 := by simp [star]
lemma star_zero' (r : ℕ) (B : ℕ → ℚ) (n : ℕ) : star k r 0 B n = 0 := by simp [star]

/-- The unit sequence at `j`. -/
def dl (j : ℕ) : ℕ → ℚ := fun n => if n = j then 1 else 0
lemma sh_dl (j : ℕ) : sh (dl j) = dl (j+1) := by funext n; cases n <;> simp [dl]

/-- The iterates of `L_c` on `c`. -/
lemma iter_c (j : ℕ) : (μ k ec ^ j) ec .x = dl j ∧ (μ k ec ^ j) ec .o = 0 ∧ (μ k ec ^ j) ec .f = 0 ∧
    ∀ n, (μ k ec ^ j) ec .y n = if j ≤ n then γ (n-j) else 0 := by
  induction j with
  | zero =>
    refine ⟨?_,rfl,rfl,fun n => by simp [ec]⟩
    funext n; cases n <;> simp [ec,dl]
  | succ j ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    rw [pow_succ_act]
    refine ⟨?_,?_,?_,?_⟩
    · funext n
      change ec .x 0 * sh _ n = _
      rw [h1,sh_dl]; simp [ec]
    · funext n
      change _ * (μ k ec ^ j) ec .o 0 + _ * sh (pos _) n = 0
      rw [h2,pos_zero',sh_zero']; simp
    · funext n
      change _ * sh _ n + _ * (μ k ec ^ j) ec .o 0 + _ * (μ k ec ^ j) ec .o 0 + star k k _ (fun s => 
        (μ k ec ^ j) ec .o (k-s)) n = 0
      rw [h2,h3,sh_zero']
      simp only [Pi.zero_apply,star_zero]; ring
    · intro n
      change ec .x 0 * sh _ n = _
      cases n with
      | zero => simp
      | succ n =>
        rw [sh_succ,h4]
        simp [ec]

/-- The `e`-coordinates of the iterates are integral, and vanish in large degree. -/
lemma iter_e (hp : p.Prime) (j n : ℕ) : (n < p-2*k-2 → (μ k ec ^ j) ec .e n ∈ Zp p) ∧
    (n+k+1 < j → (μ k ec ^ j) ec .e n = 0) := by
  induction j generalizing n with
  | zero => exact ⟨fun _ => zero_mem _,fun h => absurd h (by omega)⟩
  | succ j ih =>
    have e : (μ k ec ^ (j+1)) ec .e n = sh ((μ k ec ^ j) ec .e) n +
        star k (k+1) γ (fun s => dl j (k-s)) n := by
      rw [pow_succ_act]
      change ec .x 0 * _ + star k (k+1) (ec .y) (fun s => (μ k ec ^ j) ec .x (k-s)) n = _
      rw [(iter_c j).1]; simp only [ec,one_mul]; rfl
    constructor
    · intro hn
      rw [e]
      refine add_mem ?_ (sum_mem fun s hs => ?_)
      · cases n with
        | zero => exact zero_mem _
        | succ n => exact (ih n).1 (by omega)
      · have hs := mem_range.mp hs
        refine mul_mem (mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (Zp.nat _))
          (γ_int hp _ (by omega))) ?_
        change (if k-s = j then (1:ℚ) else 0) ∈ Zp p
        split
        · exact one_mem _
        · exact zero_mem _
    · intro hn
      rw [e,star_congr (C:=fun _ => 0) fun s _ => by unfold dl; rw [if_neg (by omega)],star_zero,add_zero]
      cases n with
      | zero => rfl
      | succ n => exact (ih n).2 (by omega)

/-- The iterates of `L_x`. -/
lemma iter_x (j : ℕ) : (μ k ex ^ j) ex = fun i n => match i with | .x => dl j n | _ => 0 := by
  induction j with
  | zero => funext i n; cases i <;> cases n <;> simp [ex,dl]
  | succ j ih =>
    rw [pow_succ_act,ih]
    funext i n
    cases i with
    | x => change ex .x 0 * sh (dl j) n = _; rw [sh_dl]; simp [ex]
    | o => rcases n with _|_|n <;> simp [act,ex]
    | y => change ex .x 0 * sh 0 n = 0; rw [sh_zero']; simp
    | e =>
      change ex .x 0 * sh 0 n + star k (k+1) 0 _ n = 0
      rw [sh_zero',star_zero']; simp
    | f =>
      change ex .x 0 * sh 0 n + 0 * (0:ℚ) + _ * (0:ℚ) * 0 + star k k 0 _ n = 0
      rw [sh_zero',star_zero']; simp
lemma iter_y (j : ℕ) : (μ k ex ^ j) (μ k ex ey) = fun i n => match i with | .y => dl (j+1) n | _ => 0 := by
  have base (j : ℕ) : act k ex (fun i n => match i with | .y => dl j n | _ => 0) =
      fun i n => match i with | .y => dl (j+1) n | _ => 0 := by
    funext i n
    cases i with
    | y => change ex .x 0 * sh (dl j) n = _; rw [sh_dl]; simp [ex]
    | x => change ex .x 0 * sh 0 n = 0; rw [sh_zero']; simp
    | o =>
      change pos (ex .x) n * (0:ℚ) + ex .x 0 * sh (pos 0) n = 0
      rw [pos_zero',sh_zero']; simp
    | e =>
      change ex .x 0 * sh 0 n + star k (k+1) 0 _ n = 0
      rw [sh_zero',star_zero']; simp
    | f =>
      change ex .x 0 * sh 0 n + 0 * (0:ℚ) + _ * (0:ℚ) * 0 + star k k 0 _ n = 0
      rw [sh_zero',star_zero']; simp
  induction j with
  | zero =>
    have : ey = fun i n => match i with | .y => dl 0 n | _ => 0 := by
      funext i n; cases i <;> cases n <;> simp [ey,dl]
    rw [this]; exact base 0
  | succ j ih => rw [pow_succ_act,ih,base]

/-! ### The failure of associativity -/

section failure
variable (hp : p.Prime) (hk : 1 ≤ k) (h1 : 2*k+5 ≤ p) (h2 : p ≤ 3*k+4)

/-- The model with the parameters of this section. -/
def M : Model p (k+2) 5 V := model hp hk (by omega) h2
/-- The obstruction ring. -/
def P : Product (M hp hk h1 h2).Ring := (M hp hk h1 h2).product
/-- The two series are defined. -/
theorem defined : Defined (P hp hk h1 h2) p (k+2) 5 := (M hp hk h1 h2).defined hp (by omega) (by omega)

/-- In the rational space, `W(c)` and `W(x) ∘ y` agree modulo the ideal. -/
lemma key {N : ℕ} (hN : p ≤ N) : (M hp hk h1 h2).ser N ec ec - ((M hp hk h1 h2).ser N ex ex + ey +
    (M hp hk h1 h2).ser N ex (μ k ex ey)) ∈ (M hp hk h1 h2).I := by
  intro i n hn
  have s1 (a v : V) : (M hp hk h1 h2).ser N a v i n =
      ∑ j ∈ range N, ((j+1).factorial:ℚ)⁻¹ * (μ k a ^ j) v i n := by
    rw [Model.ser,Finset.sum_apply,Finset.sum_apply]; rfl
  rw [Pi.sub_apply,Pi.sub_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,s1,s1,s1]
  simp only [iter_x,iter_y]
  cases i with
  | x =>
    simp only [(iter_c _).1,mul_zero,sum_const_zero,add_zero]
    rw [show ey .x n = 0 from rfl,add_zero,sub_self]; exact Div.zero
  | o =>
    simp only [(iter_c _).2.1,Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
    rw [show ey .o n = 0 from rfl,add_zero,sub_self]; exact Div.zero
  | f =>
    simp only [(iter_c _).2.2.1,Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
    rw [show ey .f n = 0 from rfl,add_zero,sub_self]; exact Div.zero
  | y =>
    have hn : n < p := hn
    have e1 : ∑ j ∈ range N, ((j+1).factorial:ℚ)⁻¹ * (μ k ec ^ j) ec .y n = (n.factorial:ℚ)⁻¹ := by
      rw [← γ_sum n]
      symm
      refine sum_subset_zero_on_sdiff (range_mono (by omega)) (fun j hj => ?_) (fun j hj => ?_)
      · have : ¬ j ≤ n := by simp at hj; omega
        rw [(iter_c j).2.2.2,if_neg this,mul_zero]
      · rw [(iter_c j).2.2.2,if_pos (by have := mem_range.mp hj; omega)]
    have e2 : ey .y n + ∑ j ∈ range N, ((j+1).factorial:ℚ)⁻¹ * dl (j+1) n = (n.factorial:ℚ)⁻¹ := by
      cases n with
      | zero => simp [ey,dl]
      | succ n =>
        rw [sum_eq_single n]
        · simp [ey,dl]
        · intro j _ hj; simp [dl,Ne.symm hj]
        · intro h; exact absurd (mem_range.mpr (by omega)) h
    rw [e1]
    simp only [mul_zero,sum_const_zero,zero_add]
    rw [e2,sub_self]; exact Div.zero
  | e =>
    have hn : n < p-2*k-2 := hn
    simp only [mul_zero,sum_const_zero,add_zero,zero_add]
    rw [show ey .e n = 0 from rfl,sub_zero]
    have h3 : (n:ℤ)/((k:ℤ)+2) = 0 := by
      have h4 : (n:ℤ)/((k:ℤ)+2) < 1 := fl_lt (by omega) (by omega)
      have h5 : 0 ≤ (n:ℤ)/((k:ℤ)+2) := fl_le (by omega) (by omega)
      omega
    refine (Div.of_int (sum_mem fun j _ => ?_)).mono hp (by simp only [tor,tor_top,h3]; omega)
    rcases Nat.lt_or_ge (n+k+1) j with h|h
    · rw [(iter_e hp j n).2 h,mul_zero]; exact zero_mem _
    · exact mul_mem (unit_fact hp (by omega)) ((iter_e hp j n).1 hn)

/-- The product `c · w` is not zero in the obstruction ring. -/
lemma cw : μ k ec ew ∉ (M hp hk h1 h2).I := by
  intro h
  have h3 := h .f (p-2*k-3) (by change _ < p-2*k-2; omega)
  have h4 : ((p-2*k-3:ℕ):ℤ)/((k:ℤ)+2) = 0 := by
    have h4 : ((p-2*k-3:ℕ):ℤ)/((k:ℤ)+2) < 1 := fl_lt (by omega) (by omega)
    have h5 : 0 ≤ ((p-2*k-3:ℕ):ℤ)/((k:ℤ)+2) := fl_le (by omega) (by omega)
    omega
  have e : μ k ec ew .f (p-2*k-3) = (-1)^k * (((p-k-2).choose (k+1) : ℕ) * γ (p-1)) := by
    change ec .x 0 * sh (ew .f) _ + ec .e _ * ew .o 0 +
      (-1)^k * (((p-2*k-3+k+1).choose (k+1) : ℕ):ℚ) * ec .y (p-2*k-3+2*k+2) * ew .o 0 +
      star k k (ec .y) (fun s => ew .o (k-s)) _ = _
    rw [star_congr (C:=fun _ => 0) (fun s hs => by
      obtain ⟨t,ht⟩ : ∃ t, k-s = t+1 := ⟨k-s-1,by omega⟩
      rw [ht]; rfl),star_zero,show ew .f = 0 from rfl,sh_zero',show p-2*k-3+k+1 = p-k-2 by omega,
      show p-2*k-3+2*k+2 = p-1 by omega,show ec .y (p-1) = γ (p-1) from rfl,
      show ew .o 0 = 1 from rfl]
    simp [show ec .e (p-2*k-3) = 0 from rfl]; ring
  rw [e] at h3
  simp only [tor,tor_top,h4] at h3
  have h5 : (-1:ℚ)^k * ((-1)^k * (((p-k-2).choose (k+1) : ℕ) * γ (p-1))) ∈ Zp p :=
    mul_mem (pow_mem (neg_mem (one_mem _)) _) (h3.mono hp (l:=0) (by omega)).int
  rw [← mul_assoc,← mul_pow] at h5
  norm_num at h5
  exact not_int hp (a:=p-k-2) (b:=k+1) (by omega) (by omega) h5

/-! ### The orbit map -/

/-- Weights which are raised by the product. -/
def wt (k : ℕ) : Ix → ℕ → ℕ
  | .x, n => n
  | .y, n => n
  | .o, n => n+1
  | .e, n => n+2*k+2
  | .f, n => n+2*k+3
/-- The filtration by weight. -/
def Filt (k d : ℕ) : Submodule ℚ V where
  carrier := {v | ∀ i n, wt k i n < d → v i n = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun ha hb i n h => by rw [Pi.add_apply,Pi.add_apply,ha i n h,hb i n h,add_zero]
  smul_mem' := fun c v hv i n h => by rw [Pi.smul_apply,Pi.smul_apply,hv i n h,smul_zero]

lemma filt_sh {d : ℕ} {l : ℚ} {b : V} {i : Ix} {n : ℕ} (hw : wt k i n < d+1)
    (h : (0 < d → l = 0) ∨ b ∈ Filt k d) : l * sh (b i) n = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have h3 : wt k i (n+1) = wt k i n + 1 := by cases i <;> simp only [wt] <;> ring
    rcases h with h|h
    · rw [h (by omega),zero_mul]
    · rw [sh_succ,h i n (by omega),mul_zero]

theorem W_inj : Function.Injective (defined hp hk h1 h2).W := by
  refine Model.W_inj _ (Filt k) ?_ ?_ ?_ ?_ (T:=p+2*k+4) ?_
  · exact eq_top_iff.mpr fun v _ i n h => absurd h (Nat.not_lt_zero _)
  · exact fun d v hv i n h => hv i n (by omega)
  · intro d a b ha i n h
    change act k a b i n = 0
    have hx : 0 < d → a .x 0 = 0 := fun hd => ha .x 0 hd
    have hs (i : Ix) (h : wt k i n < d+1) := filt_sh (b:=b) h (Or.inl hx)
    have hst (r : ℕ) (hr : r ≤ k+1) (B : ℕ → ℚ) (hn : n+2*k+1 < d) : star k r (a .y) B n = 0 :=
      sum_eq_zero fun s hs => by
        have := mem_range.mp hs
        rw [ha .y (n+s+k+1) (by simp only [wt]; omega)]; ring
    cases i with
    | x => exact hs .x h
    | y => exact hs .y h
    | o =>
      simp only [wt] at h
      cases n with
      | zero => simp [act]
      | succ n =>
        change a .x (n+1) * _ + a .x 0 * _ = 0
        rw [ha .x (n+1) (by simp only [wt]; omega),hx (by omega)]; ring
    | e =>
      change a .x 0 * sh (b .e) n + star k (k+1) (a .y) _ n = 0
      have h' := h
      simp only [wt] at h'
      rw [hs .e h,hst _ le_rfl _ (by omega),add_zero]
    | f =>
      have h' := h
      simp only [wt] at h'
      change a .x 0 * sh (b .f) n + a .e n * _ + _ * a .y (n+2*k+2) * _ + star k k (a .y) _ n = 0
      rw [hs .f h,hst _ (Nat.le_succ k) _ (by omega),ha .e n (by simp only [wt]; omega),
        ha .y (n+2*k+2) (by simp only [wt]; omega)]; ring
  · intro d a b hb i n h
    change act k a b i n = 0
    have hs (i : Ix) (h : wt k i n < d+1) := filt_sh (l:=a .x 0) (b:=b) h (Or.inr hb)
    cases i with
    | x => exact hs .x h
    | y => exact hs .y h
    | o =>
      simp only [wt] at h
      rcases n with _|_|n
      · simp [act]
      · change a .x 1 * b .o 0 + a .x 0 * 0 = 0
        rw [hb .o 0 (by simp only [wt]; omega)]; ring
      · change a .x (n+2) * b .o 0 + a .x 0 * b .o (n+1) = 0
        rw [hb .o 0 (by simp only [wt]; omega),hb .o (n+1) (by simp only [wt]; omega)]; ring
    | e =>
      have h' := h
      simp only [wt] at h'
      change a .x 0 * sh (b .e) n + star k (k+1) (a .y) _ n = 0
      rw [hs .e h,star_congr (C:=fun _ => 0) fun s _ => hb .x (k-s) (by simp only [wt]; omega),
        star_zero,add_zero]
    | f =>
      have h' := h
      simp only [wt] at h'
      change a .x 0 * sh (b .f) n + a .e n * b .o 0 + _ * a .y (n+2*k+2) * b .o 0 +
        star k k (a .y) _ n = 0
      rw [hs .f h,star_congr (C:=fun _ => 0) fun s _ => hb .o (k-s) (by simp only [wt]; omega),
        star_zero,hb .o 0 (by simp only [wt]; omega)]; ring
  · intro v hv i n hn
    rw [hv i n (by cases i <;> simp only [wt,cut] at hn ⊢ <;> omega)]
    exact Div.zero

/-! ### Finiteness -/

lemma lat_low (hk : 1 ≤ k) (h2 : p ≤ 3*k+4) {i : Ix} {n : ℕ} (hn : n < cut p k i) :
    -3 ≤ lat k 0 i n := by
  have hK : (0:ℤ) < k+1 := by omega
  cases i <;> simp only [lat,sub_zero,cut] at hn ⊢
  · have : (n:ℤ)/(k+1) < 1 := fl_lt hK (by omega)
    omega
  · have : (n:ℤ)/(k+1) < 1 := fl_lt hK (by omega)
    omega
  · have : (n:ℤ)/(k+1) < 4 := fl_lt hK (by omega)
    omega
  · have : (n:ℤ)/(k+1) < 2 := fl_lt hK (by omega)
    omega
  · have : ((n:ℤ)+1)/(k+1) < 2 := fl_lt hK (by omega)
    omega
lemma tor_high (i : Ix) (n : ℕ) : tor k (k+2) i n ≤ 5 := by
  have l2 : 0 ≤ (n:ℤ)/((k:ℤ)+2) := fl_le (by omega) (by omega)
  cases i <;> simp only [tor,tor_top] <;> omega

/-- Every rational number with denominator at most `p³` is congruent to one of finitely many. -/
lemma approx (hp : p.Prime) {q : ℚ} (h : Div p (-3) q) :
    ∃ r : Fin (p^8), Div p 5 (q - (r.1:ℚ)/p^3) := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨c,u,t,hu,e⟩ := Res.exists_of hz 8
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hP : (0:ℤ) < (p:ℤ)^8 := by have := hp.pos; positivity
  have hu0 : u ≠ 0 := by
    rintro rfl; rw [Nat.coprime_zero_left] at hu; exact hp.one_lt.ne' hu
  have m0 := Int.emod_nonneg c hP.ne'
  have m1 := Int.emod_lt_of_pos c hP
  refine ⟨⟨(c % (p:ℤ)^8).toNat,by zify; rw [Int.toNat_of_nonneg m0]; exact m1⟩,
    t*(u:ℚ)⁻¹ + (c / (p:ℤ)^8 : ℤ),add_mem (mul_mem (intCast_mem _ t) (Zp.unit hu hu0)) (intCast_mem _ _),?_⟩
  have e1 : (((c % (p:ℤ)^8).toNat : ℕ):ℚ) = c - p^8 * (c / (p:ℤ)^8 : ℤ) := by
    have h1 := Int.emod_add_mul_ediv c ((p:ℤ)^8)
    have h2 : (((c % (p:ℤ)^8).toNat : ℕ):ℤ) = c - p^8 * (c / (p:ℤ)^8) := by
      rw [Int.toNat_of_nonneg m0]; linarith
    exact_mod_cast h2
  have e2 : z - c = p^8*t*(u:ℚ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (by exact_mod_cast hu0)]; exact e
  dsimp only
  rw [e1,show z = c + p^8*t*(u:ℚ)⁻¹ by linarith,show (p:ℚ)^(-3:ℤ) = ((p:ℚ)^3)⁻¹ by
    rw [zpow_neg]; norm_cast,show ((p:ℚ)^(5:ℤ)) = p^5 by norm_cast]
  field_simp; ring

open Classical in
instance finite : Finite (M hp hk h1 h2).Ring := by
  let rep (r : Ix → Fin p → Fin (p^8)) : V := fun i n => if h : n < p then ((r i ⟨n,h⟩).1:ℚ)/p^3 else 0
  refine Finite.of_surjective (fun r => (M hp hk h1 h2).cls (rep r)) fun x => ?_
  obtain ⟨a,ha,rfl⟩ := Model.surj x
  have h3 (i : Ix) (n : Fin p) : ∃ r : Fin (p^8), n.1 < cut p k i → Div p 5 (a i n - (r.1:ℚ)/p^3) := by
    by_cases hn : n.1 < cut p k i
    · obtain ⟨r,hr⟩ := approx hp ((ha i n hn).mono hp (lat_low hk h2 hn))
      exact ⟨r,fun _ => hr⟩
    · exact ⟨⟨0,Nat.pow_pos hp.pos⟩,fun h => absurd h hn⟩
  choose r hr using h3
  have h4 : a - rep r ∈ (M hp hk h1 h2).I := by
    intro i n hn
    have hn' : n < p := lt_of_lt_of_le hn (by cases i <;> simp only [cut] <;> omega)
    have := (hr i ⟨n,hn'⟩ hn).mono hp (tor_high (k:=k) i n)
    rw [Pi.sub_apply,Pi.sub_apply]
    simpa only [rep,dif_pos hn'] using this
  have h5 : rep r ∈ (M hp hk h1 h2).Λ := by
    have := sub_mem ha ((M hp hk h1 h2).le h4)
    rwa [sub_sub_cancel] at this
  exact ⟨r,((Model.cls_eq ha h5).mpr h4).symm⟩

theorem W_bij : Function.Bijective (defined hp hk h1 h2).W :=
  Finite.injective_iff_bijective.mp (W_inj hp hk h1 h2)

/-! ### The theorem -/

lemma ey_act (b : V) : μ k ey b = 0 := by
  have hst (r : ℕ) (B : ℕ → ℚ) (n : ℕ) : star k r (ey .y) B n = 0 :=
    sum_eq_zero fun s _ => by rw [show ey .y (n+s+k+1) = 0 from rfl]; ring
  funext i n
  cases i with
  | x => exact zero_mul _
  | y => exact zero_mul _
  | o =>
    change pos (0:ℕ → ℚ) n * _ + 0 * _ = 0
    rw [pos_zero']; simp
  | e => change 0 * _ + star k (k+1) (ey .y) _ n = 0; rw [hst]; simp
  | f =>
    change 0 * _ + 0 * _ + _ * 0 * _ + star k k (ey .y) _ n = 0
    rw [hst]; simp
lemma ex_ew : μ k ex ew = 0 := by
  have hp1 : pos (ew .o) = 0 := by funext n; cases n <;> rfl
  have hp2 : pos (ex .x) = 0 := by funext n; cases n <;> rfl
  funext i n
  cases i with
  | x => change _ * sh 0 n = 0; rw [sh_zero']; simp
  | y => change _ * sh 0 n = 0; rw [sh_zero']; simp
  | o =>
    change pos (ex .x) n * _ + _ * sh (pos (ew .o)) n = 0
    rw [hp1,hp2,sh_zero']; simp
  | e => change _ * sh 0 n + star k (k+1) 0 _ n = 0; rw [sh_zero',star_zero']; simp
  | f =>
    change _ * sh 0 n + 0 * _ + _ * 0 * _ + star k k 0 _ n = 0
    rw [sh_zero',star_zero']; simp

/-- The operation is not associative, for any right inverse of the orbit map. -/
theorem not_associative {Ω : (M hp hk h1 h2).Ring → (M hp hk h1 h2).Ring}
    (hΩ : Function.RightInverse Ω (defined hp hk h1 h2).W) :
    ¬ ∀ a b c, law Ω (defined hp hk h1 h2).V (law Ω (defined hp hk h1 h2).V a b) c =
      law Ω (defined hp hk h1 h2).V a (law Ω (defined hp hk h1 h2).V b c) := by
  intro h
  set D := defined hp hk h1 h2 with hD
  have mx : ex ∈ (M hp hk h1 h2).Λ := ex_mem hp
  have my : ey ∈ (M hp hk h1 h2).Λ := ey_mem hp
  have mw : ew ∈ (M hp hk h1 h2).Λ := ew_mem hp
  have mc : ec ∈ (M hp hk h1 h2).Λ := ec_mem hp h1
  set x := (M hp hk h1 h2).cls ex
  set y := (M hp hk h1 h2).cls ey
  set w := (M hp hk h1 h2).cls ew
  set c := (M hp hk h1 h2).cls ec
  have inv (a) : Ω (D.W a) = a := W_inj hp hk h1 h2 (hΩ _)
  have L0 {a b : V} (ha : a ∈ (M hp hk h1 h2).Λ) (hb : b ∈ (M hp hk h1 h2).Λ) (e : μ k a b = 0) :
      D.V ((M hp hk h1 h2).cls a) ((M hp hk h1 h2).cls b) = 0 := by
    rw [D.V_zero]
    refine (Model.product_cls ha hb).trans ?_
    change (M hp hk h1 h2).cls (μ k a b) = 0
    rw [e,Model.cls_zero]
  have e1 : D.V y y = 0 := L0 my my (ey_act _)
  have e2 : D.V y w = 0 := L0 my mw (ey_act _)
  have e3 : D.V x w = 0 := L0 mx mw ex_ew
  have e4 : Ω y = y := by
    have := inv y
    rwa [D.W_fixed ((D.V_zero _ _).mp e1)] at this
  -- `W(c) = W(x) ∘ y`
  have e5 : D.W c = D.W x + y + D.V x y := by
    have hN : 2*((k+2)*5) ≤ 2*((k+2)*5)+p := Nat.le_add_right _ _
    have hs {a v : V} (ha : a ∈ (M hp hk h1 h2).Λ) (hv : v ∈ (M hp hk h1 h2).Λ) :=
      Model.ser_mem (M:=M hp hk h1 h2) hp (by omega) (by omega) ha hv (2*((k+2)*5)+p)
    have hxy := (M hp hk h1 h2).mul_mem mx my
    rw [Model.W_cls D mc hN,Model.W_cls D mx hN,Model.V_cls D mx my hN,
      ← Model.cls_add (hs mx mx) my,← Model.cls_add (add_mem (hs mx mx) my) (hs mx hxy),
      Model.cls_eq (hs mc mc) (add_mem (add_mem (hs mx mx) my) (hs mx hxy))]
    exact key hp hk h1 h2 (Nat.le_add_left _ _)
  have h3 := h (D.W x) y w
  have e6 : law Ω D.V (D.W x) y = D.W c := by rw [law,inv,e5]
  have e7 : law Ω D.V y w = y + w := by rw [law,e4,e2,add_zero]
  rw [e6,e7] at h3
  simp only [law,inv,D.V_add,e3,add_zero] at h3
  have e8 : D.V c w = 0 := by
    rw [e5] at h3
    have h5 : D.W x + y + D.V x y + w + D.V c w = D.W x + y + D.V x y + w + 0 := by rw [h3]; abel
    exact add_left_cancel h5
  rw [D.V_zero] at e8
  have e9 : (M hp hk h1 h2).cls (μ k ec ew) = 0 := (Model.product_cls mc mw).symm.trans e8
  exact cw hp hk h1 h2 ((Model.cls_eq_zero ((M hp hk h1 h2).mul_mem mc mw)).mp e9)

end failure
end
end Flow.Obstruction
