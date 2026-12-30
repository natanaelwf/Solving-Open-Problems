import Flow21123.Source
import Flow21123.Rank
import Flow21123.Threshold
import Flow21123.Domain
import Flow21123.Index
import Flow21123.Rigidity
import Flow21123.Quotients
import Flow21123.Pseudobrace

/-!
# Main theorems

`answer` is the answer to Problem 21.123 of the Kourovka Notebook under the factorial convention, with a
map `pA → A` for the division. The other theorems are stronger or complementary results.
-/

namespace Flow
noncomputable section
open Finset

/-- For `p > 2` the inequality `3m ≤ p+1` implies `2m ≤ p-1`. -/
lemma two_of_three {p m : ℕ} (hp : p.Prime) (h2 : 2 < p) (hm : 1 ≤ m) (h : 3*m ≤ p+1) : 2*m ≤ p-1 := by
  rcases Nat.lt_or_ge p 5 with h5|h5
  · have : p = 3 ∨ p = 4 := by omega
    rcases this with rfl|rfl
    · omega
    · exact absurd hp (by decide)
  · omega

/-- The value of the parameter used in the source. -/
lemma quarter {p : ℕ} (h : 3 < p) (hp : p.Prime) : 1 ≤ (p-1)/4 ∧ 2*((p-1)/4) ≤ p-1 ∧ 3*((p-1)/4) ≤ p+1 := by
  have : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  omega

/-! ## The group of flows -/

/-- The conclusions about the pair of series `W`, `V` and the inverse `Ω` of `W`. -/
structure Conclusions {A : Type*} [AddCommGroup A] (P : Product A) (p m : ℕ) (W : A → A)
    (V : A → A → A) (Ω : A → A) : Prop where
  /-- terms exist, and all admissible choices of positions and roots give the same sums -/
  series : ∀ W' V', Flexible P p m (val p) (val p) W' V' ↔ W' = W ∧ V' = V
  left : Function.LeftInverse Ω W
  right : Function.RightInverse Ω W
  /-- `a ∘ b = a + b + V(Ω(a),b)` is a group law, and `(A,+,∘)` is a left brace -/
  brace : ∃ B : IsBrace (law Ω V), Solution B.braidMap ∧
    /- the annihilator filtrations coincide -/
    (∀ i x, (∀ w : List A, w.length = i → word P.L w x = 0) ↔
      ∀ w : List A, w.length = i → word B.star w x = 0) ∧
    /- the star maps of the brace satisfy the same bounds -/
    Bounds p m B.star
  /-- `W(k a) ∘ x = W(a) ∘ (⋯ (W(a) ∘ x))` -/
  powers : ∀ a x k, law Ω V (W (k • a)) x = (law Ω V (W a))^[k] x
  /-- `W` is a homomorphism on cyclic subgroups -/
  cyclic : ∀ a (i j : ℕ), law Ω V (W (i • a)) (W (j • a)) = W ((i+j) • a)
  /-- additive and multiplicative orders coincide -/
  orders : ∀ x k, (law Ω V x)^[k] 0 = 0 ↔ k • x = 0
  /-- the elements which act trivially are the same -/
  socle : ∀ a, (∀ x, law Ω V a x = a + x) ↔ ∀ x, P.L a x = 0

/-- **The group of flows is a group and a left brace** when `3m ≤ p+1`. The ring may be infinite. -/
theorem group_of_flows {A : Type*} [AddCommGroup A] {P : Product A} {p m n : ℕ} (hp : p.Prime)
    (h2 : 2 < p) (hm : 1 ≤ m) (h3 : 3*m ≤ p+1) (hA : ∀ x : A, p^n • x = 0) (hB : Bounds p m P.L) :
    ∃ W V Ω, Conclusions P p m W V Ω := by
  let D : Setup P p m n := ⟨⟨⟨hp,hm,two_of_three hp h2 hm h3,hA⟩,hB⟩,.inl h3⟩
  refine ⟨D.W,D.V,D.Ω,fun _ _ => D.canonical,D.Ω_left,D.Ω_right,
    ⟨D.brace,D.brace.yang_baxter,D.same_layers,D.star_bounds⟩,D.powers,D.cyclic,D.same_order,fun a => ?_⟩
  rw [← D.socle a]
  refine forall_congr' fun x => ?_
  rw [IsBrace.star_apply]
  change D.op a x = a + x ↔ _
  constructor
  · intro h; rw [h]; abel
  · intro h; rw [sub_sub,sub_eq_zero] at h; exact h

/-- If in addition `|A| = p^k`, all products of `k` left multiplications vanish, in the pre-Lie ring and
in the brace. -/
theorem nilpotency {A : Type*} [AddCommGroup A] {P : Product A} {p m k : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hA : Nat.card A = p^k) (hB : Bounds p m P.L) {W : A → A} {V : A → A → A} {Ω : A → A}
    (hC : Conclusions P p m W V Ω) (w : List A) (x : A) (hw : w.length = k) :
    word P.L w x = 0 ∧ ∀ B : IsBrace (law Ω V), word B.star w x = 0 := by
  have h (v : List A) (hv : v.length = k) := (hB.nil hm (exponent hA hp.pos)).length hp hA v x hv
  obtain ⟨B,_,hl,_⟩ := hC.brace
  exact ⟨h w hw,fun _ => (hl k x).mp h w hw⟩

/-- **Factorial reading of Problem 21.123.** Let `A` be a pre-Lie ring of order `p^n`, `p > 3`, with Property 3.
There are maps `W`, `V`, `Ω` such that `Ω` is the inverse of `W` and `a ∘ b = a + b + V(Ω(a),b)` is a
group law making `(A,+,∘)` a left brace. They are computed by the factorial series: for every map
`d : pA → A` with `p d(x) = x` and all integers `z j` inverse to `j!/p^{v_p(j!)}`, legal calculations of
all terms exist, and every legal choice of the terms has the sums `W` and `V`. For a suitable `d` the
literal formula with consecutive divisions is legal in all degrees, and it is one of these choices. -/
theorem answer {A : Type*} [AddCommGroup A] {P : Product A} {p n : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hA : Nat.card A = p^n) (hP : Property3 P p) :
    (∃ W V Ω, Conclusions P p ((p-1)/4) W V Ω ∧
      ∀ (d : Domain p A → A) (z : ℕ → ℤ), Pullback p d → Units p n z →
        (∃ T, Terms P p ((p-1)/4) d z T) ∧
        ∀ T, Terms P p ((p-1)/4) d z T → ∀ k ≥ 2*((p-1)/4*n), ∀ a b,
          (∑ i ∈ range k, T a none (i+1)) = W a ∧ (∑ i ∈ range k, T a (some b) (i+1)) = V a b) ∧
    (∃ z, Units p n z) ∧
    (∃ d : Domain p A → A, Pullback p d ∧ ∀ (z : ℕ → ℤ) (a x : A) (j : ℕ), ∃ v,
      Literal P p ((p-1)/4) d z a x j v) ∧
    ∀ (d : Domain p A → A) (z : ℕ → ℤ) (a x v : A) (j : ℕ), 0 < j →
      Literal P p ((p-1)/4) d z a x j v → Term P p ((p-1)/4) d z a x j v := by
  obtain ⟨h1,h2,h3'⟩ := quarter h3 hp
  have hk := exponent hA hp.pos
  let D : Setup P p ((p-1)/4) n := ⟨⟨⟨hp,h1,h2,hk⟩,hP⟩,.inl h3'⟩
  obtain ⟨W,V,Ω,hC⟩ := group_of_flows hp (by omega) h1 h3' hk hP
  obtain ⟨rfl,rfl⟩ := D.canonical.mp ((hC.series W V).mpr ⟨rfl,rfl⟩)
  exact ⟨⟨_,_,Ω,hC,fun d z hd hz => ⟨D.terms_legal d z,fun T hT k hk a b => D.terms_sum hd hz hT hk a b⟩⟩,
    units_exist hp n,D.toDefined.consecutive,fun _ _ _ _ _ _ hj h => D.toDefined.literal hj h⟩

/-- Consecutive divisions are not legal for every `d`, not even for all `d` with `d(0) = 0`. -/
theorem consecutive_failure {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (h2 : 2*m ≤ p-1) :
    ∃ (A : Type) (_ : AddCommGroup A) (P : Product A), Defined P p m (2*p) ∧
      ∃ (d : Domain p A → A) (a : A), Pullback p d ∧ (∀ x, x.1 = 0 → d x = 0) ∧
        ∀ z v, ¬ Literal P p m d z a a (2*p) v :=
  let ⟨d,h1,h3,h4,_⟩ := Mixed.failure hp hm h2
  ⟨_,_,_,Mixed.defined hp hm h2,d,(0,1),h1,h3,h4⟩

/-! ## The exact range of the parameter -/

/-- **The obstruction.** If `2m ≤ p-1` and `3m ≥ p+2`, there is a finite pre-Lie ring which satisfies
the length conditions, in which the two series are defined and independent of all choices and the
orbit map is bijective, but the operation is not associative. -/
theorem obstruction {p m : ℕ} (hp : p.Prime) (h2 : 2*m ≤ p-1) (h3 : p+2 ≤ 3*m) :
    ∃ (A : Type) (_ : AddCommGroup A) (P : Product A), Finite A ∧ (∀ x : A, p^5 • x = 0) ∧ Bounds p m P.L ∧
      ∃ (W : A → A) (V : A → A → A), (∀ W' V', Flexible P p m (val p) (val p) W' V' ↔ W' = W ∧ V' = V) ∧
        Function.Bijective W ∧ ∀ Ω, Function.RightInverse Ω W →
          ¬ ∀ a b c, law Ω V (law Ω V a b) c = law Ω V a (law Ω V b c) := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by have := hp.two_le; omega⟩
  have hk : 1 ≤ k := by have := hp.two_le; omega
  have h1 : 2*k+5 ≤ p := by have := hp.two_le; omega
  have h4 : p ≤ 3*k+4 := by omega
  let D := Obstruction.defined hp hk h1 h4
  exact ⟨_,_,Obstruction.P hp hk h1 h4,Obstruction.finite hp hk h1 h4,D.exponent,D.bounds,D.W,D.V,
    fun _ _ => D.canonical,Obstruction.W_bij hp hk h1 h4,fun _ h => Obstruction.not_associative hp hk h1 h4 h⟩

/-- If `2m ≥ p+1`, there is a finite pre-Lie ring with the length conditions and an element `a` for
which the term of degree `p` of the orbit series is not defined: no position of the division is
admissible, and at every position where a root exists its choice changes the value. -/
theorem undefined {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (h2 : p+1 ≤ 2*m) :
    ∃ (A : Type) (_ : AddCommGroup A) (P : Product A), Finite A ∧ (∀ x : A, p^2 • x = 0) ∧ Bounds p m P.L ∧
      ∃ a : A, (∀ z, ¬ Allowed P p m (val p) a a p z) ∧
        ∀ i ≤ p-1, ∀ y, p • y = (P.L a ^ i) a →
          ∃ y', p • y' = (P.L a ^ i) a ∧ (P.L a ^ (p-1-i)) y' ≠ (P.L a ^ (p-1-i)) y := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
  exact ⟨_,_,Domain.P p k,inferInstance,Domain.exp2,Domain.bounds,Domain.x p k,Domain.no_term hp h2,
    fun i hi y hy => Domain.ambiguous hp h2 i hi y hy⟩

/-- **Pseudobraces which are not braces.** In the situation of `obstruction` the operation satisfies all
axioms of a pseudobrace. The smallest examples of this kind have order `p²`. -/
theorem pseudobraces {p : ℕ} (hp : p.Prime) :
    (∃ op : ZMod p × ZMod p → ZMod p × ZMod p → ZMod p × ZMod p, IsPseudobrace p 2 op ∧ ¬ IsBrace op) ∧
    ∀ m, 2*m ≤ p-1 → p+2 ≤ 3*m → ∃ (A : Type) (_ : AddCommGroup A) (P : Product A) (k : ℕ) (W Ω : A → A)
      (V : A → A → A), Bounds p m P.L ∧ Flexible P p m (val p) (val p) W V ∧
        Function.LeftInverse Ω W ∧ Function.RightInverse Ω W ∧
        IsPseudobrace p k (law Ω V) ∧ ¬ IsBrace (law Ω V) := by
  refine ⟨⟨_,Pseudo.example_of_order_sq hp⟩,fun m h2 h3 => ?_⟩
  obtain ⟨A,_,P,_,hA,hB,W,V,hW,hbij,hn⟩ := obstruction hp h2 h3
  haveI : Fact p.Prime := ⟨hp⟩
  let D : Defined P p m 5 := ⟨⟨hp,by have := hp.two_le; omega,h2,hA⟩,hB⟩
  obtain ⟨rfl,rfl⟩ := D.canonical.mp ((hW W V).mpr ⟨rfl,rfl⟩)
  obtain ⟨Ω,hl,hr⟩ := Function.bijective_iff_has_inverse.mp hbij
  obtain ⟨k,hk⟩ := exists_card hA
  exact ⟨A,_,P,k,_,Ω,_,hB,D.canonical.mpr ⟨rfl,rfl⟩,hl,hr,D.pseudobrace hk hl hr,fun B => hn Ω hr B.assoc⟩

/-- The two series exist on every finite pre-Lie ring with the length conditions, and give a group law. -/
def Universal (p m : ℕ) (r t : ℕ → ℕ) : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A] (P : Product A), (∃ n, ∀ x : A, p^n • x = 0) → Bounds p m P.L →
    ∃ W V Ω, Flexible P p m r t W V ∧ Function.RightInverse Ω W ∧
      ∀ a b c, law Ω V (law Ω V a b) c = law Ω V a (law Ω V b c)

/-- **The exact threshold.** For a prime `p` and `m ≥ 2` the group of flows is defined and is a group on
all finite pre-Lie rings with the length conditions if and only if `3m ≤ p+1`. -/
theorem threshold {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) : Universal p m (val p) (val p) ↔ 3*m ≤ p+1 := by
  constructor
  · intro h
    by_contra h3
    rcases Nat.lt_or_ge (p-1) (2*m) with h2|h2
    · have hne : p ≠ 2*m := fun h4 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp ⟨m,h4⟩
        omega
      obtain ⟨A,_,P,_,hA,hB,a,ha,-⟩ := undefined hp hm (by omega)
      obtain ⟨W,V,Ω,⟨B,_,hB',_⟩,-⟩ := h A P ⟨2,hA⟩ hB
      exact ha _ (hB' a p hp.pos)
    · obtain ⟨A,_,P,_,hA,hB,W,V,hW,_,hn⟩ := obstruction hp h2 (by omega)
      obtain ⟨W',V',Ω,hf,hΩ,ha⟩ := h A P ⟨5,hA⟩ hB
      obtain ⟨rfl,rfl⟩ := (hW _ _).mp hf
      exact hn Ω hΩ ha
  · rintro h3 A _ _ P ⟨n,hA⟩ hB
    obtain ⟨W,V,Ω,hC⟩ := group_of_flows hp (by omega) (by omega) h3 hA hB
    obtain ⟨B,-⟩ := hC.brace
    exact ⟨W,V,Ω,(hC.series W V).mpr ⟨rfl,rfl⟩,hC.right,B.assoc⟩

/-! ## The number of divisions -/

/-- **The complete classification.** For a prime `p ≥ 5`, `m ≥ 2` and arbitrary numbers of divisions
`r j` in the orbit series and `t j` in the action series, the operation is defined and associative on
all finite pre-Lie rings with the length conditions if and only if `r j = t j = v_p(j!)` for all
`j ≥ 1` and `3m ≤ p+1`. -/
theorem classification {p m : ℕ} {r t : ℕ → ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : 2 ≤ m) :
    Universal p m r t ↔ (∀ j, 0 < j → r j = val p j ∧ t j = val p j) ∧ 3*m ≤ p+1 := by
  constructor
  · intro h
    have h1 := prime_rigidity hp h5 hm (prime_of_assoc hp hm fun h' N hh _ b => by
      haveI : NeZero (p^N) := ⟨pow_ne_zero _ hp.ne_zero⟩
      exact h _ (Test.prod p N h' b) ⟨N,Test.exponent⟩ (Test.bounds (by omega) hm))
    refine ⟨h1,(threshold hp hm).mp ?_⟩
    intro A _ _ P hA hB
    obtain ⟨W,V,Ω,hf,hr⟩ := h A P hA hB
    exact ⟨W,V,Ω,hf.congr (fun j hj => (h1 j hj).1) (fun j hj => (h1 j hj).2),hr⟩
  · rintro ⟨h1,h3⟩ A _ _ P hA hB
    obtain ⟨W,V,Ω,hf,hr⟩ := (threshold hp hm).mpr h3 A P hA hB
    exact ⟨W,V,Ω,hf.congr (fun j hj => (h1 j hj).1.symm) (fun j hj => (h1 j hj).2.symm),hr⟩

/-- **A minimal test.** On the rings `(ℤ/p^N)²` one instance of the power identity, for the exponent
`p` and one pair of elements, is equivalent to the factorial numbers of divisions. -/
theorem single_test {p m : ℕ} {r t : ℕ → ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : 2 ≤ m) (h2 : 2*m ≤ p-1) :
    PrimeTest p m r t ↔ ∀ j, 0 < j → r j = val p j ∧ t j = val p j := by
  refine ⟨prime_rigidity hp h5 hm,fun h h' N hh _ b => ?_⟩
  have hh' : 1 ≤ h' := by omega
  have D : Defined (Test.prod p N h' b) p m N :=
    { prime := hp, pos := by omega, two := h2, exponent := Test.exponent, bounds := Test.bounds hh' hm }
  let E := Test.setup hp h5 hh' N b
  have h3 : Flexible (Test.prod p N h' b) p m (val p) (val p) D.W D.V := D.canonical.mpr ⟨rfl,rfl⟩
  obtain ⟨e1,e2⟩ := E.canonical.mp (h3.weaken hm)
  rw [e1,e2] at h3
  exact ⟨E.W,E.V,E.Ω,h3.congr (fun j hj => (h j hj).1.symm) (fun j hj => (h j hj).2.symm),E.Ω_right,
    E.brace.power_at p _ _⟩

/-- **The test on the index.** If the divisions in the action are made only in the degrees divisible by
`p`, the operation is not associative on `(ℤ/p^{p+1})²`, for every prime `p ≥ 5` and all numbers of
divisions in the orbit series. The associator of `(1,0)`, `(1,0)`, `(0,1)` is `(0, 2 p^p)`. -/
theorem index_rule {p m : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : 2 ≤ m) (h2 : 2*m ≤ p-1) :
    ∃ (P : Product (ZMod (p^(p+1)) × ZMod (p^(p+1)))), (∀ a b, P.L a b = (0,p*a.1*b.2)) ∧ Bounds p m P.L ∧
      (∃ W V, Flexible P p m (Test.idx p) (Test.idx p) W V ∧ Function.Bijective W) ∧
      ∀ r W V Ω, Flexible P p m r (Test.idx p) W V → Function.RightInverse Ω W →
        law Ω V (law Ω V (1,0) (1,0)) (0,1) - law Ω V (1,0) (law Ω V (1,0) (0,1)) = (0,2*(p:ZMod (p^(p+1)))^p) ∧
        ((0,2*(p:ZMod (p^(p+1)))^p) : ZMod (p^(p+1)) × ZMod (p^(p+1))) ≠ 0 :=
  ⟨Test.prod p (p+1) 1 false,fun a b => by rw [Test.L]; simp [Test.act],Test.bounds le_rfl hm,
    Test.index_exists hp h5 hm h2,fun r W V Ω hf hi => ⟨(Test.index_defect hp h5 hm hf hi).1,
      fun h => Test.two_ne hp h5 (congrArg Prod.snd h)⟩⟩

/-! ## The correspondence with left braces -/

/-- **The exact correspondence.** Let `3m ≤ p+1` and let `A` be a finite abelian group with `p^n A = 0`.
The group of flows is a bijection from the pre-Lie ring structures on `A` satisfying the length
conditions onto the left brace structures on `A` satisfying them. -/
def flowEquiv {A : Type*} [AddCommGroup A] [Finite A] {p m n : ℕ} (hp : p.Prime) (h2 : 2 < p) (hm : 1 ≤ m)
    (h3 : 3*m ≤ p+1) (hA : ∀ x : A, p^n • x = 0) : PreLieRings A p m ≃ Braces A p m :=
  correspondence ⟨hp,hm,two_of_three hp h2 hm h3,hA⟩ h3

/-- The bijection is the group of flows, and its inverse is given by the logarithmic series
`Ω(a) = Σ (-1)^{j-1} j⁻¹ a*(⋯*a)`, `Ω(a) · b = Σ (-1)^{j-1} j⁻¹ a*(⋯*(a*b))`. -/
theorem flowEquiv_spec {A : Type*} [AddCommGroup A] [Finite A] {p m n : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (hm : 1 ≤ m) (h3 : 3*m ≤ p+1) (hA : ∀ x : A, p^n • x = 0) (P : PreLieRings A p m) :
    let B := flowEquiv hp h2 hm h3 hA P
    (∀ W V Ω, Flexible P.1 p m (val p) (val p) W V → Function.RightInverse Ω W → B.1 = law Ω V) ∧
    ∀ (W V) (Ω : A → A), Flexible P.1 p m (val p) (val p) W V → Function.RightInverse Ω W →
      ∀ (C : IsBrace B.1) (a b : A) (x y : ℕ → A),
        (∀ j, 0 < j → AllowedLog (C.star a) p m a j (x j)) →
        (∀ j, 0 < j → AllowedLog (C.star a) p m (C.star a b) j (y j)) →
        ∀ N ≥ 2*(m*n), (∑ i ∈ range N, x (i+1)) = Ω a ∧ (∑ i ∈ range N, y (i+1)) = P.1.L (Ω a) b := by
  let D : Setup P.1 p m n := ⟨⟨⟨hp,hm,two_of_three hp h2 hm h3,hA⟩,P.2⟩,.inl h3⟩
  have key (W V) (Ω : A → A) (hf : Flexible P.1 p m (val p) (val p) W V) (hΩ : Function.RightInverse Ω W) :
      W = D.W ∧ V = D.V ∧ Ω = D.Ω := by
    obtain ⟨rfl,rfl⟩ := D.canonical.mp hf
    exact ⟨rfl,rfl,funext fun x => D.W_inj ((hΩ x).trans (D.Ω_right x).symm)⟩
  constructor
  · intro W V Ω hf hΩ
    obtain ⟨rfl,rfl,rfl⟩ := key W V Ω hf hΩ
    rfl
  · intro W V Ω hf hΩ C a b x y hx hy N hN
    obtain ⟨rfl,rfl,rfl⟩ := key W V Ω hf hΩ
    let E : BraceSetup C p m n := D.braceSetup
    have h1 : (∑ i ∈ range N, x (i+1)) = E.Log a := E.Log_series hx hN
    have h4 : (∑ i ∈ range N, y (i+1)) = E.product.L (E.Log a) b := E.product_series hy hN
    have h5 : E.product = P.1 := D.recover
    have h6 : E.Log a = D.Ω a := congrFun D.Log_eq a
    exact ⟨h1.trans h6,by rw [h4,h5,h6]⟩

/-- **Functoriality.** For an additive map between finite groups, preserving the pre-Lie products is the
same as preserving the multiplications of the groups of flows. -/
theorem flow_hom {A A' : Type*} [AddCommGroup A] [Finite A] [AddCommGroup A'] [Finite A'] {p m n n' : ℕ}
    (hp : p.Prime) (h2 : 2 < p) (hm : 1 ≤ m) (h3 : 3*m ≤ p+1) (hA : ∀ x : A, p^n • x = 0)
    (hA' : ∀ x : A', p^n' • x = 0) (P : PreLieRings A p m) (P' : PreLieRings A' p m) (f : A →+ A') :
    (∀ a b, f (P.1.L a b) = P'.1.L (f a) (f b)) ↔ ∀ a b, f ((flowEquiv hp h2 hm h3 hA P).1 a b) =
      (flowEquiv hp h2 hm h3 hA' P').1 (f a) (f b) :=
  let D : Setup P.1 p m n := ⟨⟨⟨hp,hm,two_of_three hp h2 hm h3,hA⟩,P.2⟩,.inl h3⟩
  let D' : Setup P'.1 p m n' := ⟨⟨⟨hp,hm,two_of_three hp h2 hm h3,hA'⟩,P'.2⟩,.inl h3⟩
  hom_iff D D' f

/-- **Groups of small rank.** Let `p > 2`, `|A| = p^n`, `|A[p]| = p^r` and `3r + 1 ≤ p`. Then the group of
flows with the parameter `m = r+1` is a bijection from all left nilpotent pre-Lie ring structures on
`A` onto all left brace structures on `A`. There is no condition on `n`. -/
theorem small_rank {A : Type*} [AddCommGroup A] {p n r : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (hA : Nat.card A = p^n) (hr : Nat.card {x : A // p • x = 0} = p^r) (h3 : 3*r+1 ≤ p) :
    ∃ e : {P : Product A // LeftNil P.L} ≃ {op : A → A → A // IsBrace op},
      ∀ P, Bounds p (r+1) P.1.L ∧
        (∃ W V Ω, Flexible P.1 p (r+1) (val p) (val p) W V ∧ Function.Bijective W ∧
          Function.LeftInverse Ω W ∧ Function.RightInverse Ω W ∧ (e P).1 = law Ω V) ∧
        ∀ W V Ω, Flexible P.1 p (r+1) (val p) (val p) W V →
        Function.RightInverse Ω W → (e P).1 = law Ω V := by
  haveI : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact pow_ne_zero _ hp.ne_zero)
  refine ⟨rankCorrespondence hp h2 hA hr h3,fun P => ⟨bounds_of_nil hp hA hr P.2,?_⟩⟩
  let D : Setup P.1 p (r+1) (n+1) :=
    ⟨⟨rank_base hp h2 hA h3,bounds_of_nil hp hA hr P.2⟩,rank_capacity hp hA hr h3⟩
  refine ⟨⟨D.W,D.V,D.Ω,D.canonical.mpr ⟨rfl,rfl⟩,⟨D.W_inj,fun a => ⟨_,D.Ω_right a⟩⟩,
    D.Ω_left,D.Ω_right,rfl⟩,fun W V Ω hf hΩ => ?_⟩
  obtain ⟨rfl,rfl⟩ := D.canonical.mp hf
  obtain rfl : Ω = D.Ω := funext fun a => D.W_inj ((hΩ a).trans (D.Ω_right a).symm)
  rfl

end
end Flow
