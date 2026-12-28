import Dujella.Windows

noncomputable section
namespace D17
open Set Filter Topology Real
abbrev Parameter := ℕ × Word
def params (f : Cost) (P : ℕ → Mask) (x : ℝ) :=
  {z : Parameter | (z.1,vec z.2) ∈ hyper f P x}
def words (f : Cost) (x : ℝ) := {w | f (vec w) ≤ x}

variable {f : Cost} {P : ℕ → Mask} {x : ℝ} {q k : ℕ}

theorem param_inj : Function.Injective (fun z : Parameter => (z.1,vec z.2)) :=
  fun _ _ h => Prod.ext (Prod.mk.inj h).1 (vec_inj (Prod.mk.inj h).2)

theorem param_fin (h : Shape f) (P : ℕ → Mask) (x : ℝ) :
    (params f P x).Finite :=
  fin_inj (h.hyper_fin P x) _ (fun _ hz => hz) param_inj.injOn

theorem param_size (f : Cost) (P : ℕ → Mask) (x : ℝ) :
    size (params f P x) = size (hyper f P x) := by
  refine size_bij (fun z : Parameter => (z.1,vec z.2)) (fun _ hz => hz) param_inj.injOn ?_
  rintro ⟨t,p⟩ hp
  have hh : Prim p := ⟨hp.2.1,hp.2.2.1.2⟩
  obtain ⟨w,rfl⟩ := vec_surj p hh
  exact ⟨(t,w),hp,rfl⟩

theorem words_map (f : Cost) (x : ℝ) : MapsTo vec (words f x) (grid f full x) :=
  fun w hw => ⟨(primitive w).1,trivial,hw⟩

theorem words_fin (h : Shape f) (x : ℝ) : (words f x).Finite :=
  fin_inj (h.fin x) vec (fun _ hw => words_map f x hw) (fun _ _ _ _ he => vec_inj he)

theorem words_le (h : Shape f) (x : ℝ) : size (words f x) ≤ count f full x :=
  size_inj (h.fin x) vec (fun _ hw => words_map f x hw) (fun _ _ _ _ he => vec_inj he)

def generate (k : ℕ) (z : Parameter) : Node := (Node.source k z.1).walk z.2

theorem gen_uniq (hk : 0 < k) {z y : Parameter} (hz : 0 < z.1) (hy : 0 < y.1)
    (he : generate k z = generate k y) : z = y := by
  obtain ⟨hh,hw⟩ := Node.unique_origin
    (Node.source_root (k:=(k:ℤ)) (t:=(z.1:ℤ)) (by positivity) (by positivity))
    (Node.source_root (k:=(k:ℤ)) (t:=(y.1:ℤ)) (by positivity) (by positivity))
    (w:=z.2) (v:=y.2) he
  exact Prod.ext (Int.ofNat_inj.mp (congrArg Node.a hh)) hw

theorem gen_disjoint (hk : 0 < k) {z y : Parameter} (hz : 0 < z.1) (hy : 0 < y.1)
    (he : generate k z = (generate k y).flip) : False := by
  unfold generate at he
  rw [Node.flip_walk] at he
  obtain ⟨hh,_⟩ := Node.unique_origin
    (Node.source_root (k:=(k:ℤ)) (t:=(z.1:ℤ)) (by positivity) (by positivity))
    (Node.source_root (k:=(k:ℤ)) (t:=(y.1:ℤ)) (by positivity) (by positivity)).flip_root he
  simp only [Node.source,Node.flip,Node.mk.injEq] at hh
  omega

def both (k : ℕ) (B : Set Parameter) :=
  generate k '' B ∪ Node.flip '' (generate k '' B)

theorem both_size (hk : 0 < k) {B : Set Parameter} (hf : B.Finite)
    (hb : ∀ z ∈ B, 0 < z.1) : size (both k B) = 2*size B := by
  have hi : InjOn (generate k) B := fun _ hz _ hy => gen_uniq hk (hb _ hz) (hb _ hy)
  have hd : Disjoint (generate k '' B) (Node.flip '' (generate k '' B)) := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨_,⟨y,hy,rfl⟩,he⟩
    exact gen_disjoint hk (hb z hz) (hb y hy) he.symm
  rw [both,size_union (hf.image _) ((hf.image _).image _) hd,
    size_image _ Node.flip_inj.injOn,size_image _ hi,two_mul]

/-- Hypotheses verified below for each of the two height functions. -/
structure Forest (k : ℕ) (f : Cost) (P : ℕ → Mask) (A : ℝ → Set Node) : Prop where
  hk : 0 < k
  shape : Shape f
  time : PeriodicMasks (k^2) P
  masks : ∀ t, Period (k^2) (P t)
  finite : ∀ x, (A x).Finite
  good : ∀ {p x}, p ∈ A x → p.good ((k:ℤ)^2)
  symm : ∀ x, symmSet (A x)
  small : ∀ {x}, 0 ≤ x → ∀ {p : Node} {w : Word}, p.root ((k:ℤ)^2) →
    p.walk w ∈ A x → f (vec w) ≤ x
  upper : ∀ {x}, 0 ≤ x → ∀ {z : Parameter}, 0 < z.1 →
    generate k z ∈ A x → z ∈ params f P x
  lower : ∀ {x}, 0 ≤ x → ∀ {z : Parameter}, 0 < z.1 →
    P z.1 (vec z.2) → ((z.1:ℝ)+2*k)*f (vec z.2) ≤ x → generate k z ∈ A x

namespace Forest
variable {A : ℝ → Set Node} (H : Forest k f P A)
include H

theorem high (hx : 0 ≤ x) : size (A x) ≤ 2*size (hyper f P x) +
    size (Node.core ((k:ℤ)^2)) * count f full x := by
  let B := params f P x
  let W := Node.core ((k:ℤ)^2) ×ˢ words f x
  let F (z : Node × Word) := z.1.walk z.2
  have hb : B.Finite := param_fin H.shape P x
  have hf : (both k B).Finite := (hb.image _).union ((hb.image _).image _)
  have hw : W.Finite := (Node.core_finite _).prod (words_fin H.shape x)
  have hsub : A x ⊆ both k B ∪ F '' W := by
    intro p hp
    obtain ⟨r,hr,w,rfl⟩ := Node.origin _ (H.good hp)
    rcases Node.root_cases (by exact_mod_cast H.hk) hr with hc|⟨t,ht,he|he⟩
    · exact Or.inr ⟨(r,w),⟨hc,H.small hx hr hp⟩,rfl⟩
    · subst r
      exact Or.inl (Or.inl ⟨(t,w),H.upper hx ht hp,rfl⟩)
    · subst r
      have he : generate k (t,w.map Bool.not) = (((Node.source k t).flip).walk w).flip := by
        rw [Node.flip_walk,Node.flip_flip]
        rfl
      have hh : (t,w.map Bool.not) ∈ B := H.upper hx ht (he.symm ▸ H.symm x _ hp)
      exact Or.inl (Or.inr ⟨_,⟨_,hh,rfl⟩,by rw [he,Node.flip_flip]⟩)
  apply (size_le (hf.union (hw.image F)) hsub).trans
  apply (size_union_le _ _).trans
  have h1 : size (both k B) = 2*size (hyper f P x) :=
    (both_size H.hk hb (fun _ h => h.1)).trans (by rw [← param_size])
  rw [h1]
  apply add_le_add (le_refl _)
  have h2 : size (F '' W) ≤ size W := Nat.cast_le.mpr (Set.ncard_image_le hw)
  apply h2.trans
  unfold W
  rw [size_prod]
  exact mul_le_mul_of_nonneg_left (words_le H.shape x) (size_nn _)

theorem low (hx : 0 ≤ x) :
    2*size (hyper f P x) - 2*((2*k^2:ℕ):ℝ)*count f full x ≤ size (A x) := by
  let L := 2*k^2
  let B := params f P x
  let J := {z ∈ B | L < z.1}
  let shift (z : Parameter) : Parameter := (z.1-L,z.2)
  have hf : B.Finite := param_fin H.shape P x
  have hj : J.Finite := hf.subset fun _ h => h.1
  have hi : InjOn shift J := by
    intro u hu v hv he
    have := hu.2
    have := hv.2
    simp only [shift,Prod.mk.injEq] at he
    exact Prod.ext (by omega) he.2
  have hsub : generate k '' (shift '' J) ⊆ A x := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    have hL := hz.2
    have h1 : 0 < (shift z).1 := Nat.sub_pos_of_lt hL
    have h2 : P (z.1-L) = P z.1 := by
      apply H.time
      have hh : Nat.ModEq (k^2) (z.1-L) (z.1-L+2*k^2) := by
        unfold Nat.ModEq; rw [Nat.add_mul_mod_self_right]
      rwa [show z.1-L+2*k^2=z.1 from Nat.sub_add_cancel hL.le] at hh
    apply H.lower hx h1
    · dsimp only [shift]
      rw [h2]
      exact hz.1.2.2.1.1
    · have he : (shift z).1+2*k ≤ z.1 := by
        have hk : k ≤ k^2 := by nlinarith [H.hk]
        dsimp [shift,L] at *
        omega
      have he' : ((shift z).1:ℝ)+2*k ≤ z.1 := by exact_mod_cast he
      exact (mul_le_mul_of_nonneg_right he'
        (zero_le_one.trans (H.shape.one (primitive z.2).1))).trans hz.1.2.2.2
  have hboth : both k (shift '' J) ⊆ A x := by
    rintro _ (hm|⟨p,hp,rfl⟩)
    · exact hsub hm
    · exact H.symm x p (hsub hp)
  have hl := size_le (H.finite x) hboth
  have hpos : ∀ z ∈ shift '' J, 0 < z.1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact Nat.sub_pos_of_lt hz.2
  rw [both_size H.hk (hj.image _) hpos,size_image shift hi] at hl
  have hsmall : size {z ∈ B | ¬ L < z.1} ≤ (L:ℝ)*count f full x := by
    have hsub' : {z ∈ B | ¬ L < z.1} ⊆ Icc 1 L ×ˢ words f x := by
      rintro z ⟨hz,he⟩
      exact ⟨⟨hz.1,le_of_not_gt he⟩,(H.shape.hyper_sub hz).2.2.2⟩
    refine (size_le ((finite_Icc _ _).prod (words_fin H.shape x)) hsub').trans ?_
    rw [size_prod,size_Icc]
    exact mul_le_mul_of_nonneg_left (words_le H.shape x) (Nat.cast_nonneg _)
  have hs := size_split hf (fun z => L < z.1)
  change size B = size J + _ at hs
  rw [← param_size f P x]
  change 2 * size B - 2*(L:ℝ)*count f full x ≤ _
  linarith only [hl,hs,hsmall]
end Forest
end D17
