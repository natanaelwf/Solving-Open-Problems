import Flow21123.Basic

/-!
# The affine representation

A family `L : A → End A` acts on `Space A p n = ℤ/pⁿ ⊕ A` by the operators
`(c,x) ↦ (0, c a + L a x)`. Under `Bounds p m L` they form a small set.
-/

namespace Flow
noncomputable section
open Finset
variable {A : Type*} [AddCommGroup A] {p m n : ℕ}

abbrev Space (A : Type*) (p n : ℕ) := ZMod (p^n) × A
/-- The base point. -/
def pt (A : Type*) [AddCommGroup A] (p n : ℕ) : Space A p n := (1,0)

section
variable (hk : ∀ x : A, p^n • x = 0)

/-- The affine operator with translation part `a` and linear part `T`. -/
def aff (hk : ∀ x : A, p^n • x = 0) (a : A) (T : Module.End ℤ A) : EndZ (Space A p n) :=
  letI := AddCommGroup.zmodModule hk
  let f : Space A p n →+ Space A p n := {
    toFun := fun x => (0, x.1 • a + T x.2)
    map_zero' := by simp
    map_add' := fun x y => by simp [add_smul]; abel }
  f.toIntLinearMap

@[simp] lemma aff_vec (a : A) (T : Module.End ℤ A) (x : A) : aff hk a T (0,x) = (0,T x) := by
  letI := AddCommGroup.zmodModule hk
  change ((0:ZMod (p^n)), (0:ZMod (p^n)) • a + T x) = _
  simp
@[simp] lemma aff_pt (a : A) (T : Module.End ℤ A) : aff hk a T (pt A p n) = (0,a) := by
  letI := AddCommGroup.zmodModule hk
  change ((0:ZMod (p^n)), (1:ZMod (p^n)) • a + T 0) = _
  simp

lemma space_eq [NeZero (p^n)] (x : Space A p n) : x = x.1.val • pt A p n + (0,x.2) := by
  ext
  · simp [pt,nsmul_eq_mul]
  · simp [pt]

/-- An endomorphism of the space is determined by its values at the base point and on `A`. -/
lemma space_ext [NeZero (p^n)] {U V : EndZ (Space A p n)} (h : U (pt A p n) = V (pt A p n))
    (h' : ∀ x : A, U (0,x) = V (0,x)) : U = V := by
  apply LinearMap.ext
  intro x
  rw [space_eq x,map_add,map_add,map_nsmul,map_nsmul,h,h']

lemma space_exp (z : Space A p n) (hk : ∀ x : A, p^n • x = 0) : p^n • z = 0 :=
  Prod.ext (by change p^n • z.1 = 0; rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]) (hk _)

lemma Base.space (N : Base A p m n) : Base (Space A p n) p m n where
  prime := N.prime
  pos := N.pos
  two := N.two
  exponent z := space_exp z N.exponent

variable {L : A → Module.End ℤ A}

lemma prod_vec (w : List A) (x : A) :
    ((w.map fun a => aff hk a (L a)).prod) (0,x) = (0,word L w x) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons,List.prod_cons,Module.End.mul_apply,ih,aff_vec]; simp

/-- The affine operators of a family with `Bounds` form a small set. -/
theorem affine_small (hp : 0 < p) (hm : 1 ≤ m) (h : Bounds p m L) :
    SmallSet p m (Set.range fun a => aff hk a (L a)) := by
  haveI : NeZero (p^n) := ⟨(pow_pos hp n).ne'⟩
  rw [bounds_iff hm] at h
  have lift (l : List (EndZ (Space A p n))) (hl : ∀ U ∈ l, U ∈ Set.range fun a => aff hk a (L a)) :
      ∃ w : List A, w.map (fun a => aff hk a (L a)) = l := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons U l ih =>
      obtain ⟨w,hw⟩ := ih fun V hV => hl V (List.mem_cons_of_mem _ hV)
      obtain ⟨a,ha⟩ := hl U List.mem_cons_self
      exact ⟨a::w,by rw [List.map_cons,hw,← ha]⟩
  have himg (w : List A) (hw : w.length = m) (x : Space A p n) :
      ∃ y, p • y = ((w.map fun a => aff hk a (L a)).prod) x := by
    obtain ⟨v,b,rfl⟩ : ∃ v b, w = v ++ [b] :=
      ⟨w.dropLast,w.getLast (by rintro rfl; simp at hw; omega),(List.dropLast_append_getLast _).symm⟩
    have e : aff hk b (L b) x = (0,(aff hk b (L b) x).2) := rfl
    obtain ⟨y,hy⟩ := h.1 v ((aff hk b (L b) x).2) (by simpa using hw)
    refine ⟨(0,y),?_⟩
    rw [List.map_append,List.prod_append,Module.End.mul_apply]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [e,prod_vec,← hy]
    exact Prod.ext (by change p • (0:ZMod (p^n)) = 0; simp) rfl
  constructor
  · intro l hl hlen x
    obtain ⟨w,rfl⟩ := lift l hl
    exact himg w (by simpa using hlen) x
  · intro l hl hlen x hx
    obtain ⟨w,rfl⟩ := lift l hl
    have hw : w.length = m := by simpa using hlen
    obtain ⟨z,hz⟩ := himg w hw (pt A p n)
    rw [space_eq x,map_add,map_nsmul,prod_vec,h.2 w x.2 hw (congrArg Prod.snd hx),← hz,smul_comm]
    have h1 : p * x.1.val ≡ 0 [MOD p^n] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_zero,← nsmul_eq_mul]
      exact congrArg Prod.fst hx
    obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero h1
    rw [← mul_smul,hb,mul_comm,mul_smul,space_exp z hk,smul_zero]
    exact add_zero (0 : Space A p n)

/-- One operator can be saved on the p-torsion. Alternatively a
uniform length bound may force every divided bracket to vanish. -/
def Capacity (A : Type*) [AddCommGroup A] (p m n : ℕ) : Prop :=
  3*m ≤ p+1 ∨ (2 ≤ m ∧ 0 < n ∧ (∀ x : A, p^(n-1) • x = 0) ∧
    (∀ L : A → EndZ A, Bounds p m L → ∀ w : List A, w.length+1 = m →
      ∀ x, p • x = 0 → word L w x = 0) ∧
    (3*m ≤ p+2 ∨ ∀ L : A → EndZ A, Bounds p m L → ∀ w : List A, p ≤ w.length + m →
      ∀ x, word L w x = 0))

lemma Capacity.raise {k : ℕ} (c : Capacity A p m n) (le : n ≤ k) : Capacity A p m k := by
  rcases c with h|⟨t,hn,he,hL,hf⟩
  · exact .inl h
  refine .inr ⟨t,by omega,fun x => ?_,hL,hf⟩
  obtain ⟨b,hb⟩ := pow_dvd_pow p (show n-1 ≤ k-1 by omega)
  rw [hb,mul_comm,mul_smul,he,smul_zero]

lemma Capacity.affine (c : Capacity A p m n) (hp : 0 < p) (ht : 2*m ≤ p-1) (h : Bounds p m L) :
    Base.Allows p m (Set.range fun a => aff hk a (L a)) := by
  rcases c with h1|⟨t,hn,he,hL,hf⟩
  · exact .inl h1
  haveI : NeZero (p^n) := ⟨(pow_pos hp n).ne'⟩
  have lift (l : List (EndZ (Space A p n))) (hl : ∀ U ∈ l, U ∈ Set.range fun a => aff hk a (L a)) :
      ∃ w : List A, w.map (fun a => aff hk a (L a)) = l := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons U l ih =>
      obtain ⟨w,hw⟩ := ih fun V hV => hl V (List.mem_cons_of_mem _ hV)
      obtain ⟨a,ha⟩ := hl U List.mem_cons_self
      exact ⟨a::w,by rw [List.map_cons,hw,← ha]⟩
  refine .inr ⟨t,fun l hl hlen x hx => ?_,?_⟩
  swap
  ·
    rcases hf with h3|h3
    · exact .inl h3
    right
    intro l hl hlen x
    obtain ⟨w,rfl⟩ := lift l hl
    rw [List.length_map] at hlen
    obtain ⟨v,b,rfl⟩ : ∃ v b, w = v ++ [b] :=
      ⟨w.dropLast,w.getLast (by rintro rfl; simp at hlen; omega),(List.dropLast_append_getLast _).symm⟩
    rw [List.length_append,List.length_singleton] at hlen
    rw [List.map_append,List.prod_append,Module.End.mul_apply]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    have e : aff hk b (L b) x = (0,(aff hk b (L b) x).2) := rfl
    rw [e,prod_vec,h3 _ h v (by omega)]
    rfl
  obtain ⟨w,rfl⟩ := lift l hl
  rw [List.length_map] at hlen
  have hmod : p * x.1.val ≡ 0 [MOD p^n] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_zero,← nsmul_eq_mul]
    exact congrArg Prod.fst hx
  have hd := Nat.dvd_of_mod_eq_zero hmod
  have hd : p*p^(n-1) ∣ p*x.1.val := by rw [← pow_succ',Nat.sub_add_cancel hn]; exact hd
  obtain ⟨b,hb⟩ := (Nat.dvd_of_mul_dvd_mul_left hp hd)
  rw [space_eq x,map_add,map_nsmul,prod_vec,hL _ h w hlen x.2 (congrArg Prod.snd hx),
    hb,mul_comm,mul_smul]
  cases w with
  | nil => simp at hlen; omega
  | cons a w =>
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply]
    exact Prod.ext (by simp [aff]) (by simp [he])

/-- Conversely the bounds can be read off from a small family. -/
theorem bounds_of_small (hm : 1 ≤ m)
    (h : SmallSet p m (Set.range fun a => aff (p:=p) (n:=n) hk a (L a))) : Bounds p m L := by
  have mem (w : List A) : ∀ U ∈ w.map (fun a => aff (p:=p) (n:=n) hk a (L a)),
      U ∈ Set.range fun a => aff (p:=p) (n:=n) hk a (L a) := by
    intro U hU
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hU
    exact ⟨a,rfl⟩
  rw [bounds_iff hm]
  constructor
  · intro w x hw
    obtain ⟨y,hy⟩ := h.image ((w++[x]).map fun a => aff hk a (L a)) (mem _) (by simpa using hw)
      (pt A p n)
    rw [List.map_append,List.prod_append,Module.End.mul_apply] at hy
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,aff_pt,prod_vec] at hy
    exact ⟨y.2,congrArg Prod.snd hy⟩
  · intro w x hw hx
    have := h.kill (w.map fun a => aff hk a (L a)) (mem _) (by simpa using hw) (0,x)
      (Prod.ext (by simp) hx)
    rw [prod_vec] at this
    exact congrArg Prod.snd this
end

end
end Flow
