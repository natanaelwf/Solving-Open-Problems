import Flow21123.Orbit
import Flow21123.Terms
/-! # The factorial orbit map on the first additive layer -/
namespace Flow.Defined
noncomputable section
variable {A : Type*} [AddCommGroup A] {P : Product A} {p m n : ℕ}
  (D : Defined P p m n)

lemma map_orbit {A' : Type*} [AddCommGroup A'] {P' : Product A'} (D' : Defined P' p m n)
    {f : A →+ A'} (hf : ∀ a b, f (P.L a b) = P'.L (f a) (f b)) (a : A) :
    f (D.W a) = D'.W (f a) := by
  haveI := D.ne
  have key (x) : spaceMap f (le_refl n) (D.Λ a x) = D'.Λ (f a) (spaceMap f (le_refl n) x) := by
    rw [space_eq x]
    simp only [map_add,map_nsmul,Λ_pt,Λ_vec,spaceMap_pt,spaceMap_vec,hf]
  have e := D.base.plus_intertwine D'.base (D.small a) (D'.small (f a)) key
  have e' : spaceMap f (le_refl n) (D.H a (pt A p n)) =
      D'.H (f a) (spaceMap f (le_refl n) (pt A p n)) := by
    rw [H,H,Base.Exp,Base.Exp,LinearMap.add_apply,LinearMap.add_apply,map_add,e]; rfl
  rw [D.H_pt,spaceMap_pt,D'.H_pt] at e'
  exact congrArg Prod.snd e'

theorem elementary (he : ∀ a : A, p • a = 0) : Function.Bijective D.W := by
  have hm := D.pos
  have ht := D.two
  have kill (w : List A) (x : A) (hw : m ≤ w.length+1) : word P.L w x = 0 := by
    obtain ⟨y,hy⟩ := D.bounds.range (w.take (m-1)) (word P.L (w.drop (m-1)) x)
      (by rw [List.length_take]; omega)
    rw [he,← Module.End.mul_apply,← word_append,List.take_append_drop] at hy
    exact hy.symm
  have st := D.stops_of (fun w x hw => kill w x (by omega))
  have same (a : A) : D.shortH a = D.H a := by
    apply LinearMap.ext
    intro w
    refine D.short_apply (show D.Λ a w = (0,(D.Λ a w).2) from rfl) ?_
    intro j hj
    have h1 := two_val D.toBase (Nat.succ_pos j)
    change 2 * (m * val p (j+1)) ≤ j+1-1 at h1
    refine ⟨m-1,0,by omega,?_,by rw [smul_zero,map_zero]⟩
    have hz := kill (List.replicate (m-1) a) (D.Λ a w).2 (by rw [List.length_replicate]; omega)
    simpa [word] using hz.symm
  have closed (a b : A) : ∃ c, D.H a * D.H b = D.H c := by
    obtain ⟨c,hc⟩ := (D.shortOrbit st).closed a b
    exact ⟨c,by rw [← same,← same,← same]; exact hc⟩
  exact ⟨(D.orbitOf closed).W_inj,D.ontoOf closed⟩

def first : Defined (multiples_ideal P p 1).quotient p m n where
  toBase := ⟨D.prime,D.pos,D.two,fun x => by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (multiples A p 1) x
    rw [← map_nsmul,D.exponent,map_zero]⟩
  bounds := (standard_bounds D.pos D.bounds 1).1

abbrev reduce (A : Type*) [AddCommGroup A] (p : ℕ) := QuotientAddGroup.mk' (multiples A p 1)

lemma first_map (a : A) : reduce A p (D.W a) = D.first.W (reduce A p a) :=
  D.map_orbit D.first (fun _ _ => rfl) a

lemma first_bij : Function.Bijective D.first.W := by
  apply D.first.elementary
  intro x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (multiples A p 1) x
  rw [← map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨a,by simp⟩

lemma same_first {x y : A} : reduce A p x = reduce A p y ↔ ∃ z, p • z = x - y := by
  rw [← sub_eq_zero,← map_sub]
  have h : reduce A p (x-y) = 0 ↔ x-y ∈ multiples A p 1 := QuotientAddGroup.eq_zero_iff _
  rw [h]
  change (∃ z, p^1 • z = x-y) ↔ _
  rw [pow_one]

lemma first_inj {x y : A} (h : ∃ z, p • z = D.W x - D.W y) : ∃ z, p • z = x-y := by
  apply same_first.mp
  apply D.first_bij.1
  rw [← D.first_map,← D.first_map]
  exact same_first.mpr h

lemma first_surj (x : A) : ∃ a z, p • z = D.W a - x := by
  obtain ⟨v,hv⟩ := D.first_bij.2 (reduce A p x)
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (multiples A p 1) v
  exact ⟨a,same_first.mp ((D.first_map a).trans hv)⟩

end
end Flow.Defined
