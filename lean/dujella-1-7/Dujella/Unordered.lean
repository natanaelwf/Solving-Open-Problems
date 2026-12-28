import Dujella.Triples
import FirstProof

/-! The finite-set formulation, with no choice of ordering in the definition. -/
noncomputable section
namespace Dujella

def IsTuple (m : ℕ) (n : ℤ) (s : Finset ℤ) : Prop :=
  s.card = m ∧ (∀ a ∈ s, 0 < a) ∧
    ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ r : ℤ, r^2 = a*b+n

def tuples (m : ℕ) (n : ℤ) (N : ℕ) :=
  {s : Finset ℤ | IsTuple m n s ∧ ∀ a ∈ s, a ≤ (N:ℤ)}

def D (m : ℕ) (n : ℤ) (N : ℕ) : ℕ := (tuples m n N).ncard

open D17 Dn Set
variable {m N : ℕ} {a b c d n : ℤ} {s t : Finset ℤ}

theorem finite_tuples (m : ℕ) (n : ℤ) (N : ℕ) : (tuples m n N).Finite := by
  apply (Finset.finite_toSet (Finset.Icc (1:ℤ) (N:ℤ)).powerset).subset
  intro s h
  exact Finset.mem_powerset.mpr (fun x hx => Finset.mem_Icc.mpr ⟨h.1.2.1 x hx,h.2 x hx⟩)

private theorem pop_min (h : s.card = m+1) :
    ∃ a t, s = insert a t ∧ (t : Finset ℤ).card = m ∧ ∀ x ∈ t, a < x := by
  have hh := Finset.card_pos.mp (by omega : 0 < s.card)
  let a := s.min' hh
  have ha := s.min'_mem hh
  refine ⟨a,s.erase a,(Finset.insert_erase ha).symm,by
    rw [Finset.card_erase_of_mem ha,h]; omega,?_⟩
  intro x hx
  obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
  exact (s.min'_le x hx).lt_of_ne hne.symm

theorem sort_three (h : s.card = 3) :
    ∃ a b c : ℤ, a < b ∧ b < c ∧ s = {a,b,c} := by
  obtain ⟨a,t,rfl,ht,ha⟩ := pop_min (m:=2) h
  obtain ⟨b,u,rfl,hu,hb⟩ := pop_min (m:=1) ht
  obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp hu
  exact ⟨a,b,c,ha _ (by simp),hb _ (by simp),rfl⟩

theorem sort_four (h : s.card = 4) :
    ∃ a b c d : ℤ, a < b ∧ b < c ∧ c < d ∧ s = {a,b,c,d} := by
  obtain ⟨a,t,rfl,ht,ha⟩ := pop_min (m:=3) h
  obtain ⟨b,c,d,hbc,hcd,rfl⟩ := sort_three ht
  exact ⟨a,b,c,d,ha _ (by simp),hbc,hcd,rfl⟩

private theorem match_min (ha : ∀ x ∈ s, a < x) (hb : ∀ x ∈ t, b < x)
    (he : insert a s = insert b t) : a=b ∧ s=t := by
  have h1 := Finset.mem_insert.mp (he ▸ Finset.mem_insert_self a s : a ∈ insert b t)
  have h2 := Finset.mem_insert.mp (he.symm ▸ Finset.mem_insert_self b t : b ∈ insert a s)
  have hab : a=b := by
    rcases h1 with h1|h1
    · exact h1
    rcases h2 with h2|h2
    · exact h2.symm
    exact False.elim (lt_asymm (ha _ h2) (hb _ h1))
  subst b
  have h := congrArg (fun r : Finset ℤ => r.erase a) he
  dsimp only at h
  rw [Finset.erase_insert (fun e => lt_irrefl a (ha _ e)),
    Finset.erase_insert (fun e => lt_irrefl a (hb _ e))] at h
  exact ⟨rfl,h⟩

private theorem eq_three {x y z : ℤ} (hab : a < b) (hbc : b < c) (hxy : x < y)
    (hyz : y < z) (he : ({a,b,c} : Finset ℤ) = {x,y,z}) : a=x ∧ b=y ∧ c=z := by
  obtain ⟨rfl,hh⟩ := match_min (by simp [hab,hab.trans hbc]) (by simp [hxy,hxy.trans hyz]) he
  obtain ⟨rfl,hh'⟩ := match_min (by simp [hbc]) (by simp [hyz]) hh
  exact ⟨rfl,rfl,Finset.singleton_inj.mp hh'⟩

private theorem prepend (ht : IsTuple m n t) (ha : 0 < a) (hl : ∀ b ∈ t, a < b)
    (hs : ∀ b ∈ t, Sq (a*b+n)) : IsTuple (m+1) n (insert a t) := by
  refine ⟨by rw [Finset.card_insert_of_not_mem (fun he => lt_irrefl a (hl _ he)),ht.1],
    ?_,?_⟩
  · simpa using And.intro ha ht.2.1
  · intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl|hx' <;> rcases Finset.mem_insert.mp hy with rfl|hy'
    · exact False.elim (hne rfl)
    · exact hs y hy'
    · rw [mul_comm x]; exact hs x hx'
    · exact ht.2.2 _ hx' _ hy' hne

def asThree (p : Three) : Finset ℤ := {p.1,p.2.1,p.2.2}
def asFour (q : Quad) : Finset ℤ := {q.a,q.b,q.c,q.d}

theorem triple_tuple (h : Triple n a b c) : IsTuple 3 n {a,b,c} := by
  have hab := h.ab
  have hbc := h.bc
  have ht : IsTuple 1 n {c} := by simp [IsTuple,h.cpos]
  have hu := prepend ht h.bpos (by simp [hbc]) (by simp [h.sbc])
  exact prepend hu h.pos (by simp [hab,hab.trans hbc]) (by simp [h.sab,h.sac])

theorem quad_tuple {q : Quad} (h : Valid n q) : IsTuple 4 n (asFour q) := by
  have ht : Triple n q.b q.c q.d := ⟨h.pos.trans h.ab,h.bc,h.cd,h.sbc,h.sbd,h.scd⟩
  exact prepend (triple_tuple ht) h.pos
    (by simp [h.ab,h.ab.trans h.bc,(h.ab.trans h.bc).trans h.cd])
    (by simpa using And.intro h.sab (And.intro h.sac h.sad))

theorem realize_three (h : IsTuple 3 n s) :
    ∃ p : Three, Triple n p.1 p.2.1 p.2.2 ∧ asThree p = s := by
  obtain ⟨a,b,c,hab,hbc,rfl⟩ := sort_three h.1
  exact ⟨(a,b,c),⟨h.2.1 a (by simp),hab,hbc,
    h.2.2 a (by simp) b (by simp) hab.ne,
    h.2.2 a (by simp) c (by simp) (hab.trans hbc).ne,
    h.2.2 b (by simp) c (by simp) hbc.ne⟩,rfl⟩

theorem realize_four (h : IsTuple 4 n s) :
    ∃ q : Quad, Valid n q ∧ asFour q = s := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,rfl⟩ := sort_four h.1
  exact ⟨⟨a,b,c,d⟩,⟨h.2.1 a (by simp),hab,hbc,hcd,
    h.2.2 a (by simp) b (by simp) hab.ne,
    h.2.2 a (by simp) c (by simp) (hab.trans hbc).ne,
    h.2.2 a (by simp) d (by simp) ((hab.trans hbc).trans hcd).ne,
    h.2.2 b (by simp) c (by simp) hbc.ne,
    h.2.2 b (by simp) d (by simp) (hbc.trans hcd).ne,
    h.2.2 c (by simp) d (by simp) hcd.ne⟩,rfl⟩

theorem D_three (n : ℤ) (N : ℕ) : D 3 n N = D3 n N := by
  symm
  refine Set.ncard_congr (s:=window3 n N) (t:=tuples 3 n N) (fun p _ => asThree p) ?_ ?_ ?_
  · rintro p ⟨h,hl⟩
    exact ⟨triple_tuple h,by
      simp [asThree,hl,h.bc.le.trans hl,h.ab.le.trans (h.bc.le.trans hl)]⟩
  · rintro p q ⟨h,_⟩ ⟨h',_⟩ he
    obtain ⟨h1,h2,h3⟩ := eq_three h.ab h.bc h'.ab h'.bc he
    exact Prod.ext h1 (Prod.ext h2 h3)
  · rintro s ⟨h,hl⟩
    obtain ⟨p,hp,rfl⟩ := realize_three h
    exact ⟨p,⟨hp,hl _ (by simp [asThree])⟩,rfl⟩

theorem D_four (n : ℤ) (N : ℕ) : D 4 n N = Dn.count n N := by
  symm
  refine Set.ncard_congr (s:=window n N) (t:=tuples 4 n N) (fun p _ => asFour p) ?_ ?_ ?_
  · rintro q ⟨h,hl⟩
    have hc := h.cd.le.trans hl
    have hb := h.bc.le.trans hc
    exact ⟨quad_tuple h,by simp [asFour,hl,hc,hb,h.ab.le.trans hb]⟩
  · rintro ⟨a,b,c,d⟩ ⟨x,y,z,w⟩ ⟨h,_⟩ ⟨h',_⟩ he
    obtain ⟨h1,h2⟩ := match_min
      (by simp [h.ab,h.ab.trans h.bc,(h.ab.trans h.bc).trans h.cd])
      (by simp [h'.ab,h'.ab.trans h'.bc,(h'.ab.trans h'.bc).trans h'.cd])
      (show ({a,b,c,d}:Finset ℤ) = {x,y,z,w} from he)
    exact (Quad.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨h1,eq_three h.bc h.cd h'.bc h'.cd h2⟩
  · rintro s ⟨h,hl⟩
    obtain ⟨p,hp,rfl⟩ := realize_four h
    exact ⟨p,⟨hp,hl _ (by simp [asFour])⟩,rfl⟩
end Dujella
