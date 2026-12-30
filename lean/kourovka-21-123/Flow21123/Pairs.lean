import Flow21123.FirstLayer
/-! # Pre-Lie rings of congruent pairs -/
namespace Flow
noncomputable section
variable {A : Type*} [AddCommGroup A] {P : Product A} {p m n : ℕ}

def pairs (A : Type*) [AddCommGroup A] (u : ℕ) : AddSubgroup (A × A) where
  carrier := {v | ∃ t, u • t = v.2 - v.1}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨s+t,by rw [smul_add,hs,ht,Prod.fst_add,Prod.snd_add]; abel⟩
  neg_mem' := by
    rintro ⟨a,b⟩ ⟨s,hs⟩
    exact ⟨-s,by rw [smul_neg,hs,Prod.fst_neg,Prod.snd_neg]; abel⟩

namespace Pairs
variable {u : ℕ}
abbrev Left (A : Type*) [AddCommGroup A] (u : ℕ) : pairs A u →+ A :=
  (AddMonoidHom.fst _ _).comp (pairs A u).subtype
abbrev Right (A : Type*) [AddCommGroup A] (u : ℕ) : pairs A u →+ A :=
  (AddMonoidHom.snd _ _).comp (pairs A u).subtype

lemma eq {a b : pairs A u} (hl : Left A u a = Left A u b) (hr : Right A u a = Right A u b) : a = b :=
  Subtype.ext (Prod.ext hl hr)

def diag (u : ℕ) (x : A) : pairs A u := ⟨(x,x),0,by simp⟩

def times (P : Product A) (x y : pairs A u) : pairs A u :=
  ⟨(P.L x.val.1 y.val.1,P.L x.val.2 y.val.2),by
    obtain ⟨c,hc⟩ := show ∃ c, u • c = x.val.2 - x.val.1 from x.property
    obtain ⟨d,hd⟩ := show ∃ d, u • d = y.val.2 - y.val.1 from y.property
    refine ⟨P.L c y.val.2 + P.L x.val.1 d,?_⟩
    rw [smul_add,← LinearMap.smul_apply,← map_nsmul P.L,hc,← map_nsmul,hd,map_sub,
      LinearMap.sub_apply,map_sub]
    dsimp; abel⟩

def product (P : Product A) (u : ℕ) : Product (pairs A u) :=
  ofProduct (times P)
  (fun a b x => eq
    (show P.L (a.val.1+b.val.1) x.val.1 = _ by rw [map_add]; rfl)
    (show P.L (a.val.2+b.val.2) x.val.2 = _ by rw [map_add]; rfl))
  (fun a b x => eq (map_add (P.L a.val.1) b.val.1 x.val.1) (map_add (P.L a.val.2) b.val.2 x.val.2))
  (fun a b x => eq (P.leftSymmetric a.val.1 b.val.1 x.val.1)
    (P.leftSymmetric a.val.2 b.val.2 x.val.2))

lemma map_word (P : Product A) (f : pairs A u →+ A)
    (hf : ∀ x y, f ((product P u).L x y) = P.L (f x) (f y)) (w : List (pairs A u)) (a : pairs A u) :
    f (word (product P u).L w a) = word P.L (w.map f) (f a) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,word_cons,word_cons,Module.End.mul_apply,Module.End.mul_apply,hf,ih]

/-- Telescope a product down one letter at a time. The divided difference
is a sum of words of exactly the same length. -/
lemma change_word (P : Product A) (w : List (pairs A u)) (a : pairs A u)
    (F : EndZ A) (h : ∀ (v : List A) y, v.length = w.length → ∃ b, p • b = F (word P.L v y)) :
    ∃ c, u • p • c =
      F (word P.L (w.map (Right A u)) (Right A u a)) -
      F (word P.L (w.map (Left A u)) (Left A u a)) := by
  induction w generalizing F with
  | nil =>
    obtain ⟨t,ht⟩ := show ∃ t, u • t = Right A u a - Left A u a from a.property
    obtain ⟨b,hb⟩ := h [] t rfl
    exact ⟨b,by rw [hb]; simp only [List.map_nil,word_nil,Module.End.one_apply,← map_nsmul,ht,map_sub]⟩
  | cons z w ih =>
    obtain ⟨t,ht⟩ := show ∃ t, u • t = Right A u z - Left A u z from z.property
    obtain ⟨b,hb⟩ := h (t :: w.map (Right A u)) (Right A u a) (by simp)
    obtain ⟨c,hc⟩ := ih (F * P.L (Left A u z)) (fun v y hv => by
      simpa only [word_cons,Module.End.mul_apply] using h (Left A u z :: v) y (by simp [hv]))
    refine ⟨b+c,?_⟩
    rw [smul_add,smul_add,hb,hc,← map_nsmul F]
    simp only [word_cons,Module.End.mul_apply,List.map_cons]
    rw [← LinearMap.smul_apply,← map_nsmul P.L,ht,map_sub,LinearMap.sub_apply,map_sub]
    abel

lemma bounds (hm : 1 ≤ m) (hb : Bounds p m P.L) (u : ℕ) : Bounds p m (product P u).L := by
  have l := map_word P (Left A u) (fun _ _ => rfl)
  have r := map_word P (Right A u) (fun _ _ => rfl)
  rw [bounds_iff hm]
  constructor
  · intro w a hw
    obtain ⟨c,hc⟩ := change_word (p:=p) P w a 1 (fun v y hv => hb.range v y (by omega))
    obtain ⟨b,hb'⟩ := hb.range (w.map (Left A u)) (Left A u a) (by simpa using hw)
    let y : pairs A u := ⟨(b,b+u • c),c,by simp⟩
    refine ⟨y,eq ?_ ?_⟩
    · rw [l,map_nsmul]; exact hb'
    · rw [r,map_nsmul]
      change p • (b+u • c) = _
      rw [smul_add,smul_comm p u,hb',hc,Module.End.one_apply,Module.End.one_apply]
      abel
  · intro w a hw ha
    have ht := ((bounds_iff hm).mp hb).2
    have kill (f : pairs A u →+ A) (hf : ∀ x y, f ((product P u).L x y) = P.L (f x) (f y)) :
        f (word (product P u).L w a) = f 0 := by
      rw [map_word P f hf,map_zero]
      exact ht _ _ (by simpa using hw) (by rw [← map_nsmul,ha,map_zero])
    exact eq (kill _ fun _ _ => rfl) (kill _ fun _ _ => rfl)

def defined (D : Defined P p m n) (u : ℕ) : Defined (product P u) p m n where
  toBase := ⟨D.prime,D.pos,D.two,fun x => eq
    (by rw [map_nsmul,D.exponent,map_zero]) (by rw [map_nsmul,D.exponent,map_zero])⟩
  bounds := bounds D.pos D.bounds u

end Pairs
end
end Flow
