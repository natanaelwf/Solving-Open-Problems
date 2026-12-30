import Flow21123.PowerDiff
import Flow21123.Isometry

/-! # The brace of pairs congruent modulo a power of p -/
namespace Flow.LogInput
noncomputable section
open Pairs
variable {A : Type*} [AddCommGroup A] {p m n s : ℕ} {op : A → A → A}
  {B : IsBrace op} (D : LogInput B p m n)

include D in
lemma compatible {a b x y : A} (ha : ∃ t, p^s • t = b - a) (hx : ∃ t, p^s • t = y - x) :
    ∃ t, p^s • t = op b y - op a x := by
  obtain ⟨U,_,hU⟩ := D.delta ha
  obtain ⟨t,ht⟩ := ha
  obtain ⟨v,hv⟩ := hx
  have h := congrArg Prod.snd (LinearMap.congr_fun hU (0,x))
  rw [LinearMap.sub_apply,LinearMap.smul_apply,T_vec,T_vec,Prod.snd_sub,Prod.smul_snd] at h
  refine ⟨t+v+B.star b v+(U (0,x)).2,?_⟩
  rw [smul_add,smul_add,smul_add,ht,← map_nsmul,hv,map_sub,← h,B.op_eq b y,B.op_eq a x]
  abel

def pairedOp (D : LogInput B p m n) (s : ℕ) (x y : pairs A (p^s)) : pairs A (p^s) :=
  ⟨(op x.val.1 y.val.1,op x.val.2 y.val.2),D.compatible x.property y.property⟩

theorem pairedBrace (D : LogInput B p m n) (s : ℕ) : IsBrace (D.pairedOp s) where
  assoc x y z := Pairs.eq (B.assoc x.val.1 y.val.1 z.val.1) (B.assoc x.val.2 y.val.2 z.val.2)
  idL x := Pairs.eq (B.idL x.val.1) (B.idL x.val.2)
  idR x := Pairs.eq (B.idR x.val.1) (B.idR x.val.2)
  inverse x := by
    haveI := D.finite
    have h (x : pairs A (p^s)) : Function.Injective (D.pairedOp s x) := fun _ _ e =>
      Pairs.eq (B.cancel x.val.1 (congrArg (Left A (p^s)) e))
        (B.cancel x.val.2 (congrArg (Right A (p^s)) e))
    obtain ⟨y,hy⟩ := Finite.injective_iff_surjective.mp (h x) 0
    refine ⟨y,hy,h x ?_⟩
    have ha := Pairs.eq (a:=D.pairedOp s (D.pairedOp s x y) x) (b:=D.pairedOp s x (D.pairedOp s y x))
      (B.assoc x.val.1 y.val.1 x.val.1) (B.assoc x.val.2 y.val.2 x.val.2)
    rw [← ha,hy]
    exact Pairs.eq ((B.idL x.val.1).trans (B.idR x.val.1).symm)
      ((B.idL x.val.2).trans (B.idR x.val.2).symm)
  brace x y z := Pairs.eq (B.brace x.val.1 y.val.1 z.val.1) (B.brace x.val.2 y.val.2 z.val.2)

def affWord (D : LogInput B p m n) (w : List A) (x : A) :=
  (w.map D.T).prod * D.T x

lemma affWord_pt (w : List A) (x : A) :
    D.affWord w x (pt A p n) = (0,word B.star w x) := by
  unfold affWord
  induction w with
  | nil => rw [List.map_nil,List.prod_nil,word_nil,one_mul,D.T_pt]; rfl
  | cons a w ih => rw [List.map_cons,List.prod_cons,word_cons,mul_assoc,Module.End.mul_apply,ih,D.T_vec,Module.End.mul_apply]

lemma layer_word (w : List A) (x : A) : D.layer (w.length+1) (D.affWord w x) := by
  unfold affWord
  induction w with
  | nil => rw [List.map_nil,List.prod_nil,one_mul]; exact D.T_layer x
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,mul_assoc,List.length_cons,Nat.add_comm (w.length+1) 1]
    exact D.product_layer (D.T_layer _) ih

/-- An affine word of length l on two congruent tuples differs by p^s
times an operator in the same layer l. -/
lemma delta_word (w : List (pairs A (p^s))) (x : pairs A (p^s)) :
    ∃ U, D.layer (w.length+1) U ∧
      D.affWord (w.map (Right A (p^s))) (Right A (p^s) x) -
      D.affWord (w.map (Left A (p^s))) (Left A (p^s) x) = p^s • U := by
  induction w with
  | nil =>
    simp only [affWord,List.map_nil,List.prod_nil,one_mul]
    exact D.delta x.property
  | cons a w ih =>
    let R := Right A (p^s)
    let L := Left A (p^s)
    obtain ⟨U,⟨f,hf⟩,he⟩ := ih
    obtain ⟨V,hV,hg⟩ := D.delta (s:=s) (a:=L a) (b:=R a) a.property
    let Y := D.affWord (w.map L) (L x)
    have hy : D.layer (w.length+1) Y := by simpa only [List.length_map] using D.layer_word (w.map L) (L x)
    obtain ⟨_,h1⟩ := D.product_layer (D.T_layer (R a)) (show D.layer _ U from ⟨f,hf⟩)
    obtain ⟨_,h2⟩ := D.product_layer hV hy
    rw [List.length_cons,Nat.add_comm (w.length+1) 1]
    refine ⟨_,⟨_,h1.add h2⟩,?_⟩
    rw [smul_add,← mul_smul_comm,← smul_mul_assoc,← he,← hg,mul_sub,sub_mul]
    simp only [List.map_cons,affWord,List.prod_cons,mul_assoc,L,R,Y]
    abel

lemma paired_word (w : List (pairs A (p^s))) (x : pairs A (p^s))
    (f : pairs A (p^s) →+ A) (hf : ∀ a b, f (D.pairedOp s a b) = op (f a) (f b)) :
    f (word (D.pairedBrace s).star w x) = word B.star (w.map f) (f x) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,word_cons,word_cons,Module.End.mul_apply,Module.End.mul_apply,
      IsBrace.star_apply,map_sub,map_sub,hf,ih,IsBrace.star_apply]

theorem paired_bounds (s : ℕ) : Bounds p m (D.pairedBrace s).star := by
  let L := Left A (p^s)
  let R := Right A (p^s)
  have l (w x) := D.paired_word w x L (fun _ _ => rfl)
  have r (w x) := D.paired_word w x R (fun _ _ => rfl)
  rw [bounds_iff D.pos]
  constructor
  · intro w x hw
    obtain ⟨U,⟨_,hU⟩,he⟩ := D.delta_word w x
    rw [hw] at hU
    obtain ⟨z,hz⟩ := (hU.weaken (j:=m*1) (by simp)).deep (pt A p n)
    rw [pow_one] at hz
    have e := congrArg Prod.snd (LinearMap.congr_fun he (pt A p n))
    rw [LinearMap.sub_apply,LinearMap.smul_apply,D.affWord_pt,D.affWord_pt,← hz,
      Prod.snd_sub,Prod.smul_snd,Prod.smul_snd] at e
    obtain ⟨b,hb⟩ := D.bounds.range (w.map L) (L x) (by simpa using hw)
    let y : pairs A (p^s) := ⟨(b,b+p^s • z.2),z.2,by simp⟩
    refine ⟨y,Pairs.eq ?_ ?_⟩
    · rw [l,map_nsmul]; exact hb
    · rw [r,map_nsmul]
      change p • (b+p^s • z.2) = _
      rw [smul_add,smul_comm p (p^s),hb,← e]
      abel
  · intro w x hw hx
    have h := ((bounds_iff D.pos).mp D.bounds).2
    apply Pairs.eq
    · rw [l,map_zero]; exact h _ _ (by simpa using hw) (by rw [← map_nsmul,hx,map_zero])
    · rw [r,map_zero]; exact h _ _ (by simpa using hw) (by rw [← map_nsmul,hx,map_zero])

def paired (D : LogInput B p m n) (s : ℕ) : LogInput (D.pairedBrace s) p m n where
  toBase := ⟨D.prime,D.pos,D.two,fun x => Pairs.eq
    (by rw [map_nsmul,D.exponent,map_zero]) (by rw [map_nsmul,D.exponent,map_zero])⟩
  finite := by haveI := D.finite; infer_instance
  bounds := D.paired_bounds s
end
end Flow.LogInput
