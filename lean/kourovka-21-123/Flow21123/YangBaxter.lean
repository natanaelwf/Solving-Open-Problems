import Flow21123.Basic

/-!
# The solution of the Yang–Baxter equation attached to a left brace

A direct verification of the standard construction, for arbitrary left braces.
-/

namespace Flow
noncomputable section
variable {A : Type*} [AddCommGroup A]

/-- `R × id` on `A³`. -/
def on12 (R : A × A → A × A) (w : A × A × A) : A × A × A :=
  let v := R (w.1,w.2.1)
  (v.1,v.2,w.2.2)
/-- `id × R` on `A³`. -/
def on23 (R : A × A → A × A) (w : A × A × A) : A × A × A := (w.1,R w.2)

/-- An involutive nondegenerate set-theoretic solution of the braid relation. -/
structure Solution (R : A × A → A × A) : Prop where
  involutive : Function.Involutive R
  left : ∀ x, Function.Bijective (fun y => (R (x,y)).1)
  right : ∀ y, Function.Bijective (fun x => (R (x,y)).2)
  braid : ∀ w, on12 R (on23 R (on12 R w)) = on23 R (on12 R (on23 R w))

namespace IsBrace
variable {op : A → A → A} (B : IsBrace op)
/-- The inverse for the multiplication. -/
def inv (B : IsBrace op) (x : A) := (B.inverse x).choose
/-- `λ_x(y) = x ∘ y - x`. -/
def lam (op : A → A → A) (x y : A) := op x y - x
/-- `λ_u⁻¹(x)` with `u = λ_x(y)`. -/
def rightMap (B : IsBrace op) (x y : A) := lam op (B.inv (lam op x y)) x
/-- `(x,y) ↦ (λ_x(y), λ_u⁻¹(x))`. -/
def braidMap (B : IsBrace op) (w : A × A) : A × A :=
  (lam op w.1 w.2,B.rightMap w.1 w.2)

lemma invR (x : A) : op x (B.inv x) = 0 := (B.inverse x).choose_spec.1
lemma invL (x : A) : op (B.inv x) x = 0 := (B.inverse x).choose_spec.2
include B

lemma cancel (x : A) {a b : A} (h : op x a = op x b) : a = b := by
  have he := congrArg (op (B.inv x)) h
  rwa [← B.assoc,← B.assoc,B.invL,B.idL,B.idL] at he

lemma lam_add (x y z : A) : lam op x (y+z) = lam op x y + lam op x z := by
  unfold lam; rw [B.brace]; abel

lemma lam_mul (x y z : A) : lam op (op x y) z = lam op x (lam op y z) := by
  have h := B.lam_add x (lam op y z) y
  rw [show lam op y z + y = op y z by unfold lam;abel] at h
  rw [eq_sub_iff_add_eq.mpr h.symm]
  unfold lam
  rw [B.assoc]; abel

lemma lamL (x y : A) : lam op (B.inv x) (lam op x y) = y := by
  rw [← B.lam_mul,B.invL,lam,B.idL,sub_zero]
lemma lamR (x y : A) : lam op x (lam op (B.inv x) y) = y := by
  rw [← B.lam_mul,B.invR,lam,B.idL,sub_zero]
lemma lam_bij (x : A) : Function.Bijective (lam op x) :=
  ⟨Function.LeftInverse.injective (B.lamL x),Function.RightInverse.surjective (B.lamR x)⟩

lemma undo (x y : A) : lam op (lam op x y) (B.rightMap x y) = x := B.lamR _ _
lemma product (x y : A) : op (lam op x y) (B.rightMap x y) = op x y := by
  have h := B.undo x y
  unfold lam at *
  exact (sub_eq_iff_eq_add.mp h).trans (by abel)

lemma involutive : Function.Involutive B.braidMap := by
  rintro ⟨x,y⟩
  refine Prod.ext (B.undo x y) ?_
  change B.rightMap (lam op x y) (B.rightMap x y) = y
  rw [rightMap,B.undo,B.lamL]

lemma diagonal (x : A) : lam op (B.inv x) x = -B.inv x := by
  rw [lam,B.invL,zero_sub]

lemma right_inv (x y : A) : lam op y (- B.inv (B.rightMap x y)) = - B.inv x := by
  apply (B.lam_bij x).1
  rw [← B.lam_mul,← B.product x y,← B.diagonal (B.rightMap x y),B.lam_mul,B.lamR,B.undo]
  rw [← B.diagonal x,B.lamR]

lemma inv_inj : Function.Injective B.inv := by
  intro x y h
  apply B.cancel (B.inv x)
  rw [B.invL,h,B.invL]

lemma inv_inv (x : A) : B.inv (B.inv x) = x := B.cancel (B.inv x) (by rw [B.invR,B.invL])

lemma right_bij (y : A) : Function.Bijective (fun x => B.rightMap x y) := by
  constructor
  · intro x z e
    change B.rightMap x y = B.rightMap z y at e
    apply B.inv_inj
    apply neg_injective
    rw [← B.right_inv x y,e,B.right_inv]
  · intro v
    refine ⟨B.inv (-lam op y (-B.inv v)),?_⟩
    apply B.inv_inj
    apply neg_injective
    apply (B.lam_bij y).1
    dsimp only
    rw [B.right_inv,B.inv_inv,neg_neg]

lemma braid_identity (x y z : A) :
    on12 B.braidMap (on23 B.braidMap (on12 B.braidMap (x,y,z))) =
      on23 B.braidMap (on12 B.braidMap (on23 B.braidMap (x,y,z))) := by
  let u := lam op x y
  let v := B.rightMap x y
  let a := lam op v z
  let b := B.rightMap v z
  let s := lam op y z
  let t := B.rightMap y z
  let m := lam op x s
  let n := B.rightMap x s
  have h1 : lam op u a = m := by
    unfold u a v m s
    rw [← B.lam_mul,B.product,B.lam_mul]
  have hp : op u a = op m (lam op n t) := by
    have he : lam op m (lam op n t) = u := by
      rw [← B.lam_mul,show op m n = op x s from B.product x s,B.lam_mul,
        show lam op s t = y from B.undo _ _]
    change op m (lam op n t) - m = u at he
    change op u a - u = m at h1
    rw [sub_eq_iff_eq_add.mp h1,sub_eq_iff_eq_add.mp he,add_comm]
  have h2 : B.rightMap u a = lam op n t := by
    apply B.cancel m
    exact (congrArg (fun w => op w (B.rightMap u a)) h1.symm).trans ((B.product u a).trans hp)
  have h3 : b = B.rightMap n t := by
    apply B.cancel (op m (lam op n t))
    calc
      _ = op u (op v z) := by rw [← hp,B.assoc]; exact congrArg (op u) (B.product v z)
      _ = op x (op y z) := by rw [← B.assoc,show op u v = op x y from B.product x y,B.assoc]
      _ = op m (op n t) := by
        rw [← B.assoc m n,show op m n = op x s from B.product x s,B.assoc]
        exact congrArg (op x) (B.product y z).symm
      _ = _ := by rw [B.assoc m (lam op n t),B.product]
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem yang_baxter : Solution B.braidMap where
  involutive := B.involutive
  left := B.lam_bij
  right := B.right_bij
  braid := fun ⟨x,y,z⟩ => B.braid_identity x y z

end IsBrace
end
end Flow
