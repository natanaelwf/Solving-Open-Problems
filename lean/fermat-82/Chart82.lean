import ChartBase82
noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 450000
attribute [local irreducible] tc wc Deep LocalU d2 D B E
variable {i : Bool} {m n : ℕ} {A C : Pt} {x y u v : K}
lemma small_affine (hn : 0<n) (h : E.Nonsingular x y) (g : E.Nonsingular u v)
    (ha : Small i n (pt h)) (hc : Small i n (pt g)) (he : ¬(x=u ∧ y=E.negY u v)) :
    Small i n (pt h+pt g) ∧ Deep i (3*n) (tt (pt h+pt g)-(tt (pt h)+tt (pt g))) := by
  have hy : y ≠ 0 := ha.reg
  have hv : v ≠ 0 := hc.reg
  let m := E.slope x u y v
  let l := y-m*x
  let X := E.addX x u m
  let Y := E.addY x u y m
  have h1 : x+u+X=m^2-D := by unfold X;rw [x_add];ring
  have h2 : x*u+x*X+u*X+2*m*l=B := (chord h g he).1
  have h3 : x*u*X=l^2 := by
    unfold X l;unfold X l at h2;rw [x_add] at h2 ⊢
    linear_combination x*h2 - eqC h
  have hm : y=m*x+l := by unfold l;ring
  have hu : v=m*u+l := by
    have hs : m*(x-u)=y-v := (chord h g he).2
    unfold l;linear_combination hs
  have hY : -Y=m*X+l := by unfold X Y l;rw [y_add];ring
  have hder : x=u → y=v → m*(2*y)=3*x^2+2*D*x+B := by
    intro hh hj
    unfold m;rw [←hh,←hj]
    exact (eq_div_iff (mul_ne_zero two_ne_zero hy)).mp (m_dbl x hy)
  obtain ⟨hl,hs,hw⟩ := slope_local hn h g ha hc hm hu hder
  have hd : LocalU i (divisor D B (-m/l)) :=
    ((hs.left (deepD i)).add (((hs.pow 2).left (deepB i)).weaken (by omega))).oneAdd (by omega)
  obtain ⟨hY',hz,hb⟩ := chart_vieta hy hv hl h1 h2 h3 hm hu hY hd.ne
  have hcorr := (hw.left ((deepD i).add (hs.int.left ((deep_two i).int.right (deepB i))))).divU hd
  have ht := ha.dep.add hc.dep
  simp only [tt] at ht
  have hlow := hcorr.weaken (k:=n) (by omega)
  have hX := ht.add hlow
  rw [←hz] at hX
  have hW := ((hs.mul hX).weaken (k:=3*n) (by omega)).sub hw
  rw [←hb] at hW
  unfold pt;rw [Point.add_some he]
  refine ⟨?_,?_⟩
  · constructor <;> simp only [regular,tt,ww] <;> assumption
  change Deep i (3*n) (tc X Y - (tc x y + tc u v))
  rw [hz,add_sub_cancel_left]
  exact hcorr

lemma small_add (hn : 0<n) (ha : Small i n A) (hc : Small i n C) :
    Small i n (A+C) ∧ Deep i (3*n) (tt (A+C)-(tt A+tt C)) := by
  cases A with
  | zero =>
    rw [←Point.zero_def,zero_add,show tt 0 = 0 from rfl,zero_add,sub_self]
    exact ⟨hc,deep_zero ..⟩
  | some x y h =>
    cases C with
    | zero =>
      rw [←Point.zero_def,add_zero,show tt 0 = 0 from rfl,add_zero,sub_self]
      exact ⟨ha,deep_zero ..⟩
    | some u v g =>
      by_cases he : x=u ∧ y=E.negY u v
      · rw [Point.add_of_Y_eq he.1 he.2]
        refine ⟨small_zero ..,?_⟩
        change Deep i (3*n) (0-(tc x y+tc u v))
        rw [he.1,he.2,negY_eq,show tc u (-v)+tc u v = 0 by unfold tc;rw [div_neg];ring,sub_zero]
        exact deep_zero ..
      exact small_affine hn h g ha hc he

lemma Small.twice (ha : Small i n A) (hn : 0<n) : Small i (n+1) (A+A) := by
  obtain ⟨h,hc⟩ := small_add hn ha ha
  have ht : Deep i (n+1) (tt (A+A)) := by
    have g : Deep i (n+1) (tt A+tt A) := by
      rw [←two_mul];exact ((deep_two i).mul ha.dep).weaken (by omega)
    simpa only [sub_add_cancel] using (hc.weaken (show n+1 ≤ 3*n by omega)).add g
  refine ⟨h.reg,ht,?_⟩
  have haux : ∀ Z : Pt, regular Z → ww Z = tt Z^3+D*tt Z^2*ww Z+B*tt Z*ww Z^2 := by
    rintro (_|⟨x,y,hg⟩) hreg
    · simp [tt,ww]
    simp only [ww,tt]
    exact chart_eq (x:=x) (y:=y) (show y ≠ 0 from hreg) (eqC hg)
  rw [haux _ h.reg]
  exact (((ht.pow 3).weaken (k:=3*(n+1)) (by omega)).add
    ((((ht.pow 2).left (deepD i)).mul h.aux).weaken (by omega))).add
    (((ht.left (deepB i)).mul (h.aux.pow 2)).weaken (by omega))

end F82
