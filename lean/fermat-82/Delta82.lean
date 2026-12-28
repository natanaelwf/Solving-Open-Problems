import Branches82

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 480000
attribute [local irreducible] Deep LocalU d2 D B E tc wc
variable {i : Bool} {a : ℕ} {x y z κ : K} {d : Z2}

lemma xp_eq : xp = 164-41*alK := by decide +kernel
def b0 := alK-4
lemma yp_eq : yp = 2*(b0-S)*xp := by decide +kernel
lemma xpInt (i : Bool) : Deep i 0 xp := by
  rw [xp_eq];exact (natD i 164).sub ((natD i 41).right (deepAl i))
lemma bInt (i : Bool) : Deep i 0 b0 := (deepAl i).sub (natD i 4)
lemma ypInt (i : Bool) : Deep i 0 yp := by
  rw [yp_eq]
  exact ((deep_two i).int.right ((bInt i).sub (deepS i))).right (xpInt i)

lemma delta_aux {X Y : K} (ha : 3 ≤ a) (h : E.Nonsingular X Y)
    (hx : Deep i 0 x) (hy : Deep i 0 y) (hk : Deep i a κ) (hk' : κ ≠ 0)
    (hX : X*κ^2 = 1-(D+x+xp)*κ^2) (hY : Y*κ= x-X-y*κ) :
    Small i a (pt h) ∧ Deep i (a+3) (tt (pt h)-κ) := by
  let N := 1-(D+x+xp)*κ^2
  let M := N-(x-y*κ)*κ^2
  have hM : -Y*κ^3=M := by
    unfold M N;linear_combination hX-κ^2*hY
  have hc := (hk.pow 2).left (hx.sub (hk.int.left hy))
  have hd := (hk.pow 2).left (((deepD i).add hx).add (xpInt i))
  have hN : Deep i 0 N := (deep_one i).sub hd.int
  have hm : LocalU i M := by
    unfold M N;rw [sub_sub]
    exact (hd.add hc).oneSub (by omega)
  have hy' : Y≠0 := fun hz => hm.ne (by rw [←hM,hz];ring)
  have ht : tc X Y = κ*N/M := by
    unfold tc
    change X*κ^2 = N at hX
    rw [←hX,←hM];field_simp
  have hw : wc Y = κ^3/M := by
    unfold wc;rw [←hM];field_simp
  refine ⟨⟨hy',?_,?_⟩,?_⟩
  · rw [show tt (pt h) = tc X Y from rfl,ht];exact (hk.right hN).divU hm
  · rw [show ww (pt h) = wc Y from rfl,hw];exact ((hk.pow 3).divU hm).weaken (by omega)
  · rw [show tt (pt h) = tc X Y from rfl,ht]
    have he : κ*N/M-κ=κ*((x-y*κ)*κ^2)/M := by
      have han := hm.ne
      field_simp;unfold M;ring
    rw [he];exact ((hk.mul hc).divU hm).weaken (by omega)

theorem delta_close (ha : 3 ≤ a) (h : E.Nonsingular x y)
    (hx : Deep i 0 x) (hy : Deep i 0 y) (hk : Deep i a κ) (hk' : κ ≠ 0)
    (he : (y+yp)*κ=x-xp) (hne : x ≠ xp)
    (hd : d2 i z=j2 (co 2 d)) (hz : Deep i (a+3) (κ-2^a*z)) :
    Close i a (pt h + -P) d := by
  let m := E.slope x xp y (E.negY xp yp)
  have hm : m*κ=1 := by
    unfold m
    rw [slope_of_X_ne hne,negY_eq,sub_neg_eq_add,div_mul_eq_mul_div,he,div_self (sub_ne_zero.mpr hne)]
  let X := E.addX x xp m
  let Y := E.addY x xp y m
  have hX : X*κ^2 = 1-(D+x+xp)*κ^2 := by
    unfold X;rw [x_add];linear_combination (m*κ+1)*hm
  have hY : Y*κ=x-X-y*κ := by
    unfold Y X;rw [y_add];linear_combination (x-E.addX x xp m)*hm
  have ns' : E.Nonsingular X Y :=
    nonsingular_add h ((nonsingular_neg ..).mpr (ns.mpr Pval)) (fun h => hne h.1)
  obtain ⟨hs,hc⟩ := delta_aux ha ns' hx hy hk hk' hX hY
  have ht := close_of hs hd (by simpa only [sub_add_sub_cancel] using hc.add hz)
  unfold P pt
  rw [Point.neg_some,Point.add_of_X_ne hne];exact ht
end F82
