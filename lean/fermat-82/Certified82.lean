import Rows82

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 500000
attribute [local irreducible] Deep LocalU d2 D B E

def At (Z : Pt) (a : K × K) : Prop := ∃ h : E.Nonsingular a.1 a.2, Z = pt h

lemma at_pt {x y : K} (h : E.Nonsingular x y) {a : K × K} (hx : x=a.1) (hy : y=a.2) :
    At (pt h) a := by
  subst x;subst y;exact ⟨h,rfl⟩

lemma At.dbl {A : Pt} {a : K × K} (h : At A a) (hy : a.2 ≠ 0) :
    At (A+A) (dup a) := by
  obtain ⟨h,rfl⟩ := h
  unfold pt;rw [Point.add_self_of_Y_ne (nY _ hy)]
  apply at_pt (x:=E.addX a.1 a.1 (E.slope a.1 a.1 a.2 a.2)) (y:=E.addY a.1 a.1 a.2 (E.slope a.1 a.1 a.2 a.2))
  · simp only [dup,x_add,m_dbl _ hy]
  · simp only [dup,y_add,x_add,m_dbl _ hy]

lemma at4 {x y c : K} (h : E.Nonsingular x y) (v : valid x y c) :
    rn 4 (pt h) = init x y := by
  obtain ⟨hy,h1,h2,h3,_,_⟩ := v
  have g : At (pt h) (x,y) := ⟨h,rfl⟩
  have step {k : ℕ} (hh : At (mult k (pt h)) (iter x y k))
      (h' : (iter x y k).2 ≠ 0) : At (mult (k+1) (pt h)) (iter x y (k+1)) := by
    rw [multSuc,iter];exact hh.dbl h'
  have hh0 : At (mult 0 (pt h)) (iter x y 0) := by rw [mult0,iter];exact g
  obtain ⟨H,hH⟩ := step (step (step (step hh0 hy) h1) h2) h3
  rw [rn,hH,show (2:K)^4=16 by norm_num];rfl

lemma atMod {n : ℕ} (hn : 4 ≤ n) {x y c : K} {z : V2}
    (h : E.Nonsingular x y) (v : valid x y c) (hz : ∀ i, d2 i c=j2 (z i)) :
    vmod (row n (pt h)) = vmod z := by
  funext i
  apply red7eq
  have h4 := row_spec i (pt h) (show 0<4 by decide)
  rw [at4 h v] at h4
  have hi := part_diff' h4 (hz i) (init_congr i v)
  simpa only [sub_add_sub_cancel] using dvd_add (stable i (pt h) hn) hi

lemma certP {n : ℕ} (hn : 4 ≤ n) : vmod (row n P) = p7 :=
  (atMod hn (ns.mpr Pval) validP map_cp).trans vp
lemma certQ {n : ℕ} (hn : 4 ≤ n) : vmod (row n Q) = q7 :=
  (atMod hn (ns.mpr Qval) validQ map_cq).trans vq
lemma certR {n : ℕ} (hn : 4 ≤ n) : vmod (row n R) = r7 :=
  (atMod hn (ns.mpr Rval) validR map_cr).trans vr
end F82
