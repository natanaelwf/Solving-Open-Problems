import Dujella.Triples
import FirstProof

/-! A height preserving bijection for the distinguished family of quadruples. -/
noncomputable section
namespace D17
open Set Dn

variable {a b c d n r k : ℤ} {q : Quad}

def pairNode (n a b : ℤ) : Node := ⟨a,b,rt (a*b+n)⟩
def main4 (n : ℤ) (q : Quad) :=
  q.c = upper n q.a q.b ∧ n*q.d = (pairNode n q.a q.b).vol
def irregular4 (n : ℤ) (N : ℕ) := {q ∈ window n N | ¬main4 n q}
def scale4 (K : ℕ) (x : ℝ) := root3 ((K:ℝ)^2/4 * x)

theorem initial3 (h : Valid n q) : Triple n q.a q.b q.c :=
  ⟨h.pos,h.ab,h.bc,h.sab,h.sac,h.sbc⟩
theorem final3 (h : Valid n q) : Triple n q.b q.c q.d :=
  ⟨h.pos.trans h.ab,h.bc,h.cd,h.sbc,h.sbd,h.scd⟩

theorem main_identity (hr : r^2=a*b+n) :
    (2*a*(b+r)+n)^2 = a*(4*r*(a+r)*(b+r))+n^2 := by
  rw [show n = r^2-a*b by omega]
  ring

theorem sq_of_sq_mul {z : ℤ} (hk : 0 < k) (h : Sq (k^2*z)) : Sq z := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := (Int.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    (show k^2 ∣ x^2 from ⟨_,hx⟩)
  rw [hy,mul_pow] at hx
  exact ⟨y,mul_left_cancel₀ (pow_ne_zero 2 hk.ne') hx⟩

theorem quad_extension {p : Node} (hk : 0 < k) (h : p.good (k^2))
    (hi : p.a < p.b) (hd : k^2*d=p.vol) :
    Valid (k^2) ⟨p.a,p.b,p.top,d⟩ := by
  have ht := (node_extension h hi).1
  have hr := h.2.2.2
  have hn := sq_pos_of_pos hk
  refine ⟨ht.pos,ht.ab,ht.bc,?_,ht.sab,ht.sac,?_,ht.sbc,?_,?_⟩
  · change p.top < d
    apply lt_of_mul_lt_mul_left _ hn.le
    rw [hd,Node.vol_identity h]
    have hh : p.top < 4*(p.top-p.r) := by
      unfold Node.top
      have := h.ab
      omega
    have hh' := mul_pos ht.apos ht.cpos
    linarith only [hh',mul_lt_mul_of_pos_left hh hn]
  · apply sq_of_sq_mul hk
    change Sq (k^2*(p.a*d+k^2))
    rw [mul_add,mul_left_comm _ p.a,hd,← sq]
    exact ⟨_,main_identity hr⟩
  · apply sq_of_sq_mul hk
    change Sq (k^2*(p.b*d+k^2))
    rw [mul_add,mul_left_comm _ p.b,hd,← sq]
    refine ⟨2*p.b*(p.a+p.r)+k^2,?_⟩
    rw [main_identity (a:=p.b) (b:=p.a) (by rw [mul_comm p.b]; exact hr : p.r^2=p.b*p.a+k^2)]
    unfold Node.vol
    ring
  · apply sq_of_sq_mul hk
    change Sq (k^2*(p.top*d+k^2))
    rw [mul_add,mul_left_comm _ p.top,hd]
    refine ⟨2*(p.a+p.r)*(p.b+p.r)+k^2,?_⟩
    unfold Node.top Node.vol
    rw [show k^2=p.r^2-p.a*p.b by omega]
    ring

theorem scale4_iff {K : ℕ} {N : ℕ} {z : ℤ} :
    (z:ℝ) ≤ 4*(scale4 K N)^3 ↔ z ≤ (K:ℤ)^2*N := by
  rw [scale4,root3_pow (by positivity),show 4*((K:ℝ)^2/4*N) = (K:ℝ)^2*N by ring]
  norm_cast

theorem good_pair {p : Node} (h : p.good n) : pairNode n p.a p.b = p := by
  unfold pairNode
  rw [rt_eq h.2.2.1 h.2.2.2]

theorem regular4_exact {K : ℕ} (hK : 0 < K) (N : ℕ) :
    size {q ∈ window ((K:ℤ)^2) N | main4 ((K:ℤ)^2) q} =
      size (inc (quadsBase K (scale4 K N))) := by
  let m : ℤ := (K:ℤ)^2
  have hk : (0:ℤ) < K := by exact_mod_cast hK
  have hm : 0 < m := sq_pos_of_pos hk
  refine size_bij (fun q : Quad => pairNode m q.a q.b) ?_ ?_ ?_
  · rintro q ⟨⟨h,hl⟩,_,hd⟩
    have ht := initial3 h
    refine ⟨⟨⟨ht.pos,ht.bpos,rt_nn _,ht.sab.sq⟩,⟨q.d,hd.symm⟩,scale4_iff.mpr ?_⟩,h.ab⟩
    rw [← hd]
    exact mul_le_mul_of_nonneg_left hl hm.le
  · rintro ⟨a,b,c,d⟩ ⟨_,hc,hd⟩ ⟨x,y,z,w⟩ ⟨_,hz,hw⟩ he
    simp only [pairNode,Node.mk.injEq] at he
    obtain ⟨rfl,rfl,_⟩ := he
    exact Quad.mk.injEq _ _ _ _ _ _ _ _ |>.mpr
      ⟨rfl,rfl,hc.trans hz.symm,mul_left_cancel₀ hm.ne' (hd.trans hw.symm)⟩
  · rintro p ⟨⟨h,⟨d,hd⟩,hl⟩,hi⟩
    refine ⟨⟨p.a,p.b,p.top,d⟩,⟨⟨quad_extension hk h hi hd.symm,?_⟩,
      (node_extension h hi).2,?_⟩,good_pair h⟩
    · have hh := scale4_iff.mp hl
      rw [hd] at hh
      exact le_of_mul_le_mul_left hh hm
    · dsimp only
      rw [good_pair h,hd]

theorem quad_decomposition {K : ℕ} (hK : 0 < K) (N : ℕ) :
    (Dn.count ((K:ℤ)^2) N:ℝ) = size (inc (quadsBase K (scale4 K N))) +
      size (irregular4 ((K:ℤ)^2) N) := by
  change size (window _ _) = _
  rw [size_split (finite_window ((K:ℤ)^2) N) (main4 ((K:ℤ)^2)),regular4_exact hK]
  rfl

end D17
