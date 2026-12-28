import Universal44
import Complemento44
import Mathlib.Analysis.Complex.ExponentialBounds

/-! From two quadruples to the integral parameters of the cover. -/
namespace D44
open ATG44 Real
set_option maxHeartbeats 1500000

theorem regular_large {u a b c : ℤ} (hu : 0<u) (ua : u<a) (ab : a<b) (bc : b<c)
    (g : Reg u a b c) : 4*u*a*b<c := by
  have ha := hu.trans ua
  have hb := ha.trans ab
  have hc := hb.trans bc
  have e : 4*(u*a+1)*b*c < (b+c)^2 := by
    unfold Reg at g
    linarith only [g,mul_pos (show 0<u+a by omega) (show 0<2*b+2*c-u-a by omega),mul_pos hu ha]
  have k : 4*b*(u*a+1)<3*b+c := by
    apply lt_of_mul_lt_mul_right _ hc.le
    linarith only [e,mul_lt_mul_of_pos_left bc hb]
  linarith only [k,hb]

theorem params_of_int {u a b d x y z : ℤ} (hu : 0<u) (ua : u<a) (ab : a<b) (hd : 0<d)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (ex : x^2=u*d+1) (ey : y^2=a*d+1) (ez : z^2=b*d+1) :
    ∃ P : Params, d.toNat * P.v ≤ P.u ∧ (P.loss:ℤ) ≤ 1152*(u*a*b)^2*b^2 := by
  have ha := hu.trans ua
  have hb := ha.trans ab
  have h1 := sub_pos.mpr ua
  have h2 := sub_pos.mpr (ua.trans ab)
  have h3 := sub_pos.mpr ab
  let B := a*b
  let G := B*((a-u)*(b-u))
  let D := u*(b-a)
  let U := u*(a+b+2*a*b*d)
  let M := 2*u*y*z
  let V := a*(b-u)+b*(a-u)
  have hB : 0<B := by unfold B;positivity
  have hG : 0<G := by unfold G;positivity
  have hD : 0<D := by unfold D;positivity
  have hU : 0<U := by unfold U;positivity
  have hM : 0<M := by unfold M;positivity
  have hV : 0<V := by unfold V;positivity
  have eu : U^2=M^2*B+D^2 := by
    unfold U M B D
    rw [mul_pow (2*u*y),mul_pow (2*u),ey,ez]
    ring
  have ev : V^2=4*G+D^2 := by unfold V G B D;ring
  have ext : U+V=2*B*x^2 := by unfold U V B;rw [ex];ring
  have dv : B∣G := dvd_mul_right _ _
  have e1 : B.toNat ∣ G.toNat := by
    zify
    rwa [Int.toNat_of_nonneg hB.le,Int.toNat_of_nonneg hG.le]
  have e2 : U.toNat^2=M.toNat^2*B.toNat+D.toNat^2 := by
    zify
    rwa [Int.toNat_of_nonneg hB.le,Int.toNat_of_nonneg hD.le,Int.toNat_of_nonneg hU.le,Int.toNat_of_nonneg hM.le]
  have e3 : V.toNat^2=4*G.toNat+D.toNat^2 := by
    zify
    rwa [Int.toNat_of_nonneg hG.le,Int.toNat_of_nonneg hD.le,Int.toNat_of_nonneg hV.le]
  have e4 : U.toNat+V.toNat=2*B.toNat*x.toNat^2 := by
    zify
    rwa [Int.toNat_of_nonneg hB.le,Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hU.le,Int.toNat_of_nonneg hV.le]
  let P : Params := ⟨B.toNat,G.toNat,D.toNat,x.toNat,U.toNat,M.toNat,V.toNat,
    by omega,by omega,by omega,by omega,e1,e2,e3,e4⟩
  refine ⟨P,?_,?_⟩
  · change d.toNat*V.toNat≤U.toNat
    zify
    rw [Int.toNat_of_nonneg hd.le,Int.toNat_of_nonneg hV.le,Int.toNat_of_nonneg hU.le]
    unfold V U
    linarith only [show 0<u*(a+b)*(1+d) by positivity,
      mul_le_mul_of_nonneg_right (show 1≤u by omega) (show 0≤a*b*d by positivity)]
  · change ((12^2*8*G.toNat*D.toNat^2:ℕ):ℤ) ≤ _
    push_cast
    rw [Int.toNat_of_nonneg hG.le,Int.toNat_of_nonneg hD.le]
    unfold G B D
    calc
      _ ≤ 12^2*8*(a*b*(a*b))*(u*b)^2 := by gcongr <;> omega
      _ = _ := by ring

theorem params_bound {u a b c d : ℤ} (h : Bad u a b c d) (lc : 4*u*a*b<c) :
    ∃ P : Params, d.toNat * P.v ≤ P.u ∧ (P.loss:ℤ) ≤ 2*c^4 := by
  obtain ⟨ua,⟨hu,ub,bc,cd,_,_,⟨x,hx,ex⟩,_,⟨z,hz,ez⟩,_⟩,ha,ab,_,_,_,_,⟨y,hy,ey⟩,_⟩ := h
  have hb := ha.trans ab
  have hc := hb.trans bc
  obtain ⟨P,e,l⟩ := params_of_int hu ua ab (hc.trans cd) hx hy hz ex ey ez
  have b8 : 8*b≤c := by
    linarith only [lc,mul_le_mul_of_nonneg_right (show 2≤u*a by nlinarith) hb.le]
  refine ⟨P,e,l.trans ?_⟩
  have est : (4*u*a*b)^2*(8*b)^2≤c^2*c^2 := by gcongr
  linarith only [est,show 0≤c^4 by positivity]

theorem upper_log {u a b c d : ℤ} (h : Bad u a b c d) (lc : 4*u*a*b<c) :
    log d ≤ 384*log c + 2589 := by
  obtain ⟨P,e,l⟩ := params_bound h lc
  have hu := h.2.1.1
  have hc := (hu.trans h.2.1.2.1).trans h.2.1.2.2.1
  have hd := hc.trans h.2.1.2.2.2.1
  have pe : 0<(P.loss:ℝ) := by exact_mod_cast P.loss_pos
  have ce : 0<(c:ℝ) := by exact_mod_cast hc
  have L := log_le_log pe (show (P.loss:ℝ)≤2*(c:ℝ)^4 by exact_mod_cast l)
  rw [log_mul (by norm_num) (by positivity),log_pow] at L
  have H := ATG44.log_d P e
  rw [show (d.toNat:ℝ)=(d:ℝ) by exact_mod_cast (Int.toNat_of_nonneg hd.le)] at H
  push_cast at L
  linarith only [H,L,log_two_lt_d9]

theorem pow_index {p c z v w : ℤ} {i : ℕ} {U : ℕ → ℤ} (r : Row p c z v w i U) :
    (4*c)^(i-1)*c≤z := by
  have hu := r.hp
  have hc := hu.trans r.pc
  have h1 : c<U 1 := (r.inc 0).2.1
  have m : 4*c≤4*p*c := by nlinarith
  have n : i-1+1=i := by have := r.index;omega
  calc
    _ ≤ (4*p*c)^(i-1)*U 1 := by gcongr
    _ ≤ U (i-1+1) := r.lower _
    _ = _ := by rw [n,r.last]

theorem log_index {u a b c d z v w : ℤ} {i : ℕ} {U : ℕ → ℤ} (h : Bad u a b c d)
    (lc : 4*u*a*b<c) (r : Row u c z v w i U) (ez : z^2=c*d+1) :
    (2*(i:ℝ)-385)*log c+(4*(i:ℝ)-4)*log 2≤2590 := by
  have hc := r.hp.trans r.pc
  have hd := hc.trans h.2.1.2.2.2.1
  have hl := pow_index r
  have he : ((4*c)^(i-1)*c)^2≤2*c*d := by
    have hm : ((4*c)^(i-1)*c)^2≤z^2 := by gcongr
    linarith only [hm,ez,show 1≤c*d by nlinarith]
  have cp : 0<(c:ℝ) := by exact_mod_cast hc
  have dp : 0<(d:ℝ) := by exact_mod_cast hd
  have E : ((4*(c:ℝ))^(i-1)*c)^2≤2*c*(d:ℝ) := by exact_mod_cast he
  have H := log_le_log (by positivity) E
  rw [log_pow,log_mul (by positivity) cp.ne',log_pow,log_mul (by norm_num) cp.ne',
    show (4:ℝ)=2^2 by norm_num, log_pow,log_mul (by positivity) dp.ne',
    log_mul (by norm_num) cp.ne',Nat.cast_sub (by have := r.index;omega)] at H
  push_cast at H
  linarith only [H,upper_log h lc,log_two_lt_d9]

theorem cut_index {c : ℤ} {i : ℕ}
    (L : (2*(i:ℝ)-385)*log c+(4*(i:ℝ)-4)*log 2≤2590) (hc : 64≤c) :
    i≤380 ∧ (524288≤c → i≤264) := by
  have cp : 0<(c:ℝ) := by norm_cast;omega
  have hp : 0 < log 2 := by linarith [log_two_gt_d9]
  have low {n : ℕ} (t : (2:ℤ)^n ≤ c) : (n:ℝ)*log 2 ≤ log c := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast t)
  constructor
  · by_contra! hi
    have e : (381:ℝ) ≤ i := by exact_mod_cast (show 381≤ i by omega)
    have b := low (n:=6) (by norm_num;exact hc)
    norm_num at b
    linarith only [L,log_two_gt_d9,b,mul_le_mul_of_nonneg_right e hp.le,
      mul_le_mul_of_nonneg_right e (show 0≤log c by linarith)]
  · intro cc
    by_contra! hi
    have e : (265:ℝ) ≤ i := by exact_mod_cast (show 265≤ i by omega)
    have b := low (n:=19) (by norm_num;exact cc)
    norm_num at b
    linarith only [L,log_two_gt_d9,b,mul_le_mul_of_nonneg_right e hp.le,
      mul_le_mul_of_nonneg_right e (show 0≤log c by linarith)]
end D44
