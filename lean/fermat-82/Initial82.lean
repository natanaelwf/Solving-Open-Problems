import Compute82
import Deep82

noncomputable section
namespace F82
open QuadraticAlgebra
set_option maxHeartbeats 400000

lemma odd_u (i : Bool) {x : ℤ} (hx : ¬2 ∣ x) : LocalU i (x:K) := by
  refine ⟨x,?_,by rw [map_intCast,map_intCast]⟩
  rw [unit_iff,map_intCast]
  intro h;apply hx
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp h

lemma rat_int (i : Bool) {q : ℚ} (h : isInt q) : Deep i 0 (q:K) := by
  have hn : Deep i 0 (q.num:K) := deep0.mpr ⟨q.num,by rw [map_intCast,map_intCast]⟩
  have hd : LocalU i ((q.den:ℤ):K) := odd_u i (by
    have h' : ¬ (2:ℕ) ∣ q.den := by unfold isInt at h;omega
    exact_mod_cast h')
  have he := hn.divU hd
  rw [Int.cast_natCast,←Rat.cast_def] at he
  exact he

lemma four_eq (x : K) : x =
    four (↑(x.re.re-x.im.re) : K) (↑(2*x.im.re) : K)
      (↑(x.re.im-x.im.im) : K) (↑(2*x.im.im) : K) := by
  ext <;> simp [four,alK,S,s,inc,root] <;> ring

lemma four_deep (i : Bool) (z : K) (h : isOK z) : Deep i 0 z := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  rw [four_eq z,four]
  exact (((rat_int i ha).add ((rat_int i hb).right (deepAl i))).add
    ((rat_int i hc).right (deepS i))).add
    ((rat_int i hd).right ((deepAl i).right (deepS i)))

lemma init_congr (i : Bool) {x y c : K} (h : valid x y c) : Deep i 7 (init x y-c) := by
  have g := four_deep i _ h.2.2.2.2.2
  have hh := (deep_pow i 7).right g
  rwa [show (2:K)^7=128 by norm_num,mul_div_cancel₀ _ (show (128:K) ≠ 0 by norm_num)] at hh
end F82
