import Dujella.Defect

/-! With N ≤ U^240 the exceptional pairs can be encoded by a square root
at most U^64. In the second encoding the pair is (a,e) from the invariant. -/
noncomputable section
namespace D17
open Dn

def invariant4 (n : ℤ) (q : Quad) := inv3 n q.a q.b q.c
def small4 (n U : ℤ) (q : Quad) := rt (q.a*q.b+n) ≤ U^64

namespace Large
variable {k n U : ℤ} {q : Quad} (hu : Large U)
include hu

theorem large_pair (hm : |n| ≤ U) (h : Valid n q) (hl : ¬small4 n U q) :
    U^127 < q.a*q.b := by
  by_contra! he
  exact hl (hu.root_bound (initial3 h).sab (hu.plus he
    (((le_abs_self n).trans hm).trans (hu.cast_up (by decide)))) (by decide))

theorem last_gap (hn : 0 < n) (hm : |n| ≤ U) (h : Valid n q)
    (hp : U^127 < q.a*q.b) : q.b*q.c ≤ n^2*q.d ∧ n^2 < q.c := by
  have t := initial3 h
  have h1 : q.a*q.b ≤ q.b*q.c := by
    rw [mul_comm q.b q.c]
    exact mul_le_mul_of_nonneg_right (t.ab.trans t.bc).le t.bpos.le
  have h2 : n^2 < q.c := by
    by_contra! he
    have h3 := h.bc.le.trans (he.trans (small_bound hm))
    exact not_le.mpr hp ((mul_cap h.pos.le t.bpos.le (h.ab.le.trans h3) h3).trans
      (hu.grow (by decide)))
  have he : q.d ≠ upper n q.b q.c := by
    intro h3
    have h4 : (64:ℤ) ≤ U^2 := by
      exact le_trans (by decide : (64:ℤ) ≤ 10^2) (pow_le_pow_left₀ (by decide) hu.bot _)
    have h5 := mul_cap (by decide) (sq_nonneg n) h4 (small_bound hm)
    exact not_le.mpr hp (((upper_last hn h h3).trans h5).trans (hu.grow (by decide)))
  have h3 := ((hu.small_three hm).trans (hu.grow (by decide : 2 ≤ 127))).trans hp.le
  exact ⟨(final3 h).gap hn.ne' (h3.trans h1) (h2.trans h.cd) he,h2⟩

theorem first_gap (hn : 0 < n) (hm : |n| ≤ U) (h : Valid n q)
    (hd : q.d ≤ U^240) (he : ¬main4 n q) (hp : U^127 < q.a*q.b) :
    q.c ≠ upper n q.a q.b := by
  intro hl
  have hc : (144:ℤ) ≤ U^3 :=
    le_trans (by decide : (144:ℤ) ≤ 10^3) (pow_le_pow_left₀ (by decide) hu.bot _)
  have h1 := mul_cap (by decide) (pow_nonneg hn.le 6) hc
    (pow_le_pow_left₀ hn.le ((le_abs_self n).trans hm) 6)
  have h2 := mul_cap (mul_nonneg (by decide) (pow_nonneg hn.le _))
    (final3 h).cpos.le h1 hd
  have h3 := pow_lt_pow_left₀ hp (pow_nonneg hu.pos.le _) (by decide : (2:ℕ) ≠ 0)
  rw [← pow_mul] at h3
  exact not_le.mpr h3 (((upper_first hn h he hl).trans h2).trans (hu.grow (by decide)))

theorem invariant_bound (hk : 0 < k) (hm : |k^2| ≤ U) (h : Valid (k^2) q)
    (hd : q.d ≤ U^240) (he : ¬main4 (k^2) q) (hl : ¬small4 (k^2) U q) :
    0 < invariant4 (k^2) q ∧ invariant4 (k^2) q ≠ q.a*k^2 ∧
      q.a*invariant4 (k^2) q ≤ U^125 := by
  let n := k^2
  have hn : 0 < n := sq_pos_of_pos hk
  have hp := hu.large_pair hm h hl
  have t := initial3 h
  obtain ⟨h1,h2⟩ := hu.last_gap hn hm h hp
  have h3 := hu.first_gap hn hm h hd he hp
  have h4 := ((hu.small_three hm).trans (hu.grow (by decide : 2 ≤ 127))).trans hp.le
  obtain ⟨h5,h6⟩ := t.large hn.ne' h4 h2 h3
  have hb := t.bpos
  have hs : U^127 < q.b^2 := by
    rw [sq]
    exact hp.trans_le (mul_le_mul_of_nonneg_right h.ab.le hb.le)
  refine ⟨h5,?_,?_⟩
  · intro hh
    have ha := (t.degenerate hk hh).trans ((le_abs_self _).trans hm)
    have hb' : q.b ≤ U^121 := by
      apply le_of_sq_le_sq _ (pow_nonneg hu.pos.le _)
      rw [← pow_mul,sq]
      have h7 := mul_cap (sq_nonneg n) (final3 h).cpos.le (small_bound hm) hd
      exact (mul_le_mul_of_nonneg_left h.bc.le hb.le).trans (h1.trans h7)
    have h7 := mul_cap t.pos.le hb.le (ha.trans (hu.cast_up (by decide : 1 ≤ 1))) hb'
    exact not_le.mpr hp (h7.trans (hu.grow (by decide)))
  · let e := invariant4 (k^2) q
    change q.a*e ≤ _
    have h7 : q.a*e*q.b^2 ≤ n^2*(n^2*q.d) := by
      change e*(q.a*q.b) ≤ n^2*q.c at h6
      linarith only [mul_le_mul_of_nonneg_right h6 hb.le,
        mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
    have h8 := mul_cap (sq_nonneg n) (final3 h).cpos.le (small_bound hm) hd
    have h9 := mul_cap (sq_nonneg n) (mul_nonneg (sq_nonneg n) (final3 h).cpos.le)
      (small_bound hm) h8
    apply le_of_mul_le_mul_right _ (pow_pos hu.pos 127)
    rw [← pow_add]
    exact (mul_le_mul_of_nonneg_left hs.le (mul_pos t.pos h5).le).trans
      (h7.trans (h9.trans (hu.grow (by decide))))

end Large
end D17
