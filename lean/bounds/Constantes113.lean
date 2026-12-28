import Contagem113

/-! Comparison with N_d, M_d, L_d and C_d in Theorem 1.1. -/
namespace D113

def N (d : ℕ) := d^2 * 2^(13*d^2+2*d)
def M (d : ℕ) := (16*d+1)^d * 2^(6*d*2^d)
def L (d : ℕ) := 2^(82+75*d)
def C (d : ℕ) := N d + 2 + 8*M d + L d

lemma four_le (d : ℕ) : 4*d+1 ≤ 2^(3*d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ 3 d,pow_add]
    omega

lemma layer_bound (d : ℕ) : layer d ≤ 2^(3+3*d+3*d*d) := by
  have h : perBin d ≤ 2^(3+3*d) := by
    unfold perBin
    rw [pow_add]
    have ht : 0 < 2^(3*d) := by positivity
    omega
  unfold layer
  rw [pow_add _ (3+3*d),pow_mul _ (3*d)]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (four_le d) d)

lemma ranges_bound {d : ℕ} (h : 0 < d) : ranges d ≤ 2^(22+4*d) := by
  have hs : d^2 ≤ 2^(2*d) := by
    rw [Nat.mul_comm 2 d,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
  have ha : span d+1 ≤ 2^(19+2*d) := by
    unfold span
    rw [pow_add]
    have : 0 < 2^(2*d) := by positivity
    omega
  have hb : d+4+d^2 ≤ 2^(3+2*d) := by
    rw [pow_add]
    have hd : d ≤ d^2 := by nlinarith
    omega
  refine (Nat.mul_le_mul ha hb).trans ?_
  rw [←pow_add,show 19+2*d+(3+2*d)=22+4*d by ring]

lemma uniform_le_N {d : ℕ} (hd : 2 ≤ d) : uniform d ≤ N d := by
  have ha : low d ≤ 2^(13*d^2+2*d) :=
    Nat.pow_le_pow_right (by decide) (by nlinarith)
  have he : 3+3*d+3*d*d+(22+4*d) ≤ 13*d^2+2*d := by
    nlinarith [Nat.mul_le_mul_left d hd]
  have hb : layer d*ranges d ≤ 2^(13*d^2+2*d) := by
    refine (Nat.mul_le_mul (layer_bound d) (ranges_bound (by omega))).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) he
  apply (Nat.add_le_add ha hb).trans
  rw [← two_mul]
  exact Nat.mul_le_mul_right _ (by nlinarith : 2 ≤ d^2)

theorem uniform_le_C {d : ℕ} (hd : 0 < d) : uniform d ≤ C d := by
  by_cases he : 2 ≤ d
  · exact (uniform_le_N he).trans (by unfold C;omega)
  · have : d = 1 := by omega
    subst d
    decide

end D113
