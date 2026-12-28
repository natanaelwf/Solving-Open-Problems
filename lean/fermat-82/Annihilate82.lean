import Rows82

/-! At each precision we use an exact determinant over the 2-adic integers. Induction from generation modulo doubling gives divisibility for all points. -/
noncomputable section
namespace F82
set_option maxHeartbeats 500000
variable {k n : ℕ}

def Lk (k : ℕ) : V2 → Z2 := ell (row k P) (row k Q) (row k R)
def val (k : ℕ) (A : Pt) := Lk k (row k A)
lemma val_add (hk : 0<k) (A C : Pt) :
    (2:Z2)^(2*k) ∣ val k (A+C) - (val k A + val k C) := by
  unfold val Lk;rw [←ell_add,←ell_sub]
  exact ell_dvd _ _ _ (fun i => row_add i hk A C)
lemma val_tor (hk : 0<k) {A : Pt} (ha : A+A=0) : val k A = 0 := by
  rw [val,row_kill hk ha,Lk,ell0]

lemma unadd {a b : Z2} (h : (2:Z2)^n ∣ a-b) (g : (2:Z2)^n ∣ b) :
    (2:Z2)^n ∣ a := by simpa only [sub_add_cancel] using dvd_add h g
lemma zero_back (hk : 0<k) (hn : n ≤ 2*k) {C : Pt} (hz : val k C = 0) :
    Back (fun A => (2:Z2)^n ∣ val k A) C := by
  intro A ha
  have h := val_add hk A C
  rw [hz,add_zero] at h
  simpa only [sub_sub_cancel] using dvd_sub ha ((pow_dvd_pow _ hn).trans h)

theorem annihilate (hk : 0<k) (hn : n ≤ 2*k) (A : Pt) : (2:Z2)^n ∣ val k A := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    refine modTwo (fun Z => (2:Z2)^(n+1) ∣ val k Z) (fun Z h => ?_) (fun Z => ?_)
      (zero_back hk hn (val_tor hk killT)) (zero_back hk hn (val_tor hk killU))
      (zero_back hk hn (ellP _ _ _)) (zero_back hk hn (ellQ _ _ _))
      (zero_back hk hn (ellR _ _ _)) A
    · rw [val_tor hk h];exact dvd_zero _
    apply unadd ((pow_dvd_pow _ hn).trans (val_add hk Z Z))
    rw [pow_succ',←two_mul];exact mul_dvd_mul_left _ (ih (by omega) Z)

lemma vanish (hk : 0<k) (hn : n ≤ 2*k) (A : Pt) (v : V2)
    (h : ∀ i, (2:O2)^n ∣ v i-row k A i) : (2:Z2)^n ∣ Lk k v := by
  apply unadd (b:=val k A) _ (annihilate hk hn A)
  unfold val Lk;rw [←ell_sub]
  exact ell_dvd _ _ _ h
end F82
