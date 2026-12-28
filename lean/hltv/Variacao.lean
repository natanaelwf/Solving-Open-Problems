import Tripla

/-! For entries affine in m, the first three coefficients have degrees at most 0, 1 and 2 in m. -/
noncomputable section
namespace HLTV
open Finset Polynomial Triple

def AffineEntry (x : ℕ → ℕ) : Prop := ∃ u v : ℕ, ∀ m : ℕ, x m = u + v*m

def Regular (P : ℕ → ℤ[X]) : Prop :=
  ∃ c d u e v w : ℤ, ∀ m : ℕ,
    trunc (P m) = ⟨c, d + u*m, e + v*m + w*(m:ℤ)^2⟩

namespace Regular

lemma fixed (P : ℤ[X]) : Regular (fun _ => P) := by
  refine ⟨P.coeff 0,P.coeff 1,0,P.coeff 2,0,0,?_⟩
  simp [trunc]

variable {P Q : ℕ → ℤ[X]}

lemma add (h : Regular P) (g : Regular Q) : Regular (fun m => P m + Q m) := by
  obtain ⟨c,d,u,e,v,w,h⟩ := h
  obtain ⟨a,b,r,f,s,t,g⟩ := g
  refine ⟨c+a,d+b,u+r,e+f,v+s,w+t,fun m => ?_⟩
  rw [trunc_add,h,g]
  ext <;> simp [plus] <;> ring

lemma neg (h : Regular P) : Regular (fun m => -P m) := by
  obtain ⟨c,d,u,e,v,w,h⟩ := h
  refine ⟨-c,-d,-u,-e,-v,-w,fun m => ?_⟩
  rw [trunc_neg,h]
  ext <;> simp [Triple.neg] <;> ring

lemma mul (h : Regular P) (g : Regular Q) : Regular (fun m => P m * Q m) := by
  obtain ⟨c,d,u,e,v,w,h⟩ := h
  obtain ⟨a,b,r,f,s,t,g⟩ := g
  refine ⟨c*a,c*b+d*a,c*r+u*a,c*f+d*b+e*a,c*s+d*r+u*b+v*a,c*t+u*r+w*a,fun m => ?_⟩
  rw [trunc_times,h,g]
  ext <;> simp [times] <;> ring

lemma total (f : ℕ → ℕ → ℤ[X]) (k : ℕ) (h : ∀ i < k, Regular (f i)) :
    Regular (fun m => ∑ i ∈ range k, f i m) := by
  induction k with
  | zero => simpa using fixed 0
  | succ k ih =>
    simp_rw [sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h k (by omega))

lemma linear {x : ℕ → ℕ} (h : AffineEntry x) :
    Regular (fun m => C (x m : ℤ)*X) := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨0,u,v,0,0,0,fun m => ?_⟩
  rw [trunc_scale,h]
  simp [trunc,scale,coeff_X]

lemma rising {x : ℕ → ℕ} (h : AffineEntry x) (k : ℕ) :
    Regular (fun m => rise (x m) k) := by
  induction k with
  | zero => exact fixed 1
  | succ k ih =>
    simp_rw [rise]
    exact ((linear h).add (fixed _)).mul ih

variable {a : ℕ → ℕ → ℕ}
lemma cap_affine (h : ∀ i, AffineEntry (fun m => a m i)) (k : ℕ) :
    AffineEntry (fun m => cap (a m) k) := by
  induction k with
  | zero => exact ⟨0,0,by simp⟩
  | succ k ih =>
    obtain ⟨u,v,h1⟩ := ih
    obtain ⟨c,d,h2⟩ := h k
    refine ⟨u+c,v+d,fun m => ?_⟩
    dsimp only at h1 h2 ⊢
    rw [cap_succ,h1,h2];ring

lemma cell (h : ∀ i, AffineEntry (fun m => a m i)) (k j : ℕ) :
    Regular (fun m => F (a m) k j) := by
  induction d : k+j using Nat.strong_induction_on generalizing k j with
  | h d ih =>
    conv => arg 1; ext m; rw [F_eq]
    by_cases hk : k = 0
    · simp only [hk,↓reduceIte]
      exact fixed _
    by_cases hj : j < k
    · simp only [hk,hj,↓reduceIte]
      apply neg
      apply total (fun i m => C (k.choose i:ℤ)*F (a m) i j)
      intro i hi
      exact (fixed _).mul (ih (i+j) (by omega) i j rfl)
    · simp only [hk,hj,↓reduceIte]
      apply neg
      apply total (fun i m => C (j.choose i:ℤ)*rise (cap (a m) k) (j-i)*F (a m) k i)
      intro i hi
      exact ((fixed _).mul (rising (cap_affine h k) _)).mul (ih (k+i) (by omega) k i rfl)

theorem scaled_regular (h : ∀ i, AffineEntry (fun m => a m i)) (n : ℕ) :
    Regular (fun m => scaled (a m) n) :=
  total (fun i m => C (n.choose i:ℤ) * F (a m) i n) (n+1)
    (fun i _ => (fixed _).mul (cell h i n))

end Regular
end HLTV
