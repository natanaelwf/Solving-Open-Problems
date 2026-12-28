import Tamanho113
import Perda113

noncomputable section
namespace D113.Trio
open ATG44 Erdos364 NumberField Real OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {E : Type} [Field E] [NumberField E] {H : ℝ}
  {P : Trio E} {S : Selector E} {p : Nat.Primes}
  (σ : E →+* ℂ_[p]) (J : Jet ℂ_[p] ℂ_[p])

def Seen (P : Trio E) (S : Selector E) : Prop :=
  ∀ ψ ∉ S.bad, ψ P.a = P.a ∧ ψ P.b = P.b ∧ ψ P.c = P.c ∧ ψ P.x = P.x ∧
    ψ P.r = P.r ∧ ψ P.y = P.y ∧ ψ P.z = P.z

lemma Seen.smooth [IsGalois ℚ E] (hs : P.Seen S) (h : P.Small H) {ρ : ℝ}
    (hρ : ρ ≤ ‖σ S.den‖) : (P.map σ).Smooth J ρ :=
  ⟨(S.control σ J h.a.1 (fun ψ hψ => (hs ψ hψ).1)).mono hρ,
   (S.control σ J h.b.1 (fun ψ hψ => (hs ψ hψ).2.1)).mono hρ,
   (S.control σ J h.c.1 (fun ψ hψ => (hs ψ hψ).2.2.1)).mono hρ,
   (S.control σ J h.x (fun ψ hψ => (hs ψ hψ).2.2.2.1)).mono hρ,
   (S.control σ J h.r (fun ψ hψ => (hs ψ hψ).2.2.2.2.1)).mono hρ,
   (S.control σ J h.y (fun ψ hψ => (hs ψ hψ).2.2.2.2.2.1)).mono hρ,
   (S.control σ J h.z (fun ψ hψ => (hs ψ hψ).2.2.2.2.2.2)).mono hρ⟩

lemma pair_loss {x y : E} {ρ : ℝ} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (h : ρ ≤ ‖σ (x*y)‖) : ρ ≤ ‖σ x‖ ∧ ρ ≤ ‖σ y‖ := by
  rw [map_mul,norm_mul] at h
  exact ⟨h.trans (mul_small (norm_nonneg _) (atFinite σ hy)),
    h.trans (small_mul (atFinite σ hx) (norm_nonneg _))⟩

namespace Cover
variable [IsGalois ℚ E] (Y : P.Cover)

lemma local_budget (hs : P.Seen S) (h : P.Small H) {N : ℕ} (hn : 0<N) (hd : 12 ∣ N)
    (he : ‖(N:ℂ_[p])‖ ≤ ‖σ (Y.factor S)‖) : (Y.map σ).Budget J ‖(N:ℂ_[p])‖ := by
  have h4 : IsIntegral ℤ (4:E) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=E) 4)
  have hi := h4.mul (h.s Y).1
  have hj := h4.mul (h.t Y).1
  have hk := h4.mul h.B.1
  obtain ⟨h₃,hD⟩ := pair_loss σ (((S.int_den.mul hi).mul hj).mul hk) (h.D.1.pow 2) he
  obtain ⟨h₂,hB⟩ := pair_loss σ ((S.int_den.mul hi).mul hj) hk h₃
  obtain ⟨h₁,ht⟩ := pair_loss σ (S.int_den.mul hi) hj h₂
  obtain ⟨h₀,hs'⟩ := pair_loss σ S.int_den hi h₁
  rw [map_pow] at hD
  rw [map_mul,map_ofNat] at hs' ht hB
  refine ⟨norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn.ne'),nat_norm _ _,hs.smooth σ J h h₀,
    hs',ht,?_,?_,?_⟩
  · rwa [map_B]
  · rwa [map_D]
  · simpa using (dvd_norm (K:=ℂ_[p]) hd)

lemma certify (hs : P.Seen S) (h : P.Small H) (hb : ∀ φ ∈ S.bad, Box (2*H) (S.b φ)) :
    ∃ X : Point E, X.w = Y.w ∧ X.Certified ∧ log X.loss ≤ 48+160*(deg E:ℝ)^2*H := by
  obtain ⟨N,hn,hd,hlog,hl⟩ := pack (Y.factor_bound S h hb) (Y.factor_ne S)
  refine ⟨Y.point N hn hd,rfl,?_,?_⟩
  · intro p σ J
    have hq := Y.local_budget σ J hs h hn hd (hl σ)
    apply hq.valid (X:=(Y.point N hn hd).map σ) rfl
    change ‖((N^4:ℕ):ℂ_[p])‖ = _
    rw [Nat.cast_pow,norm_pow]
  · change log ((N^4:ℕ):ℝ) ≤ _
    rw [Nat.cast_pow,log_pow]
    push_cast
    linarith only [hlog]

end Cover
end D113.Trio
