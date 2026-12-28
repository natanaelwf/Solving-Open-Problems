import PrimeMertens
import UniformSpectral
import Tamanho44

/-! Unconditional instance of the spectral inequality. -/
namespace ATG44
open Erdos364.Relative

theorem spectral : FlatInequality :=
  uniform_of_primes split12_result inert12_result

theorem log_d (P : Params) {d : ℕ} (hu : d*P.v ≤ P.u) :
    Real.log d ≤ 96 * Real.log P.loss + 2521 :=
  P.size_bound spectral hu

end ATG44
