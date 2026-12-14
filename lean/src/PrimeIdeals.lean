import PrimeDifference
import PrimeInstances
import PrimePerron
import PrimeTheta
import DistributionTransfer

namespace RootSieve
open Polynomial PrimeSeries

/-- The prime ideal estimate in the form needed for the sieve. Only ideals of prime
absolute norm occur in this sum. The implied constant may depend on the field and A. -/
theorem prime_ideals (K : Type) [Field K] [NumberField K] : BandQ1 (ideals K) := by
  obtain ⟨m⟩ := ideal_model K
  obtain ⟨m₀⟩ := PrimeSeries.ordinary
  apply ideals_band_of_psi K
  exact perron (scaled_le K) (difference m m₀ (by positivity))

theorem polynomial_distribution {f : ℤ[X]}
    (irr : Irreducible (f.map (Int.castRingHom ℚ))) (deg : 2 ≤ f.natDegree) :
    BandQ1 (fun p => (rootsAt f p).card) ∧ DenseChoices f :=
  distribution_of_ideals prime_ideals irr deg

end RootSieve
