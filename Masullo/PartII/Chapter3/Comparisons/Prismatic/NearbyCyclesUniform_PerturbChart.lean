module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PerturbRow
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Analytic

/-!
# Native equations for the final rational open of a completed chart
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
open CategoryTheory

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
variable {S T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

/-- The actual rational chart out of S can be presented by a row in A.
This preserves unique factorization for the entire target category of
complete plus rings, including targets with nontrivial zero divisors. -/
theorem perturb_chart {f : S ⟶ T} (hf : RationalChart (P := P) f)
    (A : Type u) [CommRing A] [Algebra A S]
    (hA : HenselianPair A (Ideal.span {(p : A)}))
    (hd : ∀ (n : ℕ) (x : S), ∃ a : A, (p : S)^n ∣ x - algebraMap A S a)
    (hr : ∀ (n : ℕ) (a : A), (p : S)^n ∣ algebraMap A S a → (p : A)^n ∣ a) :
    ∃ (n : ℕ) (b : Fin n → A) (d : A) (k : ℕ),
      (p : A)^k ∈ Ideal.span (insert d (Set.range b)) ∧
      (∀ i, f.hom (algebraMap A S d) ∣ f.hom (algebraMap A S (b i))) ∧
      ∀ (U : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p U →
        ∀ h : S ⟶ U, (∀ i, h.hom (algebraMap A S d) ∣ h.hom (algebraMap A S (b i))) →
          ∃! l : T ⟶ U, f ≫ l = h := by
  obtain ⟨ht, n, a, g, k, hk, hf', hu⟩ := hf
  obtain ⟨b, d, hb, _, _, he⟩ := perturb_row p hA hd hr hk
  refine ⟨n, b, d, k, hb, (he T ht.1 f.hom.toRingHom).mp hf', ?_⟩
  intro U hU h hh
  exact hu U hU h ((he U hU.1 h.hom.toRingHom).mpr hh)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
