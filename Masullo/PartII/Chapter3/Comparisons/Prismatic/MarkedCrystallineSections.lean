module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineSections_Levels
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SectionTower

/-!
# Derived sections of the marked diagram are crystalline sections

Complete, Theorem II.3.8.2.1, pp. 208–209, and II.3.7.1.2, pp. 202–204.

Let `M` be a choice of marked Adams diagonals on all charts of a smooth `f : X → Spec (A/I)`.
The derived limit `M.sections K` of the one diagram `M.fibre` over
`DiagonalChart f × SimplexCategory` is isomorphic in the derived category of `S`-modules
to the crystalline sections of the special fibre of `f`. The isomorphism respects the
projections to every precision `pⁿ⁺¹`, where it is `M.sectionTowerIso` followed
by `pdSectionCrystallineIso`.

Scope: the isomorphism in the limit is obtained by comparing two Milnor triangles, so it is not
asserted to be unique or canonical. The maps at finite levels, the projections and the transitions
are specified. The marked diagram is not compared here with sections of a prismatic site.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open Crystalline Opposite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
attribute [local instance] HasDerivedCategory.standard products crystallineBaseFactPrime

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation:max "res" r:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars r)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))

namespace MarkedFamily

variable [Smooth f] (M : MarkedFamily p N f)

section Completed

variable (p N f) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The completed ordinary PD envelopes on all charts
and simplices, as a diagram of `S`-modules. -/
@[expose] def completedModules : DiagonalChart f × SimplexCategory ⥤ ModuleCat.{u} S :=
  completedPDAlgebras p N f ⋙ forget₂ (CommAlgCat S) (AlgCat S) ⋙ forget₂ _ (ModuleCat S)

/-- The identification `M.fibreIso` on underlying `S`-modules. -/
@[expose] def fibreModuleIso : M.fibreModules ≅ completedModules p N f :=
  Functor.isoWhiskerRight M.fibreIso (forget₂ (CommAlgCat S) (AlgCat S) ⋙ forget₂ _ (ModuleCat S))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The derived sections of the marked diagram and
of the completed ordinary PD envelopes, over all charts and simplices. This isomorphism
is induced by `M.fibreIso` and does not use the tower. -/
@[expose] def sectionsCompletedIso (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution (completedModules p N f)) : M.sections K ≅ largeSections L :=
  largeIso M.fibreModuleIso K L

end Completed

section Crystalline

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The tower of derived sections of the marked terms
modulo `pⁿ⁺¹` is the tower of finite crystalline sections of the special fibre. -/
@[expose] def sectionCrystallineIso
    (H : ∀ n : ℕ, InjectiveResolution (M.quotientModules (n+1)))
    (J : ∀ n : ℕ, InjectiveResolution (PD (n+1))) :
    letI := crystallineBaseAlgebra p N
    M.sectionTower H ≅ CrystallineTower.tower p γ special :=
  letI := crystallineBaseAlgebra p N
  M.sectionTowerIso H J ≪≫ pdSectionCrystallineIso p f N J

/-- At every precision the comparison is the identification with ordinary PD sections, followed
by `pdSectionCrystallineIso`. -/
theorem sectionCrystallineIso_app
    (H : ∀ n : ℕ, InjectiveResolution (M.quotientModules (n+1)))
    (J : ∀ n : ℕ, InjectiveResolution (PD (n+1))) (n : ℕ) :
    letI := crystallineBaseAlgebra p N
    (M.sectionCrystallineIso H J).hom.app (op n) =
      (res (red (n+1))).map (M.levelSectionIso n (H n) (J n)).hom ≫
        (pdSectionCrystallineIso p f N J).hom.app (op n) := rfl

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For every marked family the derived sections
`RΓ(DiagonalChart f × SimplexCategory, M.fibre)` are isomorphic over `S` to the crystalline
sections of the special fibre. On the projections to all precisions the isomorphism is
`sectionCrystallineIso`. All resolutions are arbitrary. -/
theorem sections_crystalline (K : InjectiveResolution M.fibreModules)
    (H : ∀ n : ℕ, InjectiveResolution (M.quotientModules (n+1)))
    (J : ∀ n : ℕ, InjectiveResolution (PD (n+1))) :
    letI := crystallineBaseAlgebra p N
    ∃ e : M.sections K ≅ crystallineSections p γ special (Ideal.mem_span_singleton_self _),
      ∀ n, e.hom ≫ leg p γ special n =
        M.sectionLeg n K (H n) ≫ (M.sectionCrystallineIso H J).hom.app (op n) := by
  let := crystallineBaseAlgebra p N
  exact milnor_compare_sequence _ (transition p γ special) _ (leg p γ special)
    (M.sectionCrystallineIso H J) (M.sections_milnor K H) (milnor p γ special)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The comparison for one chosen resolution of the
marked diagram. -/
theorem sections_crystalline_nonempty :
    letI := crystallineBaseAlgebra p N
    Nonempty (M.sections M.fibreResolution ≅
      crystallineSections p γ special (Ideal.mem_span_singleton_self _)) := by
  obtain ⟨e, _⟩ := M.sections_crystalline M.fibreResolution M.quotientResolution (pdResolution p f N)
  exact ⟨e⟩

end Crystalline

end MarkedFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
