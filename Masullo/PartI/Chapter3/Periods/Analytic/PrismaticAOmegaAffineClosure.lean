module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLiterature
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.GlobalPeriodComparison

/-!
# Affine period comparison with BMS `AΩ` (Complete Theorem I.3.5.3.1)

Paper: Complete Theorem I.3.5.3.1, pp. 102–103 (citing BS Theorem 17.2).
Instantiates the canonical BS Theorem 17.2 comparison on smooth integral affine models
and composes it with `taylorQ c` and `firstComparison c`, yielding the functorial
equivalences `C_ℋ(A) ⊗^L_ℋ A_inf ≃ qΩ_A ⊗^L_{Ŝ} A_inf ≃ AΩ_{A_𝒪}` for all smooth
integral `ℤ`-algebras `A` and smooth integral algebra morphisms.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory GlobalComparison PullbackClosure IntegralQPeriod InvertMu
open EtaleKummerTower EnlargedKummer

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

/-- The canonical BS Theorem 17.2 affine comparison data on smooth integral algebras. -/
def prismaticAOmegaData : PrismaticAOmegaComparisonData c :=
  (bs_17_2_prismatic_aomega_comparison c).some

/-- Geometric formal-section pullbacks preserve identities on smooth integral algebras. -/
theorem formalSections_pullback_id (E : smoothZ.FullSubcategory) :
    PullbackClosure.formalSections_pullback c (smoothModel c E) (smoothModel c E)
      (smoothModelMap c (𝟙 E)) (smoothModelMap_over c (𝟙 E)) = 𝟙 _ :=
  (prismaticAOmegaData c).toIntegral.pullback_id E

/-- Geometric formal-section pullbacks respect composition of smooth integral algebra maps. -/
theorem formalSections_pullback_comp {E B R : smoothZ.FullSubcategory}
    (u : E ⟶ B) (v : B ⟶ R) :
    PullbackClosure.formalSections_pullback c (smoothModel c R) (smoothModel c E)
      (smoothModelMap c (u ≫ v)) (smoothModelMap_over c (u ≫ v)) =
    PullbackClosure.formalSections_pullback c (smoothModel c B) (smoothModel c E)
      (smoothModelMap c u) (smoothModelMap_over c u) ≫
    PullbackClosure.formalSections_pullback c (smoothModel c R) (smoothModel c B)
      (smoothModelMap c v) (smoothModelMap_over c v) :=
  (prismaticAOmegaData c).toIntegral.pullback_comp u v

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The BMS complex `AΩ_{A_𝒪}` as a functor
on smooth integral `ℤ`-algebras `A`, with morphisms given by the actual geometric
formal-section pullbacks `PullbackClosure.formalSections_pullback`. -/
@[expose] def formalAOmegaFunctor :
    smoothZ.FullSubcategory ⥤ DerivedCategory (ModuleCat.{1} (Ainf c)) where
  obj E := formalSections c (smoothModel c E)
  map {E B} u := PullbackClosure.formalSections_pullback c (smoothModel c B) (smoothModel c E)
    (smoothModelMap c u) (smoothModelMap_over c u)
  map_id := formalSections_pullback_id c
  map_comp := formalSections_pullback_comp c

/-- Paper: BS Theorem 17.2, p. 117; Complete Theorem I.3.5.3.1, p. 102.
Natural isomorphism `qSections (.period c) ≅ formalAOmegaFunctor c` on smooth integral algebras. -/
def qSiteToFormalAOmega : qSections (.period c) ≅ formalAOmegaFunctor c :=
  NatIso.ofComponents (prismaticAOmegaData c).iso (fun u => (prismaticAOmegaData c).natural u)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102 (second equivalence, functorial in `A`).
For every smooth integral `ℤ`-algebra `A`, the `(p, ξ)`-completed base change
`qΩ_A ⊗^L_{Ŝ} A_inf` (`taylorOverPeriod c`) is naturally equivalent to the BMS complex
`AΩ_{A_𝒪}` (`formalAOmegaFunctor c`), functorially in all smooth integral algebra morphisms. -/
def qOmegaToFormalAOmega : taylorOverPeriod c ≅ formalAOmegaFunctor c :=
  taylorQ c ≪≫ qSiteToFormalAOmega c

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Component equivalence
`qΩ_A ⊗^L_{Ŝ} A_inf ≃ AΩ_{A_𝒪}` at a smooth integral algebra `A`. -/
@[expose] def qOmegaToFormalAOmega_obj (E : smoothZ.FullSubcategory) :
    (taylorOverPeriod c).obj E ≅ formalSections c (smoothModel c E) :=
  (qOmegaToFormalAOmega c).app E

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Explicit naturality square of the
equivalence `qΩ_A ⊗^L_{Ŝ} A_inf ≃ AΩ_{A_𝒪}` for every morphism `u : E ⟶ B` of smooth
integral `ℤ`-algebras against the actual geometric pullback `formalSections_pullback`. -/
theorem qOmegaToFormalAOmega_natural {E B : smoothZ.FullSubcategory} (u : E ⟶ B) :
    (taylorOverPeriod c).map u ≫ (qOmegaToFormalAOmega_obj c B).hom =
      (qOmegaToFormalAOmega_obj c E).hom ≫
        PullbackClosure.formalSections_pullback c (smoothModel c B) (smoothModel c E)
          (smoothModelMap c u) (smoothModelMap_over c u) :=
  (qOmegaToFormalAOmega c).hom.naturality u

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Full functorial chain of equivalences
`C_ℋ(A) ⊗^L_ℋ A_inf ≃ qΩ_A ⊗^L_{Ŝ} A_inf ≃ AΩ_{A_𝒪}` across all smooth integral `ℤ`-algebras. -/
def habiroToFormalAOmega : habiroOverPeriod c ≅ formalAOmegaFunctor c :=
  firstComparison c ≪≫ qOmegaToFormalAOmega c

/-- Explicit naturality square of the composite equivalence `C_ℋ(A) ⊗^L_ℋ A_inf ≃ AΩ_{A_𝒪}`
for every morphism `u : E ⟶ B` of smooth integral `ℤ`-algebras. -/
theorem habiroToFormalAOmega_natural {E B : smoothZ.FullSubcategory} (u : E ⟶ B) :
    (habiroOverPeriod c).map u ≫ ((habiroToFormalAOmega c).app B).hom =
      ((habiroToFormalAOmega c).app E).hom ≫
        PullbackClosure.formalSections_pullback c (smoothModel c B) (smoothModel c E)
          (smoothModelMap c u) (smoothModelMap_over c u) :=
  (habiroToFormalAOmega c).hom.naturality u

/-- Compatibility of `qSiteToFormalAOmega` after μ-inversion with the explicit
q-crystalline → continuous Witt → pro-étale Čech comparison on every framed enlargement. -/
theorem qSiteToFormalAOmega_localized {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))] :
    (invertMu (periodMu c)).map ((qSiteToFormalAOmega c).app E).hom ≫
        (formalToProEtaleLocalized c E).hom =
      (invertMu (periodMu c)).map (directContinuous c F s ≫ periodCechToModel c F s) :=
  (prismaticAOmegaData c).localized_eq F s

end Masullo.Foundations.PrismaticSite.AOmega
