module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperObjectwiseComparison
import Masullo.PartI.Chapter3.Periods.Analytic.CoverTaylorQData_Imports

/-!
# The unconditional cover-level Taylor comparison record `CoverTaylorQData`

Paper: Complete, Theorem I.3.5.3.2 (c3)–(c5), pp. 103–104, with BS Remark 16.16 (p. 113).

The objectwise comparison `coverTaylorQObjectwiseIso c Y U` is the composite of three arrows:
1. `periodCover_iso_rlim_periodDiagramCoherent` (Roos derived limit commutation),
2. `coherentHabiroToTaylorIso_taylorDiagram` (coherent Habiro-to-Taylor diagram isomorphism),
3. `taylorToQDiagramIso` (idempotent descent from Taylor to the q-crystalline diagram).

Each arrow is natural in refinements:
1. `periodCover_iso_rlim_periodDiagramCoherent_natural`,
2. `coherentHabiroToTaylorIso_taylorDiagram_natural`,
3. `taylorToQDiagramIso_natural`.

Pasting them with the naturality of the derived-limit contravariance
`coverDerivedLimitPull (Ainf c) r.reindex` gives `coverTaylorQObjectwiseIso_natural` and hence the
record `coverTaylorQData c : CoverTaylorQData c`, with no hypotheses.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory
open Masullo.Complete.BettiLattices FiniteAffines

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section Pasting

private theorem paste_cover {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (RU : C ⥤ E) (RV : D ⥤ E) (PW : C ⥤ D) (θ : RU ⟶ PW ⋙ RV)
    {a b : E} {PY MY QY : C} {PX MX QX : D}
    (pc : b ⟶ a) (AX : a ⟶ RV.obj PX) (AY : b ⟶ RU.obj PY)
    (ρ : PW.obj PY ⟶ PX) (HY : PY ⟶ MY) (TY : MY ⟶ QY) (HX : PX ⟶ MX) (TX : MX ⟶ QX)
    (t : PW.obj MY ⟶ MX) (q : PW.obj QY ⟶ QX)
    (h₁ : pc ≫ AX = AY ≫ θ.app PY ≫ RV.map ρ)
    (h₂ : PW.map HY ≫ t = ρ ≫ HX)
    (h₃ : PW.map TY ≫ q = t ≫ TX) :
    pc ≫ AX ≫ RV.map (HX ≫ TX) = (AY ≫ RU.map (HY ≫ TY)) ≫ θ.app QY ≫ RV.map q := by
  have h23 : ρ ≫ HX ≫ TX = PW.map (HY ≫ TY) ≫ q := by
    rw [← Category.assoc, ← h₂, Category.assoc, ← h₃, PW.map_comp, Category.assoc]
  have hn := θ.naturality (HY ≫ TY)
  dsimp only [Functor.comp_map] at hn
  rw [← Category.assoc pc, h₁, Category.assoc, Category.assoc, ← RV.map_comp, h23, RV.map_comp,
    ← Category.assoc (θ.app PY), ← hn, Category.assoc, Category.assoc]

end Pasting

section Assembly

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

/-- Paper: Complete Theorem I.3.5.3.2 (c3)–(c5), pp. 103–104; BS Remark 16.16, p. 113.
Refinement naturality of the objectwise cover-level Taylor comparison
`coverTaylorQObjectwiseIso`: it intertwines `periodCoverPull c f r` with the contravariance
`coverDerivedLimitPull (Ainf c) r.reindex` of the derived limit followed by the canonical
q-diagram pullback `qDiagramPullMap (.period c) f r`. -/
theorem coverTaylorQObjectwiseIso_natural
    {X Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory} (f : X ⟶ Y)
    {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj} (r : Refinement V U f.hom) :
    periodCoverPull c f r ≫ (coverTaylorQObjectwiseIso c X V).hom =
      (coverTaylorQObjectwiseIso c Y U).hom ≫
        (coverDerivedLimitPull (Ainf c) r.reindex).app (qDiagram (.period c) Y U) ≫
        (coverDerivedLimit V.intersections (Ainf c)).map (qDiagramPullMap (.period c) f r) := by
  rw [coverTaylorQObjectwiseIso_hom, coverTaylorQObjectwiseIso_hom]
  exact paste_cover _ _ _ (coverDerivedLimitPull (Ainf c) r.reindex) _ _ _ _ _ _ _ _ _ _
    (periodCover_iso_rlim_periodDiagramCoherent_natural c f r)
    (coherentHabiroToTaylorIso_taylorDiagram_natural c f r)
    (taylorToQDiagramIso_natural c f r)

/-- Paper: Complete Theorem I.3.5.3.2 (c3)–(c5), pp. 103–104; BS Remark 16.16, p. 113.
The cover-level Taylor comparison record, built with no hypotheses from
`coverTaylorQObjectwiseIso` and its refinement naturality. -/
@[expose] def coverTaylorQData : CoverTaylorQData c where
  iso := coverTaylorQObjectwiseIso c
  natural := coverTaylorQObjectwiseIso_natural c

/-- The isomorphism of `coverTaylorQData c` is `coverTaylorQObjectwiseIso c`. -/
theorem coverTaylorQData_iso (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
    (U : FiniteAffines Y.obj) :
    (coverTaylorQData c).iso Y U = coverTaylorQObjectwiseIso c Y U := by
  rfl

end Assembly

end Masullo.Foundations.PrismaticSite.AOmega

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory AlgebraicGeometry
open scoped NormedField Valued
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The proper integral comparison through a
cover, fed with the unconditional record `coverTaylorQData`, is the objectwise comparison
`properIntegralQOfIso` built from `coverTaylorQObjectwiseIso`. -/
theorem properIntegralQOfCover_eq_properIntegralQOfIso {N : ℕ+} {p : Nat.Primes}
    [Fact p.val.Prime] (d : PeriodData N p) {Z : Scheme.{0}} (g : Z ⟶ Base(N))
    (a : CoherentPrismaticAOmegaComparisonData (cyclo d)) (s : Smooth g) (h : IsProper g) :
    properIntegralQOfCover d g a (coverTaylorQData (cyclo d)) s h =
      properIntegralQOfIso d g a (coverTaylorQObjectwiseIso (cyclo d)) s h :=
  properIntegralQOfCover_eq_ofIso d g a (coverTaylorQData (cyclo d)) s h

end Masullo.Complete.BettiLattices.ProperBetaBMS57
