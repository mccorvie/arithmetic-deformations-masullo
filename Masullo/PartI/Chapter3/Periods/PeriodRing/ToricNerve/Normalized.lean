module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Comparison
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodNormalization.Cochains

/-! Complete I.3.5.3.1, p. 102. Comparison of the normalized
Čech–Alexander complexes over D_p and A_inf. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory Limits ModuleCat TauCeti Hab.PeriodNormalization
open PeriodEnvelope hiding complete

local notation "W" => Functor.whiskeringRight SimplexCategory Chart _

private def normalizeChange {R A : Type} [CommRing R] [CommRing A]
    (F : Chart ⥤ ModuleCat.{0} R) (G : ModuleCat.{0} R ⥤ ModuleCat.{0} A)
    [G.Additive] (H : Chart ⥤ ModuleCat.{0} A) (e : F ⋙ G ≅ H) :
    ((W).obj F ⋙ moduleNormalization R) ⋙ G.mapHomologicalComplex (.up ℕ) ≅
      (W).obj H ⋙ moduleNormalization A :=
  Functor.isoWhiskerLeft ((W).obj F) (moduleNormalizationIso G) ≪≫
    Functor.isoWhiskerRight ((W).mapIso e) (moduleNormalization A)

variable (p : Nat.Primes)
local instance factNormalized : Fact p.val.Prime := ⟨p.property⟩
local notation "Dp" => PowerSeries ℤ_[p.val]
variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
  [Fact ¬IsUnit (p.val : valuationRing C)]
  [IsAdicComplete (Ideal.span {(p.val : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p.val)
local notation "Ainf" => WittVector p.val (PreTilt (valuationRing C) p.val)
local notation "ξ(" e ")" => xi p.val C ε e
local notation "β(" e ")" => periodPadicBase p.val C ε e
local notation "I(" e ")" => Ideal.span {(p.val : Ainf), ξ(e)}

/-- Normalized cochains of the actual completed prime factors. -/
@[expose] def primeCochains :
    CosimplicialObject Chart ⥤ CochainComplex (ModuleCat.{0} Dp) ℕ :=
  (W).obj (prime p ⋙ modules Dp) ⋙ moduleNormalization Dp

/-- Normalized cochains of the q-PD envelopes over A_inf. -/
@[expose] def periodCochains (hε : IsRootSystem p.val C ε) :
    CosimplicialObject Chart ⥤ CochainComplex (ModuleCat.{0} Ainf) ℕ :=
  (W).obj (period p C ε hε ⋙ modules Ainf) ⋙ moduleNormalization Ainf

local notation "G(" e ")" => (extendScalars β(e) ⋙ complete I(e))

/-- Paper: Complete I.3.5.3.1, p. 102. Termwise completed extension of
the normalized prime factors identifies naturally with the normalized
period envelopes, including all the Čech–Alexander diagrams. -/
def normalizedComparison (hε : IsRootSystem p.val C ε) :
    primeCochains p ⋙ (G(hε)).mapHomologicalComplex (.up ℕ) ≅ periodCochains p C ε hε :=
  by
  have : (extendScalars.{0,0,0} β(hε)).IsLeftAdjoint :=
    (extendRestrictScalarsAdj β(hε)).isLeftAdjoint
  have : PreservesBinaryBiproducts (extendScalars.{0,0,0} β(hε)) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (extendScalars.{0,0,0} β(hε)).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  exact normalizeChange (prime p ⋙ modules Dp) G(hε) (period p C ε hε ⋙ modules Ainf)
    (comparison p C ε hε)

local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
variable {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R'] {e k : ℕ}
    {U : ToricPresentation e R} {V : ToricPresentation k R'}

/-- The square for a map of special fibres, computed on the labelled
substitutions before taking any colimit over the labels. -/
theorem normalizedComparison_substitution (hε : IsRootSystem p.val C ε)
    (q : Equations U) (s : Equations V)
    (f : red(R) →+* red(R')) (v : Fin e → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) :
    ((G(hε)).mapHomologicalComplex (.up ℕ)).map
        ((primeCochains p).map (substitution q s f v hv)) ≫
      (normalizedComparison p C ε hε).hom.app (cech s) =
      (normalizedComparison p C ε hε).hom.app (cech q) ≫
        (periodCochains p C ε hε).map (substitution q s f v hv) :=
  (normalizedComparison p C ε hε).hom.naturality (substitution q s f v hv)

/-- On ambient terms `normalizedComparison` is the image of the inclusion followed by
`comparison`. -/
theorem normalizedComparison_inclusion (hε : IsRootSystem p.val C ε)
    (X : CosimplicialObject Chart) (n : ℕ) :
    ((normalizedComparison p C ε hε).hom.app X).f n ≫
        inclusion (X ⋙ period p C ε hε ⋙ modules Ainf) n =
      (extendScalars β(hε) ⋙ complete I(hε)).map (inclusion (X ⋙ prime p ⋙ modules Dp) n) ≫
        (comparison p C ε hε).hom.app (X.obj (SimplexCategory.mk n)) := by
  have : (extendScalars.{0,0,0} β(hε)).IsLeftAdjoint :=
    (extendRestrictScalarsAdj β(hε)).isLeftAdjoint
  have : PreservesBinaryBiproducts (extendScalars.{0,0,0} β(hε)) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (extendScalars.{0,0,0} β(hε)).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (normalizedMap_inclusion _ n)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (moduleNormalizationIso_inclusion _ _ n))))

end Masullo.ADII.Scholze.ToricNerve
