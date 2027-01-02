module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ResolvedDiagram

/-!
# Integral estimates under left t-exact operations

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The functor in degree i sees the good upper truncation at i. The lower
truncation is needed only on the target of the free augmentation.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power

open CategoryTheory CategoryTheory.Limits Masullo.ADI.Scholze

variable {A : Type 1} [CommRing A] (t : A)
local notation "M" => (ModuleCat A : Type 2)

variable {D : Type 1} [SmallCategory D]
local notation "C" => CochainComplex (D ⥤ M) ℤ
local notation "Ev" => HomologicalComplex.complexOfFunctorsToFunctorToComplex
variable (K : CochainComplex (D ⥤ ModuleCat.{1} A) ℤ)

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable (F : DerivedCategory (D ⥤ ModuleCat.{1} A) ⥤ ModuleCat.{1} A) [F.Linear A]


/-- A functor that ignores the discarded degrees turns the two maps
into a factorization of a scalar endomorphism. -/
theorem factor_complex (b n : ℤ) [K.IsStrictlyGE b]
    (hF : ∀ L : C, IsIso (F.map (Q.map (L.ιTruncLE n)))) :
    powerFactor t (F.obj (Q.obj K)) (F.obj ((derivedEtaDiagram D t).obj (Q.obj K))) := by
  let f := augmentation K
  let g := (resolved K).ιTruncLE n
  have hf : QuasiIso f := augmentation_quasiIso K
  have hg : IsIso (F.map (Q.map g)) := hF _
  have ha : IsIso ((Q ⋙ F).map (g ≫ f)) := by
    rw [Functor.comp_map,Functor.map_comp,Functor.map_comp]
    infer_instance
  apply powerFactor_iso t (Iso.refl _) (F.mapIso (resolvedIso t K))
  refine powerFactor_from t (n-b+3).toNat ((Q ⋙ F).map (g ≫ f))
    ((Q ⋙ F).map (upper t n g)) ((Q ⋙ F).map (lower t b f)) ?_
  rw [← Functor.map_comp,upper_lower,Functor.map_smul]

/-- The estimate holds for every bounded below derived object. -/
theorem factor_derived (U : DerivedCategory (D ⥤ ModuleCat.{1} A))
    (b n : ℤ) [U.IsGE b] (hF : ∀ L : C, IsIso (F.map (Q.map (L.ιTruncLE n)))) :
    powerFactor t (F.obj U) (F.obj ((derivedEtaDiagram D t).obj U)) := by
  obtain ⟨L,hL,⟨e⟩⟩ := exists_iso_Q_obj_of_isGE U b
  exact powerFactor_iso t (F.mapIso e) ((derivedEtaDiagram D t ⋙ F).mapIso e.symm)
    (factor_complex t L F b n hF)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power
