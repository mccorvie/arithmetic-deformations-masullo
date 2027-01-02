module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_General
public import Masullo.AppendixA.PeriodComparison.GeometricBaseChange.BaseChange
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Moving the décalage source to the universe of the site

The telescope and the two-term Koszul resolution both commute with
raising the universe of modules. Thus the calculation on the small
continuous cochains can be used with a large derived target directly.
-/

noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Coefficient

open CategoryTheory CategoryTheory.Limits DerivedCategory Masullo.ADI.Scholze TauCeti

attribute [local instance] HasDerivedCategory.standard

variable {A : Type} [CommRing A]

local notation "L" => largeMod A
local notation "upZ" => ComplexShape.up ℤ

private theorem raiseComplete {M : ModuleCat.{0} A} {f : A}
    (h : TauCeti.IsDerivedComplete (Ideal.span {f}) M) :
    TauCeti.IsDerivedComplete (Ideal.span {largeUp A f}) ((largeMod A).obj M) := by
  rw [isDerivedComplete_span_singleton_iff] at h ⊢
  let e : (ℕ → M) ≃ (ℕ → (largeMod A).obj M) :=
    ⟨fun v n => ULift.up (v n), fun v n => (v n).down, fun _ => rfl, fun _ => rfl⟩
  have he : ⇑(telescope ((largeMod A).obj M) (largeUp A f)) =
      e ∘ telescope M f ∘ e.symm := by
    funext x n
    simp only [Function.comp_apply, telescope_apply]
    change _ = ULift.up (telescope M f (e.symm x) n)
    rw [telescope_apply]
    rfl
  rw [he]
  exact e.bijective.comp (h.comp e.symm.bijective)

private theorem raiseSeparated {M : ModuleCat.{0} A} {a : ℕ → A}
    (h : Separated a M) :
    Separated (fun n => largeUp A (a n)) ((largeMod A).obj M) := by
  rintro ⟨x⟩ hx
  exact congrArg ULift.up (h x fun n => congrArg ULift.down (hx n))

private def raisePair (X Y : ModuleCat.{0} A) :
    (((L).obj X) × ((L).obj Y)) →ₗ[LargeRing A] ((L).obj (ModuleCat.of A (X × Y))) where
  toFun z := ULift.up (z.1.down, z.2.down)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (K : CochainComplex (ModuleCat.{0} A) ℤ)

/-- The comparison on the two terms of the Koszul resolution. -/
private def raiseReduction (μ : A) :
    koszulModObj (largeUp A μ) (((L).mapHomologicalComplex upZ).obj K) ⟶
      ((L).mapHomologicalComplex upZ).obj (koszulModObj μ K) where
  f i := ConcreteCategory.ofHom (C := ModuleCat (LargeRing A)) (raisePair (K.X i) (K.X (i+1)))
  comm' := by
    rintro i _ rfl
    simp only [Functor.mapHomologicalComplex_obj_d, koszulModObj, CochainComplex.of_d]
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x⟩, ⟨y⟩⟩
    rfl

private def raiseReductionIso (μ : A) :
    koszulModObj (largeUp A μ) (((L).mapHomologicalComplex upZ).obj K) ≅
      ((L).mapHomologicalComplex upZ).obj (koszulModObj μ K) := by
  let g := raiseReduction K μ
  have (i : ℤ) : IsIso (g.f i) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (show ((ULift.{1} (K.X i) × ULift.{1} (K.X (i+1))) ≃
        ULift.{1} (K.X i × K.X (i+1))) from
      ⟨fun z => ULift.up (z.1.down,z.2.down), fun z => (ULift.up z.down.1, ULift.up z.down.2),
        fun _ => rfl, fun _ => rfl⟩).bijective
  have := HomologicalComplex.Hom.isIso_of_components g
  exact asIso g

private def raiseHomology (i : ℤ) :
    (homologyFunctor _ i).obj (Q.obj (((L).mapHomologicalComplex upZ).obj K)) ≅
      (L).obj ((homologyFunctor _ i).obj (Q.obj K)) :=
  (homologyFunctorFactors _ i).app _ ≪≫
    (K.sc i).mapHomologyIso L ≪≫ (L).mapIso ((homologyFunctorFactors _ i).app K).symm

private def raiseModHomology (μ : A) (i : ℤ) :
    (modHomology (largeUp A μ) i).obj (Q.obj (((L).mapHomologicalComplex upZ).obj K)) ≅
      (L).obj ((modHomology μ i).obj (Q.obj K)) :=
  (modHomologyFactors (largeUp A μ) i).app _ ≪≫
    (HomologicalComplex.homologyFunctor _ upZ i).mapIso (raiseReductionIso K μ) ≪≫
      ((koszulModObj μ K).sc i).mapHomologyIso L ≪≫
        (L).mapIso ((modHomologyFactors μ i).app K).symm

variable {Y : DerivedCategory (ModuleCat.{1} (LargeRing A))}

/-- Derived completeness survives the change of universe on cochains. -/
public theorem complete_raise (e : Y ≅ Q.obj (((L).mapHomologicalComplex upZ).obj K))
    {f : A} (h : completeCohomology f (Q.obj K)) :
    completeCohomology (largeUp A f) Y := by
  intro i
  let u := (homologyFunctor _ i).mapIso e ≪≫ raiseHomology K i
  exact (raiseComplete (h i)).of_linearEquiv u.symm.toLinearEquiv

/-- The common kernel condition passes to the larger coefficient ring. -/
public theorem separated_raise (e : Y ≅ Q.obj (((L).mapHomologicalComplex upZ).obj K))
    {μ : A} {a : ℕ → A} (h : ∀ i, Separated a ((modHomology μ i).obj (Q.obj K))) :
    ∀ i, Separated (fun n => largeUp A (a n)) ((modHomology (largeUp A μ) i).obj Y) := by
  intro i x hx
  let u := (modHomology (largeUp A μ) i).mapIso e ≪≫ raiseModHomology K μ i
  apply (ModuleCat.mono_iff_injective u.hom).mp inferInstance
  rw [map_zero]
  apply raiseSeparated (h i)
  intro n
  rw [← map_smul, hx, map_zero]

/-- Paper: BhattBMS Lemma 5.14 and Example 5.15. The source calculation
can be made in the original small module category even when the target
of the comparison comes from a large site. -/
public theorem isIso_of_smallSource
    (e : Y ≅ Q.obj (((L).mapHomologicalComplex upZ).obj K))
    (q : ℕ) (a : ℕ → A) (μ : A)
    (hrec : ∀ n, ∃ b, a n = ((q : A) + b * a (n+1)) * a (n+1)) (hdiv : a 0 ∣ μ)
    {Z : DerivedCategory (ModuleCat.{1} (LargeRing A))} (g : Y ⟶ Z)
    (hK : completeCohomology (q : A) (Q.obj K))
    (ht : ∀ i, Separated a ((modHomology μ i).obj (Q.obj K)))
    (hZ : completeCohomology (q : LargeRing A) Z)
    (ha : Almost q (fun n => largeUp A (a n)) g) :
    IsIso ((moduleLEta (largeUp A μ)).map g) := by
  refine isIso_of_separated q (fun n => largeUp A (a n)) (largeUp A μ) ?_
    (map_dvd (largeUp A) hdiv) g ?_ hZ ha (separated_raise K e ht)
  · intro n
    obtain ⟨b, hb⟩ := hrec n
    refine ⟨largeUp A b, ?_⟩
    simpa only [map_mul, map_add, map_natCast] using congrArg (largeUp A) hb
  · simpa only [map_natCast] using complete_raise K e hK

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Coefficient
