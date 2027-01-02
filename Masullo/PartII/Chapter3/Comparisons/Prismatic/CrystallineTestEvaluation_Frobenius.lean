module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTestEvaluation_Strings
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineAdamsFrobenius_Site
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SiteSquare

/-!
# Frobenius on strings of prism tests

Paper: Complete Theorem II.3.8.2.1, p. 208. The structure morphisms give
semilinearity and the arrows in the test category give naturality.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic.CrystallineFlatAlgebra

open CategoryTheory Opposite TauCeti AlgebraicTopology HomologicalComplex
open Masullo.Foundations.PrismaticSite SectionModels Masullo.ADIV.PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard

universe u
variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} {Y : PadicFormalTarget P}
local notation "A" => P.obj.carrier
local notation "σ" => DeltaRing.frobenius l A
local notation "E" => deltaRings P Y
local notation "U" => toUnder P Y
local notation "F" => restrictAlgebras σ

/-- The Frobenius of a pointed test on its full ring. -/
@[expose] def testPhi (T : (Site P Y)ᵒᵖ) : (E).obj T →+* (E).obj T :=
  DeltaRing.frobenius l ((U).obj T).right.obj.carrier

theorem testPhi_natural {T S : (Site P Y)ᵒᵖ} (g : T ⟶ S) (x : (E).obj T) :
    ((E).map g).hom (testPhi T x) = testPhi S (((E).map g).hom x) :=
  ((U).map g).right.hom.map_frobenius x

local notation "Res" => ModuleCat.restrictScalars σ
local notation "K" => alternatingCofaceMapComplex (ModuleCat A)
local notation "mc" => CategoryTheory.Functor.mapHomologicalComplex (Res) (ComplexShape.up ℕ)

section Strings

variable {J : Type (u+1)} [SmallCategory J] (W : J ⥤ (Site P Y)ᵒᵖ)
local notation "𝒞" => replacement (W ⋙ E)

/-- Apply the last prism's Frobenius as a map of cosimplicial algebras
into the scalar restriction by the base Frobenius. -/
@[expose] def stringPhi : 𝒞 ⟶ 𝒞 ⋙ F where
  app b := ConcreteCategory.ofHom (C := CommAlgCat A)
    { toFun := fun x s => testPhi (W.obj (s.obj (Fin.last b.len))) (x s)
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun r => funext fun s =>
        (((U).obj (W.obj (s.obj (Fin.last b.len)))).hom.hom.map_frobenius r).symm }
  naturality a b θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    exact (testPhi_natural (W.map (s.map (homOfLE
      (Fin.le_last (θ.toOrderHom (Fin.last a.len)))))) (x (θ.toOrderHom.toFunctor ⋙ s))).symm

/-- The action on the alternating coface complex. -/
@[expose] def complexPhi :
    (K).obj (𝒞 ⋙ modules A) ⟶ (mc).obj ((K).obj (𝒞 ⋙ modules A)) :=
  (K).map (Functor.whiskerRight (stringPhi W) (modules A)) ≫
    (Masullo.ADIV.StringCobar.cofaceIso (Res) (𝒞 ⋙ modules A)).hom

/-- The semilinear action on the derived total. -/
@[expose] def totalPhi : (total A).obj 𝒞 ⟶
    (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj ((total A).obj 𝒞) :=
  act (Res) (complexPhi W)

end Strings

variable {I : Type u} [SmallCategory I] (V : I ⥤ (Site P Y)ᵒᵖ)
local notation "v" => indexDown I ⋙ V
local notation "allTests" => 𝟭 (Site P Y)ᵒᵖ

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Restriction to strings
commutes strictly with the semilinear Frobenius maps. -/
theorem evaluateTests_phi :
    evaluateTests V ≫ stringPhi (v) =
      stringPhi (allTests) ≫ Functor.whiskerRight (evaluateTests V) F := by
  apply NatTrans.ext
  funext b
  exact CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

theorem evaluateTests_totalPhi :
    (total A).map (evaluateTests V) ≫ totalPhi (v) =
      totalPhi (allTests) ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map
        ((total A).map (evaluateTests V)) := by
  let g := (K).map (Functor.whiskerRight (evaluateTests V) (modules A))
  refine (act_pre (Res) g (complexPhi (v))).trans (Eq.trans ?_
    (SiteSquare.act_post (Res) (complexPhi (allTests)) g).symm)
  apply congrArg (act (Res))
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The string action is the action on the lifted Roos complex under the
comparison that removes the lift at every vertex. -/
theorem roosToTotalIso_phi :
    (roosToTotalIso P Y).hom ≫ totalPhi (allTests) =
      act (ModuleCat.restrictScalars.{u+1} σ) (sectionFrobC P Y) ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (roosToTotalIso P Y).hom := by
  let g := (roosToTotalComplexIso P Y).hom
  refine (act_pre (Res) g (complexPhi (allTests))).trans (Eq.trans ?_
    (SiteSquare.act_post (Res) (sectionFrobC P Y) g).symm)
  apply congrArg (act (Res))
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Frobenius induced on prismatic sections by the flat algebra comparison. -/
@[expose] def inducedPhi (P : BP.{u} l) (Y : PadicFormalTarget P) :
    RGammaDelta P Y ⟶ (ModuleCat.restrictScalars.{u+1}
      (DeltaRing.frobenius l P.obj.carrier)).mapDerivedCategory.obj (RGammaDelta P Y) :=
  (toDelta P Y).inv ≫ totalPhi (𝟭 (Site P Y)ᵒᵖ) ≫
    (ModuleCat.restrictScalars.{u+1} (DeltaRing.frobenius l P.obj.carrier)).mapDerivedCategory.map
      (toDelta P Y).hom

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The Frobenius square on
sections, precomposed with the flat algebra identification. -/
theorem toDelta_evaluateDelta_phi :
    (toDelta P Y).hom ≫ evaluateDelta V ≫ totalPhi (v) =
      (toDelta P Y).hom ≫ inducedPhi P Y ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (evaluateDelta V) := by
  rw [← Category.assoc, toDelta_evaluateDelta, evaluateTests_totalPhi, inducedPhi,
    Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, ← Functor.map_comp,
    toDelta_evaluateDelta]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The Frobenius induced through the
flat algebra comparison agrees with the intrinsic prismatic Frobenius `deltaFrob`. -/
theorem inducedPhi_eq_deltaFrob (P : BP.{u} l) (X : PadicFormalTarget P) :
    inducedPhi P X = deltaFrob P X := by
  apply (cancel_epi (toDelta P X).hom).mp
  apply (cancel_epi (roosToTotalIso P X).hom).mp
  rw [inducedPhi, Iso.hom_inv_id_assoc, ← Category.assoc, roosToTotalIso_phi,
    Category.assoc, ← Functor.map_comp, toDelta_roos,
    ← Category.assoc (roosToTotalIso P X).hom, toDelta_roos, roosToDelta_hom]
  exact (sectionFrobC_deltaFrob P X).symm

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The Frobenius evaluation square
expressed directly in terms of `deltaFrob`. -/
theorem toDelta_evaluateDelta_deltaFrob {I : Type u} [SmallCategory I]
    (V : I ⥤ (Site P Y)ᵒᵖ) :
    (toDelta P Y).hom ≫ evaluateDelta V ≫ totalPhi (indexDown I ⋙ V) =
      (toDelta P Y).hom ≫ deltaFrob P Y ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (evaluateDelta V) := by
  rw [← inducedPhi_eq_deltaFrob]
  exact toDelta_evaluateDelta_phi V

end Masullo.ADIV.PrimeComparison.Prismatic.CrystallineFlatAlgebra
