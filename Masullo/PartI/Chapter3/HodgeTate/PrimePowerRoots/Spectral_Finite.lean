module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagram
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
public import Mathlib.CategoryTheory.Adjunction.Additive
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.Spectral_Finite_Imports

/-! Complete Proposition I.3.1.4.2, p. 81. Flat base change on a finite poset. -/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction.FiniteLimits

open CategoryTheory Limits DerivedCategory HomologicalComplex
open Masullo.ADIV.Interpolation.HodgeTateSpectral

attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

-- Coinduction as in CoefficientComparison.DerivedLimits.Sections.
variable {A : Type} [CommRing A]

private theorem discreteProjective {S : Type} (D : Discrete S ⥤ ModuleCat.{0} A)
    (h : ∀ i, Projective (D.obj i)) : Projective D where
  factors {X Y} f p hp := by
    let g : D ⟶ X :=
      { app := fun i => Projective.factorThru (f.app i) (p.app i)
        naturality := by
          intro i j m
          obtain rfl : i = j := Discrete.ext (Discrete.eq_of_hom m)
          rw [Subsingleton.elim m (𝟙 _), D.map_id, X.map_id, Category.comp_id, Category.id_comp] }
    exact ⟨g, NatTrans.ext (funext fun i => Projective.factorThru_comp _ _)⟩

/-- Right Kan extension along a functor from a discrete category is exact.
After evaluation its left adjoint takes a projective to a family of
coproducts of that projective. -/
private theorem exactCoinduced {S : Type} {C : Type} [SmallCategory C]
    (d : Discrete S ⥤ C) (A : Type) [CommRing A]
    {R : (Discrete S ⥤ ModuleCat.{0} A) ⥤ (C ⥤ ModuleCat.{0} A)}
    (a : (Functor.whiskeringLeft _ _ _).obj d ⊣ R) : PreservesFiniteColimits R := by
  let := a.isRightAdjoint
  let := a.right_adjoint_additive
  have : R.PreservesEpimorphisms := by
    constructor
    intro X Y p hp
    rw [NatTrans.epi_iff_epi_app']
    intro W
    let L := evaluationLeftAdjoint (ModuleCat.{0} A) W ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{0} A)).obj d
    have : L.PreservesProjectiveObjects := by
      constructor
      intro P hP
      apply discreteProjective
      intro i
      exact inferInstanceAs (Projective (∐ fun _ : W ⟶ d.obj i => P))
    let h := Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects
      ((evaluationAdjunctionRight (ModuleCat.{0} A) W).comp a)
    exact h.preserves p
  have := R.preservesHomology_of_preservesEpis_and_kernels
  exact R.preservesFiniteColimits_of_preservesHomology

variable {I : Type} [Preorder I] [Fintype I]

private theorem coinduced (d : Discrete I ⥤ I) (N : Discrete I ⥤ ModuleCat.{0} A) :
    lim.rightAcyclic (d.ran.obj N) := by
  let R : (Discrete I ⥤ ModuleCat.{0} A) ⥤ _ := d.ran
  have : PreservesFiniteColimits R := exactCoinduced d A (d.ranAdjunction _)
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (d.ranAdjunction _)
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived lim _).mpr
  intro n hn
  let e := (Functor.rightDerivedIsoOfNatIso (d.ranCompLimIso (H := ModuleCat.{0} A)) n).app N
  exact IsZero.of_iso (lim.isZero_rightDerived_of_exact N n hn)
    ((Functor.rightDerivedCompIsoOfPreservesInjectiveObjects R lim N n).symm ≪≫ e)

@[instance_reducible] private def finite_arrows (d : Discrete I ⥤ I) (i : I) :
    FinCategory (StructuredArrow i d) := by
  have : Finite (StructuredArrow i d) := Finite.of_injective (fun x => x.right)
    (fun x y h => StructuredArrow.obj_ext x y h (Subsingleton.elim _ _))
  let := Fintype.ofFinite (StructuredArrow i d)
  have (X Y : StructuredArrow i d) : Subsingleton (X ⟶ Y) :=
    ⟨fun a b => StructuredArrow.hom_ext a b (Subsingleton.elim _ _)⟩
  exact ⟨inferInstance, fun _ _ => Fintype.ofFinite _⟩

variable {S : Type} [CommRing S]

/-- On a finite poset, a left exact change of coefficients takes injective
diagrams to limit-acyclic diagrams. -/
public theorem acyclic (U : ModuleCat.{0} S ⥤ ModuleCat.{0} A) [PreservesFiniteLimits U]
    (M : I ⥤ ModuleCat.{0} S) [Injective M] : lim.rightAcyclic (M ⋙ U) := by
  let T := lim (J := I) (C := ModuleCat.{0} A)
  let d : Discrete I ⥤ I := Discrete.functor id
  have : U.PreservesRightKanExtensions d := by
    intro N
    have h (i : I) : U.PreservesPointwiseRightKanExtensionAt N d i := by
      let := finite_arrows d i
      infer_instance
    infer_instance
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{0} S)).obj d
  have : F.Faithful := ⟨fun eq => NatTrans.ext (funext fun i =>
    NatTrans.congr_app eq (Discrete.mk i))⟩
  let a := d.ranAdjunction (ModuleCat.{0} S)
  have : Mono (a.unit.app M) := a.unit_mono_of_L_faithful M
  let V := (Functor.whiskeringRight I _ _).obj U
  let e := (Functor.ranCompIsoOfPreserves U d).app (d ⋙ M)
  have ha : T.rightAcyclic (V.obj (d.ran.obj (d ⋙ M))) :=
    T.rightAcyclic.prop_of_iso e.symm (coinduced d ((d ⋙ M) ⋙ U))
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mpr
  intro n hn
  let L := V ⋙ T.rightDerived n
  have hm : Mono (L.map (a.unit.app M)) := mono_of_mono_fac
    (show L.map (a.unit.app M) ≫ L.map (Injective.factorThru (𝟙 M) (a.unit.app M)) = 𝟙 _ by
      rw [← L.map_comp, Injective.comp_factorThru]
      exact L.map_id M)
  exact IsZero.of_mono (L.map (a.unit.app M))
    ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mp ha n hn)

local notation "upZ" => ComplexShape.up ℤ
local notation "eN" => ComplexShape.embeddingUpNat

private theorem compute {J : Type} [SmallCategory J] {B : Type} [CommRing B]
    (K : J ⥤ CochainComplex (ModuleCat.{0} B) ℕ) (L : CochainComplex (J ⥤ ModuleCat.{0} B) ℤ)
    [L.IsStrictlyGE 0] (ha : ∀ n, lim.rightAcyclic (L.X n))
    (e : Q.obj ((diagramComplex K).extend eN) ≅ Q.obj L) :
    Nonempty (derivedDiagram K ≅ Q.obj ((lim.mapHomologicalComplex upZ).obj L)) := by
  let T := lim (J := J) (C := ModuleCat.{0} B)
  have hb : CochainComplex.plus _ L := ⟨0, inferInstance⟩
  let P := (HomotopyCategory.Plus.quotient _).obj ⟨L, hb⟩
  have := T.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic P ha
  let a : diagramPlus K ≅ Plus.Qh.obj P :=
    Plus.ι.preimageIso (e ≪≫ (quotientCompQhIso _).symm.app L)
  exact ⟨Plus.ι.mapIso (T.rightDerivedFunctorPlus.mapIso a ≪≫
    (asIso (T.rightDerivedFunctorPlusUnith.app P)).symm) ≪≫ T.mapHomologicalComplexQhIso hb⟩

/-- Flat change of coefficients commutes with derived limits on a finite
poset. The extended injectives are retracts of coinduced diagrams. -/
public theorem base_change (f : S →+* A) (hf : f.Flat)
    (K : I ⥤ CochainComplex (ModuleCat.{0} S) ℕ) :
    Nonempty (derivedBaseChange f (derivedDiagram K) ≅
      derivedDiagram (K ⋙ (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℕ))) := by
  let U := ModuleCat.extendScalars.{0} f
  have : PreservesFiniteLimits U := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let V := (Functor.whiskeringRight I _ _).obj U
  let W := V.mapHomologicalComplex upZ
  obtain ⟨L, g, hg, hi, hb⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    ((diagramComplex K).extend eN) 0
  obtain ⟨a⟩ := compute K L (fun n => lim.rightAcyclic_of_injective (L.X n)) (asIso (Q.map g))
  let K' := K ⋙ U.mapHomologicalComplex (.up ℕ)
  let z : (diagramComplex K').extend eN ≅ W.obj ((diagramComplex K).extend eN) :=
    mapHomologicalComplexExtendIso V (diagramComplex K) eN
  have : CochainComplex.IsStrictlyGE (W.obj L) 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun n hn => V.map_isZero (L.isZero_of_isStrictlyGE 0 n hn)
  have : QuasiIso (W.map g) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro i
    have := (HomologicalComplex.quasiIso_iff_evaluation g).mp hg i
    exact HomologicalComplex.quasiIso_map_of_preservesHomology
      ((((evaluation I _).obj i).mapHomologicalComplex upZ).map g) U
  obtain ⟨b⟩ := compute K' (W.obj L) (fun n => acyclic U (L.X n))
    (Q.mapIso z ≪≫ asIso (Q.map (W.map g)))
  let c : lim ⋙ U ≅ V ⋙ lim := preservesLimitNatIso U
  exact ⟨(RingTheory.TorIndependence.flatDerivedExtensionScalarsIso f hf).app _ ≪≫
    U.mapDerivedCategory.mapIso a ≪≫ U.mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso ((NatIso.mapHomologicalComplex c upZ).app L) ≪≫ b.symm⟩

end Masullo.ADII.Hab.PrimePower.SpectralConstruction.FiniteLimits
