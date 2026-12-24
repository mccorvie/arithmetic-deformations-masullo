module
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega
import Masullo.Foundations.PrismaticSite.SmallEnvelopesProof_Ring
/-!
# Empty formal models in the period comparison
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open CategoryTheory CategoryTheory.Limits Opposite TauCeti Masullo.Foundations.ChartSite
open ProEtale AnalyticSite AnalyticSite.AnalyticEtale

open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p) (R : smoothZ.FullSubcategory)

section Tests

variable [Subsingleton ((qTarget b).obj R)]

/-- A point from the zero model forces the residue to vanish. The
Frobenius containment and completeness then kill the test ring. -/
theorem zeroModel_test (E : ((qPoints b).obj (op R)).Elements) :
    Subsingleton E.obj.U.right.obj.carrier := by
  let := (qPointHom b (R := R) (E := E.obj) E.val).toRingHom.toAlgebra
  have hs : Subsingleton (E.obj.U.right.obj.carrier ⧸ E.obj.J) :=
    Module.subsingleton ((qTarget b).obj R) ((QTest.residues b).obj E.obj)
  have h : (1 : E.obj.U.right.obj.carrier) ∈ E.obj.J :=
    Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _)
  have hf := QCrys.mem_frobeniusPreimageIdeal.mp (E.obj.pair.frobenius h)
  rw [map_one] at hf
  have hc := Toric.complete E.obj.pair
  have ht := (Ideal.eq_top_iff_one _).mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr hf) :
    (1 : E.obj.U.right.obj.carrier) ∈ Ideal.span {(p.val : E.obj.U.right.obj.carrier)} ⊔
      Ideal.span {QCrys.qInteger (E.obj.U.hom.hom.toRingHom b.q) p.val})
  rw [Ideal.span_insert, ht] at hc
  exact hc.subsingleton

theorem zeroModel_sheaf : IsZero (qO b R) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  have := zeroModel_test b R (ULift.down X.unop.unop)
  have h : Subsingleton ((qO b R).obj.obj X) :=
    inferInstanceAs (Subsingleton (ULift.{1} (ULift.down X.unop.unop).obj.U.right.obj.carrier))
  exact (ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _

private theorem zeroDiagram {C : Type 1} [SmallCategory C] {A : Type 1} [CommRing A]
    (M : C ⥤ ModuleCat.{1} A) (h : IsZero M) : IsZero (diagramSections M) := by
  unfold diagramSections
  apply Functor.map_isZero
  apply Functor.map_isZero
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ObjectProperty.hom_ext
  exact (IsZero.iff_id_eq_zero _).mp ((CochainComplex.singleFunctor _ 0).map_isZero h)

theorem zeroModel_qSections : IsZero ((qSections b).obj R) := by
  rw [qSections_obj, lowerSections]
  apply Functor.map_isZero
  exact zeroDiagram _ ((sheafToPresheaf _ _).map_isZero (zeroModel_sheaf b R))

end Tests

variable (c : Cyclo p) [PeriodPair c]

/-- The generic Huber ring is zero, so there are no valuations. -/
theorem zeroModel_generic [Subsingleton ((qTarget (.period c)).obj R)] :
    IsEmpty (affineGeneric c R).obj := by
  refine ⟨fun x => ?_⟩
  let v := (affineGenericPoints c R x).val.valuation
  let A := ((qTarget (.period c)).obj R).carrier
  have : Subsingleton (GenericRing p.val A) := Module.subsingleton A _
  exact zero_ne_one ((map_zero v).symm.trans
    ((congrArg v (Subsingleton.elim _ _)).trans (map_one v)))

section Empty

private theorem emptyDerived {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (h : ∀ U, (⊥ : Sieve U) ∈ J U) (A : Type 1) [CommRing A]
    (K : DerivedCategory (Sheaf J (ModuleCat.{1} A))) : IsZero K := by
  refine IsZero.of_iso ?_ (DerivedCategory.Q.objObjPreimageIso K).symm
  apply Functor.map_isZero
  apply (IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex.Hom.ext
  funext i
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let P := (DerivedCategory.Q.objPreimage K).X i
  exact P.property.hom_ext ⟨⊥, h U.unop⟩ _ _ (fun a => False.elim a.hf)

variable {X : AdicSpace.{0}} [(adicFiniteEtale (toAdic X)).IsMultiplicative]
  [(adicFiniteEtale (toAdic X)).IsStableUnderBaseChange]

theorem empty_analyticAOmega [IsEmpty X.obj] (hx : X.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) : IsZero (adicAOmega hx c a) := by
  apply emptyDerived
  intro U
  rw [analyticTopology]
  exact (mem_topology hx).mpr fun x => isEmptyElim (U.π.hom.base x)

end Empty

open Analytification
open AlgebraicGeometry (Scheme Spec)
open scoped TensorProduct

/-- Every complex on an empty formal site vanishes, including AΩ. -/
theorem empty_formalAOmega {Y : Scheme.{0}}
    {π : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} [AlgebraicGeometry.IsSeparated π]
    (D : ModelCover π) [IsEmpty (formalSpace π)] : IsZero (AΩ_formal c D) :=
  emptyDerived _ (fun _ x => isEmptyElim x) _ _

local notation "O" => 𝒪[Cyclo.C c]

/-- The model before completion and its structure map. -/
@[expose] def frameModelMap : Spec (CommRingCat.of (O ⊗[ℤ] R.obj)) ⟶ Spec (CommRingCat.of O) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap O _))

theorem zeroModel_formalSpace [Subsingleton ((qTarget (.period c)).obj R)] :
    IsEmpty (formalSpace (frameModelMap R c)) := by
  let S := O ⊗[ℤ] R.obj
  let I := Ideal.span {(p.val : S)}
  have hs : Subsingleton (AdicCompletion I S) := ‹Subsingleton ((qTarget (.period c)).obj R)›
  have h : (1 : S) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have e := congrArg (AdicCompletion.evalOneₐ I) (Subsingleton.elim (1 : AdicCompletion I S) 0)
    rw [map_one, map_zero] at e
    rw [map_one]
    exact e
  refine ⟨fun x => ?_⟩
  have hx := (formalFibre_iff c (frameModelMap R c) x.val).mp x.property
  change algebraMap O S (p.val : O) ∈ (show PrimeSpectrum S from x.val).asIdeal at hx
  rw [map_natCast] at hx
  exact (show PrimeSpectrum S from x.val).isPrime.ne_top
    ((Ideal.eq_top_iff_one _).mpr (((Ideal.span_singleton_le_iff_mem _).mpr hx) h))

instance frameModelMap_separated : AlgebraicGeometry.IsSeparated (frameModelMap R c) := by
  rw [frameModelMap]
  infer_instance

theorem zeroModel_formalAOmega [Subsingleton ((qTarget (.period c)).obj R)]
    (D : ModelCover (frameModelMap R c)) : IsZero (AΩ_formal c D) := by
  have := zeroModel_formalSpace R c
  exact empty_formalAOmega c D

/-- Paper: Complete I.3.5.3.1, p. 102. For any zero-preserving sections
functor the comparison is invertible on the empty formal model. -/
theorem zeroModel_comparison [Subsingleton ((qTarget (.period c)).obj R)]
    (D : ModelCover (frameModelMap R c))
    (L : DerivedCategory (Sheaf (formalZariski (frameModelMap R c))
      (ModuleCat.{1} (ULift.{1} (Ainf c)))) ⥤ DerivedCategory (ModuleCat.{1} (Ainf c)))
    [L.PreservesZeroMorphisms] (f : ((qSections (.period c)).obj R) ⟶ L.obj (AΩ_formal c D)) :
    IsIso f := by
  have := zeroModel_formalSpace R c
  exact (zeroModel_qSections (.period c) R).isIso (L.map_isZero (empty_formalAOmega c D)) f

private theorem derived_preservesZero {C D H : Type*} [Category* C] [Category* D] [Category* H]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroMorphisms H]
    (L : C ⥤ D) [L.PreservesZeroMorphisms] (V : MorphismProperty C) [L.IsLocalization V]
    (G : C ⥤ H) [G.PreservesZeroMorphisms] (R : D ⥤ H)
    (α : G ⟶ L ⋙ R) [R.IsRightDerivedFunctor α V] : R.PreservesZeroMorphisms := by
  let z : R ⟶ R := {
    app := fun X => R.map (0 : X ⟶ X)
    naturality := fun X Y f => by rw [← R.map_comp, ← R.map_comp,comp_zero,zero_comp] }
  have hz : z = 0 := by
    apply Functor.rightDerived_ext R α V
    ext X
    change α.app X ≫ R.map (0 : L.obj X ⟶ L.obj X) = α.app X ≫ 0
    have h := α.naturality (0 : X ⟶ X)
    rw [Functor.comp_map,L.map_zero,G.map_zero,zero_comp] at h
    rw [comp_zero,h]
  constructor
  intro X Y
  have h : R.map (0 : Y ⟶ Y) = 0 := NatTrans.congr_app hz Y
  have he : (0 : X ⟶ Y) = (0 : X ⟶ Y) ≫ (0 : Y ⟶ Y) := comp_zero.symm
  exact (congrArg R.map he).trans (by rw [R.map_comp,h,comp_zero])

section Sections
open Stacks.DerivedFunctor

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  (A : Type 1) [CommRing A]

local instance zeroModelGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

/-- The total derived sections functor, with its zero preservation
available to the empty-site calculation. -/
@[expose] def frameGlobalSections : DerivedCategory (Sheaf J (ModuleCat.{1} A)) ⥤
    DerivedCategory (ModuleCat.{1} A) := by
  letI : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact totalRightDerived (sheafToPresheaf J _ ⋙ lim)

instance frameGlobalSections_zero : (frameGlobalSections J A).PreservesZeroMorphisms := by
  let : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  let G := sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim
  exact derived_preservesZero DerivedCategory.Qh
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
    (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (totalRightDerived G) ((homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh _)

end Sections

/-- The canonical comparison on the zero model, where the map is unique.
The target is the right derived global sections of the actual formal AΩ. -/
def zeroModelIso [Subsingleton ((qTarget (.period c)).obj R)]
    (D : ModelCover (frameModelMap R c)) :
    ((qSections (.period c)).obj R) ≅
    (frameGlobalSections (formalZariski (frameModelMap R c)) (ULift.{1} (Ainf c)) ⋙
      (ModuleCat.restrictScalars.{1}
        (ULift.ringEquiv (R := Ainf c)).symm.toRingHom).mapDerivedCategory).obj (AΩ_formal c D) := by
  have := zeroModel_formalSpace R c
  refine (zeroModel_qSections (.period c) R).iso ?_
  let V := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := Ainf c)).symm.toRingHom
  have hV : V.mapDerivedCategory.PreservesZeroMorphisms := by infer_instance
  exact V.mapDerivedCategory.map_isZero
    ((frameGlobalSections _ _).map_isZero (empty_formalAOmega c D))

/-- On the empty generic fibre, the unique arrow to analytic derived
global sections is also invertible. -/
def zeroModelAnalyticIso [Subsingleton ((qTarget (.period c)).obj R)]
    [(adicFiniteEtale (toAdic (affineGeneric c R))).IsMultiplicative]
    [(adicFiniteEtale (toAdic (affineGeneric c R))).IsStableUnderBaseChange]
    (a : O →+* adicPlus.obj (op (affineGeneric c R))) :
    let hx := affineGeneric_isLocallyNoetherianAnalytic c R
    ((qSections (.period c)).obj R) ≅
    (frameGlobalSections (EtaleSite (analyticData hx)) (ULift.{1} (Ainf c)) ⋙
      (ModuleCat.restrictScalars.{1}
        (ULift.ringEquiv (R := Ainf c)).symm.toRingHom).mapDerivedCategory).obj (adicAOmega hx c a) := by
  intro hx
  have := zeroModel_generic R c
  refine (zeroModel_qSections (.period c) R).iso ?_
  let V := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := Ainf c)).symm.toRingHom
  have hV : V.mapDerivedCategory.PreservesZeroMorphisms := by infer_instance
  exact V.mapDerivedCategory.map_isZero
    ((frameGlobalSections _ _).map_isZero (empty_analyticAOmega c hx a))

end Masullo.Foundations.PrismaticSite.AOmega
