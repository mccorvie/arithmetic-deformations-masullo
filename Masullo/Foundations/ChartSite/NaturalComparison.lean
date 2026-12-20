module

public import Masullo.Foundations.ChartSite.Cohomology
-- The unification hint for (F ⋙ G).obj is needed in RestrictionLift.projections.
public import Mathlib.CategoryTheory.Limits.Indization.LocallySmall
import Masullo.Foundations.ChartSite.FibreAcyclicity
import Masullo.Foundations.ChartSite.Zariski
import Masullo.GeneralBases.Sec5
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
import StacksFrontier.Homology.DerivedCategory.InverseSystem.MittagLefflerDerivedVanishing
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

/-!
# Naturality of the comparison with the derived limit

Generic form of Complete, Part II, Lemma II.2.1.2.1, p. 159, for an index category
`(C × Δ) × ℕ+ᵒᵈ` and a diagram `D` of `A`-algebras on it. The lemma promises a *natural*
equivalence between the cohomology of the site and the derived limit over `C` of the complexes
`Tot(lim_r D (c, [•], r))`.

The comparison is chosen simultaneously for all diagrams `D` with surjective transitions in the
precision (`SurjectivePrecision`) and is required to commute with the pullback along every change of
diagrams (`PresentationRestriction`). Such a change arises from a functor `U : C' ⥤ C` and an
isomorphism of the restricted diagram with `D'` (`presentationRestriction_of_iso`). The objectwise
statement `siteCohomology_iso_derivedLimit` follows.

Reconstruction: the manuscript does not specify the category in which "natural" is meant. The
formulation below is the project's: a morphism of diagrams on resolutions that induces the given
maps at every whole chart and every normalized degree (`RestrictionLift`,
`PresentationRestriction`).
-/

public section
noncomputable section

namespace Masullo.Foundations.ChartSite

open AlgebraicGeometry CategoryTheory Opposite Limits

universe u v w w'

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasSheafifyModule

variable {A : Type u} [CommRing A]

section Precision

variable {C : Type v} [Category.{u} C] (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. "The transition maps are surjective": the map from
precision `r + 1` to precision `r` is surjective for every `c` and every cosimplicial degree. This
is what identifies the derived limit over `r` with the ordinary one. -/
@[expose] def SurjectivePrecision : Prop :=
  ∀ (c : C) (a : SimplexCategory) (r : ℕ+), Function.Surjective
    (D.map (show ((c, a), OrderDual.toDual (r + 1)) ⟶ ((c, a), OrderDual.toDual r) from
      ((𝟙 c, 𝟙 a), homOfLE (PNat.lt_add_right r 1).le)))

end Precision

/-- Reconstruction: reindexing on injective resolutions along a functor `v : T ⥤ S` of diagrams,
including the map induced on the limits (the naturality datum of Lemma II.2.1.2.1, p. 159). It
consists of a map `base` of the diagrams on the given complexes, resolutions `i : K → I`,
`j : L → J` by injectives, a lift of `base` to the resolutions (`lift`, compatible with the
differentials and with `i`, `j`), the induced map `sections` of the limits, and the induced map
`pull` on the right derived functors, which is compatible with the unit. -/
structure RestrictionLift
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] [EnoughInjectives D]
    {S : Type w} {T : Type w'} [Category.{u} S] [Category.{u} T]
    [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
    (P : C ⥤ S ⥤ ModuleCat.{u} A) (P' : D ⥤ T ⥤ ModuleCat.{u} A)
    [(P ⋙ lim).Additive] [(P' ⋙ lim).Additive] (v : T ⥤ S)
    (K : CochainComplex.Plus C) (L : CochainComplex.Plus D) where
  base (n : ℤ) : v ⋙ P.obj (K.obj.X n) ⟶ P'.obj (L.obj.X n)
  base_chain (m n : ℤ) : Functor.whiskerLeft v (P.map (K.obj.d m n)) ≫ base n =
    base m ≫ P'.map (L.obj.d m n)
  I : CochainComplex.Plus C
  J : CochainComplex.Plus D
  i : K ⟶ I
  j : L ⟶ J
  qi : QuasiIso i.hom
  qj : QuasiIso j.hom
  injI (n : ℤ) : Injective (I.obj.X n)
  injJ (n : ℤ) : Injective (J.obj.X n)
  lift (n : ℤ) : v ⋙ P.obj (I.obj.X n) ⟶ P'.obj (J.obj.X n)
  chain (m n : ℤ) : Functor.whiskerLeft v (P.map (I.obj.d m n)) ≫ lift n =
    lift m ≫ P'.map (J.obj.d m n)
  square (n : ℤ) : Functor.whiskerLeft v (P.map (i.hom.f n)) ≫ lift n =
    base n ≫ P'.map (j.hom.f n)
  sections : (P ⋙ lim).mapCochainComplexPlus.obj I ⟶ (P' ⋙ lim).mapCochainComplexPlus.obj J
  projections (n : ℤ) (t : T) : sections.hom.f n ≫ limit.π (P'.obj (J.obj.X n)) t =
    limit.π (P.obj (I.obj.X n)) (v.obj t) ≫ (lift n).app t
  pull : (P ⋙ lim).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ⟶
    (P' ⋙ lim).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj L)
  invertible : IsIso ((P ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i))
  computes : letI := invertible
    (P ⋙ lim).rightDerivedFunctorPlusUnit.app I ≫
      inv ((P ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i)) ≫ pull ≫
      (P' ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map j) =
    DerivedCategory.Plus.Q.map sections ≫ (P' ⋙ lim).rightDerivedFunctorPlusUnit.app J

section ZeroAt

variable {I : Type v} [Category.{u} I] [EssentiallySmall.{u} I] (D : I ⥤ CommAlgCat.{u} A)

/-- Reconstruction: the value in `D i` of a section in degree zero of the structure complex over the
whole chart `T_i`. -/
@[expose] def zeroAt (i : I) :
    ((structureComplex D).obj.X 0).obj.obj (op (EtaleChart.whole D i)) ⟶ (levelModules D).obj i :=
  (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (EtaleChart.structureSheaf D)).hom.hom.app _ ≫
    EtaleChart.sectionsWhole D i

end ZeroAt

section Lifts

variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  [EnoughInjectives B] [EnoughInjectives E]
  {S : Type w} {T : Type w'} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
  (P : B ⥤ S ⥤ ModuleCat.{u} A) (P' : E ⥤ T ⥤ ModuleCat.{u} A)
  [(P ⋙ lim).Additive] [(P' ⋙ lim).Additive] (v : T ⥤ S)
  (F : B ⥤ E) [F.Additive] [F.PreservesHomology]
  (η : P ⋙ (Functor.whiskeringLeft _ _ _).obj v ⟶ F ⋙ P')

private def csnc323_sections :
    P ⋙ lim ⟶ F ⋙ P' ⋙ lim where
  app X := limit.pre (P.obj X) v ≫ lim.map (η.app X)
  naturality X Y f := by
    have h : Functor.whiskerLeft v (P.map f) ≫ η.app Y =
        η.app X ≫ P'.map (F.map f) := η.naturality f
    dsimp only [Functor.comp_map]
    rw [Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp,
      ← Category.assoc, limit.map_pre, Category.assoc]

/-- Resolve the source first, then resolve its image under the exact functor.
The composite through that image resolves the target and gives a strictly commuting square. -/
private theorem csnc323_resolutions (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
    (k : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj) :
    ∃ (I : CochainComplex.Plus (InjectiveObject B)) (J : CochainComplex.Plus (InjectiveObject E))
      (i : K ⟶ (InjectiveObject.ι B).mapCochainComplexPlus.obj I)
      (j : L ⟶ (InjectiveObject.ι E).mapCochainComplexPlus.obj J)
      (l : F.mapCochainComplexPlus.obj ((InjectiveObject.ι B).mapCochainComplexPlus.obj I) ⟶
        (InjectiveObject.ι E).mapCochainComplexPlus.obj J),
      QuasiIso i.hom ∧ QuasiIso j.hom ∧
        k.hom ≫ j.hom = (F.mapHomologicalComplex _).map i.hom ≫ l.hom := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism B).RightResolution K))
  let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ I := r.w
  have hi : QuasiIso i.hom := r.hw
  obtain ⟨s⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism E).RightResolution (F.mapCochainComplexPlus.obj I)))
  let J := (InjectiveObject.ι E).mapCochainComplexPlus.obj s.X₁
  let l : F.mapCochainComplexPlus.obj I ⟶ J := s.w
  have hl : QuasiIso l.hom := s.hw
  let j : L ⟶ J := ObjectProperty.homMk
    (k.inv ≫ (F.mapHomologicalComplex _).map i.hom ≫ l.hom)
  have hj : QuasiIso j.hom := by
    dsimp only [j, ObjectProperty.homMk_hom]
    infer_instance
  exact ⟨r.X₁, s.X₁, i, j, l, hi, hj, k.hom_inv_id_assoc _⟩

/-- Pass from an isomorphism of complexes after reindexing to a restriction on resolutions. -/
private theorem csnc323_lift (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
    (k : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj) :
    ∃ t : RestrictionLift P P' v K L, ∀ n, t.base n =
      η.app (K.obj.X n) ≫ P'.map (k.hom.f n) := by
  obtain ⟨R, S', i, j, l₀, hi, hj, h⟩ := csnc323_resolutions F K L k
  let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj R
  let J := (InjectiveObject.ι E).mapCochainComplexPlus.obj S'
  let l : F.mapCochainComplexPlus.obj I ⟶ J := l₀
  have hi' : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  have hj' : IsIso (DerivedCategory.Plus.Q.map j) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso E) _ hj
  let a : (P ⋙ lim).mapCochainComplexPlus.obj I ⟶ (P' ⋙ lim).mapCochainComplexPlus.obj J :=
    (csnc323_sections P P' v F η).mapCochainComplexPlus.app I ≫
      (P' ⋙ lim).mapCochainComplexPlus.map l
  have nat {X Y : B} (f : X ⟶ Y) : Functor.whiskerLeft v (P.map f) ≫ η.app Y =
      η.app X ≫ P'.map (F.map f) := η.naturality f
  refine ⟨{
    base := fun n => η.app _ ≫ P'.map (k.hom.f n)
    base_chain := fun m n => ?_
    I := I, J := J, i := i, j := j, qi := hi, qj := hj
    injI := fun n => (R.obj.X n).property
    injJ := fun n => (S'.obj.X n).property
    lift := fun n => η.app _ ≫ P'.map (l.hom.f n)
    chain := fun m n => ?_
    square := fun n => ?_
    sections := a
    projections := fun n t => ?_
    pull := (P ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) ≫
      inv ((P ⋙ lim).rightDerivedFunctorPlusUnit.app I) ≫ DerivedCategory.Plus.Q.map a ≫
      (P' ⋙ lim).rightDerivedFunctorPlusUnit.app J ≫
      inv ((P' ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map j))
    invertible := inferInstance
    computes := by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc] }, fun _ => rfl⟩
  · rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp]
    exact congrArg (fun g => η.app _ ≫ P'.map g) (k.hom.comm m n).symm
  · rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp]
    exact congrArg (fun g => η.app _ ≫ P'.map g) (l.hom.comm m n).symm
  · rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp]
    exact congrArg (fun g => η.app _ ≫ P'.map g) (congrArg (fun g => g.f n) h.symm)
  · suffices ((limit.pre (P.obj (I.obj.X n)) v ≫ lim.map (η.app (I.obj.X n))) ≫
        lim.map (P'.map (l.hom.f n))) ≫ limit.π (P'.obj (J.obj.X n)) t =
        limit.π (P.obj (I.obj.X n)) (v.obj t) ≫
          (η.app (I.obj.X n) ≫ P'.map (l.hom.f n)).app t from this
    simp only [Category.assoc, limit.map_π, limit.map_π_assoc, limit.pre_π_assoc, NatTrans.comp_app]

end Lifts

section Sheaves

private theorem csnc323_single {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (F : B ⥤ E) [F.Additive] (X : B) (Y : E) (e : F.obj X ≅ Y) :
    ∃ k : (F.mapCochainComplexPlus.obj (inDegreeZero X)).obj ≅ (inDegreeZero Y).obj,
      k.hom.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom =
        F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫ e.hom := by
  let p : ∀ n, F.obj ((inDegreeZero X).obj.X n) ≅ (inDegreeZero Y).obj.X n := fun n =>
    if h : n = 0 then
      F.mapIso (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 X n h) ≪≫ e ≪≫
        (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 Y n h).symm
    else (F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X n h)).iso
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Y n h)
  refine ⟨HomologicalComplex.Hom.isoOfComponents p ?_, ?_⟩
  · intro i j h
    have hx : (inDegreeZero X).obj.d i j = 0 :=
      HomologicalComplex.single_obj_d (.up ℤ) 0 X i j
    have hy : (inDegreeZero Y).obj.d i j = 0 :=
      HomologicalComplex.single_obj_d (.up ℤ) 0 Y i j
    suffices (p i).hom ≫ (inDegreeZero Y).obj.d i j =
        F.map ((inDegreeZero X).obj.d i j) ≫ (p j).hom from this
    rw [hx, hy, F.map_zero, comp_zero, zero_comp]
  · let x := HomologicalComplex.singleObjXSelf (.up ℤ) 0 X
    let y := HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y
    suffices (F.map x.hom ≫ e.hom ≫ y.inv) ≫ y.hom = F.map x.hom ≫ e.hom from this
    rw [Category.assoc, Category.assoc, y.inv_hom_id, Category.comp_id]

variable {S T : Type*} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]

/-- Sheafify after reindexing. Cocontinuity makes the right Kan extension a sheaf,
so this functor is a left adjoint. Sheafification also preserves finite limits. -/
private theorem csnc323_site (J : GrothendieckTopology S) (K : GrothendieckTopology T)
    (V : T ⥤ S) [V.IsCocontinuous K J] (X : Sheaf J (ModuleCat.{u} A))
    (Y : Sheaf K (ModuleCat.{u} A)) (e : V.op ⋙ X.obj ≅ Y.obj) :
    ∃ t : RestrictionLift (sheafToPresheaf J _) (sheafToPresheaf K _) V.op
        (inDegreeZero X) (inDegreeZero Y),
      t.base 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom.hom =
        Functor.whiskerLeft V.op (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom.hom ≫
          e.hom := by
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj V.op
  let F := sheafToPresheaf J _ ⋙ W ⋙ presheafToSheaf K _
  have : ∀ G : Tᵒᵖ ⥤ ModuleCat.{u} A, V.op.HasPointwiseRightKanExtension G :=
    fun G Z => inferInstanceAs (HasLimit (StructuredArrow.proj Z V.op ⋙ G))
  let adj : F ⊣ V.sheafPushforwardCocontinuous (ModuleCat.{u} A) K J :=
    ((V.op.ranAdjunction _).comp (sheafificationAdjunction K _)).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf J _) (Functor.FullyFaithful.id _)
      (Iso.refl _) (Iso.refl _)
  have : F.IsLeftAdjoint := adj.isLeftAdjoint
  have : PreservesFiniteLimits F := by dsimp only [F, W]; infer_instance
  have : F.Additive := by dsimp only [F, W]; infer_instance
  let η : sheafToPresheaf J _ ⋙ W ⟶ F ⋙ sheafToPresheaf K _ :=
    { app := fun Z => toSheafify K (V.op ⋙ Z.obj)
      naturality := fun _ _ f => toSheafify_naturality K (Functor.whiskerLeft V.op f.hom) }
  have : IsIso (η.app X) := isIso_toSheafify K ((Presheaf.isSheaf_of_iso_iff e).2 Y.property)
  let b : F.obj X ≅ Y := (fullyFaithfulSheafToPresheaf K _).preimageIso
    ((asIso (η.app X)).symm ≪≫ e)
  obtain ⟨k, hk⟩ := csnc323_single F X Y b
  obtain ⟨t, ht⟩ := csnc323_lift (sheafToPresheaf J _) (sheafToPresheaf K _) V.op F η
    (inDegreeZero X) (inDegreeZero Y) k
  refine ⟨t, ?_⟩
  let P := sheafToPresheaf K (ModuleCat.{u} A)
  let f : (inDegreeZero X).obj.X 0 ⟶ X := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom
  have hn : Functor.whiskerLeft V.op f.hom ≫ η.app X = η.app _ ≫ P.map (F.map f) :=
    η.naturality f
  have hb : η.app X ≫ P.map b.hom = e.hom := by
    suffices η.app X ≫ (inv (η.app X) ≫ e.hom) = e.hom from this
    rw [IsIso.hom_inv_id_assoc]
  let g : (inDegreeZero Y).obj.X 0 ⟶ Y := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom
  let d : F.obj ((inDegreeZero X).obj.X 0) ⟶ (inDegreeZero Y).obj.X 0 := k.hom.f 0
  have hd : d ≫ g = F.map f ≫ b.hom := hk
  rw [ht]
  suffices (η.app _ ≫ P.map d) ≫ P.map g =
      Functor.whiskerLeft V.op f.hom ≫ e.hom from this
  rw [Category.assoc, ← P.map_comp, hd, P.map_comp, ← Category.assoc, ← hn,
    Category.assoc, hb]

end Sheaves

section ChartTransport

variable {I I' : Type v} [Category.{u} I] [Category.{u} I']
  {D : I ⥤ CommAlgCat.{u} A} {D' : I' ⥤ CommAlgCat.{u} A}
  (U : I' ⥤ I) (α : U ⋙ D ≅ D')

private def csnc323_ring (i : I') : CommRingCat.of (D.obj (U.obj i)) ≅
    CommRingCat.of (D'.obj i) :=
  (forget₂ (CommAlgCat.{u} A) CommRingCat).mapIso (α.app i)

private theorem csnc323_ring_nat {i j : I'} (f : i ⟶ j) :
    (csnc323_ring U α i).hom ≫ CommRingCat.ofHom (D'.map f).hom.toRingHom =
      CommRingCat.ofHom (D.map (U.map f)).hom.toRingHom ≫ (csnc323_ring U α j).hom :=
  congrArg (forget₂ (CommAlgCat.{u} A) CommRingCat).map (α.hom.naturality f).symm

private theorem csnc323_etale {R S T : CommRingCat.{u}} (f : Spec R ⟶ Spec S)
    (hf : Etale f) (e : T ≅ S) : Etale (f ≫ Spec.map e.hom) := by
  have : IsIso (Spec.map e.hom) := ⟨Spec.map e.inv,
    by rw [← Spec.map_comp, e.inv_hom_id, Spec.map_id],
    by rw [← Spec.map_comp, e.hom_inv_id, Spec.map_id]⟩
  infer_instance

private def csnc323_obj (Y : EtaleChart D') : EtaleChart D :=
  ⟨U.obj Y.index, @Scheme.AffineEtale.mk _ _ _
    (csnc323_etale Y.W.hom Y.W.prop (csnc323_ring U α Y.index))⟩

/-- Change the base by the scheme isomorphism and keep the affine source of each chart. -/
private def csnc323_charts : EtaleChart D' ⥤ EtaleChart D where
  obj := csnc323_obj U α
  map {X Y} f := ⟨U.map f.indices, f.pullback, by
    have h : chartSchemeMap D' f.indices ≫ Spec.map (csnc323_ring U α Y.index).hom =
        Spec.map (csnc323_ring U α X.index).hom ≫ chartSchemeMap D (U.map f.indices) :=
      (Spec.map_comp _ _).symm.trans ((congrArg Spec.map (csnc323_ring_nat U α f.indices)).trans
        (Spec.map_comp _ _))
    suffices Spec.map f.pullback ≫ Y.W.hom ≫ Spec.map (csnc323_ring U α Y.index).hom =
        (X.W.hom ≫ Spec.map (csnc323_ring U α X.index).hom) ≫
          chartSchemeMap D (U.map f.indices) from this
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) f.w).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)))⟩
  map_id _ := EtaleChart.Hom.ext (U.map_id _) rfl
  map_comp _ _ := EtaleChart.Hom.ext (U.map_comp _ _) rfl

private def csnc323_whole (i : I') :
    (csnc323_charts U α).obj (.whole D' i) ≅ EtaleChart.whole D (U.obj i) where
  hom := ⟨𝟙 _, (csnc323_ring U α i).hom, by
    erw [chartSchemeMap_id, Category.comp_id]⟩
  inv := ⟨𝟙 _, (csnc323_ring U α i).inv, by
    erw [chartSchemeMap_id, Category.comp_id]
    suffices Spec.map (csnc323_ring U α i).inv ≫ 𝟙 _ ≫ Spec.map (csnc323_ring U α i).hom =
        𝟙 _ from this
    rw [Category.id_comp, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]⟩
  hom_inv_id := EtaleChart.Hom.ext (Category.id_comp _) (Iso.inv_hom_id _)
  inv_hom_id := EtaleChart.Hom.ext (Category.id_comp _) (Iso.hom_inv_id _)

private theorem csnc323_coherent {i j : I'} (b : i ⟶ j) :
    (csnc323_charts U α).map (EtaleChart.wholeMap D' b) ≫ (csnc323_whole U α i).hom =
      (csnc323_whole U α j).hom ≫ EtaleChart.wholeMap D (U.map b) :=
  EtaleChart.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    (csnc323_ring_nat U α b)

private theorem csnc323_cocontinuous :
    (csnc323_charts U α).IsCocontinuous (EtaleChart.topology D') (EtaleChart.topology D) where
  cover_lift {Y S} h := by
    intro x
    let Z := (csnc323_charts U α).obj Y
    obtain ⟨W, v, hv, hx⟩ := (EtaleChart.mem_topology Z S).mp h x
    have : Etale Z.W.hom := Z.W.prop
    have : Etale (Spec.map v.left.unop ≫ Z.W.hom) := by
      rw [EtaleChart.affineEtale_w]
      exact W.prop
    have hvv : Etale (Spec.map v.left.unop) := Etale.of_comp _ Z.W.hom
    let W' : (chartScheme D' Y.index).AffineEtale :=
      @Scheme.AffineEtale.mk _ _ _ (@Etale.etale_comp _ _ _ _ Y.W.hom hvv Y.W.prop)
    let v' : W' ⟶ Y.W := MorphismProperty.CostructuredArrow.homMk v.left trivial rfl
    refine ⟨W', v', ?_, hx⟩
    let g : (csnc323_charts U α).obj ⟨Y.index, W'⟩ ⟶ ⟨Z.index, W⟩ :=
      ⟨𝟙 _, 𝟙 _, by
        erw [Spec.map_id, Category.id_comp, chartSchemeMap_id, Category.comp_id]
        suffices W.hom = (Spec.map v.left.unop ≫ Y.W.hom) ≫
            Spec.map (csnc323_ring U α Y.index).hom from this
        exact (EtaleChart.affineEtale_w v).symm.trans (Category.assoc _ _ _).symm⟩
    have he : (csnc323_charts U α).map (Y.vertical v') = g ≫ Z.vertical v :=
      EtaleChart.Hom.ext ((U.map_id _).trans (Category.id_comp _).symm) (Category.comp_id _).symm
    exact (congrArg (fun f => S f) he).mpr (S.downward_closed hv g)

private theorem csnc323_scalars (Y : EtaleChart D') :
    EtaleChart.scalars D ((csnc323_charts U α).obj Y) = EtaleChart.scalars D' Y := by
  have h : Spec.preimage ((csnc323_charts U α).obj Y).W.hom =
      (csnc323_ring U α Y.index).hom ≫ Spec.preimage Y.W.hom := by
    exact (Spec.preimage_comp Y.W.hom (Spec.map (csnc323_ring U α Y.index).hom)).trans
      (congrArg (· ≫ Spec.preimage Y.W.hom) (Spec.preimage_map _))
  refine RingHom.ext fun a => ?_
  exact (ConcreteCategory.congr_hom h (algebraMap A _ a)).trans
    (congrArg (Spec.preimage Y.W.hom).hom ((α.hom.app Y.index).hom.commutes a))

private def csnc323_scalarIso (R : CommRingCat.{u}) (φ ψ : A →+* R) (h : φ = ψ) :
    (ModuleCat.restrictScalars φ).obj (ModuleCat.of R R) ≅
      (ModuleCat.restrictScalars ψ).obj (ModuleCat.of R R) where
  hom := ModuleCat.ofHom (X := (ModuleCat.restrictScalars φ).obj (ModuleCat.of R R))
    (Y := (ModuleCat.restrictScalars ψ).obj (ModuleCat.of R R))
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a (x : R) => congrArg (fun t : R => t * x) (RingHom.congr_fun h a) }
  inv := ModuleCat.ofHom (X := (ModuleCat.restrictScalars ψ).obj (ModuleCat.of R R))
    (Y := (ModuleCat.restrictScalars φ).obj (ModuleCat.of R R))
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a (x : R) => congrArg (fun t : R => t * x) (RingHom.congr_fun h.symm a) }
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private def csnc323_functions :
    (csnc323_charts U α).op ⋙ (EtaleChart.structureSheaf D).obj ≅
      (EtaleChart.structureSheaf D').obj :=
  NatIso.ofComponents (fun Y => csnc323_scalarIso Y.unop.W.left.unop _ _
    (csnc323_scalars U α Y.unop)) (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

end ChartTransport

section Reindex

private theorem csnc323_extend {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (F : B ⥤ E) [F.Additive] (K : CochainComplex B ℕ) (L : CochainComplex E ℕ)
    (p : ∀ n, F.obj (K.X n) ≅ L.X n)
    (hp : ∀ n, (p n).hom ≫ L.d n (n+1) = F.map (K.d n (n+1)) ≫ (p (n+1)).hom) :
    ∃ k : (F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat) ≅
        L.extend ComplexShape.embeddingUpNat,
      ∀ a : ℕ, k.hom.f a ≫ (L.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom =
        F.map (K.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom ≫ (p a).hom := by
  let e := ComplexShape.embeddingUpNat
  let t : ∀ n : ℤ, F.obj ((K.extend e).X n) ≅ (L.extend e).X n := fun n =>
    if h : 0 ≤ n then
      F.mapIso (K.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)) ≪≫ p n.toNat ≪≫
        (L.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)).symm
    else (F.map_isZero (K.isZero_extend_X e n (fun i => by
      simp only [e, ComplexShape.embeddingUpNat_f]; omega))).iso
        (L.isZero_extend_X e n (fun i => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))
  have ht (a : ℕ) : t a = F.mapIso (K.extendXIso e (i := a) rfl) ≪≫ p a ≪≫
      (L.extendXIso e (i := a) rfl).symm := by
    dsimp only [t]
    rw [dite_eq_left (Int.natCast_nonneg a)]
    rfl
  refine ⟨HomologicalComplex.Hom.isoOfComponents t ?_, ?_⟩
  · intro i j hij
    suffices (t i).hom ≫ (L.extend e).d i j =
        F.map ((K.extend e).d i j) ≫ (t j).hom from this
    by_cases h : 0 ≤ i
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨_, (Int.toNat_of_nonneg h).symm⟩
      have hj : j = ((n+1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Eq.symm hij
      erw [hj, ht, ht, K.extend_d_eq e (i := n) (j := n+1) rfl rfl,
        L.extend_d_eq e (i := n) (j := n+1) rfl rfl]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
        Category.assoc, Iso.inv_hom_id_assoc]
      rw [Iso.inv_hom_id_map_assoc, ← Category.assoc (p n).hom, hp, Category.assoc]
    · exact (F.map_isZero (K.isZero_extend_X e i
        (fun a => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))).eq_of_src _ _
  · intro a
    suffices (t a).hom ≫ (L.extendXIso e (i := a) rfl).hom =
        F.map (K.extendXIso e (i := a) rfl).hom ≫ (p a).hom from this
    rw [ht]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  (U : C' ⥤ C) (M : C ⥤ CosimplicialObject (ModuleCat.{u} A))
  (N : C' ⥤ CosimplicialObject (ModuleCat.{u} A)) (β : U ⋙ M ≅ N)

private def csnc323_norm (n : ℕ) :
    U ⋙ (normalizedCochains M).X n ≅ (normalizedCochains N).X n :=
  NatIso.ofComponents (fun c =>
    { hom := ModuleCat.ofHom (((β.hom.app c).app (.mk n)).hom.restrict (normMap_mem _ n))
      inv := ModuleCat.ofHom (((β.inv.app c).app (.mk n)).hom.restrict (normMap_mem _ n))
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (congrArg (fun f => f.app (.mk n)) (β.hom_inv_id_app c)) x.val))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (congrArg (fun f => f.app (.mk n)) (β.inv_hom_id_app c)) x.val)) })
    (fun f => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      (ConcreteCategory.congr_hom (congrArg (fun g => g.app (.mk n)) (β.hom.naturality f)) x.val)))

private theorem csnc323_norm_d (n : ℕ) :
    (csnc323_norm U M N β n).hom ≫ (normalizedCochains N).d n (n+1) =
      Functor.whiskerLeft U ((normalizedCochains M).d n (n+1)) ≫
        (csnc323_norm U M N β (n+1)).hom := by
  dsimp only [normalizedCochains, CochainComplex.of]
  rw [CochainComplex.of_d, CochainComplex.of_d]
  exact NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (normMap_cofaceSum (β.hom.app c) n x.val).symm))

end Reindex

section CechLift

variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  {D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  {D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  (U : C' ⥤ C) (α : (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ) ⋙ D ≅ D')

private def csnc323_levels :
    (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ) ⋙ levelModules D ≅ levelModules D' :=
  Functor.isoWhiskerRight α
    (forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ _ (ModuleCat.{u} A))

private def csnc323_curry {B E G H : Type*} [Category* B] [Category* E] [Category* G]
    [Category* H] (V : B ⥤ E) {P : E × G ⥤ H} {Q : B × G ⥤ H}
    (f : V.prod (𝟭 G) ⋙ P ≅ Q) : V ⋙ Functor.curry.obj P ≅ Functor.curry.obj Q :=
  NatIso.ofComponents (fun b => NatIso.ofComponents (fun g => f.app (b, g)) (by
    intro x y h
    have he : P.map (Prod.mkHom (V.map (𝟙 b)) h) ≫ f.hom.app (b,y) =
        f.hom.app (b,x) ≫ Q.map (Prod.mkHom (𝟙 b) h) :=
      f.hom.naturality (Prod.mkHom (𝟙 b) h)
    rw [V.map_id] at he
    exact he)) (fun h => NatTrans.ext (funext fun g => f.hom.naturality (Prod.mkHom h (𝟙 g))))

private def csnc323_completed : U ⋙ completedLevels D ≅ completedLevels D' :=
  csnc323_curry U (Functor.isoWhiskerRight
    (csnc323_curry (U.prod (𝟭 SimplexCategory)) (csnc323_levels U α)) lim)

variable [EssentiallySmall.{u} C] [EssentiallySmall.{u} C']

private theorem csnc323_cech :
    ∃ t : RestrictionLift (𝟭 (C ⥤ ModuleCat.{u} A)) (𝟭 (C' ⥤ ModuleCat.{u} A))
        U (cechDiagram D) (cechDiagram D'), ∀ c (a : ℕ) r,
      (t.base a).app c ≫ projectDegree D' c a r =
        projectDegree D (U.obj c) a r ≫ (csnc323_levels U α).hom.app ((c, .mk a), r) := by
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj U
  let β := csnc323_completed U α
  let M := normalizedCochains (completedLevels D)
  let N := normalizedCochains (completedLevels D')
  obtain ⟨k, hk⟩ := csnc323_extend F M N (csnc323_norm U _ _ β) (csnc323_norm_d U _ _ β)
  obtain ⟨t, ht⟩ := csnc323_lift (𝟭 (C ⥤ ModuleCat.{u} A)) (𝟭 (C' ⥤ ModuleCat.{u} A))
    U F (𝟙 F) (cechDiagram D) (cechDiagram D') k
  refine ⟨t, fun c a r => ?_⟩
  let x := M.extendXIso ComplexShape.embeddingUpNat (i := a) rfl
  let y := N.extendXIso ComplexShape.embeddingUpNat (i := a) rfl
  have ha : (t.base a).app c ≫ y.hom.app c =
      x.hom.app (U.obj c) ≫ (csnc323_norm U _ _ β a).hom.app c := by
    rw [ht]
    exact (Category.id_comp _).trans (congrArg (fun f => f.app c) (hk a))
  let l := (csnc323_curry (U.prod (𝟭 SimplexCategory)) (csnc323_levels U α)).hom.app (c, .mk a)
  let q : (M.X a).obj (U.obj c) ⟶ ((completedLevels D).obj (U.obj c)).obj (.mk a) :=
    ModuleCat.ofHom (Submodule.subtype _)
  let q' : (N.X a).obj c ⟶ ((completedLevels D').obj c).obj (.mk a) :=
    ModuleCat.ofHom (Submodule.subtype _)
  have hb : (csnc323_norm U _ _ β a).hom.app c ≫ q' = q ≫ lim.map l :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  let p := limit.π ((Functor.curry.obj (levelModules D)).obj (U.obj c, .mk a)) r
  let p' := limit.π ((Functor.curry.obj (levelModules D')).obj (c, .mk a)) r
  have hl : lim.map l ≫ p' = p ≫ (csnc323_levels U α).hom.app ((c, .mk a), r) :=
    limit.map_π l r
  suffices (t.base a).app c ≫ y.hom.app c ≫ q' ≫ p' =
      (x.hom.app (U.obj c) ≫ q ≫ p) ≫ (csnc323_levels U α).hom.app ((c, .mk a), r) from this
  erw [← Category.assoc, ha, Category.assoc, ← Category.assoc
    ((csnc323_norm U _ _ β a).hom.app c), hb, Category.assoc, hl, Category.assoc,
    Category.assoc]
  rfl

end CechLift

section Restriction

variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  [EssentiallySmall.{u} C] [EssentiallySmall.{u} C']

/-- Reconstruction: a change of diagrams from `D` on `(C × Δ) × ℕ+ᵒᵈ` to `D'` on
`(C' × Δ) × ℕ+ᵒᵈ`. It acts on the indices (`U`), on the étale charts (`V`, with `w` identifying the
images of whole charts), and on all normalized degrees at every whole chart (`allDegrees`), with the
compatible resolution lifts `site` and `cech` on the site and on the Čech–Alexander side.

In Part II `C` and `C'` are the categories of presentations `(U, V)` of `X` and `Y`. -/
structure PresentationRestriction (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
    (D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) where
  U : C' ⥤ C
  V : EtaleChart D' ⥤ EtaleChart D
  site : RestrictionLift (sheafToPresheaf (EtaleChart.topology D) (ModuleCat.{u} A))
    (sheafToPresheaf (EtaleChart.topology D') _) V.op (structureComplex D) (structureComplex D')
  cech : RestrictionLift (𝟭 (C ⥤ ModuleCat.{u} A)) (𝟭 (C' ⥤ ModuleCat.{u} A))
    U (cechDiagram D) (cechDiagram D')
  w (i : (C' × SimplexCategory) × ℕ+ᵒᵈ) : V.obj (EtaleChart.whole D' i) ⟶
    EtaleChart.whole D ((U.obj i.1.1, i.1.2), i.2)
  coherent {i j : (C' × SimplexCategory) × ℕ+ᵒᵈ} (b : i ⟶ j) :
    V.map (EtaleChart.wholeMap D' b) ≫ w i =
    w j ≫ EtaleChart.wholeMap D
      (show ((U.obj i.1.1, i.1.2), i.2) ⟶ ((U.obj j.1.1, j.1.2), j.2) from
        ((U.map b.1.1, b.1.2), b.2))
  levels (i : (C' × SimplexCategory) × ℕ+ᵒᵈ) :
    (levelModules D).obj ((U.obj i.1.1, i.1.2), i.2) ⟶ (levelModules D').obj i
  agrees (i : (C' × SimplexCategory) × ℕ+ᵒᵈ) :
    zeroAt D ((U.obj i.1.1, i.1.2), i.2) ≫ levels i =
      ((structureComplex D).obj.X 0).obj.map (w i).op ≫
        (site.base 0).app (op (EtaleChart.whole D' i)) ≫ zeroAt D' i
  allDegrees (c : C') (a : ℕ) (r : ℕ+ᵒᵈ) :
    (cech.base a).app c ≫ projectDegree D' c a r =
      projectDegree D (U.obj c) a r ≫ levels ((c, .mk a), r)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Reconstruction: a functor `U : C' ⥤ C` and an
isomorphism `α` of the restriction of `D` along `U` with `D'` give a change of diagrams. On indices
it is `U`, and on the rings it is `α`. The maps `w` on whole charts are isomorphisms, and the
restriction of sections in degree zero is the pullback of functions along an isomorphism `b` of the
rings of functions.

In Part II this applies to étale restriction `Y → X` over `A₀`: a chart `(U, V)` of `Y` is also a
chart of `X`, with the same rings `B^a_{U,V,r}`. -/
theorem presentationRestriction_of_iso {D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
    {D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A} (U : C' ⥤ C)
    (α : (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ) ⋙ D ≅ D') :
    ∃ (t : PresentationRestriction D D') (hU : t.U = U),
      (∀ i, IsIso (t.w i)) ∧
      (∀ i, t.levels i =
        eqToHom (congrArg (fun F : C' ⥤ C =>
          (levelModules D).obj ((F.obj i.1.1, i.1.2), i.2)) hU) ≫
          (forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ _ (ModuleCat.{u} A)).map
            (α.hom.app i)) ∧
      ∀ W : EtaleChart D', ∃ b : (t.V.obj W).W.left.unop ≅ W.W.left.unop,
        ∀ x : ((structureComplex D).obj.X 0).obj.obj (op (t.V.obj W)),
          ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
            (EtaleChart.structureSheaf D')).hom.hom.app (op W))
            ((t.site.base 0).app (op W) x) =
          b.hom (((HomologicalComplex.singleObjXSelf (.up ℤ) 0
            (EtaleChart.structureSheaf D)).hom.hom.app (op (t.V.obj W))) x) := by
  let R := (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ)
  have := csnc323_cocontinuous R α
  obtain ⟨s, hs⟩ := csnc323_site (EtaleChart.topology D) (EtaleChart.topology D')
    (csnc323_charts R α) (EtaleChart.structureSheaf D) (EtaleChart.structureSheaf D')
    (csnc323_functions R α)
  obtain ⟨t, ht⟩ := csnc323_cech U α
  refine ⟨{
    U := U
    V := csnc323_charts R α
    site := s
    cech := t
    w := fun i => (csnc323_whole R α i).hom
    coherent := fun b => csnc323_coherent R α b
    levels := fun i => (csnc323_levels U α).hom.app i
    agrees := fun i => ?_
    allDegrees := ht }, rfl, fun i => (csnc323_whole R α i).isIso_hom,
    fun i => by
      erw [eqToHom_refl, Category.id_comp]
      rfl, fun W => ⟨Iso.refl _, fun x => ?_⟩⟩
  · let W := op (EtaleChart.whole D' i)
    let w := (csnc323_whole R α i).hom.op
    let f := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (EtaleChart.structureSheaf D)).hom.hom
    let g := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (EtaleChart.structureSheaf D')).hom.hom
    have h : (s.base 0).app W ≫ g.app W =
        f.app ((csnc323_charts R α).op.obj W) ≫ (csnc323_functions R α).hom.app W :=
      congrArg (fun z => z.app W) hs
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h₁ := ConcreteCategory.congr_hom (f.naturality w) x
    have h₂ := ConcreteCategory.congr_hom h (((structureComplex D).obj.X 0).obj.map w x)
    exact h₁.symm.trans h₂.symm
  · exact ConcreteCategory.congr_hom (congrArg (fun z => z.app (op W)) hs) x

end Restriction

end Masullo.Foundations.ChartSite
end
end

noncomputable section

namespace Masullo.Foundations.ChartSite

open AlgebraicGeometry CategoryTheory Opposite Limits

universe u v w w'

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A]

/-! ### Evaluation on whole charts and passage to the precision limit

For the site comparison we use the right adjoint given by evaluation on whole charts.
Affine acyclicity makes this evaluation compute the derived sections on each chart.
The precision limit then preserves the resolution map by Mittag-Leffler vanishing.
We keep the unit and the projection to each chart throughout the comparison. -/

section NaturalProof

attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf
  instGrothendieckDiagram instLimAdditive instGlobalSectionsAdditive

section Prec
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Tower
-- Adapted from the transition splitting in GeneralBases.Sec6.
private theorem nc357_split {A : Type*} [Category* A] [Abelian A]
    {I : Type v} [Category.{u} I] [HasCoproducts.{u} A] (T : I ⥤ A) [Injective T]
    {a b : I} (f : b ⟶ a) [Epi f] : IsSplitEpi (T.map f) := by
  let M := T.obj a
  let E := fun x : I ↦ (evaluationLeftAdjoint A x).obj M
  let i : E a ⟶ E b :=
    { app x := Sigma.map' (fun g : a ⟶ x ↦ f ≫ g) (fun _ ↦ 𝟙 M)
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint, Category.assoc] }
  have (x : I) : Mono (i.app x) :=
    MonoCoprod.mono_map'_of_injective (fun _ ↦ M) (fun g : a ⟶ x ↦ f ≫ g)
      (fun _ _ h ↦ (cancel_epi f).mp h)
  have : Mono i := NatTrans.mono_of_mono_app _
  let j : E a ⟶ T :=
    { app x := Sigma.desc fun g ↦ T.map g
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint] }
  let r := Injective.factorThru j i
  let t := Sigma.ι (fun _ : b ⟶ b ↦ M) (𝟙 _)
  refine ⟨⟨t ≫ r.app _, (Category.assoc _ _ _).trans
    ((t ≫= (r.naturality f).symm).trans ?_)⟩⟩
  let rn : (∐ fun _ : b ⟶ a ↦ M) ⟶ M := r.app a
  have h := Sigma.ι (fun _ : a ⟶ a ↦ M) (𝟙 _) ≫=
    congr_app (Injective.comp_factorThru j i) a
  change Sigma.ι _ (𝟙 a) ≫ Sigma.map' (fun g : a ⟶ a ↦ f ≫ g) (fun _ ↦ 𝟙 M) ≫ rn =
    Sigma.ι _ (𝟙 a) ≫ Sigma.desc (fun g : a ⟶ a ↦ T.map g) at h
  simp only [Sigma.ι_comp_map'_assoc, Category.comp_id, Category.id_comp, Sigma.ι_comp_desc] at h
  change Sigma.ι _ (𝟙 b) ≫ Sigma.desc (fun g : b ⟶ b ↦ Sigma.ι _ (g ≫ f)) ≫ rn = _
  rw [Sigma.ι_comp_desc_assoc, Category.id_comp]
  exact h.trans (T.map_id _)

private theorem nc357_ml (T : ℕᵒᵖ ⥤ Ab.{u})
    (h : ∀ n : ℕ, Function.Surjective (T.map (homOfLE (Nat.le_succ n)).op)) :
    (lim : (ℕᵒᵖ ⥤ Ab.{u}) ⥤ _).rightAcyclic T := by
  apply Rlim.rightAcyclic_lim_of_isMittagLeffler
  apply Functor.isMittagLeffler_of_surjective
  suffices ∀ (n m : ℕ) (g : op m ⟶ op n), Function.Surjective (T.map g) from
    fun {i j} f => this j.unop i.unop f
  intro n m g
  have le : n ≤ m := leOfHom g.unop
  induction m, le using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim g (𝟙 _), T.map_id]
    exact Function.surjective_id
  | succ m hnm ih =>
    let f := (homOfLE hnm).op
    rw [Subsingleton.elim g ((homOfLE (Nat.le_succ m)).op ≫ f), T.map_comp]
    exact (ih f).comp (h m)

private theorem nc357_pnat :
    ∃ (d : ℕᵒᵖ ⥤ ℕ+ᵒᵈ) (m : ℕ+ᵒᵈ ⥤ ℕᵒᵖ), Nonempty (d ⊣ m) ∧
      ∀ k, d.obj k = k.unop.succPNat := by
  let l (n : ℕᵒᵈ) : ℕ+ᵒᵈ := (OrderDual.ofDual n).succPNat
  let r (p : ℕ+ᵒᵈ) : ℕᵒᵈ := OrderDual.toDual (OrderDual.ofDual p).natPred
  have h : GaloisConnection l r := by
    intro n p
    change (OrderDual.ofDual p).val ≤ OrderDual.ofDual n + 1 ↔
      (OrderDual.ofDual p).natPred ≤ OrderDual.ofDual n
    dsimp only [PNat.natPred]
    omega
  exact ⟨_, _, ⟨(orderDualEquivalence ℕ).symm.toAdjunction.comp h.adjunction⟩, fun _ => rfl⟩

private theorem nc357_surj (T : ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)
    (hT : ∀ r : ℕ+, Function.Surjective (T.map (homOfLE (PNat.lt_add_right r 1).le)))
    (d : ℕᵒᵖ ⥤ ℕ+ᵒᵈ) (hd : ∀ k, d.obj k = k.unop.succPNat) (n : ℕ) :
    Function.Surjective (T.map (d.map (homOfLE (Nat.le_succ n)).op)) := by
  generalize d.map (homOfLE (Nat.le_succ n)).op = f
  revert f
  rw [hd, hd]
  intro f
  exact hT n.succPNat

private theorem nc357_tower {K L : CochainComplex.Plus (ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)}
    (i : K ⟶ L) (hi : QuasiIso i.hom)
    (hk : ∀ (n : ℤ) (r : ℕ+), Function.Surjective
      ((K.obj.X n).map (homOfLE (PNat.lt_add_right r 1).le)))
    (hl : ∀ (n : ℤ) (r : ℕ+), Function.Surjective
      ((L.obj.X n).map (homOfLE (PNat.lt_add_right r 1).le))) :
    QuasiIso ((lim.mapHomologicalComplex _).map i.hom) := by
  obtain ⟨d, m, ⟨adj⟩, hd⟩ := nc357_pnat
  have : d.Initial := Functor.initial_of_adjunction adj
  let F := forget₂ (ModuleCat.{u} A) Ab.{u}
  let W := (Functor.whiskeringLeft ℕᵒᵖ ℕ+ᵒᵈ (ModuleCat.{u} A)).obj d
  let U := (Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{u} A) Ab.{u}).obj F
  let G := W ⋙ U
  let LA := lim (J := ℕᵒᵖ) (C := Ab.{u})
  let T := lim (J := ℕ+ᵒᵈ) (C := ModuleCat.{u} A)
  have : T.Additive := Functor.additive_of_preserves_binary_products _
  have : G.Additive := Functor.additive_of_preserves_binary_products _
  let k : W ⋙ (lim (J := ℕᵒᵖ) (C := ModuleCat.{u} A)) ≅ T := Functor.Initial.limIso d
  let α : G ⋙ LA ≅ T ⋙ F :=
    (Functor.associator _ _ _)
      ≪≫ Functor.isoWhiskerLeft W (preservesLimitNatIso F).symm
      ≪≫ (Functor.associator _ _ _).symm
      ≪≫ Functor.isoWhiskerRight k F
  let g := G.mapCochainComplexPlus.map i
  have hg : QuasiIso g.hom := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro j
    have := (HomologicalComplex.quasiIso_iff_evaluation _).mp hi (d.obj j)
    exact HomologicalComplex.quasiIso_map_of_preservesHomology
      (((evaluation _ _).obj (d.obj j)).mapHomologicalComplex _ |>.map i.hom) F
  have hq : QuasiIso (((G ⋙ LA).mapHomologicalComplex _).map i.hom) :=
    LA.quasiIso_mapHomologicalComplex_of_rightAcyclic g.hom
      (G.mapCochainComplexPlus.obj K).property (G.mapCochainComplexPlus.obj L).property
      (fun n => nc357_ml _ (nc357_surj _ (hk n) d hd))
      (fun n => nc357_ml _ (nc357_surj _ (hl n) d hd))
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F).mp
  let a := NatIso.mapHomologicalComplex α (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso
    (((G ⋙ LA).mapHomologicalComplex _).map i.hom)
    (((T ⋙ F).mapHomologicalComplex _).map i.hom)
    (Arrow.isoMk (a.app K.obj) (a.app L.obj) (a.hom.naturality i.hom).symm)).mp hq

end Tower
section Push
variable {I : Type v} [Category.{u} I]

private def nc357_push : ((I × ℕ+ᵒᵈ) ⥤ ModuleCat.{u} A) ⥤ I ⥤ ModuleCat.{u} A :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj lim

private instance nc357_pushAdd : (nc357_push (I := I) (A := A)).Additive where
  map_add {F G f g} := by
    refine NatTrans.ext (funext fun j => ?_)
    suffices lim.map (((Functor.curry.map f).app j) + ((Functor.curry.map g).app j)) =
        lim.map ((Functor.curry.map f).app j) + lim.map ((Functor.curry.map g).app j) from this
    refine limit.hom_ext fun r => ?_
    simp only [limit.map_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]

private theorem nc357_pushInjective (X : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (hX : Injective X) :
    Injective (nc357_push.obj X) :=
  ((constLimAdj (J := ℕ+ᵒᵈ) (C := ModuleCat.{u} A)).whiskerRight I).map_injective _
    (Functor.currying.symm.functor.injective_obj X)

private theorem nc357_pushTransition (X : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A) (hX : Injective X)
    (j : I) (r : ℕ+) : Function.Surjective
      (((Functor.curry.obj X).obj j).map (homOfLE (PNat.lt_add_right r 1).le)) := by
  let f : (j, OrderDual.toDual (r + 1)) ⟶ (j, OrderDual.toDual r) :=
    (𝟙 j, homOfLE (PNat.lt_add_right r 1).le)
  have : Epi f := by
    constructor
    intro Z p q hpq
    have e : 𝟙 j ≫ p.1 = 𝟙 j ≫ q.1 := congrArg Prod.fst hpq
    exact Prod.ext ((cancel_epi (𝟙 j)).mp e) (Subsingleton.elim _ _)
  have := nc357_split X f
  exact (ModuleCat.epi_iff_surjective (X.map f)).mp inferInstance

private theorem nc357_pushQuasi
    {K L : CochainComplex.Plus (I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)}
    (i : K ⟶ L) (hi : QuasiIso i.hom)
    (hk : ∀ (n : ℤ) (j : I) (r : ℕ+), Function.Surjective
      (((Functor.curry.obj (K.obj.X n)).obj j).map (homOfLE (PNat.lt_add_right r 1).le)))
    (hl : ∀ n, Injective (L.obj.X n)) :
    QuasiIso (nc357_push.mapCochainComplexPlus.map i).hom := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun j => ?_
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (Prod.sectR j ℕ+ᵒᵈ)
  let k := W.mapCochainComplexPlus.map i
  have h : QuasiIso k.hom := (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    fun r => (HomologicalComplex.quasiIso_iff_evaluation _).mp hi (j,r)
  exact nc357_tower k h (fun n => hk n j) (fun n => nc357_pushTransition _ (hl n) j)

variable [HasLimitsOfShape I (ModuleCat.{u} A)] [HasLimitsOfShape (I × ℕ+ᵒᵈ) (ModuleCat.{u} A)]

private def nc357_fubini : (lim (J := I × ℕ+ᵒᵈ) (C := ModuleCat.{u} A)) ≅
    nc357_push ⋙ lim :=
  NatIso.ofComponents (fun D => limitIsoLimitCurryCompLim D) (by
    intro D E f
    refine limit.hom_ext (fun L => limit.hom_ext (fun i => ?_))
    let g := Functor.whiskerRight (Functor.curry.map f) lim
    change ((lim.map f ≫ (limitIsoLimitCurryCompLim E).hom) ≫
        limit.π (Functor.curry.obj E ⋙ lim) L) ≫ _ =
      (((limitIsoLimitCurryCompLim D).hom ≫ lim.map g) ≫
        limit.π (Functor.curry.obj E ⋙ lim) L) ≫ _
    simp only [Category.assoc, limitIsoLimitCurryCompLim_hom_π_π, limit.map_π]
    change _ = _ ≫ _ ≫ lim.map ((Functor.curry.map f).app L) ≫ _
    rw [limit.map_π, limitIsoLimitCurryCompLim_hom_π_π_assoc]
    rfl)

end Push

section SimplexIndex
private instance nc357_small {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C] :
    EssentiallySmall.{u} (C × SimplexCategory) := by
  let e := equivSmallModel.{u} C
  rw [essentiallySmall_iff]
  let s (x : SmallModel.{u} C × ℕ) : C × SimplexCategory :=
    (e.inverse.obj x.1, .mk x.2)
  refine ⟨small_of_surjective (f := fun x => toSkeleton (s x)) fun y => ?_, inferInstance⟩
  let i := (fromSkeleton (C × SimplexCategory)).obj y
  refine ⟨(e.functor.obj i.1, i.2.len), toSkeleton_eq_iff.mpr ⟨?_⟩⟩
  exact (Iso.prod (e.unitIso.app i.1) (Iso.refl _)).symm

end SimplexIndex
end Prec

section Whole
variable {I : Type v} [Category.{u} I] (D : I ⥤ CommAlgCat.{u} A)

private def nc357_index : (EtaleChart D)ᵒᵖ ⥤ I where
  obj W := W.unop.index
  map f := f.unop.indices
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem nc357_ext {i : I} {Y : EtaleChart D}
    {f g : Y ⟶ EtaleChart.whole D i} (h : f.indices = g.indices) : f = g :=
  EtaleChart.hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (Spec _)))) h

private def nc357_whole : I ⥤ (EtaleChart D)ᵒᵖ where
  obj i := op (EtaleChart.whole D i)
  map f := (EtaleChart.wholeMap D f).op
  map_id _ := Quiver.Hom.unop_inj (nc357_ext D rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (nc357_ext D rfl)

private def nc357_adj : nc357_whole D ⊣ nc357_index D :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ W :=
        { toFun f := f.unop.indices
          invFun g := (W.unop.toWhole ≫ EtaleChart.wholeMap D g).op
          left_inv f := Quiver.Hom.unop_inj (nc357_ext D (Category.comp_id f.unop.indices))
          right_inv g := Category.comp_id g }
      homEquiv_naturality_left_symm f g := Quiver.Hom.unop_inj
        (nc357_ext D ((Category.comp_id (f ≫ g)).trans
          (congrArg (f ≫ ·) (Category.comp_id g).symm)))
      homEquiv_naturality_right _ _ := rfl }

private def nc357_eval : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A) ⥤ I ⥤ ModuleCat.{u} A :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (nc357_whole D)

private instance nc357_add : (nc357_eval D).Additive where
  map_add := by intros; exact NatTrans.ext (funext fun _ => rfl)

variable [EssentiallySmall.{u} I]

private theorem nc357_injective (X : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A))
    (hX : Injective X) : Injective ((nc357_eval D).obj X) :=
  ((Adjunction.whiskerLeft (C := ModuleCat.{u} A) (nc357_adj D)).comp
    (sheafificationAdjunction (EtaleChart.topology D) (ModuleCat.{u} A))).map_injective X hX

private def nc357_sections : globalSections A (EtaleChart.topology D) ≅ nc357_eval D ⋙ lim :=
  letI := Functor.initial_of_adjunction (nc357_adj D)
  Functor.isoWhiskerLeft (sheafToPresheaf (EtaleChart.topology D) (ModuleCat.{u} A))
    (Functor.Initial.limIso (nc357_whole D)).symm

private theorem nc357_π (X : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)) (i : I) :
    (nc357_sections D).hom.app X ≫ limit.π ((nc357_eval D).obj X) i =
      limit.π X.obj (op (EtaleChart.whole D i)) :=
  limit.pre_π X.obj (nc357_whole D) i

private def nc357_levelIso :
    (nc357_eval D).obj (EtaleChart.structureSheaf D) ≅ levelModules D :=
  NatIso.ofComponents (fun i => by
    have h : IsIso (EtaleChart.sectionsWhole D i) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id
    exact @asIso _ _ _ _ (EtaleChart.sectionsWhole D i) h)
    (fun f => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

end Whole

/-! ### Computing derived maps with arbitrary bounded below injective resolutions -/

section ResolutionComparison

variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  [EnoughInjectives B] [EnoughInjectives E]

variable {H : Type*} [Category* H] [Abelian H]

private theorem nc357_inj_unit (F : B ⥤ H) [F.Additive]
    (I : CochainComplex.Plus B) (hI : ∀ n, Injective (I.obj.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app I) := by
  let L : CochainComplex (InjectiveObject B) ℤ :=
    HomologicalComplex.liftObjectProperty _ I.obj hI
  obtain ⟨n, hn⟩ := I.property
  have hL : L.IsStrictlyGE n := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact hn
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι B).mapCochainComplexPlus.obj ⟨L, n, hL⟩)))

private def nc357_res (F : B ⥤ H) [F.Additive]
    {K I : CochainComplex.Plus B} (i : K ⟶ I) (hi : QuasiIso i.hom)
    (hI : ∀ n, Injective (I.obj.X n)) :
    DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I) ≅
      F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) := by
  have : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  have := nc357_inj_unit F I hI
  exact asIso (F.rightDerivedFunctorPlusUnit.app I) ≪≫
    (asIso (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i))).symm

private theorem nc357_res_unit (F : B ⥤ H) [F.Additive]
    {K I : CochainComplex.Plus B} (i : K ⟶ I) (hi : QuasiIso i.hom)
    (hI : ∀ n, Injective (I.obj.X n)) :
    DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i) ≫
      (nc357_res F i hi hI).hom = F.rightDerivedFunctorPlusUnit.app K := by
  have : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  have h : DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i) ≫
      F.rightDerivedFunctorPlusUnit.app I = F.rightDerivedFunctorPlusUnit.app K ≫
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) :=
    F.rightDerivedFunctorPlusUnit.naturality i
  dsimp only [nc357_res, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [← Category.assoc, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private theorem nc357_pull
    {S : Type w} {T : Type w'} [Category.{u} S] [Category.{u} T]
    [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
    {P : B ⥤ S ⥤ ModuleCat.{u} A} {P' : E ⥤ T ⥤ ModuleCat.{u} A}
    [(P ⋙ lim).Additive] [(P' ⋙ lim).Additive] {v : T ⥤ S}
    {K : CochainComplex.Plus B} {L : CochainComplex.Plus E}
    (t : RestrictionLift P P' v K L) :
    (nc357_res (P ⋙ lim) t.i t.qi t.injI).hom ≫ t.pull =
      DerivedCategory.Plus.Q.map t.sections ≫ (nc357_res (P' ⋙ lim) t.j t.qj t.injJ).hom := by
  have : IsIso (DerivedCategory.Plus.Q.map t.j) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso E) _ t.qj
  apply (cancel_mono ((P' ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map t.j))).mp
  dsimp only [nc357_res, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact t.computes

end ResolutionComparison

section Comparison
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  [EnoughInjectives B] [EnoughInjectives E]
  (F : B ⥤ ModuleCat.{u} A) (G : B ⥤ E) (L : E ⥤ ModuleCat.{u} A)
  [F.Additive] [G.Additive] [L.Additive] (η : F ≅ G ⋙ L)

private def nc357_comparison :
    F.rightDerivedFunctorPlus ⟶ G.rightDerivedFunctorPlus ⋙ L.rightDerivedFunctorPlus :=
  F.rightDerivedFunctorPlus.rightDerivedDesc F.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso B) _
    (Functor.whiskerRight η.hom.mapCochainComplexPlus DerivedCategory.Plus.Q ≫
      Functor.whiskerLeft G.mapCochainComplexPlus L.rightDerivedFunctorPlusUnit ≫
      Functor.whiskerRight G.rightDerivedFunctorPlusUnit L.rightDerivedFunctorPlus)

private theorem nc357_fac (K : CochainComplex.Plus B) :
    F.rightDerivedFunctorPlusUnit.app K ≫
      (nc357_comparison F G L η).app (DerivedCategory.Plus.Q.obj K) =
    DerivedCategory.Plus.Q.map (η.hom.mapCochainComplexPlus.app K) ≫
      L.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj K) ≫
      L.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlusUnit.app K) :=
  F.rightDerivedFunctorPlus.rightDerived_fac_app F.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso B) _ _ K

private theorem nc357_mapIso (K : CochainComplex.Plus B) :
    IsIso (η.hom.mapCochainComplexPlus.app K) := by
  refine ⟨η.inv.mapCochainComplexPlus.app K, ?_, ?_⟩
  · rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp, η.hom_inv_id,
      NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
  · rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp, η.inv_hom_id,
      NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]

private theorem nc357_iso {K X : CochainComplex.Plus B} (i : K ⟶ X) (hi : QuasiIso i.hom)
    (hX : ∀ n, Injective (X.obj.X n)) (hG : ∀ n, Injective (G.obj (X.obj.X n))) :
    IsIso ((nc357_comparison F G L η).app (DerivedCategory.Plus.Q.obj K)) := by
  have := nc357_mapIso F G L η X
  have := nc357_inj_unit F X hX
  have := nc357_inj_unit G X hX
  have := nc357_inj_unit L (G.mapCochainComplexPlus.obj X) hG
  have hx : IsIso ((nc357_comparison F G L η).app (DerivedCategory.Plus.Q.obj X)) := by
    rw [← isIso_comp_left_iff (F.rightDerivedFunctorPlusUnit.app X), nc357_fac]
    infer_instance
  have : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  rw [← isIso_comp_right_iff _ ((G.rightDerivedFunctorPlus ⋙ L.rightDerivedFunctorPlus).map
      (DerivedCategory.Plus.Q.map i)), ← NatTrans.naturality]
  infer_instance

private theorem nc357_resolved {K X : CochainComplex.Plus B}
    (i : K ⟶ X) (hi : QuasiIso i.hom) (hX : ∀ n, Injective (X.obj.X n)) :
    (nc357_res F i hi hX).hom ≫
      (nc357_comparison F G L η).app (DerivedCategory.Plus.Q.obj K) =
    DerivedCategory.Plus.Q.map (η.hom.mapCochainComplexPlus.app X) ≫
      L.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj X) ≫
      L.rightDerivedFunctorPlus.map (nc357_res G i hi hX).hom := by
  have : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  have h := (nc357_comparison F G L η).naturality (inv (DerivedCategory.Plus.Q.map i))
  dsimp only [Functor.comp_map] at h
  rw [Functor.map_inv, G.rightDerivedFunctorPlus.map_inv] at h
  dsimp only [nc357_res, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [Category.assoc, h, ← Category.assoc, nc357_fac, Category.assoc, Category.assoc,
    L.rightDerivedFunctorPlus.map_comp]

end Comparison

section Complete
variable {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
  (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)

private def nc357_complete := nc357_eval D ⋙ nc357_push

private instance nc357_completeAdd : (nc357_complete D).Additive :=
  inferInstanceAs (nc357_eval D ⋙ nc357_push).Additive

private theorem nc357_completeInj (X : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A))
    (hX : Injective X) : Injective ((nc357_complete D).obj X) :=
  nc357_pushInjective _ (nc357_injective D X hX)

private def nc357_all : globalSections A (EtaleChart.topology D) ≅ nc357_complete D ⋙ lim :=
  nc357_sections D ≪≫ Functor.isoWhiskerLeft (nc357_eval D) nc357_fubini ≪≫
    (Functor.associator _ _ _).symm

private def nc357_p (X : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A))
    (i : (C × SimplexCategory) × ℕ+ᵒᵈ) :
    ((nc357_complete D).obj X).obj i.1 ⟶ ((nc357_eval D).obj X).obj i :=
  limit.π ((Functor.curry.obj ((nc357_eval D).obj X)).obj i.1) i.2

private theorem nc357_allπ (X : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A))
    (i : (C × SimplexCategory) × ℕ+ᵒᵈ) :
    (nc357_all D).hom.app X ≫ limit.π ((nc357_complete D).obj X) i.1 ≫ nc357_p D X i =
    (nc357_sections D).hom.app X ≫ limit.π ((nc357_eval D).obj X) i := by
  let f := (nc357_sections D).hom.app X
  let Y := (nc357_eval D).obj X
  suffices (f ≫ (limitIsoLimitCurryCompLim Y).hom ≫ 𝟙 _) ≫
      limit.π (Functor.curry.obj Y ⋙ lim) i.1 ≫
      limit.π ((Functor.curry.obj Y).obj i.1) i.2 = f ≫ limit.π Y i from this
  rw [Category.comp_id, Category.assoc, limitIsoLimitCurryCompLim_hom_π_π]

end Complete

section AtSite
variable {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
  (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)

private theorem nc357_siteIso (K : CochainComplex.Plus (Sheaf (EtaleChart.topology D) (ModuleCat.{u} A))) :
    IsIso ((nc357_comparison (globalSections A _) (nc357_complete D) lim (nc357_all D)).app
      (DerivedCategory.Plus.Q.obj K)) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism _).RightResolution K))
  let X := (InjectiveObject.ι _).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ X := r.w
  have hX : ∀ n, Injective (X.obj.X n) := fun n => (r.X₁.obj.X n).property
  have h := nc357_iso (globalSections A _) (nc357_complete D) lim (nc357_all D)
    i r.hw hX (fun n => nc357_completeInj D _ (hX n))
  exact h

end AtSite

section Restriction
variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  [EssentiallySmall.{u} C] [EssentiallySmall.{u} C']
  {D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  {D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  (t : PresentationRestriction D D')

private def nc357_indices := (t.U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ)

private def nc357_wholeMap {X : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)}
    {Y : Sheaf (EtaleChart.topology D') (ModuleCat.{u} A)} (m : t.V.op ⋙ X.obj ⟶ Y.obj) :
    nc357_indices t ⋙ (nc357_eval D).obj X ⟶ (nc357_eval D').obj Y where
  app i := X.obj.map (t.w i).op ≫ m.app (op (EtaleChart.whole D' i))
  naturality i j f := by
    let g := (EtaleChart.wholeMap D' f).op
    let b := (EtaleChart.wholeMap D ((nc357_indices t).map f)).op
    have h : b ≫ (t.w j).op = (t.w i).op ≫ t.V.op.map g :=
      congrArg Quiver.Hom.op (t.coherent f).symm
    suffices X.obj.map b ≫ X.obj.map (t.w j).op ≫ m.app _ =
        (X.obj.map (t.w i).op ≫ m.app _) ≫ Y.obj.map g from this
    erw [← Category.assoc, ← X.obj.map_comp, h, X.obj.map_comp, Category.assoc,
      Category.assoc]
    exact congrArg (X.obj.map (t.w i).op ≫ ·) (m.naturality g)

private theorem nc357_square {X Z : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)}
    {Y W : Sheaf (EtaleChart.topology D') (ModuleCat.{u} A)}
    (a : X ⟶ Z) (b : Y ⟶ W) (m : t.V.op ⋙ X.obj ⟶ Y.obj) (n : t.V.op ⋙ Z.obj ⟶ W.obj)
    (h : Functor.whiskerLeft t.V.op a.hom ≫ n = m ≫ b.hom) :
    Functor.whiskerLeft (nc357_indices t) ((nc357_eval D).map a) ≫ nc357_wholeMap t n =
      nc357_wholeMap t m ≫ (nc357_eval D').map b := by
  refine NatTrans.ext (funext fun i => ?_)
  let p := op (EtaleChart.whole D' i)
  have h' : a.hom.app (t.V.op.obj p) ≫ n.app p = m.app p ≫ b.hom.app p :=
    congrArg (fun z => z.app p) h
  suffices a.hom.app _ ≫ Z.obj.map (t.w i).op ≫ n.app p =
      (X.obj.map (t.w i).op ≫ m.app p) ≫ b.hom.app p from this
  rw [← Category.assoc, ← a.hom.naturality, Category.assoc, Category.assoc, ← h']
  rfl

private theorem nc357_projections (n : ℤ) (i : (C' × SimplexCategory) × ℕ+ᵒᵈ) :
    t.site.sections.hom.f n ≫ (nc357_sections D').hom.app (t.site.J.obj.X n) ≫
      limit.π ((nc357_eval D').obj (t.site.J.obj.X n)) i =
    (nc357_sections D).hom.app (t.site.I.obj.X n) ≫
      limit.π ((nc357_eval D).obj (t.site.I.obj.X n)) ((nc357_indices t).obj i) ≫
        (nc357_wholeMap t (X := t.site.I.obj.X n) (Y := t.site.J.obj.X n)
          (t.site.lift n)).app i := by
  erw [nc357_π D' (t.site.J.obj.X n) i,
    ← Category.assoc ((nc357_sections D).hom.app (t.site.I.obj.X n)),
    nc357_π D (t.site.I.obj.X n) ((nc357_indices t).obj i)]
  refine (t.site.projections n (op (EtaleChart.whole D' i))).trans ?_
  exact (congrArg (· ≫ (t.site.lift n).app (op (EtaleChart.whole D' i)))
    (limit.w (t.site.I.obj.X n).obj (t.w i).op).symm).trans (Category.assoc _ _ _)

private theorem nc357_agrees (i : (C' × SimplexCategory) × ℕ+ᵒᵈ) :
    zeroAt D ((nc357_indices t).obj i) ≫ t.levels i =
      (nc357_wholeMap t (X := (structureComplex D).obj.X 0)
        (Y := (structureComplex D').obj.X 0) (t.site.base 0)).app i ≫ zeroAt D' i :=
  (t.agrees i).trans (Category.assoc _ _ _).symm

private def nc357_delta := t.U.prod (𝟭 SimplexCategory)

private def nc357_curry {B E G H : Type*} [Category* B] [Category* E] [Category* G]
    [Category* H] (V : B ⥤ E) {P : E × G ⥤ H} {Q : B × G ⥤ H}
    (f : V.prod (𝟭 G) ⋙ P ⟶ Q) : V ⋙ Functor.curry.obj P ⟶ Functor.curry.obj Q where
  app b :=
    { app := fun g => f.app (b,g)
      naturality := fun {x y} h => by
        have he : P.map (Prod.mkHom (V.map (𝟙 b)) h) ≫ f.app (b,y) =
            f.app (b,x) ≫ Q.map (Prod.mkHom (𝟙 b) h) :=
          f.naturality (Prod.mkHom (𝟙 b) h)
        rw [V.map_id] at he
        exact he }
  naturality _ _ h := NatTrans.ext (funext fun g => f.naturality (Prod.mkHom h (𝟙 g)))

private theorem nc357_curry_square {B E G H : Type*} [Category* B] [Category* E] [Category* G]
    [Category* H] (V : B ⥤ E) {P P' : E × G ⥤ H} {Q Q' : B × G ⥤ H}
    {a : P ⟶ P'} {b : Q ⟶ Q'} {m : V.prod (𝟭 G) ⋙ P ⟶ Q} {n : V.prod (𝟭 G) ⋙ P' ⟶ Q'}
    (h : Functor.whiskerLeft (V.prod (𝟭 G)) a ≫ n = m ≫ b) (x : B) :
    (Functor.curry.map a).app (V.obj x) ≫ (nc357_curry V n).app x =
      (nc357_curry V m).app x ≫ (Functor.curry.map b).app x :=
  NatTrans.ext (funext fun y => congr_app h (x,y))

private def nc357_compMap {X : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)}
    {Y : Sheaf (EtaleChart.topology D') (ModuleCat.{u} A)} (m : t.V.op ⋙ X.obj ⟶ Y.obj) :
    nc357_delta t ⋙ (nc357_complete D).obj X ⟶ (nc357_complete D').obj Y :=
  Functor.whiskerRight (nc357_curry (nc357_delta t)
    (P := (nc357_eval D).obj X) (nc357_wholeMap t (X := X) (Y := Y) m)) lim

private theorem nc357_compMapπ {X : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)}
    {Y : Sheaf (EtaleChart.topology D') (ModuleCat.{u} A)} (m : t.V.op ⋙ X.obj ⟶ Y.obj)
    (i : (C' × SimplexCategory) × ℕ+ᵒᵈ) :
    (nc357_compMap t (X := X) (Y := Y) m).app i.1 ≫ nc357_p D' Y i =
    nc357_p D X ((nc357_indices t).obj i) ≫
      (nc357_wholeMap t (X := X) (Y := Y) m).app i :=
  limit.map_π ((nc357_curry (nc357_delta t) (P := (nc357_eval D).obj X) (nc357_wholeMap t (X := X) (Y := Y) m)).app i.1) i.2

private theorem nc357_compSquare {X Z : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)}
    {Y W : Sheaf (EtaleChart.topology D') (ModuleCat.{u} A)}
    (a : X ⟶ Z) (b : Y ⟶ W) (m : t.V.op ⋙ X.obj ⟶ Y.obj) (n : t.V.op ⋙ Z.obj ⟶ W.obj)
    (h : Functor.whiskerLeft t.V.op a.hom ≫ n = m ≫ b.hom) :
    Functor.whiskerLeft (nc357_delta t) ((nc357_complete D).map a) ≫ nc357_compMap t n =
      nc357_compMap t m ≫ (nc357_complete D').map b := by
  refine NatTrans.ext (funext fun x => ?_)
  have e := nc357_curry_square (nc357_delta t) (a := (nc357_eval D).map a)
    (b := (nc357_eval D').map b) (m := nc357_wholeMap t (X := X) (Y := Y) m)
    (n := nc357_wholeMap t (X := Z) (Y := W) n) (nc357_square t a b m n h) x
  have e' := congrArg (fun z => lim.map z) e
  rw [Functor.map_comp, Functor.map_comp] at e'
  exact e'

private theorem nc357_compProjections (n : ℤ) (i : C' × SimplexCategory) :
    t.site.sections.hom.f n ≫ (nc357_all D').hom.app (t.site.J.obj.X n) ≫
      limit.π ((nc357_complete D').obj (t.site.J.obj.X n)) i =
    (nc357_all D).hom.app (t.site.I.obj.X n) ≫
      limit.π ((nc357_complete D).obj (t.site.I.obj.X n)) ((nc357_delta t).obj i) ≫
        (nc357_compMap t (X := t.site.I.obj.X n) (Y := t.site.J.obj.X n)
          (t.site.lift n)).app i := by
  refine limit.hom_ext fun r => ?_
  let j := (i, r)
  let k := (nc357_indices t).obj j
  let X := t.site.I.obj.X n
  let Y := t.site.J.obj.X n
  let m := t.site.lift n
  let p := nc357_p D' Y j
  let f := (nc357_all D).hom.app X
  let g := (nc357_all D').hom.app Y
  let a := limit.π ((nc357_complete D).obj X) k.1
  let b := limit.π ((nc357_complete D').obj Y) j.1
  let u := t.site.sections.hom.f n
  suffices (u ≫ g ≫ b) ≫ p =
      (f ≫ a ≫ (nc357_compMap t (X := X) (Y := Y) m).app j.1) ≫ p from this
  erw [Category.assoc, Category.assoc g, nc357_allπ D' Y j,
    Category.assoc f, Category.assoc a, nc357_compMapπ t (X := X) (Y := Y) m j,
    ← Category.assoc a, ← Category.assoc f, nc357_allπ D X k, Category.assoc]
  exact nc357_projections t n j

end Restriction

section Bridge
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  [EnoughInjectives B] [EnoughInjectives E]
  (F : B ⥤ ModuleCat.{u} A) (G : B ⥤ E) (L : E ⥤ ModuleCat.{u} A)
  [F.Additive] [G.Additive] [L.Additive] (η : F ≅ G ⋙ L)

private def nc357_bridge (K : CochainComplex.Plus B)
    (h : IsIso (G.rightDerivedFunctorPlusUnit.app K))
    (hc : IsIso ((nc357_comparison F G L η).app (DerivedCategory.Plus.Q.obj K))) :
    F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ≅
      L.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (G.mapCochainComplexPlus.obj K)) :=
  asIso ((nc357_comparison F G L η).app (DerivedCategory.Plus.Q.obj K)) ≪≫
    (L.rightDerivedFunctorPlus.mapIso (asIso (G.rightDerivedFunctorPlusUnit.app K))).symm

private theorem nc357_bridge_unit (K : CochainComplex.Plus B)
    (h : IsIso (G.rightDerivedFunctorPlusUnit.app K))
    (hc : IsIso ((nc357_comparison F G L η).app (DerivedCategory.Plus.Q.obj K))) :
    F.rightDerivedFunctorPlusUnit.app K ≫ (nc357_bridge F G L η K h hc).hom =
      DerivedCategory.Plus.Q.map (η.hom.mapCochainComplexPlus.app K) ≫
        L.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj K) := by
  dsimp only [nc357_bridge, Iso.trans_hom, Iso.symm_hom, asIso_hom, Functor.mapIso_inv, asIso_inv]
  rw [← Category.assoc, nc357_fac, Category.assoc, Category.assoc, ← Functor.map_comp,
    IsIso.hom_inv_id, L.rightDerivedFunctorPlus.map_id]
  exact congrArg (DerivedCategory.Plus.Q.map (η.hom.mapCochainComplexPlus.app K) ≫ ·)
    (Category.comp_id (L.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj K)))

private theorem nc357_bridge_res {K X : CochainComplex.Plus B}
    (i : K ⟶ X) (hi : QuasiIso i.hom) (hX : ∀ n, Injective (X.obj.X n))
    (h : IsIso (G.rightDerivedFunctorPlusUnit.app K))
    (hc : IsIso ((nc357_comparison F G L η).app (DerivedCategory.Plus.Q.obj K)))
    (hg : QuasiIso (G.mapCochainComplexPlus.map i).hom)
    (hx : ∀ n, Injective ((G.mapCochainComplexPlus.obj X).obj.X n)) :
    (nc357_res F i hi hX).hom ≫ (nc357_bridge F G L η K h hc).hom =
      DerivedCategory.Plus.Q.map (η.hom.mapCochainComplexPlus.app X) ≫
        (nc357_res L (G.mapCochainComplexPlus.map i) hg hx).hom := by
  have : IsIso (DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map i)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso E) _ hg
  have h' : (nc357_res G i hi hX).hom ≫ inv (G.rightDerivedFunctorPlusUnit.app K) =
      inv (DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map i)) := by
    rw [← cancel_epi (DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map i)),
      ← Category.assoc, nc357_res_unit, IsIso.hom_inv_id, IsIso.hom_inv_id]
  dsimp only [nc357_bridge, Iso.trans_hom, Iso.symm_hom, asIso_hom, Functor.mapIso_inv, asIso_inv]
  rw [← Category.assoc, nc357_resolved, Category.assoc, Category.assoc, ← Functor.map_comp,
    h', Functor.map_inv]
  rfl

end Bridge

section Diagram
variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  [EssentiallySmall.{u} C] [EssentiallySmall.{u} C']
  {D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  {D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  (t : PresentationRestriction D D')

private def nc357_diag (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) :=
  (nc357_complete D).mapCochainComplexPlus.obj (structureComplex D)

private def nc357_affine (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) : Prop :=
  ∀ {X : CochainComplex.Plus (Sheaf (EtaleChart.topology D) (ModuleCat.{u} A))}
    (i : structureComplex D ⟶ X), QuasiIso i.hom → (∀ n, Injective (X.obj.X n)) →
    QuasiIso ((nc357_complete D).mapCochainComplexPlus.map i).hom

private theorem nc357_acyclic (h : nc357_affine D) :
    IsIso ((nc357_complete D).rightDerivedFunctorPlusUnit.app (structureComplex D)) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism _).RightResolution (structureComplex D)))
  let X := (InjectiveObject.ι _).mapCochainComplexPlus.obj r.X₁
  let i : structureComplex D ⟶ X := r.w
  have hx : ∀ n, Injective (X.obj.X n) := fun n => (r.X₁.obj.X n).property
  have : IsIso (DerivedCategory.Plus.Q.map ((nc357_complete D).mapCochainComplexPlus.map i)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (h i r.hw hx)
  rw [← nc357_res_unit (nc357_complete D) i r.hw hx]
  infer_instance

private def nc357_first (h : nc357_affine D) :
    siteCohomology D ≅ (derivedLimit A _).obj (DerivedCategory.Plus.Q.obj (nc357_diag D)) :=
  nc357_bridge (globalSections A _) (nc357_complete D) lim (nc357_all D)
    _ (nc357_acyclic h) (nc357_siteIso D _)

private def nc357_restrict :
    lim.mapCochainComplexPlus.obj ((nc357_complete D).mapCochainComplexPlus.obj t.site.I) ⟶
    lim.mapCochainComplexPlus.obj ((nc357_complete D').mapCochainComplexPlus.obj t.site.J) :=
  (nc357_all D).inv.mapCochainComplexPlus.app t.site.I ≫ t.site.sections ≫
    (nc357_all D').hom.mapCochainComplexPlus.app t.site.J

private theorem nc357_restrict_eq :
    (nc357_all D).hom.mapCochainComplexPlus.app t.site.I ≫ nc357_restrict t =
      t.site.sections ≫ (nc357_all D').hom.mapCochainComplexPlus.app t.site.J := by
  dsimp only [nc357_restrict]
  erw [← Category.assoc, ← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp,
    Iso.hom_inv_id, NatTrans.mapCochainComplexPlus_id, NatTrans.id_app, Category.id_comp]

private theorem nc357_restrict_π (n : ℤ) (i : C' × SimplexCategory) :
    (nc357_restrict t).hom.f n ≫ limit.π ((nc357_complete D').obj (t.site.J.obj.X n)) i =
      limit.π ((nc357_complete D).obj (t.site.I.obj.X n)) ((nc357_delta t).obj i) ≫
        (nc357_compMap t (X := t.site.I.obj.X n) (Y := t.site.J.obj.X n)
          (t.site.lift n)).app i := by
  apply (cancel_epi ((nc357_all D).hom.app (t.site.I.obj.X n))).mp
  refine Eq.trans ?_ (nc357_compProjections t n i)
  have e := congrArg (fun f => f.hom.f n) (nc357_restrict_eq t)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ limit.π ((nc357_complete D').obj (t.site.J.obj.X n)) i) e).trans
      (Category.assoc _ _ _))

private def nc357_toLevel (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
    (i : (C × SimplexCategory) × ℕ+ᵒᵈ) :
    ((nc357_diag D).obj.X 0).obj i.1 ⟶ (levelModules D).obj i :=
  nc357_p D _ i ≫ zeroAt D i

private theorem nc357_sectionAt (i : (C × SimplexCategory) × ℕ+ᵒᵈ) :
    (nc357_all D).hom.app ((structureComplex D).obj.X 0) ≫
       limit.π ((nc357_diag D).obj.X 0) i.1 ≫ nc357_toLevel D i = sectionAt D i := by
  let f := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (EtaleChart.structureSheaf D)).hom
  dsimp only [nc357_toLevel]
  erw [← Category.assoc (limit.π _ i.1), ← Category.assoc, nc357_allπ D _ i,
    nc357_π D ((structureComplex D).obj.X 0) i]
  dsimp only [zeroAt, sectionAt]
  erw [← Category.assoc ((globalSections A _).map f), limit.map_π, Category.assoc]
  rfl

private theorem nc357_levelAgrees (i : (C' × SimplexCategory) × ℕ+ᵒᵈ) :
    nc357_toLevel D ((nc357_indices t).obj i) ≫ t.levels i =
      (nc357_compMap t (X := (structureComplex D).obj.X 0)
        (Y := (structureComplex D').obj.X 0) (t.site.base 0)).app i.1 ≫
        nc357_toLevel D' i := by
  dsimp only [nc357_toLevel]
  erw [Category.assoc, nc357_agrees t i, ← Category.assoc, ← Category.assoc (nc357_compMap t
    (X := (structureComplex D).obj.X 0) (Y := (structureComplex D').obj.X 0) (t.site.base 0) |>.app i.1),
    nc357_compMapπ t (X := (structureComplex D).obj.X 0) (Y := (structureComplex D').obj.X 0) (t.site.base 0) i]
  rfl

end Diagram

/-! ### Compatibility of the site comparison with restriction and ordinary sections -/

section Assembly
private theorem nc357_paste {B : Type*} [Category* B] {X X' Y Y' S S' T T' Z Z' : B}
    (s : X ≅ S) (s' : X' ≅ S') (r : Y ≅ T) (r' : Y' ≅ T')
    (a : S ≅ T) (a' : S' ≅ T') (b : T ≅ Z) (b' : T' ≅ Z')
    (u : X ⟶ Y) (u' : X' ⟶ Y') (p : X ⟶ X') (q : Y ⟶ Y') (f : S ⟶ S') (g : Z ⟶ Z')
    (hp : s.hom ≫ f = p ≫ s'.hom) (hu : s.hom ≫ a.hom = u ≫ r.hom)
    (hu' : s'.hom ≫ a'.hom = u' ≫ r'.hom) (hq : u ≫ q = p ≫ u')
    (hb : r.hom ≫ b.hom ≫ g = q ≫ r'.hom ≫ b'.hom) :
    (a ≪≫ b).hom ≫ g = f ≫ (a' ≪≫ b').hom := by
  apply (cancel_epi s.hom).mp
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc s.hom, hu, Category.assoc, hb, ← Category.assoc u, hq,
    ← Category.assoc s.hom, hp, Category.assoc p s'.hom, ← Category.assoc s'.hom, hu']
  simp only [Category.assoc]

variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  [EssentiallySmall.{u} C] [EssentiallySmall.{u} C']
  {D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  {D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}

private def nc357_model (h : nc357_affine D)
    {X : CochainComplex.Plus (Sheaf (EtaleChart.topology D) (ModuleCat.{u} A))}
    (i : structureComplex D ⟶ X) (hi : QuasiIso i.hom) (hx : ∀ n, Injective (X.obj.X n)) :=
  nc357_res lim ((nc357_complete D).mapCochainComplexPlus.map i) (h i hi hx)
    (fun n => nc357_completeInj D _ (hx n))

private theorem nc357_natural (h : nc357_affine D) (h' : nc357_affine D')
    (t : PresentationRestriction D D')
    (b : (derivedLimit A _).obj (DerivedCategory.Plus.Q.obj (nc357_diag D)) ≅
      (derivedLimit A C).obj (DerivedCategory.Plus.Q.obj (cechDiagram D)))
    (b' : (derivedLimit A _).obj (DerivedCategory.Plus.Q.obj (nc357_diag D')) ≅
      (derivedLimit A C').obj (DerivedCategory.Plus.Q.obj (cechDiagram D')))
    (hb : (nc357_model h t.site.i t.site.qi t.site.injI).hom ≫ b.hom ≫ t.cech.pull =
      DerivedCategory.Plus.Q.map (nc357_restrict t) ≫
        (nc357_model h' t.site.j t.site.qj t.site.injJ).hom ≫ b'.hom) :
    (nc357_first h ≪≫ b).hom ≫ t.cech.pull =
      t.site.pull ≫ (nc357_first h' ≪≫ b').hom := by
  exact nc357_paste (nc357_res (globalSections A _) t.site.i t.site.qi t.site.injI)
    (nc357_res (globalSections A _) t.site.j t.site.qj t.site.injJ)
    (nc357_model h t.site.i t.site.qi t.site.injI)
    (nc357_model h' t.site.j t.site.qj t.site.injJ)
    (nc357_first h) (nc357_first h') b b'
    (DerivedCategory.Plus.Q.map ((nc357_all D).hom.mapCochainComplexPlus.app t.site.I))
    (DerivedCategory.Plus.Q.map ((nc357_all D').hom.mapCochainComplexPlus.app t.site.J))
    (DerivedCategory.Plus.Q.map t.site.sections) (DerivedCategory.Plus.Q.map (nc357_restrict t))
    t.site.pull t.cech.pull (nc357_pull t.site)
    (nc357_bridge_res (globalSections A _) (nc357_complete D) lim (nc357_all D)
      t.site.i t.site.qi t.site.injI (nc357_acyclic h) (nc357_siteIso D _)
      (h _ t.site.qi t.site.injI) (fun n => nc357_completeInj D _ (t.site.injI n)))
    (nc357_bridge_res (globalSections A _) (nc357_complete D') lim (nc357_all D')
      t.site.j t.site.qj t.site.injJ (nc357_acyclic h') (nc357_siteIso D' _)
      (h' _ t.site.qj t.site.injJ) (fun n => nc357_completeInj D' _ (t.site.injJ n)))
    (by erw [← DerivedCategory.Plus.Q.map_comp, nc357_restrict_eq, DerivedCategory.Plus.Q.map_comp]; rfl)
    hb

private theorem nc357_unit (h : nc357_affine D)
    (b : (derivedLimit A _).obj (DerivedCategory.Plus.Q.obj (nc357_diag D)) ≅
      (derivedLimit A C).obj (DerivedCategory.Plus.Q.obj (cechDiagram D)))
    (μ : lim.mapCochainComplexPlus.obj (nc357_diag D) ⟶
      lim.mapCochainComplexPlus.obj (cechDiagram D))
    (hμ : ∀ (c : C) (r : ℕ+), μ.hom.f 0 ≫ cochainAt D c r =
      limit.π ((nc357_diag D).obj.X 0) (c, .mk 0) ≫
        nc357_toLevel D ((c, .mk 0), OrderDual.toDual r))
    (hb : lim.rightDerivedFunctorPlusUnit.app (nc357_diag D) ≫ b.hom =
      DerivedCategory.Plus.Q.map μ ≫ lim.rightDerivedFunctorPlusUnit.app (cechDiagram D)) :
    ∃ ν : (globalSections A (EtaleChart.topology D)).mapCochainComplexPlus.obj
        (structureComplex D) ⟶
      (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj (cechDiagram D),
      (∀ (c : C) (r : ℕ+), ν.hom.f 0 ≫ cochainAt D c r =
        sectionAt D ((c, .mk 0), OrderDual.toDual r)) ∧
      (globalSections A (EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app _ ≫
        (nc357_first h ≪≫ b).hom = DerivedCategory.Plus.Q.map ν ≫
        (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _ := by
  let k := (nc357_all D).hom.mapCochainComplexPlus.app (structureComplex D)
  refine ⟨k ≫ μ, fun c r => ?_, ?_⟩
  · exact (Category.assoc (k.hom.f 0) (μ.hom.f 0) (cochainAt D c r)).trans
      ((congrArg (k.hom.f 0 ≫ ·) (hμ c r)).trans
        (nc357_sectionAt (D := D) ((c, .mk 0), OrderDual.toDual r)))
  · have e := nc357_bridge_unit (globalSections A _) (nc357_complete D) lim (nc357_all D)
      (structureComplex D) (nc357_acyclic h) (nc357_siteIso D _)
    erw [Iso.trans_hom, ← Category.assoc, e, Category.assoc, hb,
      DerivedCategory.Plus.Q.map_comp, Category.assoc]
    rfl

end Assembly

/-! ### Affine acyclicity of the structure sheaf -/

section Affine
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
open scoped AlgebraicGeometry

private theorem nc357_transport {B E H : Type*} [Category* B] [Category* E] [Category* H]
    [Abelian B] [Abelian E] [Abelian H] [EnoughInjectives E]
    (F : B ⥤ E) [F.Additive] [F.PreservesHomology] (G : E ⥤ H) [G.Additive]
    (T : B ⥤ H) [T.Additive] (e : T ≅ F ⋙ G)
    (hF : ∀ X, Injective X → G.rightAcyclic (F.obj X))
    (M : B) (hM : G.rightAcyclic (F.obj M))
    {X : CochainComplex.Plus B} (i : inDegreeZero M ⟶ X) (hi : QuasiIso i.hom)
    (hX : ∀ n, Injective (X.obj.X n)) :
    QuasiIso ((T.mapHomologicalComplex _).map i.hom) := by
  let k := F.mapCochainComplexPlus.map i
  have hk : QuasiIso k.hom := HomologicalComplex.quasiIso_map_of_preservesHomology i.hom F
  have ha : ∀ n, G.rightAcyclic (F.obj ((inDegreeZero M).obj.X n)) := by
    intro n
    by_cases hn : n = 0
    · subst n
      exact G.rightAcyclic.prop_of_iso
        (F.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)).symm hM
    exact hF _ (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n hn).injective
  have hq : QuasiIso (((F ⋙ G).mapHomologicalComplex _).map i.hom) :=
    G.quasiIso_mapHomologicalComplex_of_rightAcyclic k.hom
      (F.mapCochainComplexPlus.obj (inDegreeZero M)).property
      (F.mapCochainComplexPlus.obj X).property ha (fun n => hF _ (hX n))
  let a := NatIso.mapHomologicalComplex e (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso
    ((T.mapHomologicalComplex _).map i.hom)
    (((F ⋙ G).mapHomologicalComplex _).map i.hom)
    (Arrow.isoMk (a.app (inDegreeZero M).obj) (a.app X.obj)
      (a.hom.naturality i.hom).symm)).mpr hq

variable {I : Type v} [Category.{u} I] [EssentiallySmall.{u} I] (D : I ⥤ CommAlgCat.{u} A)

private theorem nc357_eval_quasi
    {X : CochainComplex.Plus (Sheaf (EtaleChart.topology D) (ModuleCat.{u} A))}
    (i : structureComplex D ⟶ X) (hi : QuasiIso i.hom) (hX : ∀ n, Injective (X.obj.X n)) :
    QuasiIso ((nc357_eval D).mapCochainComplexPlus.map i).hom := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun j => ?_
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (forget₂ (ModuleCat.{u} A) Ab.{u})).mp
  obtain ⟨F, hF, hp, ⟨e⟩, ⟨a⟩, hx⟩ := nc346_transfer D j
  let R := CommRingCat.of (D.obj j)
  let U := Scheme.Etale.mk (𝟙 (Spec R))
  let G := sheafToPresheaf (Spec R).smallEtaleTopology Ab.{u} ⋙
    (evaluation _ _).obj (op U)
  exact nc357_transport F G _ e hx _ (G.rightAcyclic.prop_of_iso a.symm
    (fibreQC_rightAcyclic (ModuleCat.of R R) U (inferInstanceAs (IsAffine (Spec R))))) i hi hX

end Affine

section LiftData

private theorem nc357_liftData {B E H : Type*} [Category* B] [Category* E] [Category* H]
    [Abelian B] [Abelian E] [Abelian H] [EnoughInjectives B] [EnoughInjectives E]
    (L : B ⥤ H) (L' : E ⥤ H) [L.Additive] [L'.Additive]
    {K X : CochainComplex.Plus B} {K' Y : CochainComplex.Plus E}
    (i : K ⟶ X) (j : K' ⟶ Y) (qi : QuasiIso i.hom) (qj : QuasiIso j.hom)
    (hX : ∀ n, Injective (X.obj.X n))
    (r : L.mapCochainComplexPlus.obj X ⟶ L'.mapCochainComplexPlus.obj Y) :
    ∃ (p : L.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ⟶
        L'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K'))
      (h : IsIso (L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i))),
      letI := h
      L.rightDerivedFunctorPlusUnit.app X ≫
        inv (L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i)) ≫ p ≫
          L'.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map j) =
        DerivedCategory.Plus.Q.map r ≫ L'.rightDerivedFunctorPlusUnit.app Y := by
  have hi : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ qi
  have hj : IsIso (DerivedCategory.Plus.Q.map j) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso E) _ qj
  have := nc357_inj_unit L X hX
  refine ⟨L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) ≫
      inv (L.rightDerivedFunctorPlusUnit.app X) ≫ DerivedCategory.Plus.Q.map r ≫
      L'.rightDerivedFunctorPlusUnit.app Y ≫
      inv (L'.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map j)), inferInstance, ?_⟩
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.inv_hom_id_assoc,
    IsIso.hom_inv_id_assoc]

end LiftData

section CompletedQuasi
variable {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
  (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)

private def nc357_zeroIso :
    (nc357_eval D).obj ((structureComplex D).obj.X 0) ≅ levelModules D :=
  (nc357_eval D).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _) ≪≫ nc357_levelIso D

private theorem nc357_completeQuasi (hd : SurjectivePrecision D) : nc357_affine D := by
  intro X i hi hx
  let j := (nc357_eval D).mapCochainComplexPlus.map i
  have hj : QuasiIso j.hom := nc357_eval_quasi D i hi hx
  refine nc357_pushQuasi j hj ?_ (fun n => nc357_injective D _ (hx n))
  intro n k r
  by_cases hn : n = 0
  · subst n
    let f : (k, OrderDual.toDual (r + 1)) ⟶ (k, OrderDual.toDual r) :=
      (𝟙 k, homOfLE (PNat.lt_add_right r 1).le)
    have hf : Epi ((levelModules D).map f) :=
      (ModuleCat.epi_iff_surjective _).mpr (hd k.1 k.2 r)
    apply (ModuleCat.epi_iff_surjective _).mp
    let e := (nc357_zeroIso D).app (k, OrderDual.toDual r)
    have he : Epi e.inv := inferInstance
    have hcomp : Epi ((levelModules D).map f ≫ e.inv) :=
      @epi_comp _ _ _ _ _ _ hf _ he
    exact @epi_of_epi_fac _ _ _ _ _ _ _ _ hcomp
      ((nc357_zeroIso D).inv.naturality f).symm
  · have h := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (EtaleChart.structureSheaf D) n hn
    exact nc357_pushTransition _ (nc357_injective D _ h.injective) k r

end CompletedQuasi

section LiftToDiagram
variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  [EssentiallySmall.{u} C] [EssentiallySmall.{u} C']
  {D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  {D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}

private def nc357_diagramLift (h : nc357_affine D) (h' : nc357_affine D')
    (t : PresentationRestriction D D') :
    RestrictionLift (𝟭 ((C × SimplexCategory) ⥤ ModuleCat.{u} A))
      (𝟭 ((C' × SimplexCategory) ⥤ ModuleCat.{u} A))
      (nc357_delta t) (nc357_diag D) (nc357_diag D') := by
  let i := (nc357_complete D).mapCochainComplexPlus.map t.site.i
  let j := (nc357_complete D').mapCochainComplexPlus.map t.site.j
  let L := lim (J := C × SimplexCategory) (C := ModuleCat.{u} A)
  let L' := lim (J := C' × SimplexCategory) (C := ModuleCat.{u} A)
  have qi : QuasiIso i.hom := h t.site.i t.site.qi t.site.injI
  have qj : QuasiIso j.hom := h' t.site.j t.site.qj t.site.injJ
  let X := (nc357_complete D).mapCochainComplexPlus.obj t.site.I
  let Y := (nc357_complete D').mapCochainComplexPlus.obj t.site.J
  have hX : ∀ n, Injective (X.obj.X n) := fun n => nc357_completeInj D _ (t.site.injI n)
  have hY : ∀ n, Injective (Y.obj.X n) := fun n => nc357_completeInj D' _ (t.site.injJ n)
  have p := nc357_liftData L L' i j qi qj hX (nc357_restrict t)
  refine {
    base := fun n => nc357_compMap t (X := (structureComplex D).obj.X n)
      (Y := (structureComplex D').obj.X n) (t.site.base n)
    base_chain := fun m n => nc357_compSquare t ((structureComplex D).obj.d m n)
      ((structureComplex D').obj.d m n) _ _ (t.site.base_chain m n)
    I := X, J := Y, i := i, j := j, qi := qi, qj := qj, injI := hX, injJ := hY
    lift := fun n => nc357_compMap t (X := t.site.I.obj.X n)
      (Y := t.site.J.obj.X n) (t.site.lift n)
    chain := fun m n => nc357_compSquare t (t.site.I.obj.d m n) (t.site.J.obj.d m n) _ _
      (t.site.chain m n)
    square := fun n => nc357_compSquare t (t.site.i.hom.f n) (t.site.j.hom.f n) _ _
      (t.site.square n)
    sections := nc357_restrict t
    projections := nc357_restrict_π t
    pull := p.choose
    invertible := p.choose_spec.choose
    computes := p.choose_spec.choose_spec }

end LiftToDiagram

section Finish
variable (A)

/-- The remaining comparison after taking the precision limit. The two lifts need
only agree after projection to each finite precision. -/
private def nc357_algebra : Prop :=
  ∃ b : ∀ {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
      (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A), SurjectivePrecision D →
      ((derivedLimit A _).obj (DerivedCategory.Plus.Q.obj (nc357_diag D)) ≅
       (derivedLimit A C).obj (DerivedCategory.Plus.Q.obj (cechDiagram D))),
    (∀ {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
      (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) (hD : SurjectivePrecision D),
      ∃ μ : lim.mapCochainComplexPlus.obj (nc357_diag D) ⟶
          lim.mapCochainComplexPlus.obj (cechDiagram D),
        (∀ (c : C) (r : ℕ+), μ.hom.f 0 ≫ cochainAt D c r =
          limit.π ((nc357_diag D).obj.X 0) (c, .mk 0) ≫
            nc357_toLevel D ((c, .mk 0), OrderDual.toDual r)) ∧
        lim.rightDerivedFunctorPlusUnit.app (nc357_diag D) ≫ (b D hD).hom =
          DerivedCategory.Plus.Q.map μ ≫ lim.rightDerivedFunctorPlusUnit.app (cechDiagram D)) ∧
    ∀ {C C' : Type v} [Category.{u} C] [Category.{u} C'] [EssentiallySmall.{u} C]
      [EssentiallySmall.{u} C'] (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
      (D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) (hD : SurjectivePrecision D)
      (hD' : SurjectivePrecision D') (U : C' ⥤ C)
      (s : RestrictionLift (𝟭 ((C × SimplexCategory) ⥤ ModuleCat.{u} A))
        (𝟭 ((C' × SimplexCategory) ⥤ ModuleCat.{u} A))
        (U.prod (𝟭 SimplexCategory)) (nc357_diag D) (nc357_diag D'))
      (t : RestrictionLift (𝟭 (C ⥤ ModuleCat.{u} A)) (𝟭 (C' ⥤ ModuleCat.{u} A))
        U (cechDiagram D) (cechDiagram D'))
      (l : ∀ i : (C' × SimplexCategory) × ℕ+ᵒᵈ,
        (levelModules D).obj ((U.obj i.1.1, i.1.2), i.2) ⟶ (levelModules D').obj i),
      (∀ i, nc357_toLevel D ((U.obj i.1.1, i.1.2), i.2) ≫ l i = (s.base 0).app i.1 ≫ nc357_toLevel D' i) →
      (∀ c a r, (t.base (a : ℕ)).app c ≫ projectDegree D' c a r =
        projectDegree D (U.obj c) a r ≫ l ((c, .mk a), r)) →
      (b D hD).hom ≫ t.pull = s.pull ≫ (b D' hD').hom

end Finish

/-! ### Restriction on derived limits

The universal property of the derived functor gives a map for each reindexing.
The equations on a restriction lift determine that same map on any resolution. -/

namespace SimplexEdges

section
open DerivedCategory.Plus
variable {B E H : Type*} [Category* B] [Category* E] [Category* H]
  [Abelian B] [Abelian E] [Abelian H] [EnoughInjectives B] [EnoughInjectives E]
  (F : B ⥤ H) (G : E ⥤ H) (W : B ⥤ E) [F.Additive] [G.Additive] [W.Additive]
  [W.PreservesHomology] (η : F ⟶ W ⋙ G)

/-- The ordinary restriction extends to the derived functors since reindexing is exact. -/
private theorem derive :
    ∃ p : Q ⋙ F.rightDerivedFunctorPlus ⟶
      W.mapCochainComplexPlus ⋙ Q ⋙ G.rightDerivedFunctorPlus, ∀ K,
      F.rightDerivedFunctorPlusUnit.app K ≫ p.app K =
      Q.map (η.mapCochainComplexPlus.app K) ≫
        G.rightDerivedFunctorPlusUnit.app (W.mapCochainComplexPlus.obj K) := by
  let T := W.mapCochainComplexPlus ⋙ Q ⋙ G.rightDerivedFunctorPlus
  have h : (CochainComplex.Plus.quasiIso B).IsInvertedBy T := by
    intro K L f hf
    have : QuasiIso f.hom := hf
    have : IsIso (Q.map (W.mapCochainComplexPlus.map f)) :=
      Localization.inverts _ (CochainComplex.Plus.quasiIso E) _
        (show QuasiIso (W.mapCochainComplexPlus.map f).hom from
          HomologicalComplex.quasiIso_map_of_preservesHomology f.hom W)
    exact G.rightDerivedFunctorPlus.map_isIso _
  let e := Localization.fac T h Q
  let b : F.mapCochainComplexPlus ⋙ Q ⟶ T :=
    Functor.whiskerRight η.mapCochainComplexPlus Q ≫
      Functor.whiskerLeft W.mapCochainComplexPlus G.rightDerivedFunctorPlusUnit
  let a := F.rightDerivedFunctorPlus.rightDerivedDesc F.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso B) _ (b ≫ e.inv)
  refine ⟨Functor.whiskerLeft Q a ≫ e.hom, fun K => ?_⟩
  have eq : F.rightDerivedFunctorPlusUnit.app K ≫ a.app (Q.obj K) = (b ≫ e.inv).app K :=
    F.rightDerivedFunctorPlus.rightDerived_fac_app F.rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso B) _ _ K
  rw [NatTrans.comp_app, Functor.whiskerLeft_app, ← Category.assoc, eq, NatTrans.comp_app,
    Category.assoc, e.inv_hom_id_app, Category.comp_id]
  rfl
end

section
open DerivedCategory.Plus
variable {C : Type v} {D : Type w} [Category.{u} C] [Category.{u} D]
  [EssentiallySmall.{u} C] [EssentiallySmall.{u} D] (U : D ⥤ C)

private def reindex (A : Type u) [CommRing A] {C : Type v} {D : Type w}
    [Category.{u} C] [Category.{u} D] (U : D ⥤ C) :=
  (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj U

private instance reindex_add : (reindex A U).Additive := by dsimp only [reindex]; infer_instance
private instance reindex_exact : (reindex A U).PreservesHomology := by
  exact inferInstanceAs ((Functor.whiskeringLeft D C (ModuleCat.{u} A)).obj U).PreservesHomology

private def pre : (lim (C := ModuleCat.{u} A)) ⟶ reindex A U ⋙ lim where
  app X := limit.pre X U
  naturality _ _ f := limit.map_pre f U

private def R (A : Type u) [CommRing A] (C : Type v) [Category.{u} C] [EssentiallySmall.{u} C] :=
  Q ⋙ derivedLimit A C

variable {K X : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)}
  {L Y : CochainComplex.Plus (D ⥤ ModuleCat.{u} A)}

private def restrict (f : (reindex A U).mapCochainComplexPlus.obj K ⟶ L) :
    (R A C).obj K ⟶ (R A D).obj L :=
  (derive lim lim (reindex A U) (pre U)).choose.app K ≫ (R A D).map f

private def ordinary (f : (reindex A U).mapCochainComplexPlus.obj K ⟶ L) :
    lim.mapCochainComplexPlus.obj K ⟶ lim.mapCochainComplexPlus.obj L :=
  (pre U).mapCochainComplexPlus.app K ≫ lim.mapCochainComplexPlus.map f

private theorem ordinary_π (f : (reindex A U).mapCochainComplexPlus.obj K ⟶ L) (n : ℤ) (d : D) :
    (ordinary U f).hom.f n ≫ limit.π (L.obj.X n) d =
      limit.π (K.obj.X n) (U.obj d) ≫ (f.hom.f n).app d := by
  suffices (limit.pre (K.obj.X n) U ≫ lim.map (f.hom.f n)) ≫ limit.π (L.obj.X n) d =
      limit.π (K.obj.X n) (U.obj d) ≫ (f.hom.f n).app d from this
  erw [Category.assoc, limit.map_π, limit.pre_π_assoc]

private theorem restrict_unit (f : (reindex A U).mapCochainComplexPlus.obj K ⟶ L) :
    lim.rightDerivedFunctorPlusUnit.app K ≫ restrict U f =
      Q.map (ordinary U f) ≫ lim.rightDerivedFunctorPlusUnit.app L := by
  have h := (derive lim lim (reindex A U) (pre U)).choose_spec K
  dsimp only [restrict, ordinary]
  erw [← Category.assoc, h, Category.assoc, Q.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (lim.rightDerivedFunctorPlusUnit.naturality f).symm

private theorem restrict_square (i : K ⟶ X) (j : L ⟶ Y)
    (f : (reindex A U).mapCochainComplexPlus.obj K ⟶ L)
    (g : (reindex A U).mapCochainComplexPlus.obj X ⟶ Y)
    (h : (reindex A U).mapCochainComplexPlus.map i ≫ g = f ≫ j) :
    (R A C).map i ≫ restrict U g = restrict U f ≫ (R A D).map j := by
  let p := (derive lim lim (reindex A U) (pre U)).choose
  have e : (R A C).map i ≫ p.app X =
      p.app K ≫ (R A D).map ((reindex A U).mapCochainComplexPlus.map i) := p.naturality i
  dsimp only [restrict]
  erw [← Category.assoc, e, Category.assoc, ← Functor.map_comp, h, Functor.map_comp,
    Category.assoc]
  rfl

private theorem R_iso (i : K ⟶ X) (h : QuasiIso i.hom) : IsIso ((R A C).map i) := by
  have : IsIso (Q.map i) := Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ h
  exact (derivedLimit A C).map_isIso _

private def base (s : RestrictionLift (𝟭 (C ⥤ ModuleCat.{u} A))
    (𝟭 (D ⥤ ModuleCat.{u} A)) U K L) : (reindex A U).mapCochainComplexPlus.obj K ⟶ L :=
  ObjectProperty.homMk { f := s.base, comm' := fun i j _ => (s.base_chain i j).symm }

private theorem determined {V : Type*} [Category* V] {A B C D E : V}
    (i : A ⟶ B) (j : C ⟶ D) (a : E ⟶ B) (x y : A ⟶ C) (g : B ⟶ D)
    [hi : IsIso i] [hj : IsIso j] [ha : IsIso a] (h : i ≫ g = y ≫ j)
    (hx : a ≫ inv i ≫ x ≫ j = a ≫ g) : x = y := by
  apply (cancel_epi (a ≫ inv i)).mp
  apply (cancel_mono j).mp
  simp only [Category.assoc, hx, ← h, IsIso.inv_hom_id_assoc]

private theorem lift_independent (s : RestrictionLift (𝟭 (C ⥤ ModuleCat.{u} A))
    (𝟭 (D ⥤ ModuleCat.{u} A)) U K L) : s.pull = restrict U (base U s) := by
  let g : (reindex A U).mapCochainComplexPlus.obj s.I ⟶ s.J :=
    ObjectProperty.homMk { f := s.lift, comm' := fun i j _ => (s.chain i j).symm }
  have e : ordinary U g = s.sections := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    exact fun n => limit.hom_ext fun d => (ordinary_π U g n d).trans (s.projections n d).symm
  have h := restrict_square U s.i s.j (base U s) g
    (by apply ObjectProperty.hom_ext; apply HomologicalComplex.hom_ext; exact s.square)
  have hi : IsIso ((R A C).map s.i) := R_iso s.i s.qi
  have hj : IsIso ((R A D).map s.j) := R_iso s.j s.qj
  have hu := nc357_inj_unit lim s.I s.injI
  refine determined (ha := hu) (hi := hi) (hj := hj) ((R A C).map s.i) ((R A D).map s.j)
    (lim.rightDerivedFunctorPlusUnit.app s.I) _ _ _ h ?_
  erw [restrict_unit, e]
  exact s.computes
end
end SimplexEdges

/-! ### Alternating cofaces of a resolved cosimplicial module

The extra degeneracy contracts the augmented alternating complex of an injective
cosimplicial object. Apply the two edge criteria of GB §5 with the resolution
degree first, so both edges enter the same summand in degree zero. -/

namespace SimplexEdges
-- Contraction as in CompletedSiteSections.FirstComparison.Alexander, here for Δ alone.
local notation "upN" => ComplexShape.up ℕ
section
open AlgebraicTopology SimplexCategory
open scoped Simplicial

/-- Adjoin a new least vertex to a simplex. -/
private def addVertex {a b : SimplexCategory} (g : a ⟶ b) : ⦋a.len+1⦌ ⟶ ⦋b.len+1⦌ :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases 0 (fun i => (g.toOrderHom i).succ), by
      intro i j h
      cases i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim (not_lt_of_ge h (Fin.succ_pos i))
        | succ j =>
          exact Fin.succ_le_succ_iff.mpr (g.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h))⟩

private def decalage : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len+1⦌
  map g := addVertex g
  map_id a := by
    ext i : 3
    cases i using Fin.cases <;> rfl
  map_comp g h := by
    ext i : 3
    cases i using Fin.cases <;> rfl

private theorem decalage_delta {n : ℕ} (i : Fin (n+2)) :
    decalage.map (δ i) = δ i.succ := by
  ext j : 3
  cases j using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero i).symm
  | succ j => exact (Fin.succ_succAbove_succ i j).symm

private def skipVertex : 𝟭 SimplexCategory ⟶ decalage where
  app a := δ (0 : Fin (a.len+2))
  naturality {a b} g := by
    ext i : 3
    change (0 : Fin (b.len+2)).succAbove (g.toOrderHom i) =
      (addVertex g).toOrderHom ((0 : Fin (a.len+2)).succAbove i)
    rw [Fin.succAbove_zero, Fin.succAbove_zero]
    rfl

variable {V : Type*} [Category* V] [Abelian V]

/-- Restriction to the old vertices is split in each degree by a codegeneracy.
For an injective cosimplicial object we can choose a natural retraction. -/
private theorem extra_degeneracy (L : SimplexCategory ⥤ V) [Injective L] :
    ∃ s : decalage ⋙ L ⟶ L, Functor.whiskerRight skipVertex L ≫ s = 𝟙 L := by
  let v : L ⟶ decalage ⋙ L := Functor.whiskerRight skipVertex L
  have : Mono v := by
    apply (NatTrans.mono_iff_mono_app' _ _).mpr
    intro a
    apply mono_of_mono_fac (f := L.map (σ (0 : Fin (a.len+1)))) (h := 𝟙 (L.obj a))
    change L.map (δ (Fin.castSucc (0 : Fin (a.len+1)))) ≫ L.map (σ _) = _
    rw [← L.map_comp, δ_comp_σ_self, L.map_id]
  exact ⟨Injective.factorThru (𝟙 L) v, Injective.comp_factorThru _ _⟩

private theorem contraction_quasi {D : Type*} [Category D] [Abelian D]
    (K : CochainComplex D ℕ) (M : D)
    (ε : K.X 0 ⟶ M) (η : M ⟶ K.X 0) (s : ∀ n, K.X (n + 1) ⟶ K.X n)
    (hη : η ≫ K.d 0 1 = 0) (hsplit : η ≫ ε = 𝟙 M)
    (hz : K.d 0 1 ≫ s 0 + ε ≫ η = 𝟙 (K.X 0))
    (hs : ∀ n, K.d (n + 1) (n + 2) ≫ s (n + 1) + s n ≫ K.d n (n + 1) = 𝟙 _) :
    QuasiIso ((CochainComplex.fromSingle₀Equiv K M).symm ⟨η, hη⟩) := by
  let p := (CochainComplex.toSingle₀Equiv K M).symm ε
  let q := (CochainComplex.fromSingle₀Equiv K M).symm ⟨η, hη⟩
  have hp : p.f 0 = ε := CochainComplex.toSingle₀Equiv_symm_apply_f_zero _
  have hq : q.f 0 = η := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have hinv : q ≫ p = 𝟙 _ := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, hp, hq]
    exact hsplit
  let H : Homotopy (𝟙 K) (p ≫ q) :=
    { hom i := match i with
        | 0 => fun _ => 0
        | n + 1 => Pi.single (M := fun j => K.X (n + 1) ⟶ K.X j) n (s n)
      zero i j hij := by
        cases i with
        | zero => rfl
        | succ n =>
          exact Pi.single_eq_of_ne (fun h : j = n => hij (by subst j; rfl)) _
      comm i := by
        cases i with
        | zero =>
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, hp, hq,
            Pi.single_eq_same, add_zero] using hz.symm
        | succ n =>
          have hpn : p.f (n + 1) = 0 := CochainComplex.toSingle₀Equiv_symm_apply_f_succ _ _
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, hpn, zero_comp,
            Pi.single_eq_same, add_zero] using (hs n).symm }
  exact homotopyEquivalences_le_quasiIso _ _ _
    ⟨⟨q, p, Homotopy.ofEq hinv, H.symm⟩, rfl⟩

private theorem alternating_d (L : SimplexCategory ⥤ V) (n : ℕ) :
    ((alternatingCofaceMapComplex V).obj L).d n (n+1) = AlternatingCofaceMapComplex.objD L n := by
  exact CochainComplex.of_d (fun k => L.obj ⦋k⦌) _ n

private theorem alternating_zero (L : SimplexCategory ⥤ V) :
    ((alternatingCofaceMapComplex V).obj L).d 0 1 = L.map (δ (0 : Fin 2)) - L.map (δ (1 : Fin 2)) := by
  erw [alternating_d L 0, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    sub_eq_add_neg]
  rfl

/-- The retraction supplies the contracting homotopy for alternating cofaces.
The component at the new vertex gives the augmentation in degree zero. -/
private theorem cone_quasi (L : SimplexCategory ⥤ V) [Injective L] (M : V)
    (η : M ⟶ L.obj ⦋0⦌) [Mono η]
    (he : η ≫ L.map (δ (0 : Fin 2)) = η ≫ L.map (δ (1 : Fin 2)))
    (h : η ≫ ((alternatingCofaceMapComplex V).obj L).d 0 1 = 0)
    (hl : ∀ s : decalage ⋙ L ⟶ L, ∃ ε : L.obj ⦋0⦌ ⟶ M,
      ε ≫ η = L.map (δ (1 : Fin 2)) ≫ s.app ⦋0⦌) :
    QuasiIso ((CochainComplex.fromSingle₀Equiv ((alternatingCofaceMapComplex V).obj L) M).symm ⟨η, h⟩) := by
  obtain ⟨s, hs⟩ := extra_degeneracy L
  obtain ⟨ε, hε⟩ := hl s
  have hz (n : ℕ) : CosimplicialObject.δ L (0 : Fin (n+2)) ≫ s.app ⦋n⦌ = 𝟙 _ :=
    NatTrans.congr_app hs ⦋n⦌
  have hu (n : ℕ) (i : Fin (n+2)) :
      CosimplicialObject.δ L i.succ ≫ s.app ⦋n+1⦌ = s.app ⦋n⦌ ≫ CosimplicialObject.δ L i := by
    have hn := s.naturality (δ i)
    rw [Functor.comp_map, decalage_delta] at hn
    exact hn
  refine contraction_quasi ((alternatingCofaceMapComplex V).obj L) M ε η (fun n => s.app ⦋n⦌) h ?_ ?_ ?_
  · apply (cancel_mono η).mp
    erw [Category.assoc, hε, ← Category.assoc, ← he, Category.assoc, hz, Category.comp_id, Category.id_comp]
  · erw [alternating_zero L, Preadditive.sub_comp, hz, hε, sub_add_cancel]
    rfl
  · intro n
    erw [alternating_d L (n+1), alternating_d L n]
    let r (k : ℕ) : L.obj ⦋k+1⦌ ⟶ L.obj ⦋k⦌ := s.app ⦋k⦌
    change AlternatingCofaceMapComplex.objD L (n+1) ≫ r (n+1) +
      r n ≫ AlternatingCofaceMapComplex.objD L n = 𝟙 (L.obj ⦋n+1⦌)
    simp only [AlternatingCofaceMapComplex.objD, Preadditive.comp_sum, Preadditive.sum_comp,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    erw [Fin.sum_univ_succ fun i : Fin (n+3) =>
      (-1 : ℤ) ^ i.val • (CosimplicialObject.δ L i ≫ r (n+1))]
    have h₀ : CosimplicialObject.δ L (0 : Fin (n+3)) ≫ r (n+1) = 𝟙 _ := hz _
    have h₁ (i : Fin (n+2)) : CosimplicialObject.δ L i.succ ≫ r (n+1) =
        r n ≫ CosimplicialObject.δ L i := hu _ i
    simp only [Fin.val_zero, pow_zero, one_zsmul, h₀, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, h₁, Finset.sum_neg_distrib]
    abel

private def otherVertex (L : SimplexCategory ⥤ V) :
    (Functor.const _).obj (L.obj ⦋0⦌) ⟶ decalage ⋙ L where
  app n := L.map (SimplexCategory.const _ _ 0)
  naturality {i j} g := by
    erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, ← L.map_comp]
    rfl

private theorem cone_killed {L : SimplexCategory ⥤ V} (c : Cone L) :
    c.π.app ⦋0⦌ ≫ ((alternatingCofaceMapComplex V).obj L).d 0 1 = 0 := by
  erw [alternating_zero, Preadditive.comp_sub, c.w, c.w, sub_self]

private theorem cone_edge {L : SimplexCategory ⥤ V} [Injective L] (c : Cone L) (hc : IsLimit c) :
    QuasiIso ((CochainComplex.fromSingle₀Equiv ((alternatingCofaceMapComplex V).obj L) c.pt).symm
      ⟨_, cone_killed c⟩) := by
  have : Mono (c.π.app ⦋0⦌) := by
    constructor
    intro Z a b e
    apply hc.hom_ext
    intro n
    rw [← c.w (SimplexCategory.const ⦋0⦌ n 0), ← Category.assoc, e, Category.assoc]
  apply cone_quasi L _ _ (by rw [c.w, c.w])
  intro s
  let d : Cone L := ⟨L.obj ⦋0⦌, otherVertex L ≫ s⟩
  refine ⟨hc.lift d, (hc.fac d ⦋0⦌).trans ?_⟩
  change L.map (SimplexCategory.const _ _ 0) ≫ _ = _
  erw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = δ (1 : Fin 2) from SimplexCategory.Hom.ext_zero_left _ _]
  rfl

open Preadditive HomologicalComplex₂

attribute [local instance] AffineCris.cochainSigns

/-- The signs for the total differential are those of the edge criteria
in GB §5, with resolution degree first. -/
private theorem edge_d [HasCountableCoproducts V] (B : HomologicalComplex₂ V upN upN)
    (p q n : ℕ) (h : p + q = n) (h₁ : p + 1 + q = n + 1) (h₂ : p + (q + 1) = n + 1) :
    B.ιTotal upN p q n h ≫ (B.total upN).d n (n+1) =
      (B.d p (p+1)).f q ≫ B.ιTotal upN (p+1) q (n+1) h₁ +
        ComplexShape.ε₂ upN upN upN (p, q) •
          ((B.X p).d q (q+1) ≫ B.ιTotal upN p (q+1) (n+1) h₂) := by
  rw [HomologicalComplex₂.total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel p (p+1) from rfl) q (n+1) h₁,
    B.d₂_eq upN p (show (upN).Rel q (q+1) from rfl) (n+1) h₂]
  exact congrArg (fun x ↦ x + _) (one_smul ℤˣ _)

private def edge_map [HasCountableCoproducts V] (G : CochainComplex V ℕ)
    (B : HomologicalComplex₂ V upN upN)
    (f : ((CochainComplex.single₀ V).mapHomologicalComplex upN).obj G ⟶ B)
    (hf : ∀ p, QuasiIso (f.f p)) :
    {t : G ⟶ B.total upN // QuasiIso t} := by
  let k (p : ℕ) := (f.f p).f 0
  have hh (p : ℕ) : k p ≫ (B.d p (p+1)).f 0 = G.d p (p+1) ≫ k (p+1) := by
    have h := congrArg (fun g => g.f 0) (f.comm p (p+1))
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
    erw [CochainComplex.single₀_map_f_zero] at h
    exact h
  have hv (p : ℕ) : k p ≫ (B.X p).d 0 1 = 0 := by
    have h := (f.f p).comm 0 1
    erw [HomologicalComplex.single_obj_d, zero_comp] at h
    exact h
  let t : G ⟶ B.total upN :=
    CochainComplex.ofHom (fun p => k p ≫ B.ιTotal upN p 0 p rfl) (fun p => by
      symm
      rw [Category.assoc, edge_d B p 0 p rfl rfl (by omega), comp_add, ← Category.assoc (k p),
        hh, Category.assoc, Linear.comp_units_smul, ← Category.assoc (k p), hv, zero_comp,
        smul_zero, add_zero])
  exact ⟨t, AffineCris.quasiIso_of_rowEdge G f hf t (fun p => rfl)⟩

private def edgeFamily {G : CochainComplex V ℕ} {B : HomologicalComplex₂ V upN upN}
    (l : ∀ n, (CochainComplex.single₀ _).obj (G.X n) ⟶ B.X n)
    (h : ∀ p q, (l p).f 0 ≫ (B.d p q).f 0 = G.d p q ≫ (l q).f 0) :
    ((CochainComplex.single₀ V).mapHomologicalComplex upN).obj G ⟶ B where
  f := l
  comm' p q _ := by
    apply HomologicalComplex.from_single_hom_ext
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero]
    exact h p q

variable [HasCountableCoproducts V]
private instance altZero : (alternatingCofaceMapComplex V).PreservesZeroMorphisms where
  map_zero _ _ := by ext n : 1; rfl

local notation "alt" => alternatingCofaceMapComplex V
local notation "dB" => Functor.mapHomologicalComplex (alt) upN

private def tot : CochainComplex (SimplexCategory ⥤ V) ℕ ⥤ CochainComplex V ℕ where
  obj K := total ((dB).obj K) upN
  map f := total.map ((dB).map f) upN
  map_id K := by rw [CategoryTheory.Functor.map_id, total.map_id]
  map_comp f g := by rw [Functor.map_comp, total.map_comp]

private def incl (K : CochainComplex (SimplexCategory ⥤ V) ℕ) (p q n : ℕ) (h : p+q=n) :
    (K.X p).obj ⦋q⦌ ⟶ (tot.obj K).X n :=
  ιTotal ((dB).obj K) upN p q n h

private theorem incl_map {K L : CochainComplex (SimplexCategory ⥤ V) ℕ} (f : K ⟶ L)
    (p q n : ℕ) (h : p+q=n) :
    incl K p q n h ≫ (tot.map f).f n = (f.f p).app ⦋q⦌ ≫ incl L p q n h :=
  ιTotal_map _ _ ((dB).map f) upN p q n h

private theorem left [HasLimitsOfShape SimplexCategory V]
    [(lim (J := SimplexCategory) (C := V)).Additive]
    (K : CochainComplex (SimplexCategory ⥤ V) ℕ) [∀ n, Injective (K.X n)] :
    ∃ t : (lim.mapHomologicalComplex upN).obj K ⟶ tot.obj K, QuasiIso t ∧
      ∀ n, t.f n = limit.π (K.X n) ⦋0⦌ ≫ incl K n 0 n rfl := by
  let B : HomologicalComplex₂ V upN upN := (dB).obj K
  let G := (lim.mapHomologicalComplex upN).obj K
  let l : ∀ n, (CochainComplex.single₀ V).obj (G.X n) ⟶ B.X n := fun n =>
    (CochainComplex.fromSingle₀Equiv ((alt).obj (K.X n)) _).symm
      ⟨_, cone_killed (limit.cone (K.X n))⟩
  have hl (n) : (l n).f 0 = limit.π (K.X n) ⦋0⦌ :=
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have h (p q : ℕ) : (l p).f 0 ≫ (B.d p q).f 0 = G.d p q ≫ (l q).f 0 := by
    rw [hl, hl]
    exact (limit.map_π (K.d p q) _).symm
  let t := edge_map G B (edgeFamily l h) (fun n => cone_edge _ (limit.isLimit (K.X n)))
  exact ⟨t.val, t.property, fun n => congrArg (· ≫ incl K n 0 n rfl) (hl n)⟩

private theorem right {X : SimplexCategory ⥤ V} {K : CochainComplex (SimplexCategory ⥤ V) ℕ}
    (i : (CochainComplex.single₀ _).obj X ⟶ K) [QuasiIso i] :
    ∃ t : (alt).obj X ⟶ tot.obj K, QuasiIso t ∧
      ∀ n, t.f n = (i.f 0).app ⦋n⦌ ≫ incl K 0 n n (Nat.zero_add _) := by
  let B : HomologicalComplex₂ V upN upN := (dB).obj K
  let G := (alt).obj X
  let ev (n : ℕ) := (evaluation SimplexCategory V).obj ⦋n⦌
  let l (n : ℕ) : (CochainComplex.single₀ _).obj (G.X n) ⟶ B.flip.X n :=
    (HomologicalComplex.singleMapHomologicalComplex (ev n) upN 0).inv.app X ≫
      ((ev n).mapHomologicalComplex _).map i
  have hl (n : ℕ) : (l n).f 0 = (ev n).map (i.f 0) := by
    dsimp only [l]
    erw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Category.assoc, Functor.mapHomologicalComplex_map_f]
    simp
    erw [Category.id_comp, Category.id_comp]
  have h (p q : ℕ) : (l p).f 0 ≫ (B.flip.d p q).f 0 = G.d p q ≫ (l q).f 0 := by
    erw [hl, hl]
    exact ((alt).map (i.f 0)).comm p q
  have hq (n : ℕ) : QuasiIso (l n) := by
    have : (ev n).PreservesHomology := by dsimp only [ev]; infer_instance
    exact quasiIso_comp
      ((HomologicalComplex.singleMapHomologicalComplex (ev n) upN 0).inv.app X)
      (((ev n).mapHomologicalComplex _).map i)
  let k (q : ℕ) := (l q).f 0
  have hv (q : ℕ) : k q ≫ (B.d 0 1).f q = 0 := by
    have e := (l q).comm 0 1
    erw [HomologicalComplex.single_obj_d, zero_comp] at e
    exact e
  let t : G ⟶ B.total upN :=
    CochainComplex.ofHom (fun q => k q ≫ B.ιTotal upN 0 q q (Nat.zero_add _)) (fun q => by
      symm
      have hs : ComplexShape.ε₂ upN upN upN (0, q) = 1 := pow_zero (-1 : ℤˣ)
      rw [Category.assoc, edge_d B 0 q q (Nat.zero_add _) (by omega) (Nat.zero_add _),
        hs, one_smul, comp_add, ← Category.assoc (k q), hv, zero_comp, zero_add,
        ← Category.assoc (k q)]
      exact (congrArg (· ≫ _) (h q (q+1))).trans (Category.assoc _ _ _))
  exact ⟨t, AffineCris.quasiIso_of_columnEdge G (edgeFamily (B := B.flip) l h) hq t
    (fun _ => rfl), fun n => congrArg (· ≫ incl K 0 n n (Nat.zero_add _)) (hl n)⟩

end
end SimplexEdges

/-! ### Normalization by the dual Dold–Kan projector -/

namespace SimplexEdges

-- Dual projector of RelativeTotal.Normalize, for the joint kernels in ChartSite.
section
open CategoryTheory Limits SimplexCategory AlgebraicTopology DoldKan Opposite
open scoped Simplicial
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
variable (X : CosimplicialObject (ModuleCat.{u} A))
private def project (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem project_d (n : ℕ) :
    project X n ≫ AlternatingCofaceMapComplex.objD X n =
      AlternatingCofaceMapComplex.objD X n ≫ project X (n+1) := by
  have hp := (PInfty (X := X.op)).comm (n+1) n
  rw [AlternatingFaceMapComplex.obj_d_eq] at hp
  rw [AlternatingCofaceMapComplex.d_eq_unop_d]
  exact congrArg Quiver.Hom.unop hp.symm

private theorem project_mem (n : ℕ) (x : X.obj ⦋n⦌) :
    project X n x ∈ cosimplicialNormSubmodule X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (mem_cosimplicialNormSubmodule_succ X n _).mpr
    intro i
    have e : project X (n+1) ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom e x

private theorem project_fixed (n : ℕ) (x : cosimplicialNormSubmodule X n) :
    project X n x.val = x.val := by
  let a : ModuleCat.of A (cosimplicialNormSubmodule X n) ⟶ X.obj ⦋n⦌ :=
    ModuleCat.ofHom (cosimplicialNormSubmodule X n).subtype
  have hv : DegeneraciesVanish (X := X.op) (n := n) a.op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).2
      intro i
      have hz : a ≫ X.σ i = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun y => (mem_cosimplicialNormSubmodule_succ X n y.val).mp y.property i)
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp hv
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  have ee : a ≫ project X n = a := congrArg Quiver.Hom.unop he
  exact ConcreteCategory.congr_hom ee x

private theorem alt_d (n : ℕ) :
    ((Alt).obj X).d n (n+1) = AlternatingCofaceMapComplex.objD X n :=
  CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n

private def unopIso : (Alt).obj X ≅ ((alternatingFaceMapComplex _).obj X.op).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i+1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change (((alternatingFaceMapComplex _).obj X.op).d (i+1) i).unop =
      (AlternatingCofaceMapComplex.obj X).d i (i+1)
    refine (congrArg Quiver.Hom.unop (AlternatingFaceMapComplex.obj_d_eq X.op i)).trans ?_
    exact (AlternatingCofaceMapComplex.d_eq_unop_d X i).symm.trans
      (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i).symm)

variable {C : Type v} [Category.{u} C] (M : C ⥤ CosimplicialObject (ModuleCat.{u} A)) (c : C)

local notation "N" => Functor.obj (HomologicalComplex.asFunctor (normalizedCochains M)) c

private theorem norm_d (n : ℕ) (x : (N).X n) :
    (((N).d n (n+1)) x).val = AlternatingCofaceMapComplex.objD (M.obj c) n x.val := by
  dsimp only [HomologicalComplex.asFunctor, normalizedCochains, CochainComplex.of]
  rw [CochainComplex.of_d]
  have e : cosimplicialCofaceSum (M.obj c) n =
      (AlternatingCofaceMapComplex.objD (M.obj c) n).hom := by
    simp only [cosimplicialCofaceSum, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
      ModuleCat.hom_zsmul, CosimplicialObject.δ]
  exact DFunLike.congr_fun e x.val

private def inc : N ⟶ (Alt).obj (M.obj c) :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (cosimplicialNormSubmodule (M.obj c) n).subtype)
    fun n => by
      rw [alt_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => norm_d M c n x)

private def retractNorm : (Alt).obj (M.obj c) ⟶ N :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom
    ((project (M.obj c) n).hom.codRestrict _ (project_mem (M.obj c) n))) fun n => by
      rw [alt_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
      exact (ConcreteCategory.congr_hom (project_d (M.obj c) n).symm x).trans
        (norm_d M c n ⟨_, project_mem (M.obj c) n x⟩).symm

private def normEquiv : HomotopyEquiv (N) ((Alt).obj (M.obj c)) where
  hom := inc M c
  inv := retractNorm M c
  homotopyHomInvId := Homotopy.ofEq (by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (project_fixed (M.obj c) n x)))
  homotopyInvHomId := by
    let e := unopIso (M.obj c)
    let H := (((homotopyPInftyToId (M.obj c).op).unop).compLeft e.hom).compRight e.inv
    refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
    · ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    · ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem inc_quasi : QuasiIso (inc M c) := (normEquiv M c).quasiIso_hom

end
end SimplexEdges

/-! ### The two edge maps as maps of diagrams

Take the total complex separately at each chart. Its transition maps are induced by
maps of bicomplexes. The component formulas also describe reindexing along a functor
between different categories of charts. -/

namespace SimplexEdges
open AlgebraicTopology
open scoped Simplicial
local notation "upN" => ComplexShape.up ℕ

section
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  (F : B ⥤ E) [F.Additive] [F.PreservesHomology] {X : B} (I : InjectiveResolution X)

private def aug : (CochainComplex.single₀ _).obj (F.obj X) ⟶
    (F.mapHomologicalComplex upN).obj I.cocomplex :=
  (HomologicalComplex.singleMapHomologicalComplex F upN 0).inv.app X ≫
    (F.mapHomologicalComplex _).map I.ι

private theorem aug_zero : (aug F I).f 0 = F.map (I.ι.f 0) := by
  dsimp only [aug]
  erw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Category.assoc, Functor.mapHomologicalComplex_map_f]
  simp

private theorem aug_quasi : QuasiIso (aug F I) := by
  dsimp only [aug]
  infer_instance

private theorem descend {Y : E} (J : InjectiveResolution Y) (f : F.obj X ⟶ Y) :
    ∃ g : (F.mapHomologicalComplex upN).obj I.cocomplex ⟶ J.cocomplex,
      F.map (I.ι.f 0) ≫ g.f 0 = f ≫ J.ι.f 0 := by
  have := aug_quasi F I
  obtain ⟨g, h⟩ := InjectiveResolution.exists_desc_of_quasiIso f J (aug F I)
  refine ⟨g, ?_⟩
  have e := congrArg (fun k => k.f 0) h
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, aug_zero,
    CochainComplex.single₀_map_f_zero] at e
  exact e
end

section
variable {C : Type v} [Category.{u} C]
private def projectΔ : ((C × SimplexCategory) ⥤ ModuleCat.{u} A) ⥤ C ⥤ ModuleCat.{u} A :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj lim

private instance projectΔAdd : (projectΔ (C := C) (A := A)).Additive where
  map_add {F G f g} := by
    refine NatTrans.ext (funext fun j => ?_)
    suffices lim.map (((Functor.curry.map f).app j) + ((Functor.curry.map g).app j)) =
        lim.map ((Functor.curry.map f).app j) + lim.map ((Functor.curry.map g).app j) from this
    refine limit.hom_ext fun r => ?_
    simp only [limit.map_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]

private theorem projectΔInjective (X : C × SimplexCategory ⥤ ModuleCat.{u} A) (hX : Injective X) :
    Injective (projectΔ.obj X) :=
  ((constLimAdj (J := SimplexCategory) (C := ModuleCat.{u} A)).whiskerRight C).map_injective _
    (Functor.currying.symm.functor.injective_obj X)

variable [HasLimitsOfShape C (ModuleCat.{u} A)] [HasLimitsOfShape (C × SimplexCategory) (ModuleCat.{u} A)]

private def fubini : (lim (J := C × SimplexCategory) (C := ModuleCat.{u} A)) ≅
    projectΔ ⋙ lim :=
  NatIso.ofComponents (fun D => limitIsoLimitCurryCompLim D) (by
    intro D E f
    refine limit.hom_ext (fun L => limit.hom_ext (fun i => ?_))
    let g := Functor.whiskerRight (Functor.curry.map f) lim
    change ((lim.map f ≫ (limitIsoLimitCurryCompLim E).hom) ≫
        limit.π (Functor.curry.obj E ⋙ lim) L) ≫ _ =
      (((limitIsoLimitCurryCompLim D).hom ≫ lim.map g) ≫
        limit.π (Functor.curry.obj E ⋙ lim) L) ≫ _
    simp only [Category.assoc, limitIsoLimitCurryCompLim_hom_π_π, limit.map_π]
    change _ = _ ≫ _ ≫ lim.map ((Functor.curry.map f).app L) ≫ _
    rw [limit.map_π, limitIsoLimitCurryCompLim_hom_π_π_assoc]
    rfl)

end
section
variable {C : Type v} [Category.{u} C]
private theorem eval_injectives (c : C) :
    ((evaluation C (SimplexCategory ⥤ ModuleCat.{u} A)).obj c).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint (SimplexCategory ⥤ ModuleCat.{u} A) c).PreservesMonomorphisms := by
    constructor
    intro M M' g hg
    have (j : C) : Mono (((evaluationLeftAdjoint (SimplexCategory ⥤ ModuleCat.{u} A) c).map g).app j) := by
      let D := Discrete (c ⟶ j)
      let t := (Functor.const D).map g
      have : Mono t := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := SimplexCategory ⥤ ModuleCat.{u} A)).map t))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight _ c)

private instance curry_zero :
    (Functor.curry : (C × SimplexCategory ⥤ ModuleCat.{u} A) ⥤ _).PreservesZeroMorphisms where
  map_zero _ _ := rfl

private def fibres (K : CochainComplex (C × SimplexCategory ⥤ ModuleCat.{u} A) ℕ) :
    C ⥤ CochainComplex (SimplexCategory ⥤ ModuleCat.{u} A) ℕ :=
  ((Functor.curry.mapHomologicalComplex upN).obj K).asFunctor

private theorem fibres_inj {K : CochainComplex (C × SimplexCategory ⥤ ModuleCat.{u} A) ℕ}
    (h : ∀ n, Injective (K.X n)) (c : C) (n : ℕ) :
    Injective (((fibres K).obj c).X n) := by
  have := eval_injectives (A := A) c
  exact ((evaluation C (SimplexCategory ⥤ ModuleCat.{u} A)).obj c).injective_obj_of_injective
    (Functor.currying.symm.functor.injective_obj (K.X n))

private def bundle (H : C ⥤ CochainComplex (ModuleCat.{u} A) ℕ) :
    CochainComplex (C ⥤ ModuleCat.{u} A) ℕ where
  X n := H ⋙ HomologicalComplex.eval _ _ n
  d i j := Functor.whiskerLeft H (HomologicalComplex.dNatTrans _ _ i j)
  shape i j h := NatTrans.ext (funext fun c => (H.obj c).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun c => (H.obj c).d_comp_d i j k)

private def middle (K : CochainComplex (C × SimplexCategory ⥤ ModuleCat.{u} A) ℕ) :=
  bundle (fibres K ⋙ tot)

private theorem assemble {G H : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ}
    (f : ∀ (n : ℕ) (c : C), (G.X n).obj c ⟶ (H.X n).obj c)
    (hf : ∀ n {c d : C} (g : c ⟶ d), (G.X n).map g ≫ f n d = f n c ≫ (H.X n).map g)
    (hq : ∀ c, ∃ t : G.asFunctor.obj c ⟶ H.asFunctor.obj c, QuasiIso t ∧ ∀ n, t.f n = f n c) :
    ∃ t : G ⟶ H, QuasiIso t ∧ ∀ n c, (t.f n).app c = f n c := by
  choose t ht he using hq
  let k : G ⟶ H :=
    { f := fun n => { app := f n, naturality := fun _ _ g => hf n g }
      comm' := fun i j _ => NatTrans.ext (funext fun c => by
        dsimp only [NatTrans.comp_app]
        rw [← he, ← he]
        exact (t c).comm i j) }
  refine ⟨k, (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun c => ?_, fun _ _ => rfl⟩
  have e : (((evaluation _ _).obj c).mapHomologicalComplex _).map k = t c :=
    HomologicalComplex.hom_ext _ _ fun n => (he c n).symm
  rw [e]
  exact ht c

variable {X : C × SimplexCategory ⥤ ModuleCat.{u} A} (I : InjectiveResolution X)

private def vertex (X : C × SimplexCategory ⥤ ModuleCat.{u} A) (c : C) :
    (projectΔ.obj X).obj c ⟶ X.obj (c, ⦋0⦌) :=
  limit.π ((Functor.curry.obj X).obj c) ⦋0⦌

private theorem firstEdge :
    ∃ t : (projectΔ.mapHomologicalComplex upN).obj I.cocomplex ⟶ middle I.cocomplex, QuasiIso t ∧
      ∀ n c, (t.f n).app c = vertex (I.cocomplex.X n) c ≫
        incl ((fibres I.cocomplex).obj c) n 0 n rfl := by
  refine assemble _ ?_ ?_
  · intro n c d g
    erw [← Category.assoc, Category.assoc (vertex _ _)]
    erw [incl_map ((fibres I.cocomplex).map g), ← Category.assoc]
    exact congrArg (· ≫ _) (limit.map_π ((Functor.curry.obj (I.cocomplex.X n)).map g) ⦋0⦌)
  · intro c
    have := fibres_inj I.injective c
    have : (lim (J := SimplexCategory) (C := ModuleCat.{u} A)).Additive := by
      constructor
      intro X Y f g
      refine limit.hom_ext fun i => ?_
      simp only [limit.map_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]
    exact left ((fibres I.cocomplex).obj c)

private def sub (M : C ⥤ CosimplicialObject (ModuleCat.{u} A)) (n : ℕ) (c : C) :
    ((normalizedCochains M).X n).obj c ⟶ (M.obj c).obj ⦋n⦌ :=
  ModuleCat.ofHom (Submodule.subtype _)

private theorem secondEdge :
    ∃ t : normalizedCochains (Functor.curry.obj X) ⟶ middle I.cocomplex, QuasiIso t ∧
      ∀ n c, (t.f n).app c = sub (Functor.curry.obj X) n c ≫ (I.ι.f 0).app (c, ⦋n⦌) ≫
        incl ((fibres I.cocomplex).obj c) 0 n n (Nat.zero_add _) := by
  refine assemble _ ?_ ?_
  · intro n c d g
    have e : ((normalizedCochains (Functor.curry.obj X)).X n).map g ≫
        sub (Functor.curry.obj X) n d =
        sub (Functor.curry.obj X) n c ≫ X.map (Prod.mkHom g (𝟙 ⦋n⦌)) := by rfl
    erw [← Category.assoc, e, Category.assoc, Category.assoc, Category.assoc,
      incl_map ((fibres I.cocomplex).map g), ← Category.assoc (X.map _),
      (I.ι.f 0).naturality, Category.assoc]
  · intro c
    let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (Prod.sectR c SimplexCategory)
    have := aug_quasi W I
    obtain ⟨t, ht, h⟩ := right (aug W I)
    have := inc_quasi (Functor.curry.obj X) c
    have hq := (quasiIso_iff_comp_left (inc (Functor.curry.obj X) c) t).mpr ht
    refine ⟨_, hq, fun n => ?_⟩
    erw [HomologicalComplex.comp_f, h, aug_zero]
    rfl
end
end SimplexEdges

/-! ### Extension by zero and comparison with a complex supported in degree zero -/

namespace SimplexEdges

section
open HomologicalComplex
local notation "emb" => ComplexShape.embeddingUpNat
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]

private def pos (K : CochainComplex B ℕ) : CochainComplex.Plus B :=
  ⟨K.extend emb, 0, inferInstance⟩

private def coord (K : CochainComplex B ℕ) (n : ℕ) : (pos K).obj.X n ≅ K.X n :=
  K.extendXIso emb (i := n) rfl

private def posMap {K L : CochainComplex B ℕ} (f : K ⟶ L) : pos K ⟶ pos L :=
  ObjectProperty.homMk (extendMap f emb)

private theorem posMap_f {K L : CochainComplex B ℕ} (f : K ⟶ L) (n : ℕ) :
    (posMap f).hom.f n ≫ (coord L n).hom = (coord K n).hom ≫ f.f n := by
  dsimp only [posMap, coord, ObjectProperty.homMk_hom]
  erw [extendMap_f _ emb (i := n) rfl, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

private theorem posMap_quasi {K L : CochainComplex B ℕ} (f : K ⟶ L) (h : QuasiIso f) :
    QuasiIso (posMap f).hom :=
  (quasiIso_extendMap_iff f emb).mpr h

private theorem pos_inj (K : CochainComplex B ℕ) (h : ∀ n, Injective (K.X n)) (i : ℤ) :
    Injective ((pos K).obj.X i) := by
  cases i with
  | ofNat n => exact Injective.of_iso (coord K n).symm (h n)
  | negSucc n => exact (K.isZero_extend_X emb _ (fun i => by
      simp only [ComplexShape.embeddingUpNat_f]; omega)).injective

private theorem pos_ext (W : B ⥤ E) [W.Additive] {K : CochainComplex B ℕ}
    {L : CochainComplex.Plus E} {f g : W.mapCochainComplexPlus.obj (pos K) ⟶ L}
    (h : ∀ n : ℕ, f.hom.f n = g.hom.f n) : f = g := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  rintro (n | n)
  · exact h n
  · exact (W.map_isZero (K.isZero_extend_X emb (.negSucc n)
      (fun i => by simp only [ComplexShape.embeddingUpNat_f]; omega))).eq_of_src _ _

private def along (W : B ⥤ E) [W.Additive] {K : CochainComplex B ℕ} {L : CochainComplex E ℕ}
    (f : (W.mapHomologicalComplex _).obj K ⟶ L) : W.mapCochainComplexPlus.obj (pos K) ⟶ pos L :=
  ObjectProperty.homMk ((mapHomologicalComplexExtendIso W K emb).inv ≫ extendMap f emb)

private theorem along_f (W : B ⥤ E) [W.Additive] {K : CochainComplex B ℕ} {L : CochainComplex E ℕ}
    (f : (W.mapHomologicalComplex _).obj K ⟶ L) (n : ℕ) :
    (along W f).hom.f n ≫ (coord L n).hom = W.map (coord K n).hom ≫ f.f n := by
  let e := mapHomologicalComplexExtendIso W K emb
  apply (cancel_epi (e.hom.f (n : ℤ))).mp
  dsimp only [along, coord, ObjectProperty.homMk_hom, e]
  erw [comp_f, Category.assoc, ← Category.assoc, ← comp_f e.hom e.inv, e.hom_inv_id, id_f, Category.id_comp]
  erw [mapHomologicalComplexExtendIso_hom_f _ _ emb (i := n) rfl, extendMap_f _ emb (i := n) rfl]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, Iso.inv_hom_id_map_assoc]

private def supported (K : CochainComplex.Plus B) : Prop := ∀ n, n ≠ 0 → IsZero (K.obj.X n)

private theorem supported_map (W : B ⥤ E) [W.Additive] {K : CochainComplex.Plus B}
    (h : supported K) : supported (W.mapCochainComplexPlus.obj K) :=
  fun n hn => W.map_isZero (h n hn)

private theorem zero_ext {K L : CochainComplex.Plus B} (h : supported K) {f g : K ⟶ L}
    (e : f.hom.f 0 = g.hom.f 0) : f = g := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n = 0
  · subst n; exact e
  · exact (h n hn).eq_of_src _ _

private theorem fromZero {K L : CochainComplex.Plus B} (h : supported K)
    (a : K.obj.X 0 ⟶ L.obj.X 0) (ha : a ≫ L.obj.d 0 1 = 0) :
    ∃ f : K ⟶ L, f.hom.f 0 = a := by
  let t (i : ℤ) : K.obj.X i ⟶ L.obj.X i := if hi : i = 0 then hi ▸ a else 0
  have ht : t 0 = a := by simp only [t, dite_true]
  refine ⟨ObjectProperty.homMk { f := t, comm' := ?_ }, ht⟩
  intro i j hij
  by_cases hi : i = 0
  · subst i
    obtain rfl : (0 : ℤ) + 1 = j := hij
    rw [zero_add, ht, ha, (h 1 one_ne_zero).eq_of_tgt (K.obj.d 0 1) 0, zero_comp]
  · exact (h i hi).eq_of_src _ _

private theorem resolve {K : CochainComplex.Plus B} (h : supported K)
    {X : B} (z : K.obj.X 0 ≅ X) (I : InjectiveResolution X) :
    ∃ i : K ⟶ pos I.cocomplex, QuasiIso i.hom ∧
      i.hom.f 0 ≫ (coord I.cocomplex 0).hom = z.hom ≫ I.ι.f 0 := by
  let S := (CochainComplex.single₀ B).obj X
  let e : K.obj.X 0 ≅ (pos S).obj.X 0 := z ≪≫ (coord S 0).symm
  have hz (n : ℤ) (hn : n ≠ 0) : IsZero ((pos S).obj.X n) :=
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X n hn).of_iso
      ((HomologicalComplex.eval _ _ n).mapIso (extendSingleIso emb X 0 0 rfl))
  obtain ⟨a, ha⟩ := fromZero h e.hom (by
    rw [(hz 1 one_ne_zero).eq_of_tgt ((pos S).obj.d 0 1) 0, comp_zero])
  have : IsIso a.hom := by
    apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
    intro n
    by_cases hn : n = 0
    · subst n; rw [ha]; infer_instance
    · exact ⟨0, (h n hn).eq_of_src _ _, (hz n hn).eq_of_src _ _⟩
  have := posMap_quasi I.ι I.quasiIso
  refine ⟨a ≫ posMap I.ι, quasiIso_comp a.hom (posMap I.ι).hom, ?_⟩
  erw [ObjectProperty.FullSubcategory.comp_hom, comp_f, ha, Category.assoc, posMap_f I.ι 0]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((coord S 0).inv_hom_id_assoc _))

end
end SimplexEdges

/-! ### The edge maps after extension and their projections -/

namespace SimplexEdges
open scoped Simplicial
local notation "upN" => ComplexShape.up ℕ
section
variable {C D : Type v} [Category.{u} C] [Category.{u} D] (U : D ⥤ C)
variable {K : CochainComplex (C × SimplexCategory ⥤ ModuleCat.{u} A) ℕ}
  {L : CochainComplex (D × SimplexCategory ⥤ ModuleCat.{u} A) ℕ}
  (g : ((reindex A (U.prod (𝟭 SimplexCategory))).mapHomologicalComplex upN).obj K ⟶ L)

private def fibreMap : U ⋙ fibres K ⟶ fibres L where
  app c :=
    { f := fun n => (nc357_curry U (P := K.X n) (Q := L.X n) (g.f n)).app c
      comm' := fun p q _ => (nc357_curry_square U (a := K.d p q) (b := L.d p q)
        (m := g.f p) (n := g.f q) (g.comm p q).symm c).symm }
  naturality _ _ f := HomologicalComplex.hom_ext _ _ fun n =>
    (nc357_curry U (P := K.X n) (Q := L.X n) (g.f n)).naturality f

private def midMap : ((reindex A U).mapHomologicalComplex upN).obj (middle K) ⟶ middle L where
  f n := Functor.whiskerRight (Functor.whiskerRight (fibreMap U g) tot) (HomologicalComplex.eval _ _ n)
  comm' p q _ := NatTrans.ext (funext fun c => (tot.map ((fibreMap U g).app c)).comm p q)

private theorem midMap_f (c : D) (p q n : ℕ) (h : p+q=n) :
    incl ((fibres K).obj (U.obj c)) p q n h ≫ ((midMap U g).f n).app c =
      (g.f p).app (c, ⦋q⦌) ≫ incl ((fibres L).obj c) p q n h :=
  incl_map ((fibreMap U g).app c) p q n h

end

section
variable {C : Type v} [Category.{u} C]
  {X : C × SimplexCategory ⥤ ModuleCat.{u} A} (I : InjectiveResolution X)

private def leftMap : projectΔ.mapCochainComplexPlus.obj (pos I.cocomplex) ⟶
    pos (middle I.cocomplex) := along projectΔ (firstEdge I).choose

private theorem leftQuasi : QuasiIso (leftMap I).hom := by
  have h := posMap_quasi _ (firstEdge I).choose_spec.1
  exact (quasiIso_iff_comp_left
    (HomologicalComplex.mapHomologicalComplexExtendIso projectΔ I.cocomplex
      ComplexShape.embeddingUpNat).inv _).mpr h

private def rightMap : pos (normalizedCochains (Functor.curry.obj X)) ⟶
    pos (middle I.cocomplex) := posMap (secondEdge I).choose

private theorem rightQuasi : QuasiIso (rightMap I).hom :=
  posMap_quasi _ (secondEdge I).choose_spec.1

private def point (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) (n : ℕ) (c : C) :=
  (coord K n).hom.app c

private def atLevel (K : CochainComplex (C × SimplexCategory ⥤ ModuleCat.{u} A) ℕ)
    (n : ℕ) (c : C) (a : SimplexCategory) :
    (projectΔ.obj ((pos K).obj.X n)).obj c ⟶ (K.X n).obj (c,a) :=
  limit.π ((Functor.curry.obj ((pos K).obj.X n)).obj c) a ≫ point K n (c,a)

private theorem left_f (n : ℕ) (c : C) :
    ((leftMap I).hom.f n).app c ≫ point (middle I.cocomplex) n c =
      atLevel I.cocomplex n c ⦋0⦌ ≫ incl ((fibres I.cocomplex).obj c) n 0 n rfl := by
  have h := congr_app (along_f projectΔ (firstEdge I).choose n) c
  refine h.trans ?_
  erw [NatTrans.comp_app, (firstEdge I).choose_spec.2 n c, ← Category.assoc]
  exact congrArg (· ≫ _) (limit.map_π ((Functor.curry.map (coord I.cocomplex n).hom).app c) ⦋0⦌)

private def normAt (X : C × SimplexCategory ⥤ ModuleCat.{u} A) (n : ℕ) (c : C) :
    ((pos (normalizedCochains (Functor.curry.obj X))).obj.X n).obj c ⟶ X.obj (c, ⦋n⦌) :=
  point (normalizedCochains (Functor.curry.obj X)) n c ≫ sub (Functor.curry.obj X) n c

private theorem right_f (n : ℕ) (c : C) :
    ((rightMap I).hom.f n).app c ≫ point (middle I.cocomplex) n c =
      normAt X n c ≫ (I.ι.f 0).app (c, ⦋n⦌) ≫
        incl ((fibres I.cocomplex).obj c) 0 n n (Nat.zero_add _) := by
  refine (congr_app (posMap_f (secondEdge I).choose n) c).trans ?_
  erw [NatTrans.comp_app, (secondEdge I).choose_spec.2 n c]
  exact (Category.assoc _ _ _).symm

private theorem point_cancel {B : ModuleCat.{u} A} (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ)
    (n : ℕ) (c : C) {a b : B ⟶ ((pos K).obj.X n).obj c}
    (h : a ≫ point K n c = b ≫ point K n c) : a = b :=
  (cancel_mono ((coord K n).hom.app c)).mp h
end

section
variable {C D : Type v} [Category.{u} C] [Category.{u} D] (U : D ⥤ C)
variable {K : CochainComplex (C × SimplexCategory ⥤ ModuleCat.{u} A) ℕ}
  {L : CochainComplex (D × SimplexCategory ⥤ ModuleCat.{u} A) ℕ}
  (g : ((reindex A (U.prod (𝟭 SimplexCategory))).mapHomologicalComplex upN).obj K ⟶ L)

private theorem along_app {B : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ}
    {E : CochainComplex (D ⥤ ModuleCat.{u} A) ℕ}
    (k : ((reindex A U).mapHomologicalComplex upN).obj B ⟶ E) (n : ℕ) (c : D) :
    ((along (reindex A U) k).hom.f n).app c ≫ point E n c =
      point B n (U.obj c) ≫ (k.f n).app c :=
  congr_app (along_f (reindex A U) k n) c

private def onLimits {K : CochainComplex.Plus (C × SimplexCategory ⥤ ModuleCat.{u} A)}
    {L : CochainComplex.Plus (D × SimplexCategory ⥤ ModuleCat.{u} A)}
    (f : (reindex A (U.prod (𝟭 SimplexCategory))).mapCochainComplexPlus.obj K ⟶ L) :
    (reindex A U).mapCochainComplexPlus.obj (projectΔ.mapCochainComplexPlus.obj K) ⟶
      projectΔ.mapCochainComplexPlus.obj L :=
  ObjectProperty.homMk {
    f := fun n => Functor.whiskerRight (nc357_curry U (P := K.obj.X n) (Q := L.obj.X n) (f.hom.f n)) lim
    comm' := fun p q _ => NatTrans.ext (funext fun c => by
      have h := nc357_curry_square U (a := K.obj.d p q) (b := L.obj.d p q)
        (m := f.hom.f p) (n := f.hom.f q) (f.hom.comm p q).symm c
      have e := congrArg lim.map h.symm
      rw [lim.map_comp, lim.map_comp] at e
      exact e) }

private theorem onLimits_π {K : CochainComplex.Plus (C × SimplexCategory ⥤ ModuleCat.{u} A)}
    {L : CochainComplex.Plus (D × SimplexCategory ⥤ ModuleCat.{u} A)}
    (f : (reindex A (U.prod (𝟭 SimplexCategory))).mapCochainComplexPlus.obj K ⟶ L) (n : ℤ) (c : D) (a : SimplexCategory) :
    ((onLimits U f).hom.f n).app c ≫ limit.π ((Functor.curry.obj (L.obj.X n)).obj c) a =
      limit.π ((Functor.curry.obj (K.obj.X n)).obj (U.obj c)) a ≫ (f.hom.f n).app (c,a) :=
  limit.map_π ((nc357_curry U (P := K.obj.X n) (Q := L.obj.X n) (f.hom.f n)).app c) a

private theorem onLimits_level (n : ℕ) (c : D) (a : SimplexCategory) :
    ((onLimits U (along (reindex A (U.prod (𝟭 SimplexCategory))) g)).hom.f n).app c ≫ atLevel L n c a =
      atLevel K n (U.obj c) a ≫ (g.f n).app (c,a) := by
  dsimp only [atLevel]
  erw [← Category.assoc, onLimits_π, Category.assoc, along_app (U.prod (𝟭 SimplexCategory)) g n (c,a), Category.assoc]
  rfl
end
end SimplexEdges

/-! ### Naturality of both edges under reindexing -/

namespace SimplexEdges
section
open scoped Simplicial
local notation "upN" => ComplexShape.up ℕ
variable {C D : Type v} [Category.{u} C] [Category.{u} D] (U : D ⥤ C)
variable {X : C × SimplexCategory ⥤ ModuleCat.{u} A} {Y : D × SimplexCategory ⥤ ModuleCat.{u} A}
  (I : InjectiveResolution X) (J : InjectiveResolution Y)
  (g : ((reindex A (U.prod (𝟭 SimplexCategory))).mapHomologicalComplex upN).obj I.cocomplex ⟶ J.cocomplex)

private theorem leftSquare :
    (reindex A U).mapCochainComplexPlus.map (leftMap I) ≫
        along (reindex A U) (midMap U g) =
      onLimits U (along (reindex A (U.prod (𝟭 SimplexCategory))) g) ≫ leftMap J := by
  refine pos_ext (projectΔ ⋙ reindex A U) (K := I.cocomplex) ?_
  intro n
  refine NatTrans.ext (funext fun c => point_cancel (middle J.cocomplex) n c ?_)
  erw [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f, NatTrans.comp_app,
    Category.assoc, along_app, ← Category.assoc, left_f I n (U.obj c), Category.assoc,
    midMap_f U g, Category.assoc (((onLimits U (along (reindex A (U.prod (𝟭 SimplexCategory))) g)).hom.f n).app c), left_f,
    ← Category.assoc (((onLimits U (along (reindex A (U.prod (𝟭 SimplexCategory))) g)).hom.f n).app c),
    onLimits_level, Category.assoc]

private theorem edgeCompat {E : Type*} [Category* E] {B C D H I J K L M : E}
    {a : B ⟶ C} {v : C ⟶ D} {g : D ⟶ H} {u : B ⟶ I} {b : I ⟶ J} {w : J ⟶ H}
    {l : D ⟶ K} {r : H ⟶ L} {f : B ⟶ M} {p : M ⟶ K} {q : M ⟶ L} {t : K ⟶ L}
    (h : u ≫ b ≫ w = a ≫ v ≫ g) (hf : f ≫ p = a ≫ v ≫ l) (hq : q = p ≫ t)
    (ht : l ≫ t = g ≫ r) : f ≫ q = u ≫ b ≫ w ≫ r := by
  rw [hq, ← Category.assoc, hf, Category.assoc, Category.assoc, ht,
    ← Category.assoc v, ← Category.assoc a, ← h, Category.assoc, Category.assoc]

private theorem rightSquare
    (t : (reindex A U).mapCochainComplexPlus.obj (pos (normalizedCochains (Functor.curry.obj X))) ⟶
      pos (normalizedCochains (Functor.curry.obj Y)))
    (h : ∀ (n : ℕ) (c : D),
      (t.hom.f n).app c ≫ normAt Y n c ≫ (J.ι.f 0).app (c, ⦋n⦌) =
      normAt X n (U.obj c) ≫ (I.ι.f 0).app (U.obj c, ⦋n⦌) ≫ (g.f 0).app (c, ⦋n⦌)) :
    (reindex A U).mapCochainComplexPlus.map (rightMap I) ≫
        along (reindex A U) (midMap U g) = t ≫ rightMap J := by
  refine pos_ext (reindex A U) (K := normalizedCochains (Functor.curry.obj X)) ?_
  intro n
  refine NatTrans.ext (funext fun c => point_cancel (middle J.cocomplex) n c ?_)
  suffices (((rightMap I).hom.f n).app (U.obj c) ≫
        ((along (reindex A U) (midMap U g)).hom.f n).app c) ≫ point (middle J.cocomplex) n c =
      ((t.hom.f n).app c ≫ ((rightMap J).hom.f n).app c) ≫ point (middle J.cocomplex) n c from this
  erw [Category.assoc, Category.assoc ((t.hom.f _).app c), right_f J]
  exact edgeCompat (h n c) (right_f I n (U.obj c)) (along_app U (midMap U g) n c)
    (midMap_f U g c 0 n n (Nat.zero_add n))

end
end SimplexEdges

/-! ### Ordinary sections enter both edges at the same vertex -/

namespace SimplexEdges
open scoped Simplicial
section
variable {C : Type v} [Category.{u} C] {K : CochainComplex.Plus (C × SimplexCategory ⥤ ModuleCat.{u} A)}
  {X : C × SimplexCategory ⥤ ModuleCat.{u} A}
local notation:max "N" X:arg => normalizedCochains (Functor.obj Functor.curry X)

private def vertices (X : C × SimplexCategory ⥤ ModuleCat.{u} A) :
    projectΔ.obj X ⟶ (N X).X 0 where
  app c := ModuleCat.ofHom ((vertex X c).hom.codRestrict _ fun _ => Submodule.mem_top)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (ConcreteCategory.congr_hom (limit.map_π ((Functor.curry.obj X).map f) (.mk 0)) x))

private theorem vertices_d (X : C × SimplexCategory ⥤ ModuleCat.{u} A) :
    vertices X ≫ (N X).d 0 1 = 0 := by
  refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_))
  let M := (Functor.curry.obj X).obj c
  have h := cone_killed (limit.cone M)
  erw [alt_d M 0] at h
  exact (norm_d (Functor.curry.obj X) c 0 ((vertices X).app c x)).trans
    (ConcreteCategory.congr_hom h x)

private theorem initial (h : supported K) (z : K.obj.X 0 ≅ X) :
    ∃ m : projectΔ.mapCochainComplexPlus.obj K ⟶ pos (N X),
      ∀ c, (m.hom.f 0).app c ≫ normAt X 0 c =
        vertex (K.obj.X 0) c ≫ z.hom.app (c, ⦋0⦌) := by
  let a := projectΔ.map z.hom ≫ vertices X
  have ha : a ≫ (N X).d 0 1 = 0 := by
    dsimp only [a]
    rw [Category.assoc, vertices_d, comp_zero]
  have hk : (a ≫ (coord (N X) 0).inv) ≫ (pos (N X)).obj.d 0 1 = 0 := by
    dsimp only [pos, coord]
    erw [HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat
      (i := 0) (j := 1) rfl rfl, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, ha, zero_comp]
    rfl
  obtain ⟨m, hm⟩ := fromZero (supported_map projectΔ h) _ hk
  refine ⟨m, fun c => ?_⟩
  have e : m.hom.f 0 ≫ (coord (N X) 0).hom = a := by
    erw [hm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  dsimp only [normAt, point]
  erw [← Category.assoc, ← NatTrans.comp_app, e]
  have hv : (vertices X).app c ≫ sub (Functor.curry.obj X) 0 c = vertex X c := by rfl
  dsimp only [a, NatTrans.comp_app]
  erw [Category.assoc, hv]
  exact limit.map_π ((Functor.curry.map z.hom).app c) ⦋0⦌

private theorem unitSquare (h : supported K) (z : K.obj.X 0 ≅ X) (I : InjectiveResolution X)
    (i : K ⟶ pos I.cocomplex)
    (hi : i.hom.f 0 ≫ (coord I.cocomplex 0).hom = z.hom ≫ I.ι.f 0)
    (m : projectΔ.mapCochainComplexPlus.obj K ⟶ pos (N X))
    (hm : ∀ c, (m.hom.f 0).app c ≫ normAt X 0 c =
        vertex (K.obj.X 0) c ≫ z.hom.app (c, ⦋0⦌)) :
    projectΔ.mapCochainComplexPlus.map i ≫ leftMap I = m ≫ rightMap I := by
  apply zero_ext (supported_map projectΔ h)
  refine NatTrans.ext (funext fun c => point_cancel (middle I.cocomplex) 0 c ?_)
  let p := (projectΔ.map (i.hom.f 0)).app c
  have hp : p ≫ atLevel I.cocomplex 0 c ⦋0⦌ =
      vertex (K.obj.X 0) c ≫ z.hom.app (c, ⦋0⦌) ≫ (I.ι.f 0).app (c, ⦋0⦌) := by
    have e : p ≫ vertex ((pos I.cocomplex).obj.X 0) c = vertex (K.obj.X 0) c ≫
        (i.hom.f 0).app (c, ⦋0⦌) := limit.map_π ((Functor.curry.map (i.hom.f 0)).app c) ⦋0⦌
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (congr_app hi (c, ⦋0⦌)))
  suffices (p ≫ ((leftMap I).hom.f (0 : ℕ)).app c) ≫ point (middle I.cocomplex) 0 c =
      ((m.hom.f 0).app c ≫ ((rightMap I).hom.f (0 : ℕ)).app c) ≫
        point (middle I.cocomplex) 0 c from this
  erw [Category.assoc, left_f, ← Category.assoc, hp, Category.assoc ((m.hom.f 0).app c),
    right_f, ← Category.assoc ((m.hom.f 0).app c), hm, Category.assoc, Category.assoc]
end
end SimplexEdges

/-! ### Separating the simplex limit from the chart limit on injectives -/

namespace SimplexEdges
section
open DerivedCategory.Plus
variable {C D : Type v} [Category.{u} C] [Category.{u} D]
  [EssentiallySmall.{u} C] [EssentiallySmall.{u} D]
  {K J : CochainComplex.Plus (C × SimplexCategory ⥤ ModuleCat.{u} A)}
  {L : CochainComplex.Plus (D × SimplexCategory ⥤ ModuleCat.{u} A)}

private def rearrange (K : CochainComplex.Plus (C × SimplexCategory ⥤ ModuleCat.{u} A)) :
    lim.mapCochainComplexPlus.obj K ≅
      lim.mapCochainComplexPlus.obj (projectΔ.mapCochainComplexPlus.obj K) where
  hom := fubini.hom.mapCochainComplexPlus.app K
  inv := fubini.inv.mapCochainComplexPlus.app K
  hom_inv_id := by
    erw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp, Iso.hom_inv_id,
      NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
  inv_hom_id := by
    erw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp, Iso.inv_hom_id,
      NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
    rfl

private theorem rearrange_π (K : CochainComplex.Plus (C × SimplexCategory ⥤ ModuleCat.{u} A))
    (n : ℤ) (c : C) (a : SimplexCategory) :
    (rearrange K).hom.hom.f n ≫ limit.π (projectΔ.obj (K.obj.X n)) c ≫
      limit.π ((Functor.curry.obj (K.obj.X n)).obj c) a = limit.π (K.obj.X n) (c,a) :=
  limitIsoLimitCurryCompLim_hom_π_π _

private theorem rearrange_square (U : D ⥤ C)
    (f : (reindex A (U.prod (𝟭 SimplexCategory))).mapCochainComplexPlus.obj K ⟶ L) :
    (rearrange K).hom ≫ ordinary U (onLimits U f) =
      ordinary (U.prod (𝟭 SimplexCategory)) f ≫ (rearrange L).hom := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  refine limit.hom_ext fun c => limit.hom_ext fun a => ?_
  let b := (rearrange K).hom.hom.f n
  let d := (ordinary (U.prod (𝟭 SimplexCategory)) f).hom.f n
  let x := (ordinary U (onLimits U f)).hom.f n
  let y := (rearrange L).hom.hom.f n
  let p := limit.π (projectΔ.obj (L.obj.X n)) c
  let q := limit.π ((Functor.curry.obj (L.obj.X n)).obj c) a
  suffices ((b ≫ x) ≫ p) ≫ q = ((d ≫ y) ≫ p) ≫ q from this
  erw [Category.assoc b, ordinary_π, Category.assoc b, Category.assoc (limit.π _ (U.obj c)),
    onLimits_π, ← Category.assoc (limit.π _ (U.obj c)), ← Category.assoc, rearrange_π,
    Category.assoc d, Category.assoc d, Category.assoc y, rearrange_π, ordinary_π]
  rfl

private def splitIso (h : ∀ n, Injective (K.obj.X n)) :
    (R A (C × SimplexCategory)).obj K ≅ (R A C).obj (projectΔ.mapCochainComplexPlus.obj K) := by
  have h₁ := nc357_inj_unit lim K h
  have h₂ := nc357_inj_unit lim (projectΔ.mapCochainComplexPlus.obj K)
    (fun n => projectΔInjective _ (h n))
  exact (asIso (lim.rightDerivedFunctorPlusUnit.app K)).symm ≪≫ Q.mapIso (rearrange K) ≪≫
    (@asIso _ _ _ _ _ h₂)

private theorem split_unit (h : ∀ n, Injective (K.obj.X n)) :
    lim.rightDerivedFunctorPlusUnit.app K ≫ (splitIso h).hom =
      Q.map (rearrange K).hom ≫
        lim.rightDerivedFunctorPlusUnit.app (projectΔ.mapCochainComplexPlus.obj K) := by
  dsimp only [splitIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Functor.mapIso_hom]
  erw [IsIso.hom_inv_id_assoc]
  rfl

private theorem split_square (U : D ⥤ C)
    (f : (reindex A (U.prod (𝟭 SimplexCategory))).mapCochainComplexPlus.obj K ⟶ L)
    (h : ∀ n, Injective (K.obj.X n)) (h' : ∀ n, Injective (L.obj.X n)) :
    (splitIso h).hom ≫ restrict U (onLimits U f) =
      restrict (U.prod (𝟭 SimplexCategory)) f ≫ (splitIso h').hom := by
  have := nc357_inj_unit lim K h
  apply (cancel_epi (lim.rightDerivedFunctorPlusUnit.app K)).mp
  erw [← Category.assoc, split_unit, Category.assoc, restrict_unit, ← Category.assoc, ← Q.map_comp,
    rearrange_square, Q.map_comp, Category.assoc, ← Category.assoc _ (restrict _ f),
    restrict_unit, Category.assoc, split_unit]
  rfl

private theorem R_unit {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
    {X Y : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)} (i : X ⟶ Y) :
    lim.rightDerivedFunctorPlusUnit.app X ≫ (R A C).map i =
      Q.map (lim.mapCochainComplexPlus.map i) ≫ lim.rightDerivedFunctorPlusUnit.app Y :=
  (lim.rightDerivedFunctorPlusUnit.naturality i).symm

private theorem split_natural (i : K ⟶ J) (h : ∀ n, Injective (J.obj.X n)) :
    lim.rightDerivedFunctorPlusUnit.app K ≫ (R A _).map i ≫ (splitIso h).hom =
      Q.map ((rearrange K).hom ≫ lim.mapCochainComplexPlus.map
        (projectΔ.mapCochainComplexPlus.map i)) ≫
        lim.rightDerivedFunctorPlusUnit.app (projectΔ.mapCochainComplexPlus.obj J) := by
  have e : lim.mapCochainComplexPlus.map i ≫ (rearrange J).hom =
      (rearrange K).hom ≫ lim.mapCochainComplexPlus.map (projectΔ.mapCochainComplexPlus.map i) :=
    fubini.hom.mapCochainComplexPlus.naturality i
  erw [← Category.assoc, R_unit, Category.assoc, split_unit, ← Category.assoc, ← Q.map_comp, e]
  rfl
end
end SimplexEdges

/-! ### Comparison on derived limits via the two quasi-isomorphisms -/

namespace SimplexEdges
section
open DerivedCategory.Plus
open scoped Simplicial
local notation:max "N" X:arg => pos (normalizedCochains (Functor.obj Functor.curry X))

variable {C D : Type v} [Category.{u} C] [Category.{u} D] [EssentiallySmall.{u} C]
  [EssentiallySmall.{u} D]
  {X : C × SimplexCategory ⥤ ModuleCat.{u} A} {Y : D × SimplexCategory ⥤ ModuleCat.{u} A}
  {K : CochainComplex.Plus (C × SimplexCategory ⥤ ModuleCat.{u} A)}
  {L : CochainComplex.Plus (D × SimplexCategory ⥤ ModuleCat.{u} A)}
  (I : InjectiveResolution X) (J : InjectiveResolution Y)

private def compare (i : K ⟶ pos I.cocomplex) (hi : QuasiIso i.hom) :
    (R A _).obj K ≅ (R A C).obj (N X) :=
  (@asIso _ _ _ _ _ (R_iso i hi)) ≪≫
    splitIso (pos_inj I.cocomplex I.injective) ≪≫
    (@asIso _ _ _ _ _ (R_iso (leftMap I) (leftQuasi I))) ≪≫
    (@asIso _ _ _ _ _ (R_iso (rightMap I) (rightQuasi I))).symm

private theorem compare_fac (i : K ⟶ pos I.cocomplex) (hi : QuasiIso i.hom) :
    (compare I i hi).hom ≫ (R A C).map (rightMap I) =
      (R A _).map i ≫ (splitIso (pos_inj I.cocomplex I.injective)).hom ≫
        (R A C).map (leftMap I) := by
  have := R_iso (rightMap I) (rightQuasi I)
  dsimp only [compare, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private theorem compare_unit (i : K ⟶ pos I.cocomplex) (hi : QuasiIso i.hom)
    (m : projectΔ.mapCochainComplexPlus.obj K ⟶ N X)
    (hm : projectΔ.mapCochainComplexPlus.map i ≫ leftMap I = m ≫ rightMap I) :
    lim.rightDerivedFunctorPlusUnit.app K ≫ (compare I i hi).hom =
      Q.map ((rearrange K).hom ≫ lim.mapCochainComplexPlus.map m) ≫
        lim.rightDerivedFunctorPlusUnit.app (N X) := by
  have := R_iso (rightMap I) (rightQuasi I)
  apply (cancel_mono ((R A C).map (rightMap I))).mp
  erw [Category.assoc, compare_fac, ← Category.assoc _ _ ((R A C).map (leftMap I)),
    ← Category.assoc _ _ ((R A C).map (leftMap I)), split_natural, Category.assoc, R_unit,
    ← Category.assoc, ← Q.map_comp, Category.assoc, ← Functor.map_comp, hm,
    lim.mapCochainComplexPlus.map_comp m (rightMap I), ← Category.assoc,
    Q.map_comp _ (lim.mapCochainComplexPlus.map (rightMap I)), Category.assoc, ← R_unit]
  exact (Category.assoc _ _ _).symm

private theorem resolveSquare {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (W : B ⥤ E) [W.Additive] {K : CochainComplex.Plus B} {L : CochainComplex.Plus E}
    {M : CochainComplex B ℕ} {T : CochainComplex E ℕ}
    (h : supported K) (i : K ⟶ pos M) (j : L ⟶ pos T)
    (s : W.mapCochainComplexPlus.obj K ⟶ L)
    (g : (W.mapHomologicalComplex _).obj M ⟶ T)
    (e : W.map (i.hom.f 0 ≫ (coord M 0).hom) ≫ g.f 0 =
      s.hom.f 0 ≫ j.hom.f 0 ≫ (coord T 0).hom) :
    W.mapCochainComplexPlus.map i ≫ along W g = s ≫ j := by
  apply zero_ext (supported_map W h)
  apply (cancel_mono (coord T 0).hom).mp
  suffices (W.map (i.hom.f 0) ≫ (along W g).hom.f 0) ≫ (coord T 0).hom =
      (s.hom.f 0 ≫ j.hom.f 0) ≫ (coord T 0).hom from this
  erw [Category.assoc, along_f W g 0, ← Category.assoc, ← W.map_comp, e, Category.assoc]

private theorem compare_natural (U : D ⥤ C) (h : supported K)
    (z : K.obj.X 0 ≅ X) (w : L.obj.X 0 ≅ Y)
    (i : K ⟶ pos I.cocomplex) (hi : QuasiIso i.hom)
    (j : L ⟶ pos J.cocomplex) (hj : QuasiIso j.hom)
    (ei : i.hom.f 0 ≫ (coord I.cocomplex 0).hom = z.hom ≫ I.ι.f 0)
    (ej : j.hom.f 0 ≫ (coord J.cocomplex 0).hom = w.hom ≫ J.ι.f 0)
    (s : (reindex A (U.prod (𝟭 SimplexCategory))).mapCochainComplexPlus.obj K ⟶ L)
    (t : (reindex A U).mapCochainComplexPlus.obj (N X) ⟶ N Y)
    (f : U.prod (𝟭 SimplexCategory) ⋙ X ⟶ Y)
    (ef : Functor.whiskerLeft (U.prod (𝟭 SimplexCategory)) z.hom ≫ f = s.hom.f 0 ≫ w.hom)
    (et : ∀ n c, (t.hom.f (n : ℕ)).app c ≫ normAt Y n c =
      normAt X n (U.obj c) ≫ f.app (c, ⦋n⦌)) :
    (compare I i hi).hom ≫ restrict U t =
      restrict (U.prod (𝟭 SimplexCategory)) s ≫ (compare J j hj).hom := by
  let V := U.prod (𝟭 SimplexCategory)
  let W := reindex A V
  obtain ⟨g, hg⟩ := descend W I J f
  have e : W.map z.hom ≫ f = s.hom.f 0 ≫ w.hom := ef
  have hs := resolveSquare W h i j s g (by
    erw [ei, ej, W.map_comp, Category.assoc, hg, ← Category.assoc, e, Category.assoc])
  have ht := rightSquare U I J g t (by
    intro n c
    erw [← Category.assoc, et, Category.assoc]
    exact congrArg (_ ≫ ·) (congr_app hg (c, ⦋n⦌)).symm)
  have h₁ := restrict_square V i j s _ hs
  have h₂ := split_square U (along W g) (pos_inj I.cocomplex I.injective)
    (pos_inj J.cocomplex J.injective)
  have h₃ := restrict_square U (leftMap I) (leftMap J) _ _ (leftSquare U I J g)
  have h₄ := restrict_square U (rightMap I) (rightMap J) t _ ht
  have := R_iso (rightMap J) (rightQuasi J)
  apply (cancel_mono ((R A D).map (rightMap J))).mp
  rw [Category.assoc, ← h₄, ← Category.assoc, compare_fac, Category.assoc,
    Category.assoc, h₃, ← Category.assoc (splitIso _).hom, h₂, Category.assoc,
    ← Category.assoc, h₁, Category.assoc, Category.assoc, compare_fac]
end
end SimplexEdges

/-! ### Identification with the completed levels and their precision projections -/

namespace SimplexEdges
section
open scoped Simplicial
variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  [EssentiallySmall.{u} C] [EssentiallySmall.{u} C']
  (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
  (D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)

private def levels : C × SimplexCategory ⥤ ModuleCat.{u} A := nc357_push.obj (levelModules D)

private def zero : (nc357_diag D).obj.X 0 ≅ levels D :=
  nc357_push.mapIso (nc357_zeroIso D)

private def π (i : (C × SimplexCategory) × ℕ+ᵒᵈ) :
    (levels D).obj i.1 ⟶ (levelModules D).obj i :=
  limit.π ((Functor.curry.obj (levelModules D)).obj i.1) i.2

private theorem zero_π (i : (C × SimplexCategory) × ℕ+ᵒᵈ) :
    (zero D).hom.app i.1 ≫ π D i = nc357_toLevel D i :=
  limit.map_π ((Functor.curry.map (nc357_zeroIso D).hom).app i.1) i.2

private theorem concentrated : supported (nc357_diag D) :=
  fun n hn => (nc357_complete D).map_isZero
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (EtaleChart.structureSheaf D) n hn)

private theorem cochain (c : C) (r : ℕ+) :
    cochainAt D c r = limit.π ((cechDiagram D).obj.X 0) c ≫
      normAt (levels D) 0 c ≫ π D ((c, ⦋0⦌), OrderDual.toDual r) := by
  dsimp only [cochainAt, normAt, point, coord]
  erw [limit.map_π_assoc, Category.assoc]
  rfl

private theorem sectionValue (m : projectΔ.mapCochainComplexPlus.obj (nc357_diag D) ⟶ cechDiagram D)
    (hm : ∀ c, (m.hom.f 0).app c ≫ normAt (levels D) 0 c =
        vertex ((nc357_diag D).obj.X 0) c ≫ (zero D).hom.app (c, ⦋0⦌)) (c : C) (r : ℕ+) :
    ((rearrange (nc357_diag D)).hom ≫ lim.mapCochainComplexPlus.map m).hom.f 0 ≫ cochainAt D c r =
      limit.π ((nc357_diag D).obj.X 0) (c, ⦋0⦌) ≫
        nc357_toLevel D ((c, ⦋0⦌), OrderDual.toDual r) := by
  let f := (rearrange (nc357_diag D)).hom.hom.f 0
  suffices (f ≫ lim.map (m.hom.f 0)) ≫ cochainAt D c r =
      limit.π ((nc357_diag D).obj.X 0) (c, ⦋0⦌) ≫
        nc357_toLevel D ((c, ⦋0⦌), OrderDual.toDual r) from this
  erw [cochain, Category.assoc, limit.map_π_assoc, ← Category.assoc ((m.hom.f 0).app c),
    hm, Category.assoc (vertex _ _), zero_π D ((c, ⦋0⦌), OrderDual.toDual r),
    ← Category.assoc (limit.π _ c), ← Category.assoc, rearrange_π (nc357_diag D) 0 c ⦋0⦌]

private theorem project_square {E : Type*} [Category* E] {A B C D X Y : E}
    {u : A ⟶ B} {v : C ⟶ D} {f : B ⟶ D} {g : A ⟶ C} {p : B ⟶ X} {q : D ⟶ Y}
    {a : A ⟶ X} {b : C ⟶ Y} {l : X ⟶ Y} (e : u ≫ f = g ≫ v)
    (ep : u ≫ p = a) (eq : v ≫ q = b) (h : a ≫ l = g ≫ b) :
    u ≫ f ≫ q = u ≫ p ≫ l := by
  rw [← Category.assoc, e, Category.assoc, eq, ← Category.assoc, ep, h]

private theorem project_norm {E : Type*} [Category* E] {A B C D X Y : E}
    {u : A ⟶ B} {v : C ⟶ D} {f : B ⟶ D} {g : A ⟶ C} {p : B ⟶ X} {q : D ⟶ Y}
    {a : A ⟶ X} {b : C ⟶ Y} {l : X ⟶ Y} (e : f ≫ q = p ≫ l)
    (ep : u ≫ p = a) (eq : v ≫ q = b) (h : g ≫ b = a ≫ l) :
    (g ≫ v) ≫ q = (u ≫ f) ≫ q := by
  rw [Category.assoc, eq, h, Category.assoc, e, ← Category.assoc, ep]

private theorem map_levels (U : C' ⥤ C)
    (s : RestrictionLift (𝟭 ((C × SimplexCategory) ⥤ ModuleCat.{u} A))
      (𝟭 ((C' × SimplexCategory) ⥤ ModuleCat.{u} A))
      (U.prod (𝟭 SimplexCategory)) (nc357_diag D) (nc357_diag D'))
    (t : RestrictionLift (𝟭 (C ⥤ ModuleCat.{u} A)) (𝟭 (C' ⥤ ModuleCat.{u} A))
      U (cechDiagram D) (cechDiagram D'))
    (l : ∀ i : (C' × SimplexCategory) × ℕ+ᵒᵈ,
      (levelModules D).obj ((U.obj i.1.1, i.1.2), i.2) ⟶ (levelModules D').obj i)
    (hs : ∀ i, nc357_toLevel D ((U.obj i.1.1, i.1.2), i.2) ≫ l i =
        (s.base 0).app i.1 ≫ nc357_toLevel D' i)
    (ht : ∀ c a r, (t.base (a : ℕ)).app c ≫ projectDegree D' c a r =
      projectDegree D (U.obj c) a r ≫ l ((c, .mk a), r)) :
    ∃ f : U.prod (𝟭 SimplexCategory) ⋙ levels D ⟶ levels D',
      Functor.whiskerLeft (U.prod (𝟭 SimplexCategory)) (zero D).hom ≫ f =
        s.base 0 ≫ (zero D').hom ∧
      ∀ n c, (t.base (n : ℕ)).app c ≫ normAt (levels D') n c =
        normAt (levels D) n (U.obj c) ≫ f.app (c, ⦋n⦌) := by
  let V := U.prod (𝟭 SimplexCategory)
  let e := Functor.isoWhiskerLeft V (zero D)
  let f := e.inv ≫ s.base 0 ≫ (zero D').hom
  have he : e.hom ≫ f = s.base 0 ≫ (zero D').hom := e.hom_inv_id_assoc _
  refine ⟨f, he, fun n c => ?_⟩
  refine limit.hom_ext fun r => ?_
  let i := ((c, ⦋n⦌), r)
  let j := ((U.obj c, ⦋n⦌), r)
  have hf : f.app i.1 ≫ π D' i = π D j ≫ l i := by
    apply (cancel_epi ((zero D).hom.app j.1)).mp
    have ee : (zero D).hom.app j.1 ≫ f.app i.1 =
        (s.base 0).app i.1 ≫ (zero D').hom.app i.1 := congr_app he i.1
    exact project_square ee (zero_π D j) (zero_π D' i) (hs i)
  have hp (B : Type v) [Category.{u} B]
      (E : (B × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) (b : B) :
      normAt (levels E) n b ≫ π E ((b, ⦋n⦌), r) = projectDegree E b n r :=
    Category.assoc _ _ _
  exact project_norm hf (hp C D (U.obj c)) (hp C' D' c) (ht c n r)

end
end SimplexEdges

/-! ### Simultaneous choice of the simplex comparison -/

namespace SimplexEdges
section
variable {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
  (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)

private def model : InjectiveResolution (levels D) := injectiveResolution _

private def arrow : nc357_diag D ⟶ pos (model D).cocomplex :=
  (resolve (concentrated D) (zero D) (model D)).choose

private theorem arrow_quasi : QuasiIso (arrow D).hom :=
  (resolve (concentrated D) (zero D) (model D)).choose_spec.1

private theorem arrow_zero :
    (arrow D).hom.f 0 ≫ (coord (model D).cocomplex 0).hom =
      (zero D).hom ≫ (model D).ι.f 0 :=
  (resolve (concentrated D) (zero D) (model D)).choose_spec.2

private def equivalence :
    (R A _).obj (nc357_diag D) ≅ (R A C).obj (cechDiagram D) :=
  compare (model D) (arrow D) (arrow_quasi D)

end

private theorem algebra (A : Type u) [CommRing A] : nc357_algebra.{u,v} A := by
  refine ⟨fun D _ => equivalence D, ?_, ?_⟩
  · intro C _ _ D _
    obtain ⟨m, hm⟩ := initial (concentrated D) (zero D)
    have h := unitSquare (concentrated D) (zero D) (model D) (arrow D) (arrow_zero D) m hm
    exact ⟨_, sectionValue D m hm, compare_unit (model D) (arrow D) (arrow_quasi D) m h⟩
  · intro C C' _ _ _ _ D D' _ _ U s t l hs ht
    obtain ⟨f, ef, et⟩ := map_levels D D' U s t l hs ht
    rw [lift_independent U t, lift_independent (U.prod (𝟭 SimplexCategory)) s]
    exact compare_natural (model D) (model D') U (concentrated D) (zero D) (zero D')
      (arrow D) (arrow_quasi D) (arrow D') (arrow_quasi D') (arrow_zero D) (arrow_zero D')
      (base _ s) (base _ t) f ef et

end SimplexEdges

end NaturalProof

end Masullo.Foundations.ChartSite
end

public section
noncomputable section

namespace Masullo.Foundations.ChartSite

open AlgebraicGeometry CategoryTheory Opposite Limits

universe u v w w'

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasSheafifyModule

variable {A : Type u} [CommRing A]

variable (A) in
/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The equivalence between the cohomology of the site and
the derived limit over `C` of the complexes `Tot(lim_r D (c, [•], r))`, chosen simultaneously for
all diagrams `D` with surjective transitions in the precision so that it is natural: each `e D`
extends the map `ν` of ordinary global sections to the rings `D (c, [0], r)` (the unit square), and
`(e D).hom ≫ t.cech.pull = t.site.pull ≫ (e D').hom` for every change of diagrams `t`.

Deviation (generality): the paper has `D (c, [a], r) = B^a_{U,V,r}` for `X` smooth over `A₀`. Its
proof uses only that the transitions in `r` are surjective (`SurjectivePrecision`). -/
theorem comparison_natural :
    ∃ e : ∀ {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
        (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A), SurjectivePrecision D →
        (siteCohomology D ≅
          (derivedLimit A C).obj (DerivedCategory.Plus.Q.obj (cechDiagram D))),
      (∀ {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
        (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) (hD : SurjectivePrecision D),
        ∃ ν : (globalSections A (EtaleChart.topology D)).mapCochainComplexPlus.obj
            (structureComplex D) ⟶
          (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj (cechDiagram D),
          (∀ (c : C) (r : ℕ+), ν.hom.f 0 ≫ cochainAt D c r =
            sectionAt D ((c, .mk 0), OrderDual.toDual r)) ∧
          (globalSections A (EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app _ ≫
            (e D hD).hom = DerivedCategory.Plus.Q.map ν ≫
            (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _) ∧
      ∀ {C C' : Type v} [Category.{u} C] [Category.{u} C'] [EssentiallySmall.{u} C]
        [EssentiallySmall.{u} C'] (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
        (D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) (hD : SurjectivePrecision D)
        (hD' : SurjectivePrecision D') (t : PresentationRestriction D D'),
        (e D hD).hom ≫ t.cech.pull = t.site.pull ≫ (e D' hD').hom := by
  obtain ⟨b, hb₀, hb₁⟩ := SimplexEdges.algebra.{u, v} A
  refine ⟨fun D hd => nc357_first (nc357_completeQuasi D hd) ≪≫ b D hd, ?_, ?_⟩
  · intro C _ _ D hd
    obtain ⟨μ, hμ, e⟩ := hb₀ D hd
    exact nc357_unit (nc357_completeQuasi D hd) (b D hd) μ hμ e
  · intro C C' _ _ _ _ D D' hd hd' t
    let s := nc357_diagramLift (nc357_completeQuasi D hd) (nc357_completeQuasi D' hd') t
    have e := hb₁ D D' hd hd' t.U s t.cech t.levels (nc357_levelAgrees t) t.allDegrees
    apply nc357_natural (nc357_completeQuasi D hd) (nc357_completeQuasi D' hd') t (b D hd) (b D' hd')
    have hp : (nc357_model (nc357_completeQuasi D hd) t.site.i t.site.qi t.site.injI).hom ≫ s.pull =
        DerivedCategory.Plus.Q.map (nc357_restrict t) ≫
          (nc357_model (nc357_completeQuasi D' hd') t.site.j t.site.qj t.site.injJ).hom := nc357_pull s
    let x := (nc357_model (nc357_completeQuasi D hd) t.site.i t.site.qi t.site.injI).hom
    let y := (nc357_model (nc357_completeQuasi D' hd') t.site.j t.site.qj t.site.injJ).hom
    let z := (b D' hd').hom
    exact (congrArg (x ≫ ·) e).trans ((Category.assoc x s.pull z).symm.trans
      ((congrArg (· ≫ z) hp).trans
        (Category.assoc (DerivedCategory.Plus.Q.map (nc357_restrict t)) y z)))

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Sections over all the presentations: the cohomology of
the site is the derived limit over `C` of the complexes `Tot(lim_r D (c, [•], r))`, with the arrows
in the direction of ring maps. The objectwise form of `comparison_natural`: `e` extends the map `ν`
sending an ordinary global section of the structure sheaf to its values in the rings
`D (c, [0], r)`, through the canonical maps from sections to derived sections and from the limit to
the derived limit. -/
theorem siteCohomology_iso_derivedLimit {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
    (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) (hD : SurjectivePrecision D) :
    ∃ (ν : (globalSections A (EtaleChart.topology D)).mapCochainComplexPlus.obj
          (structureComplex D) ⟶
        (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj (cechDiagram D))
      (e : siteCohomology D ≅
        (derivedLimit A C).obj (DerivedCategory.Plus.Q.obj (cechDiagram D))),
      (∀ (c : C) (r : ℕ+), ν.hom.f 0 ≫ cochainAt D c r =
          sectionAt D ((c, .mk 0), OrderDual.toDual r)) ∧
      (globalSections A (EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app _ ≫ e.hom =
        DerivedCategory.Plus.Q.map ν ≫
          (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _ := by
  obtain ⟨e, h, -⟩ := comparison_natural.{u, v} A
  obtain ⟨ν, hν₁, hν₂⟩ := h D hD
  exact ⟨ν, e D hD, hν₁, hν₂⟩

/-! ### Non-vacuity -/

section Audit

private theorem csite_exists_injective_resolution {C : Type*} [Category* C] [Abelian C]
    [EnoughInjectives C] (K : CochainComplex.Plus C) :
    ∃ (L : CochainComplex.Plus C) (i : K ⟶ L), QuasiIso i.hom ∧
      ∀ n : ℤ, Injective (L.obj.X n) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism C).RightResolution K))
  exact ⟨_, r.w, r.hw, fun n => (r.X₁.obj.X n).property⟩

/-- The identity of `P ∘ K`, extended by the identity to an injective resolution. -/
private theorem csite_restrictionLift_id {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    {S : Type w} [Category.{u} S] [EssentiallySmall.{u} S] (P : C ⥤ S ⥤ ModuleCat.{u} A)
    [(P ⋙ lim).Additive] (K : CochainComplex.Plus C) :
    ∃ t : RestrictionLift P P (𝟭 S) K K, ∀ n, t.base n = (Functor.leftUnitor _).hom := by
  obtain ⟨L, i, hi, hL⟩ := csite_exists_injective_resolution K
  have h : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ hi
  refine ⟨
    { base := fun n => (Functor.leftUnitor _).hom
      base_chain := fun m n => by ext; simp
      I := L
      J := L
      i := i
      j := i
      qi := hi
      qj := hi
      injI := hL
      injJ := hL
      lift := fun n => (Functor.leftUnitor _).hom
      chain := fun m n => by ext; simp
      square := fun n => by ext; simp
      sections := 𝟙 _
      projections := fun n t => by
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      pull := 𝟙 _
      invertible := inferInstance
      computes := by
        rw [Category.id_comp, IsIso.inv_hom_id, Category.comp_id, CategoryTheory.Functor.map_id,
          Category.id_comp] }, fun _ => rfl⟩

/-- Non-vacuity for `PresentationRestriction`: every diagram has the identity change of diagrams. -/
theorem exists_presentationRestriction_id {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
    (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) :
    ∃ t : PresentationRestriction D D, t.U = 𝟭 C ∧ t.V = 𝟭 (EtaleChart D) := by
  obtain ⟨s, hs⟩ := csite_restrictionLift_id
    (sheafToPresheaf (EtaleChart.topology D) (ModuleCat.{u} A)) (structureComplex D)
  obtain ⟨c, hc⟩ := csite_restrictionLift_id (𝟭 (C ⥤ ModuleCat.{u} A)) (cechDiagram D)
  refine ⟨
    { U := 𝟭 C
      V := 𝟭 _
      site := s
      cech := c
      w := fun i => 𝟙 _
      coherent := fun b => (Category.comp_id _).trans (Category.id_comp _).symm
      levels := fun i => 𝟙 _
      agrees := fun i => ?_
      allDegrees := fun a b r => ?_ }, rfl, rfl⟩
  · rw [hs]
    refine (Category.comp_id _).trans ?_
    refine (Category.id_comp _).symm.trans ?_
    exact congrArg₂ (· ≫ ·) (((structureComplex D).obj.X 0).obj.map_id _).symm
      (Category.id_comp _).symm
  · rw [hc]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Joint non-vacuity witness for `comparison_natural`: over `ℤ`, the constant diagram `ℤ` on one
presentation has nonzero rings, surjective transitions in the precision and a change of diagrams. -/
theorem comparison_hypotheses_nonvacuous :
    ∃ D : (Discrete PUnit.{1} × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} ℤ,
      SurjectivePrecision D ∧ (∀ i, Nontrivial (D.obj i)) ∧
        Nonempty (PresentationRestriction D D) := by
  refine ⟨(Functor.const _).obj (CommAlgCat.of ℤ ℤ), fun _ _ _ x => ⟨x, rfl⟩,
    fun _ => inferInstanceAs (Nontrivial ℤ), ?_⟩
  obtain ⟨t, -⟩ := exists_presentationRestriction_id
    ((Functor.const ((Discrete PUnit.{1} × SimplexCategory) × ℕ+ᵒᵈ)).obj (CommAlgCat.of ℤ ℤ))
  exact ⟨t⟩

end Audit

end Masullo.Foundations.ChartSite
