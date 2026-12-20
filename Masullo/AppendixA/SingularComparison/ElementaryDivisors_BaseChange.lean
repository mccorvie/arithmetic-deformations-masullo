module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology
import Masullo.AppendixA.SingularComparison.ElementaryDivisors_BaseChange_Imports

/-! # Relative de Rham cohomology after flat base change

For Proposition A.7.5.10 we need the generic fibre over ℚ of a smooth proper
scheme over ℤ[1/N]. Both schemes are pullbacks of the same smooth ℤ-scheme.
The proof uses the affine chart calculation from FunctorialDecalageEtale
and the finite Mayer–Vietoris construction from GlobalRational.

We transport the tensor-product charts to any specified pullback square. This
allows us to use the actual structure maps in the definition of relative
de Rham cohomology. The same finite diagram on the original scheme computes
both complexes. Scalar extension commutes with each step of that diagram.
-/

noncomputable section
namespace Masullo.ADI.Scholze.GenericFibre

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry Opposite
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Scholze
open Masullo.ADII.Hab.FunctorialDecalage Masullo.ADII.Scholze.GlobalFibre
open Masullo.ADII.Scholze.Projectivity.GlobalRational Stacks.EtaleCohomology
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard

local notation "N" => ComplexShape.up ℕ
local notation "emb" => ComplexShape.embeddingUpNat
local notation "M" k:arg => (ModuleCat k : Type 1)
local notation "Cmap" G:arg => Functor.mapHomologicalComplex G (ComplexShape.up ℕ)
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Zmap" k:arg => Spec.map (CommRingCat.ofHom (algebraMap ℤ k))

section Resolution
variable (X : Scheme.{0})

-- The affine acyclicity argument of FunctorialDecalageEtale, applied over
-- the given scheme.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem ed_resolution {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [EnoughInjectives C] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    {K I : CochainComplex C ℕ} (i : K ⟶ I) [QuasiIso i] [∀ j, Injective (I.X j)]
    (h : ∀ n, G.rightAcyclic (K.X n)) : QuasiIso ((G.mapHomologicalComplex N).map i) := by
  have hc : ∀ j, G.rightAcyclic ((K.extend emb).X j) := by
    intro j
    by_cases hj : ∃ n, (emb).f n = j
    · obtain ⟨n, hn⟩ := hj
      rw [Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat]
      exact fun r hr => ((Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat G _).mp
        (h n) r hr).of_iso ((G.rightDerived r).mapIso (K.extendXIso emb hn))
    · have := (K.isZero_extend_X emb j (not_exists.mp hj)).injective
      exact G.rightAcyclic_of_injective _
  have := G.quasiIso_mapHomologicalComplex_of_rightAcyclic (extendMap i emb)
    ⟨0, by infer_instance⟩ ⟨0, by infer_instance⟩ hc (fun j => G.rightAcyclic_of_injective _)
  apply (quasiIso_extendMap_iff _ emb).mp
  rw [← quasiIso_iff_comp_left (mapHomologicalComplexExtendIso G K emb).inv,
    ← mapHomologicalComplexExtendIso_inv_naturality]
  infer_instance

local notation "J" => X.smallEtaleTopology
local notation "rZ" k:arg => (ModuleCat.restrictScalars (algebraMap ℤ k) : M k ⥤ M ℤ)
local notation "abZ" => (forget₂ (M ℤ) (AddCommGrpCat : Type 1))

private theorem ed_acyclic {k : Type} [CommRing k] [Module.Flat ℤ k] (T : X.Etale)
    (F : Sheaf J (M k))
    (h : ∀ n : ℕ, 0 < n → IsZero (Sheaf.H'.{0}
      ((sheafCompose J (rZ k ⋙ abZ)).obj F) n T)) :
    ((sheafToPresheaf J (M k) ⋙ (evaluation _ _).obj (op T))).rightAcyclic F := by
  let U := rZ k
  let R := sheafCompose J U
  have : R.Additive := ⟨by intros; rfl⟩
  have : R.IsLeftAdjoint := by
    let e := asIso (sheafificationAdjunction J (M ℤ)).counit
    exact Functor.isLeftAdjoint_of_iso (F := Sheaf.composeAndSheafify J U)
      (Functor.isoWhiskerLeft R e ≪≫ Functor.rightUnitor _)
  have : R.PreservesInjectiveObjects := by
    have := extendScalars_preservesFiniteLimits_of_flat'.{0,0} (algebraMap ℤ k)
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have : (Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{0,0,0}
        (algebraMap ℤ k))).PreservesMonomorphisms := by
      unfold Sheaf.composeAndSheafify
      infer_instance
    exact ⟨fun {I} hI => (Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj
      (algebraMap ℤ k))).map_injective I hI⟩
  let G := (sheafToPresheaf J (M k) ⋙ (evaluation _ _).obj (op T))
  let I := injectiveResolution F
  rw [Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat]
  intro n hn
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj G n)
  let L := (G.mapHomologicalComplex N).obj I.cocomplex
  have e : (U ⋙ abZ).obj (L.homology n) ≅ _ :=
    (abZ).mapIso ((U.mapHomologicalComplexHomologyIso N n).symm.app L) ≪≫
      Descent.moduleResolutionHomologyIso (R.mapInjectiveResolution I) T n
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (U ⋙ abZ).map_injective
  exact ((h n hn).of_iso e).eq_of_src _ _

end Resolution

section Affine
variable {X : Scheme.{0}} {k : Type} [CommRing k] [Module.Flat ℤ k]
  (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f]

private theorem ed_affine :
    ∃ I : CochainComplex (Sheaf X.smallEtaleTopology (M k)) ℕ, (∀ n, Injective (I.X n)) ∧
      AffineComparison f (relDeRham k) I ∧ atIdentity I = relEtaleSections f (relDeRham k) := by
  obtain ⟨I, i, hi, hI, he⟩ := chartSections_resolution f (relDeRham k)
  rw [relEtaleSections_eq_chartSections, he]
  refine ⟨I, hI, ?_, rfl⟩
  let K := relChartComplex f (relDeRham k)
  let Ω := (Cmap (sheafify X k)).obj K
  let F := Cmap (relRestrictCharts X k)
  have := chartRestriction_additive X k
  let e : K ≅ F.obj Ω := by
    refine HomologicalComplex.Hom.isoOfComponents
      (fun n => @asIso _ _ _ _ _ (relativeForms_unit f n)) ?_
    intro a b _
    let adj := (sheafificationAdjunction (Scheme.AffineEtale.topology X) (M k)).comp
      (Scheme.AffineEtale.sheafEquiv X (M k)).toAdjunction
    exact (adj.unit.naturality (K.d a b)).symm
  have hq : QuasiIso (F.map i) := by
    apply (quasiIso_iff_evaluation _).mpr
    intro U
    let W := (Scheme.AffineEtale.Spec X).obj U.unop
    let G := sheafToPresheaf X.smallEtaleTopology (M k) ⋙ (evaluation _ _).obj (op W)
    exact ed_resolution G i (fun n => ed_acyclic X W (Ω.X n) (relativeForms_acyclic U.unop f n))
  exact ⟨e.hom ≫ F.map i, inferInstance⟩

end Affine

-- Transport the tensor-product charts through the canonical isomorphism of pullbacks.
section Transport
variable (Y : SmSch) {k : Type} [CommRing k] {Z : Scheme.{0}} (p : Z ⟶ Y.obj)
    (f : Z ⟶ Spec (CommRingCat.of k)) [Smooth f]

local notation "liftChart" h:arg U:arg => chartLift Y k U ≫ Iso.inv (IsPullback.isoPullback h)
private theorem ed_cart
    (h : IsPullback p f (specZIsTerminal.from Y.obj) (Zmap k)) (U : Y.obj.AffineEtale) :
    IsPullback (Spec.map (CommRingCat.ofHom («S» := k ⊗[ℤ] U.left.unop)
      Algebra.TensorProduct.includeRight.toRingHom)) (liftChart h U) U.hom p := by
  apply (chartLift_isPullback Y k U).of_iso (Iso.refl _) (Iso.refl _) h.isoPullback.symm (Iso.refl _)
  · simp
  · simp
  · simp
  · exact (Category.comp_id _).trans h.isoPullback_inv_fst.symm

private theorem ed_nat
    (h : IsPullback p f (specZIsTerminal.from Y.obj) (Zmap k)) {U V : Y.obj.AffineEtale} (g : U ⟶ V) :
    Spec.map (chartTensorMap Y k g) ≫ (liftChart h V) = liftChart h U := by
  erw [← Category.assoc, chartLift_naturality]

local instance ed_etale
    (h : IsPullback p f (specZIsTerminal.from Y.obj) (Zmap k)) (U : Y.obj.AffineEtale) : Etale (liftChart h U) := by
  exact MorphismProperty.comp_mem (@Etale) _ _ (chartLift_etale Y k U)
    (inferInstanceAs (Etale h.isoPullback.inv))

private theorem ed_structure
    (h : IsPullback p f (specZIsTerminal.from Y.obj) (Zmap k)) (U : Y.obj.AffineEtale) :
    relStructure f (Scheme.AffineEtale.mk (liftChart h U)) =
      CommRingCat.ofHom (algebraMap k (k ⊗[ℤ] U.left.unop)) := by
  rw [← chartLift_structure Y k U]
  unfold relStructure
  change (Scheme.Spec.preimage ((liftChart h U) ≫ f)).unop = _
  erw [Category.assoc, IsPullback.isoPullback_inv_snd]
  rfl

private def ed_charts
    (h : IsPullback p f (specZIsTerminal.from Y.obj) (Zmap k)) : Y.obj.AffineEtale ⥤ Z.AffineEtale where
  obj U := Scheme.AffineEtale.mk (liftChart h U)
  map g := MorphismProperty.CostructuredArrow.homMk (chartTensorMap Y k g).op trivial
    (ed_nat Y p f h g)
  map_id U := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Quiver.Hom.unop_inj
    exact congrArg (fun f => CommRingCat.ofHom f.hom.hom.toRingHom)
      ((scalarExtension k).map_id ((Descent.chartRings Y).obj (op U)))
  map_comp {U V W} g h := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Quiver.Hom.unop_inj
    exact congrArg (fun f => CommRingCat.ofHom f.hom.hom.toRingHom)
      ((scalarExtension k).map_comp ((Descent.chartRings Y).map h.op)
        ((Descent.chartRings Y).map g.op))

private def ed_algebra
    (h : IsPullback p f (specZIsTerminal.from Y.obj) (Zmap k)) :
    Descent.chartRings Y ⋙ scalarExtension k ≅
      (ed_charts Y p f h).op ⋙ relChartRings f :=
  NatIso.ofComponents (fun U => by
    let Z := (ed_charts Y p f h).obj U.unop
    letI : Algebra k Z.left.unop := (relStructure f Z).hom.toAlgebra
    let e : (k ⊗[ℤ] U.unop.left.unop) ≃ₐ[k] Z.left.unop :=
      AlgEquiv.ofCommutes (RingEquiv.refl (k ⊗[ℤ] U.unop.left.unop)) (fun r =>
        congrArg (fun φ => φ.hom r) (ed_structure Y p f h U.unop).symm)
    exact (smoothAlgebras k).isoMk (CommAlgCat.isoMk e)) (by
        intro U V g
        apply ObjectProperty.hom_ext
        apply CommAlgCat.hom_ext
        exact AlgHom.ext fun _ => rfl)

local notation "sp" X:arg => Scheme.AffineEtale.Spec X
local notation "u" => smallEtaleBaseChange p
private def ed_cartesian
    (h : IsPullback p f (specZIsTerminal.from Y.obj) (Zmap k)) :
    ed_charts Y p f h ⋙ sp Z ≅ sp Y.obj ⋙ u := by
  refine NatIso.ofComponents (fun U => MorphismProperty.Over.isoMk
    (ed_cart Y p f h U).isoPullback
    (ed_cart Y p f h U).isoPullback_hom_snd) ?_
  intro U V g
  apply MorphismProperty.Over.Hom.ext
  change Spec.map (chartTensorMap Y k g) ≫ (ed_cart Y p f h V).isoPullback.hom =
    (ed_cart Y p f h U).isoPullback.hom ≫
      pullback.lift (pullback.fst U.hom p ≫ Spec.map g.left.unop) (pullback.snd U.hom p) _
  apply pullback.hom_ext
  · erw [Category.assoc, IsPullback.isoPullback_hom_fst, Category.assoc, pullback.lift_fst,
      ← Category.assoc, IsPullback.isoPullback_hom_fst, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
  · erw [Category.assoc, IsPullback.isoPullback_hom_snd, Category.assoc, pullback.lift_snd,
      IsPullback.isoPullback_hom_snd, ed_nat]


end Transport

private theorem smoothZ (A : Type) [CommRing A] (a : Algebra ℤ A)
    (h : @Algebra.Smooth ℤ _ A _ a) {b : Algebra ℤ A} : @Algebra.Smooth ℤ _ A _ b := by
  rw [Subsingleton.elim b a]
  exact h

private def forgetZ : (smoothAlgebras ℤ).FullSubcategory ⥤ smoothRings.FullSubcategory where
  obj A := ⟨CommRingCat.of A.obj, by
    unfold smoothRings
    exact smoothZ A.obj A.obj.algebra A.property⟩
  map u := ObjectProperty.homMk (CommRingCat.ofHom u.hom.hom.toRingHom)

private def integralForms (k : Type) [CommRing k] :=
  forgetZ ⋙ deRham ⋙ Cmap (ModuleCat.extendScalars (algebraMap ℤ k))

section Comparison
variable (Y : SmSch) [Smooth (specZIsTerminal.from Y.obj)]
  {k : Type} [CommRing k] {Z : Scheme.{0}} (p : Z ⟶ Y.obj)
  (f : Z ⟶ Spec (CommRingCat.of k)) [Smooth f]

local notation "P" => Functor.sheafPushforwardContinuous (smallEtaleBaseChange p) (M k)
  Y.obj.smallEtaleTopology Z.smallEtaleTopology
local notation "pull" h:arg => Functor.obj (Functor.whiskeringLeft _ _ (M k)) (Functor.op (ed_charts Y p f h))

private def ed_forms (h : IsPullback p f (specZIsTerminal.from Y.obj) (Zmap k)) :
    relChartComplex (specZIsTerminal.from Y.obj) (integralForms k) ≅
      (Cmap (pull h)).obj (relChartComplex f (relDeRham k)) := by
  let e : Descent.chartRings Y ⋙ deRham ⋙ Cmap (ModuleCat.extendScalars (algebraMap ℤ k)) ≅
      (ed_charts Y p f h).op ⋙ relChartRings f ⋙ relDeRham k :=
    Functor.isoWhiskerLeft (Descent.chartRings Y) (formsOverIso k) ≪≫
      Functor.isoWhiskerRight (ed_algebra Y p f h) (relDeRham k)
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i => Functor.isoWhiskerRight e (HomologicalComplex.eval _ _ i)) ?_
  intro i j _
  apply NatTrans.ext
  funext U
  exact (e.hom.app U).comm i j

private def ed_push (h : IsPullback p f (specZIsTerminal.from Y.obj) (Zmap k))
    (K : CochainComplex (Sheaf Z.smallEtaleTopology (M k)) ℕ) :
    (Cmap (pull h)).obj ((Cmap (relRestrictCharts Z k)).obj K) ≅
      (Cmap (relRestrictCharts Y.obj k)).obj ((Cmap P).obj K) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n =>
    Functor.isoWhiskerRight (NatIso.op (ed_cartesian Y p f h)).symm (K.X n).obj) ?_
  intro i j _
  apply NatTrans.ext
  funext U
  exact ((K.d i j).hom.naturality ((ed_cartesian Y p f h).inv.app U.unop).op)

private def ed_sections :
    P ⋙ sectionsFunctor Y.obj k ≅ sectionsFunctor Z k := by
  let T := Scheme.Etale.mk (𝟙 Y.obj)
  let V := Scheme.Etale.mk (𝟙 Z)
  have : IsIso T.hom := inferInstanceAs (IsIso (𝟙 Y.obj))
  have : IsIso V.hom := inferInstanceAs (IsIso (𝟙 Z))
  let e := (isTerminalSmallEtaleBaseChangeObj p (isTerminalOfIsIsoHom T)).uniqueUpToIso
    (isTerminalOfIsIsoHom V)
  exact NatIso.ofComponents (fun F => F.obj.mapIso e.symm.op)
    (fun {F G} g => (g.hom.naturality e.inv.op).symm)

-- Push a resolution to the original scheme. Its sections still compute cohomology
-- and the affine comparison can now be restricted to any computing diagram.
private theorem ed_total [Module.Flat ℤ k]
    (h : IsPullback p f (specZIsTerminal.from Y.obj) (Zmap k))
    {n : ℕ} (F : cube n (Discrete Unit) ⥤ (↥Y.obj.affineOpens)ᵒᵖ)
    (hc : Computes ((Functor.const (Discrete Unit)).obj (op (⊤ : Y.obj.Opens))) n
      (F ⋙ affineInclusion Y.obj)) :
    Nonempty (DerivedCategory.Q.obj (chartTotal n
      (F ⋙ (affineCharts Y.obj).op ⋙ relChartRings (specZIsTerminal.from Y.obj))
      (integralForms k) (Discrete.mk ())) ≅ relEtaleSections f (relDeRham k)) := by
  obtain ⟨I, hi, ⟨v, hv⟩, he⟩ := ed_affine f
  let J := (Cmap P).obj I
  have hJ (n : ℕ) : Injective (J.X n) := etalePushforward_injective Y.obj p k (I.X n)
  have e : atIdentity J ≅ relEtaleSections f (relDeRham k) := by
    rw [← he]
    exact ((emb).extendFunctor _ ⋙ DerivedCategory.Q).mapIso
      ((NatIso.mapHomologicalComplex (ed_sections (k := k) Y p) N).app I)
  have hq : QuasiIso ((Cmap (pull h)).map v) := by
    apply (quasiIso_iff_evaluation _).mpr
    intro U
    exact (quasiIso_iff_evaluation v).mp hv ((ed_charts Y p f h).op.obj U)
  have ha : AffineComparison (specZIsTerminal.from Y.obj) (integralForms k) J :=
    ⟨(ed_forms Y p f h).hom ≫ (Cmap (pull h)).map v ≫ (ed_push Y p f h I).hom,
      inferInstance⟩
  exact (IntegralSections.of_cover _ F hJ (AffineComparison.on_cover _ F ha) e).totalIso _ F hc

end Comparison

section Scalars

private def ed_totalIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (H : C ⥤ D) [H.Additive] (n : ℕ) (I : Type) [SmallCategory I]
    (K : cube n I ⥤ CochainComplex C ℤ) :
    (total C n I).obj K ⋙ H.mapHomologicalComplex (.up ℤ) ≅
      (total D n I).obj (K ⋙ H.mapHomologicalComplex (.up ℤ)) := by
  induction n generalizing I with
  | zero => exact Iso.refl _
  | succ n ih => exact stepIso H _ ≪≫ (step I D).mapIso (ih (I × WalkingCospan) K)

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

private def ed_integralForms :
    integralForms R ⋙ Cmap (ModuleCat.extendScalars φ) ≅ integralForms S := by
  let u : ModuleCat.extendScalars.{0} (algebraMap ℤ R) ⋙ ModuleCat.extendScalars φ ≅
      ModuleCat.extendScalars (algebraMap ℤ S) :=
    (ModuleCat.extendScalarsComp _ φ).symm ≪≫
      eqToIso (congrArg ModuleCat.extendScalars (Subsingleton.elim _ _))
  exact Functor.isoWhiskerLeft (forgetZ ⋙ deRham) (Functor.mapHomologicalComplexCompIso u N)

private def ed_change {n : ℕ} {I : Type} [SmallCategory I]
    (D : cube n I ⥤ (smoothAlgebras ℤ).FullSubcategory) (j : I) :
    ((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℤ)).obj
      (chartTotal n D (integralForms R) j) ≅ chartTotal n D (integralForms S) j := by
  let E := ModuleCat.extendScalars.{0} φ
  let F := D ⋙ integralForms R
  let K := F ⋙ (emb).extendFunctor (M R)
  let e : K ⋙ E.mapHomologicalComplex (.up ℤ) ≅
      F ⋙ Cmap E ⋙ (emb).extendFunctor (M S) :=
    NatIso.ofComponents (fun i => (mapHomologicalComplexExtendIso E (F.obj i) emb).symm)
      (fun f => mapHomologicalComplexExtendIso_inv_naturality E _ (F.map f) emb)
  let u := Functor.isoWhiskerRight (Functor.isoWhiskerLeft D (ed_integralForms φ))
    ((emb).extendFunctor (M S))
  exact (ed_totalIso E n I K).app j ≪≫ ((total _ n I).mapIso (e ≪≫ u)).app j

private def ed_pass {K L : Type} [CommRing K] [CommRing L] (ψ : K →+* L) (hψ : ψ.Flat)
    {A : CochainComplex (M K) ℤ} {B : CochainComplex (M L) ℤ}
    {X : DerivedCategory (M K)} {Y : DerivedCategory (M L)}
    (a : DerivedCategory.Q.obj A ≅ X) (b : DerivedCategory.Q.obj B ≅ Y)
    (e : ((ModuleCat.extendScalars ψ).mapHomologicalComplex (.up ℤ)).obj A ≅ B) (i : ℤ) :
    (ModuleCat.extendScalars ψ).obj ((DerivedCategory.homologyFunctor (M K) i).obj X) ≅
      (DerivedCategory.homologyFunctor (M L) i).obj Y := by
  let E := ModuleCat.extendScalars.{0} ψ
  have := extendScalars_preservesFiniteLimits_of_flat'.{0,0} ψ hψ
  let u := (DerivedCategory.homologyFunctorFactors (M K) i).app A
  let v := (DerivedCategory.homologyFunctorFactors (M L) i).app B
  exact E.mapIso ((DerivedCategory.homologyFunctor _ i).mapIso a.symm ≪≫ u) ≪≫
    (E.mapHomologicalComplexHomologyIso (.up ℤ) i).symm.app A ≪≫
    (HomologicalComplex.homologyFunctor _ _ i).mapIso e ≪≫ v.symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso b

end Scalars

/-- Flat base change for a smooth proper scheme over an open subscheme of Spec ℤ.
Use one finite diagram of affine opens on the original scheme to compute both sides. -/
public theorem flat_base_change {X : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S]
    [Module.Flat ℤ R] [Module.Flat ℤ S] [Mono (Zmap R)] [Smooth (Zmap R)]
    (g : X ⟶ Spec (CommRingCat.of R)) [Smooth g] [IsProper g]
    (φ : R →+* S) (hφ : φ.Flat) (i : ℤ) :
    letI : Algebra R S := φ.toAlgebra
    Nonempty ((S ⊗[R] relDeRhamCoh g i) ≃ₗ[S]
      relDeRhamCoh (pullback.snd g (Spec.map (CommRingCat.ofHom φ))) i) := by
  have hy : Smooth (specZIsTerminal.from X) := by
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from X) (g ≫ Zmap R)]
    exact MorphismProperty.comp_mem (@Smooth) _ _ inferInstance inferInstance
  let Y : SmSch := ⟨X, hy⟩
  have : Smooth (specZIsTerminal.from Y.obj) := hy
  have h : IsPullback (𝟙 X) g (specZIsTerminal.from X) (Zmap R) :=
    IsPullback.of_horiz_isIso_mono ⟨specZIsTerminal.hom_ext _ _⟩
  let a := Spec.map (CommRingCat.ofHom φ)
  have h' : IsPullback (pullback.fst g a) (pullback.snd g a) (specZIsTerminal.from X)
      (Zmap S) := by
    have b := (IsPullback.of_hasPullback g a).paste_horiz h
    rwa [Category.comp_id, specZIsTerminal.hom_ext (a ≫ Zmap R) (Zmap S)] at b
  obtain ⟨n, F, hc⟩ := proper_diagram g
  obtain ⟨e⟩ := ed_total Y (𝟙 X) g h F hc
  obtain ⟨u⟩ := ed_total Y _ _ h' F hc
  let D := F ⋙ (affineCharts Y.obj).op ⋙ relChartRings (specZIsTerminal.from Y.obj)
  exact ⟨(ed_pass φ hφ e u (ed_change φ (n := n) (I := Discrete Unit) D (Discrete.mk ())) i).toLinearEquiv⟩

end Masullo.ADI.Scholze.GenericFibre
