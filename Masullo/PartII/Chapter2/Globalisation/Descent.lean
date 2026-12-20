module

public import Masullo.PartII.Chapter2.Globalisation.GlobalMaps
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactAdjunctionUnboundedSource
public import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Regular.Category

public import Masullo.PartII.Chapter2.Globalisation.Restriction
public import Masullo.PartII.Chapter2.Globalisation.AffineForms
import Masullo.PartII.Chapter2.Globalisation.LimitReduction

/-! # Descent of the comparison after principal reduction

The cone of the unit has zero sheafification. A reduced complex represented by a
complex of acyclic sheaves is local for sheafification. Triangle exactness then
makes the generator invertible on the cone. We also record the interpretation
of the Zariski restriction of derived étale sections as a derived limit.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Basis

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory Opposite
attribute [local instance] HasDerivedCategory.standard

section
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
variable {R : Type*} [CommRing R]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C] [EnoughInjectives D]
  {L : C ⥤ D} {U : D ⥤ C} [L.Additive] [U.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- Complexes of acyclic sheaves are right orthogonal to the kernel of sheafification. -/
private theorem orthogonal (adj : L ⊣ U) (I : CochainComplex.Plus D)
    (hI : ∀ i, U.rightAcyclic (I.obj.X i))
    {W : DerivedCategory C} (hW : IsZero (L.mapDerivedCategory.obj W))
    (a : W ⟶ Q.obj ((U.mapHomologicalComplex _).obj I.obj)) : a = 0 := by
  let M := Plus.Q.obj I
  have := isIso_Q_toInjectiveModel I
  have ht : QuasiIso (toInjectiveModel I).hom :=
    (isIso_Q_map_iff_quasiIso _ _).mp (Plus.ι.map_isIso (Plus.Q.map (toInjectiveModel I)))
  have hi := injectiveModel_injective I
  have := U.quasiIso_mapHomologicalComplex_of_rightAcyclic (toInjectiveModel I).hom
    I.property (injectiveModel I).property hI (fun _ => U.rightAcyclic_of_injective _)
  let e := asIso (Q.map ((U.mapHomologicalComplex _).map (toInjectiveModel I).hom)) ≪≫
    Plus.ι.mapIso (derivedByModel U I).symm
  apply (cancel_mono e.hom).mp
  exact (adj.unboundedHomEquiv W M).symm.injective (hW.eq_of_src _ _)

private theorem shift_vanish (L : DerivedCategory C ⥤ DerivedCategory D)
    [L.CommShift ℤ] {Y : DerivedCategory C}
    (hy : ∀ W, IsZero (L.obj W) → ∀ a : W ⟶ Y, a = 0)
    {W : DerivedCategory C} (hw : IsZero (L.obj W)) (a : W ⟶ Y⟦(1 : ℤ)⟧) : a = 0 := by
  let e := (shiftEquiv _ (1 : ℤ)).symm.toAdjunction.homEquiv W Y
  have h : IsZero (L.obj (W⟦(-1 : ℤ)⟧)) :=
    ((shiftFunctor _ (-1 : ℤ)).map_isZero hw).of_iso ((L.commShiftIso (-1 : ℤ)).app W)
  exact e.symm.injective ((hy _ h _).trans (hy _ h _).symm)

variable [Linear R C]

/-- For a map to a local object whose sheafification is invertible, its cone is killed
by reduction if the source becomes local after reduction. -/
private theorem scalar_on_cone (L : DerivedCategory C ⥤ DerivedCategory D)
    [L.CommShift ℤ] [L.IsTriangulated]
    {X Y W : DerivedCategory C} (g : X ⟶ Y) (v : Y ⟶ W) (w : W ⟶ X⟦(1 : ℤ)⟧)
    (hd : Triangle.mk g v w ∈ distTriang _) (hg : IsIso (L.map g))
    (hy : ∀ V, IsZero (L.obj V) → ∀ a : V ⟶ Y, a = 0)
    (s : R) (hs : ∀ V, IsZero (L.obj V) → ∀ t : V ⟶ X, ∃ k, t = k ≫ (s • 𝟙 X)) :
    IsIso (s • 𝟙 W) := by
  have hw : IsZero (L.obj W) := Triangle.isZero₃_of_isIso₁ _ (L.map_distinguished _ hd) hg
  let d := (shiftEquiv (DerivedCategory C) (1 : ℤ)).symm.toAdjunction
  have hw' : IsZero (L.obj (W⟦(-1 : ℤ)⟧)) :=
    ((shiftFunctor _ (-1 : ℤ)).map_isZero hw).of_iso ((L.commShiftIso (-1 : ℤ)).app W)
  obtain ⟨k, hk⟩ := hs _ hw' ((d.homEquiv W X).symm w)
  let a : W ⟶ X⟦(1 : ℤ)⟧ := d.homEquiv W X k
  have ha : w = a ≫ (s • 𝟙 X)⟦(1 : ℤ)⟧' :=
    ((d.homEquiv W X).apply_symm_apply w).symm.trans
      ((congrArg (d.homEquiv W X) hk).trans (d.homEquiv_naturality_right k _))
  obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₁ _ hd a (shift_vanish L hy hw _)
  change W ⟶ W at b
  change a = b ≫ w at hb
  have h : 𝟙 W = b ≫ (s • 𝟙 W) := by
    have eq : (𝟙 W - b ≫ (s • 𝟙 W)) ≫ w = 0 := by
      simp only [Preadditive.sub_comp, Category.id_comp, Linear.comp_smul, Category.comp_id,
        Linear.smul_comp, sub_eq_zero]
      rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id, hb] at ha
      exact ha
    obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₃ _ hd _ eq
    change W ⟶ Y at c
    apply sub_eq_zero.mp
    exact hc.trans (by rw [hy _ hw c, zero_comp])
  refine ⟨b, Eq.trans ?_ h.symm, h.symm⟩
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

variable [U.Full] [U.Faithful]

private theorem localize_unit (adj : L ⊣ U) (P : CochainComplex.Plus C) :
    IsIso (L.mapDerivedCategory.map (Q.map (adj.unit.mapCochainComplexPlus.app P ≫
      U.mapCochainComplexPlus.map (toInjectiveModel (L.mapCochainComplexPlus.obj P))).hom)) := by
  let K := L.mapCochainComplexPlus.obj P
  let I := injectiveModel K
  let g := adj.unit.mapCochainComplexPlus.app P ≫ U.mapCochainComplexPlus.map (toInjectiveModel K)
  let ε := adj.counit.mapCochainComplexPlus.app I
  have (i : ℤ) : IsIso (ε.hom.f i) := NatIso.isIso_app_of_isIso adj.counit (I.obj.X i)
  have : IsIso ε.hom := HomologicalComplex.Hom.isIso_of_components ε.hom
  have he : (L.mapHomologicalComplex _).map g.hom ≫ ε.hom = (toInjectiveModel K).hom := by
    ext i
    change L.map (adj.unit.app (P.obj.X i) ≫ U.map ((toInjectiveModel K).hom.f i)) ≫
      adj.counit.app (I.obj.X i) = _
    have h := adj.counit.naturality ((toInjectiveModel K).hom.f i)
    dsimp only [Functor.comp_map, Functor.id_map] at h
    rw [L.map_comp, Category.assoc, h, ← Category.assoc]
    exact (congrArg (· ≫ (toInjectiveModel K).hom.f i) (adj.left_triangle_components _)).trans
      (Category.id_comp _)
  have := isIso_Q_toInjectiveModel K
  have hg : IsIso (Q.map ((L.mapHomologicalComplex _).map g.hom)) := by
    apply (isIso_comp_right_iff _ (Q.map ε.hom)).mp
    rw [← Q.map_comp, he]
    exact Plus.ι.map_isIso (Plus.Q.map (toInjectiveModel K))
  exact (NatIso.isIso_map_iff L.mapDerivedCategoryFactors g.hom).mpr hg

private theorem descent (adj : L ⊣ U) (P : CochainComplex.Plus C) (s : R)
    (hs : ∀ V, IsZero (L.mapDerivedCategory.obj V) →
      ∀ t : V ⟶ Q.obj P.obj, ∃ k, t = k ≫ (s • 𝟙 _)) :
    QuasiIso (s • 𝟙 (CochainComplex.mappingCone (adj.unit.mapCochainComplexPlus.app P ≫
      U.mapCochainComplexPlus.map (toInjectiveModel (L.mapCochainComplexPlus.obj P))).hom)) := by
  let K := L.mapCochainComplexPlus.obj P
  let g := adj.unit.mapCochainComplexPlus.app P ≫ U.mapCochainComplexPlus.map (toInjectiveModel K)
  let T := Q.mapTriangle.obj (CochainComplex.mappingCone.triangle g.hom)
  rw [← isIso_Q_map_iff_quasiIso, Functor.map_smul, Q.map_id]
  have := injectiveModel_injective K
  exact scalar_on_cone L.mapDerivedCategory (Q.map g.hom) T.mor₂ T.mor₃
    (mappingCone_triangle_distinguished g.hom) (localize_unit adj P)
    (fun _ h => orthogonal adj (injectiveModel K) (fun i => U.rightAcyclic_of_injective _) h) s hs

end
universe u

section

open scoped Pointwise
variable {A : Type u} [CommRing A] {J : Type*} [Category* J]

private theorem shortExact_of_evaluations {J C : Type*} [Category* J] [Category* C]
    [Abelian C] (s : ShortComplex (J ⥤ C))
    (hs : ∀ j, (s.map ((evaluation J C).obj j)).ShortExact) :
    s.ShortExact := by
  have : ∀ j, Mono (s.f.app j) := fun j => (hs j).mono_f
  have : ∀ j, Epi (s.g.app j) := fun j => (hs j).epi_g
  refine ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app _) (NatTrans.epi_of_epi_app _)
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun j => ?_
  have hj := (ShortComplex.exact_iff_isZero_homology _).mp (hs j).exact
  exact hj.of_iso (s.mapHomologyIso ((evaluation J C).obj j)).symm

private theorem gl2122_factor (I : Ideal A) (s : A) (hs : I = Ideal.span {s})
    (P : CochainComplex (J ⥤ ModuleCat.{u} A) ℤ)
    (hr : s = 0 ∨ ∀ i j, IsSMulRegular ((P.X i).obj j) s)
    (V : DerivedCategory (J ⥤ ModuleCat.{u} A))
    (hz : ∀ a : V ⟶ Q.obj ((((Functor.whiskeringRight J _ _).obj
        (ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk I) ⋙
        ModuleCat.restrictScalars (Ideal.Quotient.mk I))).mapHomologicalComplex _).obj P),
        a = 0) (t : V ⟶ Q.obj P) : ∃ k, t = k ≫ (s • 𝟙 _) := by
  let φ := Ideal.Quotient.mk I
  let B := ModuleCat.extendScalars.{u,u,u} φ ⋙ ModuleCat.restrictScalars φ
  let η := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).unit
  let q (L : ModuleCat.{u} A) : B.obj L ≃ₗ[A] L ⧸ (I • (⊤ : Submodule A L)) :=
    TensorProduct.quotTensorEquivQuotSMul L I
  have hq (L : ModuleCat.{u} A) (x : L) :
      q L (η.app L x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x
  have hker (L : ModuleCat.{u} A) (x : L) :
      η.app L x = 0 ↔ x ∈ s • (⊤ : Submodule A L) := by
    rw [← (q L).map_eq_zero_iff, hq, Submodule.Quotient.mk_eq_zero, hs,
      Submodule.ideal_span_singleton_smul]
  have hepi (L : ModuleCat.{u} A) : Epi (η.app L) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (q L z)
    exact ⟨x, (q L).injective ((hq L x).trans hx)⟩
  let ρ : P ⟶ (((Functor.whiskeringRight J _ _).obj B).mapHomologicalComplex _).obj P :=
    { f n := { app := fun j => η.app ((P.X n).obj j)
               naturality := fun _ _ g => η.naturality ((P.X n).map g) }
      comm' i j _ := NatTrans.ext (funext fun k => (η.naturality ((P.d i j).app k)).symm) }
  have ht := hz (t ≫ Q.map ρ)
  rcases hr with rfl | hr
  · have (n : ℤ) : IsIso (ρ.f n) := by
      apply (NatTrans.isIso_iff_isIso_app _).mpr
      intro j
      change IsIso (η.app ((P.X n).obj j))
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (ModuleCat.epi_iff_surjective _).mp (hepi _)⟩
      intro x hx
      simpa only [zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot] using (hker _ x).mp hx
    have : IsIso ρ := HomologicalComplex.Hom.isIso_of_components _
    exact ⟨0, by rw [zero_comp]; exact (cancel_mono (Q.map ρ)).mp (ht.trans zero_comp.symm)⟩
  · let S := ShortComplex.mk (s • 𝟙 P) ρ (by
      ext n j x
      exact (hker ((P.X n).obj j) _).mpr ⟨x, trivial, rfl⟩)
    have hS : S.ShortExact := by
      apply HomologicalComplex.shortExact_of_degreewise_shortExact
      intro n
      apply shortExact_of_evaluations
      intro j
      refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr (hr n j)) (hepi _)
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨y, _, hy⟩ := (hker _ x).mp hx
      exact ⟨y, hy⟩
    rw [← Q.map_id P, ← Functor.map_smul]
    exact Triangle.coyoneda_exact₂ _ (triangleOfSES_distinguished hS) t ht

end

section

open AlgebraicGeometry
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

local notation "J" => Scheme.AffineEtale.topology X
local notation "U" => sheafToPresheaf (J) (ModuleCat A)
local notation "L" => presheafToSheaf (J) (ModuleCat A)
local notation "E" => Functor.obj (Functor.whiskeringRight (Scheme.AffineEtale X)ᵒᵖ _ _)
  (ModuleCat.extendScalars (Ideal.Quotient.mk G.I))
local notation "T" => Functor.obj (Functor.whiskeringRight (Scheme.AffineEtale X)ᵒᵖ _ _)
  (ModuleCat.restrictScalars (Ideal.Quotient.mk G.I))

/-- Descent of the actual map into derived sections, given the comparison of
complexes on the affine étale site and acyclicity of the forms. -/
public theorem affine_descent (s : A) (hs : G.I = Ideal.span {s})
    (hr : s = 0 ∨ ∀ i j, IsSMulRegular (((affineComplex f N k).obj.X i).obj j) s)
    (e : Q.obj (((E).mapHomologicalComplex _).obj (affineComplex f N k).obj) ≅
      Q.obj (chartForms f).obj)
    (h : ∀ i, let M := ((T).mapCochainComplexPlus.obj (chartForms f)).obj.X i
      IsIso ((sheafificationAdjunction (J) _).unit.app M) ∧
      (U).rightAcyclic ((L).obj M)) :
    QuasiIso (s • 𝟙 (CochainComplex.mappingCone
      (affineToDerivedSections f (completedLevels f N k)).hom)) := by
  let M := (T).mapCochainComplexPlus.obj (chartForms f)
  let adj := sheafificationAdjunction (J) (ModuleCat.{u} A)
  let a := adj.unit.mapCochainComplexPlus.app M
  have (i : ℤ) : IsIso (a.hom.f i) := (h i).1
  have : IsIso a.hom := HomologicalComplex.Hom.isIso_of_components _
  have : PreservesFiniteLimits (T) := ⟨fun _ _ _ => by infer_instance⟩
  have : PreservesFiniteColimits (T) := ⟨fun _ _ _ => by infer_instance⟩
  let b := ((T).mapDerivedCategoryFactors.app _).symm ≪≫
    (T).mapDerivedCategory.mapIso e ≪≫ (T).mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso (asIso a.hom)
  apply descent adj (affineComplex f N k) s
  intro V hV t
  refine gl2122_factor G.I s hs (affineComplex f N k).obj hr V ?_ t
  · intro p
    apply (cancel_mono b.hom).mp
    rw [zero_comp]
    exact orthogonal adj ((L).mapCochainComplexPlus.obj M) (fun i => (h i).2) hV _

local notation "R" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat (A ⧸ G.I)))
  (Functor.op (zariskiToEtale X))

/-- Compute the reduced limit over affine opens by the corresponding complex of forms. -/
public theorem zariski_reduction
    (hr : G.I = ⊥ ∨ ∃ c : A, IsLeftRegular c ∧ G.I = Ideal.span {c} ∧
      ∀ i j, IsSMulRegular (((affineComplex f N k).obj.X i).obj j) c)
    (e : Q.obj (((E).mapHomologicalComplex _).obj (affineComplex f N k).obj) ≅
      Q.obj (chartForms f).obj) :
    Nonempty ((reduceToBase G.I).obj (lim.rightDerivedFunctorPlus.obj (Plus.Q.obj
        (zariskiComplexOf f (completedLevels f N k)))) ≅
      Plus.ι.obj (lim.rightDerivedFunctorPlus.obj (Plus.Q.obj
        ((R).mapCochainComplexPlus.obj (chartForms f))))) := by
  let P := zariskiComplexOf f (completedLevels f N k)
  let r := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (zariskiToEtale X).op
  have hP : P.obj.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    have : (affineComplex f N k).obj.IsStrictlyGE 0 := (by unfold affineComplex affineComplexOf; dsimp; infer_instance)
    exact fun i hi => r.map_isZero ((affineComplex f N k).obj.isZero_of_isStrictlyGE 0 i hi)
  obtain ⟨d⟩ := Reduction.limitReduction (H := G.I) P (hr.imp_right (by
    rintro ⟨c, hc, h, h'⟩
    exact ⟨c, hc, h, fun i j => h' i ((zariskiToEtale X).op.obj j)⟩))
  let b := ((R).mapDerivedCategoryFactors.app _).symm ≪≫
    (R).mapDerivedCategory.mapIso e ≪≫ (R).mapDerivedCategoryFactors.app _
  let a := (E).mapCochainComplexPlus.obj (affineComplex f N k)
  let b' := Plus.ι.preimageIso (X := Plus.Q.obj ((R).mapCochainComplexPlus.obj a))
    (Y := Plus.Q.obj ((R).mapCochainComplexPlus.obj (chartForms f))) b
  exact ⟨d ≪≫ Plus.ι.mapIso (lim.rightDerivedFunctorPlus.mapIso b')⟩
end

open AlgebraicGeometry
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

section
open Scheme

-- The injectivity argument is adapted from GlobalMaps.etaleToOpens_isIso.

private theorem gm336_unit {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (K : CochainComplex.Plus C)
    (h : ∀ i, Injective (K.obj.X i)) : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n, hn⟩ := K.property
  let L : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective C) K.obj h
  have hL : L.IsStrictlyGE n :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff L (InjectiveObject.ι C) n).mp hn
  let J : CochainComplex.Plus (InjectiveObject C) := ⟨L, n, hL⟩
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj J)))
-- Work on all opens and all étale schemes, where taking the open image is
-- left adjoint to the inclusion. The two affine bases are compared below.
private theorem gm336_over_ext {Y : X.Etale} {U : X.Opens}
    (g h : Y ⟶ Scheme.Etale.mk U.ι) : g = h := by
  refine MorphismProperty.Over.Hom.ext ((cancel_mono U.ι).mp ?_)
  exact (MorphismProperty.Over.w g).trans (MorphismProperty.Over.w h).symm

private def gm336_opens (X : Scheme.{u}) : X.Opens ⥤ X.Etale where
  obj U := Scheme.Etale.mk U.ι
  map i := MorphismProperty.Over.homMk (X.homOfLE i.le) (X.homOfLE_ι i.le)
  map_id _ := gm336_over_ext _ _
  map_comp _ _ := gm336_over_ext _ _

private theorem gm336_range_le {Y Z : X.Etale} (g : Y ⟶ Z) :
    Set.range Y.hom ⊆ Set.range Z.hom := by
  rintro _ ⟨x, rfl⟩
  exact ⟨g.left x, congrArg (fun t : Y.left ⟶ X => t x) (MorphismProperty.Over.w g)⟩

private def gm336_rangeFunctor (X : Scheme.{u}) : X.Etale ⥤ X.Opens where
  obj Y := ⟨Set.range Y.hom, Y.hom.isOpenMap.isOpen_range⟩
  map g := homOfLE (gm336_range_le g)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def gm336_adj (X : Scheme.{u}) : gm336_rangeFunctor X ⊣ gm336_opens X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y U =>
        { toFun := fun i => by
            have h : Set.range Y.hom ⊆ Set.range U.ι :=
              Set.Subset.trans (show Set.range Y.hom ⊆ (U : Set X) from i.le) U.range_ι.ge
            let g : Y.left ⟶ X := Y.hom
            let l := IsOpenImmersion.lift U.ι g h
            have hl : l ≫ U.ι = g := IsOpenImmersion.lift_fac U.ι g h
            exact MorphismProperty.Over.homMk l hl
          invFun := fun g => homOfLE (Set.Subset.trans (gm336_range_le g) U.range_ι.le)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => gm336_over_ext _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => gm336_over_ext _ _ }

private theorem gm336_continuous (X : Scheme.{u}) :
    (gm336_opens X).IsContinuous (Opens.grothendieckTopology X) X.smallEtaleTopology := by
  have := (gm336_adj X).isRightAdjoint
  refine Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    ⟨fun {U S} hS => ?_⟩
  have H (x : U) : ∃ (V : X.Opens) (i : V ⟶ U), S i ∧ x.val ∈ V := hS x.val x.property
  choose V i hi hx using H
  let p (x : U) := (gm336_opens X).map (i x)
  refine X.smallEtaleTopology.superset_covering (S := Sieve.ofArrows _ p) ?_
    ((ofArrows_mem_smallEtaleTopology_iff p).mpr ?_)
  · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun x => Sieve.image_mem_functorPushforward _ _ (hi x)
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, ⟨x.val, hx x⟩, ?_⟩
    exact U.ι.isOpenEmbedding.injective
      (congrArg (fun t : (V x : Scheme) ⟶ X => t ⟨x.val, hx x⟩)
        (X.homOfLE_ι (i x).le))

private def gm336_square (X : Scheme.{u}) :
    (AffineZariskiSite.toOpensFunctor X).op ⋙ (gm336_opens X).op ≅
      (zariskiToEtale X).op ⋙ (AffineEtale.Spec X).op := by
  let e : zariskiToEtale X ⋙ AffineEtale.Spec X ≅
      AffineZariskiSite.toOpensFunctor X ⋙ gm336_opens X :=
    NatIso.ofComponents (fun U =>
      MorphismProperty.Over.isoMk U.2.isoSpec.symm U.2.isoSpec_inv_ι)
      (fun _ => gm336_over_ext _ _)
  exact (Functor.opComp _ _).symm ≪≫ NatIso.op e ≪≫ Functor.opComp _ _

attribute [local instance] gm336_continuous
private theorem gm336_injective (P : Sheaf (AffineEtale.topology X) (ModuleCat.{u} A))
    (hP : Injective P) : Injective ((etaleToZariski A X).obj P) := by
  let e := AffineEtale.sheafEquiv X (ModuleCat.{u} A)
  let d := AffineZariskiSite.sheafEquiv (X := X) (A := ModuleCat.{u} A)
  let Q := e.functor.obj P
  let R : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} A) :=
    ⟨_, (gm336_opens X).op_comp_isSheaf _ _ Q⟩
  have hQ : Injective Q.obj :=
    (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} A)).map_injective Q
      ((e.map_injective_iff P).mpr hP)
  have hR : Injective R := by
    apply (sheafToPresheaf _ _).injective_of_map_injective
    exact ((gm336_adj X).op.whiskerLeft (ModuleCat.{u} A)).map_injective Q.obj hQ
  have h : Injective (d.inverse.obj R) := (d.symm.map_injective_iff R).mpr hR
  let t : d.inverse.obj R ≅ (etaleToZariski A X).obj (e.inverse.obj Q) :=
    (sheafToPresheaf _ _).preimageIso (Functor.isoWhiskerRight (gm336_square X) Q.obj)
  exact Injective.of_iso (t ≪≫ (etaleToZariski A X).mapIso (e.unitIso.app P).symm) h

/-- Derived sections of the étale sheaf complex compute its cohomology by a
derived limit on the affine Zariski basis. -/
public theorem opens_limit :
    Nonempty (etaleCohomology f N k ≅ lim.rightDerivedFunctorPlus.obj (Plus.Q.obj
      (((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (zariskiToEtale X).op).mapCochainComplexPlus.obj
        (derivedSections f (completedLevels f N k))))) := by
  let J := injectiveModel (etaleSheafComplex f N k)
  let P := (etaleToZariski A X).mapCochainComplexPlus.obj J
  let T := zariskiGlobalSections (A := A) (X := X)
  let U := sheafToPresheaf (AffineZariskiSite.grothendieckTopology X) (ModuleCat.{u} A)
  have hP (i : ℤ) : Injective (P.obj.X i) :=
    gm336_injective (J.obj.X i) (injectiveModel_injective _ _)
  have := gm336_unit T P hP
  have := gm336_unit lim (U.mapCochainComplexPlus.obj P) (fun i =>
    (sheafificationAdjunction _ _).map_injective _ (hP i))
  have := etaleToOpens_isIso f N k
  let e := asIso (T.rightDerivedFunctorPlusUnit.app P)
  let d := asIso (lim.rightDerivedFunctorPlusUnit.app (U.mapCochainComplexPlus.obj P))
  exact ⟨asIso (etaleToOpens f N k) ≪≫ e.symm ≪≫ d⟩
end

end Masullo.PartII.Chapter2.Basis
