module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeTranspose
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeLimits

/-!
# Testing descent on strict diagrams

Paper: Complete I.3.5.3.2, p. 104. A strict augmentation exhibits
a derived right Kan extension if its maps to the derived limits on
the fibres are invertible. This criterion includes empty fibres.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.Complete.EInfinity CechLimit.Restriction
open AtlasOpens hiding pull
attribute [local instance] HasDerivedCategory.standard

variable {I : Type} [PartialOrder I] (s : I ⥤ Atlas) (R : Type) [CommRing R] (i : I)

local notation "Idx" => (Functor.Elements (labels s))ᵒᵖ
local notation "F" => (Functor.Elements
  (TupleSupport.labels (Cover.ι (Atlas.cover (Functor.obj s i)))))ᵒᵖ
local notation "N" => (ModuleCat R : Type 2)
local notation "E" => Functor.obj (CategoryTheory.evaluation I N) i
local notation "W" => Functor.obj (Functor.whiskeringLeft _ _ N) (outer s)
local notation "mapC" L:max => Functor.mapHomologicalComplex L (ComplexShape.up ℤ)
local notation "Z" => ComplexShape.up ℤ

section

variable {X : I ⥤ ModuleCat.{1} R}
    {Y : (Functor.Elements (labels s))ᵒᵖ ⥤ ModuleCat.{1} R} (f : outer s ⋙ X ⟶ Y)

/-- Ordinary transpose on a single fibre. -/
@[expose] def coneAt : X.obj i ⟶ limit (fibre s i ⋙ Y) :=
  limit.lift (fibre s i ⋙ Y) ⟨X.obj i, {
    app x := f.app ((fibre s i).obj x)
    naturality := fun x y u => by
      have h := f.naturality ((fibre s i).map u)
      change X.map (𝟙 i) ≫ _ = _ at h
      rw [X.map_id] at h
      exact h }⟩

theorem coneAt_π (x : F) :
    coneAt s R i f ≫ limit.π (fibre s i ⋙ Y) x = f.app ((fibre s i).obj x) :=
  limit.lift_π _ _

theorem ran_factors :
    (((outer s).ranAdjunction N).homEquiv X Y f).app i ≫ (ranFibre s i R Y).hom =
      coneAt s R i f := by
  let a := (outer s).ranAdjunction N
  have h : Functor.whiskerLeft (outer s) (a.homEquiv X Y f) ≫ (outer s).ranCounit.app Y = f := by
    have e := (a.homEquiv X Y).symm_apply_apply f
    rw [Adjunction.homEquiv_counit, Functor.ranAdjunction_counit] at e
    exact e
  apply limit.hom_ext
  intro x
  erw [Category.assoc, ranFibre_π, coneAt_π]
  exact NatTrans.congr_app h ((fibre s i).obj x)

end

variable {X : CochainComplex (I ⥤ ModuleCat.{1} R) ℤ}
  {Y T : CochainComplex ((Functor.Elements (labels s))ᵒᵖ ⥤ ModuleCat.{1} R) ℤ}
  (f : (along R (outer s)).obj X ⟶ Y)

/-- The ordinary cone on the fibre in every degree. -/
@[expose] def fibreCone : (mapC E).obj X ⟶ (ordinary R F).obj ((along R (fibre s i)).obj Y) where
  f n := coneAt s R i (f.f n)
  comm' n m _ := by
    symm
    apply limit.hom_ext
    intro x
    change ((X.d n m).app i ≫ coneAt s R i (f.f m)) ≫ _ =
      (coneAt s R i (f.f n) ≫ lim.map (Functor.whiskerLeft (fibre s i) (Y.d n m))) ≫ _
    erw [Category.assoc, Category.assoc, limMap_π, ← Category.assoc (coneAt s R i (f.f n)),
      coneAt_π, coneAt_π]
    exact NatTrans.congr_app (f.comm n m).symm ((fibre s i).obj x)

theorem fibreCone_natural (g : Y ⟶ T) :
    fibreCone s R i (f ≫ g) = fibreCone s R i f ≫
      (ordinary R F).map ((along R (fibre s i)).map g) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply limit.hom_ext
  intro x
  change coneAt s R i (f.f n ≫ g.f n) ≫ _ =
    (coneAt s R i (f.f n) ≫ lim.map (Functor.whiskerLeft (fibre s i) (g.f n))) ≫ _
  erw [Category.assoc, limMap_π, ← Category.assoc, coneAt_π, coneAt_π]
  rfl

local instance alongRightAdditive : ((outer s).ran (H := N)).Additive :=
  ((outer s).ranAdjunction (ModuleCat.{1} R)).right_adjoint_additive

local notation "G" => Functor.ran (outer s) (H := N)
local notation "adj" => Functor.ranAdjunction (outer s) N

/-- Evaluation of the right Kan extension on complexes. -/
@[expose] def ranAt (K : CochainComplex (Idx ⥤ N) ℤ) :
    (mapC E).obj ((mapC G).obj K) ⟶ (ordinary R F).obj ((along R (fibre s i)).obj K) where
  f n := (ranFibre s i R (K.X n)).hom
  comm' n m _ := by
    symm
    apply limit.hom_ext
    intro x
    change (((G).map (K.d n m)).app i ≫ (ranFibre s i R (K.X m)).hom) ≫ _ =
      ((ranFibre s i R (K.X n)).hom ≫ lim.map (Functor.whiskerLeft (fibre s i) (K.d n m))) ≫ _
    erw [Category.assoc, ranFibre_π, Category.assoc ((ranFibre s i R (K.X n)).hom),
      limMap_π, ← Category.assoc ((ranFibre s i R (K.X n)).hom), ranFibre_π]
    exact NatTrans.congr_app ((outer s).ranCounit.naturality (K.d n m)) ((fibre s i).obj x)

theorem ranAt_iso (K : CochainComplex (Idx ⥤ N) ℤ) : IsIso (ranAt s R i K) :=
  @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n =>
    (ranFibre s i R (K.X n)).isIso_hom

theorem ranAt_transpose :
    (mapC E).map (((adj).mapHomologicalComplexAdjunction Z).homEquiv X Y f) ≫
      ranAt s R i Y = fibreCone s R i f := by
  apply HomologicalComplex.hom_ext
  intro n
  have t : (((adj).mapHomologicalComplexAdjunction Z).homEquiv X Y f).f n =
      ((adj).homEquiv _ _ (f.f n)) := by
    erw [Adjunction.homEquiv_unit, HomologicalComplex.comp_f,
      Adjunction.mapHomologicalComplexAdjunction_unit_app_f, Adjunction.homEquiv_unit]
    rfl
  erw [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, t]
  exact ran_factors s R i (f.f n)

theorem effective_resolved [Y.IsKInjective] (h : ∀ j, QuasiIso (fibreCone s R j f)) :
    Effective (W).mapDerivedCategory ((W).mapDerivedCategoryFactors.hom.app X ≫ Q.map f) := by
  apply Effective.from_injective (adj) f
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro j
  have := ranAt_iso s R j Y
  have hc := ranAt_transpose s R j f
  have hq := h j
  rw [← hc] at hq
  exact quasiIso_of_comp_right _ (ranAt s R j Y)

/-- The actual map into the derived limit of one fibre. -/
@[expose] def toFibreLimit :
    (localize R).obj ((mapC E).obj X) ⟶ (total R F).obj ((along R (fibre s i)).obj Y) :=
  (localize R).map (fibreCone s R i f) ≫ unit R ((along R (fibre s i)).obj Y)

theorem toFibreLimit_natural (g : Y ⟶ T) :
    toFibreLimit s R i (f ≫ g) = toFibreLimit s R i f ≫
      (total R F).map ((along R (fibre s i)).map g) := by
  unfold toFibreLimit
  erw [fibreCone_natural, Functor.map_comp, Category.assoc, ← unit_natural, Category.assoc]

theorem toFibreLimit_resolved [Y.IsKInjective] (h : IsIso (toFibreLimit s R i f)) :
    QuasiIso (fibreCone s R i f) := by
  have := fibre_injective s i R Y
  have := unit_inv R ((along R (fibre s i)).obj Y)
  have e := (isIso_comp_right_iff _ (unit R ((along R (fibre s i)).obj Y))).mp h
  rw [← isIso_Q_map_iff_quasiIso, ← isIso_comp_left_iff ((quotientCompQhIso N).hom.app _),
    ← quotientCompQhIso_hom_naturality]
  exact IsIso.comp_isIso' e (Iso.isIso_hom ((quotientCompQhIso N).app _))

/-- Paper: Complete I.3.5.3.2, p. 104. The comparison with the limit
on each fibre suffices for coherent descent. -/
theorem effective_of_fibres (h : ∀ j, IsIso (toFibreLimit s R j f)) :
    Effective (W).mapDerivedCategory ((W).mapDerivedCategoryFactors.hom.app X ≫ Q.map f) := by
  obtain ⟨K, g, hg, hq⟩ := Stacks.Cohomology.Localization.enoughKInjectives Y
  have e : Effective (W).mapDerivedCategory
      ((W).mapDerivedCategoryFactors.hom.app X ≫ Q.map (f ≫ g)) := by
    apply effective_resolved
    intro j
    apply toFibreLimit_resolved
    erw [toFibreLimit_natural]
    exact IsIso.comp_isIso' (h j) (along_inv R (fibre s j) g)
  apply Effective.transport (Iso.refl _) (asIso (Q.map g)).symm _ e
  erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp,
    Q.map_comp, Category.assoc, Category.assoc, Iso.symm_hom, asIso_inv,
    IsIso.hom_inv_id, Category.comp_id]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
