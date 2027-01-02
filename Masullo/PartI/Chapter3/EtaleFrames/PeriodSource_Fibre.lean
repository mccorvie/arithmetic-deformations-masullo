module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Products
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Resolved
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabelledProducts_Whisker

/-!
# Completed products over the labels

The resolved Hom functor need not preserve the chosen products on the
nose. The actual comparison induced by the projections is a quasi-isomorphism.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits DerivedCategory DerivedCompletion CoherentChange
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {I : Type} [SmallCategory I] {R : Type} [CommRing R] {n : ℕ} (b : Fin n → R)
local notation "M" => (ModuleCat R : Type 1)
local notation "η" => derivedCompletionUnit R b

local notation "F" => (Stacks.Injectives.kInjectiveResolutionFunctor M ⋙ cechHom R b)
local notation "u" => cechHomResolvedUnit R b

open Opposite Masullo.Complete.EInfinity CechLimit Labelled
variable {P : Iᵒᵖ ⥤ Type}
variable {A : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ}
variable {T : P.Elementsᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ}
local notation "T₁" => T ⋙ F

section

variable {b}
variable {X Y Z : DerivedCategory (ModuleCat.{0} R)}

theorem Presents.cancel {g : X ⟶ Y} {f : Y ⟶ Z}
    (h : Presents b g) (k : Presents b (g ≫ f)) : IsIso f := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨d, hd⟩ := k
  obtain ⟨hc, he⟩ := derivedCompletion_isReflection R b
  have hh : e.hom ≫ f ≫ d.inv = 𝟙 _ := by
    apply (he X _ (hc X)).injective
    change (η).app X ≫ e.hom ≫ f ≫ d.inv = (η).app X ≫ 𝟙 _
    rw [← Category.assoc, ← Category.assoc, ← hd, Category.assoc, Iso.hom_inv_id]
  apply (isIso_comp_left_iff e.hom f).mp
  apply (isIso_comp_right_iff _ d.inv).mp
  rw [Category.assoc, hh]
  infer_instance

end

variable (a : Labelled.Presentation P T A)

/-- Resolve the original projection maps into each individual factor. -/
@[expose] def distributeAt (i : I) :
    (F).obj (A.obj i) ⟶ value P (T₁) i :=
  Pi.lift fun x => (F).map (a.π i x)

theorem distributeAt_proj (i : I) (x : P.obj (op i)) :
    distributeAt b a i ≫ proj P (T₁) i x = (F).map (a.π i x) :=
  Pi.lift_comp_π _ _

@[expose] def distribute : A ⋙ F ⟶ products P (T₁) where
  app := distributeAt b a
  naturality i j f := by
    apply Labelled.ext P (T₁)
    intro y
    erw [Category.assoc _ (distributeAt b a j), Category.assoc (distributeAt b a i), distributeAt_proj,
      along_proj P (T₁) f _ y rfl, ← Category.assoc (distributeAt b a i), distributeAt_proj]
    exact ((F).map_comp _ _).symm.trans
      ((congrArg (F).map (a.comm f y)).trans ((F).map_comp _ _))

theorem distribute_quasi (hf : ∀ i, Finite (P.obj (op i))) (i : I) :
    QuasiIso ((distribute b a).app i) := by
  have := hf i
  let ft := Fintype.ofFinite (P.obj (op i))
  let g := Q.map ((u).app (A.obj i))
  let d := distributeAt b a i
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  apply (resolution_completion b (A.obj i)).cancel
  refine product_completion b
    (fun x => Q.map (a.π i x)) (fun x => Q.map (proj P (T₁) i x))
    (isLimitFanMkObjOfIsLimit Q _ _ (a.limit i))
    (isLimitFanMkObjOfIsLimit Q _ _ ((standard P (T₁)).limit i))
    (g ≫ Q.map d) (fun x => Q.map ((u).app (T.obj (node P i x)))) ?_
    (fun x => resolution_completion b _)
  intro x
  erw [Category.assoc, ← Q.map_comp, distributeAt_proj]
  exact (Q.map_comp _ _).symm.trans ((congrArg Q.map
    ((u).naturality (a.π i x)).symm).trans (Q.map_comp _ _))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
