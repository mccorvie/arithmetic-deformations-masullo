module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Scalars
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Graph

/-!
# Extension and restriction on complexes of diagrams
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

open HomologicalComplex

local notation "emb" => ComplexShape.embeddingUpNat
local notation "cx(" F ")" => Functor.mapCochainComplexPlus F

open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open DiagramRoof (sections induced compare)

variable (σ : R →+* S)

local notation "extM" => ModuleCat.extendScalars σ
local notation "resM" => ModuleCat.restrictScalars σ
local notation "adj" => ModuleCat.extendRestrictScalarsAdj σ
local notation "extC" => Functor.mapHomologicalComplex (ModuleCat.extendScalars σ) (ComplexShape.up ℤ)
local notation "resC" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℤ)

attribute [local instance 2000] extend_additive

variable (J) in
/-- Objectwise extension of scalars. -/
@[expose] def extendDiagram : (J ⥤ ModuleCat.{u} R) ⥤ (J ⥤ ModuleCat.{u} S) :=
  (Functor.whiskeringRight J _ _).obj (ModuleCat.extendScalars.{u,u,u} σ)

instance instExtendDiagramAdditive : (extendDiagram J σ).Additive where
  map_add := by
    intro X Y f g
    exact NatTrans.ext (funext fun j ↦ (extM).map_add (f := f.app j) (g := g.app j))

local notation "U" => restrictDiagram σ J
local notation "E" => extendDiagram J σ

/-- The coefficient extension unit for one diagram. -/
@[expose] def eta (X : J ⥤ ModuleCat.{u} R) : X ⟶ (U).obj ((E).obj X) where
  app j := (adj).unit.app (X.obj j)
  naturality _ _ f := (adj).unit.naturality (X.map f)

section

variable {K P : CochainComplex.Plus (J ⥤ ModuleCat.{u} R)}
  {L : CochainComplex.Plus (J ⥤ ModuleCat.{u} S)}

/-- The unit in every cochain degree. -/
@[expose] def unitPlus (K : CochainComplex.Plus (J ⥤ ModuleCat.{u} R)) :
    K ⟶ cx(U).obj (cx(E).obj K) :=
  ObjectProperty.homMk
    { f := fun n ↦ eta σ (K.obj.X n)
      comm' := fun i j _ ↦ NatTrans.ext (funext fun k ↦
        (adj).unit.naturality ((K.obj.d i j).app k)) }

theorem unitPlus_natural (i : K ⟶ P) :
    i ≫ unitPlus σ P = unitPlus σ K ≫ cx(U).map (cx(E).map i) :=
  ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n ↦
    NatTrans.ext (funext fun j ↦ (adj).unit.naturality ((i.hom.f n).app j)))

/-- Transpose on the nose in every degree, before passing to derived sections. -/
@[expose] def strict (t : K ⟶ cx(U).obj L) : cx(E).obj K ⟶ L :=
  ObjectProperty.homMk
    { f := fun n ↦
        { app := fun j ↦ mate σ ((t.hom.f n).app j)
          naturality := fun i j f ↦ mate_natural σ _ _ ((K.obj.X n).map f)
            ((L.obj.X n).map f) ((t.hom.f n).naturality f) }
      comm' := fun i j _ ↦ NatTrans.ext (funext fun k ↦
        (mate_natural σ ((t.hom.f i).app k) ((t.hom.f j).app k)
          ((K.obj.d i j).app k) ((L.obj.d i j).app k)
          (NatTrans.congr_app (t.hom.comm i j) k).symm).symm) }

theorem strict_square (t : K ⟶ cx(U).obj L) :
    unitPlus σ K ≫ cx(U).map (strict σ t) = t :=
  ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n ↦
    NatTrans.ext (funext fun j ↦ unit_mate σ ((t.hom.f n).app j)))

theorem strict_isIso (t : K ⟶ cx(U).obj L)
    (h : ∀ n j, IsIso (mate σ ((t.hom.f n).app j))) : IsIso (strict σ t) :=
  DiagramRoof.iso_components _ h

end

theorem extend_resolution_quasi [Finite J] (K : CochainComplex (J ⥤ ModuleCat.{u} R) ℕ)
    (h : BoundedFlat K) {P : CochainComplex.Plus (J ⥤ ModuleCat.{u} R)}
    (i : positive K ⟶ P) (hi : QuasiIso i.hom) (hp : ∀ m, ProductTerm (P.obj.X m))
    (d : ℤ) (hd : P.obj.IsStrictlyLE d) :
    QuasiIso (cx(E).map i).hom := by
  refine (quasiIso_iff_evaluation _).mpr fun j ↦ ?_
  let F := (evaluation J (ModuleCat.{u} R)).obj j
  have he : QuasiIso (cx(F).map i).hom := (quasiIso_iff_evaluation _).mp hi j
  have hb := image_kFlat F P d hd (fun n ↦ (hp n).flat j)
  exact extend_quasi σ (cx(F).map i).hom he (positive_kFlat K h j) hb

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
