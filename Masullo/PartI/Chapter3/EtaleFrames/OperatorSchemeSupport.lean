module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeDerivedOpens
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeRetract

/-!
# Formal descent from an ordinary diagram of supports

Paper: Complete I.3.5.3.2, p. 104. A sheaf on the ambient site satisfies
descent over each chart. Exactness of the left Kan extension permits
the same computation term by term on a K-injective resolution.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.Complete.EInfinity CechLimit CechLimit.Restriction
open PointwiseEta AtlasOpens
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
attribute [local instance] HasDerivedCategory.standard pushModuleGrothendieck
attribute [local instance 10000] directSheafify

variable {C : Type 1} [Category.{0} C] {J : Type} [SmallCategory J]
  {A : Type 1} [CommRing A] {R : Type} [CommRing R] (ψ : R ≃+* A)
  (U : GrothendieckTopology C)
local notation "M" => (ModuleCat A : Type 2)
local notation "N" => (ModuleCat R : Type 2)
local notation "H" L:max => Functor.mapHomologicalComplex L (ComplexShape.up ℤ)
local notation "low" => (ModuleCat.restrictScalars (RingEquiv.toRingHom ψ) : M ⥤ N)
local notation "S" v:max => coverSiteSections U A v ψ

/-- An ordinary system of sections computing the value on the open X. -/
structure SupportData (X : Cᵒᵖ) (v : J ⥤ Cᵒᵖ) where
  face (j : J) : X ⟶ v.obj j
  exactLan : PreservesFiniteLimits (v.lan : (J ⥤ M) ⥤ (Cᵒᵖ ⥤ M))
  read (P : Sheaf U M) : (low).obj (P.obj.obj X) ≅ limit ((S v).obj P)
  proj (P : Sheaf U M) (j : J) :
    (read P).hom ≫ limit.π ((S v).obj P) j = (low).map (P.obj.map (face j))

variable {I : Type} [PartialOrder I] (s : I ⥤ Atlas) (i : I)
  (x : I ⥤ Cᵒᵖ) (v : J ⥤ Cᵒᵖ) (K : CochainComplex (Sheaf U (ModuleCat.{1} A)) ℤ)
local notation "F" => (Functor.Elements
  (TupleSupport.labels (Cover.ι (Atlas.cover (Functor.obj s i)))))ᵒᵖ
local notation "E" => Functor.obj (CategoryTheory.evaluation I N) i

/-- The ordinary limit isomorphism on the terms of the chosen complex. -/
@[expose] def readSupport (d : SupportData ψ U (x.obj i) v) :
    (H E).obj ((H (S x)).obj K) ⟶ (ordinary R J).obj ((H (S v)).obj K) where
  f n := (d.read (K.X n)).hom
  comm' n m _ := by
    apply limit.hom_ext
    intro j
    change ((d.read (K.X n)).hom ≫ lim.map ((S v).map (K.d n m))) ≫ _ =
      ((low).map ((K.d n m).hom.app (x.obj i)) ≫ (d.read (K.X m)).hom) ≫ _
    erw [Category.assoc, limMap_π, ← Category.assoc, d.proj,
      Category.assoc ((low).map ((K.d n m).hom.app (x.obj i))), d.proj]
    exact (((low).map_comp _ _).symm.trans (congrArg (low).map ((K.d n m).hom.naturality (d.face j)))).trans
      ((low).map_comp _ _)

theorem readSupport_iso (d : SupportData ψ U (x.obj i) v) : IsIso (readSupport ψ U i x v K d) :=
  @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n =>
    (d.read (K.X n)).isIso_hom

variable (y : (Functor.Elements (labels s))ᵒᵖ ⥤ Cᵒᵖ) (a : outer s ⋙ x ⟶ y)

local notation "Z" => Functor.obj (H (sheafToPresheaf U M)) K
local notation "chain" => HomologicalComplex.asFunctor Z ⋙ H low
local notation "m" => strictSelection ψ x (outer s) y a Z

/-- On any one fibre it suffices to supply the support retraction and
ordinary descent on the selected opens. -/
theorem support_test [Quiver.IsThin C] [K.IsKInjective]
    (w : F ⥤ J) (r : Retraction w) (e : fibre s i ⋙ y ≅ w ⋙ v)
    (d : SupportData ψ U (x.obj i) v) :
    IsIso (toFibreLimit s R i (X := (H (S x)).obj K) (Y := (H (S y)).obj K) m) := by
  have := coverSiteSections_kInjective U A v ψ d.exactLan K (by infer_instance)
  have := readSupport_iso ψ U i x v K d
  let b : (along R (fibre s i)).obj ((H (S y)).obj K) ≅ (along R w).obj ((H (S v)).obj K) :=
    collectQ.mapIso (Functor.isoWhiskerRight e (chain))
  refine limit_of_retraction s R i _ w r _ b (readSupport ψ U i x v K d) ?_
  intro n t
  change (low).map ((K.X n).obj.map (a.app ((fibre s i).obj t))) ≫
    (low).map ((K.X n).obj.map (e.hom.app t)) =
    (d.read (K.X n)).hom ≫ limit.π ((S v).obj (K.X n)) (w.obj t)
  have h : a.app ((fibre s i).obj t) ≫ e.hom.app t = d.face (w.obj t) :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  erw [d.proj, ← (low).map_comp, ← Functor.map_comp, h]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
