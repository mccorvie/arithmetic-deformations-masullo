module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChartNerve
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorProComposition
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Faces
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleSupport

/-!
# The formal and analytic opens of an atlas

Paper: Complete I.3.5.3.1, pp. 102–103. We keep all ordered tuples of labels,
including repetitions and tuples whose principal intersection is empty.
The inclusion of one atlas into a family identifies its restrictions with
the corresponding arrows of the incidence diagram. On the two opposite
sites these restrictions act in the direction of the ring maps.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens

open CategoryTheory Opposite
open Principal.Tuple hiding pull pull_comp pull_id
open Masullo.Complete.EInfinity CechLimit
open scoped CategoryTheory.Prod

local notation "Idx" A:max => (Functor.Elements (TupleSupport.labels (Cover.ι (Atlas.cover A))))ᵒᵖ

variable {A B C : Atlas}

/-- The diagram of labelled factors for one atlas. -/
@[expose] def factors (A : Atlas) : Idx A ⥤ Factor where
  obj j := ⟨(A, j.unop.obj.unop), j.unop.val⟩
  map u := ⟨𝟙 A ×ₘ u.unop.hom.unop, u.unop.map_val⟩
  map_id _ := rfl
  map_comp _ _ := Factor.Change.ext (Prod.ext (Category.id_comp _).symm rfl)

/-- The framed localization, with its actual map from the base. -/
@[expose] def X (A : Atlas) (j : Idx A) : Piece A.base :=
  openPiece ((factors A).obj j).label

/-- Pull all entries back along the chosen refinement indices. -/
@[expose] def pull (f : A ⟶ B) : Idx B ⥤ Idx A :=
  let α : TupleSupport.labels B.cover.ι ⟶ TupleSupport.labels A.cover.ι :=
    { app := fun _ => TypeCat.ofHom fun y => f.pick ∘ y
      naturality := fun _ _ _ => rfl }
  α.mapElements.op

/-- The parent tuple is obtained entry by entry without changing its order. -/
theorem pull_val (f : A ⟶ B) (j : Idx B) :
    ((pull f).obj j).unop.val = f.pick ∘ j.unop.val := rfl

theorem pull_id (A : Atlas) : pull (𝟙 A) = 𝟭 (Idx A) := rfl

theorem pull_comp (f : A ⟶ B) (g : B ⟶ C) : pull (f ≫ g) = pull g ⋙ pull f := rfl

/-- Changing the atlas keeps the ordinal fixed. -/
@[expose] def factorChange (f : A ⟶ B) : pull f ⋙ factors A ⟶ factors B where
  app j := ⟨f ×ₘ 𝟙 j.unop.obj.unop, rfl⟩
  naturality _ _ u := Factor.Change.ext (Prod.ext
    ((Category.id_comp f).trans (Category.comp_id f).symm)
    ((Category.comp_id u.unop.hom.unop).trans (Category.id_comp _).symm))

/-- A simplicial operator restricts pieces over the identity. -/
theorem overMap {i j : Idx A} (u : i ⟶ j) :
    Piece.Over (𝟙 A.base) (X A i) (X A j) :=
  Factor.selected ((factors A).map u)

/-- Restriction to a refinement over the given base map. -/
theorem overChange (f : A ⟶ B) (j : Idx B) :
    Piece.Over f.ring (X A ((pull f).obj j)) (X B j) :=
  Factor.selected ((factorChange f).app j)

section Family

variable {S : Type} [SmallCategory S] (s : S ⥤ Atlas)

/-- Embed one fibre in the category of elements of the whole family. -/
@[expose] def fibre (i : S) : Idx (s.obj i) ⥤ (labels s).Elementsᵒᵖ where
  obj x := Labelled.node (labels s) (i, x.unop.obj.unop) x.unop.val
  map {x y} u := Labelled.edge (labels s) (i := (i, x.unop.obj.unop))
    (j := (i, y.unop.obj.unop)) (x := x.unop.val) (y := y.unop.val)
    (𝟙 i ×ₘ u.unop.hom.unop)
    ((labels_fixed s i u.unop.hom.unop y.unop.val).trans u.unop.map_val)
  map_id _ := rfl
  map_comp _ _ := Quiver.Hom.unop_inj (Functor.Elements.hom_ext (Quiver.Hom.unop_inj
    (Prod.ext (Category.id_comp _).symm rfl)))

/-- Recover both the ordinal and all labels from the object of the family. -/
theorem fibre_injective (i : S) : Function.Injective (fibre s i).obj := by
  let read (z : (labels s).Elementsᵒᵖ) : Σ k : S, Idx (s.obj k) :=
    ⟨z.unop.obj.unop.1, Labelled.node (TupleSupport.labels (s.obj z.unop.obj.unop.1).cover.ι)
      z.unop.obj.unop.2 z.unop.val⟩
  intro x y h
  have e : (⟨i, x⟩ : Σ k : S, Idx (s.obj k)) = ⟨i, y⟩ := congrArg read h
  exact eq_of_heq (Sigma.mk.inj e).2

/-- The simplex map can be read off from the second coordinate. -/
instance fibreFaithful (i : S) : (fibre s i).Faithful where
  map_injective h := Quiver.Hom.unop_inj (Functor.Elements.hom_ext (Quiver.Hom.unop_inj
    (congrArg (fun u => u.unop.hom.unop.2) h)))

/-- Moving in the parameter category selects the parent tuple in the source fibre. -/
@[expose] def fibreChange {i j : S} (f : i ⟶ j) :
    pull (s.map f) ⋙ fibre s i ⟶ fibre s j where
  app y := Labelled.edge (labels s) (i := (i, y.unop.obj.unop))
    (j := (j, y.unop.obj.unop)) (x := ((pull (s.map f)).obj y).unop.val)
    (y := y.unop.val) (f ×ₘ 𝟙 _) rfl
  naturality _ _ u := Quiver.Hom.unop_inj (Functor.Elements.hom_ext (Quiver.Hom.unop_inj
    (Prod.ext ((Category.id_comp f).trans (Category.comp_id f).symm)
      ((Category.comp_id u.unop.hom.unop).trans (Category.id_comp _).symm))))

/-- On a fibre the incidence functor gives precisely the fixed-atlas diagram. -/
theorem fibre_incidence (i : S) : fibre s i ⋙ incidence s = factors (s.obj i) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y u
  apply heq_of_eq
  exact Factor.Change.ext (Prod.ext (s.map_id i) rfl)

/-- Incidence sends the parameter arrow to the given change of atlas. -/
theorem fibreChange_incidence {i j : S} (f : i ⟶ j) (y : Idx (s.obj j)) :
    (incidence s).map ((fibreChange s f).app y) = (factorChange (s.map f)).app y := rfl

end Family

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

/-- Simplicial restriction preserves the bottom markings. -/
theorem carriesMap {i j : Idx A} (u : i ⟶ j) :
    Carries c (overMap (A := A) u).map (X A i).frame (X A j).frame ⊥ ⊥ :=
  FramedDiagram.carries c _ _ _ (overMap (A := A) u).images

/-- Change of atlas preserves the bottom markings. -/
theorem carriesChange (f : A ⟶ B) (j : Idx B) :
    Carries c (overChange f j).map (X A ((pull f).obj j)).frame (X B j).frame ⊥ ⊥ :=
  FramedDiagram.carries c _ _ _ (overChange f j).images

open CategoryTheory.Limits AnalyticSite AnalyticEtale ProEtale Analytification
open affineGeneric FormalLeg AOmega.GlobalComparison
open scoped TensorProduct NormedField Valued

local notation "hA" R:max => affineGeneric_isLocallyNoetherianAnalytic c R
local notation "Site" R:max => AnalyticProEtale (affineGeneric c R) (hA R)
local notation "Raw" R:max => 𝒪[Cyclo.C c] ⊗[ℤ] CommRingCat.carrier
  (ObjectProperty.FullSubcategory.obj (R : smoothZ.FullSubcategory))
local notation "Formal" R:max =>
  FormalOpens (formalSpace (Analytification.sp (algebraMap 𝒪[Cyclo.C c] (Raw R))))

section Uniqueness

/-- Pulling an open chart back along any analytic map preserves subterminality.
The comparison with the constant chart reduces the claim to the monomorphism
obtained by pulling back the open immersion. -/
private theorem pullbackUnique {R : smoothZ.FullSubcategory} (U : Piece R)
    {Y : TauCeti.AdicSpace.{0}} (m : Y ⟶ affineGeneric c R)
    (hY : Y.IsLocallyNoetherianAnalytic) {V : AnalyticProEtale Y hY}
    (a b : V ⟶ (proChange m (hA R) hY).obj (U.analyticProObject c)) : a = b := by
  have := AnalyticEtale.finiteLimits hY
  have : TauCeti.PreAdicSpace.IsOpenImmersion (U.analyticObject c).π.hom :=
    isOpenImmersion_toAway c R U.a
  let W := (baseChange m hY).obj (U.analyticObject c)
  have : Mono W.π := (changeSquare m hY (U.analyticObject c)).mono_fst_of_mono
  let t := (AnalyticEtale.baseIsTerminal hY).from W
  have : Mono t := by
    constructor
    intro Z x y _
    apply (toAdic Y).map_injective
    exact (cancel_mono W.π).mp ((AnalyticEtale.w x).trans (AnalyticEtale.w y).symm)
  have : Mono ((ν_X Y hY).map t) := inferInstance
  have ht := (AnalyticEtale.baseIsTerminal hY).isTerminalObj (ν_X Y hY)
  apply (cancel_mono ((νChange m (hA R) hY).app (U.analyticObject c)).hom).mp
  exact (cancel_mono ((ν_X Y hY).map t)).mp (ht.hom_ext _ _)

end Uniqueness

section Restrictions

variable {R : smoothZ.FullSubcategory} {U V : Piece R}

/-- Analytic restriction with the identity base change removed. -/
@[expose] def analyticMap (h : Piece.Over (𝟙 R) U V) :
    op (U.analyticProObject c) ⟶ op (V.analyticProObject c) :=
  (h.analyticProRestriction c ≫
    (proChangeIdOf (affineGenericMap c (𝟙 R)) (hA R) (affineGenericMap_id c R)).hom.app
      (U.analyticProObject c)).op

/-- Formal restriction with the identity base change removed. -/
@[expose] def formalMap (h : Piece.Over (𝟙 R) U V) :
    U.formalObj c ⟶ V.formalObj c :=
  eqToHom (Piece.pull_id c (U.formalObj c)).symm ≫ h.formalMap c

private theorem analyticUnique {Z : (Site R)ᵒᵖ} (U : Piece R)
    (a b : op (U.analyticProObject c) ⟶ Z) : a = b :=
  Quiver.Hom.unop_inj (U.analyticProObject_unique c a.unop b.unop)

end Restrictions

/-- The localization pro-objects over the fixed affine, in restriction direction. -/
@[expose] def xA (A : Atlas) : Idx A ⥤ (Site A.base)ᵒᵖ where
  obj j := op ((X A j).analyticProObject c)
  map u := analyticMap c (overMap (A := A) u)
  map_id i := by apply analyticUnique c (X A i)
  map_comp {i _ _} _ _ := by apply analyticUnique c (X A i)

/-- Each analytic value is the constant pro-object of the localized affine. -/
theorem xA_obj (A : Atlas) (j : Idx A) :
    (xA c A).obj j = op ((X A j).analyticProObject c) := rfl

/-- The principal opens of the smooth formal model, in restriction direction. -/
@[expose] def tA (A : Atlas) : Idx A ⥤ (Formal A.base)ᵒᵖ where
  obj j := (X A j).formalObj c
  map u := formalMap c (overMap (A := A) u)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The formal object is the principal open cut out by the equation of the piece. -/
theorem tA_obj (A : Atlas) (j : Idx A) :
    (tA c A).obj j = op ((X A j).principalFormalOpen c) := rfl

/-- Restrict the analytic opens after pulling back along the affine generic map. -/
@[expose] def xChange (f : A ⟶ B) :
    pull f ⋙ xA c A ⋙ (proChange (affineGenericMap c f.ring) (hA A.base) (hA B.base)).op ⟶
      xA c B where
  app j := ((overChange f j).analyticProRestriction c).op
  naturality i _ _ := by
    apply Quiver.Hom.unop_inj
    apply pullbackUnique c (X A ((pull f).obj i)) (affineGenericMap c f.ring) (hA B.base)

/-- Restrict the formal opens after inverse image on the special fibres. -/
@[expose] def tChange (f : A ⟶ B) :
    pull f ⋙ tA c A ⋙ (formalOpenMap (smoothModelMap c f.ring)
      (smoothModelMap_over c f.ring)).op ⟶ tA c B where
  app j := (overChange f j).formalMap c
  naturality _ _ _ := Subsingleton.elim _ _

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The analytic diagram transported to
the generic fibre of the smooth model is the specialization of the formal diagram. -/
@[expose] def comparison (A : Atlas) :
    xA c A ⋙ (proChange (smoothModelRigidIso c A.base).hom (hA A.base)
      (rigid_analytic (smoothModel c A.base))).op ≅
    tA c A ⋙ (ν_formal (smoothModel c A.base)).op :=
  NatIso.ofComponents (fun i => ((X A i).analyticFormalIso c).symm.op)
    (by
      intro i j u
      apply Quiver.Hom.unop_inj
      apply pullbackUnique c (X A i) (smoothModelRigidIso c A.base).hom
        (rigid_analytic (smoothModel c A.base)))

section Compatibility

local notation "model" R:max => smoothModel c R
local notation "hD" R:max => rigid_analytic (model R)
local notation "rig" R:max => proChange (Iso.hom (smoothModelRigidIso c R)) (hA R) (hD R)

/-- The two restrictions correspond under the comparison, using the
base change squares for the rigid isomorphism and specialization. -/
theorem comparison_change (f : A ⟶ B) (j : Idx B) :
    (rig B.base).map ((xChange c f).app j).unop ≫
      (Piece.analyticProChangeIso c f.ring).hom.app
        ((xA c A).obj ((pull f).obj j)).unop ≫
      (proChange (smoothFormalMap c f.ring) (hD A.base) (hD B.base)).map
        ((comparison c A).inv.app ((pull f).obj j)).unop ≫
      (formalMap_νChange (model B.base) (model A.base)
        (smoothModelMap c f.ring) (smoothModelMap_over c f.ring)).hom.app
          ((tA c A).obj ((pull f).obj j)).unop =
    ((comparison c B).inv.app j).unop ≫
      (ν_formal (model B.base)).map ((tChange c f).app j).unop :=
  (overChange f j).analyticProRestriction_formal c ((tChange c f).app j).unop

end Compatibility

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
