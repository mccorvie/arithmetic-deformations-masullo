module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedCrystalBridge_Taylor
public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedCrystalBridge_Composition

/-! # From the completed list nerve to framed connections

Complete I.3.4.2.1, pp. 92–97. The comparison of rings points from the
frame to the list. Consequently the inverse of the equivalence constructed
here first sums the Taylor series and then extends scalars. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Masullo.ADII Masullo.ADII.Affine ClassicalCech Masullo.ADII.Site.Lifting
open Masullo.ADII.Site (Frame)
open Masullo.ADII.Site.Frame.TaylorEquivalence

variable (F : Frame) (V : generatingSets F.R.obj)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. Lift the reduced
comparison and its three Hom cohomology isomorphisms through all orders. -/
theorem frame_bc_isEquivalence (hV : HasCoords F V) :
    (bc (u (frameMap F V hV))).IsEquivalence := by
  obtain ⟨he, hc⟩ := reduced_bc_frame F V hV
  exact lift_strat _ (DXalg_regular F) (DV_regular F.R V) he hc

/-- The underlying ring diagram of `DXalg` is definitionally the completed
diagonal (`forgetAlg_DXalg`). No transport of the Taylor edge is needed. -/
@[expose] def frameBaseEquiv (hV : HasCoords F V) :
    Strat F.completedDiagonal ≌ Strat (forgetAlg (DV F.R V)) :=
  letI := frame_bc_isEquivalence F V hV
  (bc (u (frameMap F V hV))).asEquivalence

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 97. The framed comparison
on a fixed generating list containing the coordinates. -/
@[expose] def framedListEquiv (hV : HasCoords F V) :
    Strat (forgetAlg (DV F.R V)) ≌ F.Connection :=
  (frameBaseEquiv F V hV).symm.trans (taylorEquiv F)

section Monoidal

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 97. On connections the
inverse comparison first takes the Taylor tensor and unit maps, then
extends scalars from the frame to the list. -/
instance framedListEquiv_inverse_braided (hV : HasCoords F V) :
    (framedListEquiv F V hV).inverse.Braided :=
  let f : F.completedDiagonal ⟶ forgetAlg (DV F.R V) := u (frameMap F V hV)
  (inferInstance : ((taylorEquiv F).inverse ⋙ bc f).Braided)

instance framedListEquiv_braided (hV : HasCoords F V) :
    (framedListEquiv F V hV).functor.Braided :=
  FrameChange.forwardBraided (framedListEquiv F V hV)

instance framedListEquiv_isMonoidal (hV : HasCoords F V) :
    (framedListEquiv F V hV).IsMonoidal :=
  FrameChange.monoidal_of_inverse (framedListEquiv F V hV)

open scoped Simplicial TensorProduct
open MonoidalCategory Functor.LaxMonoidal ModuleCat FrameChange

local notation "vmap(" h ")" => CommRingCat.Hom.hom
  (NatTrans.app (u (frameMap _ _ h)) ⦋0⦌)
local notation "R₀(" F "," V ")" =>
  (Functor.obj (forgetAlg (DV (Frame.R F) V)) ⦋0⦌ : CommRingCat)

/-- The generator in the scalar extension of the Taylor vertex. -/
@[expose] def listGenerator (hV : HasCoords F V) (M : F.Connection) (v : M.M) :
    ((framedListEquiv F V hV).inverse.obj M).M :=
  gen vmap(hV) (coord F M.M v)

private theorem extend_tensor {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {X Y Z : ModuleCat.{0} R} (g : X ⊗ Y ⟶ Z) (x : X) (y : Y) (z : Z)
    (hg : g (x ⊗ₜ[R] y) = z) :
    (extendScalars f).map g (μ (extendScalars f) X Y (gen f x ⊗ₜ[S] gen f y)) = gen f z := by
  have e := CategoryTheory.congr_fun (Functor.Monoidal.δ_μ (extendScalars f) X Y)
    (gen f (M := X ⊗ Y) (x ⊗ₜ[R] y))
  exact (congrArg ((extendScalars f).map g) e).trans
    ((Step.map_gen f g _).trans (congrArg (gen f) hg))

/-- On pure generators the inverse tensor constraint is induced by the
ordinary pure tensor of sections of the two connections. -/
theorem framedListEquiv_μ_gen (hV : HasCoords F V) (M N : F.Connection)
    (v : M.M) (w : N.M) :
    (μ (framedListEquiv F V hV).inverse M N).hom
      (listGenerator F V hV M v ⊗ₜ[R₀(F,V)] listGenerator F V hV N w) =
      listGenerator F V hV (tensorConnection M N) (v ⊗ₜ[PowerSeries F.R.obj] w) :=
  extend_tensor vmap(hV) (tensorVertex M N).hom _ _ _ (tensorVertex_tmul M N v w)

/-- The inverse unit constraint takes one to the generator of the
scalar connection given by one. -/
theorem framedListEquiv_ε_one (hV : HasCoords F V) :
    (ε (framedListEquiv F V hV).inverse).hom (1 : R₀(F,V)) =
      listGenerator F V hV (scalarConnection F) (1 : PowerSeries F.R.obj) := by
  have h : unitCoord F 1 = 1 := map_one F.vertexIso.symm
  have e := unitVertex_apply F 1
  rw [h] at e
  exact (Step.map_gen vmap(hV) (unitVertex F).hom _).trans (congrArg (gen vmap(hV)) e)

end Monoidal

section Enlargement
open scoped Simplicial
variable {V} {W : generatingSets F.R.obj}

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Extension to a larger list
agrees with direct extension of the framed stratification. -/
def frameBase_enlarge (hVW : V ≤ W) (hV : HasCoords F V) (hW : HasCoords F W) :
    (frameBaseEquiv F V hV).functor ⋙ bc (u (enlargeMap F.R hVW)) ≅
      (frameBaseEquiv F W hW).functor :=
  FrameChange.compIso (u (frameMap F V hV)) (u (enlargeMap F.R hVW)) (u (frameMap F W hW))
    ((Functor.whiskerRight_comp _ _ _).symm.trans
      (congrArg u (frameMap_enlarge F hVW hV hW)))

/-- The inverse functors agree on enlargement, naturally in the connection. -/
def framedListEquiv_inverse_enlarge (hVW : V ≤ W) (hV : HasCoords F V) (hW : HasCoords F W) :
    (framedListEquiv F V hV).inverse ⋙ bc (u (enlargeMap F.R hVW)) ≅
      (framedListEquiv F W hW).inverse :=
  Functor.associator (taylorEquiv F).inverse _ _ ≪≫
    Functor.isoWhiskerLeft _ (frameBase_enlarge F hVW hV hW)

/-- The enlargement isomorphism respects the generator of every Taylor section. -/
theorem framedListEquiv_inverse_enlarge_gen (hVW : V ≤ W) (hV : HasCoords F V)
    (hW : HasCoords F W) (M : F.Connection) (v : M.M) :
    ((framedListEquiv_inverse_enlarge F hVW hV hW).hom.app M).hom
      (gen ((u (enlargeMap F.R hVW)).app ⦋0⦌).hom (listGenerator F V hV M v)) =
    listGenerator F W hW M v :=
  FrameChange.compIso_gen (u (frameMap F V hV)) (u (enlargeMap F.R hVW)) (u (frameMap F W hW))
    ((Functor.whiskerRight_comp _ _ _).symm.trans (congrArg u (frameMap_enlarge F hVW hV hW)))
    (stratify M) (FrameChange.coord F M.M v)

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. The comparison of connections
is natural in the list datum and uses the specified enlargement map. -/
def framedListEquiv_enlarge (hVW : V ≤ W) (hV : HasCoords F V) (hW : HasCoords F W) :
    bc (u (enlargeMap F.R hVW)) ⋙ (framedListEquiv F W hW).functor ≅
      (framedListEquiv F V hV).functor :=
  Iso.compInverseIso (H := (framedListEquiv F W hW).symm)
    (Iso.isoInverseComp (G := (framedListEquiv F V hV).symm)
      (framedListEquiv_inverse_enlarge F hVW hV hW))

end Enlargement

section Classical
open scoped Simplicial

/-- The scalar map to the chosen first reduction. -/
@[expose] def toSpecial (C : SimplexCategory ⥤ CommAlgCat.{0} (Polynomial ℤ)) :
    forgetAlg C ⟶ redObj C 1 where
  app a := CommRingCat.ofHom (modOne (C.obj a))
  naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun x => (modOne_map (C.map f) x).symm)

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Specialize the framed diagram
to the factorially completed PD nerve of the identity presentation. -/
@[expose] def frameSpecial : F.completedDiagonal ⟶ PDnerve F.R F.R :=
  toSpecial (DXalg F) ≫ (redFrameIso F).hom

/-- Specialization to the PD nerve of the polynomial presentation. -/
@[expose] def listSpecial : forgetAlg (DV F.R V) ⟶ PDnerve (poly V) F.R :=
  toSpecial (DV F.R V) ≫ (redListIso F.R V).hom

/-- The actual PD map comparing the two classical presentations. -/
@[expose] def classicalFrameMap (hV : HasCoords F V) :
    PDnerve F.R F.R ⟶ PDnerve (poly V) F.R :=
  (redFrameIso F).inv ≫ red (frameMap F V hV) 1 ≫ (redListIso F.R V).hom

theorem classicalFrameMap_apply (hV : HasCoords F V) (a : SimplexCategory)
    (x : pdCompletion (envelope F.R a.len).object) :
    (classicalFrameMap F V hV).app a x = liftPD (PDFrame.extension F V a hV) x :=
  PDFrame.reduced_frame F V a hV x

/-- Conjugating the reduction by the specified PD identifications
preserves the equivalence on descent data. -/
theorem classicalFrameMap_isEquivalence (hV : HasCoords F V) :
    (bc (classicalFrameMap F V hV)).IsEquivalence := by
  let a := (redFrameIso F).inv
  let b := red (frameMap F V hV) 1
  let c := (redListIso F.R V).hom
  have ha : (bc a).IsEquivalence := FrameChange.bc_iso (redFrameIso F).symm
  have hb : (bc b).IsEquivalence := (reduced_bc_frame F V hV).1
  have hc : (bc c).IsEquivalence := FrameChange.bc_iso (redListIso F.R V)
  have hd := Functor.isEquivalence_of_iso (FrameChange.compIso b c _ rfl)
  exact Functor.isEquivalence_of_iso (FrameChange.compIso a (b ≫ c) _ rfl)

/-- The fixed-list equivalence on the two classical PD presentations. -/
@[expose] def classicalFrameEquiv (hV : HasCoords F V) :
    Strat (PDnerve F.R F.R) ≌ Strat (PDnerve (poly V) F.R) :=
  letI := classicalFrameMap_isEquivalence F V hV
  (bc (classicalFrameMap F V hV)).asEquivalence

theorem frameSpecial_square (hV : HasCoords F V) :
    u (frameMap F V hV) ≫ listSpecial F V =
      frameSpecial F ≫ classicalFrameMap F V hV := by
  apply NatTrans.ext
  funext a
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  exact (PDFrame.frame_square F V a hV x).trans
    (classicalFrameMap_apply F V hV a ((frameSpecial F).app a x)).symm

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. The Taylor stratification
reduced on the list is naturally the reduced Taylor stratification extended
along the map of classical PD presentations. -/
def framedListEquiv_inverse_special (hV : HasCoords F V) :
    (framedListEquiv F V hV).inverse ⋙ bc (listSpecial F V) ≅
      (taylorEquiv F).inverse ⋙ bc (frameSpecial F) ⋙ bc (classicalFrameMap F V hV) :=
  Functor.associator (taylorEquiv F).inverse (bc (u (frameMap F V hV))) _ ≪≫
    Functor.isoWhiskerLeft _ (FrameChange.compIso _ _ _ (frameSpecial_square F V hV) ≪≫
      (FrameChange.compIso _ _ _ rfl).symm)

/-- In degree zero the PD comparison preserves the section used to
generate each of the two successive scalar extensions. -/
theorem framedListEquiv_inverse_special_gen (hV : HasCoords F V) (M : F.Connection)
    (v : M.M) :
    ((framedListEquiv_inverse_special F V hV).hom.app M).hom
      (gen ((listSpecial F V).app ⦋0⦌).hom (listGenerator F V hV M v)) =
    gen ((classicalFrameMap F V hV).app ⦋0⦌).hom
      (gen ((frameSpecial F).app ⦋0⦌).hom (FrameChange.coord F M.M v)) := by
  let e := FrameChange.compIso (frameSpecial F) (classicalFrameMap F V hV) _ rfl
  have h := FrameChange.compIso_gen _ _ _ (frameSpecial_square F V hV)
    (stratify M) (FrameChange.coord F M.M v)
  exact (congrArg (e.inv.app (stratify M)).hom h).trans
    (FrameChange.compIso_inv_gen _ _ _ rfl (stratify M) (FrameChange.coord F M.M v))

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 96. The specialization
square for the forward equivalence, valued in classical list descent data. -/
def framedListEquiv_special (hV : HasCoords F V) :
    bc (listSpecial F V) ≅ (framedListEquiv F V hV).functor ⋙
      (taylorEquiv F).inverse ⋙ bc (frameSpecial F) ⋙ bc (classicalFrameMap F V hV) :=
  Iso.isoInverseComp (G := (framedListEquiv F V hV).symm) (framedListEquiv_inverse_special F V hV)

/-- Equivalently, compare the two reductions on the PD nerve of the
identity presentation, after descending the list data. -/
def framedListEquiv_special_frame (hV : HasCoords F V) :
    bc (listSpecial F V) ⋙ (classicalFrameEquiv F V hV).inverse ≅
      (framedListEquiv F V hV).functor ⋙ (taylorEquiv F).inverse ⋙ bc (frameSpecial F) :=
  Iso.compInverseIso (H := classicalFrameEquiv F V hV)
    (framedListEquiv_special F V hV ≪≫
      Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
        (Functor.associator _ _ _).symm)

end Classical
end Masullo.Complete.Crystals
