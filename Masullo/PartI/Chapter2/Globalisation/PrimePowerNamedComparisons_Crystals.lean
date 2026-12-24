module

public import Masullo.PartI.Chapter2.Globalisation.NativeFConnections
public import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedCrystalBridge

/-!
# Change of envelope for completed crystals

Complete, Theorem I.2.3.5.1, pp. 68–69, and §I.3.4.2, pp. 92–97.
Keep the chart precision and the power of h independent. Restrict an F system
to the given list before identifying the coefficient rings with those of the
common completed nerve. Compare on generators of the scalar extensions.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
open Masullo.ADII.Site (finiteCartesian Frame)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.Complete.Crystals Masullo.Complete.Crystals.ListDescent
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)

local notation "Sm" => smoothRings.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
local notation "K" => (SimplexCategory × ℕ+ᵒᵖ)

section Powers

variable {D : Type} [SmallCategory D]

/-- The action of maps of Habiro diagrams on quotients by all powers of h. -/
@[expose] def quotientDiagrams (D : Type) [SmallCategory D] :
    (Dᵒᵖ ⥤ CommAlgCat.{0} Habiro) ⥤ (D × ℕ+)ᵒᵖ ⥤ CommRingCat.{0} where
  obj := powerRings
  map {B F} a := {
    app i := CommRingCat.ofHom (powerMap (a.app (op i.unop.1)) (le_refl i.unop.2.val)).toRingHom
    naturality i j f := by
      refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congrArg (Ideal.Quotient.mk (powerIdeal _ j.unop.2.val))
        (ConcreteCategory.congr_hom (a.naturality f.unop.1.op) y) }
  map_id B := NatTrans.ext (funext fun i => CommRingCat.hom_ext (RingHom.ext fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl))
  map_comp a b := NatTrans.ext (funext fun i => CommRingCat.hom_ext (RingHom.ext fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl))

/-- The maps from a chart diagram to its two-precision system. -/
@[expose] def powerProjections (B : Dᵒᵖ ⥤ CommAlgCat.{0} Habiro) :
    (CategoryTheory.Prod.fst D ℕ+).op ⋙ B ⋙ forget₂ _ CommRingCat ⟶ powerRings B where
  app i := CommRingCat.ofHom (Ideal.Quotient.mk (powerIdeal (B.obj (op i.unop.1)) i.unop.2.val))
  naturality _ _ _ := rfl

end Powers

variable {C : Type} [SmallCategory C] (R : C ⥤ Sm)

/-- Paper: Complete §I.3.4.2, p. 92. Quotient the F chart rings by hˢ. -/
@[expose] def modRingsF : (Index R × ℕ+)ᵒᵖ ⥤ CommRingCat.{0} :=
  powerRings (indexAlgebrasF R)

/-- Whole-chart evaluation gives the actual B quotient diagram. -/
@[expose] def wholePowerIso : modRings R ≅ powerRings (indexAlgebras R) :=
  let w (i : Index R) (s : ℕ+) : Ideal.span {imageOfH i ^ s.val} = Ideal.span {i.scalar (ofS h) ^ s.val} := by
    rw [imageOfH_eq, Index.scalar_ofS]
  NatIso.ofComponents (fun i =>
    (Ideal.quotEquivOfEq (w i.unop.1 i.unop.2)).toCommRingCatIso) (by
    intro i j f
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := modRes_surjective i.unop.1 i.unop.2 x
    rfl)

/-- Paper: Complete §I.3.4.2, p. 92. Multiplication at all pairs (r,s). -/
@[expose] def modRingsChange : modRings R ≅ modRingsF R :=
  wholePowerIso R ≪≫ (quotientDiagrams (Index R)).mapIso (@asIso _ _ _ _ _ (isIso_indexAlgebrasChange R))

/-- The component on every representative from the fractional algebra. -/
theorem modRingsChange_res (i : Index R) (s : ℕ+) (x : i.presentation.toAmbient.Bf i.presentation.J) :
    (modRingsChange R).hom.app (op (i,s)) (modRes i s (i.res x)) =
      Ideal.Quotient.mk (powerIdeal (algebraF i) s.val) (resF i (toF i.presentation x)) :=
  congrArg (Ideal.Quotient.mk (powerIdeal (algebraF i) s.val)) (ringChange_res i x)

/-- Multiplication commutes with the reduction from the native whole charts. -/
theorem powerProjections_change :
    Functor.whiskerLeft (CategoryTheory.Prod.fst (Index R) ℕ+).op (Native.ringIso R).hom ≫
        powerProjections (indexAlgebrasF R) =
      powerProjections (indexAlgebras R) ≫ (wholePowerIso R).inv ≫ (modRingsChange R).hom := by
  apply NatTrans.ext
  funext i
  exact CommRingCat.hom_ext (RingHom.ext fun _ => rfl)

/-- Paper: Complete §I.3.4.2, p. 92. Completed crystals in F charts. -/
@[expose] def SysF := Cart (modRingsF R)

instance instCategorySysF : Category (SysF R) :=
  inferInstanceAs (Category (Cart (modRingsF R)))

instance instMonoidalSysF : MonoidalCategory (SysF R) :=
  inferInstanceAs (MonoidalCategory (Cart (modRingsF R)))

instance instSymmetricSysF : SymmetricCategory (SysF R) :=
  inferInstanceAs (SymmetricCategory (Cart (modRingsF R)))

/-- Extension of scalars on all pairs of precisions. -/
def modExtension : Extension (modRingsChange R).hom :=
  (exists_extension _).some

/-- Paper: Complete I.2.3.5.1, p. 69. The equivalence is induced by the
same substitutions on the entire diagram of finite projectives. -/
@[expose] def completedCrystalChange : Sys R ≌ SysF R :=
  letI := iso_effective (modRingsChange R) (modExtension R)
  (modExtension R).push.asEquivalence

section Restriction

variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {B F : Jᵒᵖ ⥤ CommRingCat.{0}} {Z : Iᵒᵖ ⥤ CommRingCat.{0}}

/-- Restricting to a diagram and then extending scalars only depends on
the composite coefficient map. -/
private def restrictChange (v : I ⥤ J) {a : B ⟶ F} {b : v.op ⋙ F ⟶ Z} {c : v.op ⋙ B ⟶ Z}
    (P : Extension a) (Q : Extension b) (S : Extension c)
    (h : Functor.whiskerLeft v.op a ≫ b = c) :
    P.push ⋙ restrict v F ⋙ Q.push ≅ restrict v B ⋙ S.push :=
  compareFunctor (F := restrict v B) (f := c)
    (fun X => ((Move.unit P X).pull v).comp (Move.unit Q _) h)
    (fun _ => Move.unit S _)
    (fun l i x => (Q.on_maps ((restrict v F).map (P.push.map l)) i _).trans
      (congrArg ((Move.unit Q _).app i) (P.on_maps l (v.op.obj i) x)))
    (fun l => S.on_maps ((restrict v B).map l))

end Restriction

section Lists

variable (U : Sm) (V : generatingSets U.obj)
local notation "RX" => etaleRings (smoothSpec.obj (op U))
local notation "red" => reduceTo (diagonalTower U V) (diagonalTower_surj U V) (diagonalTower_nil U V)

/-- Read the chosen list on the identity chart, simultaneously at every
simplex and every equal pair of precisions. -/
@[expose] def fixedListIndex : Kᵒᵖ ⥤ Index (RX) × ℕ+ :=
  (CategoryTheory.Prod.sectR (identityLabel U V) K).op ⋙ (indices (RX)).leftOp

/-- The scalar identification of this F row with the common list nerve. -/
@[expose] def identityLevelsF :
    (fixedListIndex U V).op ⋙ modRingsF (RX) ≅ systemRings (diagonalTower U V) :=
  Functor.isoWhiskerLeft (fixedListIndex U V).op (modRingsChange (RX)).symm ≪≫ identityLevels U V

/-- Extend only the chosen row, after restriction. -/
def identityExtensionF : Extension (identityLevelsF U V).hom :=
  (exists_extension _).some

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. Restriction on F,
followed by reconstruction of the common completed stratification. -/
@[expose] def evalListF :
    SysF (RX) ⥤ Strat (forgetAlg (DV U V)) :=
  restrict (fixedListIndex U V) (modRingsF (RX)) ⋙ (identityExtensionF U V).push ⋙ (red).inverse

/-- The comparison of the two actual restrictions on all quotient modules. -/
def evalListChange_quotients :
    (completedCrystalChange (RX)).functor ⋙ restrict (fixedListIndex U V) (modRingsF (RX)) ⋙
        (identityExtensionF U V).push ≅
      equalOrders (RX) ⋙ atRow (levels (RX)) (identityLabel U V) ⋙ (identityExtension U V).push :=
  restrictChange (fixedListIndex U V) (modExtension (RX)) (identityExtensionF U V)
    (identityExtension U V)
    ((Functor.isoWhiskerLeft (fixedListIndex U V).op (modRingsChange (RX))).hom_inv_id_assoc _)

/-- Paper: Complete I.2.3.5.1, p. 69, and I.3.4.2.1, p. 97. The
comparison after passing from the full compatible system to the limit. -/
def evalListChange :
    (completedCrystalChange (RX)).functor ⋙ evalListF U V ≅ evalList U V :=
  Iso.compInverseIso (H := red) (G := evalList U V) (evalListChange_quotients U V ≪≫ (evalList_quotients U V).symm)

theorem evalListF_isEquivalence : (evalListF U V).IsEquivalence := by
  have h : ((completedCrystalChange (RX)).functor ⋙ evalListF U V).IsEquivalence :=
    (Functor.isEquivalence_iff_of_iso (evalListChange U V)).mpr (evalList_isEquivalence U V)
  exact Functor.isEquivalence_of_comp_left (completedCrystalChange (RX)).functor (evalListF U V)

end Lists


section NativeSystems

open ModuleCat

private theorem equiv_base {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (M : ModuleCat.{0} A) :
    Base (M := M) (N := (restrictScalars e.symm.toRingHom).obj M) e.toRingHom (fun x => x) := by
  let u : M ≅ (restrictScalars e.toRingHom).obj ((restrictScalars e.symm.toRingHom).obj M) :=
    (restrictScalarsEquivalenceOfRingEquiv e).counitIso.symm.app M
  refine (base_iff e.toRingHom u.hom).mpr ?_
  erw [Adjunction.homEquiv_symm_apply]
  infer_instance

private def switchMove (X : Crys R) :
    Move (Native.ringIso R).hom X ((Native.chartChangeF R).obj X) where
  app _ x := x
  base i := equiv_base (Iso.commRingCatIsoToRingEquiv ((Native.ringIso R).app i)) (X.obj.obj i)
  nat _ _ := rfl

local notation "pr" => CategoryTheory.Prod.fst (Index R) ℕ+

/-- The actual scalar extensions reducing the B chart modules modulo hˢ. -/
def reduceChartsB :
    Extension (powerProjections (indexAlgebras R) ≫ (wholePowerIso R).inv) :=
  (exists_extension _).some

/-- The actual scalar extensions reducing the F chart modules modulo hˢ. -/
def reduceChartsF : Extension (powerProjections (indexAlgebrasF R)) :=
  (exists_extension _).some

/-- The system of all reductions of a B crystal. -/
@[expose] def completeChartsB : Crys R ⥤ Sys R :=
  restrict (pr) (chartRings R) ⋙ (reduceChartsB R).push

/-- The system of all reductions of a native F crystal. -/
@[expose] def completeChartsF : CrysF R ⥤ SysF R :=
  restrict (pr) (chartRingsF R) ⋙ (reduceChartsF R).push

/-- Paper: Complete I.2.3.5.1, p. 69. Completing the native chart change
agrees with changing the two-precision system, including all morphisms. -/
def change_completeCharts :
    Native.chartChangeF R ⋙ completeChartsF R ≅ completeChartsB R ⋙ (completedCrystalChange R).functor :=
  let P := reduceChartsB R
  let Q := reduceChartsF R
  let S := modExtension R
  let w := (powerProjections_change R).trans (Category.assoc _ _ _).symm
  compareFunctor (F := restrict (pr) (chartRings R))
    (f := (powerProjections (indexAlgebras R) ≫ (wholePowerIso R).inv) ≫ (modRingsChange R).hom)
    (fun X => ((switchMove R X).pull (pr)).comp (Move.unit Q _) w)
    (fun _ => (Move.unit P _).comp (Move.unit S _) rfl)
    (fun l => Q.on_maps ((restrict (pr) (chartRingsF R)).map ((Native.chartChangeF R).map l)))
    (fun l i x => (S.on_maps ((completeChartsB R).map l) i _).trans
      (congrArg ((Move.unit S _).app i) (P.on_maps ((restrict (pr) (chartRings R)).map l) i x)))

end NativeSystems

section Framed

open Masullo.ADII.Site.Frame.TaylorEquivalence
local notation "RX(" U ")" => etaleRings (smoothSpec.obj (op U))

/-- Paper: Complete I.2.3.5.1 and I.3.4.2.1, pp. 69, 96–97.
Evaluation of the completed native F system is compatible with the
B evaluation of the crystal reconstructed from its original stratification. -/
def nativeListSquare (U : Sm) (V : generatingSets U.obj) :
    let X := smoothSpec.obj (op U)
    (connChange X).functor ⋙ Native.realizeSystem X ⋙ nativeExtension X ⋙
      completeChartsF RX(U) ⋙ evalListF U V ≅
    ConnPair.toStratified RX(U) ⋙ (stratificationEquiv X).inverse ⋙
      completeChartsB RX(U) ⋙ evalList U V :=
  let X := smoothSpec.obj (op U)
  let B := ConnPair.toStratified RX(U) ⋙ (stratificationEquiv X).inverse
  Functor.isoWhiskerRight (nativeChartSquare X) (completeChartsF RX(U) ⋙ evalListF U V) ≪≫
    Functor.isoWhiskerLeft B
      (Functor.isoWhiskerRight (change_completeCharts RX(U)) (evalListF U V) ≪≫
        Functor.isoWhiskerLeft (completeChartsB RX(U)) (evalListChange U V))

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. The square for an
enlargement of generator lists, on the F systems themselves. -/
def evalListF_bc (U : Sm) {V W : generatingSets U.obj} (h : V ≤ W) :
    evalListF U V ⋙ bc (u (enlargeMap U h)) ≅ evalListF U W :=
  ((Functor.whiskeringLeft _ _ _).obj (completedCrystalChange RX(U)).functor).preimageIso
    (Functor.isoWhiskerRight (evalListChange U V) (bc (u (enlargeMap U h))) ≪≫ evalList_bc U h ≪≫ (evalListChange U W).symm)

variable (E : Frame) (V : generatingSets E.R.obj)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 97. Read an F crystal
on the chosen row, then descend the frame map and take Taylor operators. -/
@[expose] def framedEvaluationF (hV : HasCoords E V) : SysF RX(E.R) ≌ E.Connection :=
  letI := evalListF_isEquivalence E.R V
  (evalListF E.R V).asEquivalence.trans (framedListEquiv E V hV)

/-- The frame comparison agrees across the change on all completed crystals. -/
def framedEvaluationChange (hV : HasCoords E V) :
    (completedCrystalChange RX(E.R)).functor ⋙ (framedEvaluationF E V hV).functor ≅
      evalList E.R V ⋙ (framedListEquiv E V hV).functor :=
  Functor.isoWhiskerRight (evalListChange E.R V) (framedListEquiv E V hV).functor

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Specialization of the
F evaluation gives the same classical PD stratification on the frame. -/
def framedEvaluation_special (hV : HasCoords E V) :
    (completedCrystalChange RX(E.R)).functor ⋙ (framedEvaluationF E V hV).functor ⋙
        (taylorEquiv E).inverse ⋙ bc (frameSpecial E) ≅
      evalList E.R V ⋙ bc (listSpecial E V) ⋙ (classicalFrameEquiv E V hV).inverse :=
  Functor.isoWhiskerRight (framedEvaluationChange E V hV)
      ((taylorEquiv E).inverse ⋙ bc (frameSpecial E)) ≪≫
    Functor.isoWhiskerLeft (evalList E.R V) (framedListEquiv_special_frame E V hV).symm

end Framed

section Nerves

open Masullo.ADII.Site.Frame
local notation "S" => Polynomial ℤ
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J

/-- The F coefficient diagram at all labels, simplices and both precisions. -/
@[expose] def chartLevelsF : Label R ⥤ Shape ⥤ CommRingCat.{0} :=
  Functor.curry.obj (chartIndices R ⋙ modRingsF R)

/-- The comparison of quotient diagrams, natural also in the label. -/
@[expose] def chartLevelsChange : chartLevels R ≅ chartLevelsF R :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft (chartIndices R) (modRingsChange R))

variable (U : Sm) (V : generatingSets U.obj)

/-- The F diagram of the fixed list, with independent exponents. -/
@[expose] def atListF : J × J ⥤ Δ ⥤ CommRingCat.{0} :=
  (Functor.curry.obj ((chartLevelsF _).obj (listLabel U V))).flip

/-- Multiplication identifies the two fixed-list diagrams. -/
@[expose] def atListChange : atList U V ≅ atListF U V :=
  (flipFunctor _ _ _).mapIso (Functor.curry.mapIso
    ((chartLevelsChange _).app (listLabel U V)))

/-- Paper: Complete (I.3.4.2.5), p. 95. The completed F nerve as
cosimplicial rings, computed as the limit over both precisions. -/
@[expose] def listNerveF : Δ ⥤ CommRingCat.{0} := limit (atListF U V)

/-- The two-index limit comparison from the diagonal B model. -/
@[expose] def listNerveChange : forgetAlg (DV U V) ≅ listNerveF U V :=
  DV_iterated U V ≪≫ (limitIsoLimitCurryCompLim (atList U V)).symm ≪≫ lim.mapIso (atListChange U V)

/-- At any pair of precisions this is the map on the actual quotients. -/
theorem listNerveChange_proj (s r : ℕ+) :
    (listNerveChange U V).hom ≫ limit.π (atListF U V) (op s, op r) =
      listProjection U V s r ≫ (atListChange U V).hom.app (op s, op r) := by
  let i := limitIsoLimitCurryCompLim (atList U V)
  have hw : i.inv ≫ limit.π (atList U V) (op s, op r) = limit.π _ (op s) ≫
      limit.π ((Functor.curry.obj (atList U V)).obj (op s)) (op r) :=
    (i.inv_comp_eq).mpr (limitIsoLimitCurryCompLim_hom_π_π _).symm
  erw [listNerveChange, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    limMap_π, ← Category.assoc i.inv, hw, ← DV_iterated_π, Category.assoc, Category.assoc, Category.assoc]
  rfl

/-- The frame projections without a choice of either envelope. -/
private def frameCone (E : Frame) :
    (Functor.const (J × J)).obj (forgetAlg (DXalg E)) ⟶
      (Functor.curry.obj E.diagonalDiagram).flip where
  app p := {
    app := fun a => dxProj E a p.1.unop p.2.unop
    naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x =>
      E.completedDiagonal_map_proj f p.1.unop p.2.unop x }
  naturality _ _ f := NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ fun x =>
    (E.completedProj_transition a (leOfHom f.1.unop) (leOfHom f.2.unop) x).symm)

variable (E : Frame) (W : generatingSets E.R.obj)

private def frameStages (hW : HasCoords E W) :
    (Functor.const (J × J)).obj (forgetAlg (DXalg E)) ⟶ atList E.R W :=
  frameCone E ≫ (flipFunctor _ _ _).map (Functor.curry.map (finiteFrameMap E W hW))

private theorem frameStages_proj (hW : HasCoords E W) (s r : ℕ+) :
    Functor.whiskerRight (frameMap E W hW) (forget₂ (CommAlgCat.{0} S) CommRingCat) ≫
      listProjection E.R W s r = (frameStages E W hW).app (op s, op r) := by
  apply NatTrans.ext
  funext a
  have he := frameMap_poly E W hW a s r
  rw [← finiteFrameMap_app] at he
  exact he

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Lift the finite frame
substitutions into the F limit. Coefficients are converted to the F
quotients before the lift. -/
def listFrameMapF (hW : HasCoords E W) : forgetAlg (DXalg E) ⟶ listNerveF E.R W :=
  limit.lift _ ⟨_, frameStages E W hW ≫ (atListChange E.R W).hom⟩

/-- The completed comparison commutes with the specified frame map.
This checks each finite substitution before taking the limit. -/
theorem listFrameMapF_change (hW : HasCoords E W) :
    Functor.whiskerRight (frameMap E W hW) (forget₂ (CommAlgCat.{0} S) CommRingCat) ≫ (listNerveChange E.R W).hom =
      listFrameMapF E W hW := by
  apply limit.hom_ext
  rintro ⟨s, r⟩
  erw [Category.assoc, listNerveChange_proj, ← Category.assoc, frameStages_proj,
    listFrameMapF, limit.lift_π]
  rfl

end Nerves
section NativeFrame

open Masullo.ADII.Site.Frame.TaylorEquivalence
open scoped TensorProduct Simplicial
open FrameChange ModuleCat MonoidalCategory Functor.LaxMonoidal
local notation "RX(" U ")" => etaleRings (smoothSpec.obj (op U))
variable (E : Frame) (V : generatingSets E.R.obj)

/-- Evaluate a two-precision system on the completed F list itself. -/
@[expose] def nativeList (U : Sm) (W : generatingSets U.obj) :
    SysF RX(U) ⥤ Strat (listNerveF U W) :=
  evalListF U W ⋙ bc (listNerveChange U W).hom

theorem nativeList_isEquivalence (U : Sm) (W : generatingSets U.obj) :
    (nativeList U W).IsEquivalence :=
  letI := evalListF_isEquivalence U W
  letI := bc_iso (listNerveChange U W)
  inferInstanceAs ((evalListF U W ⋙ bc (listNerveChange U W).hom).IsEquivalence)

private theorem bc_triangle_equivalence {A B C : SimplexCategory ⥤ CommRingCat.{0}}
    (f : A ⟶ B) (e : B ≅ C) (k : A ⟶ C) (h : f ≫ e.hom = k) (hf : (bc f).IsEquivalence) :
    (bc k).IsEquivalence := by
  have := bc_iso e
  exact Functor.isEquivalence_of_iso (compIso f e.hom k h)

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. The limit of the F frame
maps gives an equivalence on finite stratifications. -/
theorem listFrameMapF_equivalence (hV : HasCoords E V) :
    (bc (listFrameMapF E V hV)).IsEquivalence := by
  exact bc_triangle_equivalence (u (frameMap E V hV)) (listNerveChange E.R V) _
    (listFrameMapF_change E V hV) (frame_bc_isEquivalence E V hV)

/-- The F framed equivalence, using the limit frame morphism. -/
@[expose] def nativeFrameEquiv (hV : HasCoords E V) :
    Strat (listNerveF E.R V) ≌ E.Connection :=
  letI := listFrameMapF_equivalence E V hV
  (bc (listFrameMapF E V hV)).asEquivalence.symm.trans (taylorEquiv E)

instance nativeFrameEquiv_inverse_braided (hV : HasCoords E V) :
    (nativeFrameEquiv E V hV).inverse.Braided :=
  let f : E.completedDiagonal ⟶ listNerveF E.R V := listFrameMapF E V hV
  (inferInstance : ((taylorEquiv E).inverse ⋙ bc f).Braided)

instance nativeFrameEquiv_braided (hV : HasCoords E V) :
    (nativeFrameEquiv E V hV).functor.Braided :=
  forwardBraided (nativeFrameEquiv E V hV)

instance nativeFrameEquiv_monoidal (hV : HasCoords E V) :
    (nativeFrameEquiv E V hV).IsMonoidal :=
  monoidal_of_inverse (nativeFrameEquiv E V hV)

/-- The two Taylor functors agree after extending the B list along
multiplication to the true F nerve. -/
def nativeFrame_inverse (hV : HasCoords E V) :
    (framedListEquiv E V hV).inverse ⋙ bc (listNerveChange E.R V).hom ≅
      (nativeFrameEquiv E V hV).inverse :=
  Functor.associator (taylorEquiv E).inverse _ _ ≪≫
    Functor.isoWhiskerLeft _ (compIso (u (frameMap E V hV)) (listNerveChange E.R V).hom
      (listFrameMapF E V hV) (listFrameMapF_change E V hV))

def nativeFrame_forward (hV : HasCoords E V) :
    bc (listNerveChange E.R V).hom ⋙ (nativeFrameEquiv E V hV).functor ≅
      (framedListEquiv E V hV).functor :=
  Iso.compInverseIso (H := (nativeFrameEquiv E V hV).symm)
    (Iso.isoInverseComp (G := (framedListEquiv E V hV).symm) (nativeFrame_inverse E V hV))

/-- Evaluate through the F limit and descend the F frame map.
The result agrees with the B evaluation functor on completed crystals. -/
def nativeFrame_evaluation (hV : HasCoords E V) :
    (completedCrystalChange RX(E.R)).functor ⋙ nativeList E.R V ⋙
      (nativeFrameEquiv E V hV).functor ≅ evalList E.R V ⋙ (framedListEquiv E V hV).functor :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft (evalListF E.R V)
    (nativeFrame_forward E V hV)) ≪≫ framedEvaluationChange E V hV

local notation "vF(" h ")" => CommRingCat.Hom.hom (NatTrans.app (listFrameMapF E V h) ⦋0⦌)
local notation "R₀" => (Functor.obj (listNerveF (Frame.R E) V) ⦋0⦌ : CommRingCat)

/-- Taylor generators over the F ring at the vertex. -/
@[expose] def listGeneratorF (hV : HasCoords E V) (M : E.Connection) (x : M.M) :
    ((nativeFrameEquiv E V hV).inverse.obj M).M :=
  gen vF(hV) (coord E M.M x)

theorem listGeneratorF_change (hV : HasCoords E V) (M : E.Connection) (x : M.M) :
    ((nativeFrame_inverse E V hV).hom.app M).hom
      (gen ((listNerveChange E.R V).hom.app ⦋0⦌).hom (listGenerator E V hV M x)) =
        listGeneratorF E V hV M x :=
  compIso_gen (u (frameMap E V hV)) (listNerveChange E.R V).hom (listFrameMapF E V hV)
    (listFrameMapF_change E V hV) (stratify M) (coord E M.M x)

private theorem scalarTensor {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {X Y Z : ModuleCat.{0} R} (g : X ⊗ Y ⟶ Z) (x : X) (y : Y) (z : Z)
    (hg : g (x ⊗ₜ[R] y) = z) :
    (extendScalars f).map g (μ (extendScalars f) X Y (gen f x ⊗ₜ[S] gen f y)) = gen f z := by
  have e := CategoryTheory.congr_fun (Functor.Monoidal.δ_μ (extendScalars f) X Y)
    (gen f (M := X ⊗ Y) (x ⊗ₜ[R] y))
  exact (congrArg ((extendScalars f).map g) e).trans
    ((Step.map_gen f g _).trans (congrArg (gen f) hg))

/-- On the F vertex, multiplication of the two Taylor generators is
the generator of the tensor connection. -/
theorem listGeneratorF_tensor (hV : HasCoords E V) (M N : E.Connection) (x : M.M) (y : N.M) :
    (μ (nativeFrameEquiv E V hV).inverse M N).hom
      (listGeneratorF E V hV M x ⊗ₜ[R₀] listGeneratorF E V hV N y) =
      listGeneratorF E V hV (tensorConnection M N) (x ⊗ₜ[PowerSeries E.R.obj] y) :=
  scalarTensor vF(hV) (tensorVertex M N).hom _ _ _ (tensorVertex_tmul M N x y)

theorem listGeneratorF_one (hV : HasCoords E V) :
    (ε (nativeFrameEquiv E V hV).inverse).hom (1 : R₀) =
      listGeneratorF E V hV (scalarConnection E) (1 : PowerSeries E.R.obj) := by
  have h : unitCoord E 1 = 1 := map_one E.vertexIso.symm
  have e := unitVertex_apply E 1
  rw [h] at e
  exact (Step.map_gen vF(hV) (unitVertex E).hom _).trans (congrArg (gen vF(hV)) e)

end NativeFrame
end Masullo.Complete.Globalisation
