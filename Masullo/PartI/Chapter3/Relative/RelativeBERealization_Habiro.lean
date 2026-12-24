module

public import Masullo.PartI.Chapter3.Relative.RelativeBERealization_Quotients
public import Masullo.PartI.Chapter3.Relative.RelativeBERealization_Milnor
public import Masullo.PartI.Chapter3.Relative.RelativeBERealization_Scalars

/-! # The relative Habiro algebra over the completed polynomial base

Realize the resolution, the reductions, and the completion simultaneously.
We use the product-compatible singleton map to test the actual realized
cone. No preservation of infinite products by realization is needed. -/

public section
noncomputable section
namespace Masullo.Complete.Relative.BERealization

open CategoryTheory Limits Opposite HomologicalComplex CochainComplex
open Masullo.ADII Hab Higher Scholze RelativeTotal RelativeNerve HabiroRelativeComplex
open Masullo.Complete.EInfinity CountableMilnorTower
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R} (M : AlgebraCompletion F)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "B" => Masullo.System.limit (baseSystem d)
local notation "k" => CommRingCat.of B
local notation "BEF" => realizationBEFunctor (k)
local notation "U" => BEAlgebra.forget (k)
local notation "Ev" => ChainAlgebra.evaluation (k)
local notation "V" => Functor.mapHomologicalComplex
  (ModuleCat.restrictScalars (habiroBase d)) (ComplexShape.up ℤ)
local notation "L" => (U) ⋙ (V) ⋙ Q
local notation "W" => HomologicalComplex.quasiIso (ModuleCat B : Type 1) (ComplexShape.up ℤ)
local notation "J" => ℕᵒᵖ

/-- The algebra resolution, before taking any quotients. -/
@[expose] def resolution : Sm ⥤ BEAlgebra (k) := M.resolution ⋙ (BEF)

/-- Comparison to the realized weighted total. -/
@[expose] def comparison : resolution M ⟶ algebraTotal F ⋙ (BEF) :=
  Functor.whiskerRight M.comparison (BEF)

/-- The algebra comparison is a strict quasi-isomorphism at each smooth algebra. -/
theorem comparison_weak (E : Sm) : BEQuasiIso (k) ((comparison M).app E) :=
  (realizationBEFunctor_weak_iff (M.comparison.app E)).mpr (M.weak E)

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The tower of strict
algebras realizing the derived quotients by the successive aᵣ. -/
@[expose] def tower : J ⥤ Sm ⥤ BEAlgebra (k) :=
  M.tower ⋙ (Functor.whiskeringRight Sm _ _).obj (BEF)

/-- The levelwise quotient maps as a strict cone of dg algebra maps. -/
@[expose] def reduce : (Functor.const J).obj (resolution M) ⟶ tower M :=
  ((Functor.whiskeringRight Sm _ _).obj (BEF)).mapCone
    (⟨M.resolution, M.reduce⟩ : Cone M.tower) |>.π

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The functorial dg
Barratt–Eccles algebra realizing the completed relative complex. -/
@[expose] def habiro : Sm ⥤ BEAlgebra (k) := M.algebra ⋙ (BEF)

/-- The strict completion unit. -/
@[expose] def complete : resolution M ⟶ habiro M := Functor.whiskerRight M.unit (BEF)

/-- The specified projections, with their transition equations in dg algebras. -/
@[expose] def projections : (Functor.const J).obj (habiro M) ⟶ tower M :=
  ((Functor.whiskeringRight Sm _ _).obj (BEF)).mapCone
    (⟨M.algebra, M.cone⟩ : Cone M.tower) |>.π

/-- The completion unit followed by the projections is the quotient cone. -/
theorem complete_projects : (Functor.const J).map (complete M) ≫ projections M = reduce M := by
  refine NatTrans.ext (funext fun r => NatTrans.ext (funext fun E => ?_))
  exact ((BEF).map_comp _ _).symm.trans
    (congrArg (BEF).map (congr_app (congr_app M.projects r) E))

section Stages

-- Compute the quotient on the regular singleton complex, then transport
-- across the two singleton maps. Regularity of the bar is unnecessary.
private theorem quotient_cone {b : Type} [CommRing b] (t : b)
    {X Y X' Y' : CochainComplex (ModuleCat.{0} b) ℤ}
    (p : X ⟶ Y) (q : X' ⟶ Y') (i : X ⟶ X') (j : Y ⟶ Y')
    (hi : QuasiIso i) (hj : QuasiIso j) (h : i ≫ q = p ≫ j)
    (hp : ∀ n, IsSMulRegular (X.X n) t ∧ Function.Surjective (p.f n) ∧
      ∀ x, p.f n x = 0 ↔ ∃ z, t • z = x) :
    ∃ e : Q.obj (mappingCone (t • 𝟙 X')) ≅ Q.obj Y',
      Q.map (mappingCone.inr (t • 𝟙 X')) ≫ e.hom = Q.map q := by
  let S := ShortComplex.mk (t • 𝟙 X) p (by
    apply HomologicalComplex.hom_ext
    intro n
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      ((hp n).2.2 (t • x)).mpr ⟨x, rfl⟩))
  have hs : S.ShortExact := shortExact_of_degreewise_shortExact S fun n =>
    ModuleCat.shortComplex_shortExact _ (hp n).2.2 (hp n).1 (hp n).2.1
  have a : (t • 𝟙 X) ≫ i = i ≫ (t • 𝟙 X') := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let g := mappingCone.map _ _ i i a
  have hg : QuasiIso g := GlobalFibre.quasiIso_coneMap _ _ i i a
  have hd : QuasiIso (mappingCone.descShortComplex S) := mappingCone.quasiIso_descShortComplex hs
  have eq : i ≫ mappingCone.inr (t • 𝟙 X') = mappingCone.inr S.f ≫ g :=
    (mappingCone.triangleMap _ _ _ _ a).comm₂.symm
  refine ⟨(asIso (Q.map g)).symm ≪≫ asIso (Q.map (mappingCone.descShortComplex S)) ≪≫
    asIso (Q.map j), ?_⟩
  apply (cancel_epi (Q.map i)).mp
  erw [← Category.assoc, ← Q.map_comp, eq, Q.map_comp, Category.assoc,
    Iso.trans_hom, Iso.symm_hom, asIso_inv, IsIso.hom_inv_id_assoc,
    Iso.trans_hom, asIso_hom, asIso_hom, ← Category.assoc, ← Q.map_comp,
    mappingCone.inr_descShortComplex, ← Q.map_comp, ← Q.map_comp, h]

/-- Paper: Complete Proposition I.3.5.4.1, p. 106, (I.3.5.4.2).
At every precision the strict realized map is the cofiber projection
for multiplication by the image of aᵣ in the completed base. -/
theorem derived_quotient (E : Sm) (r : ℕ) :
    let t := habiroBase d (algebraMap (Polynomial ℤ) Habiro (Hab.a r))
    let X := ((resolution M).obj E).X
    ∃ e : Q.obj (mappingCone (t • 𝟙 X)) ≅ Q.obj (((tower M).obj (op r)).obj E).X,
      Q.map (mappingCone.inr (t • 𝟙 X)) ≫ e.hom =
        Q.map (((reduce M).app (op r)).app E).map :=
  quotient_cone (b := B) _ ((Ev).map ((M.reduce.app (op r)).app E)) _
    (RealizationBE.singleton (M.resolution.obj E))
    (RealizationBE.singleton ((M.tower.obj (op r)).obj E))
    (RealizationBE.singleton_quasiIso _) (RealizationBE.singleton_quasiIso _)
    (RealizationBE.singleton_natural _ ((M.reduce.app (op r)).app E))
    (M.quotient r E (FintypeCat.of (Fin 1)))

end Stages

/-- Underlying cone of complexes, retaining the whole smooth algebra category. -/
@[expose] def underlyingCone :
    Cone (tower M ⋙ (Functor.whiskeringRight Sm _ _).obj (U)) :=
  ((Functor.whiskeringRight Sm _ _).obj (U)).mapCone
    (⟨habiro M, projections M⟩ : Cone (tower M))

/-- The underlying cone at a smooth algebra. -/
@[expose] def coneAt (E : Sm) : Cone ((tower M).flip.obj E ⋙ (U)) :=
  ((evaluation Sm _).obj E).mapCone (underlyingCone M)

section

private theorem of_comparison {T T' : Tower.{0,0} («A» := B)} (s : Cone T) (t : Cone T')
    (he : ∀ n, Epi (T.map (homOfLE (Nat.le_succ n)).op))
    (hl : QuasiIso (limit.lift T s)) (f : s.pt ⟶ t.pt) (hf : QuasiIso f)
    (a : T ⟶ T') (ha : ∀ n, QuasiIso (a.app (op n)))
    (h : ∀ n, f ≫ t.π.app (op n) = s.π.app (op n) ≫ a.app (op n)) :
    QuasiIso (TowerAugmentation.ofCone t).augmentationMap := by
  let g := limit.lift T s
  have hg : QuasiIso (TowerAugmentation.ofCone s).augmentationMap := by
    have H := quasiIso_augmentationMap_ofCone (limit.cone T) (limit.isLimit T)
    have e := TowerAugmentation.augmentationMap_naturality
      (TowerAugmentation.ofCone s) (TowerAugmentation.ofCone (limit.cone T)) g (𝟙 T)
      (fun n => (limit.lift_π s (op n)).trans (Category.comp_id _).symm)
    erw [countableMilnorFunctor.map_id, Category.comp_id] at e
    erw [← e]
    exact quasiIso_comp g _ (hφ := hl) (hφ' := H)
  apply (quasiIso_iff_comp_left f _).mp
  erw [TowerAugmentation.augmentationMap_naturality (TowerAugmentation.ofCone s)
    (TowerAugmentation.ofCone t) f a h]
  exact quasiIso_comp _ _ (hφ := hg) (hφ' := map_quasiIso_and_milnor_triangle.1 a ha)

end

/-- The Milnor comparison uses exactly the realized projections. -/
theorem milnor_comparison (E : Sm) :
    QuasiIso (TowerAugmentation.ofCone (coneAt M E)).augmentationMap :=
  of_comparison (singletonCone M E) (coneAt M E)
    (transition_epi M E (FintypeCat.of (Fin 1))) (singleton_limit M E)
    (RealizationBE.singleton (M.algebra.obj E)) (RealizationBE.singleton_quasiIso _)
    (Functor.whiskerLeft (M.tower.flip.obj E) (singletonLeg (k)))
    (fun _ => RealizationBE.singleton_quasiIso _)
    (fun n => RealizationBE.singleton_natural _ ((M.cone.app (op n)).app E))

/-- Paper: Complete Proposition I.3.5.4.1, p. 106, (I.3.5.4.2).
The underlying realized cone represents coherent cones from every
complex over the completed polynomial base. -/
theorem habiro_limit (E : Sm) : IAlgebra.IsHomotopyLimitCone (W) (coneAt M E).π :=
  Milnor.universal _ (milnor_comparison M E)

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The derived universal
property also holds with all smooth-algebra parameters simultaneously. -/
theorem habiro_limit_family :
    IAlgebra.IsHomotopyLimitCone (IAlgebra.diagramEquivalences (W) Sm) (underlyingCone M).π :=
  Milnor.family _ (milnor_comparison M)

/-- The natural comparison on cochains after forgetting polynomial scalars. -/
@[expose] def identifies : habiro M ⋙ (L) ≅ crystalline F :=
  (Functor.isoWhiskerLeft M.algebra (restrictedIso (k) (habiroBase d))).symm ≪≫ M.identifies

/-- Recover the uncompleted total from the resolution. -/
@[expose] def beforeCompletion : resolution M ⋙ (L) ⟶ total F :=
  (Functor.isoWhiskerLeft M.resolution (restrictedIso (k) (habiroBase d))).inv ≫
    Functor.whiskerRight M.comparison ((Ev) ⋙ (V) ⋙ Q) ≫ Functor.whiskerRight (toTotal F) Q

/-- The object before completion realizes the uncompleted total. -/
theorem beforeCompletion_isIso (E : Sm) : IsIso ((beforeCompletion M).app E) := by
  have h : IsIso (((Ev) ⋙ (V) ⋙ Q).map (M.comparison.app E)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars (habiroBase d))).mpr
        (M.weak E))
  exact IsIso.comp_isIso' (inferInstanceAs
    (IsIso ((restrictedIso (k) (habiroBase d)).inv.app (M.resolution.obj E))))
    (IsIso.comp_isIso' h
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (toTotal_quasiIso F E)))

/-- The chosen identifications carry the dg unit into the printed completion unit. -/
theorem complete_eq (E : Sm) :
    (L).map ((complete M).app E) ≫ (identifies M).hom.app E =
      (beforeCompletion M).app E ≫ (cyclotomicUnit F).app E := by
  let e := restrictedIso (k) (habiroBase d)
  have h : ((Ev) ⋙ (V) ⋙ Q).map (M.unit.app E) ≫ M.identifies.hom.app E =
      ((Ev) ⋙ (V) ⋙ Q).map (M.comparison.app E) ≫ Q.map ((toTotal F).app E) ≫
        (cyclotomicUnit F).app E := NatTrans.congr_app M.unit_eq E
  change ((BEF) ⋙ (L)).map (M.unit.app E) ≫ e.inv.app _ ≫ M.identifies.hom.app E =
    (e.inv.app _ ≫ _ ≫ Q.map ((toTotal F).app E)) ≫ _
  erw [← Category.assoc, e.inv.naturality, Category.assoc, h, Category.assoc, Category.assoc]
  rfl

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The base action is a natural
transformation of strict dg algebras. -/
@[expose] def baseAction :
    (Functor.const Sm).obj ((habiro M).obj (baseObject R)) ⟶ habiro M :=
  (Functor.constComp _ _ (BEF)).inv ≫ Functor.whiskerRight (action F M) (BEF)

/-- Paper: Complete Proposition I.3.5.4.1, p. 106, clause 2. Both projection
and derived naturality hold for the same strict base morphism. -/
theorem action_eq (E : Sm) :
    (baseAction M).app E = (habiro M).map (fromBase E) ∧
    (∀ r : ℕ, (baseAction M).app E ≫ ((projections M).app (op r)).app E =
      ((projections M).app (op r)).app (baseObject R) ≫
        ((tower M).obj (op r)).map (fromBase E)) ∧
    (L).map ((baseAction M).app E) ≫ (identifies M).hom.app E =
      (identifies M).hom.app (baseObject R) ≫ (crystalline F).map (fromBase E) := by
  have h : (baseAction M).app E = (habiro M).map (fromBase E) := Category.id_comp _
  rw [h]
  exact ⟨rfl, fun r => ((projections M).app (op r)).naturality (fromBase E),
    (identifies M).hom.naturality (fromBase E)⟩

section Fibre

local notation "CH" => CochainComplex (ModuleCat Habiro : Type 1) ℤ
local notation "DH" => DerivedCategory (ModuleCat Habiro : Type 1)
local notation "sp" => taylorConeStage 1
local notation "upN" => ComplexShape.up ℕ
local notation "red" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars (constAug R)) upN
local notation "res" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars (ground R)) upN
local notation "extH" => ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
  (ModuleCat Habiro)

section

private theorem inverts :
    (HomologicalComplex.quasiIso (ModuleCat.{0} Habiro) (.up ℤ)).IsInvertedBy ((sp) ⋙ Q) := by
  intro X Y f hf
  have : QuasiIso f := hf
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
  exact GlobalFibre.quasiIso_coneMap _ _ f f (by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])

private def transport {C : Type*} [Category* C] {X Y : C ⥤ CH} (e : X ⋙ Q ≅ Y ⋙ Q) :
    X ⋙ (sp) ⋙ Q ≅ Y ⋙ (sp) ⋙ Q :=
  let G : DH ⥤ DH := Localization.lift _ inverts Q
  let i : Q ⋙ G ≅ (sp) ⋙ Q := Localization.fac _ inverts Q
  (Functor.isoWhiskerLeft X i).symm ≪≫ Functor.isoWhiskerRight e G ≪≫
    Functor.isoWhiskerLeft Y i

private def invert {C : Type*} [Category* C] {X Y : C ⥤ CH} (v : X ⟶ Y)
    (h : ∀ E, QuasiIso (v.app E)) : X ⋙ Q ≅ Y ⋙ Q := by
  let u := Functor.whiskerRight v Q
  have hu (E) : IsIso (u.app E) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (h E)
  letI := NatIso.isIso_of_isIso_app u
  exact asIso u

end

/-- Paper: Complete Proposition I.3.5.4.1, p. 106, (I.3.5.4.3).
Apply the two-term resolution of ℤ to the realized dg algebra itself.
Transport along the unit-compatible completion comparison, then use
the three specified arrows of the affine comparison. -/
def habiroFibre : habiro M ⋙ (U) ⋙ (V) ⋙ (sp) ⋙ Q ≅
    relDeRham R ⋙ (red) ⋙ (res) ⋙ (extH) ⋙ Q :=
  transport (X := habiro M ⋙ (U) ⋙ (V)) (Y := crystallineComplex F)
    (identifies M ≪≫ (crystallineComplex_comparison F).exists.choose) ≪≫
  (invert (toCompletedFibre F) (fun E => (c3 F E).1)).symm ≪≫
  invert (toExpandedFibre F) (fun E => (c3 F E).2.1) ≪≫
  invert (toForms F) (fun E => (c3 F E).2.2)

end Fibre

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The same witness
works for the original algebra cone and its realized underlying cone. -/
theorem exists_completion (F : ZFrame d R) :
    ∃ N : AlgebraCompletion F,
      IAlgebra.IsHomotopyLimitCone
        (IAlgebra.diagramEquivalences (RelativeAlgebra.weakEquivalences B) Sm) N.cone ∧
      IAlgebra.IsHomotopyLimitCone (IAlgebra.diagramEquivalences (W) Sm) (underlyingCone N).π := by
  obtain ⟨N, hN⟩ := c1 F
  exact ⟨N, hN, habiro_limit_family N⟩

end Masullo.Complete.Relative.BERealization
