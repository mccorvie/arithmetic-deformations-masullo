module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Bar
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Products
public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Milnor
import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Precision_Imports

/-!
# Coherent cones over the Habiro ring

For Complete I.2.1.2.1, p. 56, the precision comparison is needed in families.
We adapt the prefix resolution of `Precision.Tower` to the relative chain algebras.
The same resolution gives a test for strict cones on other small categories.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite.Comparison

open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Higher
  Higher.Weighted Higher.IAlgebra Higher.IAlgebra.Precision Higher.IAlgebra.Precision.Bar
  Masullo.ADII.Scholze
open Descent.AffineBar (Index)

variable (B : Type) [CommRing B]
local notation "Δ" => SimplexCategory
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "CA" => ChainAlgebra (CommRingCat.of B)
local notation "Wb" => RelativeAlgebra.weakEquivalences B
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of B)
local notation "Tot" => total (simplexChains B)

/-- The cell resolution provides a coherent unit and a natural comparison
with the ordinary simplex total on underlying complexes. The latter detects
weak equivalences of maps between totals. -/
structure Resolution where
  S : (Δ ⥤ CA) ⥤ CA
  η : 𝟭 CA ⟶ Functor.const Δ ⋙ S
  weak_unit (A : CA) : (Wb) (η.app A)
  invariant : diagramEquivalences (Wb) Δ ≤ (Wb).inverseImage S
  compare : S ⋙ (Ev) ⟶ (Functor.whiskeringRight Δ _ _).obj (Ev) ⋙ Tot
  weak_compare (X : Δ ⥤ CA) : QuasiIso (compare.app X)
  detect {X Y : Δ ⥤ CA} (f : X ⟶ Y) :
    (Wb) (S.map f) ↔
      QuasiIso ((total (simplexChains B)).map (Functor.whiskerRight f (Ev)))

section

-- Retain the component formula of the comparison at the singleton.
private def unitMap (E : WeightDiagram (CommRingCat.of B))
    (ops : E.toSimplexWeights.Operations) (hO : E.PreservesConstants ops) :
    𝟭 (ChainAlgebra (CommRingCat.of B)) ⟶ Functor.const Δ ⋙ E.toSimplexWeights.functor ops where
  app A := {
    app I := E.constantLevel A I
    natural u := E.constantLevel_rename A u
    unit := hO.unit A
    mul := hO.mul A }
  naturality A B f := by
    apply ChainAlgebra.Hom.ext
    funext I
    exact (constComparison (E.ε I)).naturality (f.app I)

private theorem of_operations (E : WeightDiagram (CommRingCat.of B))
    (ops : E.toSimplexWeights.Operations) (hO : E.PreservesConstants ops) :
    Nonempty (Resolution B) := by
  refine ⟨⟨_, unitMap B E ops hO, fun A => E.quasiIso_constantLevel A oneI ⟨0⟩,
    fun _ _ f hf => E.toSimplexWeights.invariant (Functor.whiskerRight f Ev) hf,
    { app := fun X => (E.toSimplexTotal oneI ⟨0⟩).app (X ⋙ Ev)
      naturality := fun X Y f => (E.toSimplexTotal oneI ⟨0⟩).naturality (Functor.whiskerRight f Ev) },
    fun X => E.quasiIso_toSimplexTotal_app oneI ⟨0⟩ (X ⋙ Ev),
    fun {X Y} f => E.quasiIso_map_iff oneI ⟨0⟩ (Functor.whiskerRight f Ev)⟩⟩

private theorem of_products (E : WeightDiagram (CommRingCat.of B)) (P : E.Products)
    (hn : P.Compatible) (hu : P.Unital) (hc : P.Symmetric) (ha : P.Associative)
    (hK : ∀ I, (E.K I).IsStrictlyLE 0) (he : P.Augmented) :
    Nonempty (Resolution B) :=
  of_operations B E _ (P.preservesConstants hn hu hc ha hK he)

end

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The augmented cell weights construct
the total functor and the singleton detection criterion simultaneously. -/
theorem resolution_exists : Nonempty (Resolution B) := by
  let R := CommRingCat.of B
  let o : Cell.Orders := fun I => by
    letI : Fintype I := FintypeCat.fintype
    exact LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let P := Cell.products R o
  refine of_products B (Cell.diagram R o) P
    (P.compatible_iff.mpr ?_) (P.unital_iff.mpr ?_) (P.symmetric_iff.mpr ?_)
    (P.associative_iff.mpr ?_) (Cell.diagram_bounded R o) (P.augmented_iff.mpr ?_)
  · exact fun {_ _ _ _} => Cell.products_compatible_apply R o
  · exact Cell.products_unital_explicit R o
  · exact Cell.products_symmetric R o
  · exact Cell.products_associative R o
  · exact Cell.products_augmented R o

private theorem weak_piMap {ι : Type} {X Y : ι → CA} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, (Wb) (f i)) : (Wb) (Limits.Pi.map f) := by
  have := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := ModuleCat.{0} B) (I := ι)
  have : (Wb).IsStableUnderProductsOfShape ι := by
    unfold RelativeAlgebra.weakEquivalences
    infer_instance
  exact MorphismProperty.limMap (W := Wb)
    (Discrete.natTrans (F := Discrete.functor X) (G := Discrete.functor Y)
      (fun j => f j.as)) (fun j => hf j.as)

section
variable {B} {J : Type} [SmallCategory J]
local notation "V" => diagramEquivalences (Wb) Jᵒᵖ
variable {D : Type 1} [Category.{0} D] (U : J ⥤ D) {Y : D} (t : IsTerminal Y)
  (S : Resolution B)

@[expose] def allChains (Y : D) :=
  barFunctor U CA ⋙ (evaluation _ _).obj (op Y)

private def prefixes :=
  barFunctor U CA ⋙ (Functor.whiskeringLeft _ _ _).obj U.op

private def project (F : Jᵒᵖ ⥤ CA) : Cone (U.op ⋙ bar U F) where
  pt := (bar U F).obj (op Y)
  π := {
    app j := (bar U F).map (t.from (U.obj j.unop)).op
    naturality := by
      intro i j f
      erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, Functor.op_map,
        ← Functor.map_comp, ← op_comp, t.hom_ext (U.map f.unop ≫ _) _] }

private def restrictChains :
    allChains (B := B) U Y ⋙ Functor.const Jᵒᵖ ⟶ prefixes (B := B) U where
  app F := (project U t F).π
  naturality F G f := by
    ext i : 2
    exact ((barMap U f).naturality (t.from (U.obj i.unop)).op).symm

@[expose] def constantChains (Y : D) :
    Functor.const Δ ⟶ Functor.const Jᵒᵖ ⋙ allChains (B := B) U Y where
  app A :=
    { app a := Pi.lift (f := coeff ((Functor.const Jᵒᵖ).obj A))
        (fun _ : Index U Y a => 𝟙 A)
      naturality := by
        intro a b θ
        apply Bar.hom_ext
        intro s
        erw [Category.assoc, Pi.lift_comp_π, Category.assoc, map_π,
          Pi.lift_comp_π_assoc, Category.id_comp] }
  naturality A B f := by
    ext a : 2
    apply Bar.hom_ext
    intro s
    erw [Category.assoc, Pi.lift_comp_π, Category.assoc, barMap_π,
      Pi.lift_comp_π_assoc, Category.id_comp, Category.comp_id]
    rfl

private theorem bar_weak {F G : Jᵒᵖ ⥤ CA} (f : F ⟶ G) (hf : V f) (Z : D) :
    diagramEquivalences (Wb) Δ ((barMap U f).app (op Z)) := by
  intro a
  exact weak_piMap B (X := coeff F) (Y := coeff G)
    (fun s : Index U Z a => f.app (op (s.chain.obj 0))) (fun s => hf _)

variable [U.Full] [U.Faithful]

private def expand :
    (Functor.whiskeringRight Jᵒᵖ _ _).obj (Functor.const Δ) ⟶ prefixes (B := B) U where
  app F := augmentation U F
  naturality F G f := by
    refine NatTrans.ext (funext fun i => NatTrans.ext (funext fun a => ?_))
    apply Bar.hom_ext
    intro s
    erw [Category.assoc, augmentation_π, Category.assoc, barMap_π, augmentation_π_assoc]
    exact (f.naturality (U.preimage s.base).op).symm

private theorem constant_restrict (Z : CA) :
    (Functor.const Jᵒᵖ).map ((constantChains (B := B) U Y).app Z) ≫
      (restrictChains (B := B) U t).app ((Functor.const Jᵒᵖ).obj Z) =
      (expand (B := B) U).app ((Functor.const Jᵒᵖ).obj Z) := by
  refine NatTrans.ext (funext fun i => NatTrans.ext (funext fun a => ?_))
  apply Bar.hom_ext
  intro s
  erw [Category.assoc, pullback_π, Pi.lift_comp_π, augmentation_π]
  rfl

private theorem comparison_fac {A : CA} {F : Jᵒᵖ ⥤ CA}
    (c : (Functor.const Jᵒᵖ).obj A ⟶ F) (i : Jᵒᵖ) :
    ((constantChains (B := B) U Y).app A ≫ (allChains (B := B) U Y).map c) ≫ (project U t F).π.app i =
      (Functor.const Δ).map (c.app i) ≫ (augmentation U F).app i := by
  have h := congr_app ((restrictChains (B := B) U t).naturality c) i
  have h' := congr_app (constant_restrict (B := B) U t A) i
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  rw [NatTrans.comp_app] at h'
  refine (Category.assoc _ _ _).trans ((congrArg ((constantChains (B := B) U Y).app A ≫ ·) h).trans ?_)
  rw [← Category.assoc]
  refine (congrArg (· ≫ ((prefixes (B := B) U).map c).app i) h').trans ?_
  exact (congr_app ((expand (B := B) U).naturality c) i).symm

private def fullTotal (Y : D) := allChains (B := B) U Y ⋙ S.S

private def partialTotals := prefixes (B := B) U ⋙ (Functor.whiskeringRight _ _ _).obj S.S

private def toFull (Y : D) :
    𝟭 CA ⟶ Functor.const Jᵒᵖ ⋙ fullTotal U S Y :=
  S.η ≫ Functor.whiskerRight (constantChains (B := B) U Y) S.S

private def restrictTotals :
    fullTotal U S Y ⋙ Functor.const Jᵒᵖ ⟶ partialTotals U S where
  app F := {
    app i := S.S.map ((project U t F).π.app i)
    naturality i j f := by
      exact (Category.id_comp _).trans
        ((congrArg S.S.map ((project U t F).w f).symm).trans (S.S.map_comp _ _)) }
  naturality F G f := by
    ext i : 2
    exact (S.S.map_comp _ _).symm.trans
      ((congrArg S.S.map (congr_app ((restrictChains (B := B) U t).naturality f) i)).trans
        (S.S.map_comp _ _))

private def toPartial : 𝟭 (Jᵒᵖ ⥤ CA) ⟶ partialTotals U S :=
  (Functor.whiskeringRight Jᵒᵖ _ _).map S.η ≫
    Functor.whiskerRight (expand (B := B) U) ((Functor.whiskeringRight _ _ _).obj S.S)

private theorem total_restrict (Z : CA) :
    (Functor.const Jᵒᵖ).map ((toFull U S Y).app Z) ≫
      (restrictTotals U t S).app ((Functor.const Jᵒᵖ).obj Z) =
      (toPartial U S).app ((Functor.const Jᵒᵖ).obj Z) := by
  refine NatTrans.ext (funext fun i => ?_)
  change (S.η.app Z ≫ S.S.map _) ≫ S.S.map _ = S.η.app Z ≫ S.S.map _
  erw [Category.assoc, ← S.S.map_comp]
  exact congrArg (fun f => S.η.app Z ≫ S.S.map f) (congr_app (constant_restrict (B := B) U t Z) i)

private theorem weak_comp {A A' C : CA} {f : A ⟶ A'} {g : A' ⟶ C}
    (hf : (Wb) f) (hg : (Wb) g) : (Wb) (f ≫ g) := by
  change QuasiIso ((Ev).map _)
  rw [(Ev).map_comp]
  exact quasiIso_comp _ _ (hφ := hf) (hφ' := hg)

private theorem partial_weak (F : Jᵒᵖ ⥤ CA) : V ((toPartial U S).app F) := by
  intro i
  exact weak_comp (S.weak_unit _) ((S.detect _).mpr (quasiIso_prefix U F i.unop (Ev)))

private theorem full_invariant (Y : D) :
    V ≤ (Wb).inverseImage (fullTotal U S Y) :=
  fun _ _ f hf => S.invariant _ (bar_weak U f hf Y)

private theorem partial_invariant : V ≤ (V).inverseImage (partialTotals U S) :=
  fun _ _ f hf i => S.invariant _ (bar_weak U f hf (U.obj i.unop))

include t in
/-- Test a cone by the simplex total of the replicated constant cone followed
by the induced map of bar constructions. -/
theorem of_bar {A : CA} {F : Jᵒᵖ ⥤ CA} (c : (Functor.const Jᵒᵖ).obj A ⟶ F)
    (hc : QuasiIso ((Tot).map (Functor.whiskerRight
      ((constantChains (B := B) U Y).app A ≫ (allChains (B := B) U Y).map c) Ev))) :
    IsHomotopyLimitCone (Wb) c := by
  obtain ⟨S⟩ := resolution_exists B
  refine criterion (Wb) (fullTotal U S _) (partialTotals U S)
    (toFull U S _) (restrictTotals U t S) (toPartial U S) c
    (full_invariant U S _) (partial_invariant U S) (total_restrict U t S)
    (partial_weak U S F) ?_
  change (Wb) ((S.η.app A ≫ S.S.map ((constantChains (B := B) U Y).app A)) ≫
    S.S.map ((allChains (B := B) U Y).map c))
  erw [Category.assoc, ← S.S.map_comp]
  exact weak_comp (S.weak_unit _) ((S.detect _).mpr hc)

end
section
variable {B} {D : Type 1} [Category.{0} D] (U : ℕ ⥤ D) {Y : D} (t : IsTerminal Y)
  (S : Resolution B) [U.Full] [U.Faithful]

-- Compare the tower of constant cosimplicial objects with the tower of
-- prefix replacements. The limit of the latter is the full replacement.
include t in
private theorem comparison_weak {A : CA} {F : ℕᵒᵖ ⥤ CA}
    (c : (Functor.const ℕᵒᵖ).obj A ⟶ F)
    (hc : IsLimit ((Ev).mapCone (⟨A, c⟩ : Cone F)))
    (he : ∀ n, Epi ((Ev).map (F.map (homOfLE (Nat.le_succ n)).op))) :
    (Wb) ((toFull U S Y).app A ≫ (fullTotal U S Y).map c) := by
  change (Wb) ((S.η.app A ≫ S.S.map ((constantChains (B := B) U Y).app A)) ≫
    S.S.map ((allChains (B := B) U Y).map c))
  erw [Category.assoc, ← S.S.map_comp]
  apply weak_comp (S.weak_unit _)
  apply (S.detect _).mpr
  let L := (Functor.whiskeringRight Δ _ _).obj (Ev)
  let s := (Functor.const Δ ⋙ L).mapCone (⟨A, c⟩ : Cone F)
  let q := L.mapCone (prefixCone U t F)
  refine milnor ((Tot).mapCone s) ((Tot).mapCone q)
    (totalLimit s (fun _ => hc)) (totalLimit q (fun a => prefixLimit U t F (Ev) a))
    (fun n => epi_total _ (fun _ => he n))
    (fun n => epi_total _ (fun a => prefixEpi U F (Ev) a (homOfLE (Nat.le_succ n))))
    (Functor.whiskerRight (augmentation U F) (L ⋙ Tot)) (fun n => quasiIso_prefix U F n (Ev))
    _ ?_
  intro n
  have h := congrArg (L ⋙ Tot).map (comparison_fac (B := B) U t c (op n))
  exact ((L ⋙ Tot).map_comp _ _).symm.trans (h.trans ((L ⋙ Tot).map_comp _ _))

end

attribute [local instance] uliftCategory

-- The extra terminal object indexes the full product over all strings.
private def charts : ℕ ⥤ ULift.{1} (WithTerminal ℕ) :=
  WithTerminal.incl ⋙ ULift.equivalence.functor

private instance chartsFull : charts.Full := by unfold charts; infer_instance
private instance chartsFaithful : charts.Faithful := by unfold charts; infer_instance

private def topChart : IsTerminal (ULift.up.{1} (WithTerminal.star : WithTerminal ℕ)) :=
  IsTerminal.ofUnique _ (h := fun X => inferInstanceAs (Unique (X.down ⟶ WithTerminal.star)))

/-- The countable tower comparison holds in the localized category of
parameterized diagrams, with weak equivalences evaluated at each parameter. -/
theorem tower_family {K : Type*} [Category* K] {A : K ⥤ CA} {F : ℕᵒᵖ ⥤ K ⥤ CA}
    (c : (Functor.const ℕᵒᵖ).obj A ⟶ F)
    (hc : ∀ i, IsLimit ((((evaluation K CA).obj i) ⋙ (Ev)).mapCone
      (⟨A, c⟩ : Cone F)))
    (he : ∀ i n, Epi ((Ev).map ((F.map (homOfLE (Nat.le_succ n)).op).app i))) :
    IsHomotopyLimitCone (diagramEquivalences (Wb) K) c := by
  obtain ⟨S⟩ := resolution_exists B
  exact resolve_family (Wb) (fullTotal charts S _) (partialTotals charts S)
    (toFull charts S _) (restrictTotals charts topChart S) (toPartial charts S)
    (full_invariant charts S _) (partial_invariant charts S) (total_restrict charts topChart S)
    c (fun _ => partial_weak charts S _)
    (fun i => comparison_weak charts topChart S _ (hc i) (he i))

end Masullo.Complete.CrystallineSite.Comparison
