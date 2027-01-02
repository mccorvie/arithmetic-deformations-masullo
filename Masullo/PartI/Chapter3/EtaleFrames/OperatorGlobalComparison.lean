module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitComposition
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitSections
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRefine_Image

/-!
# Restricting derived sections with a change of coefficients

Paper: Complete I.3.5.3.1, pp. 102–103. A restriction of labels and a restriction
of opens induce a single map on derived limits. It is computed before taking
the limit and so retains the arrows of the entire receiving diagram.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta

open CategoryTheory Limits DerivedCategory Opposite Stacks.DerivedFunctor
open Masullo.Complete.EInfinity.CechLimit.Restriction
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
attribute [local instance] HasDerivedCategory.standard pushModuleGrothendieck
attribute [local instance 10000] directSheafify

local notation "D" F:max => Functor.mapDerivedCategory F
local notation "cmp" F:max G:max => Functor.mapDerivedCategoryCompIso F G

section Exact

variable {X Y : Type 2} [Category.{1} X] [Category.{1} Y] [Abelian X] [Abelian Y]
  (F : X ⥤ Y) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem derived_id_map : NatTrans.mapDerivedCategory (𝟙 F) = 𝟙 (D F) := by
  apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso X (.up ℤ))
  intro K
  have e : (NatTrans.mapHomologicalComplex (𝟙 F) (.up ℤ)).app K = 𝟙 _ :=
    HomologicalComplex.hom_ext _ _ fun _ => rfl
  erw [NatTrans.mapDerivedCategory_app_Q_obj, e, Q.map_id, Category.id_comp,
    Iso.hom_inv_id_app, NatTrans.id_app]
  rfl

private theorem forward_id {Z : Type 2} [Category.{1} Z] [Abelian Z]
    (G : Y ⥤ Z) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    forward F G (F ⋙ G) (𝟙 _) = (cmp F G).hom := by
  rw [forward_eq, derived_id_map, Category.comp_id]

end Exact

variable {I J H : Type} [SmallCategory I] [SmallCategory J] [SmallCategory H]
  {A : Type 1} [CommRing A] {R : Type} [CommRing R] (ψ : R ≃+* A)

local notation "P" t:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) t
local notation "W" w:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w
local notation "E" i:max => Equivalence.functor (coverScalars (I := i) A ψ)
local notation "T" i:max => coverDerivedLimit i R
local notation "r" w:max => coverDerivedLimitPull R w

/-- Restriction of scalars commutes with reindexing the entire derived diagram. -/
@[expose] def scalarExchange (k : J ⥤ I) :
    D (E I) ⋙ D (W k) ≅ D (P k) ⋙ D (E J) :=
  cmp (E I) (W k) ≪≫ (cmp (P k) (E J)).symm

section Selection

variable {C : Type 1} [Category.{0} C] (x : I ⥤ Cᵒᵖ) (k : J ⥤ I) (y : J ⥤ Cᵒᵖ)
  (s : k ⋙ x ⟶ y)

private def scalarSelection : (P x ⋙ E I) ⋙ W k ⟶ P y ⋙ E J :=
  Functor.whiskerRight ((Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)).map s) (E J)

private theorem exchange_selection (Z : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A)) :
    (scalarExchange ψ k).hom.app ((D (P x)).obj Z) ≫
      (D (E J)).map ((moveIndex A x k y s).app Z) ≫ (cmp (P y) (E J)).hom.app Z =
    (D (W k)).map ((cmp (P x) (E I)).hom.app Z) ≫
      (forward (P x ⋙ E I) (W k) (P y ⋙ E J) (scalarSelection ψ x k y s)).app Z := by
  let a := (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)).map s
  have h := forward_paste (P x) (P k) (P y) (E J) (P k ⋙ E J) (P y ⋙ E J)
    a (𝟙 _) (scalarSelection ψ x k y s) (𝟙 _)
    (fun F => (Category.comp_id _).trans (Category.id_comp _).symm) Z
  have h₂ := forward_paste (P x) (E I) (P x ⋙ E I) (W k) (E I ⋙ W k) (P y ⋙ E J)
    (𝟙 _) (𝟙 _) (scalarSelection ψ x k y s) (scalarSelection ψ x k y s)
    (fun _ => rfl) Z
  rw [forward_id, forward_id] at h h₂
  unfold scalarExchange moveIndex
  erw [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc,
    h, Iso.inv_hom_id_app_assoc, h₂]
  rfl

private theorem exchange_reindex (Z : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A)) :
    (scalarExchange ψ k).hom.app ((D (P x)).obj Z) ≫
      (D (E J)).map ((moveIndex A x k (k ⋙ x) (𝟙 _)).app Z) =
    (coverReindexIso A x k ψ).hom.app Z := by
  have h := exchange_selection ψ x k (k ⋙ x) (𝟙 _) Z
  have hi : scalarSelection ψ x k (k ⋙ x) (𝟙 _) = 𝟙 ((P x ⋙ E I) ⋙ W k) := by
    unfold scalarSelection
    erw [(Functor.whiskeringLeft _ _ _).map_id, Functor.whiskerRight_id]
    rfl
  erw [hi, forward_id] at h
  apply (cancel_mono ((cmp (P (k ⋙ x)) (E J)).hom.app Z)).mp
  change (_ ≫ _) ≫ _ =
    ((D (W k)).map ((cmp (P x) (E I)).hom.app Z) ≫
      (cmp (P x ⋙ E I) (W k)).hom.app Z ≫ (cmp (P (k ⋙ x)) (E J)).inv.app Z) ≫ _
  rw [Category.assoc, h]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

private def restrictCombined (Z : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A)) :
    (T I).obj ((D (P x ⋙ E I)).obj Z) ⟶ (T J).obj ((D (P y ⋙ E J)).obj Z) :=
  (r k).app _ ≫ (T J).map
    ((forward (P x ⋙ E I) (W k) (P y ⋙ E J) (scalarSelection ψ x k y s)).app Z)

private theorem restrictCombined_comp (l : H ⥤ J) (z : H ⥤ Cᵒᵖ)
    (t : l ⋙ y ⟶ z) (u : (l ⋙ k) ⋙ x ⟶ z)
    (h : ∀ i, s.app (l.obj i) ≫ t.app i = u.app i)
    (Z : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A)) :
    restrictCombined ψ x k y s Z ≫ restrictCombined ψ y l z t Z =
      restrictCombined ψ x (l ⋙ k) z u Z := by
  have e := forward_paste (P x ⋙ E I) (W k) (P y ⋙ E J) (W l) (W k ⋙ W l) (P z ⋙ E H)
    (scalarSelection ψ x k y s) (𝟙 _) (scalarSelection ψ x (l ⋙ k) z u)
    (scalarSelection ψ y l z t) (by
      intro F
      rw [NatTrans.id_app, Category.id_comp]
      apply NatTrans.ext
      funext i
      exact congrArg (ModuleCat.restrictScalars ψ.toRingHom).map
        ((F.map_comp (s.app (l.obj i)) (t.app i)).symm.trans (congrArg F.map (h i)))) Z
  rw [forward_id] at e
  unfold restrictCombined
  erw [Category.assoc, (r l).naturality_assoc, Functor.comp_map,
    ← (T H).map_comp, e, (T H).map_comp, ← Category.assoc ((r l).app _),
    ← Category.assoc, derived_pull_comp]
  rfl

end Selection

/-- First reindex and then apply the given arrow in the receiving category. -/
@[expose] def limitMove (k : J ⥤ I)
    {X : DerivedCategory (I ⥤ ModuleCat.{1} A)} {Y : DerivedCategory (J ⥤ ModuleCat.{1} A)}
    (f : (D (P k)).obj X ⟶ Y) :
    (T I).obj ((D (E I)).obj X) ⟶ (T J).obj ((D (E J)).obj Y) :=
  (r k).app _ ≫ (T J).map ((scalarExchange ψ k).hom.app X ≫ (D (E J)).map f)

theorem limitMove_natural (k : J ⥤ I)
    {X U : DerivedCategory (I ⥤ ModuleCat.{1} A)} {Y V : DerivedCategory (J ⥤ ModuleCat.{1} A)}
    (a : X ⟶ U) (b : Y ⟶ V) (f : (D (P k)).obj X ⟶ Y) (g : (D (P k)).obj U ⟶ V)
    (h : (D (P k)).map a ≫ g = f ≫ b) :
    (T I).map ((D (E I)).map a) ≫ limitMove ψ k g =
      limitMove ψ k f ≫ (T J).map ((D (E J)).map b) := by
  have hn := (scalarExchange ψ k).hom.naturality a
  dsimp only [Functor.comp_map] at hn
  unfold limitMove
  erw [(r k).naturality_assoc, Functor.comp_map, Category.assoc ((r k).app _),
    ← (T J).map_comp, ← (T J).map_comp, reassoc_of% hn,
    Category.assoc ((scalarExchange ψ k).hom.app X),
    ← (D (E J)).map_comp, ← (D (E J)).map_comp, h]

section Composition

variable {C : Type 1} [Category.{0} C] (x : I ⥤ Cᵒᵖ) (k : J ⥤ I) (y : J ⥤ Cᵒᵖ)
  (s : k ⋙ x ⟶ y)

private theorem limitMove_comparison (Z : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A)) :
    limitMove ψ k ((moveIndex A x k y s).app Z) ≫ (T J).map ((cmp (P y) (E J)).hom.app Z) =
      (T I).map ((cmp (P x) (E I)).hom.app Z) ≫ restrictCombined ψ x k y s Z := by
  unfold limitMove restrictCombined
  erw [Category.assoc, ← (T J).map_comp, Category.assoc, exchange_selection, (r k).naturality_assoc,
    Functor.comp_map, (T J).map_comp]
  rfl

theorem limitMove_comp (l : H ⥤ J) (z : H ⥤ Cᵒᵖ)
    (t : l ⋙ y ⟶ z) (u : (l ⋙ k) ⋙ x ⟶ z)
    (h : ∀ i, s.app (l.obj i) ≫ t.app i = u.app i)
    (Z : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A)) :
    limitMove ψ k ((moveIndex A x k y s).app Z) ≫ limitMove ψ l ((moveIndex A y l z t).app Z) =
      limitMove ψ (l ⋙ k) ((moveIndex A x (l ⋙ k) z u).app Z) := by
  apply (cancel_mono ((T H).map ((cmp (P z) (E H)).hom.app Z))).mp
  erw [Category.assoc, limitMove_comparison, ← Category.assoc, limitMove_comparison,
    Category.assoc, restrictCombined_comp ψ x k y s l z t u h, limitMove_comparison]

end Composition

section Covers

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (U : GrothendieckTopology C) (V : GrothendieckTopology B) (φ : C ⥤ B)
  [φ.IsContinuous U V] [RepresentablyFlat φ] (x : I ⥤ Cᵒᵖ) (k : J ⥤ I) (y : J ⥤ Bᵒᵖ)
  (s : k ⋙ x ⋙ φ.op ⟶ y)

/-- Descent to a small diagram, taking the derived presheaf before changing scalars. -/
@[expose] def readCover
    (hx : PreservesFiniteLimits (x.lan : (I ⥤ ModuleCat.{1} A) ⥤ (Cᵒᵖ ⥤ ModuleCat.{1} A)))
    (lx : ∀ F : Sheaf U (ModuleCat.{1} A), IsIso (limit.pre F.obj x))
    (M : DerivedCategory (Sheaf U (ModuleCat.{1} A))) :
    (D (ModuleCat.restrictScalars.{1} ψ.toRingHom)).obj ((RΓ U A).obj M) ≅
      (T I).obj ((D (E I)).obj ((sectionsOn A U x).obj M)) :=
  (coverDescent U A x ψ hx lx).app M ≪≫ (T I).mapIso ((coverSectionsIso U A x ψ).app M)

theorem readCover_change
    (hx : PreservesFiniteLimits (x.lan : (I ⥤ ModuleCat.{1} A) ⥤ (Cᵒᵖ ⥤ ModuleCat.{1} A)))
    (lx : ∀ F : Sheaf U (ModuleCat.{1} A), IsIso (limit.pre F.obj x))
    (hy : PreservesFiniteLimits (y.lan : (J ⥤ ModuleCat.{1} A) ⥤ (Bᵒᵖ ⥤ ModuleCat.{1} A)))
    (ly : ∀ F : Sheaf V (ModuleCat.{1} A), IsIso (limit.pre F.obj y))
    {M : DerivedCategory (Sheaf U (ModuleCat.{1} A))}
    {N : DerivedCategory (Sheaf V (ModuleCat.{1} A))}
    (f : M ⟶ (derivedPush U V A φ).obj N) :
    (D (ModuleCat.restrictScalars.{1} ψ.toRingHom)).map (sectionsMap U V A φ f) ≫
        (readCover ψ V y hy ly N).hom =
      (readCover ψ U x hx lx M).hom ≫
        limitMove ψ k (refineRows A U k x (k ⋙ x) (𝟙 _) M) ≫
        (T J).map ((D (E J)).map (sectionsAcross U V φ (k ⋙ x) y s f)) := by
  have a := coverDescent_sectionsAcross U V A φ x y k s ψ hx lx hy ly f
  change _ ≫ (coverDescent V A y ψ hy ly).hom.app N ≫ (T J).map
      ((coverSectionsIso V A y ψ).hom.app N) =
    ((coverDescent U A x ψ hx lx).hom.app M ≫ (T I).map ((coverSectionsIso U A x ψ).hom.app M)) ≫ _
  unfold limitMove refineRows
  erw [← Category.assoc, a, Category.assoc, Category.assoc, ← (T J).map_comp,
    Category.assoc ((coverSectionsReindexIso U A x k ψ).hom.app M),
    Category.assoc ((D (E J)).map _), Iso.inv_hom_id_app, Category.comp_id,
    Category.assoc ((coverDescent U A x ψ hx lx).hom.app M),
    Category.assoc ((r k).app ((D (E I)).obj _)), exchange_reindex, (r k).naturality_assoc,
    Functor.comp_map, ← (T J).map_comp, ← (T J).map_comp, ← Category.assoc ((D (W k)).map _)]
  rfl

end Covers

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
