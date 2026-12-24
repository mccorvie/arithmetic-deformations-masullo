module

public import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedCrystalBridge
public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineSpecialization

/-!
# Symmetric monoidal evaluation of completed crystals

Complete I.3.4.2.1, pp. 92–97. We use the pointwise tensor of finite cartesian
modules on both versions of the site. The comparison maps for the completed
nerve are determined at the quotient levels by scalar extension.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Opposite MonoidalCategory ModuleCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.Lifting
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent
open scoped Simplicial TensorProduct

local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
local notation "Δ" => SimplexCategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

section Comparisons

-- Conjugate the unit and tensor constraints by an identification of the
-- underlying functors. Both categories already have their own tensor.
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  {G H : C ⥤ D}

@[instance_reducible] private def identified [inst : G.Braided] (e : G ≅ H) : H.Braided := by
  letI : H.Monoidal := (coreMonoidalTransport e).toMonoidal
  refine { braided := ?_ }
  intro X Y
  have eq (X Y : C) : μ H X Y =
      (e.inv.app X ⊗ₘ e.inv.app Y) ≫ μ G X Y ≫ e.hom.app (X ⊗ Y) := rfl
  rw [eq X Y, eq Y X, ← BraidedCategory.braiding_naturality_assoc,
    ← Functor.LaxBraided.braided_assoc, Category.assoc, Category.assoc, e.hom.naturality]

@[instance_reducible] private def reverseBraided (e : C ≌ D) [b : e.functor.Braided] :
    e.inverse.Braided :=
  letI : e.symm.inverse.Braided := b
  FrameChange.forwardBraided e.symm

private theorem monoidal_of_forward (e : C ≌ D) [b : e.functor.Braided] :
    letI := reverseBraided e
    e.IsMonoidal := by
  let _ : e.symm.inverse.Braided := b
  let _ := FrameChange.forwardBraided e.symm
  have : e.symm.IsMonoidal := FrameChange.monoidal_of_inverse e.symm
  exact Equivalence.isMonoidal_symm e.symm

variable {T : Type*} [Category* T] [MonoidalCategory T] [BraidedCategory T]

@[instance_reducible] private def chainBraided {L : D ⥤ T} (a : G.Braided) (b : L.Braided) :
    (G ⋙ L).Braided := inferInstance

private theorem identified_monoidal [inst : G.Braided] (i : G ≅ H) :
    letI := identified i
    i.inv.IsMonoidal := by
  let _ := identified i
  constructor
  · change (ε G ≫ i.hom.app _) ≫ i.inv.app _ = _
    rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  · intro X Y
    change ((i.inv.app X ⊗ₘ i.inv.app Y) ≫ μ G X Y ≫ i.hom.app _) ≫ i.inv.app _ = _
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

-- The triangle identity ensures that after reduction we get back the
-- original natural comparison, including its tensor and unit squares.
private theorem quotient_monoidal (e : D ≌ T) [a : e.functor.Braided] [b : e.inverse.Braided]
    [c : e.IsMonoidal] {L : C ⥤ T} [L.Braided] (i : G ⋙ e.functor ≅ L) :
    letI := identified (Iso.isoCompInverse (H := e) i).symm
    i.hom.IsMonoidal := by
  let j := Iso.isoCompInverse (H := e) i
  let _ := identified j.symm
  have : j.hom.IsMonoidal := identified_monoidal j.symm
  have w : i.hom = Functor.whiskerRight j.hom e.functor ≫
      (Functor.associator L e.inverse e.functor).hom ≫
        Functor.whiskerLeft L e.counit ≫ L.rightUnitor.hom := by
    ext X
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, j, Iso.isoCompInverse_hom_app,
      Functor.map_comp, Functor.associator_hom_app, Functor.whiskerLeft_app,
      Functor.rightUnitor_hom_app, Category.id_comp, Category.assoc]
    erw [Category.comp_id, e.counit.naturality (i.hom.app X)]
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ i.hom.app X) (e.functor_unitIso_comp _)).trans (Category.id_comp _))).symm
  rw [w]
  infer_instance

end Comparisons

section Fibres

variable {K : Type*} [Category.{0} K] (A : Kᵒᵖ ⥤ CommRingCat.{0})

private def sections (i : Kᵒᵖ) : Cart A ⥤ ModuleCat.{0} (A.obj i) :=
  (finiteCartesian A).ι ⋙ PresheafOfModules.evaluation (A ⋙ forget₂ _ RingCat) i

private instance sectionsBraided (i : Kᵒᵖ) : (sections A i).Braided := by
  letI : (sections A i).Monoidal := Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    μIso_hom_natural_left _ _ := ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
    μIso_hom_natural_right _ _ := ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
    associativity _ _ _ := ModuleCat.MonoidalCategory.tensor_ext₃' fun _ _ _ => rfl
    left_unitality _ := ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
    right_unitality _ := ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl }
  exact { braided := fun _ _ => ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl }

-- A family of constraints glues if its inverses commute with the transition
-- maps. All the coherence identities can then be tested in each fibre.
private def glue {X Y : Cart A} (e : ∀ i, (sections A i).obj Y ≅ (sections A i).obj X)
    (h : ∀ ⦃i j⦄ (g : i ⟶ j) (x : Y.obj.obj i),
      (e j).hom (Y.obj.map g x) = X.obj.map g ((e i).hom x)) : X ≅ Y :=
  Iso.symm ((finiteCartesian A).isoMk (PresheafOfModules.isoMk e
    (fun _ _ g => ModuleCat.hom_ext (LinearMap.ext (h g)))))

@[instance_reducible] private def assemble {C : Type*} [Category* C]
    [MonoidalCategory C] [BraidedCategory C]
    (G : C ⥤ Cart A) [b : ∀ i, (G ⋙ sections A i).Braided]
    (hu : ∀ ⦃i j⦄ (g : i ⟶ j) (x : (G.obj (𝟙_ C)).obj.obj i),
      η (G ⋙ sections A j) ((G.obj (𝟙_ C)).obj.map g x) =
        (A.map g).hom (η (G ⋙ sections A i) x))
    (ht : ∀ (X Y : C) ⦃i j⦄ (g : i ⟶ j) (x : (G.obj (X ⊗ Y)).obj.obj i),
      δ (G ⋙ sections A j) X Y ((G.obj (X ⊗ Y)).obj.map g x) =
        (G.obj X ⊗ G.obj Y).obj.map g (δ (G ⋙ sections A i) X Y x)) : G.Braided := by
  letI : G.Monoidal := Functor.CoreMonoidal.toMonoidal {
    εIso := glue A (fun i => (εIso (G ⋙ sections A i)).symm) hu
    μIso X Y := glue A (fun i => (μIso (G ⋙ sections A i) X Y).symm) (ht X Y)
    μIso_hom_natural_left f X := ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i =>
      μ_natural_left (G ⋙ sections A i) f X)
    μIso_hom_natural_right X f := ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i =>
      μ_natural_right (G ⋙ sections A i) X f)
    associativity X Y Z := ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i =>
      Functor.LaxMonoidal.associativity (G ⋙ sections A i) X Y Z)
    left_unitality X := ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i =>
      Functor.LaxMonoidal.left_unitality (G ⋙ sections A i) X)
    right_unitality X := ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i =>
      Functor.LaxMonoidal.right_unitality (G ⋙ sections A i) X) }
  exact { braided := fun X Y => ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i =>
    Functor.Braided.braided (F := G ⋙ sections A i) X Y) }

private def restriction {L : Type*} [Category.{0} L] (V : L ⥤ K) :
    Cart A ⥤ Cart (V.op ⋙ A) :=
  (finiteCartesian _).lift ((finiteCartesian A).ι ⋙ PresheafOfModulesOfCommRing.pushforward₀ V A)
    (fun X => ⟨fun _ _ g => X.property.1 (V.op.map g), fun i => X.property.2 (V.op.obj i)⟩)

@[instance_reducible] private def restrictBraided {L : Type*} [Category.{0} L] (V : L ⥤ K) :
    (restriction A V).Braided :=
  letI : ∀ i, (restriction A V ⋙ sections (V.op ⋙ A) i).Braided :=
    fun i => sectionsBraided A (V.op.obj i)
  assemble _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)

end Fibres

section Scalar

@[instance_reducible] private def scalarBraided {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (extendScalars.{0} f).Braided where
  braided X Y := by
    have w : (extendScalars f).map (β_ X Y).hom ≫ δ (extendScalars f) Y X =
        δ (extendScalars f) X Y ≫ (β_ ((extendScalars f).obj X) ((extendScalars f).obj Y)).hom := by
      apply ((extendRestrictScalarsAdj f).homEquiv _ _).injective
      exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
    apply (cancel_mono (δ (extendScalars f) Y X)).mp
    rw [Category.assoc, w, μ_δ_assoc, Category.assoc, μ_δ, Category.comp_id]

end Scalar

section Extension

variable {K : Type} [SmallCategory K] {A B : Kᵒᵖ ⥤ CommRingCat.{0}} {f : A ⟶ B}
  (P : Extension f)
local notation "p(" i ")" => CommRingCat.Hom.hom (NatTrans.app f i)
local notation "out(" i ")" => P.push ⋙ sections B i

private def fibreIso (i : Kᵒᵖ) (X : Cart A) :
    (extendScalars p(i)).obj (X.obj.obj i) ≅ (P.push.obj X).obj.obj i :=
  @asIso _ _ _ _ _ (P.baseChange X i)

private theorem fibre_gen (i : Kᵒᵖ) (X : Cart A) (x : X.obj.obj i) :
    (fibreIso P i X).hom (gen p(i) x) = P.unit X i x :=
  congrArg (fun g => g x)
    (((extendRestrictScalarsAdj p(i)).homEquiv _ _).apply_symm_apply (P.unit X i))

private def fibreComparison (i : Kᵒᵖ) :
    sections A i ⋙ extendScalars p(i) ≅ out(i) :=
  NatIso.ofComponents (fibreIso P i) fun {X Y} g => by
    apply ((extendRestrictScalarsAdj p(i)).homEquiv _ _).injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (fibre_gen P i Y (g.hom.app i x)).trans ((P.on_maps g i x).symm.trans
      (congrArg ((P.push.map g).hom.app i) (fibre_gen P i X x).symm))

private instance fibreBraided (i : Kᵒᵖ) : (out(i)).Braided :=
  letI := scalarBraided p(i)
  identified (fibreComparison P i)

private theorem fibre_inv (i : Kᵒᵖ) (X : Cart A) (x : X.obj.obj i) :
    (fibreIso P i X).inv (P.unit X i x) = gen p(i) x := by
  exact (congrArg (fibreIso P i X).inv (fibre_gen P i X x).symm).trans
    (CategoryTheory.congr_fun (fibreIso P i X).hom_inv_id _)

private theorem fibre_unit (i : Kᵒᵖ) (x : A.obj i) :
    η (out(i)) (P.unit (𝟙_ _) i x) = p(i) x :=
  (congrArg (η (sections A i ⋙ extendScalars p(i)))
    (fibre_inv P i (𝟙_ _) x)).trans (mul_one (p(i) x))

private theorem fibre_tensor (i : Kᵒᵖ) (X Y : Cart A) (x : X.obj.obj i) (y : Y.obj.obj i) :
    δ (out(i)) X Y (P.unit (X ⊗ Y) i (x ⊗ₜ[A.obj i] y)) =
      (P.unit X i x : (P.push.obj X).obj.obj i) ⊗ₜ[B.obj i]
        (P.unit Y i y : (P.push.obj Y).obj.obj i) := by
  refine (congrArg (δ (sections A i ⋙ extendScalars p(i)) X Y ≫
    ((fibreIso P i X).hom ⊗ₘ (fibreIso P i Y).hom))
    (fibre_inv P i (X ⊗ Y) (x ⊗ₜ[A.obj i] y))).trans ?_
  exact congrArg₂ (fun a b => a ⊗ₜ[B.obj i] b) (fibre_gen P i X x) (fibre_gen P i Y y)

private theorem checkSquare (X : Cart A) (Z : Cart B)
    (d : ∀ i, (P.push.obj X).obj.obj i ⟶ Z.obj.obj i)
    {i j : Kᵒᵖ} (g : i ⟶ j)
    (h : ∀ x, d j (P.unit X j (X.obj.map g x)) = Z.obj.map g (d i (P.unit X i x))) :
    ∀ x, d j ((P.push.obj X).obj.map g x) = Z.obj.map g (d i x) := by
  refine square_ext ((Move.unit P X).base i) ((base_iff _ _).mpr ((P.push.obj X).property.1 g))
    ((base_iff _ _).mpr (Z.property.1 g)) (d i) (d j) ?_
  exact fun x => (congrArg (d j) (P.natural X g x)).trans (h x)

private theorem unit_square {i j : Kᵒᵖ} (g : i ⟶ j) (x : (P.push.obj (𝟙_ _)).obj.obj i) :
    η (out(j)) ((P.push.obj (𝟙_ _)).obj.map g x) = (B.map g).hom (η (out(i)) x) := by
  refine checkSquare P (𝟙_ _) (𝟙_ _) (fun t => η (out(t))) g (fun y => ?_) x
  exact (fibre_unit P j ((A.map g).hom y)).trans
    ((ConcreteCategory.congr_hom (f.naturality g) y).trans
      (congrArg (B.map g).hom (fibre_unit P i y).symm))

private theorem tensor_square (X Y : Cart A) {i j : Kᵒᵖ} (g : i ⟶ j)
    (x : (P.push.obj (X ⊗ Y)).obj.obj i) :
    δ (out(j)) X Y ((P.push.obj (X ⊗ Y)).obj.map g x) =
      (P.push.obj X ⊗ P.push.obj Y).obj.map g (δ (out(i)) X Y x) := by
  refine checkSquare P (X ⊗ Y) (P.push.obj X ⊗ P.push.obj Y)
    (fun t => δ (out(t)) X Y) g ?_ x
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    erw [map_add, map_add, map_add, map_add, map_add, map_add, ha, hb]
    rfl
  | tmul a b =>
    refine (fibre_tensor P j X Y (X.obj.map g a) (Y.obj.map g b)).trans ?_
    refine Eq.trans ?_ (congrArg ((P.push.obj X ⊗ P.push.obj Y).obj.map g)
      (fibre_tensor P i X Y a b).symm)
    exact congrArg₂ (fun (u : (P.push.obj X).obj.obj j) (v : (P.push.obj Y).obj.obj j) =>
      u ⊗ₜ[B.obj j] v) (P.natural X g a).symm (P.natural Y g b).symm

-- This applies both to projection from the limit and to relabelling the
-- identity chart by the corresponding object of the small model.
@[instance_reducible] private def extensionBraided : P.push.Braided :=
  assemble B P.push (fun _ _ g => unit_square P g) (fun X Y _ _ g => tensor_square P X Y g)

end Extension

section Whole
variable (Y : SmSch)

private def wholeRestriction : SiteBundlesModPowers Y ⥤ HatCrys Y :=
  restriction (siteModRings Y) (wholePowers Y)

private instance wholeRestrictionBraided : (wholeRestriction Y).Braided :=
  restrictBraided (siteModRings Y) (wholePowers Y)

private def wholeIso : wholeRestriction Y ≅ (wholeQuot Y).functor :=
  NatIso.ofComponents (fun X => (finiteCartesian _).isoMk ((wholeQuot_underlying Y).symm.app X))
    (fun {_ _} g => ObjectProperty.hom_ext _ ((wholeQuot_underlying Y).inv.naturality g))

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 96. The tensor and unit
constraints on restriction are the identity on each whole quotient under
the given identification of the underlying presheaves. -/
@[no_expose] instance wholeQuot_braided : (wholeQuot Y).functor.Braided :=
  identified (wholeIso Y)

@[no_expose] instance wholeQuot_inverse_braided : (wholeQuot Y).inverse.Braided :=
  reverseBraided (wholeQuot Y)

instance wholeQuot_isMonoidal : (wholeQuot Y).IsMonoidal :=
  monoidal_of_forward (wholeQuot Y)

private theorem whole_monoidal : (wholeIso Y).inv.IsMonoidal :=
  identified_monoidal (wholeIso Y)

open Masullo.ADII.Site.ChartLabels

/-- The unit section restricts unchanged on every whole chart and at
every positive power. -/
theorem wholeQuot_unit (i : (Index (etaleRings Y) × ℕ+)ᵒᵖ)
    (r : (modRings (etaleRings Y)).obj i) :
    ((wholeQuot_underlying Y).hom.app (𝟙_ _)).app i
      ((ε (wholeQuot Y).functor).hom.app i r) = r := by
  exact CategoryTheory.congr_fun
    (congrArg (sections (modRings (etaleRings Y)) i).map (whole_monoidal Y).unit) r

/-- On sections the tensor constraint restricts each factor separately. -/
theorem wholeQuot_tensor (X Z : SiteBundlesModPowers Y)
    (i : (Index (etaleRings Y) × ℕ+)ᵒᵖ)
    (x : ((wholeQuot Y).functor.obj X).obj.obj i)
    (z : ((wholeQuot Y).functor.obj Z).obj.obj i) :
    ((wholeQuot_underlying Y).hom.app (X ⊗ Z)).app i
      ((μ (wholeQuot Y).functor X Z).hom.app i (x ⊗ₜ[(modRings (etaleRings Y)).obj i] z)) =
        ((wholeQuot_underlying Y).hom.app X).app i x ⊗ₜ[(modRings (etaleRings Y)).obj i]
          ((wholeQuot_underlying Y).hom.app Z).app i z := by
  exact CategoryTheory.congr_fun
    (congrArg (sections (modRings (etaleRings Y)) i).map ((whole_monoidal Y).tensor X Z))
    (x ⊗ₜ[(modRings (etaleRings Y)).obj i] z)

end Whole

section Nerve

-- Read the vertex and both endpoints using the *specified* nerve equivalence.
-- Its choices cancel by the counit. The following squares express the tensor
-- formula before taking the inverse equivalence.
variable {B : Δ ⥤ CommRingCat.{0}}
local notation "E" => nerveEquiv B
local notation "S" => Equivalence.inverse (nerveEquiv B)
local notation "V" => Equivalence.inverse (nerveEquiv B) ⋙ Strat.forget B
local notation "at₁" => sections (onNerve B) (op (op ⦋1⦌))
local notation "p(" i ")" => SimplexCategory.const ⦋0⦌ ⦋1⦌ i

private def vertexComparison (B : Δ ⥤ CommRingCat.{0}) :
    (nerveEquiv B).inverse ⋙ Strat.forget B ≅ sections (onNerve B) (op (op ⦋0⦌)) :=
  NatIso.ofComponents (fun X => nerveVertex ((nerveEquiv B).inverse.obj X) ≪≫
    (sections (onNerve B) (op (op ⦋0⦌))).mapIso ((nerveEquiv B).counitIso.app X))
    fun {X Y} g => by
      let ev := sections (onNerve B) (op (op ⦋0⦌))
      have h := congrArg ev.map ((nerveEquiv B).counitIso.hom.naturality g)
      rw [ev.map_comp, ev.map_comp] at h
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (nerveVertex_natural ((nerveEquiv B).inverse.map g))).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)))

private def endpoint (X : Cart (onNerve B)) (i : Fin 2) :
    pull B i ((S).obj X).M ≅ fiber B X ⦋1⦌ :=
  nerveAt ((S).obj X) i ≪≫ (at₁).mapIso ((E).counitIso.app X)

private theorem endpoint_gen (X : Cart (onNerve B)) (i : Fin 2) (x : ((S).obj X).M) :
    (endpoint X i).hom (gen (B.map p(i)).hom x) =
      X.obj.map p(i).op.op ((vertexComparison B).hom.app X x) :=
  (congrArg (((E).counitIso.hom.app X).hom.app (op (op ⦋1⦌)))
    (nerveAt_gen ((S).obj X) i x)).trans
      (PresheafOfModules.naturality_apply ((E).counitIso.hom.app X).hom p(i).op.op _)

private theorem endpoint_edge (X : Cart (onNerve B)) :
    ((S).obj X).σ.ε.hom ≫ (endpoint X 0).hom = (endpoint X 1).hom := by
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ((at₁).mapIso ((E).counitIso.app X)).hom) (nerveAt_edge ((S).obj X)))

private instance vertexBraided (B : Δ ⥤ CommRingCat.{0}) :
    ((nerveEquiv B).inverse ⋙ Strat.forget B).Braided :=
  identified (vertexComparison B).symm (inst := sectionsBraided _ _)

private theorem vertex_tensor (X Y : Cart (onNerve B)) (x : ((S).obj X).M) (y : ((S).obj Y).M) :
    (vertexComparison B).hom.app (X ⊗ Y) (μ (V) X Y (x ⊗ₜ[B.obj ⦋0⦌] y)) =
      (vertexComparison B).hom.app X x ⊗ₜ[B.obj ⦋0⦌] (vertexComparison B).hom.app Y y :=
  CategoryTheory.congr_fun ((vertexComparison B).inv_hom_id_app (X ⊗ Y))
    ((vertexComparison B).hom.app X x ⊗ₜ[B.obj ⦋0⦌] (vertexComparison B).hom.app Y y)

private theorem endpoint_tensor (X Y : Cart (onNerve B)) (i : Fin 2) :
    pullMap (B := B) i (μ (V) X Y) ≫ (endpoint (X ⊗ Y) i).hom =
      (pullTensor B ((S).obj X).M ((S).obj Y).M i).hom ≫
        ((endpoint X i).hom ⊗ₘ (endpoint Y i).hom) := by
  apply ((extendRestrictScalarsAdj (B.map p(i)).hom).homEquiv _ _).injective
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  refine (endpoint_gen (X ⊗ Y) i (μ (V) X Y (x ⊗ₜ[B.obj ⦋0⦌] y))).trans ?_
  refine (congrArg ((X ⊗ Y).obj.map p(i).op.op) (vertex_tensor X Y x y)).trans ?_
  exact congrArg₂ (fun (a : fiber B X ⦋1⦌) (b : fiber B Y ⦋1⦌) =>
      a ⊗ₜ[B.obj ⦋1⦌] b)
    (endpoint_gen X i x).symm (endpoint_gen Y i y).symm

private theorem endpoint_unit (i : Fin 2) :
    pullMap (B := B) i (ε (V)) ≫ (endpoint (𝟙_ _) i).hom = (pullUnit B i).hom := by
  apply ((extendRestrictScalarsAdj (B.map p(i)).hom).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine (endpoint_gen (𝟙_ _) i (ε (V) x)).trans ?_
  exact (congrArg (B.map p(i)).hom
    (CategoryTheory.congr_fun ((vertexComparison B).inv_hom_id_app (𝟙_ _)) x)).trans
    (mul_one _).symm

private def nerveTensor (X Y : Cart (onNerve B)) :
    (S).obj X ⊗ (S).obj Y ≅ (S).obj (X ⊗ Y) :=
  Strat.isoMk (μIso (V) X Y) (by
    apply (cancel_mono (endpoint (X ⊗ Y) 0).hom).mp
    rw [Category.assoc, Category.assoc]
    change pullMap (B := B) 1 (μ (V) X Y) ≫ ((S).obj (X ⊗ Y)).σ.ε.hom ≫ _ =
      ((pullTensor B ((S).obj X).M ((S).obj Y).M (1 : Fin 2)).hom ≫
        (((S).obj X).σ.ε.hom ⊗ₘ ((S).obj Y).σ.ε.hom) ≫
          (pullTensor B ((S).obj X).M ((S).obj Y).M (0 : Fin 2)).inv) ≫
        pullMap (B := B) 0 (μ (V) X Y) ≫ _
    erw [endpoint_edge, endpoint_tensor, endpoint_tensor,
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom,
      endpoint_edge, endpoint_edge]
    rfl)

private def nerveUnit (B : Δ ⥤ CommRingCat.{0}) :
    𝟙_ (Strat B) ≅ (nerveEquiv B).inverse.obj (𝟙_ _) :=
  Strat.isoMk (εIso ((nerveEquiv B).inverse ⋙ Strat.forget B)) (by
    apply (cancel_mono (endpoint (B := B) (𝟙_ _) 0).hom).mp
    simp only [Category.assoc, endpoint_edge, εIso_hom]
    erw [endpoint_unit, endpoint_unit]
    symm
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id (pullUnit B (0 : Fin 2)))).trans (Category.comp_id _)))

private instance nerveInverseBraided (B : Δ ⥤ CommRingCat.{0}) :
    (nerveEquiv B).inverse.Braided := by
  let W := (nerveEquiv B).inverse ⋙ Strat.forget B
  letI : (nerveEquiv B).inverse.Monoidal := Functor.CoreMonoidal.toMonoidal {
    εIso := nerveUnit B
    μIso := nerveTensor
    μIso_hom_natural_left f X := Strat.Hom.ext (μ_natural_left W f X)
    μIso_hom_natural_right X f := Strat.Hom.ext (μ_natural_right W X f)
    associativity X Y Z := Strat.Hom.ext (Functor.LaxMonoidal.associativity W X Y Z)
    left_unitality X := Strat.Hom.ext (Functor.LaxMonoidal.left_unitality W X)
    right_unitality X := Strat.Hom.ext (Functor.LaxMonoidal.right_unitality W X) }
  exact { braided := fun X Y => Strat.Hom.ext (Functor.Braided.braided (F := W) X Y) }

end Nerve

section Reduction
open Limits

variable (B : ℕ+ᵒᵖ ⥤ Δ ⥤ CommRingCat.{0})

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. On the tower, take the
pointwise tensor after applying the projections to every simplex. -/
@[no_expose] instance reduceTo_braided (hs : SurjSteps B) (hn : NilKernels B) :
    (reduceTo B hs hn).functor.Braided :=
  let P := (exists_extension (piMap B)).some
  chainBraided (G := (nerveEquiv (limit B)).functor) (L := diagonal B ⋙ P.push)
    (FrameChange.forwardBraided (nerveEquiv (limit B)))
    (chainBraided (G := diagonal B) (L := P.push)
      (restrictBraided (onNerve (limit B)) (ListDescent.proj Δ)) (extensionBraided P))

@[no_expose] instance reduceTo_inverse_braided (hs : SurjSteps B) (hn : NilKernels B) :
    (reduceTo B hs hn).inverse.Braided :=
  reverseBraided (reduceTo B hs hn)

instance reduceTo_isMonoidal (hs : SurjSteps B) (hn : NilKernels B) :
    (reduceTo B hs hn).IsMonoidal :=
  monoidal_of_forward (reduceTo B hs hn)

end Reduction

section Evaluation
open Masullo.ADII.Site.ChartLabels
variable (U : Sm) (V : generatingSets U.obj)
local notation "R" => etaleRings (smoothSpec.obj (op U))
local notation "redV" => reduceTo (diagonalTower U V)
  (diagonalTower_surj U V) (diagonalTower_nil U V)

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. The quotient side of
`evalList_quotients`, including the change of representative on the site. -/
@[expose] def quotientRead : HatCrys (smoothSpec.obj (op U)) ⥤
    Cart (systemRings (diagonalTower U V)) :=
  equalOrders (R) ⋙ atRow (levels (R)) (identityLabel U V) ⋙ (identityExtension U V).push

@[no_expose] instance quotientRead_braided : (quotientRead U V).Braided :=
  letI : (equalOrders (R)).Braided := restrictBraided (modRings (R)) (indices (R)).leftOp
  letI : (atRow (levels (R)) (identityLabel U V)).Braided :=
    restrictBraided ((opOpEquivalence _).functor ⋙ levels (R))
      (CategoryTheory.Prod.sectR (identityLabel U V) (Δ × ℕ+ᵒᵖ)).op
  letI := extensionBraided (identityExtension U V)
  inferInstanceAs (equalOrders (R) ⋙ atRow (levels (R)) (identityLabel U V) ⋙
    (identityExtension U V).push).Braided

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. Recover the constraints
from the quotient systems by the inverse to simultaneous reduction. -/
@[no_expose] instance evalList_braided : (evalList U V).Braided :=
  identified (G := quotientRead U V ⋙ (redV).inverse)
    (Iso.isoCompInverse (H := redV) (evalList_quotients U V)).symm

/-- The composite with the limit projection, with its middle category
written as the list stratifications. -/
@[no_expose] instance evalListQuotientBraided : (evalList U V ⋙ (redV).functor).Braided :=
  chainBraided (G := evalList U V) (L := (redV).functor)
    (evalList_braided U V) (reduceTo_braided _ _ _)

/-- The specified simultaneous quotient comparison preserves both
constraints, in particular at every simplex and every positive order. -/
theorem evalList_quotients_monoidal :
    NatTrans.IsMonoidal (F₂ := quotientRead U V) (evalList_quotients U V).hom :=
  let e : Strat (forgetAlg (DV U V)) ≌ Cart (systemRings (diagonalTower U V)) := redV
  letI : e.functor.Braided := reduceTo_braided _ _ _
  letI : e.inverse.Braided := reduceTo_inverse_braided _ _ _
  letI : e.IsMonoidal := reduceTo_isMonoidal _ _ _
  quotient_monoidal e (G := evalList U V) (L := quotientRead U V) (evalList_quotients U V)

end Evaluation

section Framed
open FrameChange Masullo.ADII.Site.Frame.TaylorEquivalence
variable (F : Frame)
local notation "Y" => smoothSpec.obj (op F.R)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. Evaluate first, then
descend the list stratification to the framed diagonal and differentiate. -/
@[expose] def hatCrysFramedOn (V : generatingSets F.R.obj) (hV : HasCoords F V) :
    HatCrys (Y) ≌ F.Connection :=
  letI := evalList_isEquivalence F.R V
  (evalList F.R V).asEquivalence.trans (framedListEquiv F V hV)

instance hatCrysFramedOn_braided (V : generatingSets F.R.obj) (hV : HasCoords F V) :
    (hatCrysFramedOn F V hV).functor.Braided :=
  inferInstanceAs (evalList F.R V ⋙ (framedListEquiv F V hV).functor).Braided

@[no_expose] instance hatCrysFramedOn_inverse_braided (V : generatingSets F.R.obj)
    (hV : HasCoords F V) : (hatCrysFramedOn F V hV).inverse.Braided :=
  reverseBraided (hatCrysFramedOn F V hV)

instance hatCrysFramedOn_isMonoidal (V : generatingSets F.R.obj) (hV : HasCoords F V) :
    (hatCrysFramedOn F V hV).IsMonoidal :=
  monoidal_of_forward (hatCrysFramedOn F V hV)

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. The two specified change of
list maps identify the evaluations on nested lists. -/
def hatCrysFramedOn_enlarge {V W : generatingSets F.R.obj} (h : V ≤ W)
    (hV : HasCoords F V) (hW : HasCoords F W) :
    (hatCrysFramedOn F V hV).functor ≅ (hatCrysFramedOn F W hW).functor :=
  Functor.isoWhiskerLeft (evalList F.R V) (framedListEquiv_enlarge F h hV hW).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (evalList_bc F.R h) (framedListEquiv F W hW).functor

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Compare arbitrary coordinate
lists by the two extensions to their union. -/
def hatCrysFramedOn_compare {V W : generatingSets F.R.obj} (hV : HasCoords F V)
    (hW : HasCoords F W) :
    (hatCrysFramedOn F V hV).functor ≅ (hatCrysFramedOn F W hW).functor := by
  classical
  let T : generatingSets F.R.obj := ⟨V.val ∪ W.val,
    top_unique (V.property.symm.trans_le (Algebra.adjoin_mono Finset.subset_union_left))⟩
  have l : V ≤ T := Finset.subset_union_left
  have r : W ≤ T := Finset.subset_union_right
  have hT : HasCoords F T := fun i => l (hV i)
  exact hatCrysFramedOn_enlarge F l hV hT ≪≫ (hatCrysFramedOn_enlarge F r hW hT).symm

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. Adjoin the coordinates
to a generating list, retaining the specified inclusion. -/
def adjoinFrameCoords (V : generatingSets F.R.obj) :
    {W : generatingSets F.R.obj // V ≤ W ∧ HasCoords F W} := by
  classical
  let x := fun i => F.coord (MvPolynomial.X i)
  refine ⟨⟨V.val ∪ Finset.univ.image x,
    top_unique (V.property.symm.trans_le (Algebra.adjoin_mono Finset.subset_union_left))⟩, ?_⟩
  exact ⟨Finset.subset_union_left, fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem x (Finset.mem_univ i))⟩

/-- Choose a finite generating set and adjoin every coordinate. -/
def framedGenerators : {V : generatingSets F.R.obj // HasCoords F V} :=
  let W := adjoinFrameCoords F (Classical.choice (generatingSets_filtered F.R).nonempty)
  ⟨W.val, W.property.2⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The framed equivalence
for the systems of compatible whole-chart modules. -/
@[expose] def hatCrysFramedEquiv : HatCrys (Y) ≌ F.Connection :=
  hatCrysFramedOn F (framedGenerators F).val (framedGenerators F).property

instance hatCrysFramedEquiv_braided : (hatCrysFramedEquiv F).functor.Braided :=
  hatCrysFramedOn_braided F _ _

instance hatCrysFramedEquiv_inverse_braided : (hatCrysFramedEquiv F).inverse.Braided :=
  hatCrysFramedOn_inverse_braided F _ _

instance hatCrysFramedEquiv_isMonoidal : (hatCrysFramedEquiv F).IsMonoidal :=
  hatCrysFramedOn_isMonoidal F _ _

/-- Compute the same functor with any generating list containing the coordinates. -/
def hatCrysFramedEquiv_on (V : generatingSets F.R.obj) (hV : HasCoords F V) :
    (hatCrysFramedEquiv F).functor ≅ evalList F.R V ⋙ (framedListEquiv F V hV).functor :=
  hatCrysFramedOn_compare F (framedGenerators F).property hV

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Evaluation can start on
any list, even one missing some of the frame coordinates. -/
def hatCrysFramedEquiv_from (V : generatingSets F.R.obj) :
    let W := adjoinFrameCoords F V
    (hatCrysFramedEquiv F).functor ≅ evalList F.R V ⋙
      bc (u (enlargeMap F.R W.property.1)) ⋙ (framedListEquiv F W.val W.property.2).functor :=
  let W := adjoinFrameCoords F V
  hatCrysFramedEquiv_on F W.val W.property.2 ≪≫
    Functor.isoWhiskerRight (evalList_bc F.R W.property.1).symm _ ≪≫ Functor.associator _ _ _

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 96. The comparison starting
on all affine étale objects of the quotient site. -/
@[expose] def siteBundlesFramedEquiv : SiteBundlesModPowers (Y) ≌ F.Connection :=
  (wholeQuot (Y)).trans (hatCrysFramedEquiv F)

instance siteBundlesFramedEquiv_braided : (siteBundlesFramedEquiv F).functor.Braided :=
  inferInstanceAs ((wholeQuot (Y)).functor ⋙ (hatCrysFramedEquiv F).functor).Braided

instance siteBundlesFramedEquiv_inverse_braided : (siteBundlesFramedEquiv F).inverse.Braided :=
  inferInstanceAs ((hatCrysFramedEquiv F).inverse ⋙ (wholeQuot (Y)).inverse).Braided

instance siteBundlesFramedEquiv_isMonoidal : (siteBundlesFramedEquiv F).IsMonoidal :=
  Equivalence.isMonoidal_trans (wholeQuot (Y)) (hatCrysFramedEquiv F)

/-- The comparison for any coordinate list on the full site. -/
def siteBundlesFramedEquiv_on (V : generatingSets F.R.obj) (hV : HasCoords F V) :
    (siteBundlesFramedEquiv F).functor ≅
      (wholeQuot (Y)).functor ⋙ evalList F.R V ⋙ (framedListEquiv F V hV).functor :=
  Functor.isoWhiskerLeft _ (hatCrysFramedEquiv_on F V hV)

end Framed

section Constraints
open FrameChange Masullo.ADII.Site.Frame.TaylorEquivalence
variable (F : Frame)
local notation "Crys" => HatCrys (smoothSpec.obj (op F.R))
local notation "H" => Equivalence.functor (hatCrysFramedEquiv F)
local notation "A" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 97. The specified tensor
comparison has the Taylor tensor connection as its source. -/
@[expose] def framedCrystalTensor (X Y : Crys) :
    tensorConnection ((H).obj X) ((H).obj Y) ≅ (H).obj (X ⊗ Y) :=
  μIso (H) X Y

/-- The unit comparison starts at the scalar Jackson connection. -/
@[expose] def framedCrystalUnit : scalarConnection F ≅ (H).obj (𝟙_ _) := εIso (H)

/-- Paper: Complete (I.3.4.1.5), p. 92. The product operator transported
by the tensor constraint includes the mixed term. -/
theorem framedCrystalTensor_D (X Y : Crys) (i : Fin F.dim)
    (v : ((H).obj X).M) (w : ((H).obj Y).M) :
    let t := (framedCrystalTensor F X Y).hom.linear
    let d := ((H).obj X).D i
    let e := ((H).obj Y).D i
    ((H).obj (X ⊗ Y)).D i (t (v ⊗ₜ[A] w)) =
      t (d v ⊗ₜ[A] w + v ⊗ₜ[A] e w + (PowerSeries.X * F.x i) • (d v ⊗ₜ[A] e w)) :=
  ((framedCrystalTensor F X Y).hom.horizontal i (v ⊗ₜ[A] w)).symm.trans
    (congrArg (framedCrystalTensor F X Y).hom.linear
      ((tensorConnection_D _ _ _ _).trans (tensorD_tmul _ _ v w i)))

/-- The braiding and tensor constraints use exactly the structure with
dilation on simple tensors specified by `framedTensor`. -/
theorem framedCrystal_braided :
    letI := (framedTensor F).monoidal
    letI := (framedTensor F).symmetric
    Nonempty (H).Braided ∧ Nonempty (siteBundlesFramedEquiv F).functor.Braided :=
  ⟨⟨hatCrysFramedEquiv_braided F⟩, ⟨siteBundlesFramedEquiv_braided F⟩⟩

end Constraints

section Taylor
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Frame.TaylorEquivalence FrameChange
open scoped NewtonTensor
variable {F : Frame} (M : F.Connection)
local notation "A" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "c" => coord F (Connection.M M)

private theorem coord_first (i : Fin F.dim)
    (z : (F.completedDiagonal.obj ⦋1⦌) ⊗[A] M.M) :
    (jacksonCoefficient F i).withModule (stratify M).M (asPull c 1 z) =
      c (coeff₀ z (lastSucc (a := 0) i 0 0)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    erw [map_add, map_add, hx, hy, coeff_add, map_add]
    rfl
  | tmul b x =>
    have h : (fun _ : Fin 1 => lastSucc (a := 0) i 0 0) = lastSucc (a := 0) i 0 :=
      funext fun j => congrArg (lastSucc (a := 0) i 0) (Subsingleton.elim 0 j)
    erw [asPull_tmul, pt_eq, EdgeCoefficient.withModule_pure, jacksonCoefficient_taylor,
      coeff_tmul, h, map_smulₛₗ]
    rfl

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The vertex coordinates for
the inverse Taylor functor identify the first coefficient with Dᵢ. -/
@[expose] def framedTaylorData : FramedTaylorData M ((taylorEquiv F).inverse.obj M) where
  vertex := (c).toAddEquiv
  scalar a x := map_smulₛₗ c a x
  first i x := by
    rw [edgeOperator_apply]
    have he := coord_edge M x
    rw [pt_eq] at he
    refine Eq.symm ((congrArg ((jacksonCoefficient F i).withModule (stratify M).M) he).trans
      ((coord_first M i (E M x)).trans ?_))
    rw [← coeff_diff i _ 0, E_diff]
    exact congrArg c (E_eval M (M.D i x))

end Taylor

section Coefficients
variable {B : Δ ⥤ CommRingCat.{0}} (c : EdgeCoefficient B)
local notation "p₀" => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
local notation "p₁" => SimplexCategory.const ⦋0⦌ ⦋1⦌ 1

private theorem read_map {M N : ModuleCat.{0} (B.obj ⦋0⦌)} (g : M ⟶ N)
    (z : pull B (0 : Fin 2) M) :
    g (c.withModule M z) = c.withModule N (pullMap (B := B) (0 : Fin 2) g z) := by
  let p := (B.map p₀).hom
  let := p.toAlgebra
  change TensorProduct (B.obj ⦋0⦌) (B.obj ⦋1⦌) M at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    erw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul t x =>
    have h : t • gen p x = (t ⊗ₜ[B.obj ⦋0⦌] x : TensorProduct (B.obj ⦋0⦌) (B.obj ⦋1⦌) M) := by
      rw [gen, extendRestrictScalarsAdj_unit_app_apply]
      exact (TensorProduct.smul_tmul' t (1 : B.obj ⦋1⦌) x).trans (by rw [smul_eq_mul, mul_one])
    erw [← h, EdgeCoefficient.withModule_pure, map_smul, map_smul, pullMap,
      Step.map_gen, EdgeCoefficient.withModule_pure]

private theorem read_natural {X Y : Strat B} (g : X ⟶ Y) (x : X.M) :
    g.hom (edgeOperator c X x) = edgeOperator c Y (g.hom x) := by
  rw [edgeOperator_apply, edgeOperator_apply, read_map]
  have h := CategoryTheory.congr_fun g.comm (gen (B.map p₁).hom x)
  exact congrArg (c.withModule Y.M) (h.symm.trans
    (congrArg Y.σ.ε.hom (Step.map_gen (B.map p₁).hom g.hom x)))

end Coefficients

section Special
open ClassicalCech Masullo.ADII.Site.Frame.TaylorEquivalence
variable (F : Frame)
local notation "Crys" => HatCrys (smoothSpec.obj (op F.R))
local notation "H" => Equivalence.functor (hatCrysFramedEquiv F)
local notation "T" => Equivalence.inverse (taylorEquiv F) ⋙ redFrame F
local notation "Q" => Frame.Reduction.reduce (reduce F)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 96. Specialize the evaluated
list to its PD nerve and descend along the classical change of presentation. -/
@[expose] def framedCrystalPD : Crys ⥤ Strat (PDnerve F.R F.R) :=
  let V := framedGenerators F
  evalList F.R V.val ⋙ redList F.R V.val ⋙ (classicalFrameEquiv F V.val V.property).inverse

/-- The specialization square with values in classical stratifications.
The map on the list side is reduction of the original evaluation. -/
def framedCrystalPD_iso : framedCrystalPD F ≅ (H) ⋙ (T) :=
  let V := framedGenerators F
  Functor.isoWhiskerLeft (evalList F.R V.val) (framedListEquiv_special_frame F V.val V.property)

/-- The same square computed on any list containing the chosen frame. -/
def framedCrystalPD_on (V : generatingSets F.R.obj) (hV : HasCoords F V) :
    framedCrystalPD F ≅ evalList F.R V ⋙ redList F.R V ⋙ (classicalFrameEquiv F V hV).inverse :=
  framedCrystalPD_iso F ≪≫ Functor.isoWhiskerRight (hatCrysFramedEquiv_on F V hV) (T) ≪≫
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (evalList F.R V) (framedListEquiv_special_frame F V hV).symm

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Identify the ordinary
connection module with the vertex of the specialized crystal. -/
def framedCrystalSpecial (X : Crys) :
    ((Q).obj ((H).obj X)).M ≃+ ((framedCrystalPD F).obj X).M :=
  (framedTaylorData ((H).obj X)).special.trans
    ((Strat.forget _).mapIso ((framedCrystalPD_iso F).symm.app X)).toLinearEquiv.toAddEquiv

theorem framedCrystal_special_gen (X : Crys) (x : ((H).obj X).M) :
    framedCrystalSpecial F X ((reduce F).quotient ((H).obj X) x) =
      ((framedCrystalPD_iso F).inv.app X).hom
        (gen ((frameProjection F).app ⦋0⦌).hom (FrameChange.coord F ((H).obj X).M x)) :=
  congrArg ((framedCrystalPD_iso F).inv.app X).hom
    ((framedTaylorData ((H).obj X)).special_gen x)

theorem framedCrystal_special_smul (X : Crys) (r : F.R.obj) (x : ((Q).obj ((H).obj X)).M) :
    framedCrystalSpecial F X (r • x) = pdVertex F r • framedCrystalSpecial F X x :=
  (congrArg ((framedCrystalPD_iso F).inv.app X).hom
    ((framedTaylorData ((H).obj X)).special_smul r x)).trans
    (map_smul ((framedCrystalPD_iso F).inv.app X).hom.hom _ _)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 94, 96. The operators
of the ordinary reduction of framed evaluation are the first coefficients
of the classical edge on the PD nerve of the identity presentation. -/
theorem framedCrystal_special (X : Crys) (i : Fin F.dim) (x : ((Q).obj ((H).obj X)).M) :
    framedCrystalSpecial F X (((Q).obj ((H).obj X)).nabla i x) =
      edgeOperator (pdCoefficient F i) ((framedCrystalPD F).obj X)
        (framedCrystalSpecial F X x) :=
  (congrArg ((framedCrystalPD_iso F).inv.app X).hom
    ((framedTaylorData ((H).obj X)).special_nabla i x)).trans
    (read_natural (pdCoefficient F i) ((framedCrystalPD_iso F).inv.app X) _)

/-- The classical identification commutes with every morphism of crystals. -/
theorem framedCrystal_special_natural {X Y : Crys} (g : X ⟶ Y) (x : ((Q).obj ((H).obj X)).M) :
    framedCrystalSpecial F Y (((Q).map ((H).map g)).linear x) =
      ((framedCrystalPD F).map g).hom (framedCrystalSpecial F X x) := by
  let d := framedTaylorData ((H).obj X)
  let e := framedTaylorData ((H).obj Y)
  have h := d.special_natural e ((H).map g) ((taylorEquiv F).inverse.map ((H).map g))
    (fun v => (FrameChange.coord_natural ((H).map g) v).symm) x
  exact (congrArg ((framedCrystalPD_iso F).inv.app Y).hom h).trans
    (CategoryTheory.congr_fun (congrArg Strat.Hom.hom
      ((framedCrystalPD_iso F).inv.naturality g)) (d.special x))

end Special
end Masullo.Complete.Crystals
