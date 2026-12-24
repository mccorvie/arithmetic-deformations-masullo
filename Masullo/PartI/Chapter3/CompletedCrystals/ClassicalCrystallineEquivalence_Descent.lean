module

public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalence_Site
public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineSpecialization
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedCrystalBridge
public import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation
import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalence_Descent_Imports

/-! # Evaluation of vector bundles on the integral crystalline site

Complete I.3.4.2, pp. 92, 96. First restrict the GB coefficients to the actual
finite thickenings of the diagonal. Then pass to the limit in finite projective
modules. We retain the comparison with the restrictions at every order.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Limits AlgebraicGeometry Opposite Masullo.ADII Masullo.ADII.Affine
  ClassicalCech Masullo.Complete.UncompletedCrystalline Masullo.ADII.Site.Lifting
open Masullo.ADII.Site (Frame finiteCartesian classicalBundles)
open scoped Simplicial CategoryTheory.Prod
local notation "Sm" => smoothRings.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Idx" => Δ × J
local notation "site(" U ")" => integralSituation (Spec (ObjectProperty.FullSubcategory.obj U))
local notation "CrisLF(" U ")" => ObjectProperty.FullSubcategory (classicalBundles site(U))
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace ClassicalSite

section Restriction
variable (H : GlobalCris.Situation.{0})

/-- The ambient rings on the affine basis of GB Definition 6.1.1. -/
@[expose] def coefficients : (GlobalCris.Object H)ᵒᵖ ⥤ CommRingCat.{0} where
  obj T := CommRingCat.of T.unop.D.B
  map t := CommRingCat.ofHom t.unop.ring

private theorem cart_iff {K : Type*} [Category* K] (A : Kᵒᵖ ⥤ CommRingCat.{0})
    (M : PresheafOfModulesOfCommRing.{0} A) :
    finiteCartesian A M ↔ Masullo.ADIV.FiniteCartesian A M := by
  refine ⟨fun h => ⟨h.2, fun {_ _} f => ?_⟩, fun h => ⟨fun _ _ f => ?_, h.1⟩⟩
  · rw [Masullo.ADIV.chartPullback_eq]
    exact h.1 f
  · rw [← Masullo.ADIV.chartPullback_eq]
    exact h.2 f

private theorem bundle (M : PresheafOfModulesOfCommRing.{0} (coefficients H))
    (h : finiteCartesian (coefficients H) M) :
    ∃ E : (classicalBundles H).FullSubcategory, (GlobalCris.coefficients H).obj E.obj = M := by
  have hc {X Y : GlobalCris.Object H} (f : X ⟶ Y) : GlobalCris.CartesianAt M f := h.1 f.op
  have hr : Presieve.IsSheaf (GlobalCris.zariski H) (coefficients H ⋙ forget CommRingCat) :=
    Presieve.isSheaf_iso (GlobalCris.zariski H)
      (Functor.isoWhiskerLeft (PresheafOfModules.unit (GlobalCris.rings H)).presheaf
        AddCommGrpCat.coyonedaObjIsoForget) ((GlobalCris.structure_crystal H).1.1 _)
  have hs : Presheaf.IsSheaf (GlobalCris.zariski H) M.presheaf := by
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
    rw [isSheaf_iff_isSheaf_of_type]
    exact fun _ S hS => Masullo.ADIV.projective_sheafFor M ((cart_iff _ _).mp h) S (hr S hS)
  obtain ⟨E, he⟩ := GlobalCris.exists_crystal_of_isCrystal (H := H) M
    ⟨⟨hs, fun _ _ f _ => hc f⟩, @hc⟩
  refine ⟨⟨E, ?_⟩, he⟩
  intro T
  rw [he]
  exact h.2 (op T)

/-- Regard a finite locally free GB crystal as a cartesian system of finite
projectives on all the affine PD thickenings. -/
@[expose] def forgetSheaf : (classicalBundles H).FullSubcategory ⥤ Cart (coefficients H) :=
  (finiteCartesian _).lift ((classicalBundles H).ι ⋙ GlobalCris.coefficients H)
    (fun X => ⟨fun _ _ f => (GlobalCris.coefficients_isCrystal X.obj).2 f.unop,
      fun T => X.property T.unop⟩)

/-- The sheaf condition follows from finite projectivity, cartesianity
and descent for the structure rings. -/
theorem forgetSheaf_equivalence : (forgetSheaf H).IsEquivalence := by
  let V := (classicalBundles H).ι ⋙ GlobalCris.coefficients H
  have := GlobalCris.coefficients_full H
  have := GlobalCris.coefficients_faithful H
  refine ⟨⟨fun h => V.map_injective (congrArg (fun k => k.hom) h)⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro X Y f
    obtain ⟨g, hg⟩ := V.map_surjective (show V.obj X ⟶ V.obj Y from f.hom)
    exact ⟨g, ObjectProperty.hom_ext _ hg⟩
  · intro M
    obtain ⟨E, hE⟩ := bundle H M.obj M.property
    exact ⟨E, ⟨ObjectProperty.isoMk _ (eqToIso hE)⟩⟩

end Restriction

variable (U : Sm)

/-- Evaluation of a classical crystal on the identity presentation, for
every simplex and every positive factorial order. -/
@[expose] def evaluate :
    CrisLF(U) ⥤ Cart ((diagram U).op ⋙ coefficients site(U)) :=
  forgetSheaf site(U) ⋙ Site.restrictCrystal (diagram U) (coefficients site(U))

private theorem restrict_equiv :
    (Site.restrictCrystal (diagram U) (coefficients site(U))).IsEquivalence := by
  let O := coefficients site(U)
  have := initial (U := U)
  have h (X Y : Cart O) :=
    Masullo.ADIV.restriction_bijective (diagram U) O (M' := Y.obj) ((cart_iff _ _).mp X.property)
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro X Y f g w
    exact ObjectProperty.hom_ext _ ((h X Y).1 (congrArg (fun k => k.hom) w))
  · intro X Y f
    obtain ⟨g, hg⟩ := (h X Y).2 f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩
  · intro Y
    obtain ⟨M, hM, ⟨e⟩⟩ := Masullo.ADIV.ChartDescent.extend_of_trivial (diagram U) O
      ((cart_iff _ _).mp Y.property) (fun T F _ => trivialize T.unop F)
    exact ⟨⟨M, (cart_iff _ _).mpr hM⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Descent on all the finite
diagonals is effective for the small crystalline site of Spec U. -/
theorem evaluate_equivalence : (evaluate U).IsEquivalence := by
  have := forgetSheaf_equivalence site(U)
  have := restrict_equiv U
  exact inferInstanceAs (forgetSheaf site(U) ⋙
    Site.restrictCrystal (diagram U) (coefficients site(U))).IsEquivalence

/-- The factorial tower on the cosimplicial diagram of thickenings. -/
@[expose] def tower : J ⥤ Δ ⥤ CommRingCat.{0} :=
  (Functor.curry.obj ((opOpEquivalence (Idx)).inverse ⋙ (diagram U).op ⋙
    coefficients site(U))).flip

/-- The comparison just separates the simplex and order variables. -/
@[expose] def towerRings :
    (diagram U).op ⋙ coefficients site(U) ≅ systemRings (tower U) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j f
    let O := (diagram U).op ⋙ coefficients site(U)
    let g := f.unop.unop.1
    let r := f.unop.unop.2
    change O.map f ≫ 𝟙 _ = 𝟙 _ ≫ O.map (g ×ₘ 𝟙 _).op.op ≫ O.map (𝟙 _ ×ₘ r).op.op
    rw [Category.comp_id, Category.id_comp, ← O.map_comp]
    apply congrArg O.map
    apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    exact Prod.ext (Category.comp_id g).symm (Category.id_comp r).symm)

section Limit

private theorem vertical {n m : J} (r : n ⟶ m) (a : Δ) (x : ambient U a) :
    ((tower U).map r).app a (π U a n.unop x) = π U a m.unop x := by
  refine (diagram_map U (𝟙 a ×ₘ r) x).trans ?_
  exact congrArg (π U a m.unop) (ConcreteCategory.congr_hom ((nerveEnvelopes U).map_id a) x)

theorem tower_surj : SurjSteps (tower U) := by
  intro n a x
  obtain ⟨b,rfl⟩ := π_surjective U a n x
  exact ⟨π U a (n+1) b, vertical U (orderStep n) a b⟩

theorem tower_nil : NilKernels (tower U) := by
  intro n a x
  obtain ⟨b,rfl⟩ := π_surjective U a (n+1) x
  intro hx
  have hz : π U a n b = 0 := (vertical U (orderStep n) a b).symm.trans hx
  have hb : b ∈ (ambient U a).ideal := (factorialLevel_one _).le
    ((pdSystem (ambient U a).dividedPowers).anti n.pos (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  exact PDFrame.nil (D := ring U a (n+1)) (bound U a (n+1)) _
    ((π U a (n+1)).isDPMorphism.ideal_comp (Ideal.mem_map_of_mem (π U a (n+1)).toRingHom hb))

/-- The projection of the completed PD nerve to one factorial order. -/
@[expose] def atOrder (n : J) : PDnerve U U ⟶ (tower U).obj n where
  app a := CommRingCat.ofHom (pdProjection (ambient U a) n.unop.val)
  naturality a b f := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x => ?_
    let y : pdCompletion (ambient U a) := x
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (y.val n.unop.val)
    have h : pdProjection (ambient U a) n.unop.val y = π U a n.unop z :=
      (pdProjection_apply _ _ _).trans hz.symm
    change pdProjection (ambient U b) n.unop.val
      (pdCompletionFunctor.map ((nerveEnvelopes U).map f) y) =
        ((tower U).obj n).map f (pdProjection (ambient U a) n.unop.val y)
    erw [h, pdProjection_apply (ambient U b)]
    exact (pdMap_res ((nerveEnvelopes U).map f) y _ z hz.symm).trans
      (diagram_map U (f ×ₘ 𝟙 n) z).symm

private def cone : Cone (tower U) where
  pt := PDnerve U U
  π := {
    app := atOrder U
    naturality := by
      intro n m r
      apply NatTrans.ext
      funext a
      apply CommRingCat.hom_ext
      refine RingHom.ext fun x => ?_
      let y : pdCompletion (ambient U a) := x
      obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (y.val n.unop.val)
      have h := (pdSystem (ambient U a).dividedPowers).compat y
        (show m.unop.val ≤ n.unop.val from leOfHom r.unop)
      rw [← hz, Ideal.Quotient.factor_mk] at h
      exact ((pdProjection_apply _ _ y).trans h.symm).trans
        ((vertical U r a z).symm.trans
          (congrArg (((tower U).map r).app a) (hz.trans (pdProjection_apply _ _ y).symm))) }

/-- The canonical map, with its prescribed projections. -/
def toLimit : PDnerve U U ⟶ limit (tower U) := limit.lift _ (cone U)

theorem toLimit_π (n : J) :
    toLimit U ≫ limit.π (tower U) n = atOrder U n := limit.lift_π (cone U) n

private theorem proj_apply {A B E : Δ ⥤ CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ E)
    (k : A ⟶ E) (w : f ≫ g = k) (a : Δ) (x : A.obj a) :
    g.app a (f.app a x) = k.app a x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app w a) x

private theorem toLimit_apply (a : Δ) (n : ℕ+) (x : pdCompletion (ambient U a)) :
    (limit.π (tower U) (op n)).app a ((toLimit U).app a x) = x.val n.val := by
  have h := proj_apply _ _ _ (toLimit_π U (op n)) a x
  refine h.trans ?_
  exact pdProjection_apply (ambient U a) n.val x

private theorem toLimit_surj (a : Δ) : Function.Surjective ((toLimit U).app a) := by
  intro x
  let F := pdSystem (ambient U a).dividedPowers
  let c := (evaluation Δ CommRingCat).obj a
  let hc := isLimitOfPreserves c (limit.isLimit (tower U))
  choose b hb using fun n => π_surjective U a n ((limit.π (tower U) (op n)).app a x)
  have h (i j : ℕ+) (hij : i ≤ j) : b j - b i ∈ F.level i.val := by
    apply Ideal.Quotient.eq.mp
    let r := (homOfLE hij).op
    refine (vertical U r a (b j)).symm.trans ?_
    exact (congrArg (((tower U).map r).app a) (hb j)).trans
      ((CategoryTheory.congr_fun (NatTrans.congr_app (limit.w (tower U) r) a) x).trans (hb i).symm)
  let k (n : ℕ) : ℕ+ := ⟨n+1, Nat.succ_pos _⟩
  let y : F.limit := ⟨fun n => Ideal.Quotient.mk _ (b (k n)), by
    rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    rw [Masullo.System.step, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    exact F.anti (Nat.le_succ n) (h (k n) (k (n+1)) (Nat.le_succ _))⟩
  refine ⟨y, Concrete.isLimit_ext _ hc _ _ ?_⟩
  intro i
  exact (toLimit_apply U a i.unop y).trans
    ((Ideal.Quotient.eq.mpr (h i.unop (k _) (Nat.le_succ _))).trans (hb i.unop))

theorem toLimit_isIso : IsIso (toLimit U) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun a =>
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, toLimit_surj U a⟩
  intro x y h
  exact pdExt (D := ambient U a) fun n => (toLimit_apply U a n x).symm.trans
    ((congrArg ((limit.π (tower U) (op n)).app a) h).trans (toLimit_apply U a n y))

end Limit

/-- Evaluation at each order followed by separation of the two indices. -/
@[expose] def readTower : CrisLF(U) ≌ Cart (systemRings (tower U)) :=
  let P := (exists_extension (towerRings U).hom).some
  letI := evaluate_equivalence U
  letI := ListDescent.iso_effective (towerRings U) P
  (evaluate U).asEquivalence.trans P.push.asEquivalence

/-- Apply all the quotient maps to the completed PD stratification. -/
@[expose] def reduceTower : Strat (PDnerve U U) ≌ Cart (systemRings (tower U)) :=
  letI := toLimit_isIso U
  letI : (bc (toLimit U)).IsEquivalence := FrameChange.bc_iso (asIso (toLimit U))
  (bc (toLimit U)).asEquivalence.trans
    (ListDescent.reduceTo (tower U) (tower_surj U) (tower_nil U))

end ClassicalSite

open ClassicalSite

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Evaluation on the completed
PD nerve of the identity presentation of a smooth affine. -/
@[expose] def classicalEquiv (U : Sm) : CrisLF(U) ≌ Strat (PDnerve U U) :=
  (readTower U).trans (reduceTower U).symm

/-- The evaluation is characterized by its values on the small crystalline
site at all finite orders, naturally in the crystal. -/
def classicalEquiv_orders (U : Sm) :
    (classicalEquiv U).functor ⋙ (reduceTower U).functor ≅ (readTower U).functor :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (reduceTower U).counitIso ≪≫
    Functor.rightUnitor _

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. The polynomial presentation
is obtained by pulling back this very evaluation along the étale lifts. -/
@[expose] def classicalListEquiv (F : Frame) (V : generatingSets F.R.obj) (hV : HasCoords F V) :
    CrisLF(F.R) ≌ Strat (PDnerve (poly V) F.R) :=
  (classicalEquiv F.R).trans (classicalFrameEquiv F V hV)

end Masullo.Complete.Crystals
