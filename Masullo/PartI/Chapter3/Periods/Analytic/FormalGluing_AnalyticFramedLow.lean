module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedDescent

/-!
# Low degrees of the comparison on a framed Kummer tower

Paper: Complete Theorem I.3.5.3.2, p. 103, Sch1 §§3, 9. For finite constant coefficients
the degree-zero comparison at a level is restriction of sections to the finite model.
This works on disconnected charts. Passing to the limit preserves this bijectivity
and the injectivity of the degree-one comparison.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedDescent
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison
open Masullo.Complete.BettiLattices.ProperBeta KummerCircle
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))
local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))

section Sections

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (J : GrothendieckTopology C) (L : GrothendieckTopology B)
  (G : C ⥤ B) [G.IsContinuous J L] [G.IsCocontinuous J L] (A : Ab₁)

private theorem component_bijective (z : C) :
    Function.Bijective (((constantRestrict J L G).hom.app A).hom.app (op z)) :=
  ConcreteCategory.bijective_of_isIso
    ((((sheafToPresheaf J Ab₁).mapIso ((constantRestrict J L G).app A)).app (op z)).hom)

/-- Transport the restriction of sections through the identification of constant sheaves. -/
private theorem sections_of_forget {z w : C} (f : z ⟶ w)
    (h : Function.Bijective (res ((constantSheaf L Ab₁).obj A) (G.map f))) :
    Function.Bijective (res ((constantSheaf J Ab₁).obj A) f) := by
  let e := (constantRestrict J L G).hom.app A
  have eq : e.hom.app (op z) ∘ res ((constantSheaf J Ab₁).obj A) f =
      res ((constantSheaf L Ab₁).obj A) (G.map f) ∘ e.hom.app (op w) :=
    funext fun x ↦ (res_app e f x).symm
  refine (Function.Bijective.of_comp_iff' (component_bijective J L G A z) _).mp ?_
  exact eq.symm ▸ h.comp (component_bijective J L G A w)

/-- Evaluation at the terminal objects identifies degree-zero restriction with restriction
of sections along the arrow from the image of the first terminal object to the second. -/
private theorem restrict_zero {z : C} {w : B} (hz : IsTerminal z) (hw : IsTerminal w)
    (f : G.obj z ⟶ w) (h : Function.Bijective (res ((constantSheaf L Ab₁).obj A) f)) :
    Function.Bijective (restrictH.{2} J L G 0 A) := by
  let P := (constantSheaf L Ab₁).obj A
  let Q := (constantSheaf J Ab₁).obj A
  let e := (constantRestrict J L G).app A
  let g := fun q : (constantSheaf L Ab₁).obj ℤ₁ ⟶ P ↦
    ((constantRestrict J L G).hom.app ℤ₁ ≫ (siteRestrict J L G).map q) ≫ e.inv
  have hg : Function.Bijective g := by
    refine (Function.Bijective.of_comp_iff' (valueAt_bijective hz Q) g).mp ?_
    refine (Function.Bijective.of_comp_iff' (component_bijective J L G A z) _).mp ?_
    have eq : e.hom.hom.app (op z) ∘ ((fun q ↦ valueAt q z) ∘ g) =
        res P f ∘ (fun q ↦ valueAt q w) := by
      funext q
      refine (valueAt_comp (g q) e.hom z).symm.trans ?_
      have eg : g q ≫ e.hom = (constantRestrict J L G).hom.app ℤ₁ ≫ (siteRestrict J L G).map q :=
        (e.eq_comp_inv).mp rfl
      rw [eg]
      refine (valueAt_def _ _).trans (Eq.trans ?_ (res_valueAt q f).symm)
      refine Eq.trans ?_ (valueAt_def q _).symm
      exact congrArg (q.hom.app (op (G.obj z))) (ConcreteCategory.congr_hom
        (constantRestrict_section J L G ℤ₁ z) (ULift.up 1))
    exact eq.symm ▸ h.comp (valueAt_bijective hw P)
  refine (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective.{2} ((constantSheaf L Ab₁).obj ℤ₁) P)).mp ?_
  have eq : restrictH.{2} J L G 0 A ∘ Ext.mk₀ = Ext.mk₀ ∘ g :=
    funext fun q ↦ along_mk₀ (siteRestrict J L G) _ _ q
  rw [eq]
  exact (Ext.mk₀_bijective _ _).comp hg

end Sections

section Level

attribute [local instance] specSlice_continuous specSlice_cocontinuous adicSlice_continuous
  adicSlice_cocontinuous

private theorem level_zero (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R]
    {S : Type} [CommRing S] [Algebra D.R S] [Algebra.Etale D.R S] (M : FiniteModel D S)
    {p : ℕ} (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A] :
    Function.Bijective (levelMap D M hp 0 A) := by
  let J := AnalyticEtale.topology D.space
  let L := affinoidSite D hp
  let Z := algebraObject D S
  let f : (adicSlice D M).obj (Over.mk (𝟙 M.etaleSpace)) ⟶ Over.mk (𝟙 Z) :=
    Over.homMk (modelMap D M) (by
      refine (Category.comp_id (modelMap D M)).trans ?_
      exact ((congrArg (· ≫ modelMap D M)
        ((Bridge.inFirst (functionSpace D) (AlgebraicGeometry.Scheme.Etale.forget
          (AlgebraicGeometry.Spec (CommRingCat.of D.R)))).map_id M.etaleSpace)).trans
        (Category.id_comp _)).symm)
  refine (Function.Bijective.of_comp_iff _ (specSlice_bijective D S hp 0 A)).mp ?_
  have eq : levelMap D M hp 0 A ∘ _ =
      restrictH.{2} (J.over M.etaleSpace) (L.over Z) (adicSlice D M) 0 A :=
    funext fun x ↦ levelMap_restrict D M hp 0 A x
  rw [eq]
  exact restrict_zero _ _ _ A Over.mkIdTerminal Over.mkIdTerminal f
    (sections_of_forget (L.over Z) L (Over.forget Z) A f (M.sections_bijective A hp))

end Level

section Tower

variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R] {K : AlgebraTower D}
  (T : SpaceTower K) {p : ℕ}

/-- A class killed in the limit has zero analytic image at a later stage. Injectivity
there kills its algebraic representative as well. -/
private theorem injective_of_levels (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ)
    (C : Cocone K.ring) (a : (affineEtale r n).obj C.pt ⟶ T.limitCohomology r n)
    (hc : IsColimit ((affineEtale r n).mapCocone C))
    (ha : ∀ (m : ℕ) (x : (affineEtale r n).obj (K.ring.obj m)),
      a ((affineEtale r n).map (C.ι.app m) x) = T.levelToPro hp m n (Zm r) x)
    (hi : ∀ m, Function.Injective (levelMap D (K.model m) hp n (Zm r))) :
    Function.Injective a := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{2}) :=
    preservesFilteredColimitsOfSize_shrink.{0, 2, 0, 2} _
  refine (injective_iff_map_eq_zero a.hom).mpr fun x hx ↦ ?_
  obtain ⟨m, y, rfl⟩ := Concrete.isColimit_exists_rep (K.ring ⋙ affineEtale r n) hc x
  obtain ⟨k, h, e⟩ := T.stage_eq_zero m n (Zm r) (levelMap D (K.model m) hp n (Zm r) y)
    ((ha m y).symm.trans hx)
  have hy : (affineEtale r n).map (K.ring.map (homOfLE h)) y = 0 :=
    (K.affineEtale_transition r n h y).trans (hi k
      ((levelMap_naturality D (K.model m) (K.model k) (K.levelHom h) (T.spaceMap h) hp
        (K.levelHom_etale h) (T.spaceMap_functions h) n (Zm r) y).trans
        (e.trans (map_zero _).symm)))
  have hw := ConcreteCategory.congr_hom (((affineEtale r n).mapCocone C).w (homOfLE h)) y
  exact hw.symm.trans ((congrArg ((affineEtale r n).map (C.ι.app k)) hy).trans
    (map_zero ((affineEtale r n).map (C.ι.app k)).hom))

/-- Lift a representative at a stage using the chart isomorphism and level surjectivity. -/
private theorem surjective_of_levels (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ)
    (C : Cocone K.ring) (a : (affineEtale r n).obj C.pt ⟶ T.limitCohomology r n)
    (ha : ∀ (m : ℕ) (x : (affineEtale r n).obj (K.ring.obj m)),
      a ((affineEtale r n).map (C.ι.app m) x) = T.levelToPro hp m n (Zm r) x)
    (hs : ∀ m, Function.Surjective (levelMap D (K.model m) hp n (Zm r))) :
    Function.Surjective a := by
  intro y
  obtain ⟨m, z, rfl⟩ := stageToPro_surjective (test_noetherian D) T.space T.transition
    T.space_affinoid n (Zm r) y
  let J := AnalyticEtale.topology D.space
  obtain ⟨x, hx⟩ := hs m (restrictOver.{2} J (T.chart m).inv n (Zm r) z)
  refine ⟨_, (ha m x).trans ?_⟩
  refine congrArg (stageToPro (test_noetherian D) T.space T.transition m n (Zm r)) ?_
  refine (congrArg (restrictOver.{2} J (T.chart m).hom n (Zm r)) hx).trans ?_
  rw [restrictOver_comp, Iso.hom_inv_id, restrictOver_id]

end Tower

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. On the limit of a framed Kummer tower the
comparison for finite cyclic coefficients is an isomorphism in degree zero. -/
theorem frameAlpha_zero_isIso (r : ℕ) [NeZero r] : IsIso (frameAlpha c F r 0) := by
  have : Finite (Zm r) := inferInstanceAs (Finite (ULift (ZMod r)))
  have h (m : ℕ) := level_zero (fibreTest c E) ((frameAlgebras c F).model m)
    (fibreTest_uniformizer c E) (Zm r)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨injective_of_levels (frameSpaces c F) (fibreTest_uniformizer c E) r 0 (frameCocone c F)
      (frameAlpha c F r 0) (frameEtaleColimit c F r 0).some (frameAlpha_level c F r 0) (fun m ↦ (h m).1),
     surjective_of_levels (frameSpaces c F) (fibreTest_uniformizer c E) r 0 (frameCocone c F)
      (frameAlpha c F r 0) (frameAlpha_level c F r 0) (fun m ↦ (h m).2)⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. On the limit of a framed Kummer tower the
comparison for finite cyclic coefficients is injective in degree one. -/
theorem frameAlpha_one_mono (r : ℕ) [NeZero r] : Mono (frameAlpha c F r 1) := by
  have : Finite (Zm r) := inferInstanceAs (Finite (ULift (ZMod r)))
  exact (AddCommGrpCat.mono_iff_injective _).mpr
    (injective_of_levels (frameSpaces c F) (fibreTest_uniformizer c E) r 1 (frameCocone c F)
      (frameAlpha c F r 1) (frameEtaleColimit c F r 1).some (frameAlpha_level c F r 1)
      (fun m ↦ levelMap_one_injective (fibreTest c E) ((frameAlgebras c F).model m)
        (fibreTest_uniformizer c E) (Zm r)))

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedDescent
