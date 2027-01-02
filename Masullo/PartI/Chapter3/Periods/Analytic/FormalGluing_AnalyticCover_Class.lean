module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCover_Space
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_TorsorDescent_Tower

/-!
# Restriction of classes of a level to the explicit pro-étale cover

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `K` be a tower of finite étale
domains over the ring of an affinoid with limit `U∞`, let `B` be a finite étale algebra over the
level `Bₘ`, and let `coverMap K m B` be the projection from the explicit cover to `U∞`.

* `cover_levelToPro`: for a class `x` on `Spec Bₘ`, the restriction to the explicit cover of its
  image on `U∞` is the pullback, along the projection to the étale space of `B`, of the comparison
  map of `B` applied to the restriction of `x` to `Spec B`.
* `cover_levelToPro_eq_zero`: if `x` vanishes on `Spec B`, its image on `U∞` vanishes on the
  explicit cover.
* `torsor_class_trivial`: the class of the étale torsor of a finite étale torsor algebra `B`
  vanishes on `Spec B`.

These are statements about the given cover. They do not use that classes vanish locally.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open Stacks.EtaleCohomology Stacks.Cohomology.Torsors
open KummerCircle TorsorDescent
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Levels
variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R] (K : RingTower D) {p : ℕ}
  (m : ℕ) (B : Type) [CommRing B] [Algebra (K.level m) B] [Module.Finite (K.level m) B]
  [Algebra.Etale (K.level m) B]

local notation "An" => AnalyticEtale.topology D.space
local notation "Pro" => ProEtale.analyticTopology D.space (test_noetherian D)
local notation "νD" => ν_X D.space (test_noetherian D)

/-- The spectrum of `B` is étale over that of `Bₘ`. -/
theorem base_spec_etale : Etale (sp (baseMap K m B).toRingHom) :=
  AlgebraicGeometry.HasRingHomProperty.Spec_iff.mpr
    (RingHom.etale_algebraMap.mpr (inferInstanceAs (Algebra.Etale (K.level m) B)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **Restriction to the explicit
cover.** Let `x` be a class on `Spec Bₘ`. The restriction to the explicit cover of the image of `x`
on the limit `U∞` is the image of the restriction of `x` to `Spec B`: the comparison map of the
étale space of `B`, followed by the pullback along the projection of the cover to that space. -/
theorem cover_levelToPro (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf (Spec (CommRingCat.of (K.level m))).smallEtaleTopology
      Ab₁).obj A) n) :
    letI := AnalyticEtale.finiteLimits (test_noetherian D)
    restrictOver.{2} Pro (coverMap K m B) n A (K.levelToPro hp m n A x) =
      pullOver An Pro νD (coverToBase K m B) n A
        (levelMap D (spaceModel D (BaseRing K m B)) hp n A
          ((IntegralEtale.finiteEtaleMap (sp (baseMap K m B).toRingHom) n).app A x)) := by
  let := AnalyticEtale.finiteLimits (test_noetherian D)
  have h₁ : restrictOver.{2} Pro (coverMap K m B) n A (K.levelToPro hp m n A x) =
      pullOver An Pro νD (coverMap K m B ≫ stageLeg K m) n A (levelMap D (K.model m) hp n A x) :=
    restrictOver_comp Pro (coverMap K m B) (stageLeg K m) n A _
  have h₂ := levelMap_naturality D (K.model m) (spaceModel D (BaseRing K m B)) (baseMap K m B)
    (baseCover K m B) hp (base_spec_etale K m B) (algebraArrow_functions D (baseMap K m B)) n A x
  refine h₁.trans (Eq.trans ?_ (congrArg (pullOver An Pro νD (coverToBase K m B) n A) h₂.symm))
  exact (pullOver_restrictOver A n (baseCover K m B) (coverToBase K m B)
    (coverMap K m B ≫ stageLeg K m) (cover_isPullback K m B).w.symm _).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. If a class on `Spec Bₘ` vanishes on
`Spec B`, its image on the limit `U∞` vanishes on the explicit cover given by `B`. -/
theorem cover_levelToPro_eq_zero (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf (Spec (CommRingCat.of (K.level m))).smallEtaleTopology
      Ab₁).obj A) n)
    (hx : (IntegralEtale.finiteEtaleMap (sp (algebraMap (K.level m) B)) n).app A x = 0) :
    restrictOver.{2} Pro (coverMap K m B) n A (K.levelToPro hp m n A x) = 0 := by
  let := AnalyticEtale.finiteLimits (test_noetherian D)
  refine (cover_levelToPro K m B hp n A x).trans ?_
  refine (congrArg (fun y ↦ pullOver An Pro νD (coverToBase K m B) n A
    (levelMap D (spaceModel D (BaseRing K m B)) hp n A y)) hx).trans ?_
  exact (congrArg _ (map_zero _)).trans (map_zero _)

end Levels

section Torsors
variable {X Y : Scheme.{0}} {M : AddCommGrpCat.{1}}

/-- A torsor with a section over the final object has class zero. -/
theorem class_eq_zero_of_section (T : EtaleTorsor X M)
    (s : T.val.presheaf.obj (op (etaleSiteTerminal X))) :
    torsorIsoClassesEquivH1.{2} _ (isoClass T) = 0 := by
  let t (U : (X.Etale)ᵒᵖ) := ((etaleSiteTerminalIsTerminal X).from U.unop).op
  have h : Nonempty (GlobalSections T.val.presheaf) :=
    ⟨termIso.hom ≫ familyToNat T.val.presheaf (fun U ↦ T.val.presheaf.map (t U) s) fun {U V} f ↦ by
      refine (ConcreteCategory.congr_hom (T.val.presheaf.map_comp (t U) f) s).symm.trans ?_
      exact congrArg (fun g ↦ T.val.presheaf.map g s)
        (Quiver.Hom.unop_inj ((etaleSiteTerminalIsTerminal X).hom_ext _ _))⟩
  exact (congrArg _ ((torsor_class_eq_trivial_iff _ T).2 h).symm).trans
    (torsorIsoClassesEquivH1_trivial _)

/-- A factorization of `f` through an étale scheme over the target gives a section of the base
change of that scheme. -/
private def factorSection {f : X ⟶ Y} {U : Y.Etale} (g : X ⟶ U.left) (h : g ≫ U.hom = f) :
    etaleSiteTerminal X ⟶ (smallEtaleBaseChange f).obj U :=
  MorphismProperty.Over.homMk (pullback.lift g (𝟙 X) (h.trans (Category.id_comp f).symm))
    (pullback.lift_snd _ _ _) trivial

/-- If `T'` is the pullback of `T` along `f`, and `T` has a section over an étale scheme through
which `f` factors, the class of `T` vanishes after pullback along `f`. -/
theorem class_eq_zero_of_factor {f : X ⟶ Y} {T : EtaleTorsor Y M} {T' : EtaleTorsor X M}
    (α : Pullback f T T') {U : Y.Etale} (s : T.val.presheaf.obj (op U)) (g : X ⟶ U.left)
    (h : g ≫ U.hom = f) :
    (IntegralEtale.finiteEtaleMap f 1).app M (torsorIsoClassesEquivH1.{2} _ (isoClass T)) = 0 :=
  α.class_eq.trans (class_eq_zero_of_section T'
    (T'.val.presheaf.map (factorSection g h).op (α.map.app (op U) s)))

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The class of the étale torsor
of a finite étale torsor algebra `B` over `A` vanishes after pullback to `Spec B`. -/
theorem torsor_class_trivial {G : Type} [AddCommGroup G] [Finite G] {A : CommRingCat.{0}}
    (B : TorsorAlgebra G A) :
    (IntegralEtale.finiteEtaleMap (sp (algebraMap A B.carrier)) 1).app (coefficients G)
      (torsorIsoClassesEquivH1.{2} _ (isoClass B.etaleTorsor)) = 0 := by
  let f : A ⟶ CommRingCat.of B.carrier := CommRingCat.ofHom (algebraMap A B.carrier)
  let α := B.pullback f
  obtain ⟨-, -, ⟨s⟩⟩ := B.exists_trivialization
  have h : 𝟙 (Spec (CommRingCat.of B.carrier)) ≫ (specEtale A B.carrier).hom = Spec.map f :=
    Category.id_comp _
  exact class_eq_zero_of_factor α s (𝟙 _) h

end Torsors
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
