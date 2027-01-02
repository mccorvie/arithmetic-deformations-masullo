module

public import Masullo.Foundations.PrismaticSite.TestSections
public import Masullo.Foundations.PrismaticSite.SectionDiagram
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineBridge
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Prismatic
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.MainTheorem
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure

import Masullo.PartII.Chapter3.Comparisons.Prismatic.TestCategoryBridge_Imports

/-!
# Identification of the flat-site test category with `PrismTest` (A1a)

Complete, §II.3.7.1, eq (II.3.7.1.3), p. 201 (TeX 16598–16607); Theorem II.3.7.1.2, pp. 202–204
(TeX 16697–16762, marked points eq (II.3.7.1.7) at TeX 16745–16754); Theorem II.3.7.1.4, p. 205
(setup); BS Definition 4.1 & Remark 4.3, pp. 36–37.

Identifies the opposite pointed test category `(Site P₀ Y)ᵒᵖ` of `adamsOver p N' f'` over
`P₀ = completedBP p N'` with the fixed-space subcategory `FixedSpaceTest f' N' p` of
`PrismTest f' N' p` at `wholeSpace X`, preserving algebras, `δ`-structures, and points via
the explicit pullback projection `testPointToResidue`; proves the counit contraction
`toPrismTest_evaluateStrings_isIso`; and pins the resulting comparison `formerSections_iso`
against `SectionDiagram.roosToDelta`, `prismaticUnit`, and `prismaticProjection`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted

attribute [local instance] HasDerivedCategory.standard

universe u

section FixedSpace

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  (f' : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N' : Normalization G) (p : Nat.Primes)
  [Fact p.val.Prime]

/-- Paper: Complete §II.3.7.1, eq (II.3.7.1.3), p. 201 (TeX 16598–16607); Theorem II.3.7.1.2,
pp. 202–204 (TeX 16697–16762); Theorem II.3.7.1.4, p. 205 (setup).
The subcategory of `PrismTest f' N' p` with space fixed to `wholeSpace X` and identity
scheme morphisms on `space`. -/
structure FixedSpaceTest (f' : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (N' : Normalization G) (p : Nat.Primes) [Fact p.val.Prime] : Type (u + 1) where
  ring : CommAlgCat.{u} (CompletedBase G p)
  delta : DeltaRing p.val ring
  prism : @Prism p.val _ ring _ delta
  bounded : prism.IsBounded
  ideal_eq : prism.ideal = cartierIdeal G p ring
  base_delta (b : CompletedBase G p) : delta.delta (algebraMap (CompletedBase G p) ring b) =
    algebraMap (CompletedBase G p) ring ((completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N'.bounded p)).delta (completedBaseEquiv G p b)))
  point (n : ℕ) : Spec (CommRingCat.of (ring ⧸ residueIdeal p ring n)) ⟶ X
  overBase (n : ℕ) : point n ≫ f' =
    Spec.map (CommRingCat.ofHom (residueScalars p ring n))
  point_compatible (n : ℕ) : Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.factor (residueIdeal_succ_le p ring n))) ≫ point (n + 1) = point n

namespace FixedSpaceTest

/-- Morphism of fixed-space prismatic tests: a `δ`-ring map over `B` preserving all finite stages
of the point into `X`. -/
@[ext] structure Hom {f' : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
    {N' : Normalization G} {p : Nat.Primes} [Fact p.val.Prime]
    (S T : FixedSpaceTest f' N' p) : Type u where
  ring : S.ring ⟶ T.ring
  delta (s : S.ring) : ring.hom (S.delta.delta s) = T.delta.delta (ring.hom s)
  point (n : ℕ) : T.point n =
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ ring.hom.toRingHom
      (residueIdeal_le_comap p ring n))) ≫ S.point n

instance instCategoryFixedSpaceTest : Category.{u} (FixedSpaceTest f' N' p) where
  Hom := Hom
  id S := ⟨𝟙 _, fun _ => rfl, fun n => by
    rw [PrismTest.quotientMap_id, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]⟩
  comp g h := ⟨g.ring ≫ h.ring,
    fun s => (congrArg h.ring.hom (g.delta s)).trans (h.delta _), fun n => by
      rw [PrismTest.quotientMap_comp, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
        ← g.point n, h.point n]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204 (TeX 16697–16762); Theorem II.3.7.1.4,
p. 205 (setup). Inclusion of fixed-space tests into `PrismTest f' N' p` at `wholeSpace X`. -/
@[expose] def toPrismTest : FixedSpaceTest f' N' p ⥤ PrismTest f' N' p where
  obj S :=
    ⟨(wholeSpace X).unop, S.ring, S.delta, S.prism, S.bounded, S.ideal_eq, S.base_delta,
      S.point, fun n => by
        change S.point n ≫ 𝟙 X ≫ f' = _
        rw [Category.id_comp]
        exact S.overBase n,
      S.point_compatible⟩
  map g :=
    ⟨𝟙 _, g.ring, g.delta, fun n => (Category.comp_id _).trans (g.point n)⟩
  map_id _ := PrismTest.Hom.ext rfl rfl
  map_comp _ _ := PrismTest.Hom.ext (Category.id_comp _).symm rfl

/-- Underlying `B`-algebra of a fixed-space test. -/
@[expose] def rings : FixedSpaceTest f' N' p ⥤ CommAlgCat.{u} (CompletedBase G p) :=
  toPrismTest f' N' p ⋙ PrismTest.rings f' N' p

end FixedSpaceTest

/-- Paper: Complete §II.3.7.1, eq (II.3.7.1.3), p. 201 (TeX 16598–16607); Theorem II.3.7.1.2,
eq (II.3.7.1.7), p. 202 (TeX 16745–16754); BS Definition 4.1, p. 36.
Compatible finite-stage maps from `Spf(T / J_T)` to `X` over `completedResidue G p`,
matching the point data of `PrismTest` for a bounded prism `T : Under (completedBP p N')`. -/
@[ext] structure ResiduePoint (f' : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (N' : Normalization G) (p : Nat.Primes) [Fact p.val.Prime]
    (T : Under (completedBP p N')) : Type u where
  app (n : ℕ) : testLevel T.right n ⟶ X
  overBase (n : ℕ) : app n ≫ f' =
    testMap T.hom n ≫ testProjection (completedBP p N') n ≫
      baseMap (completedBP p N') n ≫ Spec.map (CommRingCat.ofHom (completedResidue G p))
  naturality (n : ℕ) : testStep T.right n ≫ app (n + 1) = app n

/-- Paper: Complete §II.3.7.1, eq (II.3.7.1.3), p. 201 (TeX 16598–16607); BS Definition 4.1, p. 36.
Explicit projection from a pointed test of `adamsOver p N' f'` to its `ResiduePoint` into `X`,
given at precision `n` by composing with the two pullback projections. -/
@[expose] def testPointToResidue (T : Under (completedBP p N'))
    (x : testPoint (completedBP p N') (adamsOver p N' f') T) : ResiduePoint f' N' p T where
  app n := x.app n ≫ pullback.fst _ _ ≫ pullback.fst _ _
  overBase n :=
    let g := pullback.snd f' (Spec.map (CommRingCat.ofHom (completedResidue G p)))
    let b := baseMap (completedBP p N') n
    let r := Spec.map (CommRingCat.ofHom (completedResidue G p))
    have h1 : pullback.fst f' r ≫ f' = g ≫ r := pullback.condition
    have h2 : pullback.fst g b ≫ g = pullback.snd g b ≫ b := pullback.condition
    have h3 : x.app n ≫ pullback.snd g b =
        testMap T.hom n ≫ testProjection (completedBP p N') n := x.over n
    (Category.assoc _ _ _).trans <|
      (congrArg (x.app n ≫ ·)
        ((Category.assoc _ _ _).trans <|
          (congrArg (pullback.fst g b ≫ ·) h1).trans <|
            (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ r) h2).trans (Category.assoc _ _ _))).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ b ≫ r) h3).trans (Category.assoc _ _ _)
  naturality n :=
    let g := pullback.snd f' (Spec.map (CommRingCat.ofHom (completedResidue G p)))
    let b := baseMap (completedBP p N') n
    let r := Spec.map (CommRingCat.ofHom (completedResidue G p))
    have hstep : (adamsOver p N' f').step n ≫ pullback.fst g (baseMap (completedBP p N') (n + 1)) =
        pullback.fst g b := pullback.lift_fst _ _ _
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ pullback.fst g (baseMap (completedBP p N') (n + 1)) ≫ pullback.fst f' r)
        (x.naturality n)).trans <|
      (Category.assoc _ _ _).trans <|
        congrArg (x.app n ≫ ·)
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst f' r) hstep))

section

private theorem testBase_step {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} (t : P ⟶ Q) (n : ℕ) :
    testStep Q n ≫ testMap t (n + 1) ≫ testProjection P (n + 1) =
      (testMap t n ≫ testProjection P n) ≫ baseStep P n := by
  rw [← Category.assoc, testMap_step, Category.assoc, testProjection_step, Category.assoc]

end

/-- Paper: Complete §II.3.7.1, eq (II.3.7.1.3), p. 201 (TeX 16598–16607); Theorem II.3.7.1.2,
eq (II.3.7.1.7), p. 202 (TeX 16745–16754); BS Definition 4.1, p. 36.
The explicit pullback projection `testPointToResidue` is bijective for every bounded prism
`T : Under (completedBP p N')`. -/
theorem testPointToResidue_bijective (T : Under (completedBP p N')) :
    Function.Bijective (testPointToResidue f' N' p T) := by
  let P := completedBP p N'
  let r := Spec.map (CommRingCat.ofHom (completedResidue G p))
  let g := pullback.snd f' r
  let b := baseMap P
  let q (n : ℕ) := testMap T.hom n ≫ testProjection P n
  have ext₂ {W : Scheme.{u}} {n : ℕ} {x y : W ⟶ pullback g (b n)}
      (hx : x ≫ pullback.fst g (b n) ≫ pullback.fst f' r =
        y ≫ pullback.fst g (b n) ≫ pullback.fst f' r)
      (hy : x ≫ pullback.snd g (b n) = y ≫ pullback.snd g (b n)) : x = y := by
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) hy
    · erw [Category.assoc, Category.assoc, hx]
    · change (_ ≫ _) ≫ g = (_ ≫ _) ≫ g
      erw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, hy,
        Category.assoc]
  constructor
  · intro x y h
    exact testPoint.ext (funext fun n => ext₂ (n := n)
      (congrArg (fun z => ResiduePoint.app z n) h) ((x.over n).trans (y.over n).symm))
  · intro z
    let a (n : ℕ) : testLevel T.right n ⟶ pullback f' r :=
      pullback.lift (z.app n) (q n ≫ b n) <|
        (z.overBase n).trans ((Category.assoc (testMap T.hom n) (testProjection P n)
          (b n ≫ r)).symm.trans (Category.assoc (q n) (b n) r).symm)
    let c (n : ℕ) : testLevel T.right n ⟶ pullback g (b n) :=
      pullback.lift (a n) (q n) (pullback.lift_snd _ _ _)
    have hc (n : ℕ) : c n ≫ pullback.snd g (b n) = q n := pullback.lift_snd _ _ _
    have ha (n : ℕ) : c n ≫ pullback.fst g (b n) ≫ pullback.fst f' r = z.app n := by
      erw [← Category.assoc, show c n ≫ pullback.fst g (b n) = a n from pullback.lift_fst _ _ _]
      exact pullback.lift_fst _ _ _
    refine ⟨⟨c, hc, fun n => ?_⟩, ResiduePoint.ext (funext ha)⟩
    let s := (adamsOver p N' f').step n
    have h₁ : s ≫ pullback.fst g (b (n + 1)) = pullback.fst g (b n) :=
      pullback.lift_fst _ _ _
    have h₂ : s ≫ pullback.snd g (b (n + 1)) = pullback.snd g (b n) ≫ baseStep P n :=
      pullback.lift_snd _ _ _
    refine ext₂ (n := n + 1) ?_ ?_
    · erw [Category.assoc, ha, z.naturality, Category.assoc, ← Category.assoc s, h₁, ha]
    · erw [Category.assoc, hc, Category.assoc, h₂, ← Category.assoc (c n), hc]
      exact testBase_step T.hom n

section Levels

local notation "P₀" => completedBP p N'
local notation "alg" => underAlgebras (completedBP p N')
local notation "R(" T ")" => Functor.obj (underAlgebras (completedBP p N')) T
local notation "L(" T ", " n ")" =>
  Spec (CommRingCat.of ((↑(R(T))) ⧸ residueIdeal p (R(T)) n))

-- Rigidity identifies the Cartier ideals. Keep the resulting change of
-- quotient explicit, since one definition takes the power before the span.
private theorem testIdeal_eq (T : Under P₀) (n : ℕ) :
    testIdeal T.right n = residueIdeal p (R(T)) n :=
  congrArg₂ (· ⊔ ·) T.hom.hom.map_ideal_eq.symm (Ideal.span_singleton_pow _ _)

private def factorSpec {S : Type u} [CommRing S] {I J : Ideal S} (h : I = J) :
    Spec (CommRingCat.of (S ⧸ J)) ⟶ Spec (CommRingCat.of (S ⧸ I)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h.le))

private def levelMap (T : Under P₀) (n : ℕ) : L(T, n) ⟶ testLevel T.right n :=
  factorSpec (S := T.right.obj.carrier) (testIdeal_eq N' p T n)

private theorem factor_isIso {S : Type u} [CommRing S] {I J : Ideal S} (h : I = J) :
    IsIso (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h.le))) := by
  subst J
  have he : Ideal.Quotient.factor (le_refl I) = RingHom.id _ :=
    Ideal.Quotient.ringHom_ext rfl
  rw [he, CommRingCat.ofHom_id, Spec.map_id]
  infer_instance

private instance levelMap_isIso (T : Under P₀) (n : ℕ) : IsIso (levelMap N' p T n) :=
  factor_isIso (testIdeal_eq N' p T n)

private theorem spec_square {A₁ B₁ C₁ D₁ : Type u}
    [CommRing A₁] [CommRing B₁] [CommRing C₁] [CommRing D₁]
    {I : Ideal A₁} {f : A₁ ⧸ I →+* B₁} {g : B₁ →+* D₁}
    {f' : A₁ ⧸ I →+* C₁} {g' : C₁ →+* D₁}
    (h : ∀ a, g (f (Ideal.Quotient.mk I a)) = g' (f' (Ideal.Quotient.mk I a))) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom g') ≫ Spec.map (CommRingCat.ofHom f') := by
  have hh : g.comp f = g'.comp f' := Ideal.Quotient.ringHom_ext (RingHom.ext h)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hh]

private theorem levelMap_step (T : Under P₀) (n : ℕ) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (residueIdeal_succ_le p (R(T)) n))) ≫
        levelMap N' p T (n + 1) = levelMap N' p T n ≫ testStep T.right n := by
  unfold levelMap factorSpec testStep
  exact spec_square (I := testIdeal T.right (n + 1))
    (C₁ := T.right.obj.carrier ⧸ testIdeal T.right n) fun _ => rfl

private theorem levelMap_naturality {T U : Under P₀} (g : T ⟶ U) (n : ℕ) :
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ ((alg).map g).hom.toRingHom
        (residueIdeal_le_comap p ((alg).map g) n))) ≫ levelMap N' p T n =
      levelMap N' p U n ≫ testMap g.right n := by
  unfold levelMap factorSpec testMap
  exact spec_square (I := testIdeal T.right n)
    (C₁ := U.right.obj.carrier ⧸ testIdeal U.right n) fun _ => rfl

-- Check the structure map on representatives of B/J before precomposing
-- with the Adams residue map from A₀.
private theorem spec_base {A₀ B₀ C₀ D₀ E₀ F₀ : Type u}
    [CommRing A₀] [CommRing B₀] [CommRing C₀] [CommRing D₀] [CommRing E₀] [CommRing F₀]
    {I : Ideal B₀} (a : A₀ →+* B₀ ⧸ I)
    {b : B₀ ⧸ I →+* C₀} {c : C₀ →+* D₀} {d : D₀ →+* E₀} {e : E₀ →+* F₀}
    {f : B₀ ⧸ I →+* F₀}
    (h : ∀ x, e (d (c (b (Ideal.Quotient.mk I x)))) = f (Ideal.Quotient.mk I x)) :
    Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom d) ≫
        Spec.map (CommRingCat.ofHom c) ≫ Spec.map (CommRingCat.ofHom b) ≫
          Spec.map (CommRingCat.ofHom a) =
      Spec.map (CommRingCat.ofHom (f.comp a)) := by
  have hh : ((e.comp d).comp c).comp b = f := Ideal.Quotient.ringHom_ext (RingHom.ext h)
  rw [← hh, CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_comp, Spec.map_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc, Category.assoc, Category.assoc]

private theorem levelMap_base (T : Under P₀) (n : ℕ) :
    levelMap N' p T n ≫ testMap T.hom n ≫ testProjection P₀ n ≫
        baseMap P₀ n ≫ Spec.map (CommRingCat.ofHom (completedResidue G p)) =
      Spec.map (CommRingCat.ofHom (residueScalars p (R(T)) n)) := by
  unfold levelMap factorSpec testMap Masullo.Foundations.PrismaticSite.testProjection
    baseMap residueScalars
  exact spec_base (E₀ := T.right.obj.carrier ⧸ testIdeal T.right n)
    (F₀ := (↑(R(T))) ⧸ residueIdeal p (R(T)) n) (completedResidue G p) fun _ => rfl

local notation "Y₀" => adamsOver p N' f'
local notation "El" => Functor.Elements (points P₀ Y₀)

private def asFixed (T : Under P₀) (z : ResiduePoint f' N' p T) : FixedSpaceTest f' N' p where
  ring := R(T)
  delta := T.right.obj.deltaRing
  prism := T.right.obj.prism
  bounded := T.right.property
  ideal_eq := T.hom.hom.map_ideal_eq.symm
  base_delta b := (T.hom.hom.map_delta b).symm.trans
    (congrArg T.hom.hom.toRingHom ((completedBase_delta N' p).choose_spec b))
  point n := levelMap N' p T n ≫ z.app n
  overBase n := (Category.assoc _ _ _).trans <|
    (congrArg (levelMap N' p T n ≫ ·) (z.overBase n)).trans (levelMap_base N' p T n)
  point_compatible n := (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ z.app (n + 1)) (levelMap_step N' p T n)).trans <|
      (Category.assoc _ _ _).trans (congrArg (levelMap N' p T n ≫ ·) (z.naturality n))

private theorem residue_natural {T U : Under P₀} (g : T ⟶ U)
    (x : testPoint P₀ Y₀ T) (n : ℕ) :
    (testPointToResidue f' N' p U ((points P₀ Y₀).map g x)).app n =
      testMap g.right n ≫ (testPointToResidue f' N' p T x).app n :=
  Category.assoc (testMap g.right n) (x.app n) _

private def pointedToFixed : El ⥤ FixedSpaceTest f' N' p where
  obj x := asFixed f' N' p x.obj (testPointToResidue f' N' p x.obj x.val)
  map {x y} g :=
    ⟨(alg).map g.hom, g.hom.right.hom.map_delta, fun n => by
      let z := testPointToResidue f' N' p x.obj x.val
      have h := (congrArg (fun a => (testPointToResidue f' N' p y.obj a).app n)
        g.map_val.symm).trans (residue_natural f' N' p g.hom x.val n)
      exact (congrArg (levelMap N' p y.obj n ≫ ·) h).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ z.app n) (levelMap_naturality N' p g.hom n).symm).trans
          (Category.assoc _ _ _)⟩
  map_id x := FixedSpaceTest.Hom.ext ((alg).map_id x.obj)
  map_comp g h := FixedSpaceTest.Hom.ext ((alg).map_comp g.hom h.hom)

private def liftAlgebra {T U : Under P₀} (g : (R(T)) ⟶ (R(U)))
    (hd : ∀ s, g.hom (T.right.obj.deltaRing.delta s) =
      U.right.obj.deltaRing.delta (g.hom s)) : T ⟶ U := by
  have hw : g.hom.toRingHom.comp T.hom.hom.toRingHom = U.hom.hom.toRingHom :=
    RingHom.ext (fun b => g.hom.commutes b)
  have hi : T.right.obj.prism.ideal.map g.hom.toRingHom ≤ U.right.obj.prism.ideal := by
    erw [← T.hom.hom.map_ideal_eq, Ideal.map_map, hw, U.hom.hom.map_ideal_eq]
    exact le_rfl
  let k : T.right ⟶ U.right := ObjectProperty.homMk
    (show Prism.Hom T.right.obj.prism U.right.obj.prism from ⟨g.hom.toRingHom, ⟨hd⟩, hi⟩)
  exact Under.homMk k (ObjectProperty.hom_ext _ (Prism.Hom.ext
    ((Prism.Hom.comp_toRingHom k.hom T.hom.hom).trans hw)))

private theorem point_of_compatible {x y : El} (g : x.obj ⟶ y.obj)
    (h : ∀ n, ((pointedToFixed f' N' p).obj y).point n =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ ((alg).map g).hom.toRingHom
        (residueIdeal_le_comap p ((alg).map g) n))) ≫
          ((pointedToFixed f' N' p).obj x).point n) :
    (points P₀ Y₀).map g x.val = y.val := by
  apply (testPointToResidue_bijective f' N' p y.obj).1
  refine ResiduePoint.ext (funext fun n => ?_)
  apply (cancel_epi (levelMap N' p y.obj n)).mp
  let z := testPointToResidue f' N' p x.obj x.val
  exact (congrArg (levelMap N' p y.obj n ≫ ·)
    (residue_natural f' N' p g x.val n)).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ z.app n) (levelMap_naturality N' p g n).symm).trans <|
      (Category.assoc _ _ _).trans (h n).symm

private def pointedFullyFaithful : (pointedToFixed f' N' p).FullyFaithful where
  preimage {x y} g :=
    let k := liftAlgebra N' p (T := x.obj) (U := y.obj) g.ring g.delta
    Functor.Elements.homMk k (point_of_compatible f' N' p (x := x) (y := y) k g.point)
  map_preimage _ := FixedSpaceTest.Hom.ext (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))
  preimage_map _ := Functor.Elements.hom_ext
    (Under.UnderMorphism.ext (ObjectProperty.hom_ext _ (Prism.Hom.ext (RingHom.ext fun _ => rfl))))

private def fixedUnder (S : FixedSpaceTest f' N' p) : Under P₀ :=
  letI := S.delta
  let Q : BP p.val := ⟨PrismCat.of S.prism, S.bounded⟩
  let k : P₀ ⟶ Q := ObjectProperty.homMk
    (show Prism.Hom (P₀).obj.prism Q.obj.prism from
      ⟨algebraMap (CompletedBase G p) S.ring,
        ⟨fun b => (congrArg (algebraMap (CompletedBase G p) S.ring)
          ((completedBase_delta N' p).choose_spec b)).trans (S.base_delta b).symm⟩,
        S.ideal_eq.ge⟩)
  Under.mk k

private theorem inv_step {B C D E Y : Scheme.{u}} {b : B ⟶ D} {c : C ⟶ E}
    [IsIso b] [IsIso c] {s : B ⟶ C} {t : D ⟶ E} {x : B ⟶ Y} {y : C ⟶ Y}
    (h : s ≫ c = b ≫ t) (hy : s ≫ y = x) : t ≫ inv c ≫ y = inv b ≫ x := by
  apply (cancel_epi b).mp
  rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id_assoc,
    IsIso.hom_inv_id_assoc, hy]

private def fixedResidue (S : FixedSpaceTest f' N' p) :
    ResiduePoint f' N' p (fixedUnder f' N' p S) where
  app n := inv (levelMap N' p (fixedUnder f' N' p S) n) ≫ S.point n
  overBase n := by
    let T := fixedUnder f' N' p S
    exact (Category.assoc _ _ _).trans <|
      (Iso.inv_comp_eq (asIso (levelMap N' p T n))).mpr
        ((S.overBase n).trans (levelMap_base N' p T n).symm)
  naturality n := inv_step (levelMap_step N' p (fixedUnder f' N' p S) n)
    (S.point_compatible n)

-- The algebra rebuilt from the structure map has the same scalars.
-- The identity ring maps give the comparison in both directions.
private def fixedIso (S : FixedSpaceTest f' N' p) :
    asFixed f' N' p (fixedUnder f' N' p S) (fixedResidue f' N' p S) ≅ S := by
  let T := fixedUnder f' N' p S
  let V := asFixed f' N' p T (fixedResidue f' N' p S)
  let a : V.ring ⟶ S.ring :=
    @CommAlgCat.ofHom (CompletedBase G p) _ V.ring S.ring V.ring.commRing V.ring.algebra
      S.ring.commRing S.ring.algebra { RingHom.id S.ring with commutes' := fun _ => rfl }
  let b : S.ring ⟶ V.ring :=
    @CommAlgCat.ofHom (CompletedBase G p) _ S.ring V.ring S.ring.commRing S.ring.algebra
      V.ring.commRing V.ring.algebra { RingHom.id S.ring with commutes' := fun _ => rfl }
  have hv (n : ℕ) : V.point n = S.point n :=
    IsIso.hom_inv_id_assoc (levelMap N' p T n) (S.point n)
  refine ⟨⟨a, fun _ => rfl, fun n => ?_⟩, ⟨b, fun _ => rfl, fun n => ?_⟩,
    FixedSpaceTest.Hom.ext (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)),
    FixedSpaceTest.Hom.ext (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))⟩
  · have h : Ideal.quotientMap _ a.hom.toRingHom (residueIdeal_le_comap p a n) =
        RingHom.id (S.ring ⧸ residueIdeal p S.ring n) :=
      Ideal.Quotient.ringHom_ext rfl
    erw [h, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    exact (hv n).symm
  · have h : Ideal.quotientMap _ b.hom.toRingHom (residueIdeal_le_comap p b n) =
        RingHom.id (S.ring ⧸ residueIdeal p S.ring n) :=
      Ideal.Quotient.ringHom_ext rfl
    erw [h, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    exact hv n

private theorem pointedEssSurj : (pointedToFixed f' N' p).EssSurj := by
  constructor
  intro S
  let T := fixedUnder f' N' p S
  obtain ⟨x, hx⟩ := (testPointToResidue_bijective f' N' p T).2 (fixedResidue f' N' p S)
  exact ⟨(points P₀ Y₀).elementsMk T x,
    ⟨eqToIso (congrArg (asFixed f' N' p T) hx) ≪≫ fixedIso f' N' p S⟩⟩

end Levels

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204 (TeX 16697–16762); Theorem II.3.7.1.4,
p. 205 (setup). The opposite pointed test category
`(Site (completedBP p N') (adamsOver p N' f'))ᵒᵖ` is equivalent to `FixedSpaceTest f' N' p`,
via an equivalence `(e, ρ)` preserving the underlying `CompletedBase G p`-algebras
(`deltaRings ≅ e.functor ⋙ FixedSpaceTest.rings`), `δ`-structures, and finite-stage points
(via `testPointToResidue`). -/
theorem fixedTests_equiv :
    ∃ (e : (Site (completedBP p N') (adamsOver p N' f'))ᵒᵖ ≌ FixedSpaceTest f' N' p)
      (ρ : deltaRings (completedBP p N') (adamsOver p N' f') ≅
        e.functor ⋙ FixedSpaceTest.rings f' N' p),
      (∀ (T : (Site (completedBP p N') (adamsOver p N' f'))ᵒᵖ)
          (s : ((toUnder (completedBP p N') (adamsOver p N' f')).obj T).right.obj.carrier),
        (ρ.hom.app T).hom
          (((toUnder (completedBP p N') (adamsOver p N' f')).obj T).right.obj.deltaRing.delta s) =
          (e.functor.obj T).delta.delta ((ρ.hom.app T).hom s)) ∧
      (∀ (T : (Site (completedBP p N') (adamsOver p N' f'))ᵒᵖ) (n : ℕ),
        let Q := ((toUnder (completedBP p N') (adamsOver p N' f')).obj T).right
        let fT : Q.obj.carrier →+* (e.functor.obj T).ring := (ρ.hom.app T).hom.toRingHom
        ∃ hle : testIdeal Q n ≤ Ideal.comap fT (residueIdeal p (e.functor.obj T).ring n),
          Spec.map (CommRingCat.ofHom
            (Ideal.quotientMap (residueIdeal p (e.functor.obj T).ring n) fT hle)) ≫
            (testPointToResidue f' N' p
              ((toUnder (completedBP p N') (adamsOver p N' f')).obj T)
              (ULift.down T.unop.unop).2).app n =
            (e.functor.obj T).point n) := by
  let F := pointedToFixed f' N' p
  let ff := pointedFullyFaithful f' N' p
  let : F.IsEquivalence := ⟨ff.faithful, ff.full, pointedEssSurj f' N' p⟩
  let e := ((opOpEquivalence (AsSmall.{u+1} (points (completedBP p N')
    (adamsOver p N' f')).Elements)).trans AsSmall.equiv.symm).trans F.asEquivalence
  refine ⟨e, Iso.refl _, fun _ _ => rfl, fun T n => ?_⟩
  let U := (toUnder (completedBP p N') (adamsOver p N' f')).obj T
  refine ⟨(testIdeal_eq N' p U n).le, ?_⟩
  rfl

/-- Precomposition of cosimplicial replacements along a functor `v : I ⥤ J` where `I` is a small
category in `u + 1` and `J` has `u`-small homs (both replacements live in `u + 1`). -/
@[expose] def pullReplacement {R : Type u} [CommRing R]
    {I : Type (u + 1)} [SmallCategory I] {J : Type (u + 1)} [Category.{u} J]
    (E : J ⥤ CommAlgCat.{u} R) (v : I ⥤ J) :
    replacement E ⟶ replacement (v ⋙ E) where
  app _ := CommAlgCat.ofHom
    { toFun := fun x s => x (s ⋙ v)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

section Contraction

open SSet
open scoped Simplicial

universe v
variable {R : Type u} [CommRing R] {J : Type (u+1)} [Category.{v} J]
  (E : J ⥤ CommAlgCat.{u} R) {F : J ⥤ J} (η : F ⟶ 𝟭 J)

-- A simplex of the interval specifies where to pass from F to the identity.
-- Use the same arrow of the interval for the map on the last coefficient.
private def mixedString {n : ℕ} (s : Fin (n+1) ⥤ J) (z : Fin (n+1) →o Fin 2) :
    Fin (n+1) ⥤ J :=
  (z.toFunctor.prod' s) ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η)

private def toEnd (i : Fin 2) :
    (ComposableArrows.mk₁ η).obj i ⟶ 𝟭 J :=
  (ComposableArrows.mk₁ η).map (homOfLE (Fin.le_last i))

private theorem mixedString_toEnd {n : ℕ} (s : Fin (n+1) ⥤ J) (z : Fin (n+1) →o Fin 2)
    {i j : Fin (n+1)} (h : i ⟶ j) :
    (mixedString η s z).map h ≫ (toEnd η (z j)).app (s.obj j) =
      (toEnd η (z i)).app (s.obj i) ≫ s.map h := by
  let K := ComposableArrows.mk₁ η
  change ((K.map (z.toFunctor.map h)).app _ ≫ (K.obj (z j)).map (s.map h)) ≫ _ = _
  rw [Category.assoc, (toEnd η (z j)).naturality, Functor.id_map, ← Category.assoc]
  have hh : K.map (z.toFunctor.map h) ≫ toEnd η (z j) = toEnd η (z i) :=
    (K.map_comp (z.toFunctor.map h) (homOfLE (Fin.le_last (z j)))).symm
  exact congrArg (· ≫ s.map h) (NatTrans.congr_app hh _)

private def slide (a : SimplexCategory) (z : Fin (a.len+1) →o Fin 2) :
    (replacement E).obj a ⟶ (replacement E).obj a :=
  CommAlgCat.ofHom
    { toFun := fun x s => (E.map ((toEnd η (z (Fin.last a.len))).app
        (s.obj (Fin.last a.len)))).hom (x (mixedString η s z))
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun b => funext fun _ => AlgHom.commutes _ b }

private theorem slide_naturality {a b : SimplexCategory} (θ : a ⟶ b)
    (z : Fin (b.len+1) →o Fin 2) :
    (replacement E).map θ ≫ slide E η b z =
      slide E η a (z.comp θ.toOrderHom) ≫ (replacement E).map θ := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
  let i := θ.toOrderHom (Fin.last a.len)
  let j := Fin.last b.len
  let h : i ⟶ j := homOfLE (Fin.le_last i)
  let t := mixedString η s z
  let y := x (θ.toOrderHom.toFunctor ⋙ t)
  have hm := (E.map_comp (t.map h) ((toEnd η (z j)).app (s.obj j))).symm.trans
    ((congrArg E.map (mixedString_toEnd η s z h)).trans
      (E.map_comp ((toEnd η (z i)).app (s.obj i)) (s.map h)))
  exact congrArg (fun f : E.obj (t.obj i) ⟶ E.obj (s.obj j) => f.hom y) hm

private theorem mixedString_const {n : ℕ} (s : Fin (n+1) ⥤ J) (i : Fin 2) :
    mixedString η s (OrderHom.const _ i) = s ⋙ (ComposableArrows.mk₁ η).obj i := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro j k h
  let K := ComposableArrows.mk₁ η
  change (K.map (𝟙 i)).app _ ≫ (K.obj i).map (s.map h) =
    𝟙 _ ≫ (K.obj i).map (s.map h) ≫ 𝟙 _
  rw [K.map_id, NatTrans.id_app, Category.comp_id]

private theorem slide_const (a : SimplexCategory) (i : Fin 2)
    (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ J) :
    (slide E η a (OrderHom.const _ i)).hom x s =
      (E.map ((toEnd η i).app (s.obj (Fin.last a.len)))).hom
        (x (s ⋙ (ComposableArrows.mk₁ η).obj i)) := by
  have hx : ∀ t t' : Fin (a.len+1) ⥤ J, t = t' → HEq (x t) (x t') := by
    rintro t _ rfl
    rfl
  exact congrArg (E.map ((toEnd η i).app (s.obj (Fin.last a.len)))).hom
    (eq_of_heq (hx _ _ (mixedString_const η s i)))

private def Contracts {C : CosimplicialObject (CommAlgCat.{v} R)} (g : C ⟶ C) : Prop :=
  ∃ h : ∀ a : SimplexCategory, (Δ[1] : SSet.{0}).obj (op a) → (C.obj a ⟶ C.obj a),
    (∀ ⦃a b : SimplexCategory⦄ (θ : a ⟶ b) (z : (Δ[1] : SSet.{0}).obj (op b)),
      C.map θ ≫ h b z = h a ((Δ[1] : SSet.{0}).map θ.op z) ≫ C.map θ) ∧
    (∀ a, h a (stdSimplex.const 1 0 (op a)) = g.app a) ∧
    (∀ a, h a (stdSimplex.const 1 1 (op a)) = 𝟙 _)

private theorem contracts_of_counit (g : replacement E ⟶ replacement E)
    (hg : ∀ a (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ J),
      (g.app a).hom x s = (E.map (η.app (s.obj (Fin.last a.len)))).hom (x (s ⋙ F))) :
    Contracts g := by
  refine ⟨fun a z => slide E η a (stdSimplex.objEquiv z).toOrderHom, ?_, ?_, ?_⟩
  · intro a b θ z
    exact slide_naturality E η θ (stdSimplex.objEquiv z).toOrderHom
  · intro a
    exact CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s =>
      (slide_const E η a 0 x s).trans (hg a x s).symm)
  · intro a
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s =>
      (slide_const E η a 1 x s).trans ?_)
    exact congrArg (fun f : E.obj (s.obj (Fin.last a.len)) ⟶ E.obj (s.obj (Fin.last a.len)) =>
      f.hom (x s)) (E.map_id _)

private theorem total_id_of_contracts {C : CosimplicialObject (CommAlgCat.{u+1} R)}
    {g : C ⟶ C} (hg : Contracts g) : (total R).map g = 𝟙 _ := by
  obtain ⟨h, hn, h₀, h₁⟩ := hg
  let U := forget₂ (CommAlgCat.{u+1} R) (AlgCat.{u+1} R) ⋙
    forget₂ _ (ModuleCat.{u+1} R)
  refine Eq.trans ?_ ((total R).map_id C)
  refine DerivedCategory.Q_map_eq_of_homotopy _ (Homotopy.extend
    (AlgebraicTopology.homotopic_alternatingCofaceMapComplex_map
      (a := Functor.whiskerRight g U) (b := Functor.whiskerRight (𝟙 C) U) ?_).some
      ComplexShape.embeddingUpNat)
  refine Relation.EqvGen.rel _ _ ⟨fun a z => U.map (h a z), ?_, fun a => congrArg U.map (h₀ a),
    fun a => congrArg U.map (h₁ a)⟩
  intro a b θ z
  exact (U.map_comp _ _).symm.trans ((congrArg U.map (hn θ z)).trans (U.map_comp _ _))

end Contraction

section Labels

-- Compose every finite-stage point with its étale label.
private def forgetLabel : PrismTest f' N' p ⥤ FixedSpaceTest f' N' p where
  obj S :=
    ⟨S.ring, S.delta, S.prism, S.bounded, S.ideal_eq, S.base_delta,
      fun n => S.point n ≫ S.space.hom, fun n => (Category.assoc _ _ _).trans (S.over n),
      fun n => (Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.space.hom)
        (S.point_compatible n))⟩
  map {S T} g := ⟨g.ring, g.delta, fun n =>
    (congrArg (T.point n ≫ ·) g.space.w.symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ S.space.hom) (g.point n)).trans (Category.assoc _ _ _)⟩
  map_id _ := FixedSpaceTest.Hom.ext rfl
  map_comp _ _ := FixedSpaceTest.Hom.ext rfl

private def labelCounit :
    forgetLabel f' N' p ⋙ FixedSpaceTest.toPrismTest f' N' p ⟶ 𝟭 _ where
  app S := ⟨MorphismProperty.Over.homMk S.space.hom (Category.comp_id _), 𝟙 S.ring,
    fun _ => rfl, fun n => by
      erw [PrismTest.quotientMap_id, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
      rfl⟩
  naturality S T g := by
    refine PrismTest.Hom.ext (MorphismProperty.Over.Hom.ext ?_) ?_
    · exact (Category.comp_id T.space.hom).trans g.space.w.symm
    · exact (Category.comp_id g.ring).trans (Category.id_comp g.ring).symm

private def fixedCounit :
    FixedSpaceTest.toPrismTest f' N' p ⋙ forgetLabel f' N' p ⟶ 𝟭 _ where
  app S := ⟨𝟙 S.ring, fun _ => rfl, fun n => by
    erw [PrismTest.quotientMap_id, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    exact (Category.comp_id _).symm⟩
  naturality _ _ g := FixedSpaceTest.Hom.ext
    ((Category.comp_id g.ring).trans (Category.id_comp g.ring).symm)

end Labels

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204 (TeX 16697–16762); Theorem II.3.7.1.4,
p. 205 (setup). Contraction of the extra étale-space label on cosimplicial strings:
`evaluateStrings` along `FixedSpaceTest.toPrismTest` induces an isomorphism on `total`. -/
theorem toPrismTest_evaluateStrings_isIso :
    IsIso ((total (CompletedBase G p)).map
      (evaluateStrings (PrismTest.rings f' N' p) (FixedSpaceTest.toPrismTest f' N' p))) := by
  let E := PrismTest.rings f' N' p
  let D := FixedSpaceTest.rings f' N' p
  let f := evaluateStrings E (FixedSpaceTest.toPrismTest f' N' p)
  let g : replacement D ⟶ replacement E := pullReplacement D (forgetLabel f' N' p)
  let B := CompletedBase G p
  refine ⟨⟨(total B).map g, ((total B).map_comp f g).symm.trans (total_id_of_contracts ?_),
    ((total B).map_comp g f).symm.trans (total_id_of_contracts ?_)⟩⟩
  · exact contracts_of_counit E (labelCounit f' N' p) _ fun _ _ _ => rfl
  · exact contracts_of_counit D (fixedCounit f' N' p) _ fun _ _ _ => rfl

private theorem altCoface_replacement_d_apply {R : Type u} [CommRing R]
    {I : Type (u + 1)} [SmallCategory I] (D : I ⥤ CommAlgCat.{u} R) (n : ℕ)
    (y : ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u + 1} R)).obj
      (replacement D ⋙
        (forget₂ (CommAlgCat.{u + 1} R) (AlgCat.{u + 1} R) ⋙
          forget₂ (AlgCat.{u + 1} R) (ModuleCat.{u + 1} R)))).X n)
    (σ : Fin (n + 2) ⥤ I) :
    (((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u + 1} R)).obj
      (replacement D ⋙
        (forget₂ (CommAlgCat.{u + 1} R) (AlgCat.{u + 1} R) ⋙
          forget₂ (AlgCat.{u + 1} R) (ModuleCat.{u + 1} R)))).d n (n + 1)).hom y σ =
    ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
      (D.map (σ.map (homOfLE (Fin.le_last ((SimplexCategory.δ j).toOrderHom (Fin.last n)))))).hom
        (y ((SimplexCategory.δ j).toOrderHom.toFunctor ⋙ σ)) := by
  let F := replacement D ⋙
    (forget₂ (CommAlgCat.{u + 1} R) (AlgCat.{u + 1} R) ⋙
      forget₂ (AlgCat.{u + 1} R) (ModuleCat.{u + 1} R))
  have hd0 : ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u + 1} R)).obj F).d
      n (n + 1) = AlgebraicTopology.AlternatingCofaceMapComplex.objD F n :=
    CochainComplex.of_d (fun k => F.obj (SimplexCategory.mk k))
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD F) n
  have hd : (((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u + 1} R)).obj F).d
      n (n + 1)).hom y =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • (F.map (SimplexCategory.δ j)).hom y := by
    refine (congrArg
      (fun f : F.obj (SimplexCategory.mk n) ⟶ F.obj (SimplexCategory.mk (n + 1)) => f.hom y)
      hd0).trans ?_
    refine (congrArg (fun f => f y)
      (ModuleCat.hom_sum (fun j : Fin (n + 2) => (-1 : ℤ) ^ (j : ℕ) • F.map (SimplexCategory.δ j))
        Finset.univ)).trans ?_
    refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact (congrArg (fun f => f y)
      (ModuleCat.hom_zsmul ((-1 : ℤ) ^ (j : ℕ)) (F.map (SimplexCategory.δ j)))).trans
      (LinearMap.smul_apply _ _ _)
  let eval : (F.obj (SimplexCategory.mk (n + 1)) : Type (u + 1)) →+
      D.obj (σ.obj (Fin.last (n + 1))) :=
    { toFun := fun z => z σ, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine (congrArg eval hd).trans ?_
  refine (map_sum eval _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact (map_zsmul eval _ _).trans rfl

/-- Strict identification of the Roos cochain complex `sectionObjC` on `deltaPre P₀ Y` with the
alternating coface complex of `replacement (deltaRings P₀ Y)`, removing the `ULift` on scalars. -/
@[expose] def roosToTotalComplexIso :
    (sectionObjC (completedBP p N') (adamsOver p N' f') :
        CochainComplex (ModuleCat.{u + 1} (CompletedBase G p)) ℕ) ≅
      (AlgebraicTopology.alternatingCofaceMapComplex _).obj
        (replacement (deltaRings (completedBP p N') (adamsOver p N' f')) ⋙
          (forget₂ (CommAlgCat.{u + 1} (CompletedBase G p)) (AlgCat.{u + 1} (CompletedBase G p)) ⋙
            forget₂ (AlgCat.{u + 1} (CompletedBase G p)) (ModuleCat.{u + 1} (CompletedBase G p)))) :=
  let C₁ : CochainComplex (ModuleCat.{u + 1} (CompletedBase G p)) ℕ :=
    sectionObjC (completedBP p N') (adamsOver p N' f')
  let C₂ : CochainComplex (ModuleCat.{u + 1} (CompletedBase G p)) ℕ :=
    (AlgebraicTopology.alternatingCofaceMapComplex _).obj
      (replacement (deltaRings (completedBP p N') (adamsOver p N' f')) ⋙
        (forget₂ (CommAlgCat.{u + 1} (CompletedBase G p)) (AlgCat.{u + 1} (CompletedBase G p)) ⋙
          forget₂ (AlgCat.{u + 1} (CompletedBase G p)) (ModuleCat.{u + 1} (CompletedBase G p))))
  HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      { hom := @ModuleCat.ofHom (CompletedBase G p) _ (C₁.X n) (C₂.X n)
          (C₁.X n).isAddCommGroup (C₁.X n).isModule (C₂.X n).isAddCommGroup (C₂.X n).isModule
          { toFun := fun x σ => (x σ).down
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        inv := @ModuleCat.ofHom (CompletedBase G p) _ (C₂.X n) (C₁.X n)
          (C₂.X n).isAddCommGroup (C₂.X n).isModule (C₁.X n).isAddCommGroup (C₁.X n).isModule
          { toFun := fun y σ => ULift.up (y σ)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
        inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) })
    (fun n m h => by
      obtain rfl : n + 1 = m := h
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext σ
      have hL := altCoface_replacement_d_apply
        (deltaRings (completedBP p N') (adamsOver p N' f')) n (fun τ => (x τ).down) σ
      let downHom : ULift.{u + 1} ((deltaRings (completedBP p N') (adamsOver p N' f')).obj
            (σ.obj (Fin.last (n + 1)))) →+
          ((deltaRings (completedBP p N') (adamsOver p N' f')).obj (σ.obj (Fin.last (n + 1)))) :=
        { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hR :
          downHom ((Masullo.Roos.dₗ (deltaPre (completedBP p N') (adamsOver p N' f')) n x) σ) =
          ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
            (((deltaRings (completedBP p N') (adamsOver p N' f')).map
              (σ.map (homOfLE (Fin.le_last ((SimplexCategory.δ j).toOrderHom (Fin.last n)))))).hom
              (x ((SimplexCategory.δ j).toOrderHom.toFunctor ⋙ σ)).down) := by
        refine (congrArg downHom
          (Masullo.Roos.dₗ_apply (deltaPre (completedBP p N') (adamsOver p N' f')) n x σ)).trans ?_
        refine (map_sum downHom _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
        exact (map_zsmul downHom _ _).trans rfl
      exact hL.trans hR.symm)

/-- Paper: BS Remark 4.3, p. 37; Complete Theorem II.3.7.1.2, pp. 202–204 (TeX 16697–16762).
Derived identification between the extended Roos complex `sectionObjC` and the totalization
`(total B).obj (replacement (deltaRings P₀ Y))`. -/
@[expose] def roosToTotalIso :
    (DerivedCategory.Q (C := ModuleCat.{u + 1} (CompletedBase G p))).obj
        ((sectionObjC (completedBP p N') (adamsOver p N' f') :
            CochainComplex (ModuleCat.{u + 1} (CompletedBase G p)) ℕ).extend
          ComplexShape.embeddingUpNat) ≅
      (total (CompletedBase G p)).obj
        (replacement (deltaRings (completedBP p N') (adamsOver p N' f'))) :=
  (DerivedCategory.Q (C := ModuleCat.{u + 1} (CompletedBase G p))).mapIso
    ((ComplexShape.embeddingUpNat.extendFunctor
        (ModuleCat.{u + 1} (CompletedBase G p))).mapIso (roosToTotalComplexIso f' N' p))

/-- Transport of cosimplicial replacements along a natural isomorphism of algebra diagrams. -/
@[expose] def replacementMapIso {R : Type u} [CommRing R] {I : Type (u + 1)} [SmallCategory I]
    {D₁ D₂ : I ⥤ CommAlgCat.{u} R} (α : D₁ ≅ D₂) :
    replacement D₁ ≅ replacement D₂ :=
  NatIso.ofComponents
    (fun a =>
      { hom := CommAlgCat.ofHom
          { toFun := fun x s => (α.hom.app (s.obj (Fin.last a.len))).hom (x s)
            map_one' := funext fun _ => map_one _
            map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
            map_zero' := funext fun _ => map_zero _
            map_add' := fun _ _ => funext fun _ => map_add _ _ _
            commutes' := fun r => funext fun _ => AlgHom.commutes _ r }
        inv := CommAlgCat.ofHom
          { toFun := fun y s => (α.inv.app (s.obj (Fin.last a.len))).hom (y s)
            map_one' := funext fun _ => map_one _
            map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
            map_zero' := funext fun _ => map_zero _
            map_add' := fun _ _ => funext fun _ => map_add _ _ _
            commutes' := fun r => funext fun _ => AlgHom.commutes _ r }
        hom_inv_id := CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => by
          change ((α.hom.app _ ≫ α.inv.app _).hom) (x s) = x s
          rw [α.hom_inv_id_app]; rfl)
        inv_hom_id := CommAlgCat.hom_ext (AlgHom.ext fun y => funext fun s => by
          change ((α.inv.app _ ≫ α.hom.app _).hom) (y s) = y s
          rw [α.inv_hom_id_app]; rfl) })
    (fun {a b} θ => by
      refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
      exact ConcreteCategory.congr_hom
        (α.hom.naturality (s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len))))))
        (x (θ.toOrderHom.toFunctor ⋙ s)))

section Equivalence

variable {R : Type u} [CommRing R] {I : Type (u + 1)} [SmallCategory I]
  {J : Type (u + 1)} [Category.{u} J]

-- Pull a string back along the inverse and use the counit on its last coefficient.
private def inverseReplacement (e : I ≌ J) (E : J ⥤ CommAlgCat.{u} R) :
    replacement (e.functor ⋙ E) ⟶ replacement E where
  app a := CommAlgCat.ofHom
    { toFun := fun x s => (E.map (e.counit.app (s.obj (Fin.last a.len)))).hom (x (s ⋙ e.inverse))
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun b => funext fun _ => AlgHom.commutes _ b }
  naturality a b θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    let i := θ.toOrderHom (Fin.last a.len)
    let j := Fin.last b.len
    let f := s.map (homOfLE (Fin.le_last i))
    have h := (E.map_comp (e.functor.map (e.inverse.map f)) (e.counit.app _)).symm.trans
      ((congrArg E.map (e.counit_naturality f)).trans (E.map_comp (e.counit.app _) f))
    exact ConcreteCategory.congr_hom h (x (θ.toOrderHom.toFunctor ⋙ s ⋙ e.inverse))

end Equivalence

/-- Paper: BS Remark 4.3, p. 37; Complete Theorem II.3.7.1.2, pp. 202–204 (TeX 16697–16762).
Precomposition of cosimplicial replacements along an equivalence of index categories
induces an isomorphism on `total`. -/
theorem equivalence_pullReplacement_isIso {R : Type u} [CommRing R]
    {I : Type (u + 1)} [SmallCategory I] {J : Type (u + 1)} [Category.{u} J]
    (e : I ≌ J) (E : J ⥤ CommAlgCat.{u} R) :
    IsIso ((total R).map (pullReplacement E e.functor)) := by
  let g := inverseReplacement e E
  let f := pullReplacement E e.functor
  refine ⟨⟨(total R).map g, ((total R).map_comp f g).symm.trans (total_id_of_contracts ?_),
    ((total R).map_comp g f).symm.trans (total_id_of_contracts ?_)⟩⟩
  · exact contracts_of_counit E e.counit _ fun _ _ _ => rfl
  · refine contracts_of_counit (e.functor ⋙ E) e.unitInv _ fun a x s => ?_
    let i := s.obj (Fin.last a.len)
    exact congrArg (fun k : e.functor.obj (e.inverse.obj (e.functor.obj i)) ⟶ e.functor.obj i =>
      (E.map k).hom (x (s ⋙ e.functor ⋙ e.inverse))) (e.counit_app_functor i)

/-- Paper: BS Remark 4.3, p. 37; Complete Theorem II.3.7.1.2, pp. 202–204 (TeX 16697–16762);
Theorem II.3.7.1.4, p. 205 (setup). The canonical comparison isomorphism
`RGammaDelta (completedBP p N') (adamsOver p N' f') ≅ (total B).obj (replacement (PrismTest.rings))`
assembled explicitly from `SectionDiagram.roosToDelta`, `roosToTotalIso`, `fixedTests_equiv`,
`equivalence_pullReplacement_isIso`, and `toPrismTest_evaluateStrings_isIso`. -/
def formerSectionsToTotal :
    RGammaDelta (completedBP p N') (adamsOver p N' f') ≅
      (total (CompletedBase G p)).obj (replacement (PrismTest.rings f' N' p)) :=
  let e := (fixedTests_equiv f' N' p).choose
  let ρ := (fixedTests_equiv f' N' p).choose_spec.choose
  haveI := equivalence_pullReplacement_isIso e (FixedSpaceTest.rings f' N' p)
  haveI := toPrismTest_evaluateStrings_isIso f' N' p
  (roosToDelta (completedBP p N') (adamsOver p N' f')).symm ≪≫
    roosToTotalIso f' N' p ≪≫
    (total (CompletedBase G p)).mapIso (replacementMapIso ρ) ≪≫
    (asIso ((total (CompletedBase G p)).map
      (pullReplacement (FixedSpaceTest.rings f' N' p) e.functor))).symm ≪≫
    (asIso ((total (CompletedBase G p)).map
      (evaluateStrings (PrismTest.rings f' N' p) (FixedSpaceTest.toPrismTest f' N' p)))).symm

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204 (TeX 16697–16762); Theorem II.3.7.1.4,
p. 205 (setup). Relative prismatic cohomology `RGammaDelta (completedBP p N') (adamsOver p N' f')`
on the flat site agrees canonically with `(prismaticSections f' N' p).obj (wholeSpace X)`
computed via `derivedRan` on `PrismTest f' N' p`, pinned via `formerSectionsToTotal` and the
derived Kan comparison `e_kan` respecting `prismaticUnit` and `prismaticProjection`. -/
theorem formerSections_iso :
    ∃ (φ : RGammaDelta (completedBP p N') (adamsOver p N' f') ≅
          (prismaticSections f' N' p).obj (wholeSpace X))
      (e_kan : (prismaticSections f' N' p).obj (wholeSpace X) ≅
          (total (CompletedBase G p)).obj (replacement (PrismTest.rings f' N' p))),
      φ.hom ≫ e_kan.hom = (formerSectionsToTotal f' N' p).hom ∧
      prismaticUnit f' N' p (wholeSpace X) ≫ e_kan.hom =
        totalUnit (replacement (PrismTest.rings f' N' p)) ∧
      ∀ S : PrismTest f' N' p,
        e_kan.hom ≫ testProjection S =
          (prismaticSections f' N' p).map (Quiver.Hom.op (MorphismProperty.Over.homMk
            S.space.hom (Category.comp_id _) : S.space ⟶ (wholeSpace X).unop)) ≫
          prismaticProjection f' N' p S := by
  obtain ⟨e, hu, hπ⟩ := testTotal_of_normalization f' N' p
  exact ⟨formerSectionsToTotal f' N' p ≪≫ e.symm, e, e.symm.comp_inv_eq.mpr rfl, hu, hπ⟩

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. The inverse
comparison evaluates the cochains on the chosen test equivalence
and removes the identification of the coefficient rings. -/
theorem formerSectionsToTotal_inv :
    (formerSectionsToTotal f' N' p).inv =
      (total (CompletedBase G p)).map
        (evaluateStrings (PrismTest.rings f' N' p) (FixedSpaceTest.toPrismTest f' N' p)) ≫
      (total (CompletedBase G p)).map
        (pullReplacement (FixedSpaceTest.rings f' N' p) (fixedTests_equiv f' N' p).choose.functor) ≫
      (total (CompletedBase G p)).map
        (replacementMapIso (fixedTests_equiv f' N' p).choose_spec.choose).inv ≫
      (roosToTotalIso f' N' p).inv ≫
        (roosToDelta (completedBP p N') (adamsOver p N' f')).hom := by
  unfold formerSectionsToTotal
  erw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  rfl

end FixedSpace

end Masullo.ADIV.PrimeComparison.Prismatic

end
end
