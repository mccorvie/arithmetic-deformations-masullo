module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Slice
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_ProSections_Limit
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Charts
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Affine
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Towers of finite étale algebras and the pro-étale limit of their adic spaces

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3 and Lemma 3.16. Let `D` be a strongly
noetherian affinoid. A tower of finite étale algebras over its ring which are domains gives a tower
of finite étale spaces over `D` with surjective transition maps, hence an object of the pro-étale
site. The comparison maps of the levels are compatible, and give maps to the cohomology of the
pro-étale object.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale (analyticData affinoidFiniteEtale_of_chart)
open Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity (affinoids)
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

section Spaces
variable (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R]

/-- An affinoid with Tate ring as a Tate chart. -/
@[expose] def testChart : TateChart.{0} :=
  { R := D.R
    pair := D.pair
    sheaf := D.sheaf }

/-- A Tate chart as an affinoid. -/
@[expose] def chartTest (T : TateChart.{0}) : Test :=
  { R := T.R
    pair := T.pair
    sheaf := T.sheaf }

instance testChart_noetherian : IsStronglyNoetherian (testChart D).R :=
  inferInstanceAs (IsStronglyNoetherian D.R)

variable (S : Type) [CommRing S] [Algebra D.R S] [Module.Finite D.R S] [Algebra.Etale D.R S]

private theorem algebraMap_finiteEtale :
    (algebraMap D.R S).Finite ∧ (algebraMap D.R S).Etale :=
  ⟨RingHom.finite_algebraMap.mpr inferInstance, RingHom.etale_algebraMap.mpr inferInstance⟩

/-- The adic space of a finite étale algebra. -/
def algebraModel : ProEtale.FiniteModel (testChart D) (algebraMap D.R S) :=
  .realize (A := testChart D) (algebraMap D.R S) (algebraMap_finiteEtale D S)

/-- The affinoid of a finite étale algebra. -/
@[expose] def algebraTest : Test := chartTest (algebraModel D S).chart

/-- The structure map of the affinoid of a finite étale algebra. -/
@[expose] def algebraProjection : (algebraTest D S).space ⟶ D.space := (algebraModel D S).π

/-- The map of pairs of the affinoid of a finite étale algebra. -/
private def algebraPair : Pair.Hom D.pair (algebraTest D S).pair := (algebraModel D S).map

/-- The ring of the affinoid of a finite étale algebra. -/
@[expose] def algebraCoord : (algebraTest D S).R ≃+* S := (algebraModel D S).coord

private theorem algebraPair_finite : (algebraPair D S).IsFiniteEtale := (algebraModel D S).finite

private theorem algebraCoord_pair (x : D.R) :
    algebraCoord D S ((algebraPair D S).toRingHom x) = algebraMap D.R S x :=
  (algebraModel D S).over x

private theorem algebraProjection_pull :
    ρ(algebraProjection D S) = (algebraPair D S).toRingHom :=
  congrArg Pair.Hom.toRingHom (Test.pull_map (algebraPair D S))

theorem algebraProjection_ring :
    (algebraCoord D S).symm.toRingHom.comp (algebraMap D.R S) = ρ(algebraProjection D S) := by
  rw [algebraProjection_pull]
  exact RingHom.ext fun x ↦
    (algebraCoord D S).symm_apply_eq.mpr (algebraCoord_pair D S x).symm

theorem algebraProjection_lift {B : Test} (b : B.space ⟶ D.space) (l : S →+* B.R)
    (hl : l.comp (algebraMap D.R S) = ρ(b)) :
    ∃ g : B.space ⟶ (algebraTest D S).space, g ≫ algebraProjection D S = b ∧
      ρ(g).comp (algebraCoord D S).symm.toRingHom = l := by
  have hl' : (l.comp (algebraCoord D S).toRingHom).comp (algebraPair D S).toRingHom = ρ(b) := by
    rw [← hl]
    exact RingHom.ext fun x ↦ congrArg l (algebraCoord_pair D S x)
  obtain ⟨m, hm⟩ := (algebraPair_finite D S).exists_hom (Test.pull b)
    (l.comp (algebraCoord D S).toRingHom) hl'
  have hg : ρ(Test.map m) = l.comp (algebraCoord D S).toRingHom := by
    rw [Test.pull_map]
    exact hm
  refine ⟨Test.map m, Test.pull_injective (Pair.Hom.ext ?_), RingHom.ext fun x ↦ ?_⟩
  · rw [Test.pull_comp, Pair.Hom.toRingHom_comp, hg, algebraProjection_pull]
    exact hl'
  · rw [hg]
    exact congrArg l ((algebraCoord D S).apply_symm_apply x)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The étale space of a finite étale algebra over the ring
of an affinoid, with its universal property. -/
@[expose] def spaceModel : FiniteModel D S where
  W := algebraTest D S
  π := algebraProjection D S
  finite := (algebraModel D S).finiteπ.geom
  tate := (algebraModel D S).chart.tate
  noetherian := (Pair.Hom.IsFiniteEtale.isFinite
    (algebraModel D S).finite).isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  iso := (algebraCoord D S).symm
  comm := algebraProjection_ring D S
  lift := algebraProjection_lift D S

theorem spaceModel_affinoid : (spaceModel D S).etaleSpace ∈ affinoids D.space :=
  ⟨(algebraModel D S).chart, (spaceModel D S).noetherian, ⟨Iso.refl _⟩⟩

variable {S} {S' : Type} [CommRing S'] [Algebra D.R S'] [Module.Finite D.R S'] [Algebra.Etale D.R S']

private theorem spaceMap_chart (f : (spaceModel D S').etaleSpace ⟶ (spaceModel D S).etaleSpace) :
    FiniteChart (A := (algebraModel D S).chart) (B := (algebraModel D S').chart)
      ((AnalyticEtale.toAdic D.space).map f) :=
  (algebraModel D S).arrow_finite (algebraModel D S') f

/-- A finite étale map from a domain to a nonzero ring is faithfully flat. -/
private theorem faithfullyFlat_of_domain {R T : Type} [CommRing R] [CommRing T] [IsDomain R]
    [Nontrivial T] {f : R →+* T} (hf : f.Finite) (he : f.Etale) : f.FaithfullyFlat := by
  have hflat : f.Flat := (RingHom.Etale.iff_flat_and_formallyUnramified.mp he).1
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  refine ⟨hflat, hf.to_isIntegral.comap_surjective ?_⟩
  let := f.toAlgebra
  have : Module.Flat R T := hflat
  refine (injective_iff_map_eq_zero f).mpr fun a ha ↦ ?_
  by_contra h
  have hr : IsSMulRegular T a :=
    (Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero h))
  refine one_ne_zero (hr (?_ : a • (1 : T) = a • 0))
  rw [smul_zero, Algebra.smul_def, mul_one]
  exact ha

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every map between the étale spaces of finite étale
algebras which are domains is a transition map of the pro-étale site. -/
theorem spaceMap_transition (hX : D.space.IsLocallyNoetherianAnalytic) [IsDomain S] [Nontrivial S']
    (f : (spaceModel D S').etaleSpace ⟶ (spaceModel D S).etaleSpace) :
    (analyticData D.space hX).transition f := by
  have hf := spaceMap_chart D f
  refine ⟨affinoidFiniteEtale_of_chart hf, ?_⟩
  let A := (algebraModel D S).chart
  let B := (algebraModel D S').chart
  let g : B.space ⟶ A.space := (AnalyticEtale.toAdic D.space).map f
  let φ := ofPairHomEquiv A.sheaf B.sheaf g
  have : IsDomain A.R := (algebraModel D S).coord.toMulEquiv.isDomain S
  have : Nontrivial B.R := (algebraModel D S').coord.nontrivial
  have hφ : φ.IsFiniteEtale := hf
  change Function.Surjective g.hom.base
  rw [show g = comapOfPair A.sheaf B.sheaf φ from
    (comapOfPair_ofPairHomEquiv A.sheaf B.sheaf g).symm]
  intro x
  obtain ⟨y, hy⟩ := Pair.Hom.IsFiniteEtale.surjective_spaComap hφ
    (faithfullyFlat_of_domain hφ.finite hφ.etale) (ofPairHomeomorph A.pair A.sheaf x)
  refine ⟨(ofPairHomeomorph B.pair B.sheaf).symm y, (ofPairHomeomorph A.pair A.sheaf).injective ?_⟩
  exact (ofPairHomeomorph_comapOfPair_apply A.sheaf B.sheaf φ _).trans
    ((congrArg φ.spaComap ((ofPairHomeomorph B.pair B.sheaf).apply_symm_apply y)).trans hy)

end Spaces

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A tower of finite étale algebras, all of them domains,
over the ring of an affinoid. -/
structure RingTower (D : Test) where
  ring : ℕ ⥤ CommRingCat.{0}
  base : D.R →+* ring.obj 0
  finite (n : ℕ) : ((ring.map (homOfLE n.zero_le)).hom.comp base).Finite
  etale (n : ℕ) : ((ring.map (homOfLE n.zero_le)).hom.comp base).Etale
  domain (n : ℕ) : IsDomain (ring.obj n)

namespace RingTower
variable {D : Test} (K : RingTower D)

/-- The rings of the tower. -/
@[expose] def level (n : ℕ) : Type := K.ring.obj n

instance levelRing (n : ℕ) : CommRing (K.level n) := inferInstanceAs (CommRing (K.ring.obj n))

/-- The structure map of a level. -/
@[expose] def structureHom (n : ℕ) : D.R →+* K.level n :=
  (K.ring.map (homOfLE n.zero_le)).hom.comp K.base

instance levelAlgebra (n : ℕ) : Algebra D.R (K.level n) := (K.structureHom n).toAlgebra

theorem level_algebraMap (n : ℕ) : algebraMap D.R (K.level n) = K.structureHom n := rfl

instance levelFinite (n : ℕ) : Module.Finite D.R (K.level n) :=
  RingHom.finite_algebraMap.mp (K.finite n)

instance levelEtale (n : ℕ) : Algebra.Etale D.R (K.level n) :=
  RingHom.etale_algebraMap.mp (K.etale n)

instance levelDomain (n : ℕ) : IsDomain (K.level n) := K.domain n

/-- The transition maps of the tower. -/
@[expose] def levelHom {m n : ℕ} (h : m ≤ n) : K.level m →ₐ[D.R] K.level n where
  toRingHom := (K.ring.map (homOfLE h)).hom
  commutes' x := by
    have e : K.ring.map (homOfLE m.zero_le) ≫ K.ring.map (homOfLE h) =
        K.ring.map (homOfLE n.zero_le) := (K.ring.map_comp _ _).symm
    exact ConcreteCategory.congr_hom e (K.base x)

theorem levelHom_ring {m n : ℕ} (h : m ≤ n) :
    CommRingCat.ofHom (K.levelHom h).toRingHom = K.ring.map (homOfLE h) := rfl

theorem levelHom_etale {m n : ℕ} (h : m ≤ n) : Etale (sp (K.levelHom h).toRingHom) := by
  have e : sp (K.levelHom h).toRingHom ≫ sp (algebraMap D.R (K.level m)) =
      sp (algebraMap D.R (K.level n)) :=
    (sp_comp _ _).symm.trans (congrArg sp (K.levelHom h).comp_algebraMap)
  have h₁ : Etale (sp (K.levelHom h).toRingHom ≫ sp (algebraMap D.R (K.level m))) :=
    e ▸ algebra_etale D (K.level n)
  have := algebra_etale D (K.level m)
  exact Etale.of_comp _ (sp (algebraMap D.R (K.level m)))

section Adic
variable [IsTateRing D.R] [IsStronglyNoetherian D.R]

/-- The étale space of a level. -/
@[expose] def model (n : ℕ) : FiniteModel D (K.level n) := spaceModel D (K.level n)

/-- The map of étale spaces given by a transition map. -/
def spaceMap {m n : ℕ} (h : m ≤ n) : (K.model n).etaleSpace ⟶ (K.model m).etaleSpace :=
  ((K.model m).map_exists (K.model n) (K.levelHom h)).choose

/-- The map of étale spaces is compatible with the transition map of rings. -/
theorem spaceMap_functions {m n : ℕ} (h : m ≤ n) :
    (functionSpace D).map (K.spaceMap h) ≫ (K.model m).functions =
      (K.model n).functions ≫ (Scheme.Etale.forget _).map (algebraEtaleMap D (K.levelHom h)) :=
  ((K.model m).map_exists (K.model n) (K.levelHom h)).choose_spec

private theorem space_ext {n : ℕ} {V : AnalyticEtale D.space} {f g : V ⟶ (K.model n).etaleSpace}
    (h : (functionSpace D).map f ≫ (K.model n).functions =
      (functionSpace D).map g ≫ (K.model n).functions) : f = g :=
  (K.model n).model.ext h

private theorem algebraMap_id (n : ℕ) :
    algebraEtaleMap D (K.levelHom (le_refl n)) = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  exact (congrArg Spec.map (K.ring.map_id n)).trans (AlgebraicGeometry.Spec.map_id _)

private theorem algebraMap_comp {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    algebraEtaleMap D (K.levelHom (h.trans h')) =
      algebraEtaleMap D (K.levelHom h') ≫ algebraEtaleMap D (K.levelHom h) := by
  apply MorphismProperty.Over.Hom.ext
  exact (congrArg Spec.map (K.ring.map_comp (homOfLE h) (homOfLE h'))).trans
    (AlgebraicGeometry.Spec.map_comp _ _)

private theorem paste_id {B C E : Type*} [Category* B] [Category* C] [Category* E] (G : C ⥤ E)
    (F : B ⥤ E) {x : C} {a : B} (u : G.obj x ⟶ F.obj a) :
    G.map (𝟙 x) ≫ u = u ≫ F.map (𝟙 a) := by
  rw [G.map_id, F.map_id, Category.id_comp, Category.comp_id]

private theorem paste_comp {B C E : Type*} [Category* B] [Category* C] [Category* E] (G : C ⥤ E)
    (F : B ⥤ E) {x y z : C} {a b c : B} {u : G.obj x ⟶ F.obj a} {v : G.obj y ⟶ F.obj b}
    {w : G.obj z ⟶ F.obj c} {f : x ⟶ y} {g : y ⟶ z} {f' : a ⟶ b} {g' : b ⟶ c}
    (hf : G.map f ≫ v = u ≫ F.map f') (hg : G.map g ≫ w = v ≫ F.map g') :
    G.map (f ≫ g) ≫ w = u ≫ F.map (f' ≫ g') := by
  rw [G.map_comp, F.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

theorem spaceMap_id (n : ℕ) : K.spaceMap (le_refl n) = 𝟙 _ :=
  K.space_ext ((K.spaceMap_functions _).trans
    ((congrArg (_ ≫ (Scheme.Etale.forget _).map ·) (K.algebraMap_id n)).trans
      (paste_id _ _ _).symm))

theorem spaceMap_comp {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    K.spaceMap (h.trans h') = K.spaceMap h' ≫ K.spaceMap h :=
  K.space_ext ((K.spaceMap_functions _).trans
    ((congrArg (_ ≫ (Scheme.Etale.forget _).map ·) (K.algebraMap_comp h h')).trans
      (paste_comp _ _ (K.spaceMap_functions h') (K.spaceMap_functions h)).symm))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The tower of étale spaces of the levels. -/
@[expose] def spaces : ℕᵒᵖ ⥤ AnalyticEtale D.space where
  obj n := (K.model n.unop).etaleSpace
  map f := K.spaceMap (leOfHom f.unop)
  map_id n := K.spaceMap_id n.unop
  map_comp f g := K.spaceMap_comp (leOfHom g.unop) (leOfHom f.unop)

theorem spaces_transition {m n : ℕᵒᵖ} (f : m ⟶ n) :
    (analyticData D.space (test_noetherian D)).transition (K.spaces.map f) :=
  spaceMap_transition D (S := K.level n.unop) (S' := K.level m.unop) (test_noetherian D) _

theorem spaces_affinoid (m : ℕ) : K.spaces.obj (op m) ∈ affinoids D.space :=
  spaceModel_affinoid D (K.level m)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The object of the pro-étale site which is the limit of
the étale spaces of the levels. -/
@[expose] def limitSpace : ProEtale.AnalyticProEtale D.space (test_noetherian D) :=
  proTower (test_noetherian D) K.spaces K.spaces_transition

end Adic

section Comparison
variable [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}

local notation "An" => AnalyticEtale.topology D.space
local notation "Pro" => ProEtale.analyticTopology D.space (test_noetherian D)
local notation "Et" n:max => Scheme.smallEtaleTopology (Spec (CommRingCat.of (level K n)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The map from the étale cohomology of
the spectrum of a level to the pro-étale cohomology of the limit of the tower: the comparison map of
the level, followed by the pullback to the limit. -/
@[expose] def levelToPro (hp : IsPseudoUniformizer (p : D.R)) (m n : ℕ) (A : Ab₁) :
    Sheaf.H.{2} ((constantSheaf (Et m) Ab₁).obj A) n →+
      Sheaf.H.{2} ((constantSheaf ((Pro).over K.limitSpace) Ab₁).obj A) n :=
  (stageToPro (test_noetherian D) K.spaces K.spaces_transition m n A).comp
    (levelMap D (K.model m) hp n A)

/-- The maps from the levels to the limit are compatible with the restriction maps between the
spectra of the levels. -/
theorem levelToPro_restrict (hp : IsPseudoUniformizer (p : D.R)) {m m' : ℕ} (h : m ≤ m') (n : ℕ)
    (A : Ab₁) (x : Sheaf.H.{2} ((constantSheaf (Et m) Ab₁).obj A) n) :
    K.levelToPro hp m' n A
        ((IntegralEtale.finiteEtaleMap (sp (K.levelHom h).toRingHom) n).app A x) =
      K.levelToPro hp m n A x :=
  (congrArg (stageToPro (test_noetherian D) K.spaces K.spaces_transition m' n A)
    (levelMap_naturality D (K.model m) (K.model m') (K.levelHom h) (K.spaceMap h) hp
      (K.levelHom_etale h) (K.spaceMap_functions h) n A x)).trans
    (stageToPro_restrict (test_noetherian D) K.spaces K.spaces_transition h n A _)

theorem levelToPro_constantClass (hp : IsPseudoUniformizer (p : D.R)) (m : ℕ) (A : Ab₁) (a : A) :
    K.levelToPro hp m 0 A (constantClass.{2} (Et m) A a) =
      constantClass.{2} ((Pro).over K.limitSpace) A a :=
  (congrArg (stageToPro (test_noetherian D) K.spaces K.spaces_transition m 0 A)
    (levelMap_constantClass D (K.model m) hp A a)).trans
    (stageToPro_constantClass (test_noetherian D) K.spaces K.spaces_transition m A a)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If the comparison maps of the levels are injective in a
degree, a class of a level which vanishes on the limit vanishes at a later level. -/
theorem levelToPro_eq_zero (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁)
    (hi : ∀ m, Function.Injective (levelMap D (K.model m) hp n A)) (m : ℕ)
    (x : Sheaf.H.{2} ((constantSheaf (Et m) Ab₁).obj A) n) (hx : K.levelToPro hp m n A x = 0) :
    ∃ (m' : ℕ) (h : m ≤ m'),
      (IntegralEtale.finiteEtaleMap (sp (K.levelHom h).toRingHom) n).app A x = 0 := by
  obtain ⟨m', h, e⟩ := stageToPro_eq_zero (test_noetherian D) K.spaces K.spaces_transition
    K.spaces_affinoid m n A _ hx
  exact ⟨m', h, hi m' ((levelMap_naturality D (K.model m) (K.model m') (K.levelHom h)
    (K.spaceMap h) hp (K.levelHom_etale h) (K.spaceMap_functions h) n A x).trans
      (e.trans (map_zero (levelMap D (K.model m') hp n A)).symm))⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If the comparison maps of the levels are surjective in
a degree, every class on the limit comes from a level. -/
theorem levelToPro_surjective (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁)
    (hs : ∀ m, Function.Surjective (levelMap D (K.model m) hp n A))
    (y : Sheaf.H.{2} ((constantSheaf ((Pro).over K.limitSpace) Ab₁).obj A) n) :
    ∃ m x, K.levelToPro hp m n A x = y := by
  obtain ⟨m, z, rfl⟩ := stageToPro_surjective (test_noetherian D) K.spaces K.spaces_transition
    K.spaces_affinoid n A y
  obtain ⟨x, rfl⟩ := hs m z
  exact ⟨m, x, rfl⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The pullback from the analytic étale site of `D` to the
limit of the tower. -/
@[expose] def baseToPro (n : ℕ) (A : Ab₁) :
    Sheaf.H.{2} ((constantSheaf An Ab₁).obj A) n →+
      Sheaf.H.{2} ((constantSheaf ((Pro).over K.limitSpace) Ab₁).obj A) n :=
  (stageToPro (test_noetherian D) K.spaces K.spaces_transition 0 n A).comp
    (restrictH.{2} ((An).over (K.model 0).etaleSpace) An (Over.forget _) n A)

/-- The pullback to the limit factors through every level. -/
theorem baseToPro_stage (m n : ℕ) (A : Ab₁) (x : Sheaf.H.{2} ((constantSheaf An Ab₁).obj A) n) :
    stageToPro (test_noetherian D) K.spaces K.spaces_transition m n A
        (restrictH.{2} ((An).over (K.model m).etaleSpace) An (Over.forget _) n A x) =
      K.baseToPro n A x := by
  refine Eq.trans ?_ (stageToPro_restrict (test_noetherian D) K.spaces K.spaces_transition
    m.zero_le n A _)
  refine congrArg _ (Eq.symm ?_)
  have : (Over.map (K.spaceMap m.zero_le) ⋙ Over.forget (K.model 0).etaleSpace).IsContinuous
      ((An).over (K.model m).etaleSpace) An :=
    Functor.isContinuous_comp _ _ _ ((An).over (K.model 0).etaleSpace) _
  have : (Over.map (K.spaceMap m.zero_le) ⋙ Over.forget (K.model 0).etaleSpace).IsCocontinuous
      ((An).over (K.model m).etaleSpace) An :=
    isCocontinuous_comp _ _ _ ((An).over (K.model 0).etaleSpace)
  refine (restrictH_comp ((An).over (K.model m).etaleSpace) ((An).over (K.model 0).etaleSpace) An
    (Over.map (K.spaceMap m.zero_le)) (Over.forget _) n A x).trans ?_
  exact restrictH_natTrans ((An).over (K.model m).etaleSpace) An
    (G := Over.map (K.spaceMap m.zero_le) ⋙ Over.forget _) (G' := Over.forget _) { app _ := 𝟙 _ }
      n A x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The comparison map of `D` followed by
the pullback to the limit is the restriction to a level followed by the map of the level. -/
theorem levelToPro_base (hp : IsPseudoUniformizer (p : D.R)) (m n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf
      (Spec (CommRingCat.of D.R)).smallEtaleTopology Ab₁).obj A) n) :
    K.levelToPro hp m n A
        ((IntegralEtale.finiteEtaleMap (sp (algebraMap D.R (K.level m))) n).app A x) =
      K.baseToPro n A (affinoidMap D hp n A x) :=
  (congrArg (stageToPro (test_noetherian D) K.spaces K.spaces_transition m n A)
    (levelMap_base D (K.model m) hp n A x)).trans (K.baseToPro_stage m n A _)

end Comparison

section Colimit
variable [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}

local notation "Pro" => ProEtale.analyticTopology D.space (test_noetherian D)
local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The pro-étale cohomology of the limit of the tower,
with coefficients `ℤ/r`. -/
@[expose] def limitCohomology (r n : ℕ) : AddCommGrpCat.{2} :=
  AddCommGrpCat.of (Sheaf.H.{2} ((constantSheaf ((Pro).over K.limitSpace) Ab₁).obj (Zm r)) n)

/-- The transition maps on étale cohomology of the spectra of the levels. -/
theorem affineEtale_transition (r n : ℕ) {m m' : ℕ} (h : m ≤ m')
    (x : (affineEtale r n).obj (K.ring.obj m)) :
    (affineEtale r n).map (K.ring.map (homOfLE h)) x =
      (IntegralEtale.finiteEtaleMap (sp (K.levelHom h).toRingHom) n).app (Zm r) x :=
  (EtaleComparison.finiteEtaleMap_apply (Spec.map (K.ring.map (homOfLE h))) n _ x).trans
    (finiteEtaleMap_eq_constantPullback (Spec.map (K.ring.map (homOfLE h))) n _ x).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The maps from the étale cohomology of the spectra of
the levels to the pro-étale cohomology of the limit of the tower. -/
@[expose] def proCocone (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ) :
    Cocone (K.ring ⋙ affineEtale r n) where
  pt := K.limitCohomology r n
  ι :=
    { app m := AddCommGrpCat.ofHom (K.levelToPro hp m n (Zm r))
      naturality _ m' f := AddCommGrpCat.ext fun x ↦
        (congrArg (K.levelToPro hp m' n (Zm r)) (K.affineEtale_transition r n (leOfHom f) x)).trans
          (K.levelToPro_restrict hp (leOfHom f) n (Zm r) x) }

end Colimit
end RingTower

section Alpha
variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ} (K : RingTower D)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. Let the ring of the cocone `c` be a
ring whose étale cohomology is the colimit of that of the levels. This is the comparison map from
the étale cohomology of its spectrum to the pro-étale cohomology of the limit of the tower. -/
def towerAlpha (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ) (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r n).mapCocone c)) :
    (affineEtale r n).obj c.pt ⟶ K.limitCohomology r n :=
  hc.desc (K.proCocone hp r n)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. On classes of a level the comparison map in the limit is
the comparison map of the level, followed by the pullback to the limit. -/
theorem towerAlpha_level (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ) (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r n).mapCocone c)) (m : ℕ)
    (x : (affineEtale r n).obj (K.ring.obj m)) :
    towerAlpha K hp r n c hc ((affineEtale r n).map (c.ι.app m) x) =
      K.levelToPro hp m n (AddCommGrpCat.of (ULift (ZMod r))) x :=
  ConcreteCategory.congr_hom (hc.fac (K.proCocone hp r n) m) x

private theorem exists_level (r n : ℕ) (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r n).mapCocone c)) (x : (affineEtale r n).obj c.pt) :
    ∃ (m : ℕ) (y : (affineEtale r n).obj (K.ring.obj m)),
      (affineEtale r n).map (c.ι.app m) y = x :=
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{2}) :=
    preservesFilteredColimitsOfSize_shrink.{0, 2, 0, 2} _
  Concrete.isColimit_exists_rep _ hc x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison map in the limit is injective in every
degree in which the comparison maps of the levels are injective. -/
theorem towerAlpha_injective (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ) (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r n).mapCocone c))
    (hi : ∀ m, Function.Injective
      (levelMap D (K.model m) hp n (AddCommGrpCat.of (ULift (ZMod r))))) :
    Function.Injective (towerAlpha K hp r n c hc) := by
  refine (injective_iff_map_eq_zero (towerAlpha K hp r n c hc).hom).mpr fun x hx ↦ ?_
  obtain ⟨m, y, rfl⟩ := exists_level K r n c hc x
  obtain ⟨m', h, e⟩ := K.levelToPro_eq_zero hp n _ hi m y
    ((towerAlpha_level K hp r n c hc m y).symm.trans hx)
  have e' := (K.affineEtale_transition r n h y).trans e
  have hw := ConcreteCategory.congr_hom (((affineEtale r n).mapCocone c).w (homOfLE h)) y
  refine hw.symm.trans ((congrArg ((affineEtale r n).map (c.ι.app m')) e').trans ?_)
  exact map_zero ((affineEtale r n).map (c.ι.app m')).hom

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison map in the limit is surjective in every
degree in which the comparison maps of the levels are surjective. -/
theorem towerAlpha_surjective (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ) (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r n).mapCocone c))
    (hs : ∀ m, Function.Surjective
      (levelMap D (K.model m) hp n (AddCommGrpCat.of (ULift (ZMod r))))) :
    Function.Surjective (towerAlpha K hp r n c hc) := fun y ↦ by
  obtain ⟨m, x, h⟩ := K.levelToPro_surjective hp n _ hs y
  exact ⟨_, (towerAlpha_level K hp r n c hc m x).trans h⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3 in degree zero. The comparison map in
the limit is bijective in degree zero. -/
theorem towerAlpha_zero_bijective (hp : IsPseudoUniformizer (p : D.R)) (r : ℕ) (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r 0).mapCocone c)) :
    Function.Bijective (towerAlpha K hp r 0 c hc) :=
  ⟨towerAlpha_injective K hp r 0 c hc fun m ↦ (levelMap_zero_bijective D (K.model m) hp _).1,
    towerAlpha_surjective K hp r 0 c hc fun m ↦ (levelMap_zero_bijective D (K.model m) hp _).2⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3 in degree one. The comparison map in
the limit is injective in degree one, for finite coefficients. -/
theorem towerAlpha_one_injective (hp : IsPseudoUniformizer (p : D.R)) (r : ℕ) [NeZero r]
    (c : Cocone K.ring) (hc : IsColimit ((affineEtale r 1).mapCocone c)) :
    Function.Injective (towerAlpha K hp r 1 c hc) :=
  towerAlpha_injective K hp r 1 c hc fun m ↦
    have : Finite (AddCommGrpCat.of (ULift.{1} (ZMod r))) := inferInstanceAs (Finite (ULift (ZMod r)))
    levelMap_one_injective D (K.model m) hp _

end Alpha

end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
