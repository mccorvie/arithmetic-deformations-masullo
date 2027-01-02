module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCircleIso_Descent

/-!
# Descent along a tower of finite étale algebras, without connectedness

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 §3 and Theorem 9.3. The descent of
`FormalGluing_AnalyticCircleIso_Tower` is stated there for towers of domains. The completed chart of a smooth
algebra can be disconnected or empty, so here the levels are arbitrary finite étale algebras, and the étale
spaces of the levels are given as a tower of their own.

* `AlgebraTower`: a tower of finite étale algebras over the ring of an affinoid.
* `SpaceTower`: a tower of étale spaces over the affinoid, with surjective finite étale transition maps, which is
  identified with the étale spaces of the levels. The identifications are natural for the comparison with spectra.
* `SpaceTower.alpha`: the comparison map in the limit, from the cohomology of the spectrum of a ring whose étale
  cohomology is the colimit of that of the levels.
* `levelMap_bijective_of_galois`: if the transition maps are Galois coverings of the joined site and the
  comparison map in the limit is bijective in every degree, the comparison map of every level is bijective in
  every degree.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedDescent
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale (analyticData)
open Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity (affinoids)
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open KummerCircle AnalyticCircleIso
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. A tower of finite étale algebras over the ring of an
affinoid. The algebras need not be domains, and they can be zero. -/
structure AlgebraTower (D : Test) where
  ring : ℕ ⥤ CommRingCat.{0}
  base : D.R →+* ring.obj 0
  finite (n : ℕ) : ((ring.map (homOfLE n.zero_le)).hom.comp base).Finite
  etale (n : ℕ) : ((ring.map (homOfLE n.zero_le)).hom.comp base).Etale

namespace AlgebraTower
variable {D : Test} (K : AlgebraTower D)

/-- The rings of the tower. -/
@[expose] def level (n : ℕ) : Type := K.ring.obj n

instance levelRing (n : ℕ) : CommRing (K.level n) := inferInstanceAs (CommRing (K.ring.obj n))

/-- The structure map of a level. -/
@[expose] def structureHom (n : ℕ) : D.R →+* K.level n := (K.ring.map (homOfLE n.zero_le)).hom.comp K.base

instance levelAlgebra (n : ℕ) : Algebra D.R (K.level n) := (K.structureHom n).toAlgebra

theorem level_algebraMap (n : ℕ) : algebraMap D.R (K.level n) = K.structureHom n := rfl

instance levelFinite (n : ℕ) : Module.Finite D.R (K.level n) := RingHom.finite_algebraMap.mp (K.finite n)

instance levelEtale (n : ℕ) : Algebra.Etale D.R (K.level n) := RingHom.etale_algebraMap.mp (K.etale n)

/-- The transition maps of the tower. -/
@[expose] def levelHom {m n : ℕ} (h : m ≤ n) : K.level m →ₐ[D.R] K.level n where
  toRingHom := (K.ring.map (homOfLE h)).hom
  commutes' x := by
    have e : K.ring.map (homOfLE m.zero_le) ≫ K.ring.map (homOfLE h) = K.ring.map (homOfLE n.zero_le) :=
      (K.ring.map_comp _ _).symm
    exact ConcreteCategory.congr_hom e (K.base x)

theorem levelHom_ring {m n : ℕ} (h : m ≤ n) :
    CommRingCat.ofHom (K.levelHom h).toRingHom = K.ring.map (homOfLE h) := rfl

theorem levelHom_etale {m n : ℕ} (h : m ≤ n) : Etale (sp (K.levelHom h).toRingHom) := by
  have e : sp (K.levelHom h).toRingHom ≫ sp (algebraMap D.R (K.level m)) = sp (algebraMap D.R (K.level n)) :=
    (sp_comp _ _).symm.trans (congrArg sp (K.levelHom h).comp_algebraMap)
  have h₁ : Etale (sp (K.levelHom h).toRingHom ≫ sp (algebraMap D.R (K.level m))) :=
    e ▸ algebra_etale D (K.level n)
  have := algebra_etale D (K.level m)
  exact Etale.of_comp _ (sp (algebraMap D.R (K.level m)))

/-- The transition maps on étale cohomology of the spectra of the levels. -/
theorem affineEtale_transition (r n : ℕ) {m m' : ℕ} (h : m ≤ m') (x : (affineEtale r n).obj (K.ring.obj m)) :
    (affineEtale r n).map (K.ring.map (homOfLE h)) x =
      (IntegralEtale.finiteEtaleMap (sp (K.levelHom h).toRingHom) n).app (Zm r) x :=
  (EtaleComparison.finiteEtaleMap_apply (Spec.map (K.ring.map (homOfLE h))) n _ x).trans
    (finiteEtaleMap_eq_constantPullback (Spec.map (K.ring.map (homOfLE h))) n _ x).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. The transition map from the level `n` to the level `m` on
the joined site. -/
@[expose] def transitionMap {m n : ℕ} (h : m ≤ n) :
    algebraObject D (K.level n) ⟶ algebraObject D (K.level m) := spectrumMap D (K.levelHom h)

variable [IsTateRing D.R] [IsStronglyNoetherian D.R]

/-- The étale space of a level. -/
@[expose] def model (n : ℕ) : FiniteModel D (K.level n) := spaceModel D (K.level n)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. All transition maps of the tower are coverings of the joined
site with a finite locally simply transitive set of automorphisms. -/
@[expose] def IsGalois {p : ℕ} (hp : IsPseudoUniformizer (p : D.R)) : Prop :=
  ∀ ⦃m n : ℕ⦄ (h : m ≤ n), ∃ (Γ : Type) (_ : Finite Γ)
    (s : Γ → (algebraObject D (K.level n) ⟶ algebraObject D (K.level n))),
      GaloisCover (affinoidSite D hp) (K.transitionMap h) Γ s

end AlgebraTower

variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. A tower of étale spaces over an affinoid which is identified
with the étale spaces of the levels of a tower of algebras. Its transition maps are transition maps of the pro-étale
site. By `chart_map` the identifications turn them into the transition maps of the algebras. -/
structure SpaceTower (K : AlgebraTower D) where
  space : ℕᵒᵖ ⥤ AnalyticEtale D.space
  transition {i j : ℕᵒᵖ} (f : i ⟶ j) : (analyticData D.space (test_noetherian D)).transition (space.map f)
  chart (n : ℕ) : space.obj (op n) ≅ (K.model n).etaleSpace
  chart_map {m n : ℕ} (h : m ≤ n) :
    (functionSpace D).map (space.map (homOfLE h).op ≫ (chart m).hom) ≫ (K.model m).functions =
      (functionSpace D).map (chart n).hom ≫ (K.model n).functions ≫
        (Scheme.Etale.forget _).map (algebraEtaleMap D (K.levelHom h))

namespace SpaceTower
variable {K : AlgebraTower D} (T : SpaceTower K) {p : ℕ}

local notation "Jt" => affinoidSite D
local notation "An" => AnalyticEtale.topology D.space
local notation "In₁" => Bridge.inFirst (functionSpace D) (Scheme.Etale.forget (Spec (CommRingCat.of D.R)))
local notation "Pro" => Masullo.Foundations.PrismaticSite.ProEtale.analyticTopology D.space (test_noetherian D)
local notation "Et" n:max => Scheme.smallEtaleTopology (Spec (CommRingCat.of (AlgebraTower.level K n)))

/-- The stages of the tower are affinoid. -/
theorem space_affinoid (m : ℕ) : T.space.obj (op m) ∈ affinoids D.space := by
  obtain ⟨A, hA, ⟨e⟩⟩ := spaceModel_affinoid D (K.level m)
  exact ⟨A, hA, ⟨e ≪≫ ((AnalyticEtale.toAdic D.space).mapIso (T.chart m)).symm⟩⟩

/-- The transition maps of the tower, as maps between the étale spaces of the algebras. -/
@[expose] def spaceMap {m n : ℕ} (h : m ≤ n) : (K.model n).etaleSpace ⟶ (K.model m).etaleSpace :=
  (T.chart n).inv ≫ T.space.map (homOfLE h).op ≫ (T.chart m).hom

theorem chart_spaceMap {m n : ℕ} (h : m ≤ n) :
    (T.chart n).hom ≫ T.spaceMap h = T.space.map (homOfLE h).op ≫ (T.chart m).hom :=
  (T.chart n).hom_inv_id_assoc _

theorem spaceMap_comp {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    T.spaceMap (h.trans h') = T.spaceMap h' ≫ T.spaceMap h := by
  have e : T.space.map (homOfLE (h.trans h')).op = T.space.map (homOfLE h').op ≫ T.space.map (homOfLE h).op :=
    T.space.map_comp _ _
  rw [spaceMap, e, Category.assoc, ← chart_spaceMap]
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- The transition maps of the étale spaces are compatible with those of the spectra. -/
theorem spaceMap_functions {m n : ℕ} (h : m ≤ n) :
    (functionSpace D).map (T.spaceMap h) ≫ (K.model m).functions =
      (K.model n).functions ≫ (Scheme.Etale.forget _).map (algebraEtaleMap D (K.levelHom h)) := by
  refine (congrArg (· ≫ (K.model m).functions) ((functionSpace D).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (T.chart_map h)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  exact ((functionSpace D).map_comp _ _).symm.trans
    ((congrArg (functionSpace D).map (T.chart n).inv_hom_id).trans ((functionSpace D).map_id _))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The object of the pro-étale site which is the limit of the tower. -/
@[expose] def limitSpace : Masullo.Foundations.PrismaticSite.ProEtale.AnalyticProEtale D.space (test_noetherian D) :=
  proTower (test_noetherian D) T.space T.transition

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The pro-étale cohomology of the limit of the tower, with coefficients
`ℤ/r`. -/
@[expose] def limitCohomology (r n : ℕ) : AddCommGrpCat.{2} :=
  AddCommGrpCat.of (Sheaf.H.{2} ((constantSheaf ((Pro).over T.limitSpace) Ab₁).obj (Zm r)) n)

/-- The pullback from the étale space of a level to the limit of the tower. -/
@[expose] def stage (m n : ℕ) (A : Ab₁) :
    Sheaf.H.{2} ((constantSheaf ((An).over (K.model m).etaleSpace) Ab₁).obj A) n →+
      Sheaf.H.{2} ((constantSheaf ((Pro).over T.limitSpace) Ab₁).obj A) n :=
  (stageToPro (test_noetherian D) T.space T.transition m n A).comp (restrictOver.{2} An (T.chart m).hom n A)

theorem stage_restrict {m m' : ℕ} (h : m ≤ m') (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf ((An).over (K.model m).etaleSpace) Ab₁).obj A) n) :
    T.stage m' n A (restrictOver.{2} An (T.spaceMap h) n A x) = T.stage m n A x := by
  refine (congrArg (stageToPro (test_noetherian D) T.space T.transition m' n A) ?_).trans
    (stageToPro_restrict (test_noetherian D) T.space T.transition h n A (restrictOver.{2} An (T.chart m).hom n A x))
  refine (restrictOver_comp An _ _ n A x).trans (Eq.trans ?_ (restrictOver_comp An _ _ n A x).symm)
  rw [chart_spaceMap]

/-- A class on the étale space of a level which vanishes on the limit vanishes at a later level. -/
theorem stage_eq_zero (m n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf ((An).over (K.model m).etaleSpace) Ab₁).obj A) n) (hx : T.stage m n A x = 0) :
    ∃ (m' : ℕ) (h : m ≤ m'), restrictOver.{2} An (T.spaceMap h) n A x = 0 := by
  obtain ⟨m', h, e⟩ := stageToPro_eq_zero (test_noetherian D) T.space T.transition T.space_affinoid m n A _ hx
  have e₁ : restrictOver.{2} An (T.space.map (homOfLE h).op) n A (restrictOver.{2} An (T.chart m).hom n A x) = 0 := e
  refine ⟨m', h, ?_⟩
  refine (restrictOver_comp An (T.chart m').inv _ n A x).symm.trans ?_
  rw [← restrictOver_comp, e₁, map_zero]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The comparison map of a level, followed by the
pullback to the limit of the tower. -/
@[expose] def levelToPro (hp : IsPseudoUniformizer (p : D.R)) (m n : ℕ) (A : Ab₁) :
    Sheaf.H.{2} ((constantSheaf (Et m) Ab₁).obj A) n →+
      Sheaf.H.{2} ((constantSheaf ((Pro).over T.limitSpace) Ab₁).obj A) n :=
  (T.stage m n A).comp (levelMap D (K.model m) hp n A)

theorem levelToPro_restrict (hp : IsPseudoUniformizer (p : D.R)) {m m' : ℕ} (h : m ≤ m') (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf (Et m) Ab₁).obj A) n) :
    T.levelToPro hp m' n A ((IntegralEtale.finiteEtaleMap (sp (K.levelHom h).toRingHom) n).app A x) =
      T.levelToPro hp m n A x :=
  (congrArg (T.stage m' n A) (levelMap_naturality D (K.model m) (K.model m') (K.levelHom h) (T.spaceMap h) hp
    (K.levelHom_etale h) (T.spaceMap_functions h) n A x)).trans (T.stage_restrict h n A _)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The maps from the étale cohomology of the spectra of the levels to the
pro-étale cohomology of the limit of the tower. -/
@[expose] def proCocone (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ) : Cocone (K.ring ⋙ affineEtale r n) where
  pt := T.limitCohomology r n
  ι :=
    { app m := AddCommGrpCat.ofHom (T.levelToPro hp m n (Zm r))
      naturality _ m' f := AddCommGrpCat.ext fun x ↦
        (congrArg (T.levelToPro hp m' n (Zm r)) (K.affineEtale_transition r n (leOfHom f) x)).trans
          (T.levelToPro_restrict hp (leOfHom f) n (Zm r) x) }

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **The comparison map in the limit.** Let the étale
cohomology of the ring of the cocone `c` be the colimit of that of the levels. This is the map from the étale cohomology
of its spectrum to the pro-étale cohomology of the limit of the tower. -/
def alpha (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ) (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r n).mapCocone c)) : (affineEtale r n).obj c.pt ⟶ T.limitCohomology r n :=
  hc.desc (T.proCocone hp r n)

/-- On classes of a level the comparison map in the limit is the comparison map of the level, followed by the pullback
to the limit. -/
theorem alpha_level (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ) (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r n).mapCocone c)) (m : ℕ) (x : (affineEtale r n).obj (K.ring.obj m)) :
    T.alpha hp r n c hc ((affineEtale r n).map (c.ι.app m) x) = T.levelToPro hp m n (Zm r) x :=
  ConcreteCategory.congr_hom (hc.fac (T.proCocone hp r n) m) x

/-- The comparison map in the limit is the only map which restricts to the comparison maps of the levels. -/
theorem alpha_unique (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ) (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r n).mapCocone c)) (f : (affineEtale r n).obj c.pt ⟶ T.limitCohomology r n)
    (h : ∀ (m : ℕ) (x : (affineEtale r n).obj (K.ring.obj m)),
      f ((affineEtale r n).map (c.ι.app m) x) = T.levelToPro hp m n (Zm r) x) : f = T.alpha hp r n c hc :=
  hc.hom_ext fun m ↦ AddCommGrpCat.ext fun x ↦ (h m x).trans (T.alpha_level hp r n c hc m x).symm

private theorem exists_level (r n : ℕ) (c : Cocone K.ring) (hc : IsColimit ((affineEtale r n).mapCocone c))
    (x : (affineEtale r n).obj c.pt) : ∃ (m : ℕ) (y : (affineEtale r n).obj (K.ring.obj m)),
      (affineEtale r n).map (c.ι.app m) y = x :=
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{2}) :=
    preservesFilteredColimitsOfSize_shrink.{0, 2, 0, 2} _
  Concrete.isColimit_exists_rep _ hc x

private theorem zero_later (r n : ℕ) (c : Cocone K.ring) (hc : IsColimit ((affineEtale r n).mapCocone c)) (m : ℕ)
    (x : (affineEtale r n).obj (K.ring.obj m)) (hx : (affineEtale r n).map (c.ι.app m) x = 0) :
    ∃ (m' : ℕ) (h : m ≤ m'), (affineEtale r n).map (K.ring.map (homOfLE h)) x = 0 := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{2}) :=
    preservesFilteredColimitsOfSize_shrink.{0, 2, 0, 2} _
  obtain ⟨m', f, g, e⟩ := Concrete.isColimit_exists_of_rep_eq (K.ring ⋙ affineEtale r n) hc x
    (0 : (affineEtale r n).obj (K.ring.obj m)) (hx.trans (map_zero ((affineEtale r n).map (c.ι.app m)).hom).symm)
  exact ⟨m', leOfHom f, e.trans (map_zero ((affineEtale r n).map (K.ring.map g)).hom)⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If the comparison map in the limit is injective, a class of a level
which is killed by the comparison map of this level vanishes at a later level. -/
theorem levelMap_eq_zero (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ) (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r n).mapCocone c)) (hi : Function.Injective (T.alpha hp r n c hc)) (m : ℕ)
    (x : Sheaf.H.{2} ((constantSheaf (Et m) Ab₁).obj (Zm r)) n) (hx : levelMap D (K.model m) hp n (Zm r) x = 0) :
    ∃ (m' : ℕ) (h : m ≤ m'), (IntegralEtale.finiteEtaleMap (sp (K.levelHom h).toRingHom) n).app (Zm r) x = 0 := by
  have h₁ : T.levelToPro hp m n (Zm r) x = 0 := (congrArg (T.stage m n (Zm r)) hx).trans (map_zero _)
  have h₂ : (affineEtale r n).map (c.ι.app m) x = 0 :=
    hi ((T.alpha_level hp r n c hc m x).trans (h₁.trans (map_zero (T.alpha hp r n c hc).hom).symm))
  obtain ⟨m', h, e⟩ := zero_later r n c hc m x h₂
  exact ⟨m', h, (K.affineEtale_transition r n h x).symm.trans e⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If the comparison map in the limit is surjective, every class on the
étale space of a level is in the image of the comparison map at a later level. -/
theorem levelMap_exists (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ) (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r n).mapCocone c)) (hs : Function.Surjective (T.alpha hp r n c hc)) (m : ℕ)
    (y : Sheaf.H.{2} ((constantSheaf ((An).over (K.model m).etaleSpace) Ab₁).obj (Zm r)) n) :
    ∃ (m' : ℕ) (h : m ≤ m') (x : Sheaf.H.{2} ((constantSheaf (Et m') Ab₁).obj (Zm r)) n),
      levelMap D (K.model m') hp n (Zm r) x = restrictOver.{2} An (T.spaceMap h) n (Zm r) y := by
  obtain ⟨w, hw⟩ := hs (T.stage m n (Zm r) y)
  obtain ⟨k, u, rfl⟩ := exists_level r n c hc w
  have hu : T.stage k n (Zm r) (levelMap D (K.model k) hp n (Zm r) u) = T.stage m n (Zm r) y :=
    (T.alpha_level hp r n c hc k u).symm.trans hw
  let l := max m k
  let z := restrictOver.{2} An (T.spaceMap (le_max_right m k)) n (Zm r) (levelMap D (K.model k) hp n (Zm r) u) -
    restrictOver.{2} An (T.spaceMap (le_max_left m k)) n (Zm r) y
  have hz : T.stage l n (Zm r) z = 0 := by
    rw [_root_.map_sub, stage_restrict, stage_restrict, hu, sub_self]
  obtain ⟨m', h, e⟩ := T.stage_eq_zero l n (Zm r) z hz
  have hk : k ≤ m' := (le_max_right m k).trans h
  refine ⟨m', (le_max_left m k).trans h, (IntegralEtale.finiteEtaleMap (sp (K.levelHom hk).toRingHom) n).app (Zm r) u,
    ?_⟩
  rw [levelMap_naturality D (K.model k) (K.model m') (K.levelHom hk) (T.spaceMap hk) hp (K.levelHom_etale hk)
    (T.spaceMap_functions hk) n (Zm r) u, T.spaceMap_comp (le_max_right m k) h, T.spaceMap_comp (le_max_left m k) h,
    ← restrictOver_comp, ← restrictOver_comp]
  exact sub_eq_zero.mp ((_root_.map_sub (restrictOver.{2} An (T.spaceMap h) n (Zm r)) _ _).symm.trans e)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 §3 and Theorem 9.3. **Descent along the tower.** Suppose that
the transition maps of the tower are Galois coverings of the joined site, and that the comparison map in the limit is
bijective in every degree. Then the comparison map of every level is bijective in every degree. The levels need not be
domains. -/
theorem levelMap_bijective_of_galois (hp : IsPseudoUniformizer (p : D.R)) (hK : K.IsGalois hp) (r : ℕ)
    (c : Cocone K.ring) (hc : ∀ n, IsColimit ((affineEtale r n).mapCocone c))
    (h : ∀ n, Function.Bijective (T.alpha hp r n c (hc n))) (m n : ℕ) :
    Function.Bijective (levelMap D (K.model m) hp n (Zm r)) := by
  refine levelMap_bijective D (K.model m) hp n (Zm r) ?_
  choose Γ hΓ s hs using hK
  refine bijective_of_tower (siteRestrict An (Jt hp) (In₁)) ((constantSheaf (Jt hp) Ab₁).obj (Zm r))
    (fun m ↦ freeOn (Jt hp) (algebraObject D (K.level m))) (fun h ↦ freeMap (Jt hp) (K.transitionMap h))
    (fun {_ _} h ↦ freeOnResolution (Jt hp) (K.transitionMap h) (hs h)) (fun n m x hx ↦ ?_) (fun n m y ↦ ?_) n m
  · obtain ⟨m', h', e⟩ := T.levelMap_eq_zero hp r n c (hc n) (h n).1 m (algebraicClass D (K.level m) hp n (Zm r) x)
      ((levelMap_algebraicClass D (K.model m) hp n (Zm r) x).trans ((congrArg _ hx).trans (map_zero _)))
    refine ⟨m', h', (algebraicClass_bijective D (K.level m') hp n (Zm r)).1 ?_⟩
    exact (algebraicClass_pull D (K.levelHom h') hp (K.levelHom_etale h') n (Zm r) x).symm.trans
      (e.trans (map_zero _).symm)
  · obtain ⟨m', h', x, e⟩ := T.levelMap_exists hp r n c (hc n) (h n).2 m (onModel (Jt hp) (K.model m).model (Zm r) n y)
    obtain ⟨x, rfl⟩ := (algebraicClass_bijective D (K.level m') hp n (Zm r)).2 x
    refine ⟨m', h', x, (onModel_bijective (Jt hp) (K.model m').model (Zm r) n).1 ?_⟩
    refine (levelMap_algebraicClass D (K.model m') hp n (Zm r) x).symm.trans (e.trans ?_)
    exact restrictOver_onModel (Jt hp) (K.model m).model (Zm r) n (K.model m').model (K.transitionMap h')
      (T.spaceMap h') (T.spaceMap_functions h') y

end SpaceTower
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedDescent
