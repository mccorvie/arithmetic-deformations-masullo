module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Pairs
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Levels_Imports

/-!
# The Huber pairs of the finite Kummer levels

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 5.5 and Proposition 9.14. The finite level `n` of
the pro-object of a very small frame was constructed from the finite étale algebra
`Aux(q, c, b, U, n)[1/p]` over the affine chart, with its natural module topology and the integral
closure of the plus ring of the base. We identify it with the generic fibre of the integral model
`Aux(q, c, b, U, n)`, as a Huber pair.

* `FiniteModel.compareHom`: two realizations of the same algebra are canonically isomorphic.
* `integralLevelModel` is the realization by `GenericRing.pair q (Aux ..)`.
* `frameModel_topology`, `frameModel_plus` compare the topology and the plus ring of `frameModel` with
  those of the integral model.
* `frameModelIso` is the isomorphism of étale spaces over the affine generic fibre. It commutes with
  the transition maps and the Kummer action.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale.FiniteModel

open CategoryTheory TauCeti TauCeti.AdicSpace TauCeti.Huber AnalyticSite

universe u

variable {A : TateChart.{u}} {K L : Type u} [CommRing K] [CommRing L]
  {i : A.R →+* K} {j : A.R →+* L} (B B' B'' : FiniteModel A i) (C C' : FiniteModel A j)

/-- The canonical map of Huber pairs between two realizations of the same algebra. -/
def compareHom : Pair.Hom B.chart.pair B'.chart.pair := B.pairMap B' (RingHom.id K) (RingHom.id_comp i)

theorem compareHom_apply (x : B.chart.R) :
    B'.coord ((B.compareHom B').toRingHom x) = B.coord x :=
  B.pairMap_apply B' (RingHom.id K) (RingHom.id_comp i) x

theorem compareHom_eq (x : B.chart.R) :
    (B.compareHom B').toRingHom x = B'.coord.symm (B.coord x) :=
  B'.coord.eq_symm_apply.mpr (B.compareHom_apply B' x)

theorem compareHom_self : B.compareHom B = Pair.Hom.id _ :=
  Pair.Hom.ext (RingHom.ext fun x => B.coord.injective <| by
    rw [compareHom_apply, Pair.Hom.toRingHom_id, RingHom.id_apply])

theorem compareHom_comp : (B'.compareHom B'').comp (B.compareHom B') = B.compareHom B'' :=
  Pair.Hom.ext (RingHom.ext fun x => B''.coord.injective <| by
    rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, compareHom_apply, compareHom_apply,
      compareHom_apply])

/-- The comparison is a map under the base. -/
theorem compareHom_map : (B.compareHom B').comp B.map = B'.map :=
  Pair.Hom.ext (RingHom.ext fun x => B'.coord.injective <| by
    rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, compareHom_apply, B.over, B'.over])

/-- The rings of two realizations of the same algebra carry the same topology. -/
theorem compare_homeomorph : IsHomeomorph (B.coord.trans B'.coord.symm) :=
  (Homeomorph.mk (B.coord.trans B'.coord.symm).toEquiv
    ((B.compareHom B').continuous_toRingHom.congr (B.compareHom_eq B'))
    ((B'.compareHom B).continuous_toRingHom.congr (B'.compareHom_eq B))).isHomeomorph

/-- The plus rings of two realizations of the same algebra agree. -/
theorem compare_plus (x : K) :
    B.coord.symm x ∈ B.chart.pair.plus ↔ B'.coord.symm x ∈ B'.chart.pair.plus := by
  constructor
  · intro h
    have h' := (B.compareHom B').map_mem_plus _ h
    rwa [compareHom_eq, RingEquiv.apply_symm_apply] at h'
  · intro h
    have h' := (B'.compareHom B).map_mem_plus _ h
    rwa [compareHom_eq, RingEquiv.apply_symm_apply] at h'

/-- Two realizations of the same algebra give isomorphic objects of the étale site. -/
@[expose] def compareIso : B.obj ≅ B'.obj where
  hom := B'.arrow B (RingHom.id K) (RingHom.id_comp i)
  inv := B.arrow B' (RingHom.id K) (RingHom.id_comp i)
  hom_inv_id := (B.arrow_comp B' B (RingHom.id K) (RingHom.id K) (RingHom.id_comp i)
    (RingHom.id_comp i) (RingHom.id_comp i)).symm.trans (B.arrow_id (RingHom.id_comp i))
  inv_hom_id := (B'.arrow_comp B B' (RingHom.id K) (RingHom.id K) (RingHom.id_comp i)
    (RingHom.id_comp i) (RingHom.id_comp i)).symm.trans (B'.arrow_id (RingHom.id_comp i))

/-- The comparison isomorphism is given by the comparison of Huber pairs. -/
theorem compareIso_hom_toAdic : (AnalyticEtale.toAdic _).map (B.compareIso B').hom =
    comapOfPair B'.chart.sheaf B.chart.sheaf (B'.compareHom B) :=
  B'.arrow_map B (RingHom.id K) (RingHom.id_comp i)

/-- The comparison isomorphisms commute with the arrows given by maps of algebras. -/
theorem compareIso_arrow (r : K →+* L) (h : r.comp i = j) :
    B.arrow C r h ≫ (B.compareIso B').hom = (C.compareIso C').hom ≫ B'.arrow C' r h :=
  (B'.arrow_comp B C (RingHom.id K) r (RingHom.id_comp i) h h).symm.trans
    (B'.arrow_comp C' C r (RingHom.id L) h (RingHom.id_comp j) h)

/-- An arrow given by an endomorphism equal to the identity is the identity. -/
theorem arrow_eq_id (r : K →+* K) (h : r.comp i = i) (hr : r = RingHom.id K) :
    B.arrow B r h = 𝟙 _ := by
  subst hr
  exact B.arrow_id h

/-- Composition of arrows, for a composite given up to equality. -/
theorem arrow_comp_eq {M : Type u} [CommRing M] {k : A.R →+* M} (D : FiniteModel A k)
    (r : K →+* L) (s : L →+* M) (t : K →+* M) (hr : r.comp i = j) (hs : s.comp j = k)
    (ht : t.comp i = k) (e : t = s.comp r) :
    B.arrow D t ht = C.arrow D s hs ≫ B.arrow C r hr := by
  subst e
  exact B.arrow_comp C D r s hr hs ht

end Masullo.Foundations.PrismaticSite.ProEtale.FiniteModel

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer
open TauCeti TauCeti.AdicSpace TauCeti.Huber affineGeneric AnalyticSite ProEtale
open AOmega.GlobalComparison
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "S" n:max => Aux(q, c, b, U, n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "μ" n:max => (Fin (VerySmallFrame.d F) → rootsOfUnity (q ^ n) O)

section Integral

/-- The structure map from the period model to the integral model of level `n`. -/
def levelMap (n : ℕ) : Model →+* S n :=
  (base c b U n).comp (EnlargedKummer.formalEquiv c F).symm.toRingHom

theorem levelMap_apply (n : ℕ) (x : Model) :
    levelMap c F n x = base c b U n ((EnlargedKummer.formalEquiv c F).symm x) := by rfl

theorem levelMap_finite (n : ℕ) : (levelMap c F n).Finite :=
  (base_finite c b U n).comp (EnlargedKummer.formalEquiv c F).symm.finite

theorem levelMap_advance {m n : ℕ} (h : m ≤ n) :
    (advance c b U h).comp (levelMap c F m) = levelMap c F n :=
  RingHom.ext fun x => by
    rw [RingHom.comp_apply, levelMap_apply, levelMap_apply, advance_base]

theorem levelMap_twist (n : ℕ) (t : μ n) :
    (finiteTwist c b U n t).toAlgHom.toRingHom.comp (levelMap c F n) = levelMap c F n :=
  RingHom.ext fun _ => finiteTwist_base c b U n t _

/-- After inverting `p` the structure map is the map used to define the tower. -/
theorem genericHom_levelMap (n : ℕ) :
    (genericHom q (levelMap c F n)).toRingHom = frameMap c F n := by
  apply IsLocalization.ringHom_ext (.powers (q : Model))
  refine RingHom.ext fun x => EnlargedKummer.intoK_injective c b U n ?_
  refine (congrArg (intoK c b U n) (genericHom_apply q (levelMap c F n) x)).trans
    (Eq.trans ?_ (frameMap_model c F n x).symm)
  rw [← modelToK_apply, levelMap_apply, modelToK_base]

theorem levelHom_finiteEtale (n : ℕ) : (genericHom q (levelMap c F n)).IsFiniteEtale := by
  have := affineModel_complete c E
  exact genericHom_finiteEtale q (affineModel_regular c E) (frameAux_regular c F n)
    (levelMap c F n) (levelMap_finite c F n) (by
      rw [genericHom_levelMap]
      exact frameMap_finiteEtale c F n)

theorem level_noetherian (n : ℕ) : IsStronglyNoetherian (K n) := by
  have := generic_hausdorff q (frameAux_regular c F n)
  have := generic_complete q (frameAux_regular c F n)
  exact (levelHom_finiteEtale c F n).isFinite.isTopologicallyFiniteType
    |>.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian

/-- The complete Tate chart of the integral model of level `n`. -/
@[expose] def levelChart (n : ℕ) : TateChart.{0} :=
  integralChart q (S n) (frameAux_regular c F n) (level_noetherian c F n)

/-- Paper: BMS Lemma 5.5. The generic fibre of the integral model of level `n` is a realization of
the finite étale algebra used in the Kummer tower. -/
@[expose] def integralLevelModel (n : ℕ) : FiniteModel (affineChart c E) (frameMap c F n) where
  chart := levelChart c F n
  map := genericHom q (levelMap c F n)
  finite := levelHom_finiteEtale c F n
  coord := RingEquiv.refl _
  «over» x := DFunLike.congr_fun (genericHom_levelMap c F n) x

/-- The transition maps of the integral models are maps of Huber pairs. -/
theorem integralLevelModel_transition {m n : ℕ} (h : m ≤ n) :
    (integralLevelModel c F m).pairMap (integralLevelModel c F n) (transitionK c b U m n h)
      (frameMap_transition c F h) = genericHom q (advance c b U h) := by
  apply genericPair_ext q
  intro x
  refine ((integralLevelModel c F m).pairMap_apply (integralLevelModel c F n)
    (transitionK c b U m n h) (frameMap_transition c F h) _).trans ?_
  exact (transitionK_apply c b U h x).trans (genericHom_apply q _ x).symm

end Integral

section Compare

/-- The map of Huber pairs from the finite étale level to the generic fibre of its integral model. -/
def framePairHom (n : ℕ) :
    Pair.Hom (frameModel c F n).chart.pair (GenericRing.pair q (S n)) :=
  (frameModel c F n).compareHom (integralLevelModel c F n)

/-- The inverse map of Huber pairs. -/
def framePairInv (n : ℕ) :
    Pair.Hom (GenericRing.pair q (S n)) (frameModel c F n).chart.pair :=
  (integralLevelModel c F n).compareHom (frameModel c F n)

theorem framePairHom_apply (n : ℕ) (x : (frameModel c F n).chart.R) :
    (framePairHom c F n).toRingHom x = (frameModel c F n).coord x :=
  (frameModel c F n).compareHom_apply (integralLevelModel c F n) x

theorem framePairInv_apply (n : ℕ) (x : K n) :
    (framePairInv c F n).toRingHom x = (frameModel c F n).coord.symm x :=
  (integralLevelModel c F n).compareHom_eq (frameModel c F n) x

theorem framePairHom_inv (n : ℕ) :
    (framePairHom c F n).comp (framePairInv c F n) = Pair.Hom.id _ :=
  ((integralLevelModel c F n).compareHom_comp _ _).trans (integralLevelModel c F n).compareHom_self

theorem framePairInv_hom (n : ℕ) :
    (framePairInv c F n).comp (framePairHom c F n) = Pair.Hom.id _ :=
  ((frameModel c F n).compareHom_comp _ _).trans (frameModel c F n).compareHom_self

/-- The comparison of Huber pairs is a map under the affine base. -/
theorem framePairHom_map (n : ℕ) :
    (framePairHom c F n).comp (frameModel c F n).map = genericHom q (levelMap c F n) :=
  (frameModel c F n).compareHom_map (integralLevelModel c F n)

/-- Paper: BMS Lemma 5.5. The natural topology of the finite étale algebra of level `n` is the
`p`-adic topology of its integral model. -/
theorem frameModel_topology (n : ℕ) :
    @IsHomeomorph (frameModel c F n).chart.R (K n) _ _ (frameModel c F n).coord :=
  (frameModel c F n).compare_homeomorph (integralLevelModel c F n)

/-- Paper: BMS Lemma 5.5. The plus ring of the finite étale algebra of level `n` is the integral
closure of its integral model. -/
theorem frameModel_plus (n : ℕ) (x : (frameModel c F n).chart.R) :
    (frameModel c F n).coord x ∈ (GenericRing.pair q (S n)).plus ↔
      x ∈ (frameModel c F n).chart.pair.plus := by
  have h := (frameModel c F n).compare_plus (integralLevelModel c F n) ((frameModel c F n).coord x)
  rw [RingEquiv.symm_apply_apply] at h
  exact h.symm

/-- The Kummer tower formed by the generic fibres of the integral models. -/
@[expose] def integralTower : ℕᵒᵖ ⥤ AnalyticEtale (affineGeneric c E) where
  obj n := (integralLevelModel c F n.unop).obj
  map {n m} f := (integralLevelModel c F m.unop).arrow (integralLevelModel c F n.unop)
    (transitionK c b U _ _ (leOfHom f.unop)) (frameMap_transition c F _)
  map_id n := (integralLevelModel c F n.unop).arrow_eq_id _ _
    (RingHom.ext fun x => (directed c b U).map_self x)
  map_comp {n m l} f g := (integralLevelModel c F l.unop).arrow_comp_eq
    (integralLevelModel c F m.unop) (integralLevelModel c F n.unop) _ _ _ _ _ _
    (RingHom.ext fun x => ((directed c b U).map_map (leOfHom g.unop) (leOfHom f.unop) x).symm)

/-- Paper: BMS Lemma 5.5. The levels of the pro-object of the frame are the generic fibres of the
integral models, compatibly with the projections to the affine base. -/
@[expose] def frameModelIso (n : ℕ) :
    (frameModel c F n).obj ≅ (integralLevelModel c F n).obj :=
  (frameModel c F n).compareIso (integralLevelModel c F n)

/-- The comparison of levels is natural in the level. -/
@[expose] def frameTowerIso : frameTower c F ≅ integralTower c F :=
  NatIso.ofComponents (fun n => frameModelIso c F n.unop) (fun {n m} f =>
    (frameModel c F m.unop).compareIso_arrow (integralLevelModel c F m.unop)
      (frameModel c F n.unop) (integralLevelModel c F n.unop)
      (transitionK c b U _ _ (leOfHom f.unop)) (frameMap_transition c F _))

end Compare

section Action

/-- The Kummer action on the finite étale algebra of level `n`. -/
def twistK (n : ℕ) (t : μ n) : K n →+* K n :=
  (genericHom q (finiteTwist c b U n t).toAlgHom.toRingHom).toRingHom

theorem twistK_apply (n : ℕ) (t : μ n) (x : S n) :
    twistK c F n t (algebraMap (S n) (K n) x) =
      algebraMap (S n) (K n) (finiteTwist c b U n t x) :=
  genericHom_apply q _ x

theorem twistK_one (n : ℕ) : twistK c F n 1 = RingHom.id _ :=
  generic_ext q fun x => by rw [twistK_apply, map_one, AlgEquiv.one_apply, RingHom.id_apply]

theorem twistK_mul (n : ℕ) (t u : μ n) :
    twistK c F n (t * u) = (twistK c F n t).comp (twistK c F n u) :=
  generic_ext q fun x => by
    rw [RingHom.comp_apply, twistK_apply, twistK_apply, twistK_apply, map_mul, AlgEquiv.mul_apply]

theorem twistK_frameMap (n : ℕ) (t : μ n) :
    (twistK c F n t).comp (frameMap c F n) = frameMap c F n :=
  (congrArg (fun v => (twistK c F n t).comp v) (genericHom_levelMap c F n).symm).trans
    ((Pair.Hom.toRingHom_comp (genericHom q (finiteTwist c b U n t).toAlgHom.toRingHom)
      (genericHom q (levelMap c F n))).symm.trans <|
    (congrArg Pair.Hom.toRingHom ((genericHom_comp q (levelMap c F n)
      (finiteTwist c b U n t).toAlgHom.toRingHom).symm.trans
        (genericHom_congr q (levelMap_twist c F n t)))).trans (genericHom_levelMap c F n))

/-- The Kummer action on level `n` of the tower of the frame. The action is on the right. -/
@[expose] def frameTwist (n : ℕ) (t : μ n) :
    (frameTower c F).obj (op n) ⟶ (frameTower c F).obj (op n) :=
  (frameModel c F n).arrow (frameModel c F n) (twistK c F n t) (twistK_frameMap c F n t)

/-- The Kummer action on the generic fibre of the integral model of level `n`. -/
@[expose] def integralTwist (n : ℕ) (t : μ n) :
    (integralTower c F).obj (op n) ⟶ (integralTower c F).obj (op n) :=
  (integralLevelModel c F n).arrow (integralLevelModel c F n) (twistK c F n t)
    (twistK_frameMap c F n t)

theorem frameTwist_one (n : ℕ) : frameTwist c F n 1 = 𝟙 _ :=
  (frameModel c F n).arrow_eq_id _ _ (twistK_one c F n)

theorem frameTwist_mul (n : ℕ) (t u : μ n) :
    frameTwist c F n (t * u) = frameTwist c F n t ≫ frameTwist c F n u :=
  (frameModel c F n).arrow_comp_eq _ _ _ _ _ _ _ _ (twistK_mul c F n t u)

/-- A compatible sequence of roots of unity acts compatibly on the integral models. -/
theorem finiteTwist_step (t : gamma q F.d O) {m n : ℕ} (h : m ≤ n) (x : S m) :
    finiteTwist c b U n (t.val n) (advance c b U h x) =
      advance c b U h (finiteTwist c b U m (t.val m) x) := by
  obtain ⟨y, rfl⟩ := (frameEquiv c F m).surjective x
  rw [← frameEquiv_step, ← frameEquiv_action, ← frameEquiv_action, ← frameEquiv_step,
    atStage_step]

/-- The action on generic algebras commutes with the transition maps. -/
theorem twistK_step (t : gamma q F.d O) {m n : ℕ} (h : m ≤ n) :
    (twistK c F n (t.val n)).comp (transitionK c b U m n h) =
      (transitionK c b U m n h).comp (twistK c F m (t.val m)) :=
  generic_ext q fun x => by
    rw [RingHom.comp_apply, RingHom.comp_apply, transitionK_apply, twistK_apply, twistK_apply,
      transitionK_apply]
    exact congrArg (algebraMap (S n) (K n)) (finiteTwist_step c F t h x)

/-- A compatible sequence of roots of unity acts on the tower of the frame. -/
theorem frameTwist_step (t : gamma q F.d O) {m n : ℕ} (h : m ≤ n) :
    (frameTower c F).map (homOfLE h).op ≫ frameTwist c F m (t.val m) =
      frameTwist c F n (t.val n) ≫ (frameTower c F).map (homOfLE h).op := by
  have ht : ((twistK c F n (t.val n)).comp (transitionK c b U m n h)).comp (frameMap c F m) =
      frameMap c F n := by
    rw [RingHom.comp_assoc, frameMap_transition, twistK_frameMap]
  exact ((frameModel c F m).arrow_comp_eq (frameModel c F m) (frameModel c F n) _ _ _ _ _ ht
    (twistK_step c F t h)).symm.trans
      ((frameModel c F m).arrow_comp_eq (frameModel c F n) (frameModel c F n) _ _ _ _ _ ht rfl)

/-- The Kummer action on the integral model is given by the finite root action. -/
theorem integralLevelModel_twist (n : ℕ) (t : μ n) :
    (integralLevelModel c F n).pairMap (integralLevelModel c F n) (twistK c F n t)
      (twistK_frameMap c F n t) = genericHom q (finiteTwist c b U n t).toAlgHom.toRingHom :=
  Pair.Hom.ext (RingHom.ext fun x => (integralLevelModel c F n).pairMap_apply
    (integralLevelModel c F n) (twistK c F n t) (twistK_frameMap c F n t) x)

/-- The comparison of levels commutes with the Kummer action. -/
theorem frameModelIso_twist (n : ℕ) (t : μ n) :
    frameTwist c F n t ≫ (frameModelIso c F n).hom =
      (frameModelIso c F n).hom ≫ integralTwist c F n t :=
  (frameModel c F n).compareIso_arrow (integralLevelModel c F n) (frameModel c F n)
    (integralLevelModel c F n) (twistK c F n t) (twistK_frameMap c F n t)

end Action

end Masullo.Foundations.PrismaticSite.LocalizedTower
