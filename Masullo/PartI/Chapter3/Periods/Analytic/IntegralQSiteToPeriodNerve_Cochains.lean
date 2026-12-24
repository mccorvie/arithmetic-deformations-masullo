module

public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Continuous

/-!
# Continuous cochains from the alternating small envelope complex

Paper: Complete I.3.5.3.1, p. 102, BMS §9.
The zeroth face acts on the coefficients, while the remaining faces
contract consecutive edges or drop the last one.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Ideal KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open Masullo.Foundations.ChartSite AlgebraicTopology
open scoped NormedField Valued Simplicial TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "Qb" => QBase.period c
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "W" => WittVector q (PreTilt B q)
local notation "W₀" => WittVector q (PreTilt O q)
local notation "P" => framePolynomial (QBase.period c) F
local notation "Rep" => kummerRepresentation c b U

local instance cochainWeak : TopologicalSpace W := weakTopology c b U
local instance cochainRing : IsTopologicalRing W := topologicalWitt c b U
local instance cochainBase : TopologicalSpace W₀ := ⊥

theorem modelScalars_eq : modelScalars c F s = towerBase c b U := by
  apply RingHom.ext
  intro a
  have e : EnlargedKummer.formalEquiv c F ((b) a) =
      algebraMap (Qb).V ((qTarget Qb).obj E) a := by
    rw [formalEquiv_eq, ← evaluate_coeff q 0 b (frameUnits c F) a, frame_evaluate]
    exact groundEquiv_coeff c F.d F.torus a
  change toCompleted c b U 0 (base c b U 0
    ((EnlargedKummer.formalEquiv c F).symm (algebraMap (Qb).V ((qTarget Qb).obj E) a))) = _
  erw [← e, RingEquiv.symm_apply_apply, towerBase_eq c b U 0]

private theorem alternating_apply {R : Type} [CommRing R] (L : SimplexCategory ⥤ ModuleCat.{0} R)
    (k : ℕ) (x : L.obj ⦋k⦌) :
    (((alternatingCofaceMapComplex _).obj L).d k (k+1)).hom x =
      (L.map (SimplexCategory.δ 0)).hom x +
        ∑ j : Fin (k+1), (-1 : ℤ) ^ (j.val+1) • (L.map (SimplexCategory.δ j.succ)).hom x := by
  have h : ((alternatingCofaceMapComplex _).obj L).d k (k+1) =
      AlternatingCofaceMapComplex.objD L k :=
    CochainComplex.of_d (fun i => L.obj ⦋i⦌) _ k
  rw [h, AlternatingCofaceMapComplex.objD, Fin.sum_univ_succ]
  erw [Fin.val_zero, pow_zero, one_zsmul, ModuleCat.hom_add, ModuleCat.hom_sum,
    LinearMap.add_apply, LinearMap.sum_apply]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ => rfl)

section Powers

open ProEtale AnalyticSite

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => periodFibrePowers c F s k
local instance directLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))
attribute [local instance] periodNerve_nonunit
local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "PC" => coefficients (tests c F s)
local notation "PM" => levelModules (coefficients (tests c F s))
local notation "valₖ" k:max => edgeValues c F s k
local notation "CC" => continuousCochains c b U
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)

variable {k l : ℕ}

private def completedSelect (σ : Fin (k+1) → Fin (l+1)) :
    (Cₖ k : CommRingCat) →+* (Cₖ l : CommRingCat) :=
  ((completeRing q).map ((I).map ((Z k).select (Z l) σ).op)).hom

private theorem completedSelect_of (σ : Fin (k+1) → Fin (l+1)) (x : (Dₖ k : CommRingCat)) :
    completedSelect c F s σ (algebraMap (Dₖ k : CommRingCat) PComp(q, (Dₖ k : CommRingCat)) x) =
      algebraMap (Dₖ l : CommRingCat) PComp(q, (Dₖ l : CommRingCat))
        ((I).map ((Z k).select (Z l) σ).op x) :=
  KummerTorus.extend_of q ((I).map ((Z k).select (Z l) σ).op).hom.toIntAlgHom x

private theorem pull_values (σ : Fin (k+1) → Fin (l+1)) (g : H l) (t : H k) (u : G)
    (h : ∀ x, periodSelect c F s σ x g = plusAction c b U u (x t)) (x : Tₖ k) :
    (valₖ l) ((powerMap c F s σ).hom.map.right.hom.toRingHom x) g =
      wittAction c b U u ((valₖ k) x t) := by
  let a := (completedAction c b U u).toAlgHom.toRingHom
  have he : (edge c F s g).comp (completedSelect c F s σ) = a.comp (edge c F s t) := by
    apply EtaleKummerTower.completion_ext q (A := (Dₖ k : CommRingCat))
    intro y
    erw [RingHom.comp_apply, completedSelect_of, edge_of, ← periodSelect_apply, h,
      RingHom.comp_apply, edge_of]
    exact (completedAction_finish c b U u _).symm
  have hp : (powerMap c F s σ).hom.map.right.hom.toRingHom x =
      EtaleKummerTower.periodMap q (completedSelect c F s σ) x := by
    rw [powerMap_select, periodWittSelect_eq, periodMap_eq_map]
    rfl
  erw [hp, edgeValues_apply c F s l, edgeMap_apply, edgeValues_apply c F s k, edgeMap_apply,
    wittAction_period c b U]
  exact (period_comp (r := q) _ _ _ he x).trans (period_comp (r := q) _ _ _ rfl x).symm

private theorem first_pull (x : Tₖ k) (g : H (k+1)) :
    (valₖ (k+1)) ((PC).map (SimplexCategory.δ 0) x) g =
      wittAction c b U (g 0) ((valₖ k) x (Fin.tail g)) := by
  refine pull_values c F s Fin.succ g (Fin.tail g) (g 0) ?_ x
  intro y
  rw [periodSelect_first, integralReparam_apply]
  rfl

private theorem later_pull (x : Tₖ k) (g : H (k+1)) (j : Fin (k+1)) :
    (valₖ (k+1)) ((PC).map (SimplexCategory.δ j.succ) x) g =
      (valₖ k) x (Fin.contractNth j (· * ·) g) := by
  have h := pull_values c F s j.succ.succAbove g (Fin.contractNth j (· * ·) g) 1 (by
    intro y
    rw [periodSelect_later, integralReparam_apply, ContinuousMap.const_apply, contractEdges_apply]) x
  rw [AOmega.wittAction_one] at h
  exact h

private theorem power_smul (k : ℕ) (r : (Qb).ring) (x : (PC).obj ⦋k⦌) (g : H k) :
    (valₖ k) (r • x) g = towerScalars c b U r * (valₖ k) x g := by
  erw [edgeValues_apply c F s k, edgeValues_apply c F s k,
    towerScalars_eq, ← modelScalars_eq c F s]
  exact (onRings (edgeMap c F s g)).toLinearMap.map_smul r x

/-- Linear realization of the Witt coefficients as continuous functions. -/
def powerLinear (k : ℕ) : (PM).obj ⦋k⦌ ⟶ (CC).X k :=
  let Z₀ : ModuleCat.{0} W₀ := (PM).obj ⦋k⦌
  ModuleCat.ofHom (R := W₀) («X» := Z₀) (Y := C(H k, (Rep).V))
    (show Z₀ →ₗ[W₀] C(H k, (Rep).V) from
      { toFun := fun x => (valₖ k) x
        map_add' := fun x y => map_add (valₖ k) x y
        map_smul' := fun r x => ContinuousMap.ext fun g => power_smul c F s k r x g })

private theorem power_boundary (k : ℕ) (x : Tₖ k) (g : H (k+1)) :
    (valₖ (k+1)) ((((Alt).obj PM).d k (k+1)).hom x) g =
      (show C(H (k+1), (Rep).V) from ((CC).d k (k+1)).hom ((valₖ k) x)) g := by
  refine Eq.trans ?_ (TopRep.continuousInhomogeneousCochains_d_apply
    (jointAction c b U) k ((valₖ k) x) g).symm
  erw [alternating_apply PM k]
  let a : Tₖ (k+1) →+* W := (ContinuousMap.evalAlgHom ℤ W g).toRingHom.comp (valₖ (k+1))
  let v (i : Fin (k+2)) : Tₖ (k+1) := (PC).map (SimplexCategory.δ i) x
  change a (v 0 + ∑ j : Fin (k+1), (-1 : ℤ) ^ (j.val+1) • v j.succ) = _
  rw [map_add, map_sum]
  refine congrArg₂ (· + ·) (first_pull c F s x g) (Finset.sum_congr rfl fun j _ => ?_)
  exact (map_zsmul a _ _).trans (congrArg ((-1 : ℤ) ^ (j.val+1) • ·)
    (later_pull c F s x g j))

/-- The actual Witt nerve, in continuous inhomogeneous coordinates. -/
def powerComplex : (Alt).obj PM ⟶ CC :=
  CochainComplex.ofHom (powerLinear c F s) (by
    intro k
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact ContinuousMap.ext (power_boundary c F s k x))

open NormalizedLimit

/-- Direct derived evaluation on the Witt tests. -/
def nerveToContinuous : nerveTotal PC ⟶ (liftComplex W₀).obj CC :=
  (normalizationLimit PC).inv ≫ (liftComplex W₀).map (inclusion PM ≫ powerComplex c F s)

/-- Paper: Complete I.3.5.3.1, p. 102. Restriction directly into
continuous cochains without any choice of small envelopes. -/
@[expose] def directContinuous : (qSections Qb).obj E ⟶ (liftComplex W₀).obj CC :=
  toNerve c F s ≫ nerveToContinuous c F s

/-- In these coordinates the identification is an isomorphism in every degree. -/
theorem powerComplex_isIso : IsIso (powerComplex c F s) := by
  have hi : ∀ n : ℕ, IsIso ((powerComplex c F s).f n) := by
    intro n
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact edgeValues_bijective c F s n
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem lift_inclusion {R : Type} [CommRing R] (L : SimplexCategory ⥤ ModuleCat.{0} R) :
    IsIso ((liftComplex R).map (inclusion L)) := by
  let j := ComplexShape.embeddingUpNat
  have h : QuasiIso (HomologicalComplex.extendMap (inclusion L) j) :=
    (HomologicalComplex.quasiIso_extendMap_iff (inclusion L) j).mpr (inclusion_quasiIso L)
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _
    (HomologicalComplex.extendMap (inclusion L) j)).mpr h
  exact @Functor.map_isIso _ _ _ _ _ _
    (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory _ hi

/-- The totalization of the geometric tests computes the continuous
cochain complex before décalage. -/
theorem nerveToContinuous_isIso : IsIso (nerveToContinuous c F s) := by
  unfold nerveToContinuous
  erw [Functor.map_comp]
  exact IsIso.comp_isIso' (normalizationLimit PC).isIso_inv
    (IsIso.comp_isIso' (lift_inclusion PM) (@Functor.map_isIso _ _ _ _ _ _ (liftComplex W₀) _
      (powerComplex_isIso c F s)))

/-- Evaluation formula for `powerLinear`. -/
theorem powerLinear_apply (k : ℕ) (x : (PM).obj ⦋k⦌) :
    (powerLinear c F s k).hom x = edgeValues c F s k x := by
  rfl

/-- Component formula for `powerComplex`. -/
theorem powerComplex_f (k : ℕ) : (powerComplex c F s).f k = powerLinear c F s k := by
  rfl

/-- Defining factorization of `nerveToContinuous`. -/
theorem nerveToContinuous_eq :
    nerveToContinuous c F s =
      (normalizationLimit PC).inv ≫ (liftComplex W₀).map (inclusion PM ≫ powerComplex c F s) := by
  rfl

end Powers

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]

local notation "D" n:max => (d.env ⦋n⦌)
local notation "N" => smallNerve Qb E P
local notation "A" n:max => CommAlgCat.carrier (Functor.obj (smallNerve Qb E P) ⦋n⦌)
local notation "ev" n:max => continuousEvaluation c F s (D n)

section Faces

variable {k l : ℕ}

private theorem simplexValue (f : ⦋k⦌ ⟶ ⦋l⦌) (x : A k) (g : H l) :
    (ev l) ((N).map f x) g =
      (smallWitt c F s (D k) (Fin.partialProd g ∘ f.toOrderHom)).hom.map.right.hom.toRingHom x := by
  erw [continuousEvaluation_apply c F s (D l), ← smallWitt_simplex c F s f]
  exact (Prism.Hom.comp_apply (smallWitt c F s (D l) (Fin.partialProd g)).hom.map.right.hom
    (SmallEnvelopes.operator Qb E P f).hom.map.right.hom x).symm

theorem first_value (x : A k) (g : H (k+1)) :
    (ev (k+1)) ((N).map (SimplexCategory.δ 0) x) g =
      wittAction c b U (g 0) ((ev k) x (Fin.tail g)) := by
  have h : Fin.partialProd g ∘ (SimplexCategory.δ (0 : Fin (k+2))).toOrderHom =
      fun i => g 0 * Fin.partialProd (Fin.tail g) i := by
    funext i
    change Fin.partialProd g ((0 : Fin (k+2)).succAbove i) = _
    rw [Fin.succAbove_zero]
    exact Fin.partialProd_succ' g i
  erw [simplexValue, h, ← smallWitt_translate, continuousEvaluation_apply c F s (D k)]
  exact (Prism.Hom.comp_apply (normalizedAction c F s (g 0)).hom.map.right.hom
    (smallWitt c F s (D k) (Fin.partialProd (Fin.tail g))).hom.map.right.hom x).trans
    (normalizedAction_apply c F s _ _)

theorem later_value (x : A k) (g : H (k+1)) (j : Fin (k+1)) :
    (ev (k+1)) ((N).map (SimplexCategory.δ j.succ) x) g =
      (ev k) x (Fin.contractNth j (· * ·) g) := by
  erw [simplexValue, continuousEvaluation_apply c F s (D k), Fin.partialProd_contractNth]
  rfl

end Faces
section Complex

local notation "M" => levelModules (smallNerve Qb E P)
local notation "CC" => continuousCochains c b U
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)

private theorem eval_smul (k : ℕ) (r : (Qb).ring) (x : A k) (g : H k) :
    (ev k) (r • x) g = towerScalars c b U r * (ev k) x g := by
  erw [continuousEvaluation_apply c F s (D k), continuousEvaluation_apply c F s (D k),
    towerScalars_eq, ← modelScalars_eq c F s]
  let a := onRings (smallWitt c F s (D k) (Fin.partialProd g))
  exact a.toLinearMap.map_smul r x

/-- Evaluation as a linear map for the period scalars of the tower. -/
def evaluationLinear (k : ℕ) : (M).obj ⦋k⦌ ⟶ (CC).X k :=
  let X : ModuleCat.{0} W₀ := (M).obj ⦋k⦌
  ModuleCat.ofHom (R := W₀) (X := X) (Y := C(H k, (Rep).V))
    (show X →ₗ[W₀] C(H k, (Rep).V) from
      { toFun := fun x => (ev k) x
        map_add' := fun x y => map_add (ev k) x y
        map_smul' := fun r x => ContinuousMap.ext fun g => eval_smul c F s k r x g })

/-- The differential on the alternating coface complex, in the same
sign convention as the continuous inhomogeneous cochains. -/
def envelopeBoundary (k : ℕ) (x : A k) : A (k+1) :=
  (N).map (SimplexCategory.δ 0) x +
    ∑ j : Fin (k+1), (-1 : ℤ) ^ (j.val+1) • (N).map (SimplexCategory.δ j.succ) x

theorem continuous_boundary (k : ℕ) (x : A k) (g : H (k+1)) :
    (ev (k+1)) (envelopeBoundary c F k x) g =
      (show C(H (k+1), (Rep).V) from ((CC).d k (k+1)).hom ((ev k) x)) g := by
  refine Eq.trans ?_ (TopRep.continuousInhomogeneousCochains_d_apply
    (jointAction c b U) k ((ev k) x) g).symm
  unfold envelopeBoundary
  let a : A (k+1) →+* W :=
    (ContinuousMap.evalAlgHom ℤ W g).toRingHom.comp (ev (k+1))
  let v (i : Fin (k+2)) : A (k+1) := (N).map (SimplexCategory.δ i) x
  change a (v 0 + ∑ j : Fin (k+1), (-1 : ℤ) ^ (j.val+1) • v j.succ) = _
  rw [map_add, map_sum]
  refine congrArg₂ (· + ·) (first_value c F s x g) (Finset.sum_congr rfl fun j _ => ?_)
  exact (map_zsmul a _ _).trans (congrArg ((-1 : ℤ) ^ (j.val+1) • ·)
    (later_value c F s x g j))

/-- Universal evaluation into the actual continuous cochain complex. -/
def evaluationComplex : (Alt).obj M ⟶ CC :=
  CochainComplex.ofHom (evaluationLinear c F s) (by
    intro k
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h : (((Alt).obj M).d k (k+1)).hom x = envelopeBoundary c F k x :=
      alternating_apply M k x
    erw [ModuleCat.hom_comp, LinearMap.comp_apply, h]
    exact ContinuousMap.ext (continuous_boundary c F s k x))

open NormalizedLimit

/-- Derived restriction to continuous cochains, before décalage.
The inclusion is the ordinary inclusion of normalized cochains. -/
def qToContinuous : (qSections Qb).obj E ⟶ (liftComplex W₀).obj CC :=
  smallRes Qb E P ≫ (normalizationLimit N).inv ≫
    (liftComplex W₀).map (inclusion M ≫ evaluationComplex c F s)

theorem evaluationComplex_fac :
    (Alt).map (nerveModulesMap (comparison c F s)) ≫ powerComplex c F s =
      evaluationComplex c F s := by
  ext k : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ContinuousMap.ext fun g => ?_)
  change edgeValues c F s k ((evaluate c F s (D k)).hom.map.right.hom.toRingHom x) g =
    continuousEvaluation c F s (D k) x g
  erw [edgeValues_apply c F s, continuousEvaluation_apply c F s, ← evaluate_edge]
  exact (Prism.Hom.comp_apply (edgeMap c F s g).hom.map.right.hom
    (evaluate c F s (D k)).hom.map.right.hom x).symm

private theorem through_normalization {R : Type} [CommRing R]
    {X Y : SimplexCategory ⥤ CommAlgCat.{0} R} (f : X ⟶ Y)
    {L : CochainComplex (ModuleCat.{0} R) ℕ}
    (a : (alternatingCofaceMapComplex _).obj (levelModules Y) ⟶ L)
    (z : (alternatingCofaceMapComplex _).obj (levelModules X) ⟶ L)
    (h : (alternatingCofaceMapComplex _).map (nerveModulesMap f) ≫ a = z) :
    nerveTotalMap f ≫ (normalizationLimit Y).inv ≫
        (liftComplex R).map (inclusion (levelModules Y) ≫ a) =
      (normalizationLimit X).inv ≫ (liftComplex R).map (inclusion (levelModules X) ≫ z) := by
  apply (cancel_epi (normalizationLimit X).hom).mp
  erw [Iso.hom_inv_id_assoc, ← Category.assoc, ← normalizationLimit_natural,
    Category.assoc, Iso.hom_inv_id_assoc, liftNormalizedMap, ← Functor.map_comp,
    ← Category.assoc, inclusion_natural, Category.assoc, h]

/-- Both constructions yield the same derived arrow into the continuous
cochains, for every choice of small envelopes. -/
theorem directContinuous_fac : directContinuous c F s = qToContinuous c F s := by
  unfold directContinuous nerveToContinuous qToContinuous
  erw [← toNerve_fac c F s, Category.assoc]
  exact congrArg (smallRes Qb E P ≫ ·)
    (through_normalization _ _ _ (evaluationComplex_fac c F s))

end Complex

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
