module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Sections

/-!
# Continuous étale cohomology by derived inverse limit

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Apply derived global sections
at every finite level and take the derived limit of the resulting complexes
of abelian groups. In the Milnor triangle the two product terms give products
of finite-level cohomology by corepresentability.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory IntegralEtale
open Stacks.EtaleCohomology Opposite

attribute [local instance] HasExt.standard HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "Const(" X ")" => constantSheaf (Scheme.smallEtaleTopology X) (AddCommGrpCat : Type 2)
local notation "Z₁" => AddCommGrpCat.of (ULift ℤ : Type 1)

variable (p : Nat.Primes) [Fact p.val.Prime] {N : ℕ+}

section Limit

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (n : ℕ)

local notation "U" => padicFiber p g
local notation "Γ₀" => Functor.obj (sheafSections (Scheme.smallEtaleTopology U) (AddCommGrpCat : Type 2))
  (op (Scheme.Etale.mk (𝟙 U)))
local notation "RΓ" => derivedSections Γ₀
local notation "adj" => smallEtaleConstantAdj U
local notation "C₀(" k ")" => Functor.obj (Const(U)) (coefficients p k)

private theorem constantLimits (X : Scheme.{0}) : PreservesFiniteLimits (Const(X)) := by
  unfold constantSheaf
  apply comp_preservesFiniteLimits

private theorem constantColimits (X : Scheme.{0}) : PreservesFiniteColimits (Const(X)) :=
  have := (smallEtaleConstantAdj X).isLeftAdjoint
  inferInstance

attribute [local instance] constantLimits constantColimits

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The Milnor fibre of the tower of
derived global sections of the actual finite coefficient sheaves. -/
@[expose] def etaleMilnor :
    Milnor (X := fun k => (RΓ).obj C₀(k))
      (fun k => (RΓ).map ((Const(U)).map (reduce p k))) :=
  sectionsMilnor Γ₀ (B := fun k => C₀(k)) (fun k => (Const(U)).map (reduce p k))

/-- Degree n of the homotopy limit of derived sections, in the same Ext
universe as the finite groups. -/
@[expose] def continuousEtale : AddCommGrpCat.{2} :=
  AddCommGrpCat.of ((singleFunctor _ n).obj Z₁ ⟶ (etaleMilnor p g).obj)

/-- The coordinate map induced by the projection in the Milnor triangle. -/
def continuousPi (k : ℕ) : continuousEtale p g n →+ (etaleFunctor U n).obj (coefficients p k) where
  toFun x := sectionsExt adj Z₁ C₀(k) n (x ≫ (etaleMilnor p g).π k)
  map_zero' := by
    change sectionsExt adj Z₁ C₀(k) n (0 ≫ _) = 0
    rw [Limits.zero_comp, map_zero]
  map_add' x y := by
    change sectionsExt adj Z₁ C₀(k) n ((x + y) ≫ _) = _
    erw [Preadditive.add_comp, map_add]
    rfl

theorem continuousPi_reduce (k : ℕ) (x : continuousEtale p g n) :
    (etaleFunctor U n).map (reduce p k) (continuousPi p g n (k + 1) x) =
      continuousPi p g n k x := by
  change (sectionsExt adj Z₁ C₀(k+1) n (x ≫ (etaleMilnor p g).π (k + 1))).comp
    (Abelian.Ext.mk₀ ((Const(U)).map (reduce p k))) (add_zero n) =
    sectionsExt adj Z₁ C₀(k) n (x ≫ (etaleMilnor p g).π k)
  erw [← sectionsExt_map, Category.assoc, (etaleMilnor p g).compatible k]

/-- Canonical edge map to the limit of the finite cohomology groups. -/
def edge : continuousEtale p g n →+ etaleCohomology p g n where
  toFun x := ofCompatible p g n (fun k => continuousPi p g n k x)
    (fun k => continuousPi_reduce p g n k x)
  map_zero' := actualPi_ext p g n fun k => by
    rw [actualPi_ofCompatible, map_zero, map_zero]
  map_add' x y := actualPi_ext p g n fun k => by
    rw [actualPi_ofCompatible, map_add, map_add, actualPi_ofCompatible, actualPi_ofCompatible]

theorem actualPi_edge (k : ℕ) (x : continuousEtale p g n) :
    actualPi p g n k (edge p g n x) = continuousPi p g n k x :=
  actualPi_ofCompatible p g n _ _ k

/-- The edge map is onto even without a finiteness hypothesis. -/
theorem edge_surjective : Function.Surjective (edge p g n) := by
  intro y
  let a (k : ℕ) := (sectionsExt adj Z₁ C₀(k) n).symm (actualPi p g n k y)
  have ha (k : ℕ) : a (k + 1) ≫ (RΓ).map ((Const(U)).map (reduce p k)) =
      a k := by
    apply (sectionsExt adj Z₁ C₀(k) n).injective
    rw [sectionsExt_map]
    unfold a
    erw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact actualPi_reduce p g n k y
  obtain ⟨x, hx⟩ := (etaleMilnor p g).lift a ha
  refine ⟨x, actualPi_ext p g n fun k => ?_⟩
  refine (actualPi_edge p g n k x).trans ?_
  change sectionsExt adj Z₁ C₀(k) n (x ≫ (etaleMilnor p g).π k) = _
  rw [hx]
  exact AddEquiv.apply_symm_apply _ _

theorem edge_injective_of_finite
    (h : ∀ k m : ℕ, Finite ((etaleFunctor U m).obj (coefficients p k))) :
    Function.Injective (edge p g n) := by
  intro x y e
  refine (etaleMilnor p g).ext (A := (singleFunctor _ n).obj Z₁)
    (fun k => previous_sections_finite adj Z₁ C₀(k) n (h k)) (x := x) (y := y) ?_
  intro k
  apply (sectionsExt adj Z₁ C₀(k) n).injective
  exact (actualPi_edge p g n k x).symm.trans
    ((congrArg (actualPi p g n k) e).trans (actualPi_edge p g n k y))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The natural identification with
the actual inverse limit, using finite Artin comparison for finiteness only. -/
def continuousEquiv (A : EtaleComparison.ArtinFiniteComparison p)
    (s : Smooth g) (h : IsProper g) : continuousEtale p g n ≃+ etaleCohomology p g n :=
  AddEquiv.ofBijective (edge p g n)
    ⟨edge_injective_of_finite p g n (finiteEtale p A s h), edge_surjective p g n⟩

theorem continuousEquiv_apply (A : EtaleComparison.ArtinFiniteComparison p)
    (s : Smooth g) (h : IsProper g) (x : continuousEtale p g n) :
    continuousEquiv p g n A s h x = edge p g n x := by rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The isomorphism on the cohomology
of the actual derived inverse limit of derived sections, in abelian groups. -/
def derivedLimitEquiv (A : EtaleComparison.ArtinFiniteComparison p)
    (s : Smooth g) (h : IsProper g) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{1} n).obj (etaleMilnor p g).obj ≃+
      etaleCohomology p g n :=
  (integerCohomology (etaleMilnor p g).obj n).symm.trans (continuousEquiv p g n A s h)

end Limit

section Naturality

variable (n : ℕ) (A : EtaleComparison.ArtinFiniteComparison p)
  {X Y : Over Base(N)}

/-- The unique continuous pullback lifting the finite étale pullbacks. -/
def continuousPullback (s : Smooth X.hom) (hX : IsProper X.hom) (f : X ⟶ Y) :
    continuousEtale p Y.hom n →+ continuousEtale p X.hom n :=
  (continuousEquiv p X.hom n A s hX).symm.toAddMonoidHom.comp
    ((etalePullback p n f).toAddMonoidHom.comp (edge p Y.hom n))

theorem continuousPi_pullback (s : Smooth X.hom) (hX : IsProper X.hom) (f : X ⟶ Y)
    (k : ℕ) (x : continuousEtale p Y.hom n) :
    continuousPi p X.hom n k (continuousPullback p n A s hX f x) =
      (finiteEtaleMap (padicFiberMap p f) n).app (coefficients p k)
        (continuousPi p Y.hom n k x) := by
  rw [← actualPi_edge, ← actualPi_edge, ← continuousEquiv_apply p X.hom n A s hX]
  unfold continuousPullback
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  exact actualPi_etalePullback p n f k _

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Every map inducing the prescribed
pullbacks on the finite stages commutes with the comparison isomorphism. -/
theorem continuousEquiv_natural (s : Smooth X.hom) (t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y)
    (b : continuousEtale p Y.hom n →+ continuousEtale p X.hom n)
    (hb : ∀ k x, continuousPi p X.hom n k (b x) =
      (finiteEtaleMap (padicFiberMap p f) n).app (coefficients p k)
        (continuousPi p Y.hom n k x)) (x : continuousEtale p Y.hom n) :
    continuousEquiv p X.hom n A s hX (b x) =
      etalePullback p n f (continuousEquiv p Y.hom n A t hY x) := by
  apply actualPi_ext p X.hom n
  intro k
  rw [continuousEquiv_apply, continuousEquiv_apply, actualPi_etalePullback,
    actualPi_edge, actualPi_edge, hb]

theorem continuousPullback_unique (s : Smooth X.hom) (hX : IsProper X.hom) (f : X ⟶ Y)
    (b : continuousEtale p Y.hom n →+ continuousEtale p X.hom n)
    (hb : ∀ k x, continuousPi p X.hom n k (b x) =
      (finiteEtaleMap (padicFiberMap p f) n).app (coefficients p k)
        (continuousPi p Y.hom n k x)) :
    b = continuousPullback p n A s hX f := by
  refine AddMonoidHom.ext fun x => (continuousEquiv p X.hom n A s hX).injective ?_
  apply actualPi_ext p X.hom n
  intro k
  rw [continuousEquiv_apply, continuousEquiv_apply, actualPi_edge, actualPi_edge, hb,
    continuousPi_pullback]

/-- Pullback on cohomology of the derived limit, characterized by the maps
on all finite levels. -/
def derivedLimitPullback (s : Smooth X.hom) (hX : IsProper X.hom) (f : X ⟶ Y) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{1} n).obj (etaleMilnor p Y.hom).obj →+
      (DerivedCategory.homologyFunctor AddCommGrpCat.{1} n).obj (etaleMilnor p X.hom).obj :=
  (integerCohomology (etaleMilnor p X.hom).obj n).toAddMonoidHom.comp
    ((continuousPullback p n A s hX f).comp (integerCohomology (etaleMilnor p Y.hom).obj n).symm.toAddMonoidHom)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The edge isomorphism intertwines
pullbacks on cohomology of the derived limit with the actual integral maps. -/
theorem derivedLimitEquiv_natural (s : Smooth X.hom) (t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y)
    (x : (DerivedCategory.homologyFunctor AddCommGrpCat.{1} n).obj (etaleMilnor p Y.hom).obj) :
    derivedLimitEquiv p X.hom n A s hX (derivedLimitPullback p n A s hX f x) =
      etalePullback p n f (derivedLimitEquiv p Y.hom n A t hY x) := by
  let y := (integerCohomology (etaleMilnor p Y.hom).obj n).symm x
  let b := continuousPullback p n A s hX f
  let e := integerCohomology (etaleMilnor p X.hom).obj n
  exact (congrArg (continuousEquiv p X.hom n A s hX) (e.symm_apply_apply (b y))).trans
    (continuousEquiv_natural p n A s t hX hY f b (continuousPi_pullback p n A s hX f) y)

theorem derivedLimitPullback_id (s : Smooth X.hom) (hX : IsProper X.hom) :
    derivedLimitPullback p n A s hX (𝟙 X) = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun x => (derivedLimitEquiv p X.hom n A s hX).injective ?_
  rw [derivedLimitEquiv_natural p n A s s hX hX, etalePullback_id]
  rfl

theorem derivedLimitPullback_comp {Z : Over Base(N)}
    (s : Smooth X.hom) (t : Smooth Y.hom) (u : Smooth Z.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (hZ : IsProper Z.hom)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    derivedLimitPullback p n A s hX (f ≫ g) =
      (derivedLimitPullback p n A s hX f).comp (derivedLimitPullback p n A t hY g) := by
  refine AddMonoidHom.ext fun x => (derivedLimitEquiv p X.hom n A s hX).injective ?_
  rw [AddMonoidHom.comp_apply, derivedLimitEquiv_natural p n A s u hX hZ,
    derivedLimitEquiv_natural p n A s t hX hY, derivedLimitEquiv_natural p n A t u hY hZ,
    etalePullback_comp]
  rfl

end Naturality

end Masullo.Complete.BettiLattices.ProperBeta
