module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Milnor
public import Masullo.PartII.Chapter3.Relative.EtaleMixedAlternatingRoof_Derived

/-!
# The tower of crystalline nerves over the completed PD base
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift
open StacksDraft.Perfect (IsPerfect isPerfect_of_iso)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

open Pretriangulated
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
attribute [local instance 2000] instHasLimitsModule

section

variable {R : Type u} [CommRing R] {S : ℕ → Type u} [∀ n, CommRing (S n)]
variable {K : Type (u+1)} [Category.{u} K] [EssentiallySmall.{u} K]
variable {σ : ∀ n, R →+* S n} {τ : ∀ n, S (n + 1) →+* S n}
variable {L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
variable {M : ∀ n, CochainComplex.Plus (K ⥤ ModuleCat.{u} (S n))}

private theorem tower_milnor (h : ∀ n, (τ n).comp (σ (n + 1)) = σ n)
    {s : ∀ n, (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram (σ n) K).mapCochainComplexPlus.obj (M n)}
    {t : ∀ n, (pullDiagram (𝟭 K) (S (n + 1))).mapCochainComplexPlus.obj (M (n + 1)) ⟶
      (restrictDiagram (τ n) K).mapCochainComplexPlus.obj (M n)} (hL : IsTowerLimit s t) :
    Milnor (towerTerm σ M)
      (fun n ↦ (ModuleCat.restrictScalars (σ (n+1))).mapDerivedCategory.map
        (derivedChange (t n)).hom ≫ (restrictComp _ _ _ (h n)).hom.app _)
      ((derivedLimit R K).obj (Plus.Q.obj L)).obj (fun n ↦ (derivedChange (s n)).hom) := by
  have : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} R)) :=
    have := moduleCat_hasExactLimitsOfShape_discrete.{u} R ℕ
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  obtain ⟨δ, hT⟩ := exists_tower_triangle h hL
  refine ⟨_, Pi.π (towerTerm σ M), _, _, δ, ⟨productIsProduct _⟩,
    fun n ↦ Pi.lift_comp_π _ n, fun n ↦ ?_, hT⟩
  refine (Pi.lift_comp_π _ n).trans ?_
  exact congrArg (fun g ↦ Pi.π (towerTerm σ M) n - Pi.π (towerTerm σ M) (n+1) ≫ g)
    (congrArg (_ ≫ ·) (scalarTriangle_eq _ _ _ _ _))

end

variable (C a)

local notation "res(" σ ")" => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)
local notation "π(" n ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (ringProjection f C a (Nat.succPNat n)))
local notation "τ(" n ")" =>
  AlgHom.toRingHom (CommAlgCat.Hom.hom (levelMap C a (succ_le (Nat.le_succ n))))

/-- The completed PD base acts on each row through the canonical projection. -/
@[expose] def restrictedRow (n : ℕ) : DerivedCategory (ModuleCat.{u} (specialRing f C a)) :=
  res(π(n)).obj (rowComplex f C a n.succPNat).obj

theorem projection_comp (n : ℕ) : (τ(n)).comp (π(n+1)) = π(n) :=
  towerMap_comp (ringCone f C a) n

/-- One step of the tower after restriction to the common base. -/
@[expose] def restrictedStep (n : ℕ) : restrictedRow f C a (n+1) ⟶ restrictedRow f C a n :=
  res(π(n+1)).map (rowTransition f C a (succ_le (Nat.le_succ n))).hom ≫
    (restrictComp _ _ _ (projection_comp f C a n)).hom.app _

/-- Paper: Complete (II.3.5.2.7), p. 189. The special complex is the
homotopy inverse limit with projections the actual row reductions. -/
theorem special_milnor :
    Milnor (restrictedRow f C a) (restrictedStep f C a) (specialComplex f C a).obj
      (fun n ↦ (rowReduction f C a n.succPNat).hom) := by
  exact tower_milnor (M := fun n ↦ rowTotalization f C a n.succPNat)
    (projection_comp f C a) (rows_isTowerLimit (f := f) C a)

/-- Derived sections on the diagram of small crystalline Čech–Alexander
complexes over all fibre charts at a fixed base order. -/
@[expose] def nerveSections (n : ℕ+) : Plus (ModuleCat.{u} (levelRing C a n)) :=
  DiagramRoof.sections (DiagramRoof.plus (AlternatingRoof.diagram f C a n))

/-- Restriction to the completed PD base, with the tower numbered from zero. -/
@[expose] def restrictedNerve (n : ℕ) : DerivedCategory (ModuleCat.{u} (specialRing f C a)) :=
  res(π(n)).obj (nerveSections f C a n.succPNat).obj

/-- The actual reduction of the alternating nerve from one factorial order to the next. -/
@[expose] def nerveStep (n : ℕ) : restrictedNerve f C a (n+1) ⟶ restrictedNerve f C a n :=
  res(π(n+1)).map (DiagramRoof.arrow (X := AlternatingRoof.diagram f C a (n+1).succPNat)
    (U := AlternatingRoof.diagram f C a n.succPNat) (𝟭 _) (τ(n))
    (AlternatingRoof.down f C a (succ_le (Nat.le_succ n)))).hom ≫
      (restrictComp _ _ _ (projection_comp f C a n)).hom.app _

/-- Comparison between the normalized row and crystalline nerve over the limit ring. -/
@[expose] def nerveIso (n : ℕ) : restrictedRow f C a n ≅ restrictedNerve f C a n :=
  res(π(n)).mapIso (Plus.ι.mapIso (AlternatingRoof.rowIso f C a n.succPNat))

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
