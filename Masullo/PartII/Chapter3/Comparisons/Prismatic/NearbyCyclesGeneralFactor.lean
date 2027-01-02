module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralDirect
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicDescent

/-!
# Factoring the actual restriction through finite constants

Complete II.3.8.4.1, p. 211. The factorization already holds on all
formal models, before restricting to the small formal site.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal

open NearbyCoverage NearbyCriterion DerivedCategory ArcTopology AdicConstants

attribute [local instance] HasDerivedCategory.standard

variable (X : PadicFormalTarget P) (o : P.obj.prism.Orientation)
local notation:max "C₀" r:arg => modelCoefficients X ((Subtype.val p) ^ (PNat.val r))
local notation:max "K" r:arg => Functor.obj Q (fixedPresheaf P X r)
local notation "F" => Functor.mapDerivedCategory (formalSheaf X)
local notation "L" => Functor.mapDerivedCategory (analyticPull X)
local notation "G" => Functor.rightDerivedFunctor (genericSections X)
local notation "H" => DerivedCategory.homologyFunctor

section Abstract

private theorem paste {B D : Type*} [Category* B] [Category* D]
    (T : B ⥤ B) (η : 𝟭 B ⟶ T) (U : B ⥤ D) (W : D ⥤ B)
    (ξ : 𝟭 B ⟶ U ⋙ W) {a b : B} (f : a ⟶ b)
    (hf : IsIso (T.map f)) (hu : IsIso (U.map (η.app a))) :
    (η.app b ≫ inv (T.map f)) ≫ (ξ.app (T.obj a) ≫ W.map (inv (U.map (η.app a)))) ≫
        W.map (U.map (η.app a) ≫ U.map (T.map f)) =
      η.app b ≫ ξ.app (T.obj b) := by
  have h : T.map f ≫ ξ.app (T.obj b) = ξ.app (T.obj a) ≫ W.map (U.map (T.map f)) :=
    ξ.naturality _
  rw [assoc, assoc, ← W.map_comp, IsIso.inv_hom_id_assoc, ← h, IsIso.inv_hom_id_assoc]

private theorem square {B : Type*} [Category* B] (T : B ⥤ B) (η : 𝟭 B ⟶ T)
    {a b : B} (f : a ⟶ b) [IsIso (T.map f)] :
    f ≫ η.app b ≫ inv (T.map f) = η.app a := by
  have h : f ≫ η.app b = η.app a ≫ T.map f := η.naturality _
  rw [← assoc, h, assoc, IsIso.hom_inv_id, comp_id]

private theorem step {B : Type*} [Category* B] (T : B ⥤ B) (η : 𝟭 B ⟶ T)
    {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) (s : a ⟶ c) (t : b ⟶ d)
    (h : f ≫ t = s ≫ g) [IsIso (T.map f)] [IsIso (T.map g)] :
    (η.app b ≫ inv (T.map f)) ≫ T.map s = t ≫ η.app d ≫ inv (T.map g) := by
  have k : t ≫ η.app d = η.app b ≫ T.map t := η.naturality _
  rw [← assoc t, k, assoc, assoc]
  congr 1
  rw [IsIso.inv_comp_eq, ← assoc, ← T.map_comp, h, T.map_comp, assoc, IsIso.hom_inv_id, comp_id]

end Abstract

/-- The arc sections of the specified fixed unit are isomorphic. -/
theorem fixedUnit_sections (o : P.obj.prism.Orientation)
    (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    IsIso ((arcSections X).map (fixedUnit P X r)) :=
  (arcSections_isIso_iff X _).mpr (fixedUnit_arc X o hp r)

/-- The actual arc unit on the fixed points, expressed in the
coordinates of the punctured constant complex. -/
@[expose] def fixedToConstants (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    K r ⟶ (arcSections X).obj (C₀ r) :=
  (arcUnit X).app (K r) ≫ inv (I := fixedUnit_sections X o hp r)
    ((arcSections X).map (fixedUnit P X r))

theorem fixedToConstants_one (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    fixedUnit P X r ≫ fixedToConstants X o hp r = (arcUnit X).app (C₀ r) := by
  have := fixedUnit_sections X o hp r
  exact square _ (arcUnit X) (fixedUnit P X r)

theorem fixedToConstants_step (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    fixedToConstants X o hp (r + 1) ≫ (arcSections X).map (modelConstantStep P X r) =
      Q.map (fixedPresheafStep P X r) ≫ fixedToConstants X o hp r := by
  have := fixedUnit_sections X o hp r
  have := fixedUnit_sections X o hp (r + 1)
  exact step _ (arcUnit X) _ _ _ _ (fixedUnit_step P X r)

/-- Paper: Complete II.3.8.4.1, p. 211. On the category of models, the
composite of the two normalized units agrees with the specified
restriction after the analytic identification of coefficients. -/
theorem descentPremap_factor (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    fixedToConstants X o hp r ≫ genericComparison X (p.val ^ r.val) ≫
        (G).map ((L).map ((arcUnit X).app (C₀ r)) ≫
          (analyticRealization X).map (fixedUnit P X r)) =
      descentPremap P X (K r) := by
  exact paste _ (arcUnit X) (L) (G) (genericUnit X) (fixedUnit P X r)
    (fixedUnit_sections X o hp r) (AdicConstants.arcUnit_isIso X (generic_isCocontinuous X) _)

end Masullo.Foundations.PrismaticSite.NearbyAssembly
