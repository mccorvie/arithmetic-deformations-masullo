module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRoots
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SimplexEdgesMap
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.CobarHomotopyTotal

/-!
# The cobar homotopy on a whole diagram of rooted tests
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂ Opposite Simplicial
open Masullo.Foundations.PrismaticSite Masullo.Roos SiteSquare Preadditive
open CrystallineTower.Finite
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F upN

section
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasCountableCoproducts A] [HasCountableCoproducts B]
  (U : A ⥤ B) [U.Additive] [PreservesFiniteColimits U]
  {K : HomologicalComplex₂ A upN upN} {L : HomologicalComplex₂ B upN upN}
  (v : TotalMap.mapBicomplex U K ⟶ L)

attribute [local instance] SimplexEdges.preserve_fibre

/-- Apply a comparison in both indices to a total complex after changing coefficients. -/
@[expose] def through : (mc U).obj (K.total upN) ⟶ L.total upN :=
  (TotalMap.totalIso (c₁₂ := upN) U K).inv ≫ total.map v upN

theorem through_ι (q n k : ℕ) (h : q + n = k) :
    U.map (K.ιTotal upN q n k h) ≫ (through U v).f k =
      (v.f q).f n ≫ L.ιTotal upN q n k h := by
  have hι : (TotalMap.mapBicomplex U K).ιTotal upN q n k h ≫
      (TotalMap.totalIso (c₁₂ := upN) U K).hom.f k = U.map (K.ιTotal upN q n k h) :=
    TotalMap.ι_totalMapf U K k q n h
  rw [← hι, through, Category.assoc, ← comp_f, Iso.hom_inv_id_assoc, ιTotal_map]

end

universe u

namespace Placement

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {J : Type (u + 1)} [SmallCategory J]
  {V : J ⥤ (PadicFormalTarget P)ᵒᵖ}
  {D : J ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier)}
  {F : FrameFamily V D} {X : PadicFormalTarget P}
  {c : (Functor.const J).obj (op X) ⟶ V}
  (T : Placement F c)
  (M : (Site P X)ᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} P.obj.carrier))
local notation "R" => P.obj.carrier
local notation "U" => low R ⋙ Functor.const J
local notation "Z₀" => complexFunctor.obj M
local notation "B₀" => T.double M

local instance rootConstAdditive (A : Type u) [CommRing A] :
    (Functor.const J (C := ModuleCat.{u+1} A)).Additive := ⟨by intros; rfl⟩

local instance loweredColimits (A : Type u) [CommRing A] :
    PreservesFiniteColimits (low A ⋙ Functor.const J) := by
  let σ := (ULift.ringEquiv : ULift.{u+1} A ≃+* A).symm.toRingHom
  have : (low A).IsLeftAdjoint := (ModuleCat.restrictCoextendScalarsAdj.{u+1} σ).isLeftAdjoint
  apply preservesFiniteColimits_of_evaluation
  intro j
  exact inferInstanceAs (PreservesFiniteColimits (low A))

/-- Edge induced by the cone of evaluations on the ambient cobar resolution. -/
@[expose] def horizontal :
    (mc U).obj Z₀ ⟶ (B₀).total upN :=
  (mc U).map (CobarHomotopy.limitEdge M) ≫ through (U)
    (K := CobarHomotopy.bicomplex M) (T.doubleRestriction M)

theorem horizontal_f (q : ℕ) :
    (T.horizontal M).f q =
      (U).map (CobarHomotopy.cone M q) ≫ (T.restriction.app (cbObj M q)).f 0 ≫
        (B₀).ιTotal upN q 0 q rfl := by
  erw [horizontal, comp_f, Functor.mapHomologicalComplex_map_f, CobarHomotopy.limitEdge_f,
    CobarHomotopy.incl, Functor.map_comp, Category.assoc, through_ι]
  rfl

private theorem killed :
    T.rooted.map (cbAug M) ≫ (B₀).d 0 1 = 0 := by
  have h := (cobarι M).comm 0 1
  erw [single_obj_d, zero_comp] at h
  have e : (cobarι M).f 0 = cbAug M := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  change T.rooted.map (cbAug M) ≫ T.rooted.map ((cobar M).d 0 1) = 0
  erw [← e, ← Functor.map_comp, h, Functor.map_zero]

/-- The coefficient edge from ordinary rooted cochains. -/
@[expose] def vertical :
    T.rooted.obj M ⟶ (B₀).total upN :=
  CochainComplex.ofHom
    (fun n => (T.rooted.map (cbAug M)).f n ≫ (B₀).ιTotal upN 0 n n (Nat.zero_add _))
    (fun n => by
      symm
      erw [Category.assoc, SimplexEdges.summand_d _ 0 n n (Nat.zero_add _) (by omega)
        (Nat.zero_add _), pow_zero, one_smul, comp_add, ← Category.assoc,
        ← comp_f, killed T M, zero_f, zero_comp, zero_add, ← Category.assoc]
      exact (congrArg (· ≫ _) ((T.rooted.map (cbAug M)).comm n (n+1))).trans (Category.assoc _ _ _))

theorem vertical_f (n : ℕ) :
    (T.vertical M).f n = (T.rooted.map (cbAug M)).f n ≫
      (B₀).ιTotal upN 0 n n (Nat.zero_add _) := rfl

private theorem aug_vertical :
    (mc U).map (CobarHomotopy.augEdge M) ≫ through (U)
        (K := CobarHomotopy.bicomplex M) (T.doubleRestriction M) =
      T.restriction.app M ≫ T.vertical M := by
  ext n : 1
  erw [comp_f, Functor.mapHomologicalComplex_map_f, CobarHomotopy.augEdge_f,
    CobarHomotopy.incl, Functor.map_comp, Category.assoc, through_ι, comp_f, vertical_f,
    ← Category.assoc, ← Category.assoc, CobarHomotopy.aug_def]
  exact congrArg (· ≫ _) (congrArg (fun a => a.f n) (T.restriction.naturality (cbAug M)))

/-- Paper: Complete II.3.8.2.1, p. 208. The universal signed cobar homotopy
descends simultaneously to all charts and all changes of root. -/
theorem edges_homotopic :
    Nonempty (Homotopy (T.horizontal M) (T.restriction.app M ≫ T.vertical M)) := by
  erw [← aug_vertical T M]
  exact ⟨((U).mapHomotopy (CobarHomotopy.homotopy M)).compRight _⟩

end Placement
end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
