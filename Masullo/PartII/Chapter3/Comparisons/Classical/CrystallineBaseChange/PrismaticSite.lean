module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.PrismaticNerve
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.ChaoticCech

/-! Complete Theorem II.3.8.2.1, p. 208, and BS Construction 4.17, p. 42. The derived sections
of the structure sheaf on the flat prismatic site of an affine over a bounded prism (T,(p))
are computed by its Čech–Alexander complex. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.PrismaticPoints

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Simplicial Opposite
open Masullo.Foundations.PrismaticSite LinearCech
attribute [local instance] HasDerivedCategory.standard

universe u

private theorem isNerve_opOp {C : Type (u + 1)} [SmallCategory C] {F : SimplexCategory ⥤ C}
    (hF : ChaoticNerve.IsNerve F) : ChaoticNerve.IsNerve (F ⋙ (opOpEquivalence C).inverse) where
  weak c := (hF.weak c.unop.unop).map fun s => s.op.op
  glue n c v := by
    obtain ⟨g, hg, hu⟩ := hF.glue n c.unop.unop fun i => (v i).unop.unop
    refine ⟨g.op.op, fun i => ?_, fun g' hg' => ?_⟩
    · exact congrArg (fun f => f.op.op) (hg i)
    · exact congrArg (fun f => f.op.op) (hu g'.unop.unop fun i =>
        congrArg (fun f => f.unop.unop) (hg' i))

variable {p : Nat.Primes} [Fact p.val.Prime] (P : BP.{u} p.val)
variable {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

local notation "T" => P.obj.carrier
local notation "H" => P.obj.prism.ideal

/-- Lowering the scalars of the lifted coefficients. -/
private abbrev lower : ModuleCat.{u + 1} (ULift.{u + 1} P.obj.carrier) ⥤ ModuleCat.{u + 1} P.obj.carrier :=
  ModuleCat.restrictScalars.{u + 1} (ULift.ringEquiv.{u, u + 1} (R := P.obj.carrier)).symm.toRingHom

private abbrev homMk {Λ : Type u} [CommRing Λ] (M N : ModuleCat.{u + 1} Λ) (f : M →ₗ[Λ] N) : M ⟶ N :=
  ModuleCat.ofHom f

/-- The coefficients of the nerve, as modules over T. -/
private def coefficients (E : RelativeCech p R) :
    (testDiag P E ⋙ testModules P) ⋙ lower P ≅
      (E.rings ⋙ forget₂ (CommAlgCat.{u} T) (AlgCat.{u} T) ⋙ forget₂ (AlgCat.{u} T) (ModuleCat.{u} T)) ⋙
        ModuleCat.uliftFunctor.{u + 1, u} T :=
  let X := (testDiag P E ⋙ testModules P) ⋙ lower P
  let Y := (E.rings ⋙ forget₂ (CommAlgCat.{u} T) (AlgCat.{u} T) ⋙
    forget₂ (AlgCat.{u} T) (ModuleCat.{u} T)) ⋙ ModuleCat.uliftFunctor.{u + 1, u} T
  have hs (a : SimplexCategory) (t : T) (x : ULift.{u + 1} (E.rings.obj a)) :
      ULift.up (algebraMap T (E.rings.obj a) t * x.down) = t • x :=
    congrArg ULift.up (Algebra.smul_def t x.down).symm
  NatIso.ofComponents (fun a =>
    { hom := homMk (X.obj a) (Y.obj a)
        { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := hs a }
      inv := homMk (Y.obj a) (X.obj a)
        { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun t x => (hs a t x).symm }
      hom_inv_id := rfl
      inv_hom_id := rfl })
    (fun _ => rfl)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208, and BS Construction 4.17, p. 42. Over a
bounded prism (T,(p)) the prismatic cohomology of Spec R, defined by derived sections on the
flat site, is computed by every relative Čech–Alexander diagram of R. -/
theorem site_iso_cech (hc : H = Ideal.span {(p.val : T)}) (E : RelativeCech p R) :
    Nonempty (RGammaDelta P (target P R) ≅
      (ModuleCat.uliftFunctor.{u + 1, u} T).mapDerivedCategory.obj (affineComplex E.rings)) := by
  let W := target P R
  let F := nerve P E hc ⋙ (opOpEquivalence (Pointed P R)).inverse
  have := testSections_iso P
  let e₁ : (testDiagram P).obj (op W) ≅ RGammaDelta P W :=
    @asIso _ _ _ _ _ (NatIso.isIso_app_of_isIso (testSheafification P) (op W))
  obtain ⟨e₂⟩ := ChaoticNerve.derivedLimit_nerve (isNerve_opOp (nerve_isNerve P E hc)) (deltaPre P W)
  obtain ⟨e₃⟩ := derivedCoface_map (lower P) (F ⋙ deltaPre P W)
  let X := E.rings ⋙ forget₂ (CommAlgCat.{u} T) (AlgCat.{u} T) ⋙ forget₂ (AlgCat.{u} T) (ModuleCat.{u} T)
  obtain ⟨e₄⟩ := derivedCoface_map (ModuleCat.uliftFunctor.{u + 1, u} T) X
  let e₅ : derivedCoface ((F ⋙ deltaPre P W) ⋙ lower P) ≅
      derivedCoface (X ⋙ ModuleCat.uliftFunctor.{u + 1, u} T) :=
    DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso
      ((AlgebraicTopology.alternatingCofaceMapComplex _).mapIso (coefficients P E)))
  exact ⟨e₁.symm ≪≫ (lower P).mapDerivedCategory.mapIso e₂ ≪≫ e₃ ≪≫ e₅ ≪≫ e₄.symm⟩

end Masullo.ADIV.PrimeComparison.PrismaticPoints
