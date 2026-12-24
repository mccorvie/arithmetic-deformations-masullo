module

public import Masullo.PartI.Chapter2.Globalisation.PrimePowerComparisons
public import Masullo.PartI.Chapter3.Periods.BettiPullbacksExact
public import Mathlib.Algebra.Module.TransferInstance

/-!
# The arithmetic cohomology, Laurent extension and intrinsic lattice

Use homology of the map on the completed structure sheaves. The scalar
action on the F side is read through this additive identification. Its
restriction along the Habiro ring is the original action on F sections.
The lattice can be characterized without choosing a comparison to Betti
cohomology.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.BettiLattices
open Masullo.Complete.CrystallineSite PrimePower
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "B(" N ")" => Localization.Away (N : ℤ)
local notation "D(" N ")" => PowerSeries (Localization.Away (N : ℤ))
local notation "L(" N ")" => LaurentSeries (Localization.Away (N : ℤ))
local notation "H[" i "]" => DerivedCategory.Plus.homologyFunctor ((ModuleCat Habiro : Type 1)) i
variable {N : ℕ+} {Y : Scheme.{0}}

/-- The integral module before extending the scalar action. -/
@[expose] def integralF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : ModuleCat.{0} Habiro :=
  let X := smoothScheme g hg
  H[i].obj ((sectionsOfSheaf X).obj (limit (towerF X)))

/-- The additive identification comes from the entire tower of sheaves. -/
@[expose] def integralChange
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : cohomologyHabiro g hg i ≅ integralF g hg i :=
  H[i].mapIso (completedSiteChange (smoothScheme g hg))

/-- The same F cohomology group with the power series action. -/
@[expose] def cohomologyDF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : Type := integralF g hg i

instance instAddCommGroupCohomologyDF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : AddCommGroup (cohomologyDF g hg i) :=
  inferInstanceAs (AddCommGroup (integralF g hg i))

@[expose] def additiveChange
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : cohomologyDF g hg i ≃+ cohomologyD g hg i :=
  (integralChange g hg i).symm.toLinearEquiv.toAddEquiv

instance instModuleCohomologyDF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : Module D(N) (cohomologyDF g hg i) :=
  (additiveChange g hg i).module D(N)

/-- The integral comparison over D. -/
@[expose] def dChange
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : cohomologyD g hg i ≃ₗ[D(N)] cohomologyDF g hg i :=
  ((additiveChange g hg i).linearEquiv D(N)).symm

theorem dChange_apply
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) (x : cohomologyD g hg i) :
    dChange g hg i x = (integralChange g hg i).hom x := by rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The action extends the
given action on the cohomology of the F structure sheaf. -/
theorem cohomologyDF_smul
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) (r : Habiro) (x : integralF g hg i) :
    (habiroToD N r • (show cohomologyDF g hg i from x) : cohomologyDF g hg i) = r • x := by
  apply (dChange g hg i).symm.injective
  exact ((dChange g hg i).symm.map_smul _ _).trans
    ((habiroToD_smul g hg i r _).trans ((integralChange g hg i).inv.hom.map_smul r x).symm)

/-- The Laurent extension on F. -/
@[expose] def QYF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : Type := L(N) ⊗[D(N)] cohomologyDF g hg i

instance instAddCommGroupQYF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : AddCommGroup (QYF g hg i) :=
  inferInstanceAs (AddCommGroup (L(N) ⊗[D(N)] cohomologyDF g hg i))

instance instModuleQYF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : Module L(N) (QYF g hg i) :=
  inferInstanceAs (Module L(N) (L(N) ⊗[D(N)] cohomologyDF g hg i))

instance instModuleDQYF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : Module D(N) (QYF g hg i) :=
  inferInstanceAs (Module D(N) (L(N) ⊗[D(N)] cohomologyDF g hg i))

instance instIsScalarTowerQYF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : IsScalarTower D(N) L(N) (QYF g hg i) :=
  inferInstanceAs (IsScalarTower D(N) L(N) (L(N) ⊗[D(N)] cohomologyDF g hg i))

/-- Change after inverting h. -/
@[expose] def laurentChange
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : QY g hg i ≃ₗ[L(N)] QYF g hg i :=
  LinearEquiv.baseChange D(N) L(N) _ _ (dChange g hg i)

section Torsion

theorem map_torsion_eq {A X Z : Type} [CommRing A] [AddCommGroup X] [AddCommGroup Z]
    [Module A X] [Module A Z] (j : X ≃ₗ[A] Z) :
    (Submodule.torsion A X).map j.toLinearMap = Submodule.torsion A Z := by
  ext z
  rw [Submodule.mem_map, Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hx
    exact ⟨a, (j.map_smul a.val x).symm.trans ((congrArg j ha).trans j.map_zero)⟩
  · rintro ⟨a, ha⟩
    exact ⟨j.symm z, (Submodule.mem_torsion_iff _).mpr
      ⟨a, (j.symm.map_smul a.val z).symm.trans ((congrArg j.symm ha).trans j.symm.map_zero)⟩,
      j.apply_symm_apply z⟩
end Torsion

local notation "freeF[" g "," hg "," i "," N "]" => (QYF g hg i ⧸ Submodule.torsion L(N) (QYF g hg i))

/-- The induced comparison of torsion quotients. -/
@[expose] def torsionQuotientChange
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : QYfree g hg i ≃ₗ[L(N)] freeF[g,hg,i,N] :=
  Submodule.Quotient.equiv _ _ (laurentChange g hg i) (map_torsion_eq _)

/-- The image map defined using the actual F integral representatives. -/
@[expose] def toFreeF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) : cohomologyDF g hg i →ₗ[D(N)] freeF[g,hg,i,N] :=
  (Submodule.mkQ (Submodule.torsion L(N) (QYF g hg i))).restrictScalars D(N) ∘ₗ
    TensorProduct.mk D(N) L(N) (cohomologyDF g hg i) 1

theorem toFreeF_change
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) (x : cohomologyD g hg i) :
    torsionQuotientChange g hg i (toQYfree g hg i x) = toFreeF g hg i (dChange g hg i x) := by
  rfl

/-- Paper: Complete Proposition I.3.5.3.3, p. 105. The submodule
generated by integral classes has exactly the stated F image. -/
theorem latticeImage_change
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) :
    (latticeImage g hg i).map ((torsionQuotientChange g hg i).restrictScalars D(N)).toLinearMap =
      LinearMap.range (toFreeF g hg i) := by
  ext z
  rw [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    exact ⟨_, (toFreeF_change g hg i y).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (dChange g hg i).surjective y
    exact ⟨_, ⟨x, rfl⟩, toFreeF_change g hg i x⟩

section Lattices

private theorem least_map {A X Z : Type} [CommRing A] [AddCommGroup X] [AddCommGroup Z]
    [Module A X] [Module A Z] (j : X ≃ₗ[A] Z) (M L : Submodule A X)
    (h : IsLeast {K : Submodule A X | Module.Free A K ∧ Module.Finite A K ∧ M ≤ K} L) :
    IsLeast {K : Submodule A Z | Module.Free A K ∧ Module.Finite A K ∧
      M.map j.toLinearMap ≤ K} (L.map j.toLinearMap) := by
  obtain ⟨⟨hf, hn, hm⟩, hl⟩ := h
  refine ⟨⟨Module.Free.of_equiv' hf (j.submoduleMap L),
    (Module.Finite.equiv_iff (j.submoduleMap L)).mp hn, Submodule.map_mono hm⟩, ?_⟩
  rintro K ⟨hf', hn', hm'⟩
  apply Submodule.map_le_iff_le_comap.mpr
  apply hl
  rw [Set.mem_ofPred_eq]
  refine ⟨?_, ?_, Submodule.map_le_iff_le_comap.mp hm'⟩
  · rw [Submodule.comap_equiv_eq_map_symm]
    exact Module.Free.of_equiv' hf' (j.symm.submoduleMap K)
  · rw [Submodule.comap_equiv_eq_map_symm]
    exact (Module.Finite.equiv_iff (j.symm.submoduleMap K)).mp hn'

end Lattices

/-- Paper: Complete Proposition I.3.5.3.3, p. 105. Multiplication
takes the canonical lattice to the least finite free D-lattice containing
the actual image of integral F cohomology. -/
theorem canonicalLattice_change
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) (hp : IsProper g) :
    IsLeast {K : Submodule D(N) freeF[g,hg,i,N] | Module.Free D(N) K ∧ Module.Finite D(N) K ∧
      LinearMap.range (toFreeF g hg i) ≤ K}
      ((LambdaQ g hg i hp).map ((torsionQuotientChange g hg i).restrictScalars D(N)).toLinearMap) := by
  rw [← latticeImage_change]
  exact least_map _ _ _ (lambda_intrinsic g hg i hp).2.1

/-- The comparison spaces are identified by precomposition. The target
and its action by postcomposition are unchanged. -/
@[expose] def comparisonsChange
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) :
    (QY g hg i ≃ₗ[L(N)] VY g i) ≃ (QYF g hg i ≃ₗ[L(N)] VY g i) where
  toFun u := (laurentChange g hg i).symm.trans u
  invFun v := (laurentChange g hg i).trans v
  left_inv u := LinearEquiv.ext fun x => congrArg u ((laurentChange g hg i).symm_apply_apply x)
  right_inv v := LinearEquiv.ext fun y => congrArg v ((laurentChange g hg i).apply_symm_apply y)

theorem comparisonsChange_equivariant
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) (u : QY g hg i ≃ₗ[L(N)] VY g i)
    (a : VY g i ≃ₗ[L(N)] VY g i) :
    comparisonsChange g hg i (u.trans a) = (comparisonsChange g hg i u).trans a :=
  LinearEquiv.ext fun _ => rfl

end Masullo.Complete.Globalisation
