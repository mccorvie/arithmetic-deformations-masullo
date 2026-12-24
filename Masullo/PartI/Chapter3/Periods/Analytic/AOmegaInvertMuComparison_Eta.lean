module

public import Masullo.AppendixA.PeriodComparison.GeometricBaseChange.ProEtale
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Strict décalage after inverting the parameter

Paper: Complete, Definition A.7.6.11, p. 595 and Theorem I.3.5.3.2, p. 103.
The two projections below use the pair description before localization.
In particular neither the parameter nor the terms need to be torsion-free.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.InvertMu

open CategoryTheory Masullo.ADI.Scholze
open scoped TensorProduct ChangeOfRings

section

universe u
variable {R : Type u} [CommRing R] (c : R)
  (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away c S]
  (K : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ)

local notation "E" => ModuleCat.extendScalars (algebraMap R S)

/-- The unit used to scale the terms, also in negative degrees. -/
@[expose] def parameter : Sˣ := (IsLocalization.Away.algebraMap_isUnit c :
  IsUnit (algebraMap R S c)).unit

private def first : (etaObj c K).X i ⟶ K.X i :=
  ModuleCat.ofHom ((LinearMap.fst R _ _).comp (etaTerm c K i).subtype)

private def pair : K.X i ⟶ (etaObj c K).X i :=
  ModuleCat.ofHom
    (show K.X i →ₗ[R] etaTerm c K i from
      { toFun := fun x => ⟨(c • x, (K.d i (i + 1)).hom x), map_smul _ _ _,
          congrArg (fun f : K.X i ⟶ K.X (i + 1 + 1) => f.hom x) (K.d_comp_d _ _ _)⟩
        map_add' := fun x y => Subtype.ext (Prod.ext (smul_add c x y) (map_add _ x y))
        map_smul' := fun a x => Subtype.ext (Prod.ext (smul_comm c a x) (map_smul _ a x)) })

private lemma scale (r : S) {M : ModuleCat.{u} R} (x : M) :
    r ⊗ₜ[R,algebraMap R S] (c • x) = (r * (parameter c S : S)) ⊗ₜ[R,algebraMap R S] x := by
  rw [mul_comm]
  let f := algebraMap R S
  let := Module.compHom S f
  exact (TensorProduct.smul_tmul c r x).symm

private lemma cancelScale (j : ℤ) {M : ModuleCat.{u} R} (x : M) :
    ((↑(parameter c S ^ j) * ↑(parameter c S ^ (-(j+1)))) : S) ⊗ₜ[R,algebraMap R S] (c • x) =
      (1 : S) ⊗ₜ[R,algebraMap R S] x := by
  rw [scale c S, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add_one,
    show j + -(j + 1) + 1 = 0 by omega, zpow_zero, Units.val_one]

private def termIso :
    (E).obj ((etaObj c K).X i) ≅ (E).obj (K.X i) where
  hom := (↑(parameter c S ^ i) : S) • (E).map (first c K i)
  inv := (↑(parameter c S ^ (-(i+1))) : S) • (E).map (pair c K i)
  hom_inv_id := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro (z : etaTerm c K i)
    have h : (pair c K i).hom z.val.1 = c • z :=
      Subtype.ext (Prod.ext rfl z.property.1)
    change (↑(parameter c S ^ (-(i+1))) * (↑(parameter c S ^ i) * (1 : S))) ⊗ₜ[R,algebraMap R S]
      ((pair c K i).hom z.val.1) = (1 : S) ⊗ₜ[R,algebraMap R S] z
    rw [h, mul_one, mul_comm]
    exact cancelScale c S i (M := (etaObj c K).X i) z
  inv_hom_id := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (↑(parameter c S ^ i) * (↑(parameter c S ^ (-(i+1))) * (1 : S))) ⊗ₜ[R,algebraMap R S]
      (c • x) = (1 : S) ⊗ₜ[R,algebraMap R S] x
    rw [mul_one, cancelScale]

private lemma comm :
    (termIso c S K i).hom ≫ (E).map (K.d i (i+1)) =
      (E).map ((etaObj c K).d i (i+1)) ≫ (termIso c S K (i+1)).hom := by
  rw [etaObj_d]
  apply ModuleCat.ExtendScalars.hom_ext
  intro (z : etaTerm c K i)
  change (↑(parameter c S ^ i) * (1 : S)) ⊗ₜ[R,algebraMap R S] ((K.d i (i+1)).hom z.val.1) =
    (↑(parameter c S ^ (i+1)) * (1 : S)) ⊗ₜ[R,algebraMap R S] z.val.2
  rw [z.property.1, scale c S, mul_one, mul_one, zpow_add_one, Units.val_mul]

local notation "L" => Functor.mapHomologicalComplex E (ComplexShape.up ℤ)

/-- Paper: Complete, Theorem I.3.5.3.2, p. 103. Strict natural isomorphism
of unbounded cochain complexes after scalar extension away from c. -/
def etaIso : etaComplex c ⋙ L ≅ L :=
  NatIso.ofComponents (fun K =>
    HomologicalComplex.Hom.isoOfComponents (termIso c S K) (by
      rintro j _ rfl
      exact comm c S K j)) (by
        intro K K' f
        apply HomologicalComplex.Hom.ext
        funext j
        apply ModuleCat.ExtendScalars.hom_ext
        intro z
        rfl)

/-- On elementary tensors the comparison uses the first projection. -/
theorem etaIso_hom_tmul (r : S) (z : etaTerm c K i) :
    (((etaIso c S).hom.app K).f i).hom (r ⊗ₜ[R,algebraMap R S] z) =
      (r * ↑(parameter c S ^ i)) ⊗ₜ[R,algebraMap R S] z.val.1 := by
  rw [mul_comm]
  rfl

/-- The inverse remembers the undivided differential. -/
theorem etaIso_inv_tmul (r : S) (x : K.X i) :
    (((etaIso c S).inv.app K).f i).hom (r ⊗ₜ[R,algebraMap R S] x) =
      (r * ↑(parameter c S ^ (-(i+1)))) ⊗ₜ[R,algebraMap R S]
        (⟨(c • x, (K.d i (i+1)).hom x), map_smul _ _ _,
          congrArg (fun f : K.X i ⟶ K.X (i+1+1) => f.hom x)
            (K.d_comp_d _ _ _)⟩ : etaTerm c K i) := by
  rw [mul_comm]
  rfl

end

end Masullo.Foundations.PrismaticSite.AOmega.InvertMu
