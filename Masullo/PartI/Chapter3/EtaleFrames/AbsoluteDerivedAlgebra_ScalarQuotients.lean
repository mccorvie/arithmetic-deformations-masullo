module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Reduction
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Tower
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Algebra

/-!
# Comparing all power quotients under scalar restriction

Paper: Complete I.3.5.1.1, p. 98. A semilinear comparison regular on
both sides and bijective modulo the parameter gives an isomorphism of
the actual power quotients, as algebras over the original base.
-/

public section
noncomputable section

namespace Masullo.ADII.Hab.Reduction

open CategoryTheory
variable {R : Type} [CommRing R] {M N : ModuleCat.{0} R} {r : R} {f : M ⟶ N}

/-- Lift the reduction criterion to each power, by successive division. -/
theorem power (h : Reduction r f) (n : ℕ) : Reduction (r ^ n) f := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨fun x y e => by simpa only [one_smul] using e,
      fun x y e => by simpa only [one_smul] using e,
      fun y => ⟨0, _, (one_smul R (y - f 0)).symm⟩,
      fun x _ _ => ⟨x, (one_smul R x).symm⟩⟩
  | succ n ih =>
    rw [pow_succ']
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y e
      dsimp only at e
      rw [mul_smul, mul_smul] at e
      exact ih.left (h.left e)
    · intro x y e
      dsimp only at e
      rw [mul_smul, mul_smul] at e
      exact ih.right (h.right e)
    · intro y
      obtain ⟨x, z, hx⟩ := h.lift y
      obtain ⟨u, v, hu⟩ := ih.lift z
      refine ⟨x + r • u, v, ?_⟩
      rw [map_add, map_smul, ← sub_sub, hx, ← smul_sub, hu, mul_smul]
    · intro x y e
      rw [mul_smul] at e
      obtain ⟨a, rfl⟩ := h.kernel _ _ e
      rw [map_smul] at e
      obtain ⟨z, rfl⟩ := ih.kernel _ _ (h.right e)
      exact ⟨z, (mul_smul r _ _).symm⟩

end Masullo.ADII.Hab.Reduction

namespace Masullo.Complete.EInfinity.PrincipalTower

open CategoryTheory Masullo.ADII.Hab Masullo.ADII.Scholze.RelativeTotal
variable {R B : Type} [CommRing R] [CommRing B] (ρ : R →+* B) (r : R)
  {X : CommAlgCat.{0} R} {Y : CommAlgCat.{0} B}

local notation "U" => restrictAlgebras ρ
local notation "L" => algebraModules R
local notation "qY" n:max => (Functor.obj U (quotient (ρ r) n Y) : CommAlgCat R)

variable (f : X ⟶ (restrictAlgebras ρ).obj Y)

theorem scalar_zero (n : ℕ) (x : (U).obj Y) :
    ((U).map (project (ρ r) n Y)).hom x = 0 ↔ ∃ y : (U).obj Y, (r ^ n) • y = x := by
  change (project (ρ r) n Y).hom x = 0 ↔ _
  erw [project_zero (ρ r) n Y (show Y from x)]
  refine exists_congr fun y => ?_
  simp only [Algebra.smul_def]
  rw [← map_pow]
  rfl

theorem scalar_kills (n : ℕ) (x : X) (hx : x ∈ ideal r n X) :
    ((U).map (project (ρ r) n Y)).hom (f.hom x) = 0 := by
  rw [ideal, Ideal.mem_span_singleton] at hx
  obtain ⟨a, rfl⟩ := hx
  apply (scalar_zero ρ r n (f.hom _)).mpr
  refine ⟨f.hom a, ?_⟩
  rw [← Algebra.smul_def, map_smul]

/-- The canonical quotient map on both sides of scalar restriction. -/
def scalarMap (n : ℕ) : quotient r n X ⟶ qY n :=
  ConcreteCategory.ofHom (C := CommAlgCat R) (show (X ⧸ ideal r n X) →ₐ[R] ↑(qY n) from
    Ideal.Quotient.liftₐ (ideal r n X) (((U).map (project (ρ r) n Y)).hom.comp f.hom)
    (scalar_kills ρ r f n))

theorem scalarMap_project (n : ℕ) :
    project r n X ≫ scalarMap ρ r f n = f ≫ (U).map (project (ρ r) n Y) :=
  CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)


theorem scalarMap_apply (n : ℕ) (x : X) :
    (scalarMap ρ r f n).hom ((project r n X).hom x) =
      ((U).map (project (ρ r) n Y)).hom (f.hom x) :=
  ConcreteCategory.congr_hom (scalarMap_project ρ r f n) x

/-- Bijectivity is proved on representatives, using the same power on
both sides and lifting via the known reduction at the first power. -/
theorem scalarMap_iso (e : Reduction r ((L).map f)) (n : ℕ) :
    IsIso (scalarMap ρ r f n) := by
  have en := e.power n
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (scalarMap ρ r f n).hom
  constructor
  · suffices h : ∀ z, (scalarMap ρ r f n).hom z = 0 → z = 0 from
      fun x y eq => sub_eq_zero.mp (h (x-y) (by rw [map_sub, eq, sub_self]))
    intro z hz
    obtain ⟨x, rfl⟩ := project_surj r n X z
    rw [scalarMap_apply, scalar_zero] at hz
    obtain ⟨y, hy⟩ := hz
    obtain ⟨w, hw⟩ := en.kernel x y hy.symm
    exact (project_zero r n X x).mpr ⟨w, hw.symm⟩
  · intro z
    obtain ⟨y, rfl⟩ := project_surj (ρ r) n Y z
    obtain ⟨x, a, hx⟩ := en.lift y
    refine ⟨(project r n X).hom x, ?_⟩
    erw [scalarMap_apply ρ r f n x]
    change ((U).map (project (ρ r) n Y)).hom (f.hom x) =
      ((U).map (project (ρ r) n Y)).hom y
    apply Eq.symm
    erw [← sub_eq_zero, ← map_sub ((U).map (project (ρ r) n Y)).hom
      (show (U).obj Y from y) (f.hom x), scalar_zero ρ r n]
    exact ⟨a, hx.symm⟩

/-- Naturality in a commutative square of algebra maps at possibly
different precisions on its two vertical sides. -/
theorem scalarMap_natural {X' : CommAlgCat.{0} R} {Y' : CommAlgCat.{0} B}
    (f' : X' ⟶ (U).obj Y') {n m : ℕ} (h : m ≤ n)
    (u : X ⟶ X') (v : Y ⟶ Y') (w : u ≫ f' = f ≫ (U).map v) :
    change r h u ≫ scalarMap ρ r f' m =
      scalarMap ρ r f n ≫ (U).map (change (ρ r) h v) := by
  apply project_ext
  rw [← Category.assoc, project_change, Category.assoc, scalarMap_project, ← Category.assoc, w,
    Category.assoc, ← Functor.map_comp, ← project_change (ρ r) h v, Functor.map_comp,
    ← Category.assoc (project r n X), scalarMap_project, Category.assoc]

end Masullo.Complete.EInfinity.PrincipalTower
