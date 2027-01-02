module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Coefficients
public import StacksFrontier.AlgebraicGeometry.DeRham.Complex.AffineOpenDeRhamComplexIso
public import StacksFrontier.AlgebraicGeometry.DeRham.Complex.AffineOpenDeRhamRestriction

/-!
# Linear comparison of affine forms with sections of relative forms
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmallSections

open CategoryTheory Limits Opposite AlgebraicGeometry
open KaehlerDifferential
open KaehlerDifferential (deRhamComplex)

universe u

open Stacks.AlgebraicGeometry AffineOpenDeRham
open AlgebraicGeometry.DeRhamKatzOdaCech

section

variable {D : Type u} [CommRing D] {K L : CochainComplex (ModuleCat.{u} D) ℕ}

local notation "F" => CategoryTheory.Functor.mapHomologicalComplex
  (forget₂ (ModuleCat D) AddCommGrpCat) (ComplexShape.up ℕ)

/-- Lift a comparison of abelian groups by checking just scalar multiplication. -/
@[expose] def liftIso (e : (F).obj K ≅ (F).obj L)
    (h : ∀ (k : ℕ) (a : D) (x : K.X k), e.hom.f k (a • x) = a • (show L.X k from e.hom.f k x)) :
    K ≅ L :=
  HomologicalComplex.Hom.isoOfComponents (fun k ↦ LinearEquiv.toModuleIso
    (show K.X k ≃ₗ[D] L.X k from
      { toFun := e.hom.f k
        invFun := e.inv.f k
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := h k
        left_inv := fun x ↦ Iso.hom_inv_id_apply ((HomologicalComplex.eval _ _ k).mapIso e) x
        right_inv := fun x ↦ Iso.inv_hom_id_apply ((HomologicalComplex.eval _ _ k).mapIso e) x }))
    (fun i j _ ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      ConcreteCategory.congr_hom (e.hom.comm i j) x))

theorem liftIso_apply (e : (F).obj K ≅ (F).obj L)
    (h : ∀ (k : ℕ) (a : D) (x : K.X k), e.hom.f k (a • x) = a • (show L.X k from e.hom.f k x))
    (k : ℕ) (x : K.X k) : (liftIso e h).hom.f k x = e.hom.f k x := rfl

end

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (q : X ⟶ Spec A)
  {W V : X.Opens}

local notation "E(" U ")" => (le_top : U ≤ (⊤ : X.Opens))
local notation "φ(" U ")" => Scheme.Hom.appLE q ⊤ U E(U)

/-- The nonnegative complex of sections with its affine coefficient action. -/
@[expose] def openComplex (W : X.Opens) : CochainComplex (ModuleCat.{u} A) ℕ :=
  ((onOpen (coeff q) W).mapHomologicalComplex (.up ℕ)).obj q.deRhamComplex

/-- Ordinary forms over the rings of sections, restricted to the base ring. -/
@[expose] def ringComplex (W : X.Opens) : CochainComplex (ModuleCat.{u} A) ℕ :=
  ((ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom).mapHomologicalComplex (.up ℕ)).obj
    (AffineDifferentialsIso.ringDeRhamComplex φ(W))

/-- Scalars on geometric sections act through the structure morphism. -/
theorem open_smul (W : X.Opens) (k : ℕ) (a : A) (x : (openComplex q W).X k) :
    a • x = φ(W) ((Scheme.ΓSpecIso A).inv.hom a) •
      (show Γ(Scheme.Hom.relativeDifferentialForms q (k : ℤ), W) from x) := by
  change (show Γ(X, W) from (inverseImageStructureMap q).hom.app (op W)
    ((baseSheaf q).obj.map (homOfLE (le_top : W ≤ ⊤)).op
      (Scheme.Hom.inverseImageGlobalSections q ((Scheme.ΓSpecIso A).inv.hom a)))) •
        (show Γ(Scheme.Hom.relativeDifferentialForms q (k : ℤ), W) from x) = _
  rw [Scheme.Hom.inverseImageStructureMap_app_map_inverseImageGlobalSections]

/-- The affine comparison on terms is linear over the original base. -/
theorem forms_smul (hW : IsAffineOpen W) (k : ℕ) (a : A) (x : (ringComplex q W).X k) :
    (formsSectionsIso q hW (isAffineOpen_top _) E(W) k).inv (a • x) =
      a • (show (openComplex q W).X k from
        (formsSectionsIso q hW (isAffineOpen_top _) E(W) k).inv x) := by
  let := φ(W).hom.toAlgebra
  have h : a • x = φ(W) ((Scheme.ΓSpecIso A).inv.hom a) •
      (show ⋀[Γ(X, W)]^k (KaehlerDifferential Γ(Spec A, ⊤) Γ(X, W)) from x) :=
    (IsScalarTower.algebraMap_smul Γ(X, W) ((Scheme.ΓSpecIso A).inv.hom a)
      (show ⋀[Γ(X, W)]^k (KaehlerDifferential Γ(Spec A, ⊤) Γ(X, W)) from x)).symm
  rw [h, open_smul]
  exact map_smul _ _ _

/-- The comparison intertwines the two differentials. -/
@[expose] def formsIso (hW : IsAffineOpen W) : ringComplex q W ≅ openComplex q W :=
  liftIso (K := ringComplex q W) (L := openComplex q W)
    (deRhamSectionsAbComplexIso q hW (isAffineOpen_top _) E(W)) (forms_smul q hW)

theorem term_apply (hW : IsAffineOpen W) (k : ℕ) (x : (ringComplex q W).X k) :
    ((formsIso q hW).hom.f k).hom x =
      (formsSectionsIso q hW (isAffineOpen_top _) E(W) k).inv.hom x := by
  unfold formsIso
  rw [show ((liftIso (K := ringComplex q W) (L := openComplex q W)
    (deRhamSectionsAbComplexIso q hW (isAffineOpen_top _) E(W)) (forms_smul q hW)).hom.f k).hom x =
      ((deRhamSectionsAbComplexIso q hW (isAffineOpen_top _) E(W)).hom.f k).hom x from
    liftIso_apply (K := ringComplex q W) (L := openComplex q W)
      (deRhamSectionsAbComplexIso q hW (isAffineOpen_top _) E(W)) (forms_smul q hW) k x]
  exact deRhamSectionsAbComplexIso_hom_f_apply q hW (isAffineOpen_top _) E(W) k x

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
