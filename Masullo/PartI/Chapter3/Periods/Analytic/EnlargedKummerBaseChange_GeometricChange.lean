module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_AugmentationExtended

/-!
# Derived change of site and refinement

Paper: Complete I.3.5.3.1, p. 102. A map of coefficients and a map of the Čech
diagrams determine the pullback square on sections. Neither is required to be invertible.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale AnalyticSite
open HomologicalComplex ComplexShape AlgebraicTopology FixedCech
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] FixedCech.frameSheafify FixedCech.frameGrothendieck

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (J : GrothendieckTopology C) (K : GrothendieckTopology B)
  (R : Type 1) [CommRing R] (u : C ⥤ B) [u.IsContinuous J K]
  {D : CosimplicialObject Cᵒᵖ} {D' : CosimplicialObject Bᵒᵖ} (τ : D ⋙ u.op ⟶ D')
  {M : Sheaf J (ModuleCat.{1} R)} {N : Sheaf K (ModuleCat.{1} R)}

open Stacks.DerivedFunctor PullbackFinal DerivedCategory

variable [RepresentablyFlat u]

attribute [local instance] limits additive

local notation "Γ" T:max => (sheafToPresheaf T (ModuleCat R) ⋙ lim)
local notation "W" => Functor.sheafPushforwardContinuous u (ModuleCat R : Type 2) J K
local notation "tR" H:max => totalRightDerived H
local notation "S₀" T:max => DerivedCategory.singleFunctor T 0
local notation "γ" L:max => eqToIso (RΓ_def L R)

local notation "ext₀" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 2)
local notation "sℤ" => HomologicalComplex.single (ModuleCat R : Type 2) (ComplexShape.up ℤ) 0

variable {U : C} {V : B}
  (π : ∀ n : ℕ, Fin (n+1) → ((D.obj ⦋n⦌).unop ⟶ U))
  (π' : ∀ n : ℕ, Fin (n+1) → ((D'.obj ⦋n⦌).unop ⟶ V))

theorem extended_ge (D : CosimplicialObject Cᵒᵖ)
    (M : Sheaf J (ModuleCat.{1} R)) (i : ℤ) (hi : i < 0) :
    IsZero (((cech J D R ⋙ (ext₀)).obj M).X i) :=
  ((cech J D R).obj M).isZero_extend_X embeddingUpNat i
    (fun n => by change (n : ℤ) ≠ i; omega)

theorem extended_quasi (h : ∀ n, IsPower (π n)) (hd : faces D π)
    (hu : J.CoversTop (fun _ : Unit => U))
    (M : Sheaf J (ModuleCat.{1} R)) (hi : Injective M) :
    QuasiIso ((extendedAug J R D).app M) :=
  (quasiIso_iff_comp_left ((Functor.isoWhiskerLeft (Γ J) (cechSingleExtend _)).inv.app M) _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr
      (injectiveAugmentation D π J R h hd hu M hi))

theorem push_injective (N : Sheaf K (ModuleCat.{1} R)) (hN : Injective N) :
    Injective ((W).obj N) := by
  have := inverseImageLex J K R u
  exact (u.sheafAdjunctionContinuous (ModuleCat.{1} R) J K).map_injective N hN

private theorem cancel_presentation {A : Type*} [Category* A] {X Y P Q S T : A}
    (f : X ⟶ Y) (a : X ⟶ P) (b : Y ⟶ Q) (e : S ≅ P) (d : T ≅ Q) (v : S ⟶ T)
    (h : f ≫ b = a ≫ e.inv ≫ v ≫ d.hom) :
    f ≫ b ≫ d.inv = (a ≫ e.inv) ≫ v := by
  rw [← Category.assoc, h]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem fromCech_change
    (h : ∀ n, IsPower (π n)) (hd : faces D π) (hu : J.CoversTop (fun _ : Unit => U))
    (h' : ∀ n, IsPower (π' n)) (hd' : faces D' π') (hv : K.CoversTop (fun _ : Unit => V))
    (ρ : M ⟶ (W).obj N) :
    Q.map (extendMap (changeCech J K R u τ ρ) embeddingUpNat) ≫
      fromCech D' π' K R h' hd' hv N =
    fromCech D π J R h hd hu M ≫ sectionsMap J K R u (singlePush W ρ) := by
  have he := derivedComparison_change (cech J D R ⋙ (ext₀)) (cech K D' R ⋙ (ext₀))
    W (Γ J) (Γ K) (extendedAug J R D) (extendedAug K R D') (sectionsChange J K R u).hom
    (Functor.whiskerRight (refineCech K R τ) (ext₀)) (extended_ge J R D) (extended_ge K R D')
    (extended_quasi J R π h hd hu) (extended_quasi K R π' h' hd' hv)
    (push_injective J K R u) ρ (extended_change J K R u τ)
    _ (sections_computes J K R u ρ)
  have step := cancel_presentation _ _ _ ((γ J).app ((S₀ _).obj M))
    ((γ K).app ((S₀ _).obj N)) (sectionsMap J K R u (singlePush W ρ)) he
  unfold fromCech changeCech
  change Q.map ((ext₀).map ((cech J D R).map ρ ≫ (refineCech K R τ).app N)) ≫ _ = _
  erw [(ext₀).map_comp ((cech J D R).map ρ) ((refineCech K R τ).app N)]
  exact step

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
