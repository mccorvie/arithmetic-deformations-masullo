module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Faces
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Bounded
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Components
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Comparison
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Finite

/-!
# The given change of base chart and simplex
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift AmbientDeRham ChartCech DiagramRoof
open FiniteRoof
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f] [IsProper f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

private theorem retype_mate {R S : Type u} [CommRing R] [CommRing S]
    {L : Type (u+1)} [Category.{u} L]
    {M : L ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
    {P : L ⥤ CochainComplex (ModuleCat.{u} S) ℕ}
    {σ ρ : R →+* S} (e : σ = ρ) (t : M ⟶ P ⋙ AmbientForms.restrict σ) (l : L)
    {B : ModuleCat.{u} R} (k : ℕ) (i : B ⟶ (M.obj l).X k)
    (h : IsIso (mate σ (i ≫ (t.app l).f k))) :
    IsIso (mate ρ (i ≫ ((AlternatingRoof.retype e t).app l).f k)) := by
  subst ρ
  have eq : AlternatingRoof.retype rfl t = t :=
    NatTrans.ext (funext fun j ↦ HomologicalComplex.hom_ext _ _ fun n ↦
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  rw [eq]
  exact h

section Components

variable {W : Chart (fibreStructure f C)} {T : Chart (fibreStructure f D)}
  (t : C ⟶ D) (θ : a ⟶ b)
  (s : ChartSection C a.len n) (v : ChartSection D b.len n)

/-- Restriction to the bundled ring map acts identically on the
underlying elements of the coefficient modules. -/
theorem change_mate
    (h : v.hom.comp (baseChartMap t).toRingHom =
      (baseTruncationMap t θ (le_refl n)).toRingHom.comp s.hom)
    (τ : W ⟶ (transport f t).obj T)
    (he : IsPullback (Spec.map (mixed t τ).pull) T.U.hom W.U.hom (fibreSourceMap f t)) (k : ℕ) :
    IsIso (mate (levelChange t θ n).hom.toRingHom
      (((ordinary f C a n s).map τ).f k ≫
        ((AlternatingRoof.retype (AlternatingRoof.changeRing t θ n)
          (ordinaryChange f t θ s v h)).app T).f k)) := by
  refine retype_mate (AlternatingRoof.changeRing t θ n) (ordinaryChange f t θ s v h) T k
    (((ordinary f C a n s).map τ).f k) ?_
  exact mixed_mate t θ (le_refl n) s v h τ he k

end Components

private theorem change_of_finite (t : C ⟶ D) (θ : a ⟶ b)
    (s : ChartSection C a.len n) (v : ChartSection D b.len n)
    (h : v.hom.comp (baseChartMap t).toRingHom =
      (baseTruncationMap t θ (le_refl n)).toRingHom.comp s.hom)
    {J : Type u} [PartialOrder J] [Finite J]
    (Z : J ⥤ Chart (fibreStructure f C)) (V : J ⥤ Chart (fibreStructure f D))
    (α : Z ⟶ V ⋙ transport f t)
    (hs : IsIso (pull Z (plus (ordinary f C a n s))))
    (ht : IsIso (pull V (plus (ordinary f D b n v))))
    (he : ∀ j, IsPullback (Spec.map (mixed (T := V.obj j) t (α.app j)).pull)
      (V.obj j).U.hom (Z.obj j).U.hom (fibreSourceMap f t)) :
    IsIso (scalarTranspose (levelChange t θ n).hom.toRingHom (change f t θ s v h).hom) := by
  have hf : BoundedFlat (VerticalTotal.degreewise.obj (Z ⋙ ordinary f C a n s)) :=
    bounded_level f Z a s
  exact arrow_transpose (levelChange t θ n).hom.toRingHom
    (X := ordinary f C a n s) (Y := ordinary f D b n v)
    (w := transport f t) (Z := Z) (V := V) α
    (AlternatingRoof.retype (AlternatingRoof.changeRing t θ n) (ordinaryChange f t θ s v h))
    hs ht
    hf
    (fun k j ↦ change_mate f (T := V.obj j) t θ s v h (α.app j) (he j) k)

/-- Paper: Complete II.3.5.2.2, pp. 189–190. For any compatible sections
the map on ordinary derived sections is a base-change isomorphism. -/
theorem change_isIso (t : C ⟶ D) (θ : a ⟶ b)
    (s : ChartSection C a.len n) (v : ChartSection D b.len n)
    (h : v.hom.comp (baseChartMap t).toRingHom =
      (baseTruncationMap t θ (le_refl n)).toRingHom.comp s.hom) :
    IsIso (scalarTranspose (levelChange t θ n).hom.toRingHom (change f t θ s v h).hom) := by
  obtain ⟨I, hI, U, Z, V, α, hc, hd, hz, hv, he⟩ := paired_cover f t
  exact change_of_finite f t θ s v h Z V α
    (forms_restriction Z a s U hc (fun j ↦ (hz j).1) (fun j ↦ (hz j).2))
    (forms_restriction V b v (fun i ↦ fibreSourceMap f t ⁻¹ᵁ U i) hd
      (fun j ↦ (hv j).1) (fun j ↦ (hv j).2))
    he

/-- Paper: Complete II.3.5.2.2, p. 190. Invertibility of the transpose
of the specified order-one change of base chart and simplex. -/
theorem baseChange_isIso (t : C ⟶ D) (θ : a ⟶ b) :
    IsIso (scalarTranspose (levelChange t θ 1).hom.toRingHom (rowBaseChange f t θ 1).hom) := by
  obtain ⟨s⟩ := nonempty_chartSection C a.len 1
  obtain ⟨v⟩ := nonempty_chartSection D b.len 1
  exact (baseChange_iff f t θ s v).mpr (change_isIso f t θ s v (AmbientChange.one_square θ t s v))

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
