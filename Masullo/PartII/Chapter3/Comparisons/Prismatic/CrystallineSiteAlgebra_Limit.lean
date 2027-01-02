module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteAlgebra_Values
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Completion by restrictions of crystalline functions

Paper: Complete II.3.8.2.1, p. 208. We take the limit in diagrams of
commutative algebras. Its comparison with the completed PD diagram is
characterized by its evaluations on the actual finite thickenings.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open CrystallineTower CrystallineTower.ChartThickening CrystallineTower.Marked
open CrystallineTower.Coherent CrystallineTower.Finite
attribute [local instance] crystallineBaseFactPrime HasDerivedCategory.standard

universe u

section Completion

variable {R : Type u} [CommRing R] (p : Nat.Primes)
  {D : ℕᵒᵖ ⥤ CommAlgCat.{u} R} (c : Cone D)
local notation "P" => Ideal.span {(p.val : c.pt)}

/-- A complete ring mapping to a tower by quotient maps is its limit.
Compatibility of the quotient coordinates follows from surjectivity. -/
private def completeLimit (hc : IsAdicComplete P c.pt)
    (e : ∀ n : ℕ, D.obj (op n) ≃ (c.pt ⧸ P ^ (n+1)))
    (he : ∀ n x, e n ((c.π.app (op n)).hom x) = Ideal.Quotient.mk (P ^ (n+1)) x) :
    IsLimit c := by
  have : PreservesLimitsOfShape ℕᵒᵖ (forget (CommAlgCat.{u} R)) :=
    inferInstanceAs (PreservesLimitsOfShape ℕᵒᵖ
      ((commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙ Under.forget _ ⋙ forget CommRingCat))
  have := reflectsLimit_of_reflectsIsomorphisms D (forget _)
  apply isLimitOfReflects (forget (CommAlgCat.{u} R))
  refine ((Types.isLimit_iff _).2 fun y hy => ?_).some
  have h (n : ℕ) : Ideal.Quotient.factorPow P (Nat.le_succ (n+1))
      (e (n+1) (y (op (n+1)))) = e n (y (op n)) := by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e (n+1) (y (op (n+1))))
    have hr := (e (n+1)).injective ((he (n+1) x).trans hx)
    rw [← hx]
    have hw : (D.map (stepDown n)).hom (y (op (n+1))) = y (op n) := hy (stepDown n)
    rw [← hr] at hw
    exact (he n x).symm.trans (congrArg (e n)
      ((ConcreteCategory.congr_hom (c.w (stepDown n)) x).symm.trans hw))
  obtain ⟨x, hx⟩ := complete_glue (p := p) hc (fun n => e n (y (op n))) h
  refine ⟨x, fun n => (e n.unop).injective ((he n.unop x).trans (hx n.unop)), ?_⟩
  intro (z : c.pt) hz
  have sep : ∀ z w : c.pt, z - w = 0 → z = w := fun _ _ => sub_eq_zero.mp
  refine sep z x (complete_separated (p := p) hc (z - x) fun n => ?_)
  rw [map_sub, hx, ← he]
  exact sub_eq_zero.mpr (congrArg (e n) (hz (op n)))

end Completion

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "PD" => completedPDAlgebras p N f
local notation "T" => PrecisionData.positiveTower (pdPrecision p N f)
local notation "V" => values p N f

section

local notation "E" => evaluationCone p N f

private def rowLimit (i : Index) :
    IsLimit (((evaluation Index (CommAlgCat.{u} S)).obj i).mapCone (E)) := by
  let e := fun n : ℕ => coordinates p N f (op n) i
  let d := fun n : ℕ => precisionEquiv p N i.1 i.2.len (n+1)
  refine completeLimit p _ (completedPD_complete p i.1 i.2.len)
    (fun n => (e n).symm.toEquiv.trans (d n).toEquiv) ?_
  intro n x
  exact (congrArg (d n) ((e n).symm_apply_apply _)).trans ((d n).apply_symm_apply _)

end

/-- The completed PD algebras form a limit cone of the actual structure
algebras. This holds without choosing a marked family. -/
theorem evaluationLimit : Nonempty (IsLimit (evaluationCone p N f)) :=
  ⟨evaluationJointlyReflectsLimits _ (rowLimit p N f)⟩

/-- The completed site diagram is defined by the limit of the restrictions. -/
@[expose] def sections : Index ⥤ CommAlgCat.{u} S := limit (V)

/-- The canonical isomorphism induced by the evaluations at all precisions. -/
@[expose] def comparison : PD ≅ sections p N f :=
  (evaluationLimit p N f).some.conePointUniqueUpToIso (limit.isLimit (V))

/-- On each projection the comparison is the affine evaluation. -/
theorem comparison_π (n : ℕᵒᵖ) :
    (comparison p N f).hom ≫ limit.π (V) n = evaluateRow p N f n :=
  (evaluationLimit p N f).some.conePointUniqueUpToIso_hom_comp (limit.isLimit (V)) n

/-- Every change of precision is onto, since every function at the lower
precision lifts to the completion. -/
theorem restriction_surjective {m n : ℕᵒᵖ} (t : m ⟶ n) (i : Index) :
    Function.Surjective (((V).map t).app i).hom := by
  intro y
  obtain ⟨x, rfl⟩ := evaluate_surjective p N f n i y
  exact ⟨(evaluate p N f m i).hom x,
    ConcreteCategory.congr_hom (NatTrans.congr_app ((evaluationCone p N f).w t) i) x⟩

local notation "W" => moduleDiagram Index S
local notation "L" => sections p N f

/-- The cone of the site diagram on the modules of the finite PD quotients.
It uses the projections of the limit of sheaf values and affine coordinates. -/
@[expose] def moduleCone : (Functor.const ℕᵒᵖ).obj ((W).obj (L)) ⟶ T :=
  ((W).mapCone (limit.cone (V))).π ≫ (valueModules p N f).inv

/-- The comparison is compatible with the entire cone before deriving. -/
theorem comparison_modules :
    (Functor.const ℕᵒᵖ).map ((W).map (comparison p N f).hom) ≫ moduleCone p N f =
      pdCone p N f := by
  have h : (Functor.const ℕᵒᵖ).map ((W).map (comparison p N f).hom) ≫
      ((W).mapCone (limit.cone (V))).π = ((W).mapCone (evaluationCone p N f)).π :=
    NatTrans.ext (funext fun n => ((W).map_comp _ _).symm.trans
      (congrArg (W).map (comparison_π p N f n)))
  let a := (Functor.const ℕᵒᵖ).map ((W).map (comparison p N f).hom)
  let e := valueModules p N f
  refine (Category.assoc a ((W).mapCone (limit.cone (V))).π e.inv).symm.trans ?_
  refine (congrArg (· ≫ e.inv) (h.trans (evaluationCone_modules p N f))).trans ?_
  exact (Category.assoc _ e.hom e.inv).trans ((congrArg (pdCone p N f ≫ ·)
    e.hom_inv_id).trans (Category.comp_id _))

section

private theorem exact_of_cone_iso {E : Type*} [Category* E] [Abelian E]
    [HasProductsOfShape ℕ E] {X Y : E} {D : ℕᵒᵖ ⥤ E}
    {a : (Functor.const ℕᵒᵖ).obj X ⟶ D} {b : (Functor.const ℕᵒᵖ).obj Y ⟶ D}
    (e : X ≅ Y) (he : (Functor.const ℕᵒᵖ).map e.hom ≫ b = a)
    (h : (ShortComplex.mk _ _ (constant_zero a)).ShortExact) :
    (ShortComplex.mk _ _ (constant_zero b)).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ h
  refine ShortComplex.isoMk e (Iso.refl _) (Iso.refl _) ?_ ?_
  · change e.hom ≫ Pi.lift (fun n : ℕ => b.app (op n)) =
      Pi.lift (fun n : ℕ => a.app (op n)) ≫ 𝟙 _
    rw [Category.comp_id]
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
    exact NatTrans.congr_app he (op n)
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

end

/-- The site limit computes the kernel of the surjective difference map. -/
theorem moduleCone_exact :
    (ShortComplex.mk _ _ (constant_zero (moduleCone p N f))).ShortExact :=
  exact_of_cone_iso ((W).mapIso (comparison p N f)) (comparison_modules p N f)
    (pdCone_exact p N f)

end Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra
