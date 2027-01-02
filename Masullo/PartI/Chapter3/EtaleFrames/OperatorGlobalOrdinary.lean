module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalWitt

/-!
# Local coefficients and the padded Kummer diagram

Paper: Complete I.3.5.3.1, pp. 102–103. For restrictions within the same
atlas, cancel the identity change after transporting to the ordinary Witt
functor. Empty and repeated intersections remain in that functor.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens

open CategoryTheory Limits Opposite AlgebraicTopology
open Masullo.Complete.EInfinity OperatorEmpty.Boundary Masullo.ADI.Scholze
open Principal.Tuple hiding pull pull_id pull_comp
open GlobalComparison PrincipalCech CoverRows
open scoped Simplicial
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Idx" A:max => (Functor.Elements (TupleSupport.labels (Cover.ι (Atlas.cover A))))ᵒᵖ
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "alt" => alternatingCofaceMapComplex V
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor V
local notation "M" B:max => siteAinfModules c B
local notation "N" U:max => Piece.chartNerve c U ⊥

/-- The geometric complexes before extending to integer degrees. -/
@[expose] def localCoefficients (h : ∀ T, Marked.CoverCriterion c T) :
    Factor ⥤ CochainComplex V ℕ :=
  Factor.ordinaryWitt c (Marked.edgeGeometric c h) (fun _ => rfl)

theorem localCoefficients_map (h : ∀ T, Marked.CoverCriterion c T)
    {U W : Factor} (f : U ⟶ W) :
    (localCoefficients c h).map f = (Factor.selected f).wittMap c := by
  apply Factor.ordinaryWitt_map
  intro S T u
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Raised coefficients, with the original padding on the plain Kummer diagram. -/
@[expose] def raisedFactors : Factor ⥤ CochainComplex V ℤ :=
  Factor.charts c ⋙ padded (Marked.edgePlain c) ⋙ BEDecalage.enlarge (Ainf c)

/-- Evaluation of the raised coefficients identifies them with the geometric complexes. -/
@[expose] def raisedIso (h : ∀ T, Marked.CoverCriterion c T) :
    raisedFactors c ≅ localCoefficients c h ⋙ extZ := by
  let G := padded (Marked.edgeGeometric c h) ⋙ extZ
  let F := padded (Marked.edgePlain c) ⋙ BEDecalage.enlarge (Ainf c)
  have hz : IsZero (G.obj .star) := (extZ).map_isZero (padded_zero (Marked.edgeGeometric c h))
  have hq : IsZero (F.obj .star) := ((largeMod (Ainf c)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map_isZero (padded_zero (Marked.edgePlain c))
  let e : WithTerminal.incl ⋙ F ≅ WithTerminal.incl ⋙ G := Marked.edgeEvaluationZ c h
  have hi := @fill_isIso _ _ _ _ F G hz hq e.hom e.isIso_hom
  exact Functor.isoWhiskerLeft (Factor.charts c) (@asIso _ _ _ _ _ hi) ≪≫
    Functor.isoWhiskerRight (Factor.ordinaryWittIso c (Marked.edgeGeometric c h)
      (fun _ => rfl)).symm (extZ)

section

variable {R : smoothZ.FullSubcategory} {U W : Piece R}

private def within (u : Piece.Over (𝟙 R) U W) : U.ambient c ⟶ W.ambient c :=
  Functor.whiskerRight (NatTrans.rightOp (u.nerveRestrict c)) (M R)

private theorem within_eq (u : Piece.Over (𝟙 R) U W) :
    U.ident.ambientChange c ≫ within c u = u.ambientChange c := by
  apply NatTrans.ext
  funext n
  have h := congrArg (fun a => (M R).map (Quiver.Hom.op a))
    (Piece.Over.nerveChange_after c U.ident u (op n))
  erw [op_comp, Functor.map_comp] at h
  change (_ ≫ (M R).map ((U.ident.nerveChange c).app (op n)).op) ≫
    (M R).map ((u.nerveRestrict c).app (op n)).op = _ ≫ _
  erw [Category.assoc, h]
  rfl

private theorem within_square (h : ∀ T, Marked.CoverCriterion c T)
    (u : Piece.Over (𝟙 R) U W) (e : U.ident.wittMap c = 𝟙 _) :
    (alt).map (within c u) ≫ W.toWitt c = U.toWitt c ≫ u.wittMap c := by
  have := U.toWitt_iso c h
  have hi : (alt).map (U.ident.ambientChange c) = 𝟙 _ := by
    erw [← cancel_mono (U.toWitt c), U.ident.toWitt_change, e, Category.id_comp, Category.comp_id]
  have hm := congrArg (alt).map (within_eq c u)
  rw [CategoryTheory.Functor.map_comp, hi, Category.id_comp] at hm
  exact (congrArg (· ≫ W.toWitt c) hm).trans (u.toWitt_change c)

end

/-- Ordinary naturality over one atlas. -/
theorem toWitt_map (h : ∀ T, Marked.CoverCriterion c T)
    {A : Atlas} {i j : Idx A} (u : i ⟶ j) :
    (alt).map (Functor.whiskerRight (NatTrans.rightOp
      ((overMap (A := A) u).nerveRestrict c)) (M A.base)) ≫ (X A j).toWitt c =
    (X A i).toWitt c ≫ (localCoefficients c h).map ((factors A).map u) := by
  rw [localCoefficients_map]
  apply within_square c h (overMap (A := A) u)
  exact (localCoefficients_map c h (𝟙 ((factors A).obj i))).symm.trans
    ((localCoefficients c h).map_id _)

/-- Naturality along the actual refinement map of factors. -/
theorem toWitt_refine (h : ∀ T, Marked.CoverCriterion c T)
    {A B : Atlas} (f : A ⟶ B) (i : Idx B) :
    (alt).map ((overChange f i).ambientChange c) ≫ (X B i).toWitt c =
    (X A ((pull f).obj i)).toWitt c ≫
      (localCoefficients c h).map ((factorChange f).app i) := by
  rw [localCoefficients_map]
  exact (overChange f i).toWitt_change c

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
