module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_GluedAgreement
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticModelGluing

/-!
# Restriction to the completed model chart

Paper: Complete I.3.5.3.2, pp. 103–104. We compute restriction along the
completed chart after identifying the proper generic fibre with its
analytification. For an affine open the bounded chart itself is an object
of the small analytic site.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.GluedAgreement

open CategoryTheory Opposite TauCeti
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open Masullo.Complete.BettiLattices ProperBeta ProperBetaBMS57 AOmega.InvertMu
open AnalyticModel IntegralEtale
open AlgebraicGeometry (Scheme Spec Smooth IsProper IsOpenImmersion)
open scoped NormedField Valued TensorProduct

attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Bounded

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (A : smoothZ.FullSubcategory)

private def singleCover : SchemeCover (genericStructure c A) where
  I := Unit
  U _ := { A := (Period.coordinates c A).D, j := 𝟙 _, base_eq := Category.id_comp _,
           P := (Period.coordinates c A).P }
  cover x := ⟨(), x, rfl⟩

private theorem point_eval :
    fibrePoint c A = (Period.coordinates c A).P.eval 0 (B := fibreTest c A)
      (Period.coordinates c A).iso.inv := by
  change fibrePoint c A =
    (Test.pull (B := fibreTest c A) (Period.coordinates c A).iso.inv).toRingHom.comp
      ((Period.coordinates c A).P.point 0)
  let X := Period.coordinates c A
  let S := 𝒪[c.C] ⊗[ℤ] A.obj
  refine IsLocalization.ringHom_ext (Submonoid.powers (p.val : S)) (RingHom.ext fun x => ?_)
  rw [RingHom.comp_apply, fibrePoint_apply,
    RingHom.comp_apply, RingHom.comp_apply, ← X.iso_apply]
  have h := Test.pull_comp (B := fibreTest c A) X.iso.inv X.iso.hom
  have e : X.iso.inv ≫ X.iso.hom = 𝟙 (fibreTest c A).space := X.iso.inv_hom_id
  have he := congrArg Huber.Pair.Hom.toRingHom h
  erw [e, Test.pull_id, Huber.Pair.Hom.toRingHom_comp] at he
  exact DFunLike.congr_fun he _

private theorem eval_identity (B : Test) :
    evalAt (𝟙 B.space) ≫ Spec.map (testFunctions B).inv = 𝟙 _ := by
  rw [evalAt_functions, Test.pull_id]
  exact AlgebraicGeometry.Spec.map_id _

private theorem bounded_open :
    PreAdicSpace.IsOpenImmersion (fibreChart c A (singleCover c A)).hom := by
  let B := fibreTest c A
  let D := singleCover c A
  let X := Period.coordinates c A
  let u : B.space ⟶ X.P.affine := X.iso.inv ≫ X.P.incl 0
  let m : B.space ⟶ D.space := ObjectProperty.homMk (u.hom ≫ D.atlas.incl ())
  have h : Agrees D m (Spec.map (testFunctions B).inv ≫ sp (fibrePoint c A)) := by
    intro x
    refine ⟨B, 𝟙 _, (), u.hom, inferInstanceAs (PreAdicSpace.IsOpenImmersion (𝟙 B.space.obj)),
      ⟨x, rfl⟩, Category.id_comp _, ?_⟩
    rw [← Category.assoc, eval_identity, Category.id_comp]
    change sp (fibrePoint c A) = sp (X.P.functions (B := B) u) ≫ 𝟙 _
    rw [Category.comp_id, point_eval]
    exact congrArg sp (X.P.functions_incl 0 (B := B) X.iso.inv).symm
  have e : fibreChart c A D = m := (fibreChart_agrees c A D).eq h
  rw [e]
  have hi := D.atlas.incl_open ()
  have hu : IsIso X.iso.inv.hom :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _).map X.iso.inv))
  have ho : PreAdicSpace.IsOpenImmersion u.hom :=
    inferInstanceAs (PreAdicSpace.IsOpenImmersion (X.iso.inv.hom ≫ (X.P.incl 0).hom))
  exact @PreAdicSpace.IsOpenImmersion.comp _ _ _ u.hom (D.atlas.incl ()) ho hi

end Bounded

variable {N : ℕ+} {Z : Scheme.{0}}
  (g : Z ⟶ Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ))))
  {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {A : smoothZ.FullSubcategory} (j : Spec A.obj ⟶ Z)

local notation "c" => cyclo d
local notation "E(" s ")" => ModelCover.genericCover (model d g s)
local notation "q(" s ")" => completedChart g d j s ≫ Iso.hom (realization (model d g s))
local notation "L" => Spec.map (Iso.inv (testFunctions (fibreTest c A))) ≫ sp (fibrePoint c A)

/-- Paper: Complete I.3.5.3.2, p. 103. The completed analytic chart agrees with
the composite through the spectrum of the completed ring and the generic chart. -/
theorem completed_agrees (s : Smooth g) [IsProper g] :
    Agrees E(s) (q(s)) ((L) ≫ genericChart g d j) := by
  rw [completedChart_eq]
  exact (fibreChart_agrees c A (affineCover d A)).post (genericChart g d j)
    (genericChart_over g d j)

/-- Paper: Complete I.3.5.3.2, p. 103. The restriction homomorphism on the
completed chart for arbitrary maps from a smooth integral affine. -/
theorem completed_restriction (s : Smooth g) [IsProper g]
    {P : Scheme.{0}ᵒᵖ ⥤ Ab₁} {F : Sheaf (AnalyticEtale.topology (affineGeneric c A)) Ab₁}
    (τ : (specFunctions (affineGeneric c A)).op ⋙ P ⟶ F.obj) :
    restriction E(s) τ (V := AnalyticEtale.base (fibre_noetherian c A)) (q(s))
      (fibre_noetherian c A) =
    P.map (genericChart g d j).op ≫ P.map (L).op ≫ τ.app (op (AnalyticEtale.base
      (fibre_noetherian c A))) := by
  exact (restriction_agrees E(s) τ (V := AnalyticEtale.base (fibre_noetherian c A))
    (q(s)) (fibre_noetherian c A) ((L) ≫ genericChart g d j) (completed_agrees g d j s)).trans
      (P.map_comp_assoc _ _ _)

/-- The completed chart of an affine open is étale over the proper analytic
space. The bound-one inclusion is open and the generic chart is étale. -/
theorem completed_etale (s : Smooth g) [IsProper g] [IsOpenImmersion j] :
    AdicSpace.IsEtaleLocalDescription (q(s)) := by
  let D := singleCover c A
  let f := genericChart g d j
  have hf := genericChart_over g d j
  have e : q(s) = fibreChart c A D ≫ D.map E(s) f hf :=
    (completed_agrees g d j s).eq ((fibreChart_agrees c A D).post f hf)
  have ho := genericChart_open g d j
  have h := map_etale_of_standard (standardCharts (p := p.val) (Period.pseudo c))
    D E(s) f hf (inferInstanceAs (AlgebraicGeometry.Etale (genericChart g d j)))
  have hb : PreAdicSpace.IsOpenImmersion (fibreChart c A D).hom := bounded_open c A
  rw [e]
  exact h.isOpenImmersion_comp (fibreChart c A D)

/-- The completed affine open as an object of the small analytic site. -/
@[expose] def completedObject (s : Smooth g) [IsProper g] [IsOpenImmersion j] :
    AnalyticEtale (E(s)).space :=
  AnalyticEtale.mk (q(s)) (completed_etale g d j s)

section SmallSite

local instance completedGeometry (s : Smooth g) [IsProper g] : Geometry E(s) :=
  cycloGeometry c E(s)

local notation "V(" s ")" => completedObject g d j s

/-- Paper: Complete I.3.5.3.2, pp. 103–104. Restricting the small site comparison
to a completed affine open first pulls back along the generic chart, then along
the map from the spectrum of the analytic functions, and finally applies τ. -/
theorem comparison_completed (s : Smooth g) [IsProper g] [IsOpenImmersion j]
    {P : Scheme.{0}ᵒᵖ ⥤ Ab₁} {F : Sheaf (AnalyticEtale.topology (E(s)).space) Ab₁}
    (τ : (specFunctions (E(s)).space).op ⋙ P ⟶ F.obj) :
    (comparison E(s) τ).app (op (Scheme.Etale.mk (𝟙 _))) ≫ F.obj.map (toIdentity E(s) V(s)).op =
      P.map (genericChart g d j).op ≫ P.map (L).op ≫ τ.app (op V(s)) :=
  (comparison_identity E(s) τ V(s) ((L) ≫ genericChart g d j) (completed_agrees g d j s)).trans
    (P.map_comp_assoc _ _ _)

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "J(" s ")" => AnalyticEtale.topology (SchemeCover.space E(s))
local notation "G(" s ")" => Functor.op (specFunctions (SchemeCover.space E(s)))

/-- On the completed affine open, the unit comparison uses the two algebraic
restrictions followed by the analytic sheafification unit. -/
theorem unitComparison_completed (s : Smooth g) [IsProper g] [IsOpenImmersion j]
    (P : Scheme.{0}ᵒᵖ ⥤ Ab₁) :
    (unitComparison E(s) P).app (op (Scheme.Etale.mk (𝟙 _))) ≫
      (sheafify J(s) (G(s) ⋙ P)).map (toIdentity E(s) V(s)).op =
    P.map (genericChart g d j).op ≫ P.map (L).op ≫
      (toSheafify J(s) (G(s) ⋙ P)).app (op V(s)) :=
  (unitComparison_identity E(s) (P := P) V(s) ((L) ≫ genericChart g d j)
    (completed_agrees g d j s)).trans (P.map_comp_assoc _ _ _)

end SmallSite

end Masullo.Complete.BettiLattices.FormalGluing.GluedAgreement
