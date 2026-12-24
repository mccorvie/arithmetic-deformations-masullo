module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorToPeriodLabels_Generic
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Nerves
public import Masullo.PartI.Chapter3.EtaleFrames.Transport

/-!
# Strict diagrams of a simultaneous labelled presentation

Complete, Theorem I.3.5.3.1, p. 102, and Lemma I.1.6.4.2, p. 45. On a
simultaneous labelled system the finite Taylor cosimplicial algebras of the
chosen lifts form a strict diagram. Its maps are the specified substitutions
by the label maps. The maps from these algebras to the common algebras of
the smooth rings, the transposes to the completed prime factors and the
termwise comparison with the period envelopes are then strict
transformations of diagrams of complexes.

All maps are the existing chain-level maps; we only collect them.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.PeriodLabels.System

open CategoryTheory Limits
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open Masullo.Foundations.PrismaticSite.CoherentChange

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

variable {I : Type} [PartialOrder I] (P : System I)

section Finite

variable {i j k : I}

/-- The specified substitution of finite Taylor cosimplicial algebras by
the label map of an arrow. -/
@[expose] def finiteSub (f : i ⟶ j) :
    Affine.finiteCech (P.B i).V ⟶ Affine.finiteCech (P.B j).V :=
  Affine.substitution (P.B i).V (P.B j).V _ (P.label f) (P.compatible f)

/-- Substitutions compose, since the label maps do. -/
theorem finiteSub_comp (f : i ⟶ j) (g : j ⟶ k) :
    P.finiteSub (f ≫ g) = P.finiteSub f ≫ P.finiteSub g :=
  (Affine.substitution_comp_of_labels _ _ _ _ _ _ _ _ _ (P.compatible f) (P.compatible g)
    (P.compatible (f ≫ g)) (fun a => (congrFun (P.label_comp f g) a).symm)).symm

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The finite Taylor
cosimplicial algebras of all the lifts, with the substitution maps. -/
@[expose] def finiteAlg : I ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Sh) :=
  ofStrict (fun i => Affine.finiteCech (P.B i).V) (fun f => P.finiteSub f)
    (fun f g _ _ => P.finiteSub_comp f g)

/-- Their normalized cochains. -/
@[expose] def finiteCochains : I ⥤ CochainComplex (ModuleCat.{0} Sh) ℕ :=
  P.finiteAlg ⋙ Affine.normalization

theorem finiteCochains_obj (i : I) :
    P.finiteCochains.obj i = Affine.normalize (Affine.finiteCech (P.B i).V) := rfl

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. The maps of the finite algebras
into the common algebras, normalized, as a strict transformation. -/
@[expose] def liftNat : P.finiteCochains ⟶ P.rings ⋙ Affine.cochains :=
  ofStrictCompHom (fun i => Affine.finiteCech (P.B i).V) (fun f => P.finiteSub f)
    (fun f g _ _ => P.finiteSub_comp f g) Affine.normalization
    (fun i => Affine.normalizeMap (Affine.liftMap (P.B i).V (P.B i).A (P.B i).φ))
    (fun {i j} f _ => by
      change Affine.normalization.map (P.finiteSub f) ≫ _ =
        _ ≫ Affine.normalization.map (Affine.commonMap (P.map f))
      exact (Affine.normalization.map_comp _ _).symm.trans
        ((congrArg Affine.normalization.map (Hab.TaylorNatural.liftMap_naturality (P.map f)
          (P.B i).V (P.B j).V (P.B i).φ (P.B j).φ (P.label f) (P.compatible f)).symm).trans
          (Affine.normalization.map_comp _ _)))

theorem liftNat_app (i : I) :
    P.liftNat.app i = Affine.normalizeMap (Affine.liftMap (P.B i).V (P.B i).A (P.B i).φ) := rfl

/-- Every component is a quasi-isomorphism. -/
theorem liftNat_quasiIso (i : I) : QuasiIso (P.liftNat.app i) :=
  Affine.quasiIso_lift (P.B i).V (P.B i).A (P.B i).φ

end Finite

section Prime

variable (p : Nat.Primes) [Fact p.val.Prime]

local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "E" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (toPadicTaylor p.val)) (ComplexShape.up ℕ)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The transposes of the finite
Taylor cochains to the normalized completed prime factors of the period
nerves, as a strict transformation. -/
@[expose] def toPrimeNat : P.finiteCochains ⋙ E ⟶ P.charts ⋙ primeCochains p :=
  ofStrictCompHom (fun i => Affine.finiteCech (P.B i).V) (fun f => P.finiteSub f)
    (fun f g _ _ => P.finiteSub_comp f g) (Affine.normalization ⋙ E)
    (fun i => toPrime p (P.B i).q)
    (fun {i j} f _ => toPrime_natural p (P.B i).q (P.B j).q _ (P.label f) (P.compatible f))

theorem toPrimeNat_app (i : I) : (P.toPrimeNat p).app i = toPrime p (P.B i).q := rfl

end Prime

section Period

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance strictNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance strictComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "β" => periodPadicBase p.val c.C c.ε c.roots
local notation "Ic" => Ideal.span {(p.val : W), xi p.val c.C c.ε c.roots}

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Termwise completed extension of
the normalized prime factors of the whole diagram is the diagram of normalized
period envelopes. -/
def normalizedPrimeIso :
    P.charts ⋙ primeCochains p ⋙
        (ModuleCat.extendScalars.{0,0,0} β ⋙ ToricNerve.complete Ic).mapHomologicalComplex
          (ComplexShape.up ℕ) ≅ P.normalized c :=
  Functor.isoWhiskerLeft P.charts (normalizedComparison p c.C c.ε c.roots)

end Period

end Masullo.Foundations.PrismaticSite.PeriodLabels.System
