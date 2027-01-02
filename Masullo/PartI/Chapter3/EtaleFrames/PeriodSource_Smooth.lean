module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Cech
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Descent

/-!
# The completed algebra on smooth rings

Paper: Complete I.3.5.3.1, pp. 102–103. Passage from the atlas to
smooth rings preserves the property of presenting derived completion.
The algebra unit is the descent of the Čech fraction, followed and
preceded by the equivalences identifying its endpoints.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher Masullo.Complete.EInfinity CechLimit
open CAlgEndpoint SectionLimit Holim AlgebraTotalization
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

attribute [local instance] uliftCategory

section

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
variable {S : Type 1} [SmallCategory S] {W : Type} [Category.{0} W]
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

open OperatorSingleton OperatorDescent.Strings

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section

variable {n : ℕ} {b : Fin n → R} {A B C D : nerve S ⟶ (TotalLoc.derivedAlgebras R).obj}

private theorem invertible (i : Edge pt(A) pt(B)) (hi : i.IsEquivalence) :
    IsIso (Rows.readOver i) := by
  have := readMap_iso i hi
  exact (CategoryTheory.Functor.isoWhiskerRight (asIso (readMap i)) (AlgebraRoof.forget R)).isIso_hom

theorem Completes.conjugate {e : Edge pt(B) pt(C)} (h : Completes b e)
    (i : Edge pt(A) pt(B)) (k : Edge pt(C) pt(D))
    (hi : i.IsEquivalence) (hk : k.IsEquivalence) (g : Edge pt(A) pt(D))
    (v : homMk i ≫ homMk e ≫ homMk k = homMk g) : Completes b g := by
  have := (D₀).property
  have ha := invertible i hi
  have hd := invertible k hk
  have hv := Rows.read_triangle i (e.comp k) g (by rw [← homMk_comp_homMk (e.compStruct k), v])
  rw [← Rows.read_triangle e k _ (homMk_comp_homMk (e.compStruct k))] at hv
  have hw : Rows.readOver i ≫ Rows.readOver e ≫ Rows.readOver k = Rows.readOver g := by
    have a := congrArg (CategoryTheory.Functor.whiskerRight · (AlgebraRoof.forget R)) hv
    rw [CategoryTheory.Functor.whiskerRight_comp, CategoryTheory.Functor.whiskerRight_comp] at a
    exact a
  intro s
  refine (h s).change ((asIso (Rows.readOver i)).app s) ((asIso (Rows.readOver k)).symm.app s) ?_
  change (Rows.readOver g).app s ≫ (inv (Rows.readOver k)).app s =
    (Rows.readOver i).app s ≫ (Rows.readOver e).app s
  rw [← hw, NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc,
    NatIso.isIso_inv_app, IsIso.hom_inv_id, Category.comp_id]

end

end

open CategoryTheory Limits Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity Principal
open scoped NormedField Valued Classical Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)

open Principal.Tuple SSet SSet.HomotopyCategory CechLimit OperatorDescent Strings SectionLimit
open AlgebraRoof.Family

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "D₁" => TotalLoc.derivedAlgebras RW

local notation "Ex" => Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)
local notation "P" => Atlas.projection

open OperatorSingleton ToricNerve.BlockEvaluation DerivedCompletion
attribute [local instance] blockEvalNonunit blockEvalComplete
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "b₀" => ![(p.val : Ainf c), xi p.val c.C c.ε c.roots]

theorem from_atlas {X Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₁).obj}
    (z : Edge pt(X) pt(Y))
    (i : Arrow.mk (rawMap c) ≅ Arrow.mk (Functor.whiskerLeft P (Rows.readOver z))) :
    Completes b₀ z := by
  intro A
  obtain ⟨a, rfl⟩ := Atlas.hits A
  exact (raw_completion c a).change
    ((Arrow.leftFunc.mapIso i.symm).app a) ((Arrow.rightFunc.mapIso i.symm).app a)
    (NatTrans.congr_app i.inv.w.symm a)

@[expose] def Geometric (t : Ex) (g : Edge pt(ordinarySmooth c) pt(t.descent.source)) : Prop :=
  ∃ (X Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₁).obj)
    (z : Edge pt(X) pt(Y)) (i : Edge pt(ordinarySmooth c) pt(X))
    (k : Edge pt(Y) pt(t.descent.source)),
    ThroughAtlas c t z ∧ i.IsEquivalence ∧ k.IsEquivalence ∧
    homMk i ≫ homMk z ≫ homMk k = homMk g

theorem Augmented.unit {t : Ex} (h : Augmented c t) :
    ∃ g : Edge pt(ordinarySmooth c) pt(t.descent.source),
      Geometric c t g ∧ Completes b₀ g := by
  have := (D₁).property
  obtain ⟨X, Y, z, hx, hy, ⟨u⟩, hz⟩ := h.descend c
  obtain ⟨i, hi⟩ := alike_iff_exists.mp hx
  obtain ⟨k, hk⟩ := alike_iff_exists.mp hy
  let g := i.comp (z.comp k)
  have v : homMk i ≫ homMk z ≫ homMk k = homMk g := by
    rw [homMk_comp_homMk (z.compStruct k), homMk_comp_homMk (i.compStruct (z.comp k))]
  exact ⟨g, ⟨X, Y, z, i, k, hz, hi, hk, v⟩, Completes.conjugate (from_atlas c z u) i k hi hk g v⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
