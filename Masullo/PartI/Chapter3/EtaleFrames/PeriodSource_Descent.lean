module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Simultaneous
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Bridge

/-!
# Descending the map of algebras out of the base

Paper: Complete I.3.5.3.1, pp. 102–103. Contractible strings descend the
whole arrow. Its restriction to the atlas is the actual fraction, with
the ordinary flat algebra on one end and the given Taylor vertex on the
other.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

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

local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Ex" => Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)
local notation "P" => Atlas.projection
local notation "v₀" => stdSimplex.obj₀Equiv.symm (0 : Fin 2)

open OperatorSingleton
local notation "δ" => Rows.derived RW Atlas SimplexCategory
local notation "V₀" => path c
local notation "T₀" => Total (Rows.together (V₀))
local notation "m(" T ")" => CategoryTheory.Functor.curry.obj (Total.values T) ≅ (V₀) ⋙ δ
local notation "a₀" => Step.augmentBase
local notation "l₀" => Step.includeStage
local notation "r₀" => Step.evaluate
local notation "l₁" => WalkingSpan.Hom.fst
local notation "r₁" => WalkingSpan.Hom.snd

section

variable {C D : Type 1} [SmallCategory C] [SmallCategory D] {Q : SSet.{1}}
variable [Quasicategory Q] (π : C ⥤ D)

private theorem carries {F : nerve D ⟶ Q} {A : nerve C ⟶ Q}
    (h : Alike (nerveMap π ≫ F) A) : Inverts π A := by
  obtain ⟨e, he⟩ := alike_iff_exists.mp h
  exact fun _ _ g hg => invert_transfer he (nerve.edgeMk g) (inverts_pre π F g hg)

private theorem detect_alike (hc : ∀ n, Nonempty (Contraction π n))
    {F H : nerve D ⟶ Q} (h : Alike (nerveMap π ≫ F) (nerveMap π ≫ H)) :
    Alike F H :=
  alike_iff_exists.mpr (detect_equivalence π hc (alike_iff_exists.mp h))

theorem descend_edge (hc : ∀ n, Nonempty (Contraction π n))
    {F H : nerve D ⟶ Q} {A B : nerve C ⟶ Q}
    (h : Alike (nerveMap π ≫ F) A) (k : Alike B (nerveMap π ≫ H))
    (g : Edge pt(A) pt(B)) :
    ∃ (X Y : nerve D ⟶ Q) (z : Edge pt(X) pt(Y)),
      Alike F X ∧ Alike Y H ∧ Equivalent _ (arrows g) (nerveMap π ≫ arrows z) := by
  obtain ⟨X, Y, z, hz⟩ := descend_comparison π hc g (carries π h) (carries π k.symm)
  have a := (alike_iff_exists.mpr hz).post (evalAt v₀ Q)
  have b := (alike_iff_exists.mpr hz).post
    (evalAt (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) Q)
  rw [arrows_source, Category.assoc, arrows_source] at a
  rw [arrows_target, Category.assoc, arrows_target] at b
  exact ⟨X, Y, z, detect_alike π hc (h.trans a), detect_alike π hc (b.symm.trans k), hz⟩

end

/-- The descended arrow comes from the same simultaneous realization,
with its inclusion of finite presentations and its actual specialization. -/
@[expose] def ThroughAtlas (t : Ex)
    {X Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (z : Edge pt(X) pt(Y)) : Prop :=
  ∃ (T : T₀) (m : m(T))
      (d : Rows.Descent P (pullTotal T lastSpan (path_last c)) l₁ r₁)
      (f : Edge pt(Rows.row T .openTerms) pt(Rows.row T .envelope))
      (g : Edge pt(Rows.row T .startNode) pt(Rows.row T .envelope)),
    t = ⟨pullTotal T lastSpan (path_last c), pullMarks T lastSpan (path_last c) m, d⟩ ∧
    (Rows.move T l₀).IsEquivalence ∧
    homMk (Rows.move T l₀) ≫ homMk f = homMk (Rows.move T r₀) ∧
    Nonempty ((Rows.move T a₀).CompStruct f g) ∧
    (Rows.label T m .startNode).inv ≫ Rows.readOver g ≫
      (Rows.label T m .envelope).hom = rawMap c ∧
    Equivalent _ (arrows g) (nerveMap P ≫ arrows z)

/-- Descend the specified augmentation into the envelope vertex. -/
theorem Augmented.descend {t : Ex} (h : Augmented c t) :
    ∃ (X Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (z : Edge pt(X) pt(Y)),
      Alike (ordinarySmooth c) X ∧ Alike Y t.descent.source ∧
      Nonempty (Arrow.mk (rawMap c) ≅ Arrow.mk (Functor.whiskerLeft P (Rows.readOver z))) ∧
      ThroughAtlas c t z := by
  have := (D₀).property
  obtain ⟨T, m, d, f, g, ht, h₀, h₁, hl, hv, hw, hg⟩ := h
  have hs : Alike (nerveMap P ≫ ordinarySmooth c) (Rows.row T .startNode) := h₀
  obtain ⟨X, Y, z, hx, hy, hz⟩ := descend_edge P Atlas.contractions hs h₁ g
  obtain ⟨u⟩ := arrow_square P g z hz
  have i := Union.under_functor P (AlgebraRoof.forget RW) _ _ u
  have j : Arrow.mk (rawMap c) ≅ Arrow.mk (Rows.readOver g) :=
    Arrow.isoMk' _ _ (Rows.label T m .startNode).symm (Rows.label T m .envelope).symm
      (Rows.marked_equation _ _ _ _ hg)
  exact ⟨X, Y, z, hx, hy, ⟨j ≪≫ i⟩, T, m, d, f, g, ht, hl, hv, hw, hg, hz⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
