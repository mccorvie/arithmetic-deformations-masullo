module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Inclusion
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Terms
public import StacksFrontier.Homology.KFlat.Flat
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# A bounded resolution in the category used by derived limits
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

open HomologicalComplex

local notation "emb" => ComplexShape.embeddingUpNat
local notation "cx(" F ")" => Functor.mapCochainComplexPlus F

section

variable {C : Type*} [Category* C] [Abelian C]

/-- Extend a nonnegative complex into the bounded below category. -/
@[expose] def positive (K : CochainComplex C ℕ) : CochainComplex.Plus C :=
  ⟨K.extend emb, 0, inferInstance⟩

/-- Boundedness above survives the extension by zero. -/
theorem positive_bound (K : CochainComplex C ℕ) (d : ℕ) (h : ∀ n, d < n → IsZero (K.X n)) :
    (positive K).obj.IsStrictlyLE (d : ℤ) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  have e : (emb).f i.toNat = i := by change (i.toNat : ℤ) = i; omega
  exact (h _ (show d < i.toNat by omega)).of_iso (K.extendXIso emb e)

end

variable [Finite J] (K : CochainComplex (J ⥤ ModuleCat.{u} R) ℕ)

attribute [local instance] AffineCris.cochainSigns
local notation "Tot" => HomologicalComplex₂.total (double K) (ComplexShape.up ℕ)

/-- The needed flatness and boundedness conditions on input diagrams. -/
@[expose] def BoundedFlat : Prop :=
  (∀ n i, Module.Flat R ((K.X n).obj i)) ∧ ∃ d : ℕ, ∀ n, d < n → IsZero (K.X n)

/-- The finite resolution has a uniform upper bound and consists of products
of flat modules, including outside its degree range. -/
theorem exists_resolution (h : BoundedFlat K) :
    ∃ (P : CochainComplex.Plus (J ⥤ ModuleCat.{u} R)) (i : positive K ⟶ P),
      QuasiIso i.hom ∧ (∀ m, ProductTerm (P.obj.X m)) ∧ ∃ d, P.obj.IsStrictlyLE d := by
  obtain ⟨hf, d, hb⟩ := h
  refine ⟨positive Tot, ObjectProperty.homMk (extendMap (resolve K) emb),
    (quasiIso_extendMap_iff _ emb).mpr (resolve_quasi K), ?_,
    _, positive_bound Tot _ (total_bound K d hb)⟩
  intro m
  by_cases e : ∃ n, (emb).f n = m
  · obtain ⟨n, en⟩ := e
    obtain ⟨M, hM, ⟨i⟩⟩ := total_productTerm K hf n
    exact ⟨M, hM, ⟨(Tot).extendXIso emb en ≪≫ i⟩⟩
  · exact productTerm_zero _ ((Tot).isZero_extend_X emb m (fun n h ↦ e ⟨n, h⟩))

section

variable {C : Type*} [Category* C] [Abelian C]
  (F : C ⥤ ModuleCat.{u} R) [F.Additive] (P : CochainComplex.Plus C)

/-- A termwise flat bounded image is K-flat. -/
theorem image_kFlat (d : ℤ) (hd : P.obj.IsStrictlyLE d)
    (hf : ∀ n, Module.Flat R (F.obj (P.obj.X n))) :
    CochainComplex.KFlat.{u,u} (cx(F).obj P).obj := by
  have : (cx(F).obj P).obj.IsStrictlyLE d := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ F.map_isZero ((CochainComplex.isStrictlyLE_iff _ _).mp hd i hi)
  have : ∀ i, Module.Flat R ((cx(F).obj P).obj.X i) := hf
  exact CochainComplex.KFlat.kFlat_of_flat _ d

end

theorem positive_kFlat (h : BoundedFlat K) (i : J) :
    CochainComplex.KFlat.{u,u}
      (cx((evaluation J (ModuleCat.{u} R)).obj i).obj (positive K)).obj := by
  obtain ⟨hf, d, hb⟩ := h
  refine image_kFlat _ _ _ (positive_bound K d hb) fun m ↦ ?_
  by_cases e : ∃ n, (emb).f n = m
  · obtain ⟨n, en⟩ := e
    exact flat_iso ((K.extendXIso emb en).app i) (hf n i)
  · exact (productTerm_zero _ (K.isZero_extend_X emb m (fun n h ↦ e ⟨n, h⟩))).flat i

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
