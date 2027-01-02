module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Transpose
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_RestrictLimit
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Abelian.EpiWithInjectiveKernel
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# Derived reductions commute with derived limits

Complete, Theorem II.3.5.2.2, p. 188: "As `A₀` is perfect over `A`, derived reduction commutes both
with totalization in `b` and with the limit over `(W, Q)`". Let `ρ : R → S` be a map of rings and let
`s` be a map over `ρ` of bounded below complexes of diagrams, which is the reduction modulo `I` at
every index in the sense of `ReducesModulo`. Then the map of derived limits `derivedChange s` is a
derived reduction modulo `I` (`derivedChange_isDerivedReduction`).

There is no finiteness condition on the index category. The proof replaces the source by a complex of
limit-acyclic diagrams with a map of complexes to an injective resolution of the target, so that
`derivedChange s` itself, and not only its source and target, is computed by complexes.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 (limitRestriction injectiveModel toInjectiveModel
  injectiveModel_injective isIso_Q_toInjectiveModel isIso_unit_injectiveModel)
open Masullo.ADIV.PrimeComparison.ProjectionDescent

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule

section Acyclic

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]
variable (F : C ⥤ D) [F.Additive]

/-- A functor preserves quasi-isomorphisms of bounded below complexes with acyclic terms. -/
theorem map_quasiIso_of_acyclic {K L : CochainComplex.Plus C} (t : K ⟶ L) (ht : QuasiIso t.hom)
    (hK : ∀ n, F.rightAcyclic (K.obj.X n)) (hL : ∀ n, F.rightAcyclic (L.obj.X n)) :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map t.hom) := by
  have h₁ := acyclicUnit F K hK
  have h₂ := acyclicUnit F L hL
  have h₃ : IsIso (Plus.Q.map t) := Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso C) _ ht
  have h₄ : IsIso (F.rightDerivedFunctorPlus.map (Plus.Q.map t)) := Functor.map_isIso _ _
  have n := F.rightDerivedFunctorPlusUnit.naturality t
  have h₅ : IsIso (Plus.Q.map (F.mapCochainComplexPlus.map t) ≫
      F.rightDerivedFunctorPlusUnit.app L) := by
    refine (congrArg (fun z => IsIso z) n).mpr ?_
    exact IsIso.comp_isIso' h₁ h₄
  have h₆ : IsIso (Plus.Q.map (F.mapCochainComplexPlus.map t)) := IsIso.of_isIso_comp_right _
    (F.rightDerivedFunctorPlusUnit.app L)
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact (ObjectProperty.isIso_hom_iff _).mpr h₆

variable [PreservesFiniteLimits F]

/-- Acyclicity passes to the terms of a mapping cone. -/
theorem acyclic_cone {K L : CochainComplex C ℤ} (t : K ⟶ L) (n : ℤ)
    (hK : F.rightAcyclic (K.X (n + 1))) (hL : F.rightAcyclic (L.X n)) :
    F.rightAcyclic ((CochainComplex.mappingCone t).X n) := by
  let S : ShortComplex C := ShortComplex.mk ((CochainComplex.mappingCone.inr t).f n)
    ((CochainComplex.mappingCone.fst t).1.v n (n + 1) rfl) (by simp)
  have σ : S.Splitting :=
    { r := (CochainComplex.mappingCone.snd t).v n n (add_zero n)
      s := (CochainComplex.mappingCone.inl t).v (n + 1) n (by lia)
      f_r := by simp [S]
      s_g := by simp [S]
      id := by
        have h := CochainComplex.mappingCone.id_X t n (n + 1) rfl
        rw [add_comm] at h
        exact h }
  exact ((F.rightAcyclic_and_shortExact_map_of_shortExact S σ.shortExact).1 hL hK).1

/-- Every map to a bounded below complex with acyclic terms factors through a quasi-isomorphism to a
bounded below complex with acyclic terms. -/
theorem exists_acyclicModel {K L : CochainComplex.Plus C} (c : K ⟶ L)
    (hL : ∀ n, F.rightAcyclic (L.obj.X n)) :
    ∃ (M : CochainComplex.Plus C) (i : K ⟶ M) (p : M ⟶ L), QuasiIso i.hom ∧ i ≫ p = c ∧
      ∀ n, F.rightAcyclic (M.obj.X n) := by
  obtain ⟨a, ha⟩ := K.property
  obtain ⟨b, hb⟩ := L.property
  have ha : K.obj.IsStrictlyGE a := ha
  have hb : L.obj.IsStrictlyGE b := hb
  have : K.obj.IsStrictlyGE (min (a - 1) b + 1) := K.obj.isStrictlyGE_of_ge _ a (by lia)
  have : L.obj.IsStrictlyGE (min (a - 1) b) := L.obj.isStrictlyGE_of_ge _ b (by lia)
  obtain ⟨M, hM, i, p, -, hi, hp, w⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.cm5a c.hom (min (a - 1) b)
  refine ⟨⟨M, _, hM⟩, ObjectProperty.homMk i, ObjectProperty.homMk p, hi,
    ObjectProperty.hom_ext _ w, fun n => ?_⟩
  obtain ⟨I, hI, f, w, ⟨σ⟩⟩ := (Abelian.epiWithInjectiveKernel_iff _).mp (hp n)
  exact ((F.rightAcyclic_and_shortExact_map_of_shortExact _ σ.shortExact).1
    (F.rightAcyclic_of_injective I) (hL n)).1

end Acyclic

section Change

private theorem inverse_paste {D : Type*} [Category* D] {a b c d e f : D} (u : a ⟶ b) (v : c ⟶ d)
    [IsIso u] [IsIso v] (m : a ⟶ c) (n : b ⟶ d) (x : a ⟶ e) (y : c ⟶ f) (z : e ⟶ f)
    (h₁ : m ≫ v = u ≫ n) (h₂ : m ≫ y = x ≫ z) : n ≫ inv v ≫ y = (inv u ≫ x) ≫ z := by
  rw [Category.assoc, IsIso.eq_inv_comp, ← h₂, ← Category.assoc, ← h₁, Category.assoc,
    IsIso.hom_inv_id_assoc]

private theorem change_naturality {D : Type*} [Category* D] {a b c d e f x y : D} (q : a ⟶ b)
    (u : b ⟶ c) (v : a ⟶ d) (r : d ⟶ c) (p : c ⟶ e) (s : d ⟶ f) (j : f ⟶ e) (k : e ⟶ x)
    (l : f ⟶ y) (m : y ⟶ x) (h₁ : q ≫ u = v ≫ r) (h₂ : r ≫ p = s ≫ j) (h₃ : j ≫ k = l ≫ m) :
    q ≫ u ≫ p ≫ k = (v ≫ s ≫ l) ≫ m := by
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc r, h₂, Category.assoc, h₃,
    Category.assoc, Category.assoc]

variable {R S : Type u} [CommRing R] [CommRing S] {ρ : R →+* S}
variable {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]
variable {K' : Type v} [Category.{u} K'] [EssentiallySmall.{u} K']

/-- The comparison `derivedRestrict` is natural in the complex of diagrams. -/
theorem derivedRestrict_naturality {L J : CochainComplex.Plus (K' ⥤ ModuleCat.{u} S)} (j : L ⟶ J) :
    (derivedLimit R K').map (Plus.Q.map ((restrictDiagram ρ K').mapCochainComplexPlus.map j)) ≫
        derivedRestrict ρ J =
      derivedRestrict ρ L ≫ (ModuleCat.restrictScalars.{u} ρ).mapDerivedCategoryPlus.map
        ((derivedLimit S K').map (Plus.Q.map j)) := by
  have h₁ := restrictTransfer_isIso ρ L
  have h₂ := restrictTransfer_isIso ρ J
  have n₁ := (transfer _ _ (restrictDiagram ρ K') (restrictLim ρ K').hom).naturality j
  have n₂ := (postDerived (lim : (K' ⥤ ModuleCat.{u} S) ⥤ _)
    (ModuleCat.restrictScalars.{u} ρ)).naturality (Plus.Q.map j)
  exact inverse_paste (restrictTransfer ρ L) (restrictTransfer ρ J) _ _ _ _ _ n₁ n₂

variable {w : K' ⥤ K}

/-- The map of derived limits `derivedChange` is natural in the map of complexes of diagrams. -/
theorem derivedChange_square {L M : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
    {L' J : CochainComplex.Plus (K' ⥤ ModuleCat.{u} S)}
    (s : (pullDiagram w R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram ρ K').mapCochainComplexPlus.obj L')
    (p : (pullDiagram w R).mapCochainComplexPlus.obj M ⟶
      (restrictDiagram ρ K').mapCochainComplexPlus.obj J) (i : L ⟶ M) (j : L' ⟶ J)
    (h : (pullDiagram w R).mapCochainComplexPlus.map i ≫ p =
      s ≫ (restrictDiagram ρ K').mapCochainComplexPlus.map j) :
    (derivedLimit R K).map (Plus.Q.map i) ≫ derivedChange p =
      derivedChange s ≫ (ModuleCat.restrictScalars.{u} ρ).mapDerivedCategoryPlus.map
        ((derivedLimit S K').map (Plus.Q.map j)) := by
  have h' := congrArg (fun z => (derivedLimit R K').map (Plus.Q.map z)) h
  simp only [Functor.map_comp] at h'
  exact change_naturality _ _ _ _ _ _ _ _ _ _
    ((transfer lim lim (pullDiagram w R) (limitRestriction w)).naturality i) h'
    (derivedRestrict_naturality j)

end Change

section Reduction

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S] {ρ : R →+* S}
variable {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]

omit [EssentiallySmall.{u} K] in
private theorem smul_diagram_zero {r : R} (hr : ρ r = 0) {L : CochainComplex (K ⥤ ModuleCat.{u} R) ℤ}
    {L' : CochainComplex (K ⥤ ModuleCat.{u} S) ℤ}
    (c : L ⟶ ((restrictDiagram ρ K).mapHomologicalComplex (.up ℤ)).obj L') :
    (r • 𝟙 L) ≫ c = 0 := by
  ext n k x
  have hz : ∀ y : (L'.X n).obj k, ρ r • y = 0 := fun y => by rw [hr, zero_smul]
  exact (((c.f n).app k).hom.map_smul r x).trans (hz (((c.f n).app k).hom x))

private theorem smul_module_zero {r : R} (hr : ρ r = 0) {L : CochainComplex (ModuleCat.{u} R) ℤ}
    {L' : CochainComplex (ModuleCat.{u} S) ℤ}
    (c : L ⟶ ((ModuleCat.restrictScalars.{u} ρ).mapHomologicalComplex (.up ℤ)).obj L') :
    (r • 𝟙 L) ≫ c = 0 := by
  ext n x
  have hz : ∀ y : L'.X n, ρ r • y = 0 := fun y => by rw [hr, zero_smul]
  exact ((c.f n).hom.map_smul r x).trans (hz ((c.f n).hom x))

private theorem lim_smul (r : R) (F : K ⥤ ModuleCat.{u} R) :
    (lim : (K ⥤ ModuleCat.{u} R) ⥤ _).map (r • 𝟙 F) = r • 𝟙 (limit F) := by
  refine limit.hom_ext fun k => ?_
  refine (limMap_π _ _).trans ?_
  rw [NatTrans.app_smul, NatTrans.id_app, Linear.comp_smul, Category.comp_id, Linear.smul_comp]
  exact congrArg (r • ·) (Category.id_comp _).symm

private theorem lim_reduces {α : A →+* R} {I : Ideal A}
    {M J : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)} (p : M ⟶ J) (hp : ReducesModulo α I p.hom)
    (hM : ∀ n, (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic (M.obj.X n))
    (hJ : ∀ n, (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic (J.obj.X n)) :
    ReducesModulo α I (((lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).mapHomologicalComplex
      (.up ℤ)).map p.hom) := by
  refine hp.map _ α (fun a n => lim_smul (α a) (M.obj.X n))
    (fun h => map_quasiIso_of_acyclic _ p h hM hJ) (fun d h q => ?_)
  obtain ⟨a, ha⟩ := M.property
  have ha : M.obj.IsStrictlyGE a := ha
  let T : CochainComplex.Plus (K ⥤ ModuleCat.{u} R) :=
    ⟨CochainComplex.mappingCone (α d • 𝟙 M.obj), a - 1,
      (CochainComplex.isStrictlyGE_iff _ _).mpr fun q hq => by
        have h₁ := M.obj.isZero_of_isStrictlyGE a (q + 1) (by lia)
        have h₂ := M.obj.isZero_of_isStrictlyGE a q (by lia)
        rw [IsZero.iff_id_eq_zero, ← CochainComplex.mappingCone.id_X _ q (q + 1) rfl,
          h₁.eq_of_tgt ((CochainComplex.mappingCone.fst _).1.v q (q + 1) rfl) 0,
          h₂.eq_of_tgt ((CochainComplex.mappingCone.snd _).v q q (add_zero q)) 0, zero_comp,
          zero_comp, add_zero]⟩
  exact map_quasiIso_of_acyclic _ (K := T) (L := J) (ObjectProperty.homMk (coneDesc _ _ h)) q
    (fun n => acyclic_cone _ _ n (hM _) (hM _)) hJ

private theorem invert_square {D : Type*} [Category* D] {a b c d e x y : D} (u : a ⟶ b) (u' : b ⟶ a)
    (f : b ⟶ x) (c₀ : a ⟶ c) (m : c ⟶ d) (k : d ⟶ x) (v : e ⟶ b) (g : e ⟶ y) (n : y ⟶ x) (l : x ⟶ d)
    (h : u ≫ f = c₀ ≫ m ≫ k) (w : v ≫ f = g ≫ n) (hl : k ≫ l = 𝟙 d)
    (hu : u' ≫ u = 𝟙 b) : (v ≫ u') ≫ c₀ ≫ m = g ≫ n ≫ l := by
  have h' : c₀ ≫ m = u ≫ f ≫ l := by
    rw [← Category.assoc, h, Category.assoc, Category.assoc, hl, Category.comp_id]
  rw [h', Category.assoc, ← Category.assoc u', hu, Category.id_comp, ← Category.assoc, w,
    Category.assoc]

private theorem restriction_id_isIso (M : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) :
    IsIso ((limitRestriction (V := ModuleCat.{u} R) (𝟭 K)).mapCochainComplexPlus.app M).hom := by
  have h (F : K ⥤ ModuleCat.{u} R) :
      IsIso ((limitRestriction (V := ModuleCat.{u} R) (𝟭 K)).app F) := by
    have : limit.pre F (𝟭 K) = 𝟙 _ := limit.hom_ext fun k =>
      (limit.pre_π F (𝟭 K) k).trans (Category.id_comp _).symm
    exact (congrArg (fun z => IsIso z) this).mpr inferInstance
  exact @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => h (M.obj.X n)

private theorem restrictLim_isIso (J : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)) :
    IsIso ((restrictLim ρ K).hom.mapCochainComplexPlus.app J).hom :=
  @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n =>
    (NatIso.isIso_app_of_isIso (restrictLim ρ K).hom (J.obj.X n))

private theorem restrictLim_cancel (J : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)) :
    (restrictLim ρ K).inv.mapCochainComplexPlus.app J ≫
      (restrictLim ρ K).hom.mapCochainComplexPlus.app J = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  exact (restrictLim ρ K).inv_hom_id_app _

/-- The map of complexes of limits given by a map of complexes of diagrams over `ρ`. -/
private def limitChange {M : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
    {J : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)}
    (p : (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj M ⟶
      (restrictDiagram ρ K).mapCochainComplexPlus.obj J) :
    (lim : (K ⥤ ModuleCat.{u} R) ⥤ _).mapCochainComplexPlus.obj M ⟶
      (ModuleCat.restrictScalars.{u} ρ).mapCochainComplexPlus.obj
        ((lim : (K ⥤ ModuleCat.{u} S) ⥤ _).mapCochainComplexPlus.obj J) :=
  (limitRestriction (𝟭 K)).mapCochainComplexPlus.app M ≫
    (lim : (K ⥤ ModuleCat.{u} R) ⥤ _).mapCochainComplexPlus.map p ≫
      (restrictLim ρ K).inv.mapCochainComplexPlus.app J

private theorem limitChange_reduces {α : A →+* R} {I : Ideal A} (hI : ∀ d ∈ I, ρ (α d) = 0)
    {M : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)} {J : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)}
    (p : (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj M ⟶
      (restrictDiagram ρ K).mapCochainComplexPlus.obj J)
    (hl : ReducesModulo α I ((lim : (K ⥤ ModuleCat.{u} R) ⥤ _).mapCochainComplexPlus.map p).hom) :
    ReducesModulo α I (limitChange p).hom := by
  have k₁ := restriction_id_isIso M
  have k₂ := restrictLim_isIso (ρ := ρ) J
  have w : (limitRestriction (V := ModuleCat.{u} R) (𝟭 K)).mapCochainComplexPlus.app M ≫
      (lim : (K ⥤ ModuleCat.{u} R) ⥤ _).mapCochainComplexPlus.map p =
        limitChange p ≫ (restrictLim ρ K).hom.mapCochainComplexPlus.app J := by
    unfold limitChange
    refine Eq.symm ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (restrictLim_cancel J)).trans (Category.comp_id _))
  refine (@reducesModulo_iff_of_square _ _ _ _ _ _ _ _ α I _ _ _ _ (limitChange p).hom _ _ _
    (@quasiIso_of_isIso _ _ _ _ _ _ _ _ k₁ _ _) (@quasiIso_of_isIso _ _ _ _ _ _ _ _ k₂ _ _)
    (congrArg (fun z => z.hom) w) (fun d hd => ?_) (fun d hd => smul_module_zero (hI d hd) _)).mpr hl
  ext1 n
  have h := HomologicalComplex.congr_hom (smul_diagram_zero (hI d hd) p.hom) n
  have h' := congrArg (lim : (K ⥤ ModuleCat.{u} R) ⥤ _).map h
  exact (congrArg (· ≫ _) (lim_smul (α d) (M.obj.X n)).symm).trans
    ((Functor.map_comp _ _ _).symm.trans (h'.trans (Functor.map_zero _ _ _)))

private theorem derivedChange_model {L M : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
    {L' J : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)}
    (s : (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram ρ K).mapCochainComplexPlus.obj L')
    (p : (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj M ⟶
      (restrictDiagram ρ K).mapCochainComplexPlus.obj J) (i : L ⟶ M) (j : L' ⟶ J)
    (h : (pullDiagram (𝟭 K) R).mapCochainComplexPlus.map i ≫ p =
      s ≫ (restrictDiagram ρ K).mapCochainComplexPlus.map j)
    (u : (derivedLimit R K).obj (Plus.Q.obj M) ⟶
      Plus.Q.obj ((lim : (K ⥤ ModuleCat.{u} R) ⥤ _).mapCochainComplexPlus.obj M))
    (hu : u ≫ (lim : (K ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app M = 𝟙 _)
    (v : (derivedLimit S K).obj (Plus.Q.obj J) ⟶
      Plus.Q.obj ((lim : (K ⥤ ModuleCat.{u} S) ⥤ _).mapCochainComplexPlus.obj J))
    (hv : (lim : (K ⥤ ModuleCat.{u} S) ⥤ _).rightDerivedFunctorPlusUnit.app J ≫ v = 𝟙 _) :
    ((derivedLimit R K).map (Plus.Q.map i) ≫ u) ≫
      Plus.Q.map (limitChange p) ≫ (plusFactors (ModuleCat.restrictScalars.{u} ρ)).inv.app
        ((lim : (K ⥤ ModuleCat.{u} S) ⥤ _).mapCochainComplexPlus.obj J) =
    derivedChange s ≫ (ModuleCat.restrictScalars.{u} ρ).mapDerivedCategoryPlus.map
      ((derivedLimit S K).map (Plus.Q.map j) ≫ v) := by
  let Rρ := (ModuleCat.restrictScalars.{u} ρ).mapDerivedCategoryPlus
  have hv' : Rρ.map ((lim : (K ⥤ ModuleCat.{u} S) ⥤ _).rightDerivedFunctorPlusUnit.app J) ≫
      Rρ.map v = 𝟙 _ :=
    (Rρ.map_comp _ _).symm.trans ((congrArg Rρ.map hv).trans (Rρ.map_id _))
  exact (invert_square _ _ _ _ _ _ _ _ _ _ (derivedChange_unit p)
    (derivedChange_square s p i j h) hv' hu).trans
      (congrArg (derivedChange s ≫ ·) (Rρ.map_comp _ _).symm)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. "As `A₀` is perfect over `A`, derived reduction
commutes […] with the limit over `(W, Q)`": if a map over `ρ : R → S` of complexes of diagrams on an
essentially small category is the reduction modulo `I` at the level of diagrams, then the map of
derived limits which it induces is a derived reduction modulo `I`. -/
theorem derivedChange_isDerivedReduction (α : A →+* R) (I : Ideal A) (hI : ∀ d ∈ I, ρ (α d) = 0)
    {L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)} {L' : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)}
    (s : (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram ρ K).mapCochainComplexPlus.obj L') (hs : ReducesModulo α I s.hom) :
    IsDerivedReduction α I ρ (derivedChange s).hom := by
  let J := injectiveModel L'
  let j : L' ⟶ J := toInjectiveModel L'
  let s₀ : L ⟶ (restrictDiagram ρ K).mapCochainComplexPlus.obj L' := s
  let s' : L ⟶ (restrictDiagram ρ K).mapCochainComplexPlus.obj J :=
    s₀ ≫ (restrictDiagram ρ K).mapCochainComplexPlus.map j
  have hJ : ∀ n, (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic
      (((restrictDiagram ρ K).mapCochainComplexPlus.obj J).obj.X n) := fun n => limit_restrict_acyclic R S ρ K (J.obj.X n) (injectiveModel_injective L' n)
  obtain ⟨M, i, p, hi, hp, hM⟩ := exists_acyclicModel lim s' hJ
  have hi : QuasiIso i.hom := hi
  have hj : QuasiIso j.hom := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact (ObjectProperty.isIso_hom_iff _).mpr (isIso_Q_toInjectiveModel L')
  have hj' : QuasiIso ((restrictDiagram ρ K).mapCochainComplexPlus.map j).hom :=
    inferInstanceAs (QuasiIso (((restrictDiagram ρ K).mapHomologicalComplex (.up ℤ)).map j.hom))
  have hp' : ReducesModulo α I p.hom :=
    (reducesModulo_iff_of_square α I s₀.hom p.hom i.hom _ (congrArg (fun z : L ⟶ _ => z.hom) hp)
      (fun d hd => smul_diagram_zero (hI d hd) _) (fun d hd => smul_diagram_zero (hI d hd) _)).mp hs
  have hl := lim_reduces p hp' hM hJ
  have hc := limitChange_reduces hI p hl
  have u₁ := acyclicUnit lim M hM
  have u₂ := isIso_unit_injectiveModel (lim : (K ⥤ ModuleCat.{u} S) ⥤ _) L'
  have q₁ : IsIso (Plus.Q.map i) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _ hi
  have q₂ := isIso_Q_toInjectiveModel L'
  let a : (derivedLimit R K).obj (Plus.Q.obj L) ≅ Plus.Q.obj (lim.mapCochainComplexPlus.obj M) :=
    (derivedLimit R K).mapIso (asIso (Plus.Q.map i)) ≪≫
      (asIso (lim.rightDerivedFunctorPlusUnit.app M)).symm
  let b : (derivedLimit S K).obj (Plus.Q.obj L') ≅ Plus.Q.obj (lim.mapCochainComplexPlus.obj J) :=
    (derivedLimit S K).mapIso (asIso (Plus.Q.map j)) ≪≫
      (asIso (lim.rightDerivedFunctorPlusUnit.app J)).symm
  exact ⟨_, _, (limitChange p).hom, Plus.ι.mapIso a, Plus.ι.mapIso b,
    congrArg (fun z => z.hom) (derivedChange_model s p i j hp _
      (asIso (lim.rightDerivedFunctorPlusUnit.app M)).inv_hom_id _
      (asIso (lim.rightDerivedFunctorPlusUnit.app J)).hom_inv_id), hc⟩

end Reduction

end Masullo.PartII.Chapter3.EtaleMixed
