module

public import Masullo.Foundations.PrismaticSite.QCrystalline
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_Resolution_Imports

/-!
# Derived restriction along split resolutions

A derived restriction between right derived functors is invertible on every
class of objects which embeds into acyclic objects with cokernels again in
the class, provided the ordinary restriction is invertible on those acyclic
objects. This is used for the small q-crystalline nerve of BS, Remark 16.16,
pp. 112–113.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.SplitDescent

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

attribute [local instance] HasDerivedCategory.standard

section Splice

variable {C : Type*} [Category* C] [Abelian C]

/-- A sequence of short exact sequences whose cokernels continue the sequence. -/
structure Splice where
  M : ℕ → C
  N : ℕ → C
  i : ∀ k, M k ⟶ N k
  π : ∀ k, N k ⟶ M (k + 1)
  w : ∀ k, i k ≫ π k = 0
  exact : ∀ k, (ShortComplex.mk (i k) (π k) (w k)).ShortExact

variable (S : @Splice C _ _)

/-- The spliced complex of the middle terms. -/
@[expose] def Splice.complex : CochainComplex C ℕ :=
  CochainComplex.of S.N (fun k => S.π k ≫ S.i (k + 1)) (fun k => by
    rw [Category.assoc, ← Category.assoc (S.i (k + 1)), S.w, zero_comp, comp_zero])

theorem Splice.complex_d (k : ℕ) : S.complex.d k (k + 1) = S.π k ≫ S.i (k + 1) :=
  by simp [Splice.complex]

theorem Splice.exactAt (k : ℕ) : S.complex.ExactAt (k + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ k (k + 1) (k + 1 + 1) (by simp) (by simp)]
  have := (S.exact k).epi_g
  have := (S.exact (k + 1 + 1)).mono_f
  have h := (S.exact (k + 1)).exact
  let T := ShortComplex.mk (S.π k ≫ S.i (k + 1)) (S.π (k + 1) ≫ S.i (k + 1 + 1)) (by
    rw [Category.assoc, ← Category.assoc (S.i (k + 1)), S.w, zero_comp, comp_zero])
  have hT : T.Exact := by
    let U := ShortComplex.mk (S.π k ≫ S.i (k + 1)) (S.π (k + 1)) (by
      rw [Category.assoc, S.w, comp_zero])
    have hU : U.Exact := by
      let φ : U ⟶ ShortComplex.mk (S.i (k + 1)) (S.π (k + 1)) (S.w _) :=
        { τ₁ := S.π k, τ₂ := 𝟙 _, τ₃ := 𝟙 _
          comm₁₂ := (Category.comp_id _).symm
          comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
      have : Epi φ.τ₁ := (S.exact k).epi_g
      have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
      have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h
    let ψ : U ⟶ T :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := S.i (k + 1 + 1)
        comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
        comm₂₃ := Category.id_comp _ }
    have : Epi ψ.τ₁ := inferInstanceAs (Epi (𝟙 _))
    have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono ψ.τ₃ := (S.exact (k + 1 + 1)).mono_f
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mp hU
  have hs : S.complex.sc' k (k + 1) (k + 1 + 1) ≅ T :=
    ShortComplex.isoMk (Iso.refl (S.N k)) (Iso.refl (S.N (k + 1))) (Iso.refl (S.N (k + 1 + 1)))
      ((Category.id_comp _).trans ((S.complex_d k).symm.trans (Category.comp_id _).symm))
      ((Category.id_comp _).trans ((S.complex_d (k + 1)).symm.trans (Category.comp_id _).symm))
  exact (ShortComplex.exact_iff_of_iso hs).mpr hT

/-- The augmentation from the first kernel. -/
@[expose] def Splice.aug : (CochainComplex.single₀ C).obj (S.M 0) ⟶ S.complex :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨S.i 0, by
    rw [S.complex_d 0]
    exact (Category.assoc (S.i 0) (S.π 0) (S.i 1)).symm.trans (by rw [S.w, zero_comp]; rfl)⟩

theorem Splice.aug_quasi : QuasiIso S.aug := ⟨fun n => by
  cases n with
  | zero =>
    have := (S.exact 0).mono_f
    have := (S.exact 1).mono_f
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · let T := ShortComplex.mk (S.i 0) (S.π 0 ≫ S.i 1) (by
        rw [← Category.assoc, S.w, zero_comp])
      let ψ : ShortComplex.mk (S.i 0) (S.π 0) (S.w 0) ⟶ T :=
        { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := S.i 1
          comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
          comm₂₃ := Category.id_comp _ }
      have : Epi ψ.τ₁ := inferInstanceAs (Epi (𝟙 _))
      have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
      have : Mono ψ.τ₃ := (S.exact 1).mono_f
      have hT : T.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mp (S.exact 0).exact
      have ha : S.aug.f 0 = S.i 0 :=
        CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (C := S.complex) _ _
      refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨hT, (S.exact 0).mono_f⟩
      exact ShortComplex.isoMk (Iso.refl (S.M 0)) (Iso.refl (S.N 0)) (Iso.refl (S.N 1))
        ((Category.id_comp _).trans (ha.symm.trans (Category.comp_id _).symm))
        ((Category.id_comp _).trans ((S.complex_d 0).symm.trans (Category.comp_id _).symm))
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · exact S.exactAt n
    · apply CochainComplex.exactAt_succ_single_obj⟩

/-- The spliced resolution in the category used for right derived functors. -/
@[expose] def Splice.plus : CochainComplex.Plus C :=
  ⟨S.complex.extend ComplexShape.embeddingUpNat, 0, by infer_instance⟩

/-- The augmentation as a map of bounded below complexes. -/
@[expose] def Splice.plusAug : inDegreeZero (S.M 0) ⟶ S.plus :=
  ObjectProperty.homMk ((HomologicalComplex.extendSingleIso _ _ _ _ (by simp)).inv ≫
    (ComplexShape.embeddingUpNat.extendFunctor C).map S.aug)

theorem Splice.plusAug_quasi : QuasiIso S.plusAug.hom := by
  have := S.aug_quasi
  have : QuasiIso ((ComplexShape.embeddingUpNat.extendFunctor C).map S.aug) :=
    inferInstanceAs (QuasiIso (HomologicalComplex.extendMap S.aug _))
  let j := HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat (S.M 0) 0 0 (by simp)
  have : QuasiIso j.inv := inferInstance
  exact quasiIso_comp j.inv ((ComplexShape.embeddingUpNat.extendFunctor C).map S.aug)

theorem Splice.plus_prop (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (hz : ∀ X, IsZero X → P X) (h : ∀ k, P (S.N k)) (n : ℤ) : P (S.plus.obj.X n) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact P.prop_of_iso (S.complex.extendXIso ComplexShape.embeddingUpNat rfl).symm (h k)
  · exact hz _ (CochainComplex.isZero_of_isStrictlyGE (S.complex.extend _) 0 _ (by lia))

/-- A class of objects which embeds into P with cokernels again in the class
has resolutions by objects of P. -/
theorem exists_splice (Q P : ObjectProperty C)
    (h : ∀ M, Q M → ∃ (N : C) (i : M ⟶ N), Mono i ∧ P N ∧ Q (cokernel i))
    (M : C) (hM : Q M) : ∃ S : Splice (C := C), S.M 0 = M ∧ ∀ k, P (S.N k) := by
  choose N i mono hP hQ using h
  let s : ℕ → {M // Q M} := fun k => Nat.rec ⟨M, hM⟩ (fun _ X => ⟨_, hQ X.val X.property⟩) k
  refine ⟨⟨fun k => (s k).val, fun k => N _ (s k).property, fun k => i _ (s k).property,
    fun k => cokernel.π (i _ (s k).property), fun k => cokernel.condition _, fun k => ?_⟩,
    rfl, fun k => hP _ _⟩
  have := mono _ (s k).property
  exact { exact := ShortComplex.exact_cokernel _ }

end Splice

section Transfer

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ E) (G : D ⥤ E) (L : C ⥤ D) [F.Additive] [G.Additive] [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] (t : F ⟶ L ⋙ G)

/-- The derived unit is invertible on a bounded below complex of acyclic objects. -/
private theorem unit_isIso_of_acyclic (K : CochainComplex.Plus C)
    (h : ∀ n, F.rightAcyclic (K.obj.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n, hn⟩ := K.property
  have : K.obj.IsStrictlyGE n := hn
  obtain ⟨I, -, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  have hI (n : ℤ) : F.rightAcyclic (J.obj.X n) := by
    have : Injective (J.obj.X n) := (I.obj.X n).property
    exact F.rightAcyclic_of_injective _
  have hi' : QuasiIso i.hom := hi
  have hq := F.quasiIso_mapHomologicalComplex_of_rightAcyclic i.hom K.property J.property h hI
  have a : IsIso (Plus.Q.map (F.mapCochainComplexPlus.map i)) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso E) _ hq
  have b : IsIso (Plus.Q.map i) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso C) _ hi
  have e := F.rightDerivedFunctorPlusUnit.naturality i
  have c : IsIso (F.rightDerivedFunctorPlusUnit.app J) := inferInstance
  have d : IsIso (F.rightDerivedFunctorPlusUnit.app K ≫
      (Plus.Q ⋙ F.rightDerivedFunctorPlus).map i) := by
    rw [← e]
    exact IsIso.comp_isIso' a c
  have b' : IsIso ((Plus.Q ⋙ F.rightDerivedFunctorPlus).map i) :=
    inferInstanceAs (IsIso (F.rightDerivedFunctorPlus.map (Plus.Q.map i)))
  exact IsIso.of_isIso_comp_right _ ((Plus.Q ⋙ F.rightDerivedFunctorPlus).map i)

/-- Restriction is invertible on a complex whose terms are acyclic on both
sides, if it is invertible on the ordinary values of each term. -/
private theorem transfer_isIso_of_acyclic (K : CochainComplex.Plus C)
    (hF : ∀ n, F.rightAcyclic (K.obj.X n)) (hG : ∀ n, G.rightAcyclic (L.obj (K.obj.X n)))
    (ht : ∀ n, IsIso (t.app (K.obj.X n))) : IsIso ((transfer F G L t).app K) := by
  have a := unit_isIso_of_acyclic F K hF
  have b := unit_isIso_of_acyclic G (L.mapCochainComplexPlus.obj K) hG
  have c : IsIso (t.mapCochainComplexPlus.app K) := by
    have : ∀ n, IsIso (((NatTrans.mapHomologicalComplex t (.up ℤ)).app K.obj).f n) := ht
    have : IsIso ((NatTrans.mapHomologicalComplex t (.up ℤ)).app K.obj) :=
      HomologicalComplex.Hom.isIso_of_components _
    exact (ObjectProperty.isIso_hom_iff _).mp this
  have e := transfer_unit F G L t K
  have d : IsIso (F.rightDerivedFunctorPlusUnit.app K ≫ (transfer F G L t).app K) := by
    rw [e]
    exact IsIso.comp_isIso' inferInstance b
  exact IsIso.of_isIso_comp_left (F.rightDerivedFunctorPlusUnit.app K) _

/-- The terms used to detect invertibility of a derived restriction. -/
private def transferGood : ObjectProperty C := fun N =>
  F.rightAcyclic N ∧ G.rightAcyclic (L.obj N) ∧ IsIso (t.app N)

/-- If every object of a class embeds into a good object with cokernel in the
class, the derived restriction is invertible on the whole class. -/
private theorem transferZero_isIso_of_resolution (Q : ObjectProperty C)
    (h : ∀ M, Q M → ∃ (N : C) (i : M ⟶ N), Mono i ∧ transferGood F G L t N ∧ Q (cokernel i))
    (M : C) (hM : Q M) : IsIso (transferZero F G L t (𝟙 (L.obj M))) := by
  obtain ⟨S, rfl, hS⟩ := exists_splice Q _ h M hM
  have : (transferGood F G L t).IsClosedUnderIsomorphisms := ⟨fun e ⟨a, b, c⟩ =>
    ⟨F.rightAcyclic.prop_of_iso e a, G.rightAcyclic.prop_of_iso (L.mapIso e) b,
      (NatTrans.isIso_app_iff_of_iso t e).mp c⟩⟩
  have hz (X : C) (hX : IsZero X) : transferGood F G L t X := by
    have hL := L.map_isZero hX
    have := hX.injective
    have := hL.injective
    exact ⟨F.rightAcyclic_of_injective X, G.rightAcyclic_of_injective _,
      (F.map_isZero hX).isIso (G.map_isZero hL) _⟩
  have hg := S.plus_prop _ hz hS
  have a := transfer_isIso_of_acyclic F G L t S.plus (fun n => (hg n).1) (fun n => (hg n).2.1)
    (fun n => (hg n).2.2)
  have hq : CochainComplex.Plus.quasiIso C S.plusAug := S.plusAug_quasi
  have b : IsIso ((Plus.Q ⋙ F.rightDerivedFunctorPlus).map S.plusAug) := by
    have : IsIso (Plus.Q.map S.plusAug) := Localization.inverts Plus.Q _ _ hq
    exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlus.map (Plus.Q.map S.plusAug)))
  have c := transfer_inverts G L S.plusAug hq
  have e := (transfer F G L t).naturality S.plusAug
  have d : IsIso ((transfer F G L t).app (inDegreeZero (S.M 0))) := by
    have : IsIso ((transfer F G L t).app (inDegreeZero (S.M 0)) ≫
        (L.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus).map S.plusAug) := by
      rw [← e]
      exact IsIso.comp_isIso' b a
    exact IsIso.of_isIso_comp_right _
      ((L.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus).map S.plusAug)
  have f : IsIso (singleMap L (𝟙 (L.obj (S.M 0)))) := by
    apply (ObjectProperty.isIso_hom_iff _).mp
    change IsIso ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app (S.M 0) ≫
      (CochainComplex.singleFunctor D 0).map (𝟙 _))
    infer_instance
  unfold transferZero
  exact IsIso.comp_isIso' d inferInstance


/-- The preceding criterion in terms of ordinary derived functors. -/
theorem transferZero_isIso_of_embedding [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (Q : ObjectProperty C)
    (h : ∀ M, Q M → ∃ (N : C) (i : M ⟶ N), Mono i ∧
      (∀ n, 0 < n → IsZero ((F.rightDerived n).obj N)) ∧
      (∀ n, 0 < n → IsZero ((G.rightDerived n).obj (L.obj N))) ∧
      IsIso (t.app N) ∧ Q (cokernel i))
    (M : C) (hM : Q M) : IsIso (transferZero F G L t (𝟙 (L.obj M))) := by
  refine transferZero_isIso_of_resolution F G L t Q (fun M hM => ?_) M hM
  obtain ⟨N, i, hi, a, b, c, d⟩ := h M hM
  exact ⟨N, i, hi, ⟨(Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat F N).mpr a,
    (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat G _).mpr b, c⟩, d⟩

end Transfer

end Masullo.Foundations.PrismaticSite.SplitDescent
