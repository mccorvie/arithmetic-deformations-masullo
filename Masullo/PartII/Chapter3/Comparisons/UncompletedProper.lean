module

public import Masullo.PartII.Chapter2.Globalisation
public import Masullo.PartII.Chapter3.Completed.DeRhamComparison
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.GeneralBase
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.OriginalComparison
import Masullo.PartII.Chapter3.Comparisons.UncompletedProper_Imports

/-!
# Finiteness for smooth proper schemes over the uncompleted site

Paper: Complete Corollary II.3.3.3.4, p. 181 (AD-IV 3.2.5).

Let `G` be a normalized all-orders prism on a Noetherian base `A`, not assumed `I`-complete, which is
`I`-crystalline, and let `f : X ⟶ Spec (A/I)` be smooth and proper. The complex
`C_A(X) = LΛ_I C_A^fac(X)` is the derived `I`-completion of the cohomology `RΓ(P_fac(X/A), 𝒪_P)`
of the uncompleted site of Part II, Chapter 2 (`Masullo.PartII.Chapter2.siteCohomology`). It lives
over the completion `Â = lim A/I^s`. This file builds it as an object of `D(Â)`
(`completedSiteComplex`) and states the three clauses of the corollary: it is perfect over `Â`
(`uncompleted_proper_perfect`), every cohomology module is finite over `Â`
(`uncompleted_proper_finite`) and only finitely many are nonzero (`uncompleted_proper_finite_support`).
-/

public section
noncomputable section

namespace Masullo.ADIV.UncompletedProper

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
attribute [local instance] HasDerivedCategory.standard

universe u

/-! ### The lifting lemma over a normalized complete base

Copies, with the prefix `p28ii3334_`, of the private lifting lemmas of
`Masullo.PartII.Chapter3.Completed.DeRhamComparison` (Corollary II.3.3.3.4 over a complete base):
a derived complete complex whose derived reduction is perfect is perfect. -/

section Lift

open scoped AlgebraicGeometry DirectSum Classical
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable {A : Type u} [CommRing A] {G : GlobalPrism A}

/-- A linear functor intertwines the two telescope maps via its product comparison. -/
private theorem p28ii3334_shift_map_iff {A C D : Type*} [CommRing A] [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear A C] [Linear A D]
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D] (F : C ⥤ D) [F.Additive] [F.Linear A]
    (M : C) (x : A) [IsIso (piComparison F (fun _ : ℕ => M))] :
    IsIso (F.map (oneSubSmulShift M x)) ↔ IsDerivedCompleteAt (F.obj M) x := by
  let e := piComparison F (fun _ : ℕ => M)
  have he : F.map (oneSubSmulShift M x) ≫ e = e ≫ oneSubSmulShift (F.obj M) x := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, piComparison_comp_π, ← F.map_comp, oneSubSmulShift_π,
      F.map_sub, F.map_smul, Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub,
      Linear.comp_smul, piComparison_comp_π, piComparison_comp_π]
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_right_iff _ e, he, isIso_comp_left_iff]

private theorem p28ii3334_shift_module_iff {A : Type*} [CommRing A] (M : ModuleCat A) (x : A) :
    IsDerivedCompleteAt M x ↔ Function.Bijective (fun z : ℕ → M => fun k => z k - x • z (k + 1)) := by
  let e := ModuleCat.piIsoPi (fun _ : ℕ => M)
  let d := ModuleCat.ofHom (LinearMap.id - x • LinearMap.funLeft A M Nat.succ)
  have h : e.inv ≫ oneSubSmulShift M x = d ≫ e.inv := by
    apply Pi.hom_ext
    intro n
    simp only [e, Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      ModuleCat.piIsoPi_inv_kernel_ι]
    ext z
    rfl
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_left_iff e.inv, h, isIso_comp_right_iff,
    ConcreteCategory.isIso_iff_bijective]
  rfl

section

open scoped Pointwise
open StacksDraft.PseudoCoherence CochainComplex.DerivedExtensionScalars

/-- On a termwise flat complex, reduction modulo a regular generator, or modulo zero,
induces an injection from reduced cohomology into the cohomology of the reduction. -/
private theorem p28ii3334_reduction_homology_injection (I : Ideal A) (s : A) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (hf : ∀ i, Module.Flat A (P.X i)) (i : ℤ) :
    let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
    let U := ModuleCat.restrictScalars (Ideal.Quotient.mk I)
    ∃ j : (P.homology i ⧸ (s • (⊤ : Submodule A (P.homology i)))) →ₗ[A]
      U.obj (((F.mapHomologicalComplex (.up ℤ)).obj P).homology i), Function.Injective j := by
  intro F U
  let V := F ⋙ U
  let η := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).unit
  let q (L : ModuleCat.{u} A) : V.obj L ≃ₗ[A] L ⧸ (I • (⊤ : Submodule A L)) :=
    TensorProduct.quotTensorEquivQuotSMul L I
  have hq (L : ModuleCat.{u} A) (x : L) :
      q L (η.app L x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x
  have hker (L : ModuleCat.{u} A) (x : L) : η.app L x = 0 ↔ x ∈ s • (⊤ : Submodule A L) := by
    rw [← (q L).map_eq_zero_iff, hq, Submodule.Quotient.mk_eq_zero, hs,
      Submodule.ideal_span_singleton_smul]
  have hepi (L : ModuleCat.{u} A) : Epi (η.app L) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (q L z)
    exact ⟨x, (q L).injective ((hq L x).trans hx)⟩
  let ρ : P ⟶ (V.mapHomologicalComplex (.up ℤ)).obj P :=
    { f n := η.app (P.X n)
      comm' _ _ _ := (η.naturality _).symm }
  let l := HomologicalComplex.homologyMap ρ i
  have hk : s • (⊤ : Submodule A (P.homology i)) = LinearMap.ker l.hom := by
    rcases hr with rfl | hr
    · have (n : ℤ) : IsIso (ρ.f n) := by
        apply (ConcreteCategory.isIso_iff_bijective _).mpr
        refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (ModuleCat.epi_iff_surjective _).mp (hepi _)⟩
        intro x hx
        simpa only [zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot] using (hker _ x).mp hx
      have : IsIso ρ := HomologicalComplex.Hom.isIso_of_components _
      have : IsIso l := inferInstanceAs (IsIso ((HomologicalComplex.homologyFunctor _ _ i).map ρ))
      rw [zero_smul, Submodule.zero_eq_bot, LinearMap.ker_eq_bot_of_injective (ModuleCat.mono_iff_injective l |>.mp inferInstance)]
    · let S := ShortComplex.mk (s • 𝟙 P) ρ (by
        ext n x
        exact (hker (P.X n) _).mpr ⟨x, trivial, rfl⟩)
      have hS : S.ShortExact := by
        apply HomologicalComplex.shortExact_of_degreewise_shortExact
        intro n
        have hreg : IsSMulRegular (P.X n) s :=
          Module.Flat.isSMulRegular_of_isRegular ((Commute.isRegular_iff (Commute.all s)).mpr hr)
        refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr hreg) (hepi _)
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        obtain ⟨y, _, hy⟩ := (hker _ x).mp hx
        exact ⟨y, hy⟩
      have he := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (hS.homology_exact₂ i)
      change LinearMap.range (HomologicalComplex.homologyMap (s • 𝟙 P) i).hom = _ at he
      rw [← he, HomologicalComplex.homologyMap,
        show (HomologicalComplex.shortComplexFunctor _ _ i).map (s • 𝟙 P) =
          s • 𝟙 ((HomologicalComplex.shortComplexFunctor _ _ i).obj P) by rfl,
        ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
      ext x
      exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, trivial, hy⟩⟩
  let T := (F.mapHomologicalComplex (.up ℤ)).obj P
  let e : ((V.mapHomologicalComplex _).obj P).homology i ≅ U.obj (T.homology i) :=
    (T.sc i).mapHomologyIso U
  let k := (Submodule.quotEquivOfEq _ _ hk).trans (LinearMap.quotKerEquivRange l.hom)
  exact ⟨e.toLinearEquiv.toLinearMap.comp (l.hom.range.subtype.comp k.toLinearMap),
    e.toLinearEquiv.injective.comp (Subtype.val_injective.comp k.injective)⟩
/-- Over a Noetherian ring the successive kernels of finite free covers are finite. -/
private theorem p28ii3334_finite_module_pseudo [IsNoetherianRing A]
    (L : ModuleCat.{u} A) [Module.Finite A L] : IsModulePseudoCoherent (R := A) L := by
  have h (n : ℕ) (M : ModuleCat.{u} A) [Module.Finite A M] :
      IsModulePseudoCoherentFrom (R := A) M (-(n : ℤ)) := by
    induction n generalizing M with
    | zero => exact (modulePseudoCoherent_iff_finiteness_and_resolutions_of_small (R := A) M).1.mpr inferInstance
    | succ n ih =>
      obtain ⟨F, hfin, hfree, p, hp⟩ := exists_finite_free_epi M
      have : Module.Finite A (↑(kernel p) : Type u) := Module.Finite.of_injective (kernel.ι p).hom
        ((ModuleCat.mono_iff_injective _).mp inferInstance)
      let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
      have hS : S.ShortExact := ⟨ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)⟩
      apply _root_.PseudoCoherence.isPseudoCoherent_of_distinguished_one (-(↑(n + 1)))
        hS.singleTriangle hS.singleTriangle_distinguished
      · rw [show -(↑(n + 1) : ℤ) + 1 = -(n : ℤ) by omega]
        exact ih (kernel p)
      · exact ⟨(CochainComplex.singleFunctor _ 0).obj F, isBoundedFiniteFree_single F 0, 𝟙 _,
          fun _ _ => by dsimp; infer_instance, by dsimp; infer_instance⟩
  apply (pseudoCoherent_iff_all _).mpr
  intro m
  exact IsPseudoCoherentFrom.mono (h (-m).toNat L) (by omega)

/-- Cohomology carries the categorical telescope to the recurrence on sequences of elements. -/
private theorem p28ii3334_complete_homology (I : Ideal A) (M : DerivedCategory (ModuleCat.{u} A))
    (hc : _root_.IsDerivedComplete I M) (i : ℤ) :
    TauCeti.IsDerivedComplete I ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj M) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} A) i
  have : Functor.Linear A (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (.up ℤ) i) := by
    refine ⟨fun g r => ?_⟩
    change HomologicalComplex.homologyMap (r • g) i = r • HomologicalComplex.homologyMap g i
    rw [HomologicalComplex.homologyMap, HomologicalComplex.homologyMap,
      show (HomologicalComplex.shortComplexFunctor _ (.up ℤ) i).map (r • g) =
        r • (HomologicalComplex.shortComplexFunctor _ (.up ℤ) i).map g by rfl]
    exact ShortComplex.homologyMap_smul _ _
  have : H.Linear A :=
    (Localization.functor_linear_iff DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) A
      (DerivedCategory.Q ⋙ H) H).mp (Functor.linear_of_iso A (DerivedCategory.homologyFunctorFactors _ i).symm)
  have : IsIso (piComparison H (fun _ : ℕ => M)) :=
    Stacks.DerivedProducts.isIso_piComparison_homologyFunctor _ i
  apply TauCeti.isDerivedComplete_iff.mpr
  intro x hx
  have : IsIso (oneSubSmulShift M x) := hc x hx
  have h := (p28ii3334_shift_module_iff (H.obj M) x).mp ((p28ii3334_shift_map_iff H M x).mp (Functor.map_isIso _ _))
  exact (show (fun z : ℕ → H.obj M => fun k => z k - x • z (k+1)) =
    ⇑(TauCeti.telescope (H.obj M) x) from funext fun z => funext fun k =>
      (TauCeti.telescope_apply x z k).symm) ▸ h

/-- Derived Nakayama lifts finite generation and the upper cohomological bound
from the reduction of a termwise flat representative. -/
private theorem p28ii3334_pseudo_of_complete_reduction {G : GlobalPrism A} (N : Normalization G)
    (M : DerivedCategory (ModuleCat.{u} A)) (hc : _root_.IsDerivedComplete G.I M)
    (hp : StacksDraft.Perfect.IsPerfect ((derivedReduction G).obj M)) :
    IsPseudoCoherent M := by
  have := N.noetherian
  have := N.complete
  obtain ⟨s, hs, hr⟩ : ∃ s : A, G.I = Ideal.span {s} ∧ (s = 0 ∨ IsLeftRegular s) := by
    rcases N.principal with h | ⟨s, hr, hs⟩
    · exact ⟨0, h.trans Ideal.span_singleton_zero.symm, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr hr⟩
  have hsI : s ∈ G.I := hs ▸ Ideal.subset_span (Set.mem_singleton s)
  obtain ⟨P, p, hP, hf, hqp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u}
    (DerivedCategory.Q.objPreimage M)
  let e : DerivedCategory.Q.obj P ≅ M := asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso M
  let F := ModuleCat.extendScalars (Ideal.Quotient.mk G.I)
  let T : CochainComplex (ModuleCat.{u} (A ⧸ G.I)) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj P
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)
  have hi := D.comparison_isIso_of_kFlat P hP
  let d : (derivedReduction G).obj M ≅ DerivedCategory.Q.obj T :=
    D.functor.mapIso e.symm ≪≫ @asIso _ _ _ _ (D.comparison.app P) hi
  obtain ⟨Q, a, b, hQa, hQb, hfin, _, ⟨eQ⟩⟩ := hp
  let d' (i : ℤ) : T.homology i ≅ Q.homology i :=
    ((DerivedCategory.homologyFunctorFactors _ i).app T).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso (d.symm ≪≫ eQ) ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app Q
  let e' (i : ℤ) : (DerivedCategory.homologyFunctor _ i).obj M ≅ P.homology i :=
    (DerivedCategory.homologyFunctor _ i).mapIso e.symm ≪≫ (DerivedCategory.homologyFunctorFactors _ i).app P
  have hPcomplete (i : ℤ) : TauCeti.IsDerivedComplete G.I (P.homology i) :=
    (p28ii3334_complete_homology G.I M hc i).of_linearEquiv (e' i).toLinearEquiv
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk G.I)
  apply (pseudoCoherentFrom_and_pseudoCoherent_of_boundedAbove_cohomology M ⟨b, ?_⟩).2
  · intro i
    obtain ⟨j, hj⟩ := p28ii3334_reduction_homology_injection G.I s hs hr P hf i
    have := hfin i
    have : IsNoetherian (A ⧸ G.I) (Q.cycles i) :=
      isNoetherian_of_injective (Q.iCycles i).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
    have : Module.Finite (A ⧸ G.I) (Q.homology i) :=
      Module.Finite.of_surjective (Q.homologyπ i).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    have : Module.Finite (A ⧸ G.I) (T.homology i) := Module.Finite.equiv (d' i).symm.toLinearEquiv
    have : Module.Finite (A ⧸ G.I) (U.obj (T.homology i)) := inferInstanceAs (Module.Finite (A ⧸ G.I) (T.homology i))
    have : IsScalarTower A (A ⧸ G.I) (U.obj (T.homology i)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : Module.Finite A (U.obj (T.homology i)) := Module.Finite.trans (A ⧸ G.I) _
    have := TauCeti.IsDerivedComplete.finite_of_finite_quotient_smul (.of_isAdicComplete (I := G.I))
      (hPcomplete i) hsI (Module.Finite.of_injective j hj)
    have := Module.Finite.equiv (M := P.homology i) (e' i).symm.toLinearEquiv
    exact p28ii3334_finite_module_pseudo _
  · intro i hbi
    obtain ⟨j, hj⟩ := p28ii3334_reduction_homology_injection G.I s hs hr P hf i
    have hz := (Q.isZero_of_isLE b i hbi).of_iso (d' i)
    have hsub := ModuleCat.isZero_iff_subsingleton.mp hz
    have hbot := (hPcomplete i).eq_bot_of_le_pointwise_smul hsI (K := ⊤) (by
      intro x _
      apply (Submodule.Quotient.mk_eq_zero _).mp
      exact hj (hsub.elim _ _))
    apply IsZero.of_iso _ (e' i)
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact ⟨fun x y => (Submodule.mem_bot A).mp (hbot ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule A _))) |>.trans
      ((Submodule.mem_bot A).mp (hbot ▸ (Submodule.mem_top : y ∈ (⊤ : Submodule A _)))).symm⟩

/-- Over the complete base, every closed point factors through the special fibre,
so its Tor amplitude bounds also apply to the complex over the base. -/
private theorem p28ii3334_perfect_of_pseudo_reduction (N : Normalization G)
    (M : DerivedCategory (ModuleCat.{u} A)) (hM : StacksDraft.PseudoCoherence.IsPseudoCoherent M)
    (hp : StacksDraft.Perfect.IsPerfect ((derivedReduction G).obj M)) :
    StacksDraft.Perfect.IsPerfect M := by
  obtain ⟨P, a, b, ha, hb, _, hproj, ⟨e⟩⟩ := hp
  have hc := StacksDraft.Perfect.isPerfect_and_torAmplitude_iff_fibreCohomologyVanishes.{u,0} M hM a b
  apply (hc.1.mpr (hc.2.mpr ?_)).1
  intro m i hi
  have := N.complete
  have hker : G.I ≤ RingHom.ker (algebraMap A m.asIdeal.ResidueField) := by
    rw [Ideal.ker_algebraMap_residueField]
    exact (IsAdicComplete.le_jacobson G.I).trans (Ring.jacobson_le_of_isMaximal m.asIdeal)
  let g := Ideal.Quotient.lift G.I (algebraMap A m.asIdeal.ResidueField) hker
  let F := ModuleCat.extendScalars.{u,u,u} g
  let D := totalDerivedExtensionScalars.{u,u,0} g
  have : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj g).isLeftAdjoint
  have (j : ℤ) : Projective (P.X j) := by
    have := hproj j
    infer_instance
  have hcomparison : IsIso (D.comparison.app P) := D.comparison_isIso_of_projective P b
  let E : CochainComplex (ModuleCat.{u} m.asIdeal.ResidueField) ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have he : (totalDerivedExtensionScalars.{u,u,0} (algebraMap A m.asIdeal.ResidueField)).functor.obj M ≅
      DerivedCategory.Q.obj E := by
    rw [← Ideal.Quotient.lift_comp_mk G.I (algebraMap A m.asIdeal.ResidueField) hker]
    exact (totalDerivedExtensionScalarsComp.{u,0} (Ideal.Quotient.mk G.I) g).symm.app M ≪≫
      D.functor.mapIso e ≪≫ @asIso _ _ _ _ (D.comparison.app P) hcomparison
  have hzero : IsZero (E.homology i) := by
    rcases hi with hi | hi
    · have : E.IsStrictlyGE a := inferInstance
      exact E.isZero_of_isGE a i hi
    · have : E.IsStrictlyLE b := inferInstance
      exact E.isZero_of_isLE b i hi
  exact (StacksDraft.Perfect.fibreCohomologyVanishes_iff_isZero_homology m.asIdeal M hM i).mpr
    (hzero.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso he ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app E))



/-- Paper: Complete Corollary II.3.3.3.4, p. 181. Over the normalized complete base, lift
perfectness of the derived special fibre of a derived complete complex. -/
private theorem p28ii3334_perfect_of_complete_reduction (_N : Normalization G)
    (M : DerivedCategory (ModuleCat.{u} A)) (_ : _root_.IsDerivedComplete G.I M)
    (_ : StacksDraft.Perfect.IsPerfect ((derivedReduction G).obj M)) :
    StacksDraft.Perfect.IsPerfect M := by
  rename_i hc hp
  exact p28ii3334_perfect_of_pseudo_reduction _N M (p28ii3334_pseudo_of_complete_reduction _N M hc hp) hp


end

end Lift

section DeRhamPerfect

open StacksDraft.StupidFiltration

/-- A bounded-below termwise injective resolution computes the derived image
used by the filtration by form degree. -/
private theorem p28ii3334_derivedObjNat_resolution {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    {R : Type*} [CommRing R] (F : C ⥤ ModuleCat R) [F.Additive]
    {K L : CochainComplex C ℕ} (t : K ⟶ L) (_ : QuasiIso t) (hL : ∀ n, Injective (L.X n)) :
    Nonempty (derivedObjNat F K ≅ DerivedCategory.Q.obj
      ((F.mapHomologicalComplex (.up ℤ)).obj (L.extend ComplexShape.embeddingUpNat))) := by
  let e := ComplexShape.embeddingUpNat
  let Y := L.extend e
  have inj (i : ℤ) : Injective (Y.X i) := by
    by_cases h : 0 ≤ i
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact Injective.of_iso (L.extendXIso e (i := j) rfl).symm (hL j)
    · exact (CochainComplex.isZero_of_isStrictlyGE Y 0 i (lt_of_not_ge h)).injective
  let Z : CochainComplex (InjectiveObject C) ℤ := HomologicalComplex.liftObjectProperty _ Y inj
  have hZ : Z.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact inferInstanceAs (CochainComplex.IsStrictlyGE (L.extend ComplexShape.embeddingUpNat) 0)
  let J : CochainComplex.Plus (InjectiveObject C) := ⟨Z, 0, hZ⟩
  let J' := (InjectiveObject.ι C).mapCochainComplexPlus.obj J
  let K' : CochainComplex.Plus C := ⟨K.extend e, 0, inferInstanceAs (CochainComplex.IsStrictlyGE (K.extend e) 0)⟩
  let k : DerivedCategory.Plus.Q.obj K' ≅ DerivedCategory.Plus.Q.obj J' :=
    DerivedCategory.Plus.ι.preimageIso (asIso (DerivedCategory.Q.map (HomologicalComplex.extendMap t e)))
  exact ⟨DerivedCategory.Plus.ι.mapIso
    (F.rightDerivedFunctorPlus.mapIso ((DerivedCategory.Plus.quotientCompQhIso C).app K' ≪≫ k) ≪≫
      (asIso (F.rightDerivedFunctorPlusUnit.app J')).symm) ≪≫
    (DerivedCategory.Plus.QCompιIso _).app (F.mapCochainComplexPlus.obj J')⟩

/-- Paper: Complete Corollary II.3.3.3.4, p. 181 (helper). The Zariski hypercohomology of the
relative de Rham complex of a smooth proper scheme over a Noetherian affine base is perfect
(Stacks, Tag 0FM0): it is the relative de Rham cohomology `affineDeRham`, computed from another
injective resolution. -/
private theorem p28ii3334_zariskiDeRham_perfect {B : Type u} [CommRing B] [IsNoetherianRing B]
    {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B)) [Smooth g] [IsProper g] :
    StacksDraft.Perfect.IsPerfect (zariskiDeRhamCohomology g) := by
  let _ : EnoughInjectives (_root_.SheafOfModules.{u} (relativeFormsScalars g)) :=
    IsGrothendieckAbelian.enoughInjectives
  have : (RelativeDiagonal.affineBaseSections g).Additive := ⟨by intros; rfl⟩
  obtain ⟨hK, t, ht⟩ := (exists_deRhamResolution g).choose_spec
  obtain ⟨e₁⟩ := p28ii3334_derivedObjNat_resolution (RelativeDiagonal.affineBaseSections g)
    (K := relativeDeRham g) t ht hK
  obtain ⟨hK2, t2, ht2⟩ := (RelativeDiagonal.affineResolution_exists g).choose_spec
  obtain ⟨e₂⟩ := p28ii3334_derivedObjNat_resolution (RelativeDiagonal.affineBaseSections g)
    (K := ADIV.relativeDeRhamComplex g) t2 ht2 hK2
  refine StacksDraft.Perfect.isPerfect_of_iso ?_ (RelativeDiagonal.Fibre.affineDeRham_perfect g inferInstance)
  exact e₁.symm ≪≫ e₂
end DeRhamPerfect

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

variable (G) in
/-- Paper: Complete Corollary II.3.3.3.4, p. 181 (setup). The ideal `IÂ` of the `I`-adic completion
`Â = AdicCompletion G.I A`, the extension of `I`. -/
@[expose] def completedIdeal : Ideal (AdicCompletion G.I A) :=
  G.I.map (algebraMap A (AdicCompletion G.I A))

/-- Paper: Complete Corollary II.3.3.3.4, p. 181 (setup). The ideal `IÂ` is finitely generated, as
the extension of the finitely generated ideal `I`. -/
theorem completedIdeal_fg : (completedIdeal G).FG :=
  Ideal.FG.map (CompletedSupplements.prismFg_I G) _

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. The complex `C_A(X) = LΛ_I C_A^fac(X)` as an
object of the derived category of the `I`-adic completion `Â = AdicCompletion G.I A`: the derived
`IÂ`-completion over `Â` of the derived extension of scalars `A → Â` of the cohomology
`RΓ(P_fac(X/A), 𝒪_P)` of the uncompleted site. -/
@[expose] def completedSiteComplex :
    DerivedCategory (ModuleCat.{u} (AdicCompletion G.I A)) :=
  (completionFunctor (completedIdeal G) completedIdeal_fg).obj
    ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
      (DerivedCategory.Plus.ι.obj (siteCohomology f N k)))

/-- Characterizing equation of `completedSiteComplex`. -/
theorem completedSiteComplex_def :
    completedSiteComplex f N k =
      (completionFunctor (completedIdeal G) completedIdeal_fg).obj
        ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
          (DerivedCategory.Plus.ι.obj (siteCohomology f N k))) := by rfl

/-- The `I`-adic completion of a Noetherian ring is Noetherian. -/
private theorem p28ii3334_noetherian (N : AllOrders.Normalized G) :
    IsNoetherianRing (AdicCompletion G.I A) := by
  have := N.noetherian
  infer_instance

private theorem p28ii3334_perfect_homology_finite {R : Type*} [CommRing R] [IsNoetherianRing R]
    {M : DerivedCategory (ModuleCat R)} (hp : StacksDraft.Perfect.IsPerfect M) (i : ℤ) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat R) i).obj M) := by
  obtain ⟨P, _, _, _, _, hfinite, _, ⟨e⟩⟩ := hp
  have := hfinite i
  have : IsNoetherian R (P.cycles i) :=
    isNoetherian_of_injective (P.iCycles i).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have : Module.Finite R (P.homology i) :=
    Module.Finite.of_surjective (P.homologyπ i).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  let h := (DerivedCategory.homologyFunctor (ModuleCat R) i).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app P
  exact Module.Finite.equiv (M := P.homology i) h.symm.toLinearEquiv

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. `C_A(X)` is derived `IÂ`-complete. -/
theorem completedSiteComplex_isDerivedComplete :
    _root_.IsDerivedComplete (completedIdeal G) (completedSiteComplex f N k) := by
  have h := DerivedCompletion.derivedCompletion_isReflection (AdicCompletion G.I A)
    (completionGenerators (completedIdeal G) completedIdeal_fg).val
  rw [(completionGenerators (completedIdeal G) completedIdeal_fg).property] at h
  exact h.1 _

/-- Paper: Complete Corollary II.3.3.3.4, p. 181 (helper). Reducing the derived extension of scalars
`A → Â` modulo the extended ideal is the derived extension of scalars along the residue map
`A/I → Â/Î` of the reduction of the original complex. -/
private theorem p28ii3334_reduction_baseChange (J : JointCompletion N)
    (Z : DerivedCategory (ModuleCat.{u} A)) :
    Nonempty ((derivedReduction J.prism).obj
      ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj Z) ≅
      (derivedBaseChange J.residueMap).obj ((derivedBaseChange (Ideal.Quotient.mk G.I)).obj Z)) := by
  have h : (Ideal.Quotient.mk J.prism.I).comp (algebraMap A (AdicCompletion G.I A)) =
      J.residueMap.comp (Ideal.Quotient.mk G.I) := RingHom.ext fun a => (J.residueMap_mk a).symm
  refine ⟨?_⟩
  refine (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp.{u, 0}
    (algebraMap A (AdicCompletion G.I A)) (Ideal.Quotient.mk J.prism.I)).app Z ≪≫ ?_
  rw [h]
  exact ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp.{u, 0}
    (Ideal.Quotient.mk G.I) J.residueMap).app Z).symm

section ReductionUnit

variable {R : Type u} [CommRing R]

private abbrev p28ii3334_res {S : Type u} [CommRing S] (φ : R →+* S) :
    DerivedCategory (ModuleCat.{u} S) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory

private theorem p28ii3334_map_smul {S : Type u} [CommRing S] (φ : R →+* S) (a : R)
    (X : DerivedCategory (ModuleCat.{u} S)) :
    (p28ii3334_res φ).map (φ a • 𝟙 X) = a • 𝟙 ((p28ii3334_res φ).obj X) := by
  let e := (DerivedCategory.Q (C := ModuleCat.{u} S)).objObjPreimageIso X
  let Y := (DerivedCategory.Q (C := ModuleCat.{u} S)).objPreimage X
  have h0 : ((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (φ a • 𝟙 Y) = a • 𝟙 _ := by
    ext n x
    rfl
  have h1 : (p28ii3334_res φ).map (φ a • 𝟙 (DerivedCategory.Q.obj Y)) = a • 𝟙 _ := by
    have hn := (ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryFactors.hom.naturality
      (φ a • 𝟙 Y)
    rw [← cancel_mono ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryFactors.hom.app Y)]
    have h2 : φ a • 𝟙 (DerivedCategory.Q.obj Y) = DerivedCategory.Q.map (φ a • 𝟙 Y) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    rw [h2]
    refine hn.trans ?_
    have h3 := (congrArg (DerivedCategory.Q (C := ModuleCat.{u} R)).map h0).trans
      ((Functor.map_smul _ a _).trans (congrArg (a • ·) (CategoryTheory.Functor.map_id _ _)))
    refine (congrArg (_ ≫ ·) h3).trans ?_
    refine (Linear.comp_smul _ _ _ _ a _).trans ?_
    refine (congrArg (a • ·) (Category.comp_id _)).trans ?_
    refine Eq.trans ?_ (Linear.smul_comp _ _ _ a _ _).symm
    exact congrArg (a • ·) (Category.id_comp _).symm
  rw [← cancel_epi ((p28ii3334_res φ).map e.hom), ← CategoryTheory.Functor.map_comp, Linear.comp_smul,
    Category.comp_id, ← Category.id_comp e.hom, ← Linear.smul_comp,
    CategoryTheory.Functor.map_comp, h1, Linear.smul_comp, Category.id_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]

/-- Restriction of scalars along `R → R/I` lands in derived `I`-complete objects: `I` acts by zero. -/
private theorem p28ii3334_res_complete (I : Ideal R) (T : DerivedCategory (ModuleCat.{u} (R ⧸ I))) :
    _root_.IsDerivedComplete I ((p28ii3334_res (Ideal.Quotient.mk I)).obj T) := by
  intro x hx
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨1, ?_⟩
  refine End.ext ?_
  rw [pow_one]
  have h := p28ii3334_map_smul (Ideal.Quotient.mk I) x T
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_smul, Functor.map_zero] at h
  show x • 𝟙 _ = (0 : End _).asHom
  rw [← h]
  simp

end ReductionUnit

/-- Paper: Complete Corollary II.3.3.3.4, p. 181 (helper; Stacks, derived completion). Derived
completion at a finitely generated ideal does not change the derived reduction modulo that ideal:
`Z ⊗^L R/I → Z^∧ ⊗^L R/I` is an isomorphism. The ideal may be given by any equal ideal `I'`. -/
private theorem p28ii3334_reduction_unit {R : Type u} [CommRing R] {I I' : Ideal R} (hI : I.FG)
    (h : I' = I) (Z : DerivedCategory (ModuleCat.{u} R)) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk I')).map ((completionUnit I hI).app Z)) := by
  subst h
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (Ideal.Quotient.mk I')
  let adj := @CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{u, u, 0}
    R (R ⧸ I') _ _ (Ideal.Quotient.mk I') _ _ D.functor D.comparison D.isLeftDerived
  have hc := DerivedCompletion.derivedCompletion_isReflection R
    (completionGenerators I' hI).val
  rw [(completionGenerators I' hI).property] at hc
  show IsIso (D.functor.map ((completionUnit I' hI).app Z))
  rw [isIso_iff_coyoneda_map_bijective]
  intro T
  have hb := hc.2 Z ((p28ii3334_res (Ideal.Quotient.mk I')).obj T) (p28ii3334_res_complete I' T)
  have e : (fun g : D.functor.obj ((completionFunctor I' hI).obj Z) ⟶ T =>
      D.functor.map ((completionUnit I' hI).app Z) ≫ g) =
      (adj.homEquiv Z T).symm ∘ (fun g => (completionUnit I' hI).app Z ≫ g) ∘
        adj.homEquiv ((completionFunctor I' hI).obj Z) T := by
    funext g
    simp only [Function.comp_apply]
    rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  rw [e]
  exact (adj.homEquiv Z T).symm.bijective.comp (hb.comp (adj.homEquiv _ T).bijective)

/-- Paper: Complete Corollary II.3.3.3.4, p. 181 (helper). The derived special fibre `C_A(X) ⊗^L Â/Î`
of the completed complex is perfect over `Â/Î`: it is the base change of the perfect
de Rham cohomology `RΓ(X, Ω^•_{X/A₀})` along the residue map `A/I → Â/Î`, since derived completion
does not change the reduction modulo `I`. -/
private theorem p28ii3334_reduction_perfect [Smooth f] [IsProper f] (hc : G.IsICrystalline)
    (J : JointCompletion N) :
    StacksDraft.Perfect.IsPerfect ((derivedReduction J.prism).obj (completedSiteComplex f N k)) := by
  have := N.noetherian
  obtain ⟨⟨L, ⟨e₁⟩, _, ⟨e₂⟩⟩, _⟩ := fac_site_classical_identification f N k hc
  have hDR : StacksDraft.Perfect.IsPerfect ((reduceToBase G.I).obj (siteCohomology f N k)) :=
    StacksDraft.Perfect.isPerfect_of_iso (e₁.symm ≪≫ e₂)
      (p28ii3334_zariskiDeRham_perfect f)
  have hbc := StacksDraft.Perfect.isPerfect_derivedExtensionScalars.{u, u, 0} J.residueMap _ hDR
  obtain ⟨u⟩ := p28ii3334_reduction_baseChange N J (DerivedCategory.Plus.ι.obj (siteCohomology f N k))
  have hu := p28ii3334_reduction_unit (R := AdicCompletion G.I A) completedIdeal_fg J.ideal_eq
    ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
      (DerivedCategory.Plus.ι.obj (siteCohomology f N k)))
  refine StacksDraft.Perfect.isPerfect_of_iso ?_ hbc
  exact (@asIso _ _ _ _ _ hu).symm ≪≫ u

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. For a normalized `I`-crystalline base and `X`
smooth and proper over `A₀ = A/I`, `C_A(X)` is a perfect complex of `Â`-modules, where
`Â = AdicCompletion G.I A`. -/
theorem uncompleted_proper_perfect [Smooth f] [IsProper f] (hc : G.IsICrystalline) :
    StacksDraft.Perfect.IsPerfect (completedSiteComplex f N k) := by
  obtain ⟨J⟩ := exists_jointCompletion N
  refine p28ii3334_perfect_of_complete_reduction J.normalization _ ?_
    (p28ii3334_reduction_perfect f N k hc J)
  have h := completedSiteComplex_isDerivedComplete f N k
  have e : J.prism.I = completedIdeal G := J.ideal_eq
  rw [e]
  exact h

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. Every cohomology module of `C_A(X)` is finite
over `Â`. -/
theorem uncompleted_proper_finite [Smooth f] [IsProper f] (hc : G.IsICrystalline) (i : ℤ) :
    Module.Finite (AdicCompletion G.I A)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} (AdicCompletion G.I A)) i).obj
        (completedSiteComplex f N k)) := by
  have := p28ii3334_noetherian N
  exact p28ii3334_perfect_homology_finite (uncompleted_proper_perfect f N k hc) i

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. Only finitely many cohomology modules of `C_A(X)`
are nonzero. -/
theorem uncompleted_proper_finite_support [Smooth f] [IsProper f] (hc : G.IsICrystalline) :
    {i : ℤ | ¬ IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} (AdicCompletion G.I A)) i).obj (completedSiteComplex f N k))}.Finite := by
  obtain ⟨P, a, b, hGE, hLE, _, _, ⟨e⟩⟩ := uncompleted_proper_perfect f N k hc
  let _ := hGE
  let _ := hLE
  refine (Set.finite_Icc a b).subset ?_
  intro i hi
  have h (hz : IsZero (P.homology i)) : False :=
    hi (hz.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{u} (AdicCompletion G.I A)) i).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (AdicCompletion G.I A)) i).app P))
  exact ⟨le_of_not_gt fun hlt => h (P.isZero_of_isGE a i hlt),
    le_of_not_gt fun hlt => h (P.isZero_of_isLE b i hlt)⟩

/-- Paper: Complete Corollary II.3.3.3.4, p. 181 (non-vacuity). The hypotheses of the three clauses
hold jointly over the integral prism `intPrism` (`I = 0`, `Â = ℤ`): it is normalized and
`I`-crystalline, and the identity of `Spec (ℤ/I)` is smooth and proper. -/
theorem uncompleted_proper_witness :
    ∃ (G : AllOrders.Prism ℤ) (N : AllOrders.Normalized G) (k : AllOrders.Choice),
      G.IsICrystalline ∧
      ∃ f : Spec (CommRingCat.of (ℤ ⧸ G.I)) ⟶ Spec (CommRingCat.of (ℤ ⧸ G.I)),
        Smooth f ∧ IsProper f ∧
        StacksDraft.Perfect.IsPerfect (completedSiteComplex f N k) := by
  have hs : Smooth (𝟙 (Spec (CommRingCat.of (ℤ ⧸ AllOrders.intPrism.I)))) := inferInstance
  have hp : IsProper (𝟙 (Spec (CommRingCat.of (ℤ ⧸ AllOrders.intPrism.I)))) := inferInstance
  exact ⟨AllOrders.intPrism, AllOrders.intNormalized, .all, AllOrders.intPrism_isICrystalline,
    𝟙 _, hs, hp, uncompleted_proper_perfect _ _ _ AllOrders.intPrism_isICrystalline⟩

end Masullo.ADIV.UncompletedProper
