module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Nakayama_Imports

/-!
# Derived completeness and reduction of cosimplicial test rings

Complete, Theorem II.3.7.1.2, pp. 203–204. A cone calculation permits
derived reductions even on tests with torsion. Use the ordinary telescope
on the individual modules to check completeness of the totalization.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.PartII.Chapter2
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u v

open HomologicalComplex AlgebraicTopology
open scoped Pointwise

section

variable {R : Type u} [CommRing R] {I : Ideal R}

private theorem pcs_dc_homology (S : ShortComplex (ModuleCat.{v} R))
    (h₁ : TauCeti.IsDerivedComplete I S.X₁)
    (h₂ : TauCeti.IsDerivedComplete I S.X₂)
    (h₃ : TauCeti.IsDerivedComplete I S.X₃) :
    TauCeti.IsDerivedComplete I S.homology :=
  (h₁.quotient_range (h₂.ker h₃ S.g.hom) S.moduleCatToCycles).of_linearEquiv
    S.moduleCatHomologyIso.symm.toLinearEquiv

private theorem pcs_acyclic (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (hK : ∀ n, TauCeti.IsDerivedComplete I (K.X n)) {r : R} (hr : r ∈ I)
    (h : (CochainComplex.mappingCone (r • 𝟙 K)).Acyclic) : K.Acyclic := by
  have hq := (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).mpr h
  intro n
  have hi := (quasiIsoAt_iff_isIso_homologyMap _ n).mp (hq.quasiIsoAt n)
  have hs : homologyMap (r • 𝟙 K) n = r • homologyMap (𝟙 K) n := by
    rw [HomologicalComplex.homologyMap, HomologicalComplex.homologyMap,
      show (HomologicalComplex.shortComplexFunctor _ (.up ℤ) n).map (r • 𝟙 K) =
        r • (HomologicalComplex.shortComplexFunctor _ (.up ℤ) n).map (𝟙 K) by rfl]
    exact ShortComplex.homologyMap_smul _ _
  rw [hs, homologyMap_id] at hi
  have hc : TauCeti.IsDerivedComplete I (K.homology n) :=
    pcs_dc_homology (K.sc n) (hK _) (hK _) (hK _)
  have he : (⊤ : Submodule R (K.homology n)) = ⊥ := by
    apply hc.eq_bot_of_le_pointwise_smul hr
    intro x _
    obtain ⟨y, hy⟩ := (ConcreteCategory.isIso_iff_bijective _).mp hi |>.2 x
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, Submodule.mem_top, hy⟩
  rw [exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  have hz (x : K.homology n) : x = 0 :=
    (Submodule.eq_bot_iff _).mp he x Submodule.mem_top
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private theorem pcs_dc_prod {M N : ModuleCat.{v} R}
    (hm : TauCeti.IsDerivedComplete I M) (hn : TauCeti.IsDerivedComplete I N) :
    TauCeti.IsDerivedComplete I (M × N) :=
  TauCeti.IsDerivedComplete.of_exact (g := LinearMap.inl R M N) (g' := LinearMap.snd R M N)
    LinearMap.inl_injective (fun z => ⟨fun hz => ⟨z.1, Prod.ext rfl hz.symm⟩,
      fun ⟨x, hx⟩ => hx ▸ (rfl : (LinearMap.inl R M N x).2 = 0)⟩) (fun n => ⟨(0,n), rfl⟩) hm hn

private theorem pcs_dc_cone {K L : CochainComplex (ModuleCat.{v} R) ℤ} (g : K ⟶ L)
    (hK : ∀ n, TauCeti.IsDerivedComplete I (K.X n))
    (hL : ∀ n, TauCeti.IsDerivedComplete I (L.X n)) (n : ℤ) :
    TauCeti.IsDerivedComplete I ((CochainComplex.mappingCone g).X n) :=
  (pcs_dc_prod (hK (n+1)) (hL n)).of_linearEquiv
    (HomologicalComplex.homotopyCofiber.XIsoBiprod g n (n+1) rfl ≪≫
      ModuleCat.biprodIsoProd _ _).symm.toLinearEquiv

private theorem pcs_dc_extend (K : CochainComplex (ModuleCat.{v} R) ℕ)
    (hK : ∀ n, TauCeti.IsDerivedComplete I (K.X n)) (j : ℤ) :
    TauCeti.IsDerivedComplete I ((K.extend ComplexShape.embeddingUpNat).X j) := by
  let e := ComplexShape.embeddingUpNat
  by_cases hj : ∃ n, e.f n = j
  · obtain ⟨n, hn⟩ := hj
    exact (hK n).of_linearEquiv (K.extendXIso e hn).symm.toLinearEquiv
  · have : Subsingleton ((K.extend e).X j) := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X e j (fun n eq => hj ⟨n, eq⟩))
    exact TauCeti.isDerivedComplete_iff.mpr (fun _ _ =>
      ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩)

open CochainComplex

/-- The map induced by a cochain map on derived reduction by one scalar. -/
@[expose] def scalarReduction {K L : CochainComplex (ModuleCat.{v} R) ℤ} (r : R) (f : K ⟶ L) :
    mappingCone (r • 𝟙 K) ⟶ mappingCone (r • 𝟙 L) :=
  mappingCone.map _ _ f f (by simp only [Linear.comp_smul, Linear.smul_comp,
    Category.id_comp, Category.comp_id])

private theorem pcs_cone_scalar {K L : CochainComplex (ModuleCat.{v} R) ℤ} (r : R) (f : K ⟶ L)
    (w : f ≫ (r • 𝟙 L) = (r • 𝟙 K) ≫ f) :
    mappingCone.map f f (r • 𝟙 K) (r • 𝟙 L) w = r • 𝟙 _ := by
  ext n : 1
  simp [mappingCone.ext_from_iff _ (n+1) n rfl, mappingCone.map,
    Linear.comp_smul, Linear.smul_comp]

private theorem pcs_mod_cone {K L : CochainComplex (ModuleCat.{v} R) ℤ} (r : R) (f : K ⟶ L)
    (h : QuasiIso (scalarReduction r f)) : (mappingCone (r • 𝟙 (mappingCone f))).Acyclic := by
  have w : f ≫ (r • 𝟙 L) = (r • 𝟙 K) ≫ f := by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  have ha := (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone (scalarReduction r f)).mp h
  rw [← pcs_cone_scalar r f w]
  exact fun n => (ha n).of_iso (FiniteFixed.exchangeIso f f _ _ w).symm

private theorem pcs_mod_lift {K L : CochainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L)
    (hk : ∀ n, TauCeti.IsDerivedComplete I (K.X n))
    (hl : ∀ n, TauCeti.IsDerivedComplete I (L.X n))
    {r : R} (hr : r ∈ I) (h : QuasiIso (scalarReduction r f)) : QuasiIso f :=
  (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone f).mpr
    (pcs_acyclic (mappingCone f) (pcs_dc_cone f hk hl) hr (pcs_mod_cone r f h))

end

section

variable {R : Type u} [CommRing R] {I : Ideal R}
  {C D : CosimplicialObject (CommAlgCat.{u+1} R)}

/-- The unlocalized alternating coface complex, extended to integer degrees. -/
@[expose] def testCochains (R : Type u) [CommRing R] :
    CosimplicialObject (CommAlgCat.{u+1} R) ⥤ CochainComplex (ModuleCat.{u+1} R) ℤ :=
  (Functor.whiskeringRight _ _ _).obj (forget₂ (CommAlgCat.{u+1} R) (AlgCat.{u+1} R) ⋙
    forget₂ _ (ModuleCat.{u+1} R)) ⋙
    AlgebraicTopology.alternatingCofaceMapComplex _ ⋙
    ComplexShape.embeddingUpNat.extendFunctor _

private theorem pcs_dc_tot (C : CosimplicialObject (CommAlgCat.{u+1} R))
    (hc : ∀ a, TauCeti.IsDerivedComplete I (C.obj a)) (j : ℤ) :
    TauCeti.IsDerivedComplete I (((testCochains R).obj C).X j) :=
  pcs_dc_extend (AlternatingCofaceMapComplex.obj (C ⋙ (forget₂ (CommAlgCat.{u+1} R)
    (AlgCat.{u+1} R) ⋙ forget₂ _ (ModuleCat.{u+1} R)))) (fun n => hc (SimplexCategory.mk n)) j

private theorem pcs_regular_extend (K : CochainComplex (ModuleCat.{v} R) ℕ)
    (r : R) (hK : ∀ n, IsSMulRegular (K.X n) r) (j : ℤ) :
    IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X j) r := by
  let e := ComplexShape.embeddingUpNat
  by_cases hj : ∃ n, e.f n = j
  · obtain ⟨n, hn⟩ := hj
    let t := (K.extendXIso e hn).toLinearEquiv
    exact fun x y eq => t.injective (hK n ((map_smul t r x).symm.trans
      ((congrArg t eq).trans (map_smul t r y))))
  · have : Subsingleton ((K.extend e).X j) := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X e j (fun n eq => hj ⟨n, eq⟩))
    exact fun _ _ _ => Subsingleton.elim ..

/-- Map from derived reduction of the source to the ordinary quotient
of the target. The latter is the cokernel in the category of complexes. -/
@[expose] def quotientEvaluation {K L : CochainComplex (ModuleCat.{v} R) ℤ} (r : R)
    (f : K ⟶ L) : CochainComplex.mappingCone (r • 𝟙 K) ⟶ cokernel (r • 𝟙 L) :=
  scalarReduction r f ≫ CochainComplex.mappingCone.descShortComplex
    (ShortComplex.mk _ _ (cokernel.condition (r • 𝟙 L)))

private theorem pcs_quotient_lift {K L : CochainComplex (ModuleCat.{v} R) ℤ} (r : R)
    (f : K ⟶ L) (hk : ∀ n, TauCeti.IsDerivedComplete I (K.X n))
    (hl : ∀ n, TauCeti.IsDerivedComplete I (L.X n))
    (hr : r ∈ I) (hreg : ∀ n, IsSMulRegular (L.X n) r)
    (h : QuasiIso (quotientEvaluation r f)) : QuasiIso f := by
  have : Mono (r • 𝟙 L) := HomologicalComplex.mono_of_mono_f _ fun n =>
    (ModuleCat.mono_iff_injective _).mpr (hreg n)
  let S := ShortComplex.mk _ _ (cokernel.condition (r • 𝟙 L))
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have := CochainComplex.mappingCone.quasiIso_descShortComplex hs
  have : QuasiIso (scalarReduction r f ≫ CochainComplex.mappingCone.descShortComplex S) := h
  exact pcs_mod_lift f hk hl hr (quasiIso_of_comp_right _ (CochainComplex.mappingCone.descShortComplex S))

/-- Derived Nakayama lifts evaluation from the ordinary special fibre
of the marked cochains. No regularity on the source tests is required. -/
theorem lift_quotient_evaluation (g : C ⟶ D)
    (hc : ∀ a, TauCeti.IsDerivedComplete I (C.obj a))
    (hd : ∀ a, TauCeti.IsDerivedComplete I (D.obj a))
    {r : R} (hr : r ∈ I) (hreg : ∀ a, IsSMulRegular (D.obj a) r)
    (h : QuasiIso (quotientEvaluation r ((testCochains R).map g))) :
    QuasiIso ((testCochains R).map g) := by
  refine pcs_quotient_lift r _ (pcs_dc_tot C hc) (pcs_dc_tot D hd) hr ?_ h
  exact pcs_regular_extend (AlternatingCofaceMapComplex.obj (D ⋙ (forget₂ (CommAlgCat.{u+1} R)
    (AlgCat.{u+1} R) ⋙ forget₂ _ (ModuleCat.{u+1} R)))) r (fun n => hreg (SimplexCategory.mk n))

private theorem pcs_cokernel_step (L : CochainComplex (ModuleCat.{v} R) ℤ)
    (r s : R) (hl : ∀ n, TauCeti.IsDerivedComplete I (L.X n)) (n : ℤ)
    (h : ∀ y z : L.X n, s • y = r • z → ∃ w, y = r • w) :
    TauCeti.IsDerivedComplete I ((cokernel (r • 𝟙 L)).X n) ∧
      IsSMulRegular ((cokernel (r • 𝟙 L)).X n) s := by
  let g := (r • 𝟙 L).f n
  let e := (PreservesCokernel.iso (HomologicalComplex.eval (ModuleCat.{v} R) (.up ℤ) n)
    (r • 𝟙 L) ≪≫ ModuleCat.cokernelIsoRangeQuotient g).toLinearEquiv
  refine ⟨((hl n).quotient_range (hl n) g.hom).of_linearEquiv e.symm,
    (e.isSMulRegular_congr s).mpr ?_⟩
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem (LinearMap.range g.hom) s).mpr
  rintro y ⟨z, hz⟩
  obtain ⟨w, hw⟩ := h y z hz.symm
  exact ⟨w, hw.symm⟩

private theorem pcs_pair_extend (K : CochainComplex (ModuleCat.{v} R) ℕ) (r s : R)
    (hK : ∀ (n) (y z : K.X n), s • y = r • z → ∃ w, y = r • w) (j : ℤ)
    (y z : (K.extend ComplexShape.embeddingUpNat).X j) (h : s • y = r • z) :
    ∃ w, y = r • w := by
  let e := ComplexShape.embeddingUpNat
  by_cases hj : ∃ n, e.f n = j
  · obtain ⟨n, hn⟩ := hj
    let t := (K.extendXIso e hn).toLinearEquiv
    obtain ⟨w, hw⟩ := hK n (t y) (t z) ((map_smul t s y).symm.trans
      ((congrArg t h).trans (map_smul t r z)))
    exact ⟨t.symm w, t.injective (by rw [map_smul, t.apply_symm_apply, hw])⟩
  · have : Subsingleton ((K.extend e).X j) := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X e j (fun n eq => hj ⟨n, eq⟩))
    exact ⟨0, Subsingleton.elim ..⟩

/-- Lift a comparison from the closed fibre for a pair of scalars regular
on the target. Take both reductions on the source by cones. -/
theorem lift_closed_evaluation (g : C ⟶ D)
    (hc : ∀ a, TauCeti.IsDerivedComplete I (C.obj a))
    (hd : ∀ a, TauCeti.IsDerivedComplete I (D.obj a))
    {r s : R} (hr : r ∈ I) (hs : s ∈ I) (hreg : ∀ a, IsSMulRegular (D.obj a) r)
    (hpair : ∀ a (y z : D.obj a), s • y = r • z → ∃ w, y = r • w)
    (h : QuasiIso (quotientEvaluation s (quotientEvaluation r ((testCochains R).map g)))) :
    QuasiIso ((testCochains R).map g) := by
  have hq (j : ℤ) := pcs_cokernel_step ((testCochains R).obj D) r s (pcs_dc_tot D hd) j
    (pcs_pair_extend (AlternatingCofaceMapComplex.obj (D ⋙ (forget₂ (CommAlgCat.{u+1} R)
      (AlgCat.{u+1} R) ⋙ forget₂ _ (ModuleCat.{u+1} R)))) r s
      (fun n => hpair (SimplexCategory.mk n)) j)
  exact lift_quotient_evaluation g hc hd hr hreg
    (pcs_quotient_lift s _ (pcs_dc_cone _ (pcs_dc_tot C hc) (pcs_dc_tot C hc))
      (fun j => (hq j).1) hs (fun j => (hq j).2) h)

end

section

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}

local notation "B" => CompletedBase G p
local notation "H" => (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "I" => Ideal.map (algebraMap A B) H
local notation "T" => PrismTest f N p
local notation "D" => PrismTest.rings f N p
/-- Every bounded test is complete as a module over the joint base. -/
theorem test_ring_complete (S : T) : TauCeti.IsDerivedComplete I (S.ring) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := S.delta
  have hc := marked_joint_complete N p S.ring S.prism S.bounded S.ideal_eq
  apply TauCeti.IsDerivedComplete.of_map (S := S.ring)
  rw [Ideal.map_map]
  exact TauCeti.IsDerivedComplete.of_isAdicComplete


end

section
variable {R : Type u} [CommRing R] {I : Ideal R}

private theorem pcs_dc_milnor (M : ModuleCat.{max v u} R) (h : TauCeti.IsDerivedComplete I M)
    (a : R) (ha : a ∈ I) : IsDerivedCompleteAt M a := by
  rw [isDerivedCompleteAt_iff_isIso]
  let e := ModuleCat.piIsoPi (fun _ : ℕ => M)
  let d := ModuleCat.ofHom (telescope M a)
  have he : e.inv ≫ oneSubSmulShift M a = d ≫ e.inv := by
    apply Pi.hom_ext
    intro n
    simp only [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      e, ModuleCat.piIsoPi_inv_kernel_ι]
    ext x
    exact (telescope_apply a x n).symm
  rw [← isIso_comp_left_iff e.inv, he, isIso_comp_right_iff, ConcreteCategory.isIso_iff_bijective]
  exact h.bijective ha

private theorem pcs_dc_complex (K : CochainComplex (ModuleCat.{max v u} R) ℤ)
    (hK : ∀ n, TauCeti.IsDerivedComplete I (K.X n)) (a : R) (ha : a ∈ I) :
    IsDerivedCompleteAt K a := by
  rw [isDerivedCompleteAt_iff_isIso]
  suffices h : ∀ n, IsIso ((oneSubSmulShift K a).f n) from HomologicalComplex.Hom.isIso_of_components _
  intro n
  let E := HomologicalComplex.eval (ModuleCat.{max v u} R) (ComplexShape.up ℤ) n
  let e := piComparison E (fun _ : ℕ => K)
  have he : e ≫ oneSubSmulShift (E.obj K) a = E.map (oneSubSmulShift K a) ≫ e := by
    apply Pi.hom_ext
    intro j
    simp only [e, Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      piComparison_comp_π, ← E.map_comp, E.map_sub]
    rfl
  have : IsIso (oneSubSmulShift (E.obj K) a) := pcs_dc_milnor _ (hK n) a ha
  have hi : IsIso (e ≫ oneSubSmulShift (E.obj K) a) := inferInstance
  rw [he, isIso_comp_right_iff] at hi
  exact hi

private theorem pcs_dc_Q (K : CochainComplex (ModuleCat.{max v u} R) ℤ)
    (hK : ∀ n, TauCeti.IsDerivedComplete I (K.X n)) : _root_.IsDerivedComplete I
      (DerivedCategory.Q.obj K) := by
  let : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := ModuleCat.{max v u} R)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  exact fun a ha => isDerivedCompleteAt_map DerivedCategory.Q _ a
    (pcs_dc_complex _ hK a ha)

/-- The total complex of a degreewise complete cosimplicial algebra is
derived complete, also after restriction of scalars. -/
theorem restricted_total_complete {A : Type u} [CommRing A] (c : A →+* R)
    (K : Ideal A) (D : CosimplicialObject (CommAlgCat.{u+1} R))
    (h : ∀ a, TauCeti.IsDerivedComplete (K.map c) (D.obj a)) :
    _root_.IsDerivedComplete K
      ((ModuleCat.restrictScalars.{u+1} c).mapDerivedCategory.obj
        (DerivedCategory.Q.obj ((testCochains R).obj D))) := by
  apply (isDerivedComplete_restrictScalars_iff A R c K _).mpr
  exact pcs_dc_Q.{u,u+1} _ (pcs_dc_tot D h)

end

end Masullo.ADIV.PrimewiseComparisonUncompleted
