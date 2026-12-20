module

public import Masullo.PartII.Chapter3.Comparisons.UncompletedSiteAffine
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Reduction
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Common
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Reduction
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.CyclotomicExact_Cochains_Imports

/-! # Reduction of the fixed affine Čech complexes

Paper: Complete Corollary II.3.3.3.3, pp. 180–181, and Lemma II.3.3.2.1, p. 179.
The mixed-order inclusion commutes with the divided-power reductions. The
regular-scalar reduction test descends through normalization and then through
the derived quotient functor.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSupplements.CyclotomicCochains

open CategoryTheory Limits Opposite ADII ADII.Hab
open Masullo.ADIV.UncompletedSiteCompletion
open Masullo.PartII.Chapter2 (representedBy)
open CochainComplex.DerivedExtensionScalars
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

local notation "Sq" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) Sq

section MixedFractions
open AllOrders

section ReductionTransport

/-- Transport a regular-scalar reduction test along linear isomorphisms. -/
theorem reduction_transport {A : Type} [CommRing A] {M N P Q : ModuleCat.{0} A}
    (e : M ≅ N) (i : P ≅ Q) (r : A) (f : N ⟶ P) (hf : Reduction r f) :
    Reduction r (e.hom ≫ f ≫ i.hom) := by
  have he (x : N) : e.hom (e.inv x) = x := ConcreteCategory.congr_hom e.inv_hom_id x
  have hi (y : Q) : i.hom (i.inv y) = y := ConcreteCategory.congr_hom i.inv_hom_id y
  have hj (y : P) : i.inv (i.hom y) = y := ConcreteCategory.congr_hom i.hom_inv_id y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hx
    apply e.toLinearEquiv.injective
    apply hf.left
    exact ((map_smul e.hom.hom r x).symm.trans (congrArg e.hom hx)).trans
      (map_smul e.hom.hom r y)
  · intro x y hx
    apply i.symm.toLinearEquiv.injective
    apply hf.right
    exact ((map_smul i.inv.hom r x).symm.trans (congrArg i.inv hx)).trans
      (map_smul i.inv.hom r y)
  · intro y
    obtain ⟨x, z, hz⟩ := hf.lift (i.inv y)
    refine ⟨e.inv x, i.hom z, ?_⟩
    have hh := congrArg i.hom hz
    rw [map_sub, map_smul, hi] at hh
    simpa only [ModuleCat.comp_apply, he] using hh
  · intro x y hx
    have hh := congrArg i.inv hx
    simp only [ModuleCat.comp_apply, hj, map_smul] at hh
    obtain ⟨z, hz⟩ := hf.kernel _ _ hh
    refine ⟨e.inv z, e.toLinearEquiv.injective ?_⟩
    change e.hom x = e.hom (r • e.inv z)
    rw [map_smul, he]
    exact hz

end ReductionTransport

section AllOrdersComparison

variable {G : Prism Sq} {R : Type} [CommRing R] [Algebra (Sq ⧸ G.I) R]
  {σ : Type} (U : Presentation G R σ) (N : Normalized G)

private def mixedInclusion :
    adams N σ .primePower U.K →ₐ[Sq] adams N σ .all U.K :=
  MixedOrders.inclusion (fractions N σ U.K) U.K (psiNat G σ) N.d (mixed_isUnit N σ)

private theorem mixedInclusion_weighted (n : ℕ) :
    (U.system N .primePower).level n ≤ ((U.system N .all).level n).comap
      (mixedInclusion U N).toRingHom := by
  rw [U.system_level, U.system_level]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := (mem_weightedKernel_iff _ _ _).mp hx
  apply (mem_weightedKernel_iff _ _ _).mpr
  refine ⟨mixedInclusion U N y, hy, ?_⟩
  rw [← (mixedInclusion U N).commutes, ← map_mul, hxy]
  rfl

private def mixedLimitMap :
    letI := FactorialLimit.limitAlgebra (U.system N .primePower) Sq
    letI := FactorialLimit.limitAlgebra (U.system N .all) Sq
    (U.system N .primePower).limit →ₐ[Sq] (U.system N .all).limit :=
  FactorialLimit.limitMap (U.system N .primePower) (U.system N .all)
    (mixedInclusion U N) (mixedInclusion_weighted U N)

private theorem mixedReduction_denom (ρ : U.Reduction N .primePower) (a : Sq) (ha : a ∈ N.denoms) :
    IsLeftRegular (ρ.hom (algebraMap Sq (adams N σ .primePower U.K) a)) := by
  have hflat := (PrimeReduction.presentation_flat U N).1
  have hint (k : ℤ) (hk : k ≠ 0) : IsLeftRegular (k : U.pdEnvelope.object) := by
    have hh := Module.Flat.isSMulRegular_of_isRegular (M := U.pdEnvelope.object)
      (IsRegular.of_ne_zero hk)
    intro x y he
    exact hh (by simpa only [zsmul_eq_mul] using he)
  induction ha using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, rfl⟩ | ⟨n, hn, rfl⟩
    · rw [map_intCast, map_intCast]
      exact hint k hk
    · rw [Presentation.Reduction.hom_algebraMap, N.residue_cyclotomic n hn]
      have hnz : (Polynomial.cyclotomic n ℤ).eval 1 ≠ 0 := by
        intro he
        have hr := (Polynomial.isRoot_cyclotomic_iff_charZero (R := ℤ) (n := n)
          (by omega) (μ := 1)).mp he
        exact absurd (hr.eq_orderOf.trans orderOf_one) (by omega)
      have hh := hint _ hnz
      rwa [← map_intCast U.pdEnvelope.structureMap.toRingHom] at hh
  | one => rw [map_one, map_one]; exact isRegular_one.left
  | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact hx.mul hy

local notation "P" => MvPolynomial σ Sq

private theorem mixedReduction_compat (ρ : U.Reduction N .primePower)
    (ρ' : U.Reduction N .all) (x : adams N σ .primePower U.K) :
    ρ'.hom (mixedInclusion U N x) = ρ.hom x := by
  obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid P N.denoms) (x :
      Localization (Algebra.algebraMapSubmonoid P N.denoms))
  have hx : x * algebraMap P (adams N σ .primePower U.K) s.val =
      algebraMap P (adams N σ .primePower U.K) b := Subtype.ext hb
  obtain ⟨a, ha, hs⟩ := s.property
  have hsa : algebraMap P (adams N σ .primePower U.K) s.val =
      algebraMap Sq (adams N σ .primePower U.K) a := by
    rw [← hs, ← IsScalarTower.algebraMap_apply]
  rw [hsa] at hx
  apply mixedReduction_denom U N ρ a ha
  have hscalar : ρ'.hom (mixedInclusion U N (algebraMap Sq _ a)) =
      ρ.hom (algebraMap Sq _ a) := by
    rw [(mixedInclusion U N).commutes, Presentation.Reduction.hom_algebraMap,
      Presentation.Reduction.hom_algebraMap]
  have hpoly (p : P) :
      ρ'.hom (mixedInclusion U N (algebraMap P _ p)) = ρ.hom (algebraMap P _ p) := by
    have hinc : mixedInclusion U N (algebraMap P _ p) = algebraMap P _ p := rfl
    rw [hinc, ρ'.base, ρ.base]
  calc
    ρ.hom (algebraMap Sq _ a) * ρ'.hom (mixedInclusion U N x) =
        ρ'.hom (mixedInclusion U N (algebraMap P _ b)) := by
      rw [← hscalar, ← map_mul, ← map_mul, mul_comm, hx]
    _ = ρ.hom (algebraMap P _ b) := hpoly b
    _ = ρ.hom (algebraMap Sq _ a) * ρ.hom x := by rw [← map_mul, mul_comm, hx]

private theorem mixedLimit_compat (ρ : U.Reduction N .primePower) (ρ' : U.Reduction N .all)
    (x : (U.system N .primePower).limit) :
    ρ'.factorialToPD (mixedLimitMap U N x) = ρ.factorialToPD x := by
  apply Subtype.ext
  funext n
  rw [ρ'.factorialToPD_val, ρ.factorialToPD_val, mixedLimitMap, FactorialLimit.limitMap_apply]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hz]
  exact congrArg (Ideal.Quotient.mk _) (mixedReduction_compat U N ρ ρ' z)

private theorem mixedLimit_reduction (hI : G.I = Ideal.span {h}) (hh : IsLeftRegular (h : Sq))
    (hc : G.IsICrystalline) :
    letI := FactorialLimit.limitAlgebra (U.system N .primePower) Sq
    letI := FactorialLimit.limitAlgebra (U.system N .all) Sq
    Reduction h (ModuleCat.ofHom (mixedLimitMap U N).toLinearMap) := by
  let := FactorialLimit.limitAlgebra (U.system N .primePower) Sq
  let := FactorialLimit.limitAlgebra (U.system N .all) Sq
  let := U.pdLimitAlgebra
  let : SMul (Sq ⧸ G.I)
      ((U.system N .primePower).limit ⧸ G.I.map (algebraMap Sq (U.system N .primePower).limit)) :=
    (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
  let : SMul (Sq ⧸ G.I)
      ((U.system N .all).limit ⧸ G.I.map (algebraMap Sq (U.system N .all).limit)) :=
    (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
  obtain ⟨ρ⟩ := U.exists_reduction N .primePower
  obtain ⟨ρ'⟩ := U.exists_reduction N .all
  let E := ρ.quotientComparison hc
  let E' := ρ'.quotientComparison hc
  have hmp : G.I.map (algebraMap Sq (U.system N .primePower).limit) =
      Ideal.span {algebraMap Sq (U.system N .primePower).limit h} := by
    rw [hI, Ideal.map_span, Set.image_singleton]
  have hma : G.I.map (algebraMap Sq (U.system N .all).limit) =
      Ideal.span {algebraMap Sq (U.system N .all).limit h} := by
    rw [hI, Ideal.map_span, Set.image_singleton]
  have hcomp (x : (U.system N .primePower).limit) :
      E' (Ideal.Quotient.mk _ (mixedLimitMap U N x)) = E (Ideal.Quotient.mk _ x) := by
    rw [show E' (Ideal.Quotient.mk _ (mixedLimitMap U N x)) = _ from
      ρ'.quotientComparison_mk hc _, show E (Ideal.Quotient.mk _ x) = _ from ρ.quotientComparison_mk hc x]
    exact mixedLimit_compat U N ρ ρ' x
  refine ⟨U.fac_regular_h N .primePower h hh hI, U.fac_regular_h N .all h hh hI, ?_, ?_⟩
  · intro y
    obtain ⟨c, hc'⟩ := E.surjective (E' (Ideal.Quotient.mk _ y))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hxy := E'.injective ((hcomp x).trans hc').symm
    have hd := Ideal.Quotient.eq.mp hxy
    rw [hma] at hd
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hd
    exact ⟨x, z, hz⟩
  · intro x y he
    have hd : mixedLimitMap U N x ∈ Ideal.span {algebraMap Sq (U.system N .all).limit h} :=
      Ideal.mem_span_singleton.mpr ⟨y, he⟩
    have hz : Ideal.Quotient.mk _ (mixedLimitMap U N x) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hma.symm ▸ hd)
    have hx : Ideal.Quotient.mk _ x = 0 := E.injective
      ((hcomp x).symm.trans (by rw [hz, map_zero, map_zero]))
    have hx' := Ideal.Quotient.eq_zero_iff_mem.mp hx
    rw [hmp] at hx'
    exact Ideal.mem_span_singleton.mp hx'

section Naturality
variable {U} {τ : Type} {T : Presentation G R τ} (s : Substitution U T)

private theorem mixedLimit_natural (x : (U.system N .primePower).limit) :
    mixedLimitMap T N ((U.system N .primePower).map (T.system N .primePower)
      (s.map N .primePower).toRingHom id monotone_id (s.system_level_le N .primePower) x) =
      (U.system N .all).map (T.system N .all) (s.map N .all).toRingHom id monotone_id
        (s.system_level_le N .all) (mixedLimitMap U N x) := by
  apply Subtype.ext
  funext n
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [mixedLimitMap, FactorialLimit.limitMap_apply]
  change Ideal.quotientMap _ _ _ (Ideal.quotientMap _ _ _ (x.val n)) =
    Ideal.quotientMap _ _ _ ((mixedLimitMap U N x).val n)
  rw [mixedLimitMap, FactorialLimit.limitMap_apply, ← hz]
  simp only [Ideal.quotientMap_mk]
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  change (s.map N .primePower z).val =
    (s.map N .all (mixedInclusion U N z)).val
  rw [Substitution.map_val, Substitution.map_val]
  rfl

end Naturality

variable (V : Generators G R) (dat : V.CechDatum N .primePower) (dat' : V.CechDatum N .all)

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. The inclusion of prime-power
fractions into all-order fractions, on a fixed cosimplicial presentation. -/
def mixedNerveMap : dat.diagram ⟶ dat'.diagram where
  app a :=
    letI := FactorialLimit.limitAlgebra ((V.presentation a.len).system N .primePower) Sq
    letI := FactorialLimit.limitAlgebra ((V.presentation a.len).system N .all) Sq
    (dat.iso a.len).hom ≫ ModuleCat.ofHom (mixedLimitMap (V.presentation a.len) N).toLinearMap ≫
      (dat'.iso a.len).inv
  naturality a b θ := by
    apply (cancel_mono (dat'.iso b.len).hom).mp
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hl : ∀ z, (dat'.iso b.len).hom ((dat'.iso b.len).inv z) = z :=
      ConcreteCategory.congr_hom (dat'.iso b.len).inv_hom_id
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    change (dat'.iso b.len).hom ((dat'.iso b.len).inv
      (mixedLimitMap (V.presentation b.len) N ((dat.iso b.len).hom (dat.diagram.map θ x)))) =
      (dat'.iso b.len).hom (dat'.diagram.map θ ((dat'.iso a.len).inv
        (mixedLimitMap (V.presentation a.len) N ((dat.iso a.len).hom x))))
    erw [hl, dat.compat θ x, dat'.compat θ]
    erw [show ∀ z, (dat'.iso a.len).hom ((dat'.iso a.len).inv z) = z from
      ConcreteCategory.congr_hom (dat'.iso a.len).inv_hom_id]
    exact mixedLimit_natural N (V.substitution θ) ((dat.iso a.len).hom x)

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. Both completed fraction algebras
have the same ordinary reduction, and the equation acts regularly on both. -/
theorem mixedNerve_reduction (hI : G.I = Ideal.span {h}) (hh : IsLeftRegular (h : Sq))
    (hc : G.IsICrystalline) (a : ℕ) :
    Reduction h ((mixedNerveMap N V dat dat').app ⦋a⦌) :=
  reduction_transport (dat.iso a) (dat'.iso a).symm h _
    (mixedLimit_reduction (V.presentation a) N hI hh hc)

end AllOrdersComparison

end MixedFractions

section NormalizedCochains
open SimplexCategory AlgebraicTopology DoldKan Masullo.ADIII

section Normalization
variable {A : Type} [CommRing A]
local notation "Norm" => cosimplicialNormSubmodule

private def normProjection (X : CosimplicialObject (ModuleCat.{0} A)) (n : ℕ) :
    X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem normProjection_mem (X : CosimplicialObject (ModuleCat.{0} A)) (n : ℕ)
    (x : X.obj ⦋n⦌) : normProjection X n x ∈ Norm X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    simp only [cosimplicialNormSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
    intro i
    have e : normProjection X (n+1) ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom e x

private theorem normProjection_fixed (X : CosimplicialObject (ModuleCat.{0} A)) (n : ℕ)
    (x : X.obj ⦋n⦌) (hx : x ∈ Norm X n) : normProjection X n x = x := by
  let a : ModuleCat.of A (Norm X n) ⟶ X.obj ⦋n⦌ :=
    ModuleCat.ofHom (Norm X n).subtype
  have hv : DegeneraciesVanish (X := X.op) (n := n) a.op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).2
      intro i
      have hz : a ≫ X.σ i = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro y
        have hy := y.property
        simp only [cosimplicialNormSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hy
        exact hy i
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp hv
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  have ee : a ≫ normProjection X n = a := congrArg Quiver.Hom.unop he
  exact ConcreteCategory.congr_hom ee ⟨x, hx⟩

private theorem normProjection_natural {X Y : CosimplicialObject (ModuleCat.{0} A)}
    (u : X ⟶ Y) (n : ℕ) (x : X.obj ⦋n⦌) :
    normProjection Y n (u.app ⦋n⦌ x) = u.app ⦋n⦌ (normProjection X n x) := by
  have e : normProjection X n ≫ u.app ⦋n⦌ = u.app ⦋n⦌ ≫ normProjection Y n :=
    congrArg Quiver.Hom.unop (PInfty_f_naturality (X := Functor.op Y) (Y := Functor.op X) n (NatTrans.op u))
  exact (ConcreteCategory.congr_hom e x).symm

variable {X Y : CosimplicialObject (ModuleCat.{0} Sq)}

private theorem cyclotomic_normMap_mem (u : X ⟶ Y) (n : ℕ)
    (x : cosimplicialNormSubmodule X n) :
    u.app ⦋n⦌ x.val ∈ cosimplicialNormSubmodule Y n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    have hx := x.property
    simp only [cosimplicialNormSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
    intro i
    have he := ConcreteCategory.congr_hom (u.naturality (SimplexCategory.σ i)) x.val
    change u.app ⦋n⦌ (X.map (σ i) x.val) = Y.map (σ i) (u.app ⦋n+1⦌ x.val) at he
    exact he.symm.trans (by rw [show X.map (σ i) x.val = 0 from hx i, map_zero])

/-- Normalize a map of cosimplicial modules by restricting it to the
joint codegeneracy kernels. -/
def cyclotomic_normMap (u : X ⟶ Y) : datumNormalized X ⟶ datumNormalized Y := by
  refine CochainComplex.ofHom (fun n => ModuleCat.ofHom
    (((u.app ⦋n⦌).hom.comp (cosimplicialNormSubmodule X n).subtype).codRestrict
      (cosimplicialNormSubmodule Y n) (cyclotomic_normMap_mem u n))) ?_
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [datumNormalized, CochainComplex.of_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
  change u.app ⦋n+1⦌ (cosimplicialCofaceSum X n x.val) =
    cosimplicialCofaceSum Y n (u.app ⦋n⦌ x.val)
  simp only [cosimplicialCofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg ((-1 : ℤ)^i.val • ·) (ConcreteCategory.congr_hom (u.naturality (δ i)) x.val)

/-- The termwise regular-scalar reduction test descends to normalized cochains. -/
theorem cyclotomic_norm_reduction (u : X ⟶ Y)
    (hu : ∀ n : ℕ, Reduction h (u.app ⦋n⦌)) :
    ∀ n : ℕ, Reduction h ((cyclotomic_normMap u).f n) := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y he
    exact Subtype.ext ((hu n).left (congrArg Subtype.val he))
  · intro x y he
    exact Subtype.ext ((hu n).right (congrArg Subtype.val he))
  · intro y
    obtain ⟨x, z, hz⟩ := (hu n).lift y.val
    let x' : cosimplicialNormSubmodule X n :=
      ⟨normProjection X n x, normProjection_mem X n x⟩
    let z' : cosimplicialNormSubmodule Y n :=
      ⟨normProjection Y n z, normProjection_mem Y n z⟩
    refine ⟨x', z', Subtype.ext ?_⟩
    have he := congrArg (fun z => normProjection Y n z) hz
    rw [map_sub, map_smul, normProjection_fixed _ n y.val y.property,
      normProjection_natural] at he
    exact he
  · intro x y he
    obtain ⟨z, hz⟩ := (hu n).kernel x.val y.val (congrArg Subtype.val he)
    refine ⟨⟨normProjection X n z, normProjection_mem X n z⟩, Subtype.ext ?_⟩
    have he := congrArg (fun z => normProjection X n z) hz
    rw [normProjection_fixed _ n x.val x.property, map_smul] at he
    exact he

end Normalization

section NormTransport

local notation "res" => ModuleCat.restrictScalars (algebraMap Sq Sh)
local notation "resC" => Functor.mapHomologicalComplex res (ComplexShape.up ℕ)
local notation "und" => Affine.Comparison.underlying
variable (D : SimplexCategory ⥤ CommAlgCat.{0} Sh)

private theorem norm_mem_restrict (n : ℕ) (x : D.obj ⦋n⦌) :
    x ∈ Affine.normalizedTerm D n ↔
      (show (D ⋙ und ⋙ res).obj ⦋n⦌ from x) ∈ cosimplicialNormSubmodule (D ⋙ und ⋙ res) n := by
  cases n with
  | zero => exact iff_of_true Submodule.mem_top Submodule.mem_top
  | succ n =>
    rw [Affine.normalizedTerm, cosimplicialNormSubmodule]
    constructor
    · intro hx
      apply (Submodule.mem_iInf _).mpr
      intro i
      exact (Submodule.mem_iInf _).mp hx i
    · intro hx
      apply (Submodule.mem_iInf _).mpr
      intro i
      exact (Submodule.mem_iInf _).mp hx i

private def cyclotomic_normTransportTerm (n : ℕ) :
    (datumNormalized (D ⋙ und ⋙ res)).X n ≅ ((resC).obj (Affine.normalize D)).X n := by
  let e : (datumNormalized (D ⋙ und ⋙ res)).X n ≃ₗ[Sq] ((resC).obj (Affine.normalize D)).X n :=
    { toFun := fun x => ⟨x.val, (norm_mem_restrict D n _).mpr x.property⟩
      invFun := fun y => ⟨y.val, (norm_mem_restrict D n _).mp y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.toModuleIso

/-- The Part II normalization of the restricted Taylor nerve identifies
with restriction of the Part I normalized cochains. -/
def cyclotomic_normTransport :
    datumNormalized (D ⋙ und ⋙ res) ≅ (resC).obj (Affine.normalize D) := by
  refine HomologicalComplex.Hom.isoOfComponents (cyclotomic_normTransportTerm D) ?_
  rintro n _ rfl
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [datumNormalized, Affine.normalize, Functor.mapHomologicalComplex_obj_d,
    CochainComplex.of_d, ModuleCat.hom_comp]
  change (Affine.differential D n ⟨x.val, (norm_mem_restrict D n _).mpr x.property⟩).val =
    cosimplicialCofaceSum (D ⋙ und ⋙ res) n x.val
  simp only [Affine.differential, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, cosimplicialCofaceSum, LinearMap.sum_apply, LinearMap.smul_apply]
  change (∑ i : Fin (n+2), (-1 : ℤ)^i.val • (D.map (δ i)).hom.toLinearMap)
      (show D.obj ⦋n⦌ from x.val) = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply]
  rfl

end NormTransport

end NormalizedCochains

section ReductionCone

open Pretriangulated HomologicalComplex

open scoped ModuleCat.Algebra

private theorem cyclotomic_extension_smul {A C : Type} [CommRing A] [CommRing C]
    (f : A →+* C) {X Y : DerivedCategory (ModuleCat.{0} A)} (u : X ⟶ Y) (a : A) :
    (totalDerivedExtensionScalars.{0,0,0} f).functor.map (a • u) =
      f a • (totalDerivedExtensionScalars.{0,0,0} f).functor.map u := by
  let : Algebra A C := f.toAlgebra
  let F := ModuleCat.restrictScalars.{0} f
  have : F.Linear A :=
    inferInstanceAs ((ModuleCat.restrictScalars.{0} (Algebra.ofId A C).toRingHom).Linear A)
  let E := totalDerivedExtensionScalars.{0,0,0} f
  have : E.functor.Linear A := by
    constructor
    intro X Y u a
    let adj := E.adjunction
    apply (adj.homEquiv X (E.functor.obj Y)).injective
    rw [adj.homEquiv_unit, adj.homEquiv_unit, adj.unit_naturality, Functor.map_smul,
      Linear.comp_smul, adj.unit_naturality, Linear.smul_comp]
  rw [Functor.map_smul]
  rfl

/-- Termwise regular-scalar reduction on normalized cochains gives an
isomorphism after derived reduction modulo the cyclotomic equation. -/
theorem cyclotomic_derived_reduction {C L : CochainComplex (ModuleCat.{0} Sq) ℕ}
    (g : C ⟶ L) (hg : ∀ n, Reduction h (g.f n)) :
    IsIso ((Masullo.PartII.Chapter2.derivedBaseChange (Ideal.Quotient.mk (Ideal.span {h}))).map
      (representedBy.map g)) := by
  let f := HomologicalComplex.extendMap g ComplexShape.embeddingUpNat
  let q := Ideal.Quotient.mk (Ideal.span {h})
  let E := totalDerivedExtensionScalars.{0,0,0} q
  let K := DerivedCategory.Q.obj (CochainComplex.mappingCone f)
  have hk : IsIso (h • 𝟙 K) := Reduction.cone hg
  have he : IsIso (E.functor.map (h • 𝟙 K)) := E.functor.map_isIso _
  rw [cyclotomic_extension_smul, show q h = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_smul] at he
  have hz : IsZero (E.functor.obj K) := by
    rw [IsZero.iff_id_eq_zero]
    have heq := IsIso.hom_inv_id (0 : E.functor.obj K ⟶ E.functor.obj K)
    simpa only [zero_comp] using heq.symm
  exact (Triangle.isZero₃_iff_isIso₁ _
    (E.functor.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished f))).mp hz

end ReductionCone

end Masullo.ADIV.CompletedSupplements.CyclotomicCochains
