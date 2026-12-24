module

public import Masullo.PartI.Chapter3.Periods.PeriodRing
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.CompletedComparison
public import StacksFrontier.Homology.DerivedComplete.CechReflection
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp
import Masullo.PartI.Chapter1.TaylorModel.BaseResolution
import Masullo.PartI.Chapter3.Absolute.Frobenius.Adic
import Masullo.PartI.Chapter3.Periods.PeriodRing.TaylorBaseChange.Completion
import Masullo.PartI.Chapter3.Periods.PeriodRing.TaylorBaseChange.Counit
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# The first period comparison on underlying derived complexes

Complete, Theorem I.3.5.3.1, p. 102, (I.3.5.3.2), lines 7898–7919.
ADII v1, Theorem 9.2.1, p. 24, starts with the Taylor complex.
Here we compare the underlying derived complexes after extension to any
small Ŝ-algebra in which h is nilpotent. The maps are natural in the
smooth ℤ-algebra and compatible with further extensions of scalars.
We then apply the universal property of derived completion. The coefficient
rings of the two inputs are ℋ and Ŝ. Both completions are over the target.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TaylorBaseChange

open CategoryTheory CochainComplex.DerivedExtensionScalars
  _root_.Masullo.ADII.Affine TaylorNatural

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "ι" => algebraMap S Habiro
local notation "res" => ModuleCat.restrictScalars taylor
local notation "emb" => ComplexShape.embeddingUpNat

section Quotient

private theorem taylor_approx (m : ℕ) (s : Sh) :
    ∃ a b, s = taylor a + taylor (ι (h ^ m)) * b := by
  obtain ⟨x, hx⟩ := Scholze.PrimeAction.approx (Ideal.span {h})
    (Submodule.fg_span_singleton h) s m
  rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨ι x, y, ?_⟩
  rw [taylor_algebraMap, taylor_algebraMap]
  exact sub_eq_iff_eq_add'.mp hy

-- The polynomial projection to ℋ/(hᵐ) extends to Ŝ. To check its
-- composite with Taylor, use a polynomial representative at precision m.
private theorem common_quotient {m : ℕ} (hm : 1 ≤ m) :
    ∃ q : Sh →+* Habiro ⧸ Ideal.span {ι (h ^ m)}, q.comp taylor = Ideal.Quotient.mk _ := by
  let J := Ideal.span {ι (h ^ m)}
  let π := Ideal.Quotient.mk J
  have hπ : π (ι (h ^ m)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hle : Ideal.span {h} ^ m ≤ RingHom.ker (π.comp ι) := by
    rw [Ideal.span_singleton_pow]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hπ))
  obtain ⟨q, hq⟩ := Scholze.PrimeAction.extend_quotient _ _ hle
  have he (x : S) : q (taylor (ι x)) = π (ι x) := by
    rw [taylor_algebraMap]
    exact hq x
  refine ⟨q, RingHom.ext fun x => ?_⟩
  obtain ⟨z, hz⟩ := (quotient_bijective isTaylorOrCyclotomic_h hm).surjective (π x)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.quotientMap_mk] at hz
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hz)
  change q (taylor x) = π x
  have H := congrArg (q.comp taylor) hb
  simp only [map_sub, map_mul, RingHom.comp_apply, he, hπ, zero_mul] at H
  exact (sub_eq_zero.mp H).symm.trans hz

end Quotient

/-- Paper: Complete, (I.3.5.3.2), p. 102. The Ŝ-linear Taylor complex
obtained from the normalized affine cochains by extension by zero and
localization at quasi-isomorphisms. -/
@[expose] def taylorCochains : Sm ⥤ DerivedCategory (ModuleCat.{0} Sh) :=
  cochains ⋙ (emb).extendFunctor _ ⋙ DerivedCategory.Q

private def restrictionExtendIso :
    (emb).extendFunctor (ModuleCat.{0} Sh) ⋙
        (res).mapHomologicalComplex (.up ℤ) ≅
      (res).mapHomologicalComplex (.up ℕ) ⋙ (emb).extendFunctor _ :=
  NatIso.ofComponents (fun K => (HomologicalComplex.mapHomologicalComplexExtendIso
    (res) K (emb)).symm)
    (fun f => HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality (res) _ f (emb))

/-- Forgetting the Taylor scalars commutes with the two operations used
to pass from normalized cochains to the derived category. -/
def restrictionIso : taylorCochains ⋙ (res).mapDerivedCategory ≅ restrictedCochains :=
  Functor.isoWhiskerLeft cochains
    (Functor.isoWhiskerLeft ((emb).extendFunctor _) (res).mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight restrictionExtendIso DerivedCategory.Q)

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. The map over ℋ before
changing scalars is the Taylor completion unit followed by the natural
comparison with the restricted normalized complex. -/
@[expose] def toTaylor : habiroCohomology ⟶ restrictedCochains :=
  Functor.whiskerLeft habiroCohomology taylorCompletionUnit ≫ completedComparison.hom

/-- The composite on the original alternating nerve is the presentation map. -/
theorem toTaylor_fac : habiroCohomologyUnit ≫ toTaylor = comparison := by
  rw [toTaylor, ← Category.assoc]
  exact completedComparison_fac

/-- The actual map of diagrams is invertible on every derived Taylor quotient. -/
theorem isIso_toTaylor_reduction (m : ℕ) :
    IsIso (Functor.whiskerRight toTaylor (derivedReduction (ι (h ^ m)))) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro A
  let F := derivedReduction (ι (h ^ m))
  change IsIso (F.map (taylorCompletionUnit.app (habiroCohomology.obj A) ≫
    completedComparison.hom.app A))
  rw [F.map_comp, taylorCompletionUnit_app]
  exact IsIso.comp_isIso' ((isTaylorCompletion_obj _).unit_reduction m) inferInstance

section Extension

open Limits Pretriangulated

variable {B : Type} [CommRing B]

-- Restriction from a ring killing r makes r act by zero. Adjunction then
-- shows that extension kills every cone on which r acts invertibly.
private theorem restricted_scalar_zero (f : Habiro →+* B) (r : Habiro) (hf : f r = 0)
    (Y : DerivedCategory (ModuleCat.{0} B)) :
    r • 𝟙 ((ModuleCat.restrictScalars f).mapDerivedCategory.obj Y) = 0 := by
  let U := ModuleCat.restrictScalars.{0} f
  let P := DerivedCategory.Q.objPreimage Y
  let K := (U.mapHomologicalComplex (.up ℤ)).obj P
  let e : U.mapDerivedCategory.obj Y ≅ DerivedCategory.Q.obj K :=
    U.mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso Y).symm ≪≫
      U.mapDerivedCategoryFactors.app P
  have hc : r • 𝟙 K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change r • (show U.obj (P.X i) from x) = 0
    rw [ModuleCat.restrictScalars.smul_def, hf, zero_smul]
    rfl
  have he := congrArg (fun a : K ⟶ K => DerivedCategory.Q.map a) hc
  rw [Functor.map_smul, DerivedCategory.Q.map_id, Functor.map_zero] at he
  apply (cancel_mono e.hom).mp
  rw [Linear.smul_comp, Category.id_comp, zero_comp, ← Category.comp_id e.hom,
    ← Linear.comp_smul, he, comp_zero]

private theorem extension_zero (f : Habiro →+* B) (r : Habiro) (hf : f r = 0)
    {W : DerivedCategory (ModuleCat.{0} Habiro)} (hw : IsIso (r • 𝟙 W)) :
    IsZero ((totalDerivedExtensionScalars.{0,0,0} f).functor.obj W) := by
  let F := totalDerivedExtensionScalars.{0,0,0} f
  have hu : F.adjunction.unit.app W = 0 := by
    apply (cancel_epi (r • 𝟙 W)).mp
    rw [Linear.smul_comp, Category.id_comp, comp_zero]
    have he := restricted_scalar_zero f r hf (F.functor.obj W)
    erw [← Category.comp_id (F.adjunction.unit.app W), ← Linear.comp_smul, he, comp_zero]
  rw [IsZero.iff_id_eq_zero]
  rw [← F.adjunction.left_triangle_components W, hu, Functor.map_zero, zero_comp]

/-- A derived equivalence modulo a regular Habiro scalar remains an
equivalence under derived extension to any ring killing the scalar. -/
theorem isIso_extend_of_reduction (f : Habiro →+* B) (r : Habiro)
    (hr : IsLeftRegular r) (hf : f r = 0)
    {X Y : DerivedCategory (ModuleCat.{0} Habiro)} (u : X ⟶ Y)
    (hu : IsIso ((derivedReduction r).map u)) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} f).functor.map u) := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle u
  let F := totalDerivedExtensionScalars.{0,0,0} f
  have hw := (isIso_derivedReduction_map_iff hd hr).mp hu
  exact (Triangle.isZero₃_iff_isIso₁ _ (F.functor.map_distinguished _ hd)).mp
    (extension_zero f r hf hw)

/-- Derived extension of the Habiro-linear comparison itself to any
nilpotent fibre, with the Taylor cochains still restricted to ℋ. -/
theorem isIso_toTaylor_extend (f : Habiro →+* B) (hf : IsNilpotent (f (ι h))) :
    IsIso (Functor.whiskerRight toTaylor (totalDerivedExtensionScalars.{0,0,0} f).functor) := by
  obtain ⟨m, hm⟩ := hf
  have hreg : IsRegular (ι (h ^ m)) := by
    rw [map_pow]
    exact (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).pow m
  have hz : f (ι (h ^ m)) = 0 := by rw [map_pow, map_pow, hm]
  have := isIso_toTaylor_reduction m
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro A
  exact isIso_extend_of_reduction f _ hreg.left hz (toTaylor.app A)
    (NatIso.isIso_app_of_isIso (Functor.whiskerRight toTaylor (derivedReduction (ι (h ^ m)))) A)

end Extension

/-- The adjoint of the Taylor comparison, now over Ŝ. It is defined before
any choice of nilpotent fibre. -/
@[expose] def transpose :
    habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0} taylor).functor ⟶ taylorCochains where
  app A := ((totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv _ _).symm
    (toTaylor.app A ≫ restrictionIso.inv.app A)
  naturality A A' u := by
    let a := (totalDerivedExtensionScalars.{0,0,0} taylor).adjunction
    dsimp only [Functor.comp_map]
    erw [← a.homEquiv_naturality_left_symm, ← a.homEquiv_naturality_right_symm,
      ← Category.assoc, toTaylor.naturality, Category.assoc, restrictionIso.inv.naturality u]
    rw [Category.assoc (toTaylor.app A) (restrictionIso.inv.app A), Functor.comp_map]

/-- Under derived adjunction and the canonical restriction isomorphism the
transpose recovers precisely the map induced by Taylor completion. -/
theorem transpose_fac (A : Sm) :
    ((totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv _ _)
        (transpose.app A) ≫ restrictionIso.hom.app A = toTaylor.app A := by
  dsimp only [transpose]
  rw [Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

section Fibres

variable {B : Type} [CommRing B]

private theorem transpose_iso (g : Sh →+* B) {m : ℕ} (hm : 1 ≤ m)
    (hg : g (algebraMap S Sh h) ^ m = 0) (A : Sm) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} g).functor.map (transpose.app A)) := by
  obtain ⟨q, hq⟩ := common_quotient hm
  have hr : IsRegular (ι (h ^ m)) := by
    rw [map_pow]
    exact (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).pow m
  have ht : IsRegular (taylor (ι (h ^ m))) := by
    rw [taylor_algebraMap, map_pow]
    exact Descent.completed_parameter_regular.pow m
  have hz : g (taylor (ι (h ^ m))) = 0 := by rw [taylor_algebraMap, map_pow, map_pow, hg]
  let π := Ideal.Quotient.mk (Ideal.span {ι (h ^ m)})
  have hπ : IsNilpotent (π (ι h)) := by
    refine ⟨m, ?_⟩
    rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have := isIso_toTaylor_extend π hπ
  apply isIso_baseChange_transpose taylor _ hr ht (taylor_approx m) q hq g hz
    (toTaylor.app A ≫ restrictionIso.inv.app A)
  rw [Functor.map_comp]
  exact IsIso.comp_isIso' (NatIso.isIso_app_of_isIso
    (Functor.whiskerRight toTaylor (totalDerivedExtensionScalars.{0,0,0} π).functor) A)
      inferInstance

/-- The canonical comparison after extension along g. Its first step is the
inverse of the composition isomorphism for ℋ → Ŝ → B. Its second step
extends the adjoint of the completion map along Ŝ → B. -/
@[expose] def baseChangeMap (g : Sh →+* B) :
    habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0} (g.comp taylor)).functor ⟶
      taylorCochains ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor :=
  Functor.whiskerLeft habiroCohomology (totalDerivedExtensionScalarsComp.{0,0} taylor g).inv ≫
    Functor.whiskerRight transpose (totalDerivedExtensionScalars.{0,0,0} g).functor

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102, proof of the first arrow.
The canonical comparison is invertible after any derived extension on
which h is nilpotent, with no flatness condition on the target ring. -/
theorem isIso_baseChangeMap (g : Sh →+* B) (hg : IsNilpotent (g (algebraMap S Sh h))) :
    IsIso (baseChangeMap g) := by
  obtain ⟨m, hm⟩ := hg
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro A
  exact IsIso.comp_isIso'
    (show IsIso ((totalDerivedExtensionScalarsComp.{0,0} taylor g).inv.app
      (habiroCohomology.obj A)) by infer_instance)
    (transpose_iso g (m := m + 1) (Nat.succ_pos m) (by rw [pow_succ, hm, zero_mul]) A)

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102, (I.3.5.3.2), first
equivalence on the finite fibres. For every small Ŝ-algebra with nilpotent h,
C_ℋ ⊗ᴸ_ℋ B and the normalized affine cochains ⊗ᴸ_Ŝ B are naturally
isomorphic as functors on smooth ℤ-algebras with values in D(B).
For a specified equality g(h)ᵐ = 0, use the witness ⟨m, hg⟩. -/
def baseChangeIso (g : Sh →+* B) (hg : IsNilpotent (g (algebraMap S Sh h))) :
    habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0} (g.comp taylor)).functor ≅
      taylorCochains ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor :=
  have := isIso_baseChangeMap g hg
  asIso (baseChangeMap g)

/-- The map underlying the equivalence is independent of the nilpotence witness. -/
theorem baseChangeIso_hom (g : Sh →+* B) (hg : IsNilpotent (g (algebraMap S Sh h))) :
    (baseChangeIso g hg).hom = baseChangeMap g := by
  rw [baseChangeIso]
  rfl

end Fibres

section Naturality

variable {R T B C : Type} [CommRing R] [CommRing T] [CommRing B] [CommRing C]

private theorem comparison_square (f : R →+* T) (g : T →+* B) (k : B →+* C)
    {X : DerivedCategory (ModuleCat.{0} R)} {Y : DerivedCategory (ModuleCat.{0} T)}
    (t : (totalDerivedExtensionScalars.{0,0,0} f).functor.obj X ⟶ Y) :
    (totalDerivedExtensionScalars.{0,0,0} k).functor.map
        ((totalDerivedExtensionScalarsComp.{0,0} f g).inv.app X ≫
          (totalDerivedExtensionScalars.{0,0,0} g).functor.map t) ≫
      (totalDerivedExtensionScalarsComp.{0,0} g k).hom.app Y =
    (totalDerivedExtensionScalarsComp.{0,0} (g.comp f) k).hom.app X ≫
      (totalDerivedExtensionScalarsComp.{0,0} f (k.comp g)).inv.app X ≫
        (totalDerivedExtensionScalars.{0,0,0} (k.comp g)).functor.map t := by
  let K := (totalDerivedExtensionScalars.{0,0,0} k).functor
  let e := totalDerivedExtensionScalarsComp.{0,0} f g
  apply (cancel_epi (K.map (e.hom.app X))).mp
  erw [← Category.assoc, ← K.map_comp, Iso.hom_inv_id_app_assoc,
    (totalDerivedExtensionScalarsComp.{0,0} g k).hom.naturality t,
    ← Category.assoc, totalDerivedExtensionScalarsComp_assoc, Category.assoc,
    Iso.hom_inv_id_app_assoc]

/-- Naturality in the coefficient ring, as a square of natural
transformations over C using the canonical associativity isomorphisms.
This square holds even before imposing nilpotence. -/
theorem baseChangeMap_comp (g : Sh →+* B) (k : B →+* C) :
    Functor.whiskerRight (baseChangeMap g) (totalDerivedExtensionScalars.{0,0,0} k).functor ≫
      Functor.whiskerLeft taylorCochains (totalDerivedExtensionScalarsComp.{0,0} g k).hom =
    Functor.whiskerLeft habiroCohomology
        (totalDerivedExtensionScalarsComp.{0,0} (g.comp taylor) k).hom ≫
      baseChangeMap (k.comp g) := by
  apply NatTrans.ext
  funext A
  exact comparison_square taylor g k (transpose.app A)

/-- In particular the comparison made over an arbitrary base B becomes
invertible after further derived extension to a nilpotent fibre C. -/
theorem isIso_baseChangeMap_extend (g : Sh →+* B) (k : B →+* C)
    (hk : IsNilpotent (k (g (algebraMap S Sh h)))) :
    IsIso (Functor.whiskerRight (baseChangeMap g)
      (totalDerivedExtensionScalars.{0,0,0} k).functor) := by
  have := isIso_baseChangeMap (k.comp g) hk
  erw [← isIso_comp_right_iff _ (Functor.whiskerLeft taylorCochains
    (totalDerivedExtensionScalarsComp.{0,0} g k).hom), baseChangeMap_comp]
  exact IsIso.comp_isIso' inferInstance this

end Naturality

section Completion

open DerivedCompletion

variable {B : Type} [CommRing B]

/-- The same comparison becomes an isomorphism after derived completion
along any finite family whose ideal contains the image of h. -/
theorem isIso_baseChangeMap_complete (g : Sh →+* B) {n : ℕ} (b : Fin n → B)
    (hg : g (algebraMap S Sh h) ∈ Ideal.span (Set.range b)) :
    IsIso (Functor.whiskerRight (baseChangeMap g) (derivedCompletionFunctor B b)) := by
  have h₀ : completedBaseAug (algebraMap S Sh h) = 0 := by
    change Polynomial.eval (1 : ℤ) h = 0
    simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro A
  let F := derivedCompletionFunctor B b
  let e := totalDerivedExtensionScalarsComp.{0,0} taylor g
  change IsIso (F.map (e.inv.app (habiroCohomology.obj A) ≫
    (totalDerivedExtensionScalars.{0,0,0} g).functor.map (transpose.app A)))
  rw [F.map_comp]
  exact IsIso.comp_isIso' inferInstance (isIso_completed_extension g b hg (transpose.app A)
    (transpose_iso completedBaseAug (m := 1) le_rfl (by rw [pow_one, h₀]) A))

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. The first equivalence of
completed derived extensions, for any target ideal generated by the
family b and containing the image of h. -/
def completedBaseChangeIso (g : Sh →+* B) {n : ℕ} (b : Fin n → B)
    (hg : g (algebraMap S Sh h) ∈ Ideal.span (Set.range b)) :
    (habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0} (g.comp taylor)).functor) ⋙
        derivedCompletionFunctor B b ≅
      (taylorCochains ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor) ⋙
        derivedCompletionFunctor B b :=
  have := isIso_baseChangeMap_complete g b hg
  asIso (Functor.whiskerRight (baseChangeMap g) (derivedCompletionFunctor B b))

/-- The completed arrow is obtained by applying derived completion over B
to the canonical base change map. -/
theorem completedBaseChangeIso_hom (g : Sh →+* B) {n : ℕ} (b : Fin n → B)
    (hg : g (algebraMap S Sh h) ∈ Ideal.span (Set.range b)) :
    (completedBaseChangeIso g b hg).hom =
      Functor.whiskerRight (baseChangeMap g) (derivedCompletionFunctor B b) := by
  rw [completedBaseChangeIso]
  rfl

end Completion

section Period

open Scholze DerivedCompletion
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (tilt(p, C))

variable (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]
  [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]
  [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]

private theorem period_dvd (ε : tilt(p, C)) (hε : IsRootSystem p C ε) :
    xi p C ε hε ∣ periodBase p C ε hε (algebraMap S Sh h) := by
  change xi p C ε hε ∣ periodBase p C ε hε (algebraMap S Sh (Polynomial.X - 1))
  rw [map_sub, map_one, map_sub, map_one, (periodBase_spec p C ε hε).1]
  exact ⟨_, (xi_spec p C ε hε).symm⟩

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102, lines 7910–7916.
The comparison over A_inf is an isomorphism upon derived extension to
A_inf/(pᵏ, ξᵐ), for each pair of exponents independently. -/
theorem period_reduction (ε : tilt(p, C)) (hε : IsRootSystem p C ε) (k m : ℕ) :
    IsIso (Functor.whiskerRight (baseChangeMap (periodBase p C ε hε))
      (totalDerivedExtensionScalars.{0,0,0} (Ideal.Quotient.mk
        (Ideal.span {((p : ℕ) : Ainf(p, C)) ^ k, xi p C ε hε ^ m}))).functor) := by
  apply isIso_baseChangeMap_extend
  refine ⟨m, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨y, hy⟩ := pow_dvd_pow_of_dvd (period_dvd p C ε hε) m
  rw [hy]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102, (I.3.5.3.2), first arrow
on derived complexes. The base maps are the composite ℋ → Ŝ → A_inf
and the map Ŝ → A_inf of ADII v1, Theorem 9.2.1, p. 24.
On both sides we take derived (p, ξ)-completion over A_inf. -/
def periodComparison (ε : tilt(p, C)) (hε : IsRootSystem p C ε) :
    (habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0}
        ((periodBase p C ε hε).comp taylor)).functor) ⋙
          derivedCompletionFunctor (Ainf(p, C)) ![(p : Ainf(p, C)), xi p C ε hε] ≅
      (taylorCochains ⋙ (totalDerivedExtensionScalars.{0,0,0} (periodBase p C ε hε)).functor) ⋙
          derivedCompletionFunctor (Ainf(p, C)) ![(p : Ainf(p, C)), xi p C ε hε] := by
  apply completedBaseChangeIso
  obtain ⟨y, hy⟩ := period_dvd p C ε hε
  rw [hy]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩)

/-- Both the finite reductions and the completed first arrow come from
the same canonical natural transformation over A_inf. -/
theorem periodComparison_hom (ε : tilt(p, C)) (hε : IsRootSystem p C ε) :
    (periodComparison p C ε hε).hom =
      Functor.whiskerRight (baseChangeMap (periodBase p C ε hε))
        (derivedCompletionFunctor (Ainf(p, C)) ![(p : Ainf(p, C)), xi p C ε hε]) := by
  rw [periodComparison, completedBaseChangeIso_hom]

end Period

/-- Restriction of the normalized cochains commutes with extension by zero before localization. -/
theorem restrictionIso_inv_app (A : Sm) :
    restrictionIso.inv.app A =
      DerivedCategory.Q.map (HomologicalComplex.mapHomologicalComplexExtendIso
        (res) (cochains.obj A) (emb)).hom ≫
      (res).mapDerivedCategoryFactors.inv.app ((cochains.obj A).extend (emb)) := by rfl

end Masullo.ADII.Hab.TaylorBaseChange
