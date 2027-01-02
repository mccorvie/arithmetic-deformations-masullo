module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Target
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Tensor
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange.Fibre
public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Cochains
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Derived
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.DiagonalFlat
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Scalar
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Toric
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBase
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.Completion
import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.BaseChange
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentReducedForms
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Bounds
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Fields
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Purity
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import StacksFrontier.Homology.KFlat.Bifunctor
import StacksFrontier.RingTheory.Flat.Prod
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-! Complete II.3.8.2.5, p. 208. The completed derived extension of the
affine cochains along a crystalline target is computed by the completed
PD envelopes over D. This is the affine de Rham side of the comparison with
crystalline cohomology of the special fibre. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory TauCeti AlgebraicTopology HomologicalComplex MonoidalCategory
open Interpolation.CrystallinePullback LaurentChart CochainComplex.DerivedExtensionScalars
open scoped Simplicial ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

local notation "ι" => ComplexShape.embeddingUpNat
local notation "C(" T "," L ")" => HomologicalComplex.extend (Functor.obj (affineCochains T) L) ι

section Bounds

variable {T k : Type u} [CommRing T] [CommRing k]

private theorem cone_flat {X Y : CochainComplex (ModuleCat.{u} T) ℤ} (f : X ⟶ Y)
    (hX : ∀ i, Module.Flat T (X.X i)) (hY : ∀ i, Module.Flat T (Y.X i)) (i : ℤ) :
    Module.Flat T ((CochainComplex.mappingCone f).X i) := by
  let a := homotopyCofiber.XIsoBiprod f i (i+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _
  have := hX (i + 1)
  have := hY i
  have : Module.Flat T (X.X (i+1) × Y.X i) := Module.Flat.prod
  exact Module.Flat.of_linearEquiv (M := X.X (i+1) × Y.X i) a.toLinearEquiv

/-- Over a Noetherian ring the cohomological bound on a closed fibre
depends only on the quasi-isomorphism class of a bounded below complex of
flat modules. -/
theorem primeQuotientBound_fibre_iff [IsNoetherianRing T] (q : T →+* k)
    {X Y : CochainComplex (ModuleCat.{u} T) ℤ} {a : ℤ}
    (ha : X.IsStrictlyGE a) (hb : Y.IsStrictlyGE a)
    (hX : ∀ i, Module.Flat T (X.X i)) (hY : ∀ i, Module.Flat T (Y.X i))
    (f : X ⟶ Y) (hf : QuasiIso f) (n : ℤ) :
    PrimeQuotientBound ((CochainComplex.extendScalars q).obj X) n ↔
      PrimeQuotientBound ((CochainComplex.extendScalars q).obj Y) n := by
  refine forall_congr' fun P => ?_
  rw [CochainComplex.isLE_iff, CochainComplex.isLE_iff]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  let M := (ModuleCat.restrictScalars q).obj (ModuleCat.of k (k ⧸ P.asIdeal))
  have hge := CochainComplex.isStrictlyGE_mappingCone f a a (a - 1)
  have hac := (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone f).mp hf
  have h := pure_acyclic (CochainComplex.mappingCone f) _ hge (cone_flat f hX hY) hac M
  have hq : QuasiIso (((tensorLeft M).mapHomologicalComplex (.up ℤ)).map f) := by
    apply (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).mpr
    exact fun j => (h j).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso f (tensorLeft M))
  have hqi : QuasiIsoAt (((tensorLeft M).mapHomologicalComplex (.up ℤ)).map f) i := hq.quasiIsoAt i
  exact (tensor_exact_scalar q X _ i).trans
    ((@exactAt_iff_of_quasiIsoAt _ _ _ _ _ _ _ _ i _ _ hqi).trans
      (tensor_exact_scalar q Y _ i).symm)

end Bounds

section Cochains

variable {p : Nat.Primes} {T S : Type u} [CommRing T] [CommRing S] {b : T →+* S}

local notation:max "pI" B:arg => Ideal.span {(p.val : B)}
local notation "U(" B ")" => forget₂ (CommAlgCat B) (AlgCat B) ⋙ forget₂ (AlgCat B) (ModuleCat B)
local notation "comp" => completionFunctor (pI S) (Submodule.fg_span_singleton _)

private theorem flat_ext (b : T →+* S) (A : CommAlgCat.{u} T) (hf : Module.Flat T A) :
    Module.Flat S ((ModuleCat.extendScalars b).obj (ModuleCat.of T A)) := by
  let := b.toAlgebra
  exact (Module.Flat.baseChange T S A : Module.Flat S (TensorProduct T S A))

/-- A map of cosimplicial algebras which is an isomorphism modulo p in every
degree computes the p-completed extension of flat cochains. -/
theorem cochains_completion (hr : IsRegular (p.val : S)) (L : CosimplicialObject (CommAlgCat.{u} T))
    (E : CosimplicialObject (CommAlgCat.{u} S)) (hL : ∀ a, Module.Flat T (L.obj a))
    (hE : ∀ a, IsSMulRegular (E.obj a) (p.val : S)) (hc : ∀ a, IsAdicComplete (pI S) (E.obj a))
    (l : (L ⋙ U(T)) ⋙ ModuleCat.extendScalars b ⟶ E ⋙ U(S))
    (hl : ∀ a, IsIso ((scalarReduction (p.val : S)).map (l.app a))) :
    Nonempty ((comp).obj ((extensionOfScalarsComplexGeneral.{u,0,u} b).obj C(T,L)) ≅
      affineComplex E) := by
  let A := ModuleCat.extendScalars.{u,u,u} b
  let : A.Additive := (ModuleCat.extendRestrictScalarsAdj b).left_adjoint_additive
  let C := (affineCochains T).obj L
  let e := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso A
  let a := mapHomologicalComplexExtendIso A C ι
  let t := a.symm ≪≫ ((ι).extendFunctor _).mapIso (e.app (L ⋙ U(T)))
  let g := (alternatingCofaceMapComplex _).map l
  have ht (a : SimplexCategory) : IsSMulRegular (((L ⋙ U(T)) ⋙ A).obj a) (p.val : S) := by
    have := flat_ext b (L.obj a) (hL a)
    exact Module.Flat.isSMulRegular_of_isRegular (M := A.obj (ModuleCat.of T (L.obj a))) hr
  let red := (scalarReduction (p.val : S)).mapHomologicalComplex (.up ℕ)
  have hh : ∀ n, IsIso ((red.map g).f n) := fun n => hl ⦋n⦌
  have : IsIso (red.map g) := HomologicalComplex.Hom.isIso_of_components _
  obtain ⟨φ, _⟩ := derivedCompletion_of_reduction (p.val : S) g (fun n => ht ⦋n⦌)
    (fun n => hE ⦋n⦌) (fun n => hc ⦋n⦌) (show QuasiIso (red.map g) by infer_instance)
  exact ⟨(comp).mapIso (DerivedCategory.Q.mapIso t) ≪≫ φ⟩

end Cochains

section Comparison

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {N : Normalization G} {p : Nat.Primes}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}

private theorem flat_terms (L : CosimplicialObject (CommAlgCat.{u} B))
    (hL : ∀ a, Module.Flat B (L.obj a)) (i : ℤ) : Module.Flat B ((C(B,L)).X i) := by
  let X := (affineCochains B).obj L
  by_cases hi : ∃ n, (ι).f n = i
  · obtain ⟨n, hn⟩ := hi
    have : Module.Flat B (X.X n) := hL ⦋n⦌
    exact Module.Flat.of_linearEquiv (X.extendXIso ι hn).toLinearEquiv
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (X.isZero_extend_X ι i (fun n hn => hi ⟨n, hn⟩))
    exact Module.Flat.of_retract (0 : (X.extend ι).X i →ₗ[B] B) 0
      (LinearMap.ext fun _ => Subsingleton.elim _ _)

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. The evaluation on the
Adams diagonal is an isomorphism in D(B). -/
theorem evaluation_isIso (F Z : MarkedDiagram N V p) (hF : F.IsCechAlexander)
    (hZ : Z.IsAdamsDiagonal) (α : F.algebras ⟶ Z.algebras) (hα : IsEvaluation (F := F) (D := Z) α) :
    QuasiIso (extendMap ((affineCochains B).map α) ι) :=
  (quasiIso_extendMap_iff _ _).mpr (p_comparison F Z hF hZ α hα)

/-- The canonical comparison from derived to termwise extension of the
Adams diagonal along b is invertible after derived p-completion. -/
theorem adams_scalar_comparison (Z : MarkedDiagram N V p) (hZ : Z.IsAdamsDiagonal)
    {D : Type u} [CommRing D] (hr : IsRegular (p.val : D)) (b : B →+* D)
    (H : Ideal D) (γ : DividedPowers H) (hb : IB ≤ H.comap b) :
    IsIso ((completionFunctor (pI D) (Submodule.fg_span_singleton _)).map
      ((totalDerivedExtensionScalars.{u,u,0} b).comparison.app (C(B,Z.algebras)))) := by
  let := N.noetherian
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv _
    (completedBaseEquiv G p).symm.toRingEquiv
  obtain ⟨F, _, hF, _⟩ := resolutions_exist N V p
  obtain ⟨α, hα⟩ := (evaluation_existsUnique F Z hF).exists
  obtain ⟨L, f, hf, hL, hu, hl⟩ := cechAlexander_reduced_boundedFlat F hF
  obtain ⟨h₀, h⟩ := cechAlexander_reduced_flat F hF
  have hB := primeQuotientBound_of_quasiIso (noetherian_purity _) h₀ hL hu h hl f hf
  have hFf := flat_terms F.algebras (cechAlexander_flat_completedBase F hF)
  have hZf := flat_terms Z.algebras (adamsDiagonal_flat Z hZ)
  have hB' := (primeQuotientBound_fibre_iff (Ideal.Quotient.mk (IB ⊔ pI B)) (a := 0)
    inferInstance inferInstance hFf hZf _ (evaluation_isIso F Z hF hZ α hα) _).mp hB
  have hk := koszul_comparison_of_closed b (p.val : D) (p.val : B) IB (C(B,Z.algebras))
    ((completedBase_principal N p).imp_right fun ⟨d, hd, h⟩ => ⟨d, hd.left, h⟩)
    (crystallineBase_regular p N).isSMulRegular hr
    ⟨p.val, closed_pow p b IB (completedBase_principal N p) H γ hb⟩
    hZf (.inr (.inr ⟨_, hB'⟩))
  rw [map_natCast] at hk
  exact koszul_completion_isIso _ hk

variable [Fact p.val.Prime]

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. The derived p-complete
extension of the affine primewise complex along b is the alternating
cochain complex of the completed PD envelopes over (D,H,γ) attached to the
special fibre (D/H) ⊗ R. -/
theorem affine_envelope_specialization (F : MarkedDiagram N V p) (hF : F.IsCechAlexander)
    {D : Type u} [CommRing D] [DeltaRing p.val D] (S : CrystallineTarget N p D) :
    Nonempty ((completionFunctor (pI D) (Submodule.fg_span_singleton _)).obj
      ((scalarExtension S.b).obj (affineComplex F.algebras)) ≅ affineComplex (S.diagram V)) := by
  obtain ⟨_, Z, _, hZ⟩ := resolutions_exist N V p
  obtain ⟨α, hα⟩ := (evaluation_existsUnique F Z hF).exists
  have h : IsIso (DerivedCategory.Q.map (extendMap ((affineCochains B).map α) ι)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (evaluation_isIso F Z hF hZ α hα)
  let e : affineComplex F.algebras ≅ affineComplex Z.algebras := @asIso _ _ _ _ _ h
  have hI : IB ≤ S.H.comap S.b := Ideal.map_le_iff_le_comap.mpr S.le
  let c := (completionFunctor (pI D) (Submodule.fg_span_singleton _)).map
    ((totalDerivedExtensionScalars.{u,u,0} S.b).comparison.app (C(B,Z.algebras)))
  have hc : IsIso c := adams_scalar_comparison Z hZ S.regular S.b S.H S.powers hI
  obtain ⟨i⟩ := cochains_completion S.regular Z.algebras (S.diagram V) (adamsDiagonal_flat Z hZ)
    (fun a => by
      apply (isSMulRegular_algebraMap_iff ((S.diagram V).obj a)).mp
      rw [map_natCast]
      exact (S.envelope_regular V a.len).isSMulRegular)
    (fun a => by
      apply (IsAdicComplete.map_algebraMap_iff (S := (S.diagram V).obj a) _ _).mp
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      exact S.envelope_complete V a.len)
    (S.scalarMap Z hZ) (S.scalarMap_isIso Z hZ)
  exact ⟨(completionFunctor (pI D) (Submodule.fg_span_singleton _)).mapIso
    ((scalarExtension S.b).mapIso e) ≪≫ (@asIso _ _ _ _ c hc) ≪≫ i⟩

end Comparison

end Masullo.ADIV.PrimeComparison
