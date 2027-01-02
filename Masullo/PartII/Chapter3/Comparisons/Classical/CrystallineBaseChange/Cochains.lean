module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Tensor
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Tensor
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.Completion
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Regular.Flat
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Adjunction.Additive
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import TauCeti.RingTheory.Prismatic.Orientation
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.QuotSMulTop

/-! Complete II.3.8.2.5, p. 208. Passage from the completed tensor products to
ordinary cochains over an arbitrary crystalline prism, without a Noetherian
hypothesis on the target. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.CrystallinePullback

open CategoryTheory PrimeComparison TauCeti
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

open AlgebraicTopology HomologicalComplex CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable {p : Nat.Primes} [Fact p.val.Prime] {T S : Type u} [CommRing T] [CommRing S]
    [DeltaRing p.val T] [DeltaRing p.val S] {H : Ideal T} {K : Ideal S}
    {R : CommAlgCat.{u} (T ⧸ H)} {Y : CommAlgCat.{u} (S ⧸ K)}
    {b : T →+* S} {I : Type u} {v : I → R}

local notation:max "pI" B:arg => Ideal.span {(p.val : B)}
local notation "U(" B ")" => forget₂ (CommAlgCat B) (AlgCat B) ⋙ forget₂ (AlgCat B) (ModuleCat B)
local notation "ι" => ComplexShape.embeddingUpNat
local notation "comp" => completionFunctor (pI S) (Submodule.fg_span_singleton _)

namespace Change

variable (F : Change p b R Y) (D : Family p v)

private theorem extend_family (hr : IsRegular (p.val : S)) (hK : K = pI S) (hD : ∀ a, Module.Flat T (D.atDeg a).ring) :
    ∃ (E : Family p (F.u ∘ v)) (l : (D.rings ⋙ U(T)) ⋙ ModuleCat.extendScalars b ⟶ E.rings ⋙ U(S)),
      ∀ a, IsIso ((scalarReduction (p.val : S)).map (l.app a)) := by
  choose L j k hk using fun a => F.tensor_crystalline hr hK (D.atDeg a) (hD a)
  let E : Family p (F.u ∘ v) := ⟨L⟩
  have natural {a c : SimplexCategory} (θ : a ⟶ c) :
      (j c).comp (D.rings.map θ).hom.toRingHom =
        (E.rings.map θ).hom.toRingHom.comp (j a) := by
    let t := fun i : Fin (a.len+1) × I => (L c).x (θ.toOrderHom i.1, i.2)
    have ht (i) : Ideal.Quotient.mk _ (t i) = (L c).point.mark (F.u (copies v a i)) :=
      (L c).residue (θ.toOrderHom i.1, i.2)
    apply (F.transfer (D.atDeg a) (L c).point t ht).unique
    · exact ⟨(hk c).1.pre (D.step_spec θ).1, fun i =>
        (congrArg (j c) ((D.step_spec θ).2 i)).trans ((hk c).2.1 _)⟩
    · exact ⟨(hk a).1.post (E.step_spec θ).1, fun i =>
        (congrArg (E.rings.map θ).hom ((hk a).2.1 i)).trans ((E.step_spec θ).2 i)⟩
  refine ⟨E, ⟨k, ?_⟩, fun a => (hk a).2.2.2⟩
  intro a c θ
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  exact ((hk c).2.2.1 ((D.rings.map θ).hom x)).trans
    ((RingHom.congr_fun (natural θ) x).trans (congrArg (E.rings.map θ).hom ((hk a).2.2.1 x).symm))

private theorem flat_ext (b : T →+* S) (A : CommAlgCat.{u} T) (hf : Module.Flat T A) :
    Module.Flat S ((ModuleCat.extendScalars b).obj (ModuleCat.of T A)) := by
  let := b.toAlgebra
  exact (Module.Flat.baseChange T S A : Module.Flat S (S ⊗[T] A))

private theorem mark_terms {Q : CommAlgCat.{u} S} (A : RelativeMark p Y Q) (hK : K = pI S) :
    IsSMulRegular Q (p.val : S) ∧ IsAdicComplete (pI S) Q := by
  let := A.delta
  have he : A.prism.ideal = pI Q := by
    rw [A.ideal_eq, hK, Ideal.map_span, Set.image_singleton, map_natCast]
  let o : A.prism.Orientation := ⟨_, he⟩
  constructor
  · apply (isSMulRegular_algebraMap_iff Q).mp
    rw [map_natCast]
    exact o.isRegular.isSMulRegular
  · apply (IsAdicComplete.map_algebraMap_iff (S := Q) _ Q).mp
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact complete A hK

private theorem on_cochains (hr : IsRegular (p.val : S)) (hK : K = pI S)
    (hD : ∀ a, Module.Flat T (D.atDeg a).ring)
    {J : Type u} {w : J → Y} (E : Family p w)
    (l : (D.rings ⋙ U(T)) ⋙ ModuleCat.extendScalars b ⟶ E.rings ⋙ U(S))
    (hl : ∀ a, IsIso ((scalarReduction (p.val : S)).map (l.app a))) :
    Nonempty ((comp).obj ((extensionOfScalarsComplexGeneral.{u,0,u} b).obj
      (((affineCochains T).obj D.rings).extend ι)) ≅ affineComplex E.rings) := by
  let A := ModuleCat.extendScalars.{u,u,u} b
  let : A.Additive := (ModuleCat.extendRestrictScalarsAdj b).left_adjoint_additive
  let C := (affineCochains T).obj D.rings
  let e := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso A
  let a := mapHomologicalComplexExtendIso A C ι
  let t := a.symm ≪≫ ((ι).extendFunctor _).mapIso (e.app (D.rings ⋙ U(T)))
  let g := (alternatingCofaceMapComplex _).map l
  have ht (a : SimplexCategory) :
      IsSMulRegular (((D.rings ⋙ U(T)) ⋙ A).obj a) (p.val : S) := by
    have := flat_ext b (D.atDeg a).ring (hD a)
    exact Module.Flat.isSMulRegular_of_isRegular (M := A.obj (ModuleCat.of T (D.atDeg a).ring))
      hr
  let red := (scalarReduction (p.val : S)).mapHomologicalComplex (.up ℕ)
  have hh : ∀ n, IsIso ((red.map g).f n) := fun n => hl ⦋n⦌
  have : IsIso (red.map g) := HomologicalComplex.Hom.isIso_of_components _
  obtain ⟨φ, _⟩ := derivedCompletion_of_reduction (p.val : S) g (fun n => ht ⦋n⦌)
    (fun n => (mark_terms (E.atDeg ⦋n⦌).point hK).1)
    (fun n => (mark_terms (E.atDeg ⦋n⦌).point hK).2)
    (show QuasiIso (red.map g) by infer_instance)
  exact ⟨(comp).mapIso (DerivedCategory.Q.mapIso t) ≪≫ φ⟩

include F in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For flat marked charts,
derived p-completion of the ordinary extension of their cochains computes
the affine relative Čech complex on the new residue algebra. -/
theorem comparison_crystalline (hr : IsRegular (p.val : S)) (hK : K = pI S) (hD : ∀ a, Module.Flat T (D.atDeg a).ring)
    {J : Type u} {w : J → Y} (E : Family p w) :
    Nonempty ((comp).obj ((extensionOfScalarsComplexGeneral.{u,0,u} b).obj
      (((affineCochains T).obj D.rings).extend ι)) ≅ affineComplex E.rings) := by
  obtain ⟨L, l, hl⟩ := F.extend_family D hr hK hD
  obtain ⟨i⟩ := on_cochains D hr hK hD L l hl
  obtain ⟨j⟩ := L.independent E
  exact ⟨i ≪≫ j⟩

end Change
end Masullo.ADIV.Interpolation.CrystallinePullback
