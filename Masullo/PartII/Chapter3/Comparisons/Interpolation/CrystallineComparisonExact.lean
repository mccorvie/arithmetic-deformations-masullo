module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBase
public import StacksFrontier.Homology.HomComplex.DerivedAdjunction
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallineComparisonExact_Imports

/-!
# Extension across the completion unit in (II.3.8.2.3)

Complete §II.3.8.2, pp. 207–208. Work in D(Â), with Kp before scalar extension
and crystalline sections restricted along Â → B → S. In the module universe of
the small crystalline site, maps and derived pairings into crystalline sections
extend uniquely across the p-completion of the site cohomology.

TODO(later): Canonicity and multiplicativity in Theorem II.3.8.2.1 need global
prismatic sections of the Frobenius pullback over (S, (p)), the two comparison
maps of (II.3.8.2.3) and the derived products. The extension tests below concern
only the underlying Â-linear maps and pairings.
-/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.CrystallineComparisonExact

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CompletedSupplements PrimeComparison PrimewiseComparisonUncompleted UncompletedSiteCompletion
open StacksDraft.DerivedHom
open scoped CategoryTheory.Prod

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory CrystallineTower.products

universe u

section Completion

variable {R : Type u} [CommRing R] (p : Nat.Primes)
local notation "η" => completionUnit (Ideal.span {(p.val : R)}) (Submodule.fg_span_singleton _)
local notation "Λp" => completionFunctor (Ideal.span {(p.val : R)}) (Submodule.fg_span_singleton _)

-- Use the same vanishing for ordinary maps and for maps into an internal Hom.
-- The tensor–Hom adjunction is additive, which suffices for the integer p.
private theorem cce346_vanish {W V Y T : DerivedCategory (ModuleCat.{u+1} R)}
    (hT : IsDerivedCompleteAt T (p.val : R)) (hw : IsIso (p.val • 𝟙 W))
    (e : (W ⟶ Y) ≃+ (V ⟶ T)) (g : W ⟶ Y) : g = 0 := by
  have h : Function.Bijective (fun k : W ⟶ Y => (p.val • 𝟙 W) ≫ k) :=
    (asIso (p.val • 𝟙 W)).symm.homFromEquiv.bijective
  apply e.injective
  rw [map_zero]
  apply DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hT _ (e g)
  apply (Function.Bijective.of_comp_iff _ e.bijective).mp
  have eq : (fun k : V ⟶ T => ((p.val : R) • 𝟙 V) ≫ k) ∘ e =
      e ∘ (fun k : W ⟶ Y => (p.val • 𝟙 W) ≫ k) := by
    funext k
    simp only [Function.comp_apply, Nat.cast_smul_eq_nsmul, Preadditive.nsmul_comp,
      Category.id_comp, map_nsmul]
  rw [eq]
  exact e.bijective.comp h

-- The reflection defining Kp lives one module universe below crystalline sections.
-- Its cone remains uniquely p-divisible after lifting the module universe.
private theorem cce346_precomp (X : DerivedCategory (ModuleCat.{u} R))
    {Y : DerivedCategory (ModuleCat.{u+1} R)}
    (van : ∀ W : DerivedCategory (ModuleCat.{u+1} R), IsIso (p.val • 𝟙 W) →
      ∀ g : W ⟶ Y, g = 0) :
    Function.Bijective (fun g : (raise R).obj ((Λp).obj X) ⟶ Y =>
      (raise R).map ((η).app X) ≫ g) := by
  obtain ⟨Z, a, b, ht⟩ := distinguished_cocone_triangle ((η).app X)
  have hz : IsIso (p.val • 𝟙 Z) :=
    HodgeTateSpectral.cone_invertible p.val ht (HodgeTateSpectral.complete_unit_iso p X)
  let L := (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory
  have hs : IsIso (p.val • 𝟙 (L.obj Z)) := by
    rw [← L.map_id, ← Functor.map_nsmul]
    infer_instance
  have dt := L.map_distinguished _ ht
  constructor
  · intro f g e
    apply sub_eq_zero.mp
    obtain ⟨m, hm⟩ := Triangle.yoneda_exact₂ _ dt (f - g)
      ((Preadditive.comp_sub _ _ _).trans (sub_eq_zero.mpr e))
    exact hm.trans (by rw [van _ hs m, comp_zero]; rfl)
  · intro f
    have ht' : IsIso (p.val • 𝟙 ((L.obj Z)⟦(-1 : ℤ)⟧)) := by
      rw [← (shiftFunctor (DerivedCategory (ModuleCat.{u+1} R)) (-1 : ℤ)).map_id,
        ← Functor.map_nsmul]
      infer_instance
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ dt) f (van _ ht' _)
    exact ⟨g, hg.symm⟩

variable (d : DerivedHomAdjunction.{u,u+1} R)

private theorem cce346_precomp_left (X : DerivedCategory (ModuleCat.{u} R))
    (Z : DerivedCategory (ModuleCat.{u+1} R))
    {Y : DerivedCategory (ModuleCat.{u+1} R)} (hY : IsDerivedCompleteAt Y (p.val : R)) :
    let K := (raise R).obj ((Λp).obj X)
    let i := (raise R).map ((η).app X)
    Function.Bijective (fun g : d.tensor.obj (K, Z) ⟶ Y =>
      d.tensor.map (i ×ₘ 𝟙 Z) ≫ g) := by
  intro K i
  let T := d.hom.obj (Opposite.op Z, Y)
  have h := cce346_precomp p X (Y := T) (fun W hw =>
    cce346_vanish p hY hw (d.homEquiv W Z Y))
  apply (Function.Bijective.of_comp_iff _ (d.homEquiv K Z Y).bijective).mp
  have eq (g : K ⟶ T) :
      d.tensor.map (i ×ₘ 𝟙 Z) ≫ d.homEquiv K Z Y g =
        d.homEquiv _ Z Y (i ≫ g) := (d.homEquiv_naturality_left i g).symm
  simp only [Function.comp_def, eq]
  exact (d.homEquiv _ Z Y).bijective.comp h

private theorem cce346_precomp_tensor (X : DerivedCategory (ModuleCat.{u} R))
    {Y : DerivedCategory (ModuleCat.{u+1} R)} (hY : IsDerivedCompleteAt Y (p.val : R)) :
    let K := (raise R).obj ((Λp).obj X)
    let i := (raise R).map ((η).app X)
    Function.Bijective (fun g : d.tensor.obj (K, K) ⟶ Y => d.tensor.map (i ×ₘ i) ≫ g) := by
  intro K i
  let C := (raise R).obj X
  have h : Function.Bijective (fun g : d.tensor.obj (C, K) ⟶ Y =>
      d.tensor.map (𝟙 C ×ₘ i) ≫ g) := by
    apply (Function.Bijective.of_comp_iff _
      (Iso.homFromEquiv (Z := Y) (d.tensorSwap C K).symm).bijective).mp
    change Function.Bijective (fun g : d.tensor.obj (K, C) ⟶ Y =>
      d.tensor.map (𝟙 C ×ₘ i) ≫ (d.tensorSwap C K).hom ≫ g)
    have eq (g : d.tensor.obj (K, C) ⟶ Y) :
        d.tensor.map (𝟙 C ×ₘ i) ≫ (d.tensorSwap C K).hom ≫ g =
          (d.tensorSwap C C).hom ≫ d.tensor.map (i ×ₘ 𝟙 C) ≫ g := by
      rw [← Category.assoc, d.tensorSwap_naturality, Category.assoc]
      rfl
    rw [funext eq]
    exact (Iso.homFromEquiv (Z := Y) (d.tensorSwap C C).symm).bijective.comp
      (cce346_precomp_left p d X C hY)
  have eq := d.tensor_map_comp (𝟙 C) i i (𝟙 K)
  rw [Category.comp_id, Category.id_comp] at eq
  simp only [← eq, Category.assoc]
  exact h.comp (cce346_precomp_left p d X K hY)

end Completion

section Endpoints

attribute [local instance] HasExt.standard

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (ch : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "aB" => toCompletedBase J.prism p
local notation "IB" => Ideal.map aB J.prism.I
local notation "S" => B ⧸ IB
local notation:max "pIdeal" T:arg => Ideal.span {(p.val : T)}
local notation "aS" => RingHom.comp (Ideal.Quotient.mk IB) aB

/-- Paper: Complete Equation (II.3.8.2.3), p. 208. Auxiliary property before base change.
Over Â, maps and derived pairings from site cohomology to the crystalline sections
of the ordinary special fibre extend uniquely across the completion unit defining
`Kp`. This extension property holds even without smoothness. -/
theorem completion_unit_maps_and_pairings :
    let ρ := (Ideal.quotientMap IB aB (Ideal.le_comap_map (I := J.prism.I))).comp J.residueMap
    let κ := (Ideal.Quotient.mk (pIdeal S)).comp ρ
    let fibre := pullback.snd f (Spec.map (CommRingCat.ofHom κ))
    letI := crystallineBaseAlgebra p J.normalization
    let T := crystallineSections p (crystallineBasePowers p J.normalization) fibre
      (Ideal.mem_span_singleton_self _)
    let Y := (ModuleCat.restrictScalars.{u+1} aS).mapDerivedCategory.obj T
    let K := (raise Â).obj (Kp f N ch p)
    let C := DerivedCategory.Plus.ι.obj (completedSiteCohomology f N ch)
    let i := (raise Â).map ((completionUnit (pIdeal Â) (Submodule.fg_span_singleton _)).app C)
    let d := derivedHomAdjunctionOverRing.{u,u+1} Â
    Function.Bijective (fun g : K ⟶ Y => i ≫ g) ∧
      Function.Bijective (fun g : d.tensor.obj (K, K) ⟶ Y => d.tensor.map (i ×ₘ i) ≫ g) := by
  intro ρ κ fibre T Y K C i d
  let := crystallineBaseAlgebra p J.normalization
  have hT : IsDerivedComplete (pIdeal S) T :=
    CrystallineTower.crystallineSections_complete p (crystallineBasePowers p J.normalization)
      fibre (Ideal.mem_span_singleton_self _)
  have hc : IsDerivedComplete (pIdeal Â) Y := by
    apply (isDerivedComplete_restrictScalars_iff Â S aS (pIdeal Â) T).mpr
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact hT
  have hY := hc _ (Ideal.mem_span_singleton_self _)
  exact ⟨cce346_precomp p C (Y := Y) (fun W hw =>
      cce346_vanish p hY hw (AddEquiv.refl (W ⟶ Y))),
    cce346_precomp_tensor p d C hY⟩

end Endpoints

section Witness

open Polynomial

/-- Paper: Complete Equation (II.3.8.2.3), p. 208. Joint non-vacuity of the
setup on the affine line over the cyclotomic prism of Example II.1.2.2.1.
The p-th Adams operation moves the polynomial variable, the ordinary residue
field is ℤ/p, and `Kp` is derived p-complete for both choices of Adams algebra. -/
theorem cyclotomic_line_witness (p : Nat.Primes) :
    ∃ (G : AllOrders.Prism (Polynomial ℤ)) (N : AllOrders.Normalized G) (J : JointCompletion N),
      let R := Polynomial ℤ ⧸ G.I
      let f := Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))
      let D := CompletedBase J.prism p ⧸ Ideal.map (toCompletedBase J.prism p) J.prism.I
      G.I = Ideal.span {X - C (1 : ℤ)} ∧
        (∀ (n : ℕ) (hn : n ≠ 0), G.special.adamsRingHom hn X = X ^ n) ∧
        G.special.adamsRingHom p.property.ne_zero X ≠ X ∧
        Smooth f ∧ Nonempty ((D ⧸ Ideal.span {(p.val : D)}) ≃+* ZMod p.val) ∧
        ∀ ch : AllOrders.Choice, IsDerivedComplete
          (Ideal.span {(p.val : AdicCompletion G.I (Polynomial ℤ))}) (Kp f N ch p) := by
  obtain ⟨G, hJ, hψ, ⟨N⟩⟩ := Masullo.PartII.Chapter2.exists_cyclotomicPrism
  obtain ⟨J⟩ := exists_jointCompletion N
  have hI : G.I = Ideal.span {X - C (1 : ℤ)} := by
    rw [← G.J_one, hJ, cyclotomic_one, map_one]
  refine ⟨G, N, J, ?_⟩
  intro R f D
  refine ⟨hI, hψ, ?_, ?_, ?_, ?_⟩
  · rw [hψ]
    intro h
    have he := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_X] at he
    exact p.property.ne_one he
  · rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
      RingHom.smooth_algebraMap]
    exact ⟨inferInstance, inferInstance⟩
  · let A₀ := AdicCompletion G.I (Polynomial ℤ) ⧸ J.prism.I
    let e : A₀ ≃+* ℤ :=
      (RingEquiv.ofBijective J.residueMap J.residueMap_bijective).symm.trans
        ((Ideal.quotEquivOfEq hI).trans (quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv)
    obtain ⟨v, -⟩ := crystallineBase_residueEquiv p J.normalization
    let w := Ideal.quotientEquiv (Ideal.span {(p.val : A₀)}) (Ideal.span {(p.val : ℤ)}) e
      (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
    exact ⟨v.symm.trans (w.trans (Int.quotientSpanNatEquivZMod p.val))⟩
  · intro ch
    let I := Ideal.span {(p.val : AdicCompletion G.I (Polynomial ℤ))}
    have H := DerivedCompletion.derivedCompletion_isReflection _
      (completionGenerators I (Submodule.fg_span_singleton _)).val
    rw [(completionGenerators I (Submodule.fg_span_singleton _)).property] at H
    exact H.1 (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N ch))

end Witness

end Masullo.ADIV.Interpolation.CrystallineComparisonExact
