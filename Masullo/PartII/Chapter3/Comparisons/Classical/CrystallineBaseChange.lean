module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Adams
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Cochains
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Derived
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Envelopes
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.ModelComparison
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Residue
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Smooth
import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.RingTheory.Prismatic.Crystalline

/-! Complete II.3.8.2.1, pp. 208–210. Base change of the completed
primewise complex to a bounded crystalline prism. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open AlgebraicGeometry CategoryTheory TauCeti
open Interpolation.CrystallinePullback CochainComplex.DerivedExtensionScalars
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {N : Normalization G} {V : Chart G R}

attribute [local instance] instPrimeSec5b

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "pIdeal" T => Ideal.span {(p.val : T)}
local notation "pComp" T => completionFunctor (pIdeal T) (Submodule.fg_span_singleton _)

private theorem cech_exists {D : Type u} [CommRing D] [DeltaRing p.val D] (P : Prism p.val D)
    (hb : P.IsBounded) {K : Ideal D} (hP : P.ideal = K) (hK : K = pIdeal D)
    (Y : CommAlgCat.{u} (D ⧸ K)) (hY : Algebra.Smooth (D ⧸ K) Y) :
    Nonempty (RelativeCech p Y) := by
  subst K
  exact smooth_relativeCech p (Prism.Orientation.crystalline (P.isCrystalline_iff.mpr hK)) hb Y

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. The first isomorphism on
an affine chart, for every relative Čech–Alexander diagram over the
bounded crystalline prism (D,(p)). The derived extension of the affine
coefficients along b is derived p-complete. Its special fibre is the
pullback along ψ ∘ u. -/
theorem affine_prismatic_specialization (F : MarkedDiagram N V p) (hF : F.IsCechAlexander)
    {D : Type u} [CommRing D] [DeltaRing p.val D] (P : Prism p.val D)
    (bounded : P.IsBounded) (crys : P.ideal = pIdeal D) (b : B →+* D)
    (bj : Ideal.map b J = P.ideal)
    (bφ : ∀ x, b (completedFrobenius p N x) = DeltaRing.frobenius p.val D (b x))
    (H : Ideal D) (γ : DividedPowers H) (hp : (p.val : D) ∈ H)
    (hbI : G.I ≤ H.comap (b.comp (toCompletedBase G p))) :
    let u := Ideal.quotientMap H (b.comp (toCompletedBase G p)) hbI
    let K := (pComp D).obj ((scalarExtension b).obj (affineComplex F.algebras))
    let ψ := (dividedPowerResidue_existsUnique p H γ hp).exists.choose
    let twisted : CommAlgCat.{u} (D ⧸ pIdeal D) := letI := (ψ.comp u).toAlgebra
      CommAlgCat.of _ ((D ⧸ pIdeal D) ⊗[A ⧸ G.I] R)
    Nonempty (RelativeCech p twisted) ∧
      ∀ E : RelativeCech p twisted, Nonempty (K ≅ affineComplex E.rings) := by
  intro u K ψ twisted
  have hc := P.isCrystalline_iff.mpr crys
  have hr : IsRegular (p.val : D) := hc.isRegular_natCast
  let := (completedBase_delta N p).choose
  have hψ := (dividedPowerResidue_existsUnique p H γ hp).exists.choose_spec
  obtain ⟨S⟩ := crystalline_change (R := R) N hr b (bj.trans crys) bφ H hbI ψ hψ
  have hT : Algebra.Smooth (D ⧸ pIdeal D) twisted := by
    let := (ψ.comp u).toAlgebra
    have := V.smooth
    exact (inferInstance : Algebra.Smooth (D ⧸ pIdeal D) ((D ⧸ pIdeal D) ⊗[A ⧸ G.I] R))
  refine ⟨cech_exists p P bounded crys rfl twisted hT, fun E => ?_⟩
  obtain ⟨L, hL, ⟨e⟩⟩ := cechAlexander_family F hF (completedBase_delta N p).choose_spec
  obtain ⟨M, ⟨m⟩⟩ := relativeCech_family E
  obtain ⟨i⟩ := S.comparison_crystalline L hr rfl hL M
  let X := ((affineCochains B).obj F.algebras).extend ComplexShape.embeddingUpNat
  have hI : Ideal.map (toCompletedBase G p) G.I ≤ H.comap b :=
    Ideal.map_le_iff_le_comap.mpr hbI
  let c := (pComp D).map ((totalDerivedExtensionScalars.{u,u,0} b).comparison.app X)
  have hc' : IsIso c := crystalline_scalar_comparison F hF hr b H γ hI
  let a := (ComplexShape.embeddingUpNat.extendFunctor _).mapIso ((affineCochains B).mapIso e)
  let t := (pComp D).mapIso ((extensionOfScalarsComplexGeneral.{u,0,u} b).mapIso a)
  exact ⟨(@asIso _ _ _ _ c hc') ≪≫ t.symm ≪≫ i ≪≫ (affineComplexFunctor D).mapIso m⟩

private theorem fibre_iso {A₀ C : Type u} [CommRing A₀] [CommRing C] [Algebra A₀ R] (u : A₀ →+* C) :
    letI := u.toAlgebra
    ∃ ε : Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap A₀ R)))
        (Spec.map (CommRingCat.ofHom u)) ≅ Spec (CommRingCat.of (C ⊗[A₀] R)),
      ε.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap C (C ⊗[A₀] R))) =
        Limits.pullback.snd _ _ := by
  let := u.toAlgebra
  refine ⟨Limits.pullbackSymmetry _ _ ≪≫ pullbackSpecIso A₀ C R, ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans
    (Limits.pullbackSymmetry_hom_comp_fst _ _))
  exact pullbackSpecIso_hom_fst A₀ C R

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. At a crystalline target the special
fibre for the crystalline site uses the untwisted map to D/H. The
intermediate prismatic argument uses ψ after that ordinary map, and the
extension of the affine coefficients along b is derived p-complete.
Proved outright on pure standard axioms (moved from `Classical.lean` to eliminate the
forward `sorry` while keeping the exact FQN and statement hash `8109209783625049642`). -/
theorem affine_dividedPower_specialization
    (F : MarkedDiagram N V p) (_hF : F.IsCechAlexander)
    {D : Type u} [CommRing D] [δ : DeltaRing p.val D] (P : Prism p.val D)
    (_bounded : P.IsBounded) (_crys : P.ideal = pIdeal D) (b : B →+* D)
    (_bj : Ideal.map b J = P.ideal)
    (_bφ : ∀ x, b (completedFrobenius p N x) = DeltaRing.frobenius p.val D (b x))
    (H : Ideal D) (γ : DividedPowers H) (hp : (p.val : D) ∈ H)
    (hbI : G.I ≤ H.comap (b.comp (toCompletedBase G p)))
    (_compat : ∀ (n : ℕ) (x : D), (n.factorial : D) * γ.dpow n (p.val * x) = (p.val * x) ^ n)
    [Algebra (DividedPowers.IntegersAtPrime p.val) D] :
    let u := Ideal.quotientMap H (b.comp (toCompletedBase G p)) hbI
    let g := Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R))
    let fibre := CategoryTheory.Limits.pullback.snd g (Spec.map (CommRingCat.ofHom u))
    let K := (pComp D).obj ((scalarExtension b).obj (affineComplex F.algebras))
    let ψ := (dividedPowerResidue_existsUnique p H γ hp).exists.choose
    let twisted : CommAlgCat.{u} (D ⧸ pIdeal D) := letI := (ψ.comp u).toAlgebra
      CommAlgCat.of _ ((D ⧸ pIdeal D) ⊗[A ⧸ G.I] R)
    ∃ E : RelativeCech p twisted, Nonempty (K ≅ affineComplex E.rings) ∧
      Nonempty ((ModuleCat.uliftFunctor.{u+1,u} D).mapDerivedCategory.obj (affineComplex E.rings) ≅
        crystallineSections p γ fibre hp) := by
  intro u g fibre K ψ twisted
  obtain ⟨⟨E⟩, hE⟩ := affine_prismatic_specialization (R := R) p F _hF P _bounded _crys b _bj _bφ
    H γ hp hbI
  obtain ⟨i⟩ := hE E
  have hc := P.isCrystalline_iff.mpr _crys
  let S : CrystallineTarget N p D :=
    { b := b
      regular := hc.isRegular_natCast
      complete := hc.isAdicComplete
      ideal := _bj.trans _crys
      frobenius := _bφ
      H := H
      powers := γ
      mem := hp
      le := hbI
      atPrime := inferInstance }
  obtain ⟨k⟩ := affine_envelope_specialization F _hF S
  obtain ⟨ε, hε⟩ := fibre_iso (R := R) u
  obtain ⟨m⟩ := ModelSite.model_comparison p.val γ
    (fibre_nilpotent p fibre hp) hp hε (S.presentation V) (S.presentation_surjective V)
  exact ⟨E, ⟨i⟩, ⟨(ModuleCat.uliftFunctor.{u+1,u} D).mapDerivedCategory.mapIso (i.symm ≪≫ k) ≪≫ m⟩⟩

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. Backwards-compatible alias for
`affine_dividedPower_specialization` (now proved outright under its primary name above). -/
theorem affine_dividedPower_specialization_outright
    (F : MarkedDiagram N V p) (_hF : F.IsCechAlexander)
    {D : Type u} [CommRing D] [δ : DeltaRing p.val D] (P : Prism p.val D)
    (_bounded : P.IsBounded) (_crys : P.ideal = pIdeal D) (b : B →+* D)
    (_bj : Ideal.map b J = P.ideal)
    (_bφ : ∀ x, b (completedFrobenius p N x) = DeltaRing.frobenius p.val D (b x))
    (H : Ideal D) (γ : DividedPowers H) (hp : (p.val : D) ∈ H)
    (hbI : G.I ≤ H.comap (b.comp (toCompletedBase G p)))
    (_compat : ∀ (n : ℕ) (x : D), (n.factorial : D) * γ.dpow n (p.val * x) = (p.val * x) ^ n)
    [Algebra (DividedPowers.IntegersAtPrime p.val) D] :
    let u := Ideal.quotientMap H (b.comp (toCompletedBase G p)) hbI
    let g := Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R))
    let fibre := CategoryTheory.Limits.pullback.snd g (Spec.map (CommRingCat.ofHom u))
    let K := (pComp D).obj ((scalarExtension b).obj (affineComplex F.algebras))
    let ψ := (dividedPowerResidue_existsUnique p H γ hp).exists.choose
    let twisted : CommAlgCat.{u} (D ⧸ pIdeal D) := letI := (ψ.comp u).toAlgebra
      CommAlgCat.of _ ((D ⧸ pIdeal D) ⊗[A ⧸ G.I] R)
    ∃ E : RelativeCech p twisted, Nonempty (K ≅ affineComplex E.rings) ∧
      Nonempty ((ModuleCat.uliftFunctor.{u+1,u} D).mapDerivedCategory.obj (affineComplex E.rings) ≅
        crystallineSections p γ fibre hp) :=
  affine_dividedPower_specialization (R := R) p F _hF P _bounded _crys b _bj _bφ H γ hp hbI _compat

end Masullo.ADIV.PrimeComparison
