module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ContinuityLocal
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportGeneric
public import StacksFrontier.AlgebraicGeometry.Variety.CompleteLocal.StrictlyHenselian
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ContinuityHenselian_Imports

/-!
# Étale cohomology of strictly henselian local rings

Paper: Complete Theorem I.3.5.3.2, p. 103. A faithfully flat étale algebra over a strictly
henselian local ring has a section. Hence the integral étale cochains have no cohomology in
positive degrees, and every ring map between strictly henselian local rings induces a
quasi-isomorphism on étale cochains.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry IsLocalRing
open Masullo.ADIV.Interpolation.NearbyCycles.Descent TorsionTotal Generic
universe u

section Retraction

private theorem residue_closed (R : Type u) [CommRing R] [StrictlyHenselianLocalRing R] :
    IsSepClosed (maximalIdeal R).ResidueField := by
  let e : ResidueField R ≃+* (maximalIdeal R).ResidueField :=
    RingEquiv.ofBijective (algebraMap (R ⧸ maximalIdeal R) (maximalIdeal R).ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField (maximalIdeal R))
  exact IsSepClosed.of_ringEquiv e.symm

private theorem algebra_retraction (R S : Type u) [CommRing R] [StrictlyHenselianLocalRing R]
    [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S] :
    Nonempty (S →ₐ[R] R) := by
  obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := S)
    (closedPoint R)
  have hq' : q.asIdeal.comap (algebraMap R S) = maximalIdeal R :=
    congrArg PrimeSpectrum.asIdeal hq
  have : q.asIdeal.LiesOver (maximalIdeal R) := ⟨hq'.symm⟩
  have := residue_closed R
  let := Localization.AtPrime.algebraOfLiesOver (maximalIdeal R) q.asIdeal
  have e : Ideal.ResidueField.map (maximalIdeal R) q.asIdeal (algebraMap R S) hq'.symm =
      algebraMap (maximalIdeal R).ResidueField q.asIdeal.ResidueField :=
    Ideal.ResidueField.ringHom_ext <| RingHom.ext fun r ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.ResidueField.map_algebraMap,
        ← IsScalarTower.algebraMap_apply R (maximalIdeal R).ResidueField q.asIdeal.ResidueField,
        IsScalarTower.algebraMap_apply R S q.asIdeal.ResidueField]
  obtain ⟨σ, -⟩ := henselian_etale_retraction R S q.asIdeal hq'
    (e ▸ IsSepClosed.algebraMap_bijective _ _)
  exact ⟨σ⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A faithfully flat étale map out of a strictly
henselian local ring has a retraction. -/
public theorem strictlyHenselian_retraction {R S : CommRingCat.{u}}
    (hR : StrictlyHenselianLocalRing R) (f : R ⟶ S) (h₁ : f.hom.Etale)
    (h₂ : f.hom.FaithfullyFlat) : ∃ σ : S ⟶ R, f ≫ σ = 𝟙 R := by
  algebraize [f.hom]
  obtain ⟨σ⟩ := algebra_retraction R S
  exact ⟨CommRingCat.ofHom σ.toRingHom, CommRingCat.hom_ext (RingHom.ext fun x ↦ σ.commutes x)⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Integral étale cohomology of a strictly
henselian local ring vanishes in positive degrees. -/
public theorem strictlyHenselian_zero {R : CommRingCat.{u}} (hR : StrictlyHenselianLocalRing R)
    (n : ℕ) (hn : 0 < n) (x : (RigidValue.integral.obj R).homology n) : x = 0 := by
  obtain ⟨S, f, h₁, h₂, h⟩ := integral_locally_zero n hn R x
  obtain ⟨σ, hσ⟩ := strictlyHenselian_retraction hR f h₁ h₂
  have e : homologyMap (RigidValue.integral.map f) n ≫ homologyMap (RigidValue.integral.map σ) n =
      𝟙 _ := by
    rw [← homologyMap_comp, ← Functor.map_comp, hσ, CategoryTheory.Functor.map_id, homologyMap_id]
  calc
    x = homologyMap (RigidValue.integral.map σ) n (homologyMap (RigidValue.integral.map f) n x) :=
      (ConcreteCategory.congr_hom e x).symm
    _ = 0 := by rw [h, map_zero]

end Retraction

section Functions
variable (L : Type (u+1)) [AddCommGroup L]

private def functionAt {R : CommRingCat.{u}} (x : (Sharp.functions L).obj R) :
    LocallyConstant (PrimeSpectrum R) L := x

private theorem function_const {R : CommRingCat.{u}} [IsLocalRing R]
    (x : (Sharp.functions L).obj R) (q : PrimeSpectrum R) :
    functionAt L x q = functionAt L x (closedPoint R) :=
  (specializes_closedPoint q).mem_open
    ((functionAt L x).isLocallyConstant.isOpen_fiber (functionAt L x (closedPoint R))) rfl

private theorem function_iso {R S : CommRingCat.{u}} [IsLocalRing R] [IsLocalRing S]
    (f : R ⟶ S) : IsIso ((Sharp.functions L).map f) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y h
    refine LocallyConstant.ext (X := PrimeSpectrum R) (Y := L) fun q ↦ ?_
    have h' : functionAt L x (PrimeSpectrum.comap f.hom (closedPoint S)) =
        functionAt L y (PrimeSpectrum.comap f.hom (closedPoint S)) :=
      congrArg (fun z ↦ functionAt L z (closedPoint S)) h
    rw [function_const, function_const L y] at h'
    exact (function_const L x q).trans (h'.trans (function_const L y q).symm)
  · intro y
    refine ⟨(LocallyConstant.const (PrimeSpectrum R) (functionAt L y (closedPoint S)) : _), ?_⟩
    exact LocallyConstant.ext (X := PrimeSpectrum S) (Y := L) fun q ↦ (function_const L y q).symm

end Functions

section Quasi

private theorem across {A B C D : AddCommGrpCat.{u}} {f : A ⟶ B} {g : C ⟶ D}
    (i : A ≅ C) (j : B ≅ D) (w : f ≫ j.hom = i.hom ≫ g) (h : IsIso g) : IsIso f :=
  IsIso.of_isIso_fac_right w

private theorem integral_zero_iso {R S : CommRingCat.{u}} (f : R ⟶ S)
    (h : IsIso ((Sharp.functions (ULift.{u+1} (ZMod 0))).map f)) :
    IsIso (homologyMap (RigidValue.integral.map f) 0) := by
  let e := Sharp.zero _ integers
  have w : homologyMap (RigidValue.integral.map f) 0 ≫ e.hom.app S =
      e.hom.app R ≫ (Sharp.functions (ULift.{u+1} (ZMod 0))).map f := e.hom.naturality f
  exact across (e.app R) (e.app S) w h

private theorem part_quasi {K L : CochainComplex AddCommGrpCat.{u} ℕ} (m : ℕ) (f : K ⟶ L)
    (hk : Divisible m K) (hl : Divisible m L) (hf : QuasiIso f) :
    QuasiIso ((part m _).map f) := by
  let g : sequence m K ⟶ sequence m L :=
    { τ₁ := (part m _).map f
      τ₂ := f
      τ₃ := f
      comm₁₂ := (inclusion m _).naturality f
      comm₂₃ := by
        change f ≫ (m • 𝟙 L) = (m • 𝟙 K) ≫ f
        rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id] }
  let O := HomologicalComplex.opFunctor AddCommGrpCat.{u} (.up ℕ)
  apply (quasiIso_opFunctor_map_iff _).mp
  exact HomologySequence.quasiIso_τ₃ (O.mapShortComplex.map (ShortComplex.opMap g))
    (((sequence_exact m L hl).op).map_of_exact O) (((sequence_exact m K hk).op).map_of_exact O)
    ((quasiIso_opFunctor_map_iff _).mpr hf) ((quasiIso_opFunctor_map_iff _).mpr hf)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every ring map between strictly henselian local
rings induces a quasi-isomorphism on integral étale cochains. -/
public theorem strictlyHenselian_integral {R S : CommRingCat.{u}}
    (hR : StrictlyHenselianLocalRing R) (hS : StrictlyHenselianLocalRing S) (f : R ⟶ S) :
    QuasiIso (RigidValue.integral.map f) := by
  refine (quasiIso_iff _).mpr fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact integral_zero_iso f (function_iso _ f)
  · refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun x y _ ↦ ?_, fun y ↦ ⟨0, ?_⟩⟩
    · rw [strictlyHenselian_zero hR n hn x, strictlyHenselian_zero hR n hn y]
    · rw [map_zero, strictlyHenselian_zero hS n hn y]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every ring map between strictly henselian local
rings induces a quasi-isomorphism on torsion étale cochains. -/
public theorem strictlyHenselian_quasi {R S : CommRingCat.{u}}
    (hR : StrictlyHenselianLocalRing R) (hS : StrictlyHenselianLocalRing S) (f : R ⟶ S)
    (m : ℕ) [NeZero m] : QuasiIso ((ArcSupport.etale.{u} m).map f) :=
  part_quasi m (RigidValue.integral.map f) (RigidValue.divisible m R) (RigidValue.divisible m S)
    (strictlyHenselian_integral hR hS f)

end Quasi
end Masullo.Complete.BettiLattices.FormalGluing.Support
