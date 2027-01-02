module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_TorsorDescent_Realize
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Affine

/-!
# Descent of étale torsors along a tower of rings

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `A₀ → A₁ → ⋯ → A` be a tower
of rings with a cocone such that `H¹(Spec A, ℤ/r)` is the colimit of the groups `H¹(Spec Aₘ, ℤ/r)`
along the restriction maps. Then every `ℤ/r`-torsor over `Spec A` is the pullback of the étale
torsor of a finite étale torsor algebra `B₀` over some `Aₘ` (`exists_level_torsor`), and every
finite étale `ℤ/r`-torsor algebra `B` over `A` is equivariantly isomorphic to `A ⊗ B₀`
(`exists_level_algebra`). The ring `A` need not be the colimit of the rings `Aₘ`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.Cohomology.Torsors
open scoped TensorProduct
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

section Classes
variable {r : ℕ} [NeZero r] {A A' : CommRingCat.{0}}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The restriction map of
`affineEtale` in degree one is the pullback of torsors. -/
theorem affineEtale_class (f : A ⟶ A') (T : EtaleTorsor (Spec A) (coefficients (ZMod r)))
    (T' : EtaleTorsor (Spec A') (coefficients (ZMod r))) (α : Pullback (Spec.map f) T T') :
    (affineEtale r 1).map f (torsorIsoClassesEquivH1.{2} _ (isoClass T)) =
      torsorIsoClassesEquivH1.{2} _ (isoClass T') :=
  α.class_comparison

theorem isIsomorphic_of_class_eq {X : Scheme.{0}} {M : AddCommGrpCat.{1}} {T T' : EtaleTorsor X M}
    (h : torsorIsoClassesEquivH1.{2} _ (isoClass T) = torsorIsoClassesEquivH1.{2} _ (isoClass T')) :
    AbelianTorsor.IsIsomorphic T T' :=
  Quotient.exact ((torsorIsoClassesEquivH1.{2} _).injective h)

theorem exists_isoClass {X : Scheme.{0}} {M : AddCommGrpCat.{1}} (y) :
    ∃ T : EtaleTorsor X M, torsorIsoClassesEquivH1.{2} _ (isoClass T) = y := by
  obtain ⟨t, rfl⟩ := (torsorIsoClassesEquivH1.{2} _).surjective y
  obtain ⟨T, rfl⟩ := Quotient.exists_rep t
  exact ⟨T, rfl⟩

theorem class_eq_of_isIsomorphic {X : Scheme.{0}} {M : AddCommGrpCat.{1}} {T T' : EtaleTorsor X M}
    (h : AbelianTorsor.IsIsomorphic T T') :
    torsorIsoClassesEquivH1.{2} _ (isoClass T) = torsorIsoClassesEquivH1.{2} _ (isoClass T') :=
  congrArg _ (Quotient.sound h)

end Classes

section BaseChange
variable {G : Type} [AddCommGroup G] [Finite G] {A A' : CommRingCat.{0}}
attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

/-- The base change of a finite étale torsor algebra along a homomorphism of rings. -/
@[expose] def TorsorAlgebra.baseChange (B : TorsorAlgebra G A) (f : A ⟶ A') :
    TorsorAlgebra G A' :=
  letI := f.hom.toAlgebra
  { carrier := A' ⊗[A] B.carrier }

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The étale torsor of the base
change of an algebra is the pullback of the étale torsor of the algebra. -/
@[expose] def TorsorAlgebra.pullback (B : TorsorAlgebra G A) (f : A ⟶ A') :
    Pullback (Spec.map f) B.etaleTorsor (B.baseChange f).etaleTorsor :=
  letI := f.hom.toAlgebra
  sectionPullback G A A' B.carrier

/-- An isomorphism of finite étale torsor algebras: an isomorphism of algebras which is compatible
with the actions. -/
structure TorsorAlgebra.Iso (B C : TorsorAlgebra G A) where
  /-- The isomorphism of algebras. -/
  equiv : B.carrier ≃ₐ[A] C.carrier
  map_smul (g : Multiplicative G) (x : B.carrier) : equiv (g • x) = g • equiv x

/-- An isomorphism from a base change, as an isomorphism from the tensor product. The group acts on
the second factor of the tensor product. -/
theorem TorsorAlgebra.exists_tensor_equiv {B₀ : TorsorAlgebra G A} {f : A ⟶ A'}
    {B : TorsorAlgebra G A'} (e : (B₀.baseChange f).Iso B) :
    letI := f.hom.toAlgebra
    ∃ e : A' ⊗[A] B₀.carrier ≃ₐ[A'] B.carrier,
      ∀ (g : Multiplicative G) (x : A') (b : B₀.carrier), e (x ⊗ₜ (g • b)) = g • e (x ⊗ₜ b) :=
  letI := f.hom.toAlgebra
  ⟨e.equiv, fun g x b ↦ (congrArg e.equiv
    (Algebra.TensorProduct.rightMulSemiringAction_smul_tmul g x b).symm).trans
      (e.map_smul g (x ⊗ₜ[A] b : A' ⊗[A] B₀.carrier))⟩

theorem TorsorAlgebra.nonempty_iso {B C : TorsorAlgebra G A}
    (h : AbelianTorsor.IsIsomorphic C.etaleTorsor B.etaleTorsor) : Nonempty (B.Iso C) := by
  obtain ⟨e, he⟩ := exists_algEquiv (A := A) (B := C.carrier) (C := B.carrier) h
  exact ⟨⟨e, he⟩⟩

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **The trivializing cover.**
The étale torsor of `B` has a section over `Spec B`, which is finite, étale and surjective over
`Spec A`. -/
theorem TorsorAlgebra.exists_trivialization (B : TorsorAlgebra G A) :
    IsFinite (specEtale A B.carrier).hom ∧ Surjective (specEtale A B.carrier).hom ∧
      Nonempty (B.etaleTorsor.val.presheaf.obj (op (specEtale A B.carrier))) := by
  have h := B.torsor
  have := h.finite
  have := h.faithfullyFlat
  refine ⟨?_, ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B.carrier)⟩,
    ⟨ULift.up (𝟙 _)⟩⟩
  exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

end BaseChange

section Tower
variable {r : ℕ} [NeZero r] {F : ℕ ⥤ CommRingCat.{0}} (c : Cocone F)

private theorem exists_level (hc : IsColimit ((affineEtale r 1).mapCocone c))
    (x : (affineEtale r 1).obj c.pt) : ∃ (m : ℕ) (y : (affineEtale r 1).obj (F.obj m)),
      (affineEtale r 1).map (c.ι.app m) y = x :=
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{2}) :=
    preservesFilteredColimitsOfSize_shrink.{0, 2, 0, 2} _
  Concrete.isColimit_exists_rep _ hc x

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **Descent of torsors.** If the
first étale cohomology of `Spec A` is the colimit of that of the levels `Spec Aₘ`, every torsor over
`Spec A` is the pullback of the étale torsor of a finite étale torsor algebra over some `Aₘ`. -/
theorem exists_level_torsor (hc : IsColimit ((affineEtale r 1).mapCocone c))
    (T : EtaleTorsor (Spec c.pt) (coefficients (ZMod r))) :
    ∃ (m : ℕ) (B₀ : TorsorAlgebra (ZMod r) (F.obj m)),
      Nonempty (Pullback (Spec.map (c.ι.app m)) B₀.etaleTorsor T) ∧
      AbelianTorsor.IsIsomorphic (B₀.baseChange (c.ι.app m)).etaleTorsor T := by
  obtain ⟨m, y, hy⟩ := exists_level c hc (torsorIsoClassesEquivH1.{2} _ (isoClass T))
  obtain ⟨T₀, rfl⟩ := exists_isoClass y
  obtain ⟨B₀, hB⟩ := exists_torsorAlgebra (A := F.obj m) T₀
  have h : AbelianTorsor.IsIsomorphic (B₀.baseChange (c.ι.app m)).etaleTorsor T :=
    isIsomorphic_of_class_eq ((affineEtale_class _ _ _ (B₀.pullback (c.ι.app m))).symm.trans
      ((congrArg _ (class_eq_of_isIsomorphic hB)).trans hy))
  obtain ⟨φ, -⟩ := id h
  exact ⟨m, B₀, ⟨(B₀.pullback (c.ι.app m)).trans φ⟩, h⟩

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **Descent of torsor
algebras.** If the first étale cohomology of `Spec A` is the colimit of that of the levels `Spec
Aₘ`, every finite étale torsor algebra `B` over `A` is equivariantly isomorphic to the base change
`A ⊗ B₀` of a finite étale torsor algebra over some `Aₘ`. -/
theorem exists_level_algebra (hc : IsColimit ((affineEtale r 1).mapCocone c))
    (B : TorsorAlgebra (ZMod r) c.pt) :
    ∃ (m : ℕ) (B₀ : TorsorAlgebra (ZMod r) (F.obj m)),
      Nonempty ((B₀.baseChange (c.ι.app m)).Iso B) := by
  obtain ⟨m, B₀, -, h⟩ := exists_level_torsor c hc B.etaleTorsor
  exact ⟨m, B₀, TorsorAlgebra.nonempty_iso ((torsorSetoid _).symm h)⟩

end Tower

end Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
