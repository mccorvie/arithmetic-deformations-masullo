module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_Primitive
public import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.OfTilt
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Theta.Kernel
import TauCeti.RingTheory.Perfectoid.Pair
import TauCeti.RingTheory.Huber.ModuleTopology.FiniteAlgebra
import TauCeti.Topology.Algebra.Module.Finite
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.RingHom.Etale

/-!
# The Artin–Schreier untilt of a perfectoid Tate pair

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3; BMS §§5, 9. Let `(S, S⁺)` be a
perfectoid Tate pair in which `p` is topologically nilpotent, and let `a ∈ S♭` be any element, not
necessarily power-bounded. We construct an explicit `S`-algebra `Untilt P a`: it is the untilt of
`T♭ = S♭[X]/(X ^ p - X - a)` along the kernel of Fontaine's map `θ` of `S`. We prove that it is
perfectoid and finite étale over `S` with a basis of `p` elements, that its tilt is `T♭` as an
`S♭`-algebra, and that `X ^ p - X - a` splits in its tilt. Nothing is claimed over `S♭` itself.

Almost purity is not used. Its place is taken by the bound `exists_coefficients`.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier

open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology Polynomial

section Splitting

/-- Paper: Sch1 Theorem 9.3. In characteristic `p`, one solution of `X ^ p - X = b` splits the
polynomial `X ^ p - X - b` into linear factors. -/
theorem poly_splits {p : ℕ} [hp : Fact p.Prime] {D : Type*} [CommRing D] [CharP D p] {b y : D}
    (hy : y ^ p - y = b) : (poly p b).Splits := by
  let _ : Algebra (ZMod p) D := ZMod.algebra D p
  have h0 : (X ^ p - X : (ZMod p)[X]).Splits := by
    have h := FiniteField.splits_X_pow_card_sub_X (K := ZMod p) p
    rwa [ZMod.card, Algebra.algebraMap_self, Polynomial.map_id] at h
  have h1 := (h0.map (algebraMap (ZMod p) D)).comp_X_sub_C y
  have h2 : ((X ^ p - X : (ZMod p)[X]).map (algebraMap (ZMod p) D)).comp (X - C y) = poly p b := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, sub_comp, pow_comp, X_comp, sub_pow_char,
      ← C_pow, poly, ← hy, C_sub]
    ring
  rwa [h2] at h1

end Splitting

section CoverTopology

variable (p : ℕ) [hp : Fact p.Prime] {R : Type u} [CommRing R] (a : R)

/-- The uniform structure of the module topology of the Artin–Schreier algebra. -/
instance Cover.instUniformSpace [TopologicalSpace R] [IsTopologicalRing R] :
    UniformSpace (Cover p a) :=
  letI : TopologicalSpace (Cover p a) := moduleTopology R _
  haveI : IsTopologicalAddGroup (Cover p a) := IsModuleTopology.isTopologicalAddGroup R _
  IsTopologicalAddGroup.rightUniformSpace (Cover p a)

instance Cover.instIsModuleTopology [TopologicalSpace R] [IsTopologicalRing R] :
    IsModuleTopology R (Cover p a) := ⟨rfl⟩

instance Cover.instIsTopologicalRing [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalRing (Cover p a) := IsModuleTopology.isTopologicalRing R _

instance Cover.instIsUniformAddGroup [TopologicalSpace R] [IsTopologicalRing R] :
    IsUniformAddGroup (Cover p a) := isUniformAddGroup_of_addCommGroup

instance Cover.instIsTateRing [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R] :
    IsTateRing (Cover p a) := IsTateRing.of_isModuleTopology (A := R)

instance Cover.instT2Space [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    T2Space (Cover p a) := t2Space_moduleTopology_of_projective (A := R)

instance Cover.instCompleteSpace [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsTateRing R] [CompleteSpace R] : CompleteSpace (Cover p a) :=
  completeSpace_moduleTopology (A := R)

end CoverTopology

section Transport

/-- Transport of a basis and of étaleness along an isomorphism of base rings. -/
theorem basis_etale_comp {U S T : Type u} {ι : Type*} [CommRing U] [CommRing S] [CommRing T] (e : U ≃+* S)
    (φ : U →+* T) (v : ι → T)
    (h : letI := φ.toAlgebra
      (∃ E : Module.Basis ι U T, ∀ i, E i = v i) ∧ Algebra.Etale U T) :
    letI := (φ.comp e.symm.toRingHom).toAlgebra
    (∃ E : Module.Basis ι S T, ∀ i, E i = v i) ∧ Algebra.Etale S T := by
  let algUT := φ.toAlgebra
  let algST := (φ.comp e.symm.toRingHom).toAlgebra
  obtain ⟨⟨E, hE⟩, het⟩ := h
  refine ⟨⟨E.mapCoeffs e fun c x => ?_, fun i => (E.mapCoeffs_apply e _ i).trans (hE i)⟩, ?_⟩
  · rw [Algebra.smul_def, Algebra.smul_def]
    exact congrArg (φ · * x) (e.symm_apply_apply c)
  · have h1 : φ.Etale := RingHom.etale_algebraMap.mpr het
    have h2 : e.symm.toRingHom.Etale := .of_bijective e.symm.bijective
    have h3 : (φ.comp e.symm.toRingHom).Etale :=
      RingHom.Etale.stableUnderComposition e.symm.toRingHom φ h2 h1
    exact RingHom.etale_algebraMap.mp h3

end Transport

section Perfectoid

variable {p : ℕ} [hp : Fact p.Prime] {S : Type u} [CommRing S] [UniformSpace S]
  [IsUniformAddGroup S] [IsTopologicalRing S] [IsTateRing S] [CompleteSpace S] [T2Space S]
  [IsUniform S] [Fact (IsTopologicallyNilpotent (p : S))] [IsTateRing (uniformTilt p S)]
  [Nontrivial S] [IsPerfectoidTateRing p S] (P : Pair S) (a : uniformTilt p S)

/-- A primitive generator of the kernel of Fontaine's map `θ`. -/
def generator : WittVector p (P.tilt (p := p)).plus :=
  (P.exists_isPrimitive_ker_tiltTheta_eq_span (p := p)).choose

theorem generator_isPrimitive : (generator (p := p) P).IsPrimitive :=
  (P.exists_isPrimitive_ker_tiltTheta_eq_span (p := p)).choose_spec.1

theorem ker_tiltTheta_eq : RingHom.ker (P.tiltTheta p) = Ideal.span {generator (p := p) P} :=
  (P.exists_isPrimitive_ker_tiltTheta_eq_span (p := p)).choose_spec.2

/-- The image of the generator of `ker θ` in the Witt vectors of the plus ring of the cover. -/
@[expose] def coverGenerator :
    WittVector p ((P.tilt (p := p)).finiteAlgebra (Cover p a)).plus :=
  WittVector.map (plusMap (P.tilt (p := p)) (Cover p a)) (generator P)

instance instFactCoverGenerator : Fact (coverGenerator P a).IsPrimitive :=
  ⟨primitive_map (generator_isPrimitive P)⟩

/-- The ideal along which we untilt is generated by the kernel of `θ`; it does not depend on the
chosen generator. -/
theorem span_coverGenerator : Ideal.span {coverGenerator P a} =
    (RingHom.ker (P.tiltTheta p)).map (WittVector.map (plusMap (P.tilt (p := p)) (Cover p a))) := by
  rw [ker_tiltTheta_eq, Ideal.map_span, Set.image_singleton]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **The Artin–Schreier
untilt.** For any `a ∈ S♭` this is the characteristic-zero ring `T`: the untilt, along the kernel
of `θ` for `S`, of `T♭ = S♭[X]/(X ^ p - X - a)`. -/
@[expose] def Untilt : Type u :=
  untilt p ((P.tilt (p := p)).finiteAlgebra (Cover p a)) (Ideal.span {coverGenerator P a})

namespace Untilt

instance instCommRing : CommRing (Untilt P a) := inferInstanceAs (CommRing (untilt p _ _))

instance instUniformSpace : UniformSpace (Untilt P a) :=
  inferInstanceAs (UniformSpace (untilt p _ _))

instance instIsUniformAddGroup : IsUniformAddGroup (Untilt P a) :=
  inferInstanceAs (IsUniformAddGroup (untilt p _ _))

instance instIsTopologicalRing : IsTopologicalRing (Untilt P a) :=
  inferInstanceAs (IsTopologicalRing (untilt p _ _))

instance instIsTateRing : IsTateRing (Untilt P a) :=
  untilt.instIsTateRing p _ _

instance instCompleteSpace : CompleteSpace (Untilt P a) :=
  inferInstanceAs (CompleteSpace (untilt p _ (Ideal.span {coverGenerator P a})))

instance instT2Space : T2Space (Untilt P a) :=
  inferInstanceAs (T2Space (untilt p _ (Ideal.span {coverGenerator P a})))

instance instIsUniform : IsUniform (Untilt P a) :=
  inferInstanceAs (IsUniform (untilt p _ (Ideal.span {coverGenerator P a})))

instance instFactNilpotent : Fact (IsTopologicallyNilpotent (p : Untilt P a)) :=
  inferInstanceAs (Fact (IsTopologicallyNilpotent
    (p : untilt p _ (Ideal.span {coverGenerator P a}))))

instance instIsTateRingTilt : IsTateRing (uniformTilt p (Untilt P a)) :=
  untilt.instIsTateRingUniformTilt (ξ := coverGenerator P a)

/-- Paper: Sch1 Theorem 9.3. The Artin–Schreier untilt is a perfectoid Tate ring. -/
instance instIsPerfectoidTateRing : IsPerfectoidTateRing p (Untilt P a) :=
  untilt.isPerfectoidTateRing (ξ := coverGenerator P a) Fact.out

theorem le_comap : RingHom.ker (P.tiltTheta p) ≤ (Ideal.span {coverGenerator P a}).comap
    (WittVector.map ((algebraMap (uniformTilt p S) (Cover p a)).restrict (P.tilt (p := p)).plus
      ((P.tilt (p := p)).finiteAlgebra (Cover p a)).plus (algebraMap_mem_plus _ _))) := by
  rw [ker_tiltTheta_eq]
  exact span_le_comap (P.tilt (p := p)) (Cover p a) (generator P)

theorem frobenius_plus (x : P.plus) : ∃ y, (p : P.plus) ∣ x - y ^ p := by
  obtain ⟨y, hy⟩ := frobenius_surjective_plus (p := p) P (Ideal.Quotient.mk _ x)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨y, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  rw [map_pow]
  exact hy.symm

/-- The structure map `S → T`: identify `S` with the untilt of its tilt and apply functoriality to
`S♭ → S♭[X]/(X ^ p - X - a)`. -/
def structureMap : S →+* Untilt P a :=
  (untilt.map (algebraMap (uniformTilt p S) (Cover p a)) (algebraMap_mem_plus _ _)
    (le_comap P a)).comp (P.untiltTiltEquiv (p := p) (frobenius_plus P)).symm.toRingHom

instance instAlgebra : Algebra S (Untilt P a) := (structureMap P a).toAlgebra

theorem continuous_algebraMap_untilt : Continuous (algebraMap S (Untilt P a)) :=
  (untilt.continuous_map _ (continuous_algebraMap _ _) (algebraMap_mem_plus _ _)
    (le_comap P a)).comp
    ((P.untiltTiltEquiv (p := p) (frobenius_plus P)).toEquiv.continuous_symm_iff.mpr
      (P.isHomeomorph_untiltTiltEquiv (p := p) (frobenius_plus P)).isOpenMap)

/-- The structure map on sharps. -/
theorem algebraMap_coeff_zero (x : uniformTilt p S) :
    algebraMap S (Untilt P a) (uniformTilt.coeff p S 0 x) =
      untilt.sharp p ((P.tilt (p := p)).finiteAlgebra (Cover p a))
        (Ideal.span {coverGenerator P a}) (algebraMap _ _ x) := by
  change untilt.map _ _ _ ((P.untiltTiltEquiv (p := p) (frobenius_plus P)).symm _) = _
  rw [P.untiltTiltEquiv_symm_coeff_zero, untilt.map_sharp]

/-- The structure map on values of `θ`. -/
theorem algebraMap_tiltTheta (w : WittVector p (P.tilt (p := p)).plus) :
    algebraMap S (Untilt P a) (P.tiltTheta p w) =
      algebraMap (WittVector p ((P.tilt (p := p)).finiteAlgebra (Cover p a)).plus ⧸
          Ideal.span {coverGenerator P a})
        (untilt p ((P.tilt (p := p)).finiteAlgebra (Cover p a))
          (Ideal.span {coverGenerator P a}))
        (Ideal.Quotient.mk _ (WittVector.map (plusMap (P.tilt (p := p)) (Cover p a)) w)) := by
  change untilt.map _ _ _ ((P.untiltTiltEquiv (p := p) (frobenius_plus P)).symm _) = _
  rw [P.untiltTiltEquiv_symm_tiltTheta, untilt.algebraMap_apply, untilt.map_algebraMap]
  rfl

/-- Paper: Sch1 Theorem 9.3. **The tilt of `T` is the Artin–Schreier extension** of `S♭`. -/
def tiltRingEquiv : uniformTilt p (Untilt P a) ≃+* Cover p a :=
  untilt.tiltEquiv (p := p) (P := (P.tilt (p := p)).finiteAlgebra (Cover p a))
    (ξ := coverGenerator P a)

/-- The identification of the tilt is a homeomorphism. -/
theorem isHomeomorph_tiltRingEquiv : IsHomeomorph (tiltRingEquiv P a) :=
  untilt.isHomeomorph_tiltEquiv (ξ := coverGenerator P a)

theorem coeff_zero_eq_sharp (y : uniformTilt p (Untilt P a)) :
    uniformTilt.coeff p (Untilt P a) 0 y =
      untilt.sharp p ((P.tilt (p := p)).finiteAlgebra (Cover p a))
        (Ideal.span {coverGenerator P a}) (tiltRingEquiv P a y) :=
  (untilt.sharp_tiltEquiv (ξ := coverGenerator P a) y).symm

/-- The tilt of the structure map `S → T`. -/
def tiltMap : uniformTilt p S →+* uniformTilt p (Untilt P a) :=
  uniformTilt.map (algebraMap S (Untilt P a)) (continuous_algebraMap_untilt P a)

@[simp]
theorem coeff_tiltMap (x : uniformTilt p S) (n : ℕ) :
    uniformTilt.coeff p (Untilt P a) n (tiltMap P a x) =
      algebraMap S (Untilt P a) (uniformTilt.coeff p S n x) :=
  uniformTilt.coeff_map ..

/-- Paper: Sch1 Theorem 9.3. The identification of the tilt of `T` with `S♭[X]/(X ^ p - X - a)` is
one of `S♭`-algebras. -/
theorem tiltRingEquiv_tiltMap (x : uniformTilt p S) :
    tiltRingEquiv P a (tiltMap P a x) = algebraMap _ (Cover p a) x := by
  rw [← RingEquiv.eq_symm_apply]
  refine uniformTilt.ext fun n => ?_
  have h1 : uniformTilt.coeff p S n x =
      uniformTilt.coeff p S 0 ((iterateFrobeniusEquiv (uniformTilt p S) p n).symm x) := by
    conv_lhs => rw [← (iterateFrobeniusEquiv (uniformTilt p S) p n).apply_symm_apply x]
    have h := uniformTilt.coeff_pow_p_pow
      ((iterateFrobeniusEquiv (uniformTilt p S) p n).symm x) 0 n
    rwa [zero_add, ← map_pow, ← iterateFrobeniusEquiv_def (uniformTilt p S) p n] at h
  rw [coeff_tiltMap, h1, algebraMap_coeff_zero, RingHom.map_iterateFrobeniusEquiv_symm]
  exact (untilt.coeff_tiltEquiv_symm (ξ := coverGenerator P a) _ n).symm

/-- The solution of `X ^ p - X = a` in the tilt of `T`. -/
def root : uniformTilt p (Untilt P a) := (tiltRingEquiv P a).symm (Cover.root p a)

@[simp]
theorem tiltRingEquiv_root : tiltRingEquiv P a (root P a) = Cover.root p a :=
  (tiltRingEquiv P a).apply_symm_apply _

/-- Paper: Sch1 Theorem 9.3. **The equation `X ^ p - X = a` is solved in the tilt of `T`**. -/
theorem root_equation : root P a ^ p - root P a = tiltMap P a a := by
  apply (tiltRingEquiv P a).injective
  rw [tiltRingEquiv_tiltMap, map_sub, map_pow, root, RingEquiv.apply_symm_apply,
    Cover.root_equation]

instance instNontrivial : Nontrivial (Untilt P a) := by
  refine not_subsingleton_iff_nontrivial.mp fun h => ?_
  exact not_subsingleton (Cover p a) (tiltRingEquiv P a).symm.toEquiv.subsingleton

/-- Paper: Sch1 Theorem 9.3. **The polynomial `X ^ p - X - a` splits in the tilt of `T`**. -/
theorem splits : ((poly p a).map (tiltMap P a)).Splits := by
  have h : (poly p a).map (tiltMap P a) = poly p (tiltMap P a a) := by
    rw [poly, poly, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  rw [h]
  exact poly_splits (root_equation P a)

private theorem basis_etale_of_eq {R D : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [CharP R p] [PerfectRing R p] {P : Pair R} [CommRing D] [Algebra R D]
    [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D]
    [T2Space D] [CharP D p] [PerfectRing D p] [Module.Finite R D] [IsModuleTopology R D]
    {ξ : WittVector p P.plus} {b : R} {y : D} {δ : P.plus} (e : Module.Basis (Fin p) R D)
    [Nontrivial R] {J : Ideal (WittVector p P.plus)} (hJ : J = Ideal.span {ξ})
    (hle : J ≤ (Ideal.span {WittVector.map (plusMap P D) ξ}).comap
      (WittVector.map ((algebraMap R D).restrict P.plus (P.finiteAlgebra D).plus
        (algebraMap_mem_plus P D))))
    (hξ : ξ.IsPrimitive) (he : ∀ i, e i = y ^ (i : ℕ))
    (hy : y ^ p - y = algebraMap R D b) (hδ : IsPseudoUniformizer (δ : R))
    (hδξ : δ ^ (p + p) ∣ ξ.coeff 0) (hb : (δ : R) * b ∈ P.plus) :
    letI := (untilt.map (algebraMap R D) (algebraMap_mem_plus P D) hle).toAlgebra
    (∃ E : Module.Basis (Fin p) (untilt p P J)
        (untilt p (P.finiteAlgebra D) (Ideal.span {WittVector.map (plusMap P D) ξ})),
      ∀ i, E i = untilt.sharp p (P.finiteAlgebra D) _ (algebraMap R D δ * y) ^ (i : ℕ)) ∧
      Algebra.Etale (untilt p P J)
        (untilt p (P.finiteAlgebra D) (Ideal.span {WittVector.map (plusMap P D) ξ})) := by
  subst hJ
  exact untilt_basis_etale e hξ he hy hδ hδξ hb

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. An explicit basis of `T` over
`S`, together with étaleness. For a pseudouniformizer `δ` of `S♭` and some `s ∈ S♭` the powers of
the sharp of `δ (x - s)` are a basis, where `x` is the root of `X ^ p - X = a` in the tilt of `T`.
The element `a ∈ S♭` is arbitrary. -/
theorem exists_basis_etale_untilt : (∃ (δ s : uniformTilt p S)
      (E : Module.Basis (Fin p) S (Untilt P a)), IsPseudoUniformizer δ ∧ δ ∈ (P.tilt (p := p)).plus ∧
      ∀ i, E i = uniformTilt.coeff p (Untilt P a) 0
        (tiltMap P a δ * (root P a - tiltMap P a s)) ^ (i : ℕ)) ∧
    Algebra.Etale S (Untilt P a) := by
  obtain ⟨k, δ, hδ, hδξ, hb⟩ := exists_small_pole (generator_isPrimitive (p := p) P) a
  obtain ⟨y, e, hy, he, s, hs⟩ := Cover.exists_root_basis p a k
  have h := basis_etale_comp (P.untiltTiltEquiv (p := p) (frobenius_plus P)) _ _
    (basis_etale_of_eq e (ker_tiltTheta_eq P) (le_comap P a) (generator_isPrimitive P) he hy hδ
      hδξ hb)
  refine ⟨?_, h.2⟩
  obtain ⟨E, hE⟩ := h.1
  refine ⟨δ, s, E, hδ, δ.property, fun i => (hE i).trans ?_⟩
  have h1 : tiltRingEquiv P a (tiltMap P a δ * (root P a - tiltMap P a s)) =
      algebraMap _ _ (δ : uniformTilt p S) * y := by
    rw [map_mul, map_sub, tiltRingEquiv_tiltMap, tiltRingEquiv_tiltMap, root,
      RingEquiv.apply_symm_apply, hs]
  rw [coeff_zero_eq_sharp, h1]
  rfl

/-- Paper: Sch1 Theorem 9.3. The Artin–Schreier untilt is étale over `S`. -/
instance instEtale : Algebra.Etale S (Untilt P a) := (exists_basis_etale_untilt P a).2

/-- Paper: Sch1 Theorem 9.3. The Artin–Schreier untilt is a free `S`-module. -/
instance instFree : Module.Free S (Untilt P a) :=
  have ⟨_, _, E, _⟩ := (exists_basis_etale_untilt P a).1
  .of_basis E

/-- Paper: Sch1 Theorem 9.3. The Artin–Schreier untilt is a finite `S`-module. -/
instance instFinite : Module.Finite S (Untilt P a) :=
  have ⟨_, _, E, _⟩ := (exists_basis_etale_untilt P a).1
  .of_basis E

/-- Paper: Sch1 Theorem 9.3. The Artin–Schreier untilt has rank `p` over `S`. -/
theorem finrank_eq : Module.finrank S (Untilt P a) = p := by
  obtain ⟨_, _, E, _⟩ := (exists_basis_etale_untilt P a).1
  rw [Module.finrank_eq_card_basis E, Fintype.card_fin]

end Untilt

end Perfectoid

end Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier
