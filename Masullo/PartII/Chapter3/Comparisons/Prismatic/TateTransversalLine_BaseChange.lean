module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTransversalLine
public import TauCeti.RingTheory.Prismatic.Hom

/-!
# Scalar extension of the transversal Breuil–Kisin line

The map on the inverse limits is induced on every conormal by the prism morphism.
The source orientation transports along the morphism by rigidity, so a lift of the
oriented class maps to a basis of the target twist.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateTransversalLine

open TauCeti TauCeti.Prismatic.BKTwist Ideal DeltaRing
open scoped TensorProduct

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

section Conormal

/-- Semilinear map of conormals induced by the ring homomorphism. -/
def conormalMap (f : A →+* B) {I : Ideal A} {J : Ideal B} (h : I ≤ J.comap f) :
    I.Cotangent →ₛₗ[f] J.Cotangent where
  toFun := Ideal.mapCotangent I J f.toIntAlgHom h
  map_add' := map_add _
  map_smul' a x := by
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
    erw [← map_smul, mapCotangent_toCotangent, mapCotangent_toCotangent, ← map_smul]
    apply congrArg J.toCotangent
    apply Subtype.ext
    exact map_mul f a (x : A)

theorem conormalMap_class (f : A →+* B) {I : Ideal A} {J : Ideal B} (h : I ≤ J.comap f)
    (x : I) : conormalMap f h (I.toCotangent x) = J.toCotangent ⟨f x, h x.property⟩ := by
  exact mapCotangent_toCotangent I J f.toIntAlgHom h x

private theorem conormalMap_transport (f : A →+* B) {I K : Ideal A} {J L : Ideal B}
    (h : I ≤ J.comap f) (k : K ≤ L.comap f) (hi : I = K) (hj : J = L)
    (x : I.Cotangent) :
    Cotangent.equivOfEq J L hj (conormalMap f h x) =
      conormalMap f k (Cotangent.equivOfEq I K hi x) := by
  subst K L
  obtain ⟨y, rfl⟩ := I.toCotangent_surjective x
  rw [conormalMap_class, Cotangent.equivOfEq_toCotangent, Cotangent.equivOfEq_toCotangent,
    conormalMap_class]
  rfl

private theorem inclusion_class {I K : Ideal A} (h : I ≤ K) (x : I) :
    mapCotangent I K (AlgHom.id A A) h (I.toCotangent x) =
      K.toCotangent ⟨x, h x.property⟩ :=
  mapCotangent_toCotangent I K (AlgHom.id A A) h x

end Conormal

variable {p : ℕ} [Fact p.Prime] [DeltaRing p A] [DeltaRing p B] [DeltaRing p C]
  {P : Prism p A} {Q : Prism p B} {R : Prism p C} (f : P.Hom Q)

/-- Prism morphisms carry every Frobenius product ideal into the corresponding ideal. -/
theorem stage_le_comap (r : ℕ) :
    Ir (frobenius p A) P.ideal r ≤ (Ir (frobenius p B) Q.ideal r).comap f.toRingHom := by
  rw [← map_le_iff_le_comap, ← Ir_map _ _ f.comp_frobenius, f.map_ideal_eq]

section Transition

private theorem transition_map (hP : P.IsTransversal) (hQ : Q.IsTransversal) (r : ℕ)
    (x : (Ir (frobenius p A) P.ideal (r + 1)).Cotangent) :
    hQ.cotangentTransition r (conormalMap f.toRingHom (stage_le_comap f (r + 1)) x) =
      conormalMap f.toRingHom (stage_le_comap f r) (hP.cotangentTransition r x) := by
  symm
  apply (hQ.eq_cotangentTransition_iff r).mpr
  rw [← map_natCast f.toRingHom, ← map_smulₛₗ, hP.natCast_smul_cotangentTransition]
  obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ x
  rw [inclusion_class, conormalMap_class, conormalMap_class, inclusion_class]

end Transition

/-- The canonical semilinear map of twists, defined before choosing orientations. -/
def twistMap (hP : P.IsTransversal) (hQ : Q.IsTransversal) :
    hP.twist →ₛₗ[f.toRingHom] hQ.twist where
  toFun x := hQ.twistMk
    (fun r ↦ conormalMap f.toRingHom (stage_le_comap f r) (hP.twistProj r x))
    (fun r ↦ by rw [transition_map f hP hQ, hP.cotangentTransition_twistProj])
  map_add' x y := by
    apply hQ.twist_ext
    intro r
    simp only [Prism.IsTransversal.twistProj_twistMk, map_add]
  map_smul' a x := by
    apply hQ.twist_ext
    intro r
    simp only [Prism.IsTransversal.twistProj_twistMk, map_smul, map_smulₛₗ]

theorem twistProj_twistMap (hP : P.IsTransversal) (hQ : Q.IsTransversal) (r : ℕ)
    (x : hP.twist) :
    hQ.twistProj r (twistMap f hP hQ x) =
      conormalMap f.toRingHom (stage_le_comap f r) (hP.twistProj r x) := by
  exact hQ.twistProj_twistMk _ _ r

/-- The maps on all conormals characterize the map of twists uniquely. -/
theorem twistMap_unique (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (u : hP.twist →ₛₗ[f.toRingHom] hQ.twist)
    (hu : ∀ r x, hQ.twistProj r (u x) =
      conormalMap f.toRingHom (stage_le_comap f r) (hP.twistProj r x)) :
    u = twistMap f hP hQ := by
  apply LinearMap.ext
  intro x
  apply hQ.twist_ext
  intro r
  rw [hu, twistProj_twistMap]

theorem projection_twistMap (hP : P.IsTransversal) (hQ : Q.IsTransversal) (x : hP.twist) :
    projection hQ (twistMap f hP hQ x) =
      conormalMap f.toRingHom (map_le_iff_le_comap.mp f.map_ideal_le) (projection hP x) := by
  rw [projection_apply, projection_apply, twistProj_twistMap]
  exact conormalMap_transport _ _ _ _ _ _

theorem twistMap_id (hP : P.IsTransversal) (x : hP.twist) :
    twistMap (Prism.Hom.id P) hP hP x = x := by
  apply hP.twist_ext
  intro r
  rw [twistProj_twistMap]
  obtain ⟨y, hy⟩ := Ideal.toCotangent_surjective _ (hP.twistProj r x)
  rw [← hy, conormalMap_class]
  exact congrArg _ (Subtype.ext (Prism.Hom.id_apply P (y : A)))

theorem twistMap_comp (g : Q.Hom R) (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (hR : R.IsTransversal) (x : hP.twist) :
    twistMap (g.comp f) hP hR x = twistMap g hQ hR (twistMap f hP hQ x) := by
  apply hR.twist_ext
  intro r
  rw [twistProj_twistMap, twistProj_twistMap, twistProj_twistMap]
  obtain ⟨y, hy⟩ := Ideal.toCotangent_surjective _ (hP.twistProj r x)
  rw [← hy, conormalMap_class, conormalMap_class, conormalMap_class]
  exact congrArg _ (Subtype.ext (Prism.Hom.comp_apply g f (y : A)))

section Tensor

variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]

private def extendMap (σ : A →+* B) (u : M →ₛₗ[σ] N) :
    letI _alg := σ.toAlgebra
    B ⊗[A] M →ₗ[B] N :=
  letI _alg := σ.toAlgebra
  letI _modN := Module.compHom N σ
  letI _tower : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  LinearMap.liftBaseChange B
    ({ toFun := u, map_add' := map_add u, map_smul' := map_smulₛₗ u } : M →ₗ[A] N)

private theorem extendMap_tmul (σ : A →+* B) (u : M →ₛₗ[σ] N) (b : B) (x : M) :
    letI _alg := σ.toAlgebra
    extendMap σ u (b ⊗ₜ[A] x) = b • u x := by
  let alg := σ.toAlgebra
  let modN := Module.compHom N σ
  let tower : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  rw [extendMap, LinearMap.liftBaseChange_tmul]
  rfl

private theorem extendMap_bijective [Module.Invertible A M] [Module.Invertible B N]
    (σ : A →+* B) (u : M →ₛₗ[σ] N) (e : M)
    (he : Function.Surjective (fun b : B ↦ b • u e)) :
    Function.Bijective (extendMap σ u) := by
  let alg := σ.toAlgebra
  apply Module.Invertible.bijective_of_surjective
  intro y
  obtain ⟨b, rfl⟩ := he y
  exact ⟨b ⊗ₜ[A] e, extendMap_tmul σ u b e⟩

end Tensor

variable [IsNoetherianRing A] [IsNoetherianRing B]

section Transport

private theorem transportedIdeal (d : P.Orientation) :
    Q.ideal = span {f.toRingHom d.gen} := by
  rw [← f.map_ideal_eq, d.ideal_eq, Ideal.map_span, Set.image_singleton]

private theorem extendTwist_bijective (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation) :
    Function.Bijective (extendMap f.toRingHom (twistMap f hP hQ)) := by
  let t : Q.Orientation := ⟨f.toRingHom d.gen, transportedIdeal f d⟩
  have hsource := invertible hP d
  have htarget := invertible hQ t
  obtain ⟨e, he⟩ := projection_surjective hP (P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
  apply extendMap_bijective _ _ e
  apply (lift_bijective hQ t _).surjective
  rw [projection_twistMap, he, conormalMap_class]

end Transport

/-- Paper: Complete II.3.8.1.2, p. 207. Scalar extension of the transversal twist
along a prism morphism. The source orientation suffices by rigidity. -/
def baseChange (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation) :
    letI _alg := f.toRingHom.toAlgebra
    B ⊗[A] hP.twist ≃ₗ[B] hQ.twist :=
  letI _alg := f.toRingHom.toAlgebra
  LinearEquiv.ofBijective _ (extendTwist_bijective f hP hQ d)

theorem baseChange_tmul (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    (b : B) (x : hP.twist) :
    letI _alg := f.toRingHom.toAlgebra
    baseChange f hP hQ d (b ⊗ₜ[A] x) = b • twistMap f hP hQ x := by
  let alg := f.toRingHom.toAlgebra
  rw [baseChange, LinearEquiv.ofBijective_apply, extendMap_tmul]

/-- Two choices of source orientation give the same scalar extension isomorphism. -/
theorem baseChange_eq (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d t : P.Orientation) :
    baseChange f hP hQ d = baseChange f hP hQ t := by
  let alg := f.toRingHom.toAlgebra
  apply LinearEquiv.ext
  intro z
  induction z with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b x => rw [baseChange_tmul, baseChange_tmul]

/-- The conormal square for scalar extension, evaluated on pure tensors and quotient classes.
The target orientation can be chosen independently. -/
theorem reduction_baseChange (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (d : P.Orientation) (t : Q.Orientation) (b : B) (x : hP.twist) :
    letI _alg := f.toRingHom.toAlgebra
    reduction hQ t (Submodule.Quotient.mk (baseChange f hP hQ d (b ⊗ₜ[A] x))) =
      b • conormalMap f.toRingHom (map_le_iff_le_comap.mp f.map_ideal_le)
        (reduction hP d (Submodule.Quotient.mk x)) := by
  let alg := f.toRingHom.toAlgebra
  rw [reduction_mk, reduction_mk, baseChange_tmul, map_smul, projection_twistMap]

end Masullo.ADIV.PrimeComparison.TateTransversalLine
