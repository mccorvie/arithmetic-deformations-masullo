module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierTorsor_Algebra
import TauCeti.RingTheory.Huber.UnitGroup

/-!
# The Artin–Schreier untilt is a cyclic torsor

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3; BMS Theorem 5.7; BS §9. Let
`(S, S⁺)` be a perfectoid Tate pair, let `a ∈ S♭` be arbitrary, and let `T = Untilt P a`.

* `Untilt.sigma j`: the continuous `S`-algebra automorphism of `T` whose tilt is the translation
  `x ↦ x + j` of `S♭[X]/(X ^ p - X - a)`, for `j ∈ ℤ/p`. These form an action of `ℤ/p`.
* `Untilt.torsorMap`: the map `T ⊗[S] T → ∏_{j ∈ ℤ/p} T`, `u ⊗ v ↦ (u σ_j(v))_j`.
* `Untilt.torsorMap_bijective`: this map is bijective, so `T` is a `ℤ/p`-torsor over `S`.
* `Untilt.mem_range_iff_sigma`: the invariants of `T` are the image of `S`.
* `Untilt.exists_polynomial`: `T = S[X]/(Q)` for a monic separable `Q` of degree `p`.
* `circle_torsor`: the two poles on the perfectoid circle; `complexCircle_torsor_two`: the pole
  that is not power-bounded, over `ℂ_2`.

The automorphisms are separated by units without assuming that the sharp map is additive. Let `x` be
the root in the tilt of `T`, with coordinates `x_n`. For `j ≠ 0` the sequences
`(σ_j(x_n) + (-x)_n) ^ p ^ n` and `(x_n + (-x)_n) ^ p ^ n` converge to the sharps of `j` and of `0`.
Units are open in `T`, so the difference is a unit for large `n`, and it is a multiple of
`σ_j(x_n) - x_n`. The argument is the same for all primes, including `p = 2`, where `-x = x`.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier

open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology Polynomial
open Masullo.Foundations.PrismaticSite
open scoped TensorProduct

section Separation

variable {p : ℕ} [hp : Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]

/-- **Separation by units.** If the tilt of a continuous endomorphism `g` moves `y ∈ B♭` by a unit,
then `g` moves some coordinate of `y` by a unit. -/
theorem exists_isUnit_sub (g : B →+* B) (hg : Continuous g) (y : uniformTilt p B)
    (h : IsUnit (uniformTilt.map g hg y - y)) :
    ∃ n, IsUnit (g (uniformTilt.coeff p B n y) - uniformTilt.coeff p B n y) := by
  have h1 := uniformTilt.coeff_add (uniformTilt.map g hg y) (-y) 0
  have h2 := uniformTilt.coeff_add y (-y) 0
  rw [add_neg_cancel, uniformTilt.coeff_zero] at h2
  rw [← sub_eq_add_neg] at h1
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  obtain ⟨m, hm⟩ := (h3.eventually_mem (isOpen_setOf_isUnit.mem_nhds
    (uniformTilt.isUnit_iff_coeff_zero.mp h))).exists
  refine ⟨0 + m, isUnit_of_dvd_unit ?_ hm⟩
  have h4 := sub_dvd_pow_sub_pow
    (uniformTilt.coeff p B (0 + m) (uniformTilt.map g hg y) + uniformTilt.coeff p B (0 + m) (-y))
    (uniformTilt.coeff p B (0 + m) y + uniformTilt.coeff p B (0 + m) (-y)) (p ^ m)
  rw [← uniformTilt.coeff_map g hg y]
  rwa [add_sub_add_right_eq_sub] at h4

end Separation

section Functoriality

variable {p : ℕ} [hp : Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))] [Nontrivial B]

/-- Ring homomorphisms from a perfect ring to a tilt agree if their sharps agree. -/
theorem tilt_hom_ext {A : Type*} [CommRing A] [CharP A p] [PerfectRing A p]
    {f g : A →+* uniformTilt p B}
    (h : ∀ x, uniformTilt.coeff p B 0 (f x) = uniformTilt.coeff p B 0 (g x)) : f = g := by
  refine RingHom.ext fun x => uniformTilt.ext fun n => ?_
  have key (f : A →+* uniformTilt p B) : uniformTilt.coeff p B n (f x) =
      uniformTilt.coeff p B 0 (f ((iterateFrobeniusEquiv A p n).symm x)) := by
    conv_lhs => rw [← (iterateFrobeniusEquiv A p n).apply_symm_apply x, iterateFrobeniusEquiv_def,
      map_pow, map_pow]
    have h := uniformTilt.coeff_pow_p_pow (f ((iterateFrobeniusEquiv A p n).symm x)) 0 n
    rwa [zero_add] at h
  rw [key f, key g, h]

end Functoriality

section Plus

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [IsTateRing R] {D : Type*} [CommRing D] [Algebra R D]
  [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D] [Module.Finite R D]
  [IsModuleTopology R D] (P : Pair R)

omit hp in
/-- An `R`-algebra endomorphism of a finite `R`-algebra preserves the ring of integral elements. -/
private theorem selfMap_mem_plus (f : D →ₐ[R] D) (x : D) (hx : x ∈ (P.finiteAlgebra D).plus) :
    f.toRingHom x ∈ (P.finiteAlgebra D).plus := by
  have h := (Pair.finiteAlgebra.lift (Pair.finiteAlgebra.algebraHom P D)
    (Pair.finiteAlgebra.algebraHom_toRingHom P D) f).map_mem_plus x hx
  rwa [Pair.finiteAlgebra.lift_toRingHom] at h

/-- An `R`-algebra endomorphism fixes the Witt vectors that come from `R⁺`. -/
private theorem map_selfMap_map_plusMap (f : D →ₐ[R] D) (w : WittVector p P.plus) :
    WittVector.map (f.toRingHom.restrict _ _ (selfMap_mem_plus P f))
      (WittVector.map (plusMap P D) w) = WittVector.map (plusMap P D) w := by
  refine WittVector.ext fun n => Subtype.ext ?_
  rw [WittVector.map_coeff, WittVector.map_coeff]
  exact f.commutes _

private theorem selfMap_le_comap (f : D →ₐ[R] D) (ξ : WittVector p P.plus) :
    Ideal.span {WittVector.map (plusMap P D) ξ} ≤
      (Ideal.span {WittVector.map (plusMap P D) ξ}).comap
        (WittVector.map (f.toRingHom.restrict _ _ (selfMap_mem_plus P f))) := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_selfMap_map_plusMap]
  exact Ideal.mem_span_singleton_self _

end Plus

section Perfectoid

variable {p : ℕ} [hp : Fact p.Prime] {S : Type u} [CommRing S] [UniformSpace S]
  [IsUniformAddGroup S] [IsTopologicalRing S] [IsTateRing S] [CompleteSpace S] [T2Space S]
  [IsUniform S] [Fact (IsTopologicallyNilpotent (p : S))] [IsTateRing (uniformTilt p S)]
  [Nontrivial S] [IsPerfectoidTateRing p S] (P : Pair S) (a : uniformTilt p S)

namespace Untilt

/-- The endomorphism of the untilt attached to an `S♭`-algebra endomorphism of its tilt. -/
private def endo (f : Cover p a →ₐ[uniformTilt p S] Cover p a) : Untilt P a →+* Untilt P a :=
  untilt.map f.toRingHom (selfMap_mem_plus _ f) (selfMap_le_comap _ f (generator P))

private theorem continuous_endo (f : Cover p a →ₐ[uniformTilt p S] Cover p a) :
    Continuous (endo P a f) :=
  untilt.continuous_map _ (IsModuleTopology.continuous_of_linearMap f.toLinearMap)
    (selfMap_mem_plus _ f) (selfMap_le_comap _ f (generator P))

private theorem endo_sharp (f : Cover p a →ₐ[uniformTilt p S] Cover p a) (x : Cover p a) :
    endo P a f (untilt.sharp p ((P.tilt (p := p)).finiteAlgebra (Cover p a))
      (Ideal.span {coverGenerator P a}) x) =
    untilt.sharp p ((P.tilt (p := p)).finiteAlgebra (Cover p a))
      (Ideal.span {coverGenerator P a}) (f x) :=
  untilt.map_sharp _ (selfMap_mem_plus _ f) (selfMap_le_comap _ f (generator P)) x

private theorem endo_algebraMap (f : Cover p a →ₐ[uniformTilt p S] Cover p a) (s : S) :
    endo P a f (algebraMap S (Untilt P a) s) = algebraMap S (Untilt P a) s := by
  have := P.isRingOfIntegralElements.isLocalization
  refine DFunLike.congr_fun (IsLocalization.ringHom_ext
    ((IsUnit.submonoid S).comap P.plus.subtype) (j := (endo P a f).comp (algebraMap S (Untilt P a)))
    (k := algebraMap S (Untilt P a)) (RingHom.ext fun x => ?_)) s
  obtain ⟨w, rfl⟩ := P.surjective_tiltTheta (p := p) (frobenius_plus P) x
  change endo P a f (algebraMap S (Untilt P a) (P.tiltTheta p w)) =
    algebraMap S (Untilt P a) (P.tiltTheta p w)
  rw [algebraMap_tiltTheta]
  refine (untilt.map_algebraMap _ (selfMap_mem_plus _ f)
    (selfMap_le_comap _ f (generator P)) _).trans ?_
  rw [map_selfMap_map_plusMap]
  rfl

private theorem endo_comp (f g : Cover p a →ₐ[uniformTilt p S] Cover p a) (x : Untilt P a) :
    endo P a f (endo P a g x) = endo P a (f.comp g) x :=
  DFunLike.congr_fun (untilt.map_comp g.toRingHom (selfMap_mem_plus _ g)
    (selfMap_le_comap _ g (generator P)) f.toRingHom (selfMap_mem_plus _ f)
    (selfMap_le_comap _ f (generator P))) x

private theorem endo_id (x : Untilt P a) : endo P a (AlgHom.id _ _) x = x :=
  DFunLike.congr_fun (untilt.map_id (J := Ideal.span {coverGenerator P a})
    (selfMap_le_comap _ (AlgHom.id _ (Cover p a)) (generator P))) x

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **The Galois action.** For
`j ∈ ℤ/p` the `S`-algebra automorphism `σ_j` of `T` that lifts the translation `x ↦ x + j` of
`T♭ = S♭[X]/(X ^ p - X - a)`. -/
def sigma (j : ZMod p) : Untilt P a ≃ₐ[S] Untilt P a :=
  AlgEquiv.ofCommutes (RingEquiv.ofRingHom (endo P a (Cover.shift p a j).toAlgHom)
    (endo P a (Cover.shift p a (-j)).toAlgHom)
    (RingHom.ext fun x => by
      rw [RingHom.comp_apply, endo_comp]
      convert endo_id P a x
      refine AlgHom.ext fun y => ?_
      exact (Cover.shift_add p a j (-j) y).symm.trans (by
        rw [add_neg_cancel, Cover.shift_zero]; rfl))
    (RingHom.ext fun x => by
      rw [RingHom.comp_apply, endo_comp]
      convert endo_id P a x
      refine AlgHom.ext fun y => ?_
      exact (Cover.shift_add p a (-j) j y).symm.trans (by
        rw [neg_add_cancel, Cover.shift_zero]; rfl)))
    fun s => endo_algebraMap P a _ s

private theorem sigma_apply (j : ZMod p) (x : Untilt P a) :
    sigma P a j x = endo P a (Cover.shift p a j).toAlgHom x := rfl

/-- The automorphism `σ_j` on sharps. -/
theorem sigma_sharp (j : ZMod p) (x : Cover p a) :
    sigma P a j (untilt.sharp p ((P.tilt (p := p)).finiteAlgebra (Cover p a))
      (Ideal.span {coverGenerator P a}) x) =
    untilt.sharp p ((P.tilt (p := p)).finiteAlgebra (Cover p a))
      (Ideal.span {coverGenerator P a}) (Cover.shift p a j x) :=
  endo_sharp P a _ x

/-- The automorphisms `σ_j` are continuous. -/
theorem continuous_sigma (j : ZMod p) : Continuous (sigma P a j) :=
  continuous_endo P a (Cover.shift p a j).toAlgHom

/-- The action law: `σ_0` is the identity. -/
theorem sigma_zero : sigma P a 0 = AlgEquiv.refl := by
  refine AlgEquiv.ext fun x => ?_
  rw [sigma_apply, Cover.shift_zero]
  exact endo_id P a x

/-- The action law: `σ_{j + k} = σ_j ∘ σ_k`. -/
theorem sigma_add (j k : ZMod p) (x : Untilt P a) :
    sigma P a (j + k) x = sigma P a j (sigma P a k x) := by
  rw [sigma_apply, sigma_apply, sigma_apply, endo_comp]
  congr 1
  exact congrArg (endo P a) (AlgHom.ext fun y => Cover.shift_add p a j k y)

theorem sigma_symm (j : ZMod p) : (sigma P a j).symm = sigma P a (-j) :=
  AlgEquiv.ext fun x => (AlgEquiv.symm_apply_eq _).mpr <| by
    rw [← sigma_add, add_neg_cancel, sigma_zero]; rfl

/-- The automorphisms `σ_j` are homeomorphisms. -/
theorem isHomeomorph_sigma (j : ZMod p) : IsHomeomorph (sigma P a j) :=
  (Homeomorph.mk (sigma P a j).toEquiv (continuous_sigma P a j) (by
    have h := continuous_sigma P a (-j)
    rw [← sigma_symm] at h
    exact h)).isHomeomorph

/-- Paper: Sch1 Theorem 9.3. The action of the cyclic group `ℤ/p` on `T`, as a homomorphism to the
group of `S`-algebra automorphisms. -/
def galoisHom : Multiplicative (ZMod p) →* (Untilt P a ≃ₐ[S] Untilt P a) where
  toFun j := sigma P a j.toAdd
  map_one' := sigma_zero P a
  map_mul' j k := AlgEquiv.ext fun x => sigma_add P a j.toAdd k.toAdd x

@[simp]
theorem galoisHom_apply (j : Multiplicative (ZMod p)) : galoisHom P a j = sigma P a j.toAdd := (rfl)

/-- The additive action of `ℤ/p` on `T`, with `j +ᵥ x = σ_j(x)`. -/
@[expose, reducible] def galoisAddAction : AddAction (ZMod p) (Untilt P a) where
  vadd j x := sigma P a j x
  zero_vadd x := DFunLike.congr_fun (sigma_zero P a) x
  add_vadd j k x := sigma_add P a j k x

/-- The tilt of `σ_j`. -/
def tiltSigma (j : ZMod p) : uniformTilt p (Untilt P a) →+* uniformTilt p (Untilt P a) :=
  uniformTilt.map (sigma P a j : Untilt P a →+* Untilt P a) (continuous_sigma P a j)

@[simp]
theorem coeff_tiltSigma (j : ZMod p) (y : uniformTilt p (Untilt P a)) (n : ℕ) :
    uniformTilt.coeff p (Untilt P a) n (tiltSigma P a j y) =
      sigma P a j (uniformTilt.coeff p (Untilt P a) n y) :=
  uniformTilt.coeff_map ..

/-- Paper: Sch1 Theorem 9.3. Under the identification of the tilt of `T` with
`S♭[X]/(X ^ p - X - a)`, the tilt of `σ_j` is the translation `x ↦ x + j`. -/
theorem tiltRingEquiv_tiltSigma (j : ZMod p) (y : uniformTilt p (Untilt P a)) :
    tiltRingEquiv P a (tiltSigma P a j y) = Cover.shift p a j (tiltRingEquiv P a y) := by
  rw [← RingEquiv.eq_symm_apply]
  refine DFunLike.congr_fun (tilt_hom_ext (f := tiltSigma P a j)
    (g := (tiltRingEquiv P a).symm.toRingHom.comp
      ((Cover.shift p a j : Cover p a →+* Cover p a).comp (tiltRingEquiv P a).toRingHom))
    fun x => ?_) y
  rw [coeff_tiltSigma, coeff_zero_eq_sharp, sigma_sharp, coeff_zero_eq_sharp]
  congr 1
  exact ((tiltRingEquiv P a).apply_symm_apply _).symm

/-- Paper: Sch1 Theorem 9.3. **The root formula**: the tilt of `σ_j` sends the root `x` to the
translate of the root of `S♭[X]/(X ^ p - X - a)`. -/
theorem tiltRingEquiv_tiltSigma_root (j : ZMod p) :
    tiltRingEquiv P a (tiltSigma P a j (root P a)) = Cover.shift p a j (Cover.root p a) := by
  rw [tiltRingEquiv_tiltSigma, tiltRingEquiv_root]

/-- Paper: Sch1 Theorem 9.3. **The root formula** in the tilt of `T`: `σ_j♭(x) = x + j`. -/
theorem tiltSigma_root (j : ZMod p) :
    tiltSigma P a j (root P a) = root P a + tiltMap P a (j.cast : uniformTilt p S) := by
  apply (tiltRingEquiv P a).injective
  rw [tiltRingEquiv_tiltSigma_root, Cover.shift_root, map_add, tiltRingEquiv_root,
    tiltRingEquiv_tiltMap]

/-- For `j ≠ 0` some element `v` of `T`, a coordinate of the root, has `σ_j(v) - v` a unit. -/
theorem exists_isUnit_sigma_sub (j : ZMod p) (hj : j ≠ 0) :
    ∃ n, IsUnit (sigma P a j (uniformTilt.coeff p (Untilt P a) n (root P a)) -
      uniformTilt.coeff p (Untilt P a) n (root P a)) := by
  refine exists_isUnit_sub (p := p) (sigma P a j : Untilt P a →+* Untilt P a)
    (continuous_sigma P a j) (root P a) ?_
  change IsUnit (tiltSigma P a j (root P a) - root P a)
  rw [tiltSigma_root, add_sub_cancel_left]
  refine IsUnit.map _ ?_
  rw [← ZMod.castHom_apply (h := dvd_rfl) (R := uniformTilt p S) j]
  exact (isUnit_iff_ne_zero.mpr hj).map _

/-- Paper: Sch1 Theorem 9.3. **The automorphisms are separated by units**: for `j ≠ k` some `v ∈ T`
has `σ_j(v) - σ_k(v)` a unit. -/
theorem exists_isUnit_sigma_sub_sigma (j k : ZMod p) (hjk : j ≠ k) :
    ∃ v, IsUnit (sigma P a j v - sigma P a k v) := by
  obtain ⟨n, hn⟩ := exists_isUnit_sigma_sub P a (j - k) (sub_ne_zero.mpr hjk)
  refine ⟨uniformTilt.coeff p (Untilt P a) n (root P a), ?_⟩
  have h := hn.map (sigma P a k)
  rwa [map_sub, ← sigma_add, add_sub_cancel] at h

/-- The action of `ℤ/p` on `T` is faithful. -/
theorem galoisHom_injective : Function.Injective (galoisHom P a) := by
  intro j k h
  by_contra hjk
  obtain ⟨v, hv⟩ := exists_isUnit_sigma_sub_sigma P a j.toAdd k.toAdd fun h' => hjk h'
  have h' : sigma P a j.toAdd = sigma P a k.toAdd := h
  rw [h', sub_self] at hv
  exact not_isUnit_zero hv

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The canonical `S`-algebra map
`T ⊗[S] T → ∏_{j ∈ ℤ/p} T`, `u ⊗ v ↦ (u σ_j(v))_j`. -/
def torsorMap : Untilt P a ⊗[S] Untilt P a →ₐ[S] (ZMod p → Untilt P a) :=
  (familyMap fun j => (sigma P a j).toAlgHom).restrictScalars S

@[simp]
theorem torsorMap_tmul (v w : Untilt P a) :
    torsorMap P a (v ⊗ₜ w) = fun j => v * sigma P a j w :=
  funext fun j => familyMap_tmul (fun j => (sigma P a j).toAlgHom) v w j

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The Artin–Schreier untilt is
a `ℤ/p`-torsor.** For every prime `p`, every perfectoid Tate pair `(S, S⁺)` and every `a ∈ S♭` the
map `T ⊗[S] T → ∏_{j ∈ ℤ/p} T`, `u ⊗ v ↦ (u σ_j(v))_j`, is bijective. -/
theorem torsorMap_bijective : Function.Bijective (torsorMap P a) :=
  familyMap_bijective (fun j => (sigma P a j).toAlgHom)
    ((finrank_eq P a).trans (ZMod.card p).symm) (exists_isUnit_sigma_sub_sigma P a)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The isomorphism of
`S`-algebras `T ⊗[S] T ≃ ∏_{j ∈ ℤ/p} T`. -/
def torsorEquiv : Untilt P a ⊗[S] Untilt P a ≃ₐ[S] (ZMod p → Untilt P a) :=
  AlgEquiv.ofBijective (torsorMap P a) (torsorMap_bijective P a)

@[simp]
theorem torsorEquiv_tmul (v w : Untilt P a) :
    torsorEquiv P a (v ⊗ₜ w) = fun j => v * sigma P a j w :=
  torsorMap_tmul P a v w

/-- Paper: Sch1 Theorem 9.3. The invariants of `ℤ/p` in `T` are the image of `S`. -/
theorem mem_range_iff_sigma (x : Untilt P a) :
    x ∈ Set.range (algebraMap S (Untilt P a)) ↔ ∀ j, sigma P a j x = x := by
  constructor
  · rintro ⟨s, rfl⟩ j
    exact (sigma P a j).commutes s
  · exact mem_range_of_familyMap_injective (fun j => (sigma P a j).toAlgHom)
      (torsorMap_bijective P a).injective

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **The equation in characteristic
zero.** The `S`-algebra `T` is `S[X]/(Q)` for a monic separable polynomial `Q` of degree `p`. The
class of `X` is the sharp of `δ (x - s)`, where `x` is the root of `X ^ p - X = a` in the tilt of
`T`, `δ` is a pseudouniformizer of `S♭` and `s ∈ S♭`. -/
theorem exists_polynomial : ∃ (Q : S[X]) (δ s : uniformTilt p S), Q.Monic ∧ Q.Separable ∧
    Q.natDegree = p ∧ IsPseudoUniformizer δ ∧ ∃ f : AdjoinRoot Q ≃ₐ[S] Untilt P a,
      f (AdjoinRoot.root Q) = uniformTilt.coeff p (Untilt P a) 0
        (tiltMap P a δ * (root P a - tiltMap P a s)) := by
  obtain ⟨δ, s, E, hδ, -, hE⟩ := (exists_basis_etale_untilt P a).1
  obtain ⟨Q, h1, h2, h3, h4⟩ := exists_adjoinRoot_equiv E hE
  exact ⟨Q, δ, s, h1, h2, h3, hδ, h4⟩

end Untilt

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The cyclic finite étale
cover attached to an Artin–Schreier class.** For a perfectoid Tate pair `(S, S⁺)` and any `a ∈ S♭`
the finite étale `S`-algebra `T = Untilt P a` carries continuous `S`-algebra automorphisms `σ_j`, for
`j ∈ ℤ/p`, with `σ_{j + k} = σ_j σ_k`, whose tilts are `x ↦ x + j` on the root `x` of
`X ^ p - X = a`, and `T ⊗[S] T → ∏_j T`, `u ⊗ v ↦ (u σ_j(v))_j`, is an isomorphism. -/
theorem artinSchreier_torsor :
    Algebra.Etale S (Untilt P a) ∧ Module.Finite S (Untilt P a) ∧
    ∃ σ : Multiplicative (ZMod p) →* (Untilt P a ≃ₐ[S] Untilt P a),
      (∀ j, ∃ hc : Continuous (σ j : Untilt P a →+* Untilt P a),
        uniformTilt.map (p := p) (σ j : Untilt P a →+* Untilt P a) hc (Untilt.root P a) =
          Untilt.root P a + Untilt.tiltMap P a (j.toAdd.cast : uniformTilt p S)) ∧
      ∃ e : Untilt P a ⊗[S] Untilt P a ≃ₐ[S] (ZMod p → Untilt P a),
        ∀ v w j, e (v ⊗ₜ w) j = v * σ (.ofAdd j) w :=
  ⟨inferInstance, inferInstance, Untilt.galoisHom P a,
    fun j => ⟨Untilt.continuous_sigma P a j.toAdd, Untilt.tiltSigma_root P a j.toAdd⟩,
    Untilt.torsorEquiv P a, fun v w j => congrFun (Untilt.torsorEquiv_tmul P a v w) j⟩

end Perfectoid

section Circle

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The two circle tests.** On
the perfectoid circle, with any ring of integral elements, let `a` be `1 / T♭` or `1 / (p♭ T♭)`. The
second function is not power-bounded. In both cases `T ⊗[S] T → ∏_{j ∈ ℤ/p} T` is bijective, the
covering is `S[X]/(Q)` for a monic separable `Q` of degree `p`, and `X ^ p - X = a` has no solution
over the circle. -/
theorem circle_torsor {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
    (P : Pair (TorusRing c 1)) :
    ¬ IsPowerBounded (generalPole c 1 0) ∧
    ∀ a ∈ ({integralPole c 1 0, generalPole c 1 0} : Set (uniformTilt p.val (TorusRing c 1))),
      (∀ x : uniformTilt p.val (TorusRing c 1), x ^ p.val - x ≠ a) ∧
      Function.Bijective (Untilt.torsorMap P a) ∧
      ∃ Q : (TorusRing c 1)[X], Q.Monic ∧ Q.Separable ∧ Q.natDegree = p.val ∧
        Nonempty (AdjoinRoot Q ≃ₐ[TorusRing c 1] Untilt P a) := by
  refine ⟨generalPole_not_powerBounded c 1 0, fun a ha => ⟨?_, Untilt.torsorMap_bijective P a, ?_⟩⟩
  · rcases ha with rfl | rfl
    · exact integralPole_no_solution c 1 0
    · exact generalPole_no_solution c 1 0
  · obtain ⟨Q, -, -, h1, h2, h3, -, f, -⟩ := Untilt.exists_polynomial P a
    exact ⟨Q, h1, h2, h3, ⟨f⟩⟩

/-- The prime number `2`. -/
def primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

theorem primeTwo_val : primeTwo.val = 2 := (rfl)

instance instFactPrimeTwo : Fact primeTwo.val.Prime := ⟨primeTwo.property⟩

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The prime `2`.** On the
perfectoid circle over `ℂ_2` the function `a = 1 / (2♭ T♭)` is not power-bounded, and
`T ⊗[S] T → ∏_{j ∈ ℤ/2} T`, `u ⊗ v ↦ (u σ_j(v))_j`, is bijective for its untilt `T`. -/
theorem complexCircle_torsor_two :
    let c := complexCyclo primeTwo
    let P := Pair.powerBounded (TorusRing c 1)
    ¬ IsPowerBounded (generalPole c 1 0) ∧
      Function.Bijective (Untilt.torsorMap P (generalPole c 1 0)) :=
  ⟨generalPole_not_powerBounded _ 1 0, Untilt.torsorMap_bijective _ _⟩

end Circle

end Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier
