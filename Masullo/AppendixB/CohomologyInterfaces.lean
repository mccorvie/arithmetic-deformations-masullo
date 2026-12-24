module

public import Masullo.AppendixB.BoundedTowers
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Basic
import Masullo.AppendixB.CohomologyInterfaces_Imports

/-! Complete, Appendix B, §§B.4.1–B.4.2, pp. 610–612 (TeX lines 52616–52830).
Standing geometric setup (`SmoothProjectiveFullLambdaScheme`), geometric generic and special
fibres, CM subfields, the narrow ideal class group `Cl^+(F)` and narrow Hilbert class field `F^+`,
continuous `ℓ`-adic Galois representations, Tate twists, purity, and the `p`-adic Hodge theory and
cohomological realization interfaces used in §B.4 and downstream sections. -/

public section

noncomputable section

namespace Masullo.AppendixB

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open Masullo.ADIII
open scoped AlgebraicGeometry nonZeroDivisors TensorProduct

universe u

/-! ### Section B.4.1: Standing smooth projective full `Λ`-scheme setup and fibres -/

section SmoothProjectiveSetup

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete §B.4.1, p. 610 (standing assumption for §§B.4–B.6). A smooth projective
full `Λ_{𝓞_F}`-scheme with geometrically connected fibres over `Spec 𝓞_F`. -/
structure SmoothProjectiveFullLambdaScheme extends FullLambdaScheme F where
  /-- `𝒳` is smooth over `Spec 𝓞_F`. -/
  smooth : @Smooth scheme (specA F) over.hom
  /-- `𝒳` is projective over `Spec 𝓞_F` (Stacks Tag 01W8). -/
  projective : @IsProjective scheme (specA F) over.hom
  /-- The fibres of `𝒳 → Spec 𝓞_F` are geometrically connected. -/
  geometricallyConnected : @GeometricallyConnected scheme (specA F) over.hom

attribute [instance] SmoothProjectiveFullLambdaScheme.smooth
  SmoothProjectiveFullLambdaScheme.geometricallyConnected

/-- Paper: Complete §B.4.1, p. 610. Every smooth projective `𝓞_F`-scheme is proper over
`Spec 𝓞_F` (Stacks Tag 01WC). -/
theorem SmoothProjectiveFullLambdaScheme.isProper
    (𝒳 : SmoothProjectiveFullLambdaScheme F) :
    IsProper (𝒳.scheme ↘ specA F) := by
  exact 𝒳.projective.isProper

/-- Paper: Complete §B.4.1, (B.4.1.1), p. 610. The geometric generic fibre
`V = 𝒳_{F̄} = 𝒳 ×_{Spec A} Spec Ω`. -/
@[expose] def geomGenericFiber (Ω : Type u) [Field Ω] [Algebra F Ω]
    (X : Scheme.{u}) [X.Over (specA F)] : Scheme.{u} :=
  pullback (X ↘ specA F) (specOmegaToSpecA F Ω)

/-- Paper: Complete §B.4.1, (B.4.1.2), p. 610. The endomorphism induced on the geometric generic
fibre `V = 𝒳_{F̄}` by an `A`-endomorphism `ψ` of `𝒳`. -/
@[expose] def geomGenericFiberEndo (Ω : Type u) [Field Ω] [Algebra F Ω]
    {X : Scheme.{u}} [X.Over (specA F)] (ψ : End (X.asOver (specA F))) :
    geomGenericFiber F Ω X ⟶ geomGenericFiber F Ω X :=
  pullback.map (X ↘ specA F) (specOmegaToSpecA F Ω)
    (X ↘ specA F) (specOmegaToSpecA F Ω)
    ψ.asHom.left (𝟙 (specOmega Ω)) (𝟙 (specA F))
    (by rw [Category.comp_id]; exact (Over.w ψ.asHom).symm)
    (by rw [Category.id_comp, Category.comp_id])

/-- Paper: Complete §B.4.1, (B.4.1.2), p. 610. The spectrum `Spec k̄_v` of an algebraic closure
of the residue field `k_v = 𝓞_F / v` when `kbar/k_v` is an algebraic closure. -/
@[expose] def specResidueBar (v : HeightOneSpectrum (𝓞 F))
    (kbar : Type u) [Field kbar] [Algebra (𝓞 F ⧸ v.asIdeal) kbar] : Scheme.{u} :=
  Spec (CommRingCat.of kbar)

/-- Paper: Complete §B.4.1, (B.4.1.2), p. 610. The morphism `Spec k̄_v ⟶ Spec k_v`. -/
@[expose] def specResidueBarToResidue (v : HeightOneSpectrum (𝓞 F))
    (kbar : Type u) [Field kbar] [Algebra (𝓞 F ⧸ v.asIdeal) kbar] :
    specResidueBar F v kbar ⟶ specResidue F v :=
  Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F ⧸ v.asIdeal) kbar))

/-- Paper: Complete §B.4.1, (B.4.1.2), p. 610. The geometric special fibre
`𝒳_{k̄_v} = 𝒳_{k_v} ×_{Spec k_v} Spec k̄_v`. -/
@[expose] def geomResidueFiber (X : Scheme.{u}) [X.Over (specA F)]
    (v : HeightOneSpectrum (𝓞 F))
    (kbar : Type u) [Field kbar] [Algebra (𝓞 F ⧸ v.asIdeal) kbar] : Scheme.{u} :=
  pullback (show residueFiber F X v ⟶ specResidue F v from
      pullback.snd (X ↘ specA F) (specResidueToSpecA F v))
    (specResidueBarToResidue F v kbar)

/-- Paper: Complete §B.4.1, (B.4.1.2), p. 610. Extension of scalars of a `k_v`-endomorphism of
`𝒳_{k_v}` (in particular the `q_v`-power Frobenius `Frob_{q_v}`) to the geometric special fibre
`𝒳_{k̄_v}`. -/
@[expose] def geomResidueFiberEndo {X : Scheme.{u}} [X.Over (specA F)]
    (v : HeightOneSpectrum (𝓞 F))
    (kbar : Type u) [Field kbar] [Algebra (𝓞 F ⧸ v.asIdeal) kbar]
    (f : residueFiber F X v ⟶ residueFiber F X v)
    (hf : f ≫ (show residueFiber F X v ⟶ specResidue F v from
        pullback.snd (X ↘ specA F) (specResidueToSpecA F v)) =
      (show residueFiber F X v ⟶ specResidue F v from
        pullback.snd (X ↘ specA F) (specResidueToSpecA F v))) :
    geomResidueFiber F X v kbar ⟶ geomResidueFiber F X v kbar :=
  pullback.map
    (show residueFiber F X v ⟶ specResidue F v from
      pullback.snd (X ↘ specA F) (specResidueToSpecA F v))
    (specResidueBarToResidue F v kbar)
    (show residueFiber F X v ⟶ specResidue F v from
      pullback.snd (X ↘ specA F) (specResidueToSpecA F v))
    (specResidueBarToResidue F v kbar)
    f (𝟙 (specResidueBar F v kbar)) (𝟙 (specResidue F v))
    (by rw [Category.comp_id, hf])
    (by rw [Category.id_comp, Category.comp_id])

/-- Paper: Complete §B.4.1, (B.4.1.2), p. 610. The base change `id × Spec τ` of a
`k_v`-automorphism `τ` of `k̄_v` to the geometric special fibre `𝒳_{k̄_v}`. Pullback along it is
the action of `τ` on the cohomology of `𝒳_{k̄_v}`. -/
@[expose] def geomResidueGaloisMap (X : Scheme.{u}) [X.Over (specA F)]
    (v : HeightOneSpectrum (𝓞 F))
    (kbar : Type u) [Field kbar] [Algebra (𝓞 F ⧸ v.asIdeal) kbar]
    (τ : kbar ≃ₐ[𝓞 F ⧸ v.asIdeal] kbar) :
    geomResidueFiber F X v kbar ⟶ geomResidueFiber F X v kbar :=
  pullback.map
    (show residueFiber F X v ⟶ specResidue F v from
      pullback.snd (X ↘ specA F) (specResidueToSpecA F v))
    (specResidueBarToResidue F v kbar)
    (show residueFiber F X v ⟶ specResidue F v from
      pullback.snd (X ↘ specA F) (specResidueToSpecA F v))
    (specResidueBarToResidue F v kbar)
    (𝟙 _) (Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom)) (𝟙 (specResidue F v))
    (by rw [Category.comp_id, Category.id_comp])
    (by
      have h : CommRingCat.ofHom (algebraMap (𝓞 F ⧸ v.asIdeal) kbar) ≫
          CommRingCat.ofHom τ.toRingEquiv.toRingHom =
          CommRingCat.ofHom (algebraMap (𝓞 F ⧸ v.asIdeal) kbar) := by
        ext x
        exact τ.commutes x
      exact (Category.comp_id _).trans ((congrArg Spec.map h).symm.trans (Spec.map_comp _ _)))

/-- Paper: Complete §B.4.1, p. 610. The endomorphism of the `v`-fibre induced by an
`A`-endomorphism of `𝒳` is `k_v`-linear. -/
theorem residueFiberEndo_comp_snd {X : Scheme.{u}} [X.Over (specA F)]
    (ψ : End (X.asOver (specA F))) (v : HeightOneSpectrum (𝓞 F)) :
    residueFiberEndo F ψ v ≫ (show residueFiber F X v ⟶ specResidue F v from
        pullback.snd (X ↘ specA F) (specResidueToSpecA F v)) =
      (show residueFiber F X v ⟶ specResidue F v from
        pullback.snd (X ↘ specA F) (specResidueToSpecA F v)) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- Paper: Complete §B.4.1, (B.4.1.2), p. 610. The geometric special fibre `𝒳_{k̄_v}` over
Mathlib's algebraic closure of the residue field `k_v = 𝓞_F / v`. -/
@[expose] def geomSpecialFiber (X : Scheme.{u}) [X.Over (specA F)]
    (v : HeightOneSpectrum (𝓞 F)) : Scheme.{u} :=
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  geomResidueFiber F X v (AlgebraicClosure (𝓞 F ⧸ v.asIdeal))

/-- Paper: Complete §B.4.1, (B.4.1.2), p. 610. The endomorphism `f × id` of `𝒳_{k̄_v}` obtained by
extension of scalars from a `k_v`-endomorphism `f` of the `v`-fibre. -/
@[expose] def geomSpecialFiberEndo {X : Scheme.{u}} [X.Over (specA F)]
    (v : HeightOneSpectrum (𝓞 F)) (f : residueFiber F X v ⟶ residueFiber F X v)
    (hf : f ≫ (show residueFiber F X v ⟶ specResidue F v from
        pullback.snd (X ↘ specA F) (specResidueToSpecA F v)) =
      (show residueFiber F X v ⟶ specResidue F v from
        pullback.snd (X ↘ specA F) (specResidueToSpecA F v))) :
    geomSpecialFiber F X v ⟶ geomSpecialFiber F X v :=
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  geomResidueFiberEndo F v (AlgebraicClosure (𝓞 F ⧸ v.asIdeal)) f hf

/-- Paper: Complete §B.4.1, (B.4.1.2), p. 610. The endomorphism of `𝒳_{k̄_v}` induced by an
`A`-endomorphism `ψ` of the model `𝒳`: reduce `ψ` modulo `v`, then extend scalars to `k̄_v`. -/
@[expose] def geomSpecialFiberLift {X : Scheme.{u}} [X.Over (specA F)]
    (ψ : End (X.asOver (specA F))) (v : HeightOneSpectrum (𝓞 F)) :
    geomSpecialFiber F X v ⟶ geomSpecialFiber F X v :=
  geomSpecialFiberEndo F v (residueFiberEndo F ψ v) (residueFiberEndo_comp_snd F ψ v)

/-- Paper: Complete §B.4.1, (B.4.1.2), p. 610. A morphism `g` of `𝒳_{k̄_v}` is the Galois map of
the geometric Frobenius when `g = id × Spec γ`, where `γ` is the inverse of `x ↦ x^{q_v}` on
`k̄_v`. -/
@[expose] def IsGeomFrobGaloisMap (X : Scheme.{u}) [X.Over (specA F)]
    (v : HeightOneSpectrum (𝓞 F)) (g : geomSpecialFiber F X v ⟶ geomSpecialFiber F X v) : Prop :=
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  ∃ γ : AlgebraicClosure (𝓞 F ⧸ v.asIdeal) ≃ₐ[𝓞 F ⧸ v.asIdeal]
      AlgebraicClosure (𝓞 F ⧸ v.asIdeal),
    (∀ x, γ x ^ Ideal.absNorm v.asIdeal = x) ∧
      g = geomResidueGaloisMap F X v (AlgebraicClosure (𝓞 F ⧸ v.asIdeal)) γ

/-- Paper: Complete Example B.4.2.3, p. 612. The fibre product `𝒳 ×_{Spec A} 𝒴` of two
`FullLambdaScheme`s over `Spec 𝓞_F`. -/
@[expose] def fullLambdaProductScheme (𝒳 𝒴 : FullLambdaScheme F) : Scheme.{u} :=
  pullback (𝒳.scheme ↘ specA F) (𝒴.scheme ↘ specA F)

instance instOverFullLambdaProductSchemeAppendixB (𝒳 𝒴 : FullLambdaScheme F) :
    (fullLambdaProductScheme F 𝒳 𝒴).Over (specA F) where
  hom := pullback.fst (𝒳.scheme ↘ specA F) (𝒴.scheme ↘ specA F) ≫ (𝒳.scheme ↘ specA F)

section ProductHelpers

/-- The power Frobenius commutes with morphisms between schemes on which it exists. -/
private theorem powerFrobenius_natural {X Y : Scheme.{u}} {q : ℕ}
    {f : X ⟶ X} {g : Y ⟶ Y} (hf : IsPowerFrobenius q f) (hg : IsPowerFrobenius q g)
    (h : X ⟶ Y) : f ≫ h = h ≫ g := by
  obtain ⟨hf, hfApp⟩ := hf
  obtain ⟨hg, hgApp⟩ := hg
  have hbase : (f ≫ h).base = (h ≫ g).base := by
    apply TopCat.ext
    intro x
    exact (Scheme.Hom.comp_apply f h x).trans
      ((congrArg h (hf x)).trans ((hg (h x)).symm.trans (Scheme.Hom.comp_apply h g x).symm))
  apply Scheme.Hom.ext hbase
  intro U
  let V := (h ≫ g) ⁻¹ᵁ U
  have e : V = h ⁻¹ᵁ U := by
    ext x
    change (h ≫ g) x ∈ U ↔ h x ∈ U
    rw [Scheme.Hom.comp_apply, hg]
  have hv : V ≤ h ⁻¹ᵁ U := e.le
  have hfV : V ≤ f ⁻¹ᵁ V := fun x hx ↦ show f x ∈ V by rw [hf]; exact hx
  have hgU : U ≤ g ⁻¹ᵁ U := fun x hx ↦ show g x ∈ U by rw [hg]; exact hx
  have preEq : V = (f ≫ h) ⁻¹ᵁ U :=
    congrArg (fun b : (X : TopCat) ⟶ (Y : TopCat) ↦ (TopologicalSpace.Opens.map b).obj U)
      hbase.symm
  have hleft := Scheme.Hom.appLE_comp_appLE f h U V V hv hfV
  have hright := Scheme.Hom.appLE_comp_appLE h g U U V hgU hv
  have heq : (f ≫ h).appLE U V preEq.le = (h ≫ g).appLE U V le_rfl := by
    rw [← hleft, ← hright]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, hfApp, hgApp, map_pow]
  rw [← Scheme.Hom.appLE_eq_app (f := h ≫ g)]
  exact heq

/-- The absolute Frobenius in characteristic `p` has the stated section maps for all iterates. -/
private theorem exists_powerFrobenius_iterate (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : Stacks.Frobenius.IsInCharacteristic X p) (n : ℕ) :
    ∃ f : X ⟶ X, IsPowerFrobenius (p ^ n) f := by
  induction n with
  | zero =>
    refine ⟨𝟙 X, fun x ↦ show (𝟙 X) x = x from rfl, fun U s ↦ ?_⟩
    have heq : (𝟙 X : X ⟶ X).appLE U U le_rfl = 𝟙 _ := by
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
      exact (Category.id_comp _).trans (X.presheaf.map_id _)
    rw [pow_zero, pow_one, heq, CommRingCat.id_apply]
  | succ n ih =>
    obtain ⟨f, hf, hfApp⟩ := ih
    let g : X ⟶ X := Stacks.Frobenius.absoluteFrobenius X p hX
    have hg : ∀ x : X, g x = x := Stacks.Frobenius.absoluteFrobenius_apply X p hX
    refine ⟨f ≫ g, fun x ↦ by rw [Scheme.Hom.comp_apply, hg, hf], fun U s ↦ ?_⟩
    have hfU : U ≤ f ⁻¹ᵁ U := fun x hx ↦ show f x ∈ U by rw [hf]; exact hx
    have hgU : U ≤ g ⁻¹ᵁ U := fun x hx ↦ show g x ∈ U by rw [hg]; exact hx
    have hgApp (t : Γ(X, U)) : g.appLE U U hgU t = t ^ p :=
      Stacks.Frobenius.absoluteFrobenius_appLE_apply X p hX U hgU t
    rw [← Scheme.Hom.appLE_comp_appLE f g U U U hgU hfU, CommRingCat.comp_apply,
      hgApp, hfApp, ← pow_mul, mul_comm p, ← pow_succ]

/-- A residue fibre has a power Frobenius at the norm of its defining prime. -/
private theorem exists_residuePowerFrobenius {X : Scheme.{u}} [X.Over (specA F)]
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ f : residueFiber F X v ⟶ residueFiber F X v,
      IsPowerFrobenius (Ideal.absNorm v.asIdeal) f := by
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  let : Fact p.Prime := ⟨hp⟩
  have hq : Ideal.absNorm v.asIdeal = p ^ (n : ℕ) := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, hcard]
  rw [hq]
  exact exists_powerFrobenius_iterate _ p (Stacks.Frobenius.isInCharacteristic_of_over
    (Over.mk (pullback.snd (X ↘ specA F) (specResidueToSpecA F v)))) n

/-- The two actions over the base induce an action on the pullback, with equivariant
projections. Composition in both endomorphism monoids is in reverse diagram order. -/
private theorem exists_pullbackAction {X Y S : Scheme.{u}} (x : X ⟶ S) (y : Y ⟶ S)
    {M : Type u} [Monoid M] (α : M →* End (Over.mk x)) (β : M →* End (Over.mk y)) :
    ∃ ψ : M →* End (Over.mk (pullback.fst x y ≫ x)), ∀ a : M,
      (ψ a).asHom.left ≫ pullback.fst x y = pullback.fst x y ≫ (α a).asHom.left ∧
      (ψ a).asHom.left ≫ pullback.snd x y = pullback.snd x y ≫ (β a).asHom.left := by
  let m (f : End (Over.mk x)) (g : End (Over.mk y)) :=
    pullback.map x y x y f.asHom.left g.asHom.left (𝟙 S)
      ((Category.comp_id x).trans (Over.w f.asHom).symm)
      ((Category.comp_id y).trans (Over.w g.asHom).symm)
  let e (f : End (Over.mk x)) (g : End (Over.mk y)) : End (Over.mk (pullback.fst x y ≫ x)) :=
    .of (Over.homMk (m f g) ((pullback.lift_fst_assoc _ _ _ x).trans
      (congrArg (pullback.fst x y ≫ ·) (Over.w f.asHom))))
  have hmul (f f' : End (Over.mk x)) (g g' : End (Over.mk y)) :
      m (f * f') (g * g') = m f' g' ≫ m f g := by
    simp only [m, End.mul_asHom, Over.comp_left, pullback.map_comp, Category.id_comp]
  refine ⟨{ toFun := fun a ↦ e (α a) (β a)
            map_one' := ?_
            map_mul' := ?_ }, fun _ ↦ ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩⟩
  · rw [map_one, map_one]
    exact End.ext (Over.OverMorphism.ext (pullback.map_id (f := x) (g := y)))
  · intro a b
    rw [map_mul, map_mul]
    exact End.ext (Over.OverMorphism.ext (hmul (α a) (α b) (β a) (β b)))

/-- Compare a lift on `P` with power Frobenius after projecting to one factor and to
the residue field. The map of fibres is the lift of these two projections. -/
private theorem residueFrobenius_projection {P : Scheme.{u}} [P.Over (specA F)]
    (𝒳 : FullLambdaScheme F) (π : P ⟶ 𝒳.scheme)
    (hπ : π ≫ (𝒳.scheme ↘ specA F) = (P ↘ specA F)) (v : HeightOneSpectrum (𝓞 F))
    (φ : End (P.asOver (specA F)))
    (hφ : φ.asHom.left ≫ π = π ≫ (𝒳.lambda.psi (primeIdeal v)).asHom.left)
    {g : residueFiber F P v ⟶ residueFiber F P v}
    (hg : IsPowerFrobenius (Ideal.absNorm v.asIdeal) g) :
    (residueFiberEndo F φ v ≫ pullback.fst (P ↘ specA F) (specResidueToSpecA F v)) ≫ π =
      (g ≫ pullback.fst (P ↘ specA F) (specResidueToSpecA F v)) ≫ π ∧
    residueFiberEndo F φ v ≫ pullback.snd (P ↘ specA F) (specResidueToSpecA F v) =
      g ≫ pullback.snd (P ↘ specA F) (specResidueToSpecA F v) := by
  let a : residueFiber F P v ⟶ P := pullback.fst _ _
  let b : residueFiber F P v ⟶ specResidue F v := pullback.snd _ _
  let c : residueFiber F 𝒳.scheme v ⟶ 𝒳.scheme := pullback.fst _ _
  let d : residueFiber F 𝒳.scheme v ⟶ specResidue F v := pullback.snd _ _
  let t : residueFiber F P v ⟶ residueFiber F 𝒳.scheme v :=
    pullback.lift (a ≫ π) b (by rw [Category.assoc, hπ]; exact pullback.condition)
  have hc : t ≫ c = a ≫ π := pullback.lift_fst _ _ _
  have hd : t ≫ d = b := pullback.lift_snd _ _ _
  let f := residueFiberEndo F φ v
  let r := residueFiberEndo F (𝒳.lambda.psi (primeIdeal v)) v
  let φP : P ⟶ P := φ.asHom.left
  let φX : 𝒳.scheme ⟶ 𝒳.scheme := (𝒳.lambda.psi (primeIdeal v)).asHom.left
  have hcomm : φP ≫ π = π ≫ φX := hφ
  have ha : f ≫ a = a ≫ φP := pullback.lift_fst _ _ _
  have hb : f ≫ b = b := (pullback.lift_snd _ _ _).trans (Category.comp_id b)
  have hrc : r ≫ c = c ≫ φX := pullback.lift_fst _ _ _
  have hrd : r ≫ d = d := (pullback.lift_snd _ _ _).trans (Category.comp_id d)
  have hnat : g ≫ t = t ≫ r := powerFrobenius_natural hg (𝒳.lambda.frobenius v) t
  have h₁ := congrArg (· ≫ c) hnat
  have h₂ := congrArg (· ≫ d) hnat
  rw [Category.assoc, hc, Category.assoc t, hrc, ← Category.assoc t, hc,
    Category.assoc a, ← hcomm, ← Category.assoc a, ← ha, ← Category.assoc g] at h₁
  rw [Category.assoc, hd, Category.assoc t, hrd, hd] at h₂
  exact ⟨h₁.symm, hb.trans h₂.symm⟩

end ProductHelpers

section SpecialFrobenius

/-- Every scheme over the residue field has a power Frobenius at the norm of the prime. -/
private theorem rf3_exists_powerFrobenius_of_over (v : HeightOneSpectrum (𝓞 F)) {Y : Scheme.{u}}
    (h : Y ⟶ specResidue F v) :
    ∃ g : Y ⟶ Y, IsPowerFrobenius (Ideal.absNorm v.asIdeal) g := by
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  let : Fact p.Prime := ⟨hp⟩
  have hq : Ideal.absNorm v.asIdeal = p ^ (n : ℕ) := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, hcard]
  rw [hq]
  exact exists_powerFrobenius_iterate _ p
    (Stacks.Frobenius.isInCharacteristic_of_over (Over.mk h)) n

/-- A power Frobenius on the spectrum of a ring is induced by the power map. -/
private theorem rf3_powerFrobenius_Spec {R : Type u} [CommRing R] {q : ℕ} {φ : R →+* R}
    (hφ : ∀ x, φ x = x ^ q)
    {g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R)} (hg : IsPowerFrobenius q g) :
    g = Spec.map (CommRingCat.ofHom φ) := by
  obtain ⟨α, rfl⟩ := Spec.map_surjective g
  obtain ⟨_, happ⟩ := hg
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  have h := congrArg (fun f ↦ f.hom (e.inv.hom x)) (Scheme.ΓSpecIso_naturality α)
  have hx : e.hom.hom (e.inv.hom x) = x := congrArg (fun f ↦ f.hom x) e.inv_hom_id
  have ht : (Spec.map α).appTop.hom (e.inv.hom x) = e.inv.hom x ^ q := by
    have := happ ⊤ (e.inv.hom x)
    rw [← this]
    exact congrArg (fun f ↦ f.hom (e.inv.hom x)) (Scheme.Hom.appLE_eq_app (Spec.map α)).symm
  have h' : e.hom.hom ((Spec.map α).appTop.hom (e.inv.hom x)) = α.hom (e.hom.hom (e.inv.hom x)) := h
  rw [ht, map_pow, hx] at h'
  exact h'.symm.trans (hφ x).symm

/-- Paper: Complete Proposition B.4.1.1, proof, p. 610. The geometric Frobenius of `k̄_v / k_v`
has a Galois map on `𝒳_{k̄_v}`. -/
theorem exists_isGeomFrobGaloisMap (X : Scheme.{u}) [X.Over (specA F)]
    (v : HeightOneSpectrum (𝓞 F)) : ∃ g, IsGeomFrobGaloisMap F X v g := by
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal)
    (AlgebraicClosure (𝓞 F ⧸ v.asIdeal))
  refine ⟨_, φ.symm, fun x ↦ ?_, rfl⟩
  rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
  exact φ.apply_symm_apply x

/-- Paper: Complete Proposition B.4.1.1, proof, p. 610. Let `f` be the `q_v`-power Frobenius of
the `v`-fibre and `g` the Galois map of the geometric Frobenius on `𝒳_{k̄_v}`. Then `g` is
invertible, and `f × id` followed by `g⁻¹` is the absolute `q_v`-power Frobenius of `𝒳_{k̄_v}`. -/
theorem geomSpecialFiberEndo_comp_inv_isPowerFrobenius {X : Scheme.{u}} [X.Over (specA F)]
    (v : HeightOneSpectrum (𝓞 F)) {f : residueFiber F X v ⟶ residueFiber F X v}
    (hf : f ≫ (show residueFiber F X v ⟶ specResidue F v from
        pullback.snd (X ↘ specA F) (specResidueToSpecA F v)) =
      (show residueFiber F X v ⟶ specResidue F v from
        pullback.snd (X ↘ specA F) (specResidueToSpecA F v)))
    (hfrob : IsPowerFrobenius (Ideal.absNorm v.asIdeal) f)
    {g : geomSpecialFiber F X v ⟶ geomSpecialFiber F X v} (hg : IsGeomFrobGaloisMap F X v g) :
    ∃ g' : geomSpecialFiber F X v ⟶ geomSpecialFiber F X v,
      g ≫ g' = 𝟙 _ ∧ g' ≫ g = 𝟙 _ ∧
        IsPowerFrobenius (Ideal.absNorm v.asIdeal) (geomSpecialFiberEndo F v f hf ≫ g') := by
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let K := AlgebraicClosure (𝓞 F ⧸ v.asIdeal)
  obtain ⟨γ, hγ, rfl⟩ := hg
  let r : residueFiber F X v ⟶ specResidue F v := pullback.snd _ _
  let t : specResidueBar F v K ⟶ specResidue F v := specResidueBarToResidue F v K
  let a : geomResidueFiber F X v K ⟶ residueFiber F X v := pullback.fst r t
  let b : geomResidueFiber F X v K ⟶ specResidueBar F v K := pullback.snd r t
  let m (τ : K ≃ₐ[𝓞 F ⧸ v.asIdeal] K) := geomResidueGaloisMap F X v K τ
  have ha (τ : K ≃ₐ[𝓞 F ⧸ v.asIdeal] K) : m τ ≫ a = a :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id a)
  have hb (τ : K ≃ₐ[𝓞 F ⧸ v.asIdeal] K) :
      m τ ≫ b = b ≫ Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) :=
    pullback.lift_snd _ _ _
  have hinv (τ τ' : K ≃ₐ[𝓞 F ⧸ v.asIdeal] K) (h : ∀ x, τ (τ' x) = x) : m τ ≫ m τ' = 𝟙 _ := by
    have hS : Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom τ'.toRingEquiv.toRingHom) = 𝟙 (Spec (CommRingCat.of K)) := by
      rw [← Spec.map_comp, ← Spec.map_id]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h))
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (m τ ≫ ·) (ha τ')).trans
        ((ha τ).trans (Category.id_comp a).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (m τ ≫ ·) (hb τ')).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hb τ)).trans
          ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) hS).trans
            ((Category.comp_id b).trans (Category.id_comp b).symm))))))
  refine ⟨m γ.symm, hinv _ _ γ.apply_symm_apply, hinv _ _ γ.symm_apply_apply, ?_⟩
  -- Compare with the absolute power Frobenius after the two projections.
  obtain ⟨G, hG⟩ := rf3_exists_powerFrobenius_of_over F v (b ≫ t)
  obtain ⟨s, hs⟩ := rf3_exists_powerFrobenius_of_over F v t
  have hs' : s = Spec.map (CommRingCat.ofHom γ.symm.toRingEquiv.toRingHom) :=
    rf3_powerFrobenius_Spec (fun x ↦ γ.symm_apply_eq.mpr
      ((hγ x).symm.trans (map_pow γ x _).symm)) hs
  let E : geomResidueFiber F X v K ⟶ geomResidueFiber F X v K := geomResidueFiberEndo F v K f hf
  have hEa : E ≫ a = a ≫ f := pullback.lift_fst _ _ _
  have hEb : E ≫ b = b := (pullback.lift_snd _ _ _).trans (Category.comp_id b)
  have heq : E ≫ m γ.symm = G := by
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (E ≫ ·) (ha _)).trans
        (hEa.trans (powerFrobenius_natural hG hfrob a).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (E ≫ ·) (hb _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hEb).trans
          ((congrArg (b ≫ ·) hs'.symm).trans (powerFrobenius_natural hG hs b).symm))))
  exact heq.symm ▸ hG

end SpecialFrobenius

/-- Paper: Complete Example B.4.2.3, p. 612. The product of two flat separated finite-type full
`Λ_A`-schemes over `Spec 𝓞_F` is of finite type and carries the product full `Λ_A`-structure
`(ψ_𝔞 × ψ_𝔞)`. -/
theorem exists_fullLambdaProductStructure (𝒳 𝒴 : FullLambdaScheme F) :
    LocallyOfFiniteType (fullLambdaProductScheme F 𝒳 𝒴 ↘ specA F) ∧
    QuasiCompact (fullLambdaProductScheme F 𝒳 𝒴 ↘ specA F) ∧
    ∃ L : FullLambdaStructure F (fullLambdaProductScheme F 𝒳 𝒴),
      ∀ a : (Ideal (𝓞 F))⁰,
        (L.psi a).asHom.left ≫ pullback.fst (𝒳.scheme ↘ specA F) (𝒴.scheme ↘ specA F) =
          pullback.fst (𝒳.scheme ↘ specA F) (𝒴.scheme ↘ specA F) ≫
            (𝒳.lambda.psi a).asHom.left ∧
        (L.psi a).asHom.left ≫ pullback.snd (𝒳.scheme ↘ specA F) (𝒴.scheme ↘ specA F) =
          pullback.snd (𝒳.scheme ↘ specA F) (𝒴.scheme ↘ specA F) ≫
            (𝒴.lambda.psi a).asHom.left := by
  let P := fullLambdaProductScheme F 𝒳 𝒴
  let x := (𝒳.scheme ↘ specA F)
  let y := (𝒴.scheme ↘ specA F)
  have productProperty (W : MorphismProperty Scheme.{u}) [W.IsStableUnderBaseChange]
      [W.IsStableUnderComposition] (hx : W x) (hy : W y) : W (P ↘ specA F) :=
    W.comp_mem (pullback.fst x y) x (MorphismProperty.pullback_fst x y hy) hx
  obtain ⟨ψ, hψ⟩ := exists_pullbackAction x y 𝒳.lambda.psi 𝒴.lambda.psi
  refine ⟨productProperty @LocallyOfFiniteType 𝒳.locallyOfFiniteType 𝒴.locallyOfFiniteType,
    productProperty @QuasiCompact 𝒳.quasiCompact 𝒴.quasiCompact,
    ⟨productProperty @Flat 𝒳.flat 𝒴.flat, productProperty @IsSeparated 𝒳.separated 𝒴.separated,
      ψ, ?_⟩, hψ⟩
  intro v
  obtain ⟨g, hg⟩ := exists_residuePowerFrobenius F (X := P) v
  let φ : End (P.asOver (specA F)) := ψ (primeIdeal v)
  have h₁ := residueFrobenius_projection F (P := P) 𝒳 (pullback.fst x y) rfl v φ
    (hψ (primeIdeal v)).1 hg
  have h₂ := residueFrobenius_projection F (P := P) 𝒴 (pullback.snd x y)
    pullback.condition.symm v φ (hψ (primeIdeal v)).2 hg
  have heq : residueFiberEndo F φ v = g :=
    pullback.hom_ext (pullback.hom_ext h₁.1 h₂.1) h₁.2
  exact heq.symm ▸ hg

/-- Paper: Complete Example B.4.2.3, p. 612. The product `𝒳 ×_{Spec A} 𝒴` of two flat separated
finite-type full `Λ_A`-schemes over `Spec 𝓞_F` as a `FullLambdaScheme F`. -/
@[expose] def fullLambdaProduct (𝒳 𝒴 : FullLambdaScheme F) : FullLambdaScheme F where
  scheme := fullLambdaProductScheme F 𝒳 𝒴
  over := instOverFullLambdaProductSchemeAppendixB F 𝒳 𝒴
  flat := (exists_fullLambdaProductStructure F 𝒳 𝒴).2.2.choose.flat_over
  separated := (exists_fullLambdaProductStructure F 𝒳 𝒴).2.2.choose.separated_over
  locallyOfFiniteType := (exists_fullLambdaProductStructure F 𝒳 𝒴).1
  quasiCompact := (exists_fullLambdaProductStructure F 𝒳 𝒴).2.1
  lambda := (exists_fullLambdaProductStructure F 𝒳 𝒴).2.2.choose

/-- Paper: Complete Example B.4.2.3, p. 612. A `Λ_A`-invariant section `Spec A ⟶ 𝒴` of a full
`Λ_A`-scheme `𝒴` (such as the origin section of an abelian `Λ_A`-scheme). -/
@[expose] def HasLambdaInvariantSection (𝒴 : FullLambdaScheme F) : Prop :=
  ∃ s : specA F ⟶ 𝒴.scheme,
    s ≫ (𝒴.scheme ↘ specA F) = 𝟙 (specA F) ∧
    ∀ a : (Ideal (𝓞 F))⁰, s ≫ (𝒴.lambda.psi a).asHom.left = s

end SmoothProjectiveSetup

/-! ### Section B.4.2: CM subfields, narrow ideal class group, and narrow Hilbert class field -/

section CMAndNarrowClass

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete §B.4.2, p. 611. A number field `F` contains a CM subfield if some subfield
`K ⊆ F` is a CM field (`NumberField.IsCMField K`, a totally imaginary quadratic extension of a
totally real field). -/
@[expose] def ContainsCMSubfield : Prop :=
  ∃ K : Subfield F, NumberField.IsCMField K

/-- Paper: Complete §B.4.2, p. 611. A number field with a real embedding contains no CM subfield. -/
theorem not_containsCMSubfield_of_exists_isReal
    (hreal : ∃ τ : InfinitePlace F, τ.IsReal) :
    ¬ ContainsCMSubfield F := by
  obtain ⟨τ, hτ⟩ := hreal
  rintro ⟨K, hK⟩
  exact (InfinitePlace.not_isReal_iff_isComplex.mpr
    (IsTotallyComplex.isComplex (τ.comap K.subtype))) (hτ.comap K.subtype)

/-- Paper: Complete §B.4.2, p. 611. The narrow ideal class group `Cl^+(F)` of `F`, i.e., the ray
class group `Cl_{1, R_F}(F)` at trivial finite modulus `(1)` and the set `Set.univ` of all real
places of `F`. -/
@[expose] def NarrowClassGroup : Type u :=
  RayClassGroup (1 : (Ideal (𝓞 F))⁰) (Set.univ : Set {τ : InfinitePlace F // τ.IsReal})

instance instCommGroupNarrowClassGroupAppendixB : CommGroup (NarrowClassGroup F) :=
  inferInstanceAs (CommGroup (RayClassGroup (1 : (Ideal (𝓞 F))⁰)
    (Set.univ : Set {τ : InfinitePlace F // τ.IsReal})))

/-- Paper: Complete §B.4.2, p. 611. The narrow Hilbert class field `F^+` of `F` inside `Ω`, i.e.,
the ray class field `F(𝔯)` where `𝔯` is the product of all real places of `F`. -/
@[expose] def narrowHilbertClassField (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] :
    IntermediateField F Ω :=
  rayClassFieldReal F Ω Set.univ

/-- Paper: Complete §B.4.2, p. 611. The canonical Artin reciprocity homomorphism
`Gal(F̄/F) →* Cl^+(F)`, obtained by composing `deligneRibetGaloisHom F Ω 1 Set.univ` with the
identification `DR(1, R_F)ˣ ≃ Cl^+(F)`. -/
@[expose] def narrowClassArtinHom (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] :
    Gal(Ω/F) →* NarrowClassGroup F :=
  ((exists_rayClassGroupEquivDeligneRibetUnits F 1 Set.univ).choose.symm.toMonoidHom).comp
    (deligneRibetGaloisHom F Ω 1 Set.univ)

/-- Paper: Complete §B.4.2, p. 611. The kernel of `Gal(F̄/F) →* Cl^+(F)` is the fixing subgroup
`Gal(F̄/F^+)` of the narrow Hilbert class field. -/
theorem narrowClassArtinHom_ker (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] :
    (narrowClassArtinHom F Ω).ker = (narrowHilbertClassField F Ω).fixingSubgroup := by
  let e := (exists_rayClassGroupEquivDeligneRibetUnits F 1 Set.univ).choose
  exact (MonoidHom.ker_comp_of_injective _ _ e.symm.injective).trans
    (existsUnique_deligneRibetGaloisHom F Ω 1 Set.univ).exists.choose_spec.1

/-- Paper: Complete §B.4.2, p. 611. Artin reciprocity for the narrow Hilbert class field:
`Gal(F^+/F) ≃ Cl^+(F)`. -/
theorem narrowHilbertClassField_galoisEquiv (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] :
    Nonempty (Gal((narrowHilbertClassField F Ω)/F) ≃* NarrowClassGroup F) := by
  have hH : IsSignedRayField 1 Set.univ (narrowHilbertClassField F Ω) :=
    rayClassField_spec F Ω 1 Set.univ
  obtain ⟨art, -, hsurj, hker⟩ := exists_isRayArtinMap (narrowHilbertClassField F Ω) hH
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective art hsurj)).symm⟩

end CMAndNarrowClass

/-! ### Continuous `ℓ`-adic Galois representations, cyclotomic character, Frobenius, and purity -/

section LAdicRepresentations

/-- Paper: Complete §B.4.1, p. 610, and §B.4.2, pp. 611–612. The `ℓ`-adic cyclotomic character
`χ_ℓ : Gal(Ω/F) →* ℚ_ℓˣ`, obtained by restricting Mathlib's `cyclotomicCharacter Ω ℓ` to
`Gal(Ω/F)` and embedding `ℤ_ℓˣ ↪ ℚ_ℓˣ`. -/
@[expose] def galoisCyclotomicChar (F Ω : Type u) [Field F] [Field Ω] [Algebra F Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] : Gal(Ω/F) →* ℚ_[ℓ]ˣ :=
  (Units.map (PadicInt.Coe.ringHom (p := ℓ)).toMonoidHom).comp
    ((cyclotomicCharacter Ω ℓ).comp (MulSemiringAction.toRingAut Gal(Ω/F) Ω))

/-- Paper: Complete §B.4.2, pp. 611–612. The `ℓ`-adic cyclotomic character `Gal(Ω/F) → ℚ_ℓ`
(and every integer power `χ_ℓ^r`) is continuous from the Krull topology to the `ℓ`-adic topology. -/
theorem galoisCyclotomicChar_pow_continuous (F Ω : Type u) [Field F] [Field Ω] [Algebra F Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (r : ℤ) :
    Continuous (fun σ : Gal(Ω/F) ↦ ((galoisCyclotomicChar F Ω ℓ σ ^ r : ℚ_[ℓ]ˣ) : ℚ_[ℓ])) := by
  have hmap : Continuous (Units.map (PadicInt.Coe.ringHom (p := ℓ)).toMonoidHom) :=
    Continuous.units_map _ continuous_subtypeVal
  have h : Continuous (galoisCyclotomicChar F Ω ℓ) :=
    hmap.comp (cyclotomicCharacter.continuous ℓ F Ω)
  exact Units.continuous_val.comp (h.zpow r)

/-- Paper: Complete §B.4.1, p. 610. An element `σ ∈ Gal(Ω/F)` is a geometric Frobenius at a prime
`Q` of `𝓞_Ω` lying over a finite prime `v` of `F` when `Q` is prime, lies over `v`, and `σ⁻¹` is
an arithmetic Frobenius at `Q` over `𝓞_F`. -/
@[expose] def IsGeomFrobAt (F Ω : Type u) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 Ω)) (σ : Gal(Ω/F)) : Prop :=
  Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧ (RingOfIntegers.mapAlgEquiv σ⁻¹).toAlgHom.IsArithFrobAt Q

/-- Paper: Complete §B.4.1, p. 610 (sign convention). At a prime `v ∤ ℓ`, geometric Frobenius at
`Q ∣ v` acts on `ℚ_ℓ(-1)` by multiplication by `q_v = #(𝓞_F / v)` (so `χ_ℓ(Frob_v)⁻¹ = q_v`). -/
theorem galoisCyclotomicChar_geomFrob (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}))
    (Q : Ideal (𝓞 Ω)) (σ : Gal(Ω/F)) (hσ : IsGeomFrobAt F Ω v Q σ) :
    ((galoisCyclotomicChar F Ω ℓ σ ^ (-1 : ℤ) : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) =
      (Ideal.absNorm v.asIdeal : ℚ_[ℓ]) := by
  obtain ⟨hQ, hover, hFrob⟩ := hσ
  have hℓ : (ℓ : 𝓞 Ω) ∉ Q := by
    intro h
    have hvℓ : (ℓ : 𝓞 F) ∈ v.asIdeal := by
      rwa [hover.over, Ideal.under_def, Ideal.mem_comap, map_natCast]
    have hp := Nat.prime_iff_prime_int.mp (Fact.out : ℓ.Prime)
    have hmax : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
        (fun e ↦ hp.ne_zero (Ideal.span_singleton_eq_bot.mp e))
    refine hv ⟨hmax.eq_of_le (v.isPrime.comap (algebraMap ℤ (𝓞 F))).ne_top ?_⟩
    exact (Ideal.span_singleton_le_iff_mem _).mpr (by
      rwa [Ideal.under_def, Ideal.mem_comap, map_natCast])
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : NeZero (ℓ : Ω) := ⟨Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero⟩
  have (n : ℕ) : HasEnoughRootsOfUnity Ω (ℓ ^ n) :=
    IsSepClosed.hasEnoughRootsOfUnity_pow Ω ℓ n
  -- The inverse is arithmetic Frobenius, so it raises every ℓ-power root to the norm.
  have hχ : (cyclotomicCharacter Ω ℓ (MulSemiringAction.toRingAut Gal(Ω/F) Ω σ⁻¹) :
      ℤ_[ℓ]) = Ideal.absNorm v.asIdeal := by
    apply TauCeti.coe_cyclotomicCharacter_eq_natCast (A := Ω) ℓ
    intro n t ht
    have hn : 0 < ℓ ^ n := pow_pos (Fact.out : ℓ.Prime).pos _
    let z : 𝓞 Ω := ⟨t, IsIntegral.of_pow hn (ht ▸ isIntegral_one)⟩
    have hz : z ^ ℓ ^ n = 1 := Subtype.ext ht
    have hnot : ((ℓ ^ n : ℕ) : 𝓞 Ω) ∉ Q := by
      rw [Nat.cast_pow]
      exact fun h ↦ hℓ (hQ.mem_of_pow_mem n h)
    have heq := hFrob.apply_of_pow_eq_one hz hnot
    have : Infinite (𝓞 F) := .of_injective _ Nat.cast_injective
    rw [← Ideal.absNorm_eq_natCard, ← hover.over] at heq
    exact congrArg (fun w : 𝓞 Ω ↦ (w : Ω)) heq
  rw [zpow_neg_one, ← map_inv]
  exact (congrArg (PadicInt.Coe.ringHom (p := ℓ)) hχ).trans (map_natCast _ _)

/-- Paper: Complete Theorem B.4.2.1, proof, p. 611. A character `ψ : Gal(Ω/F) → Lˣ` has the
`s`-th power of the norm as infinity type. For some finite modulus `𝔪`, its values on geometric
Frobenius elements at the primes `v ∤ 𝔪` extend to a multiplicative function `Φ` on nonzero
integral ideals, and `Φ((a)) = N(a)^s` for every nonzero integral ideal `(a)` with a totally
positive generator `a ≡ 1 mod 𝔪`. This is the condition on the algebraic Hecke character attached
to `ψ`. It does not assert that `ψ` differs from a Tate power by a character of finite order. -/
@[expose] def HasNormInfinityType (F Ω : Type u) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {L : Type*} [Field L] (ψ : Gal(Ω/F) →* Lˣ) (s : ℤ) : Prop :=
  ∃ (𝔪 : (Ideal (𝓞 F))⁰) (Φ : (Ideal (𝓞 F))⁰ →* L),
    (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔪.val →
      ∀ (Q : Ideal (𝓞 Ω)) (σ : Gal(Ω/F)), IsGeomFrobAt F Ω v Q σ →
        (ψ σ : L) = Φ (primeIdeal v)) ∧
    ∀ 𝔞 : (Ideal (𝓞 F))⁰,
      IsRayPrincipal 𝔪 (Set.univ : Set {τ : InfinitePlace F // τ.IsReal})
        (FractionalIdeal.mk0 F 𝔞) →
      Φ 𝔞 = (Ideal.absNorm 𝔞.val : L) ^ s

/-- Paper: Complete Theorem B.4.2.1, proof, p. 611. Witness for `HasNormInfinityType`: the
character `χ_ℓ^{-s}` of `ℚ_ℓ(-s)` has the `s`-th power of the norm as infinity type. -/
theorem hasNormInfinityType_cyclotomic (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (ℓ : ℕ) [Fact ℓ.Prime] (s : ℤ) :
    HasNormInfinityType F Ω (zpowGroupHom (-s) |>.comp (galoisCyclotomicChar F Ω ℓ)) s := by
  have hℓ : (Ideal.span {(ℓ : 𝓞 F)}) ≠ 0 :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  let Φ : (Ideal (𝓞 F))⁰ →* ℚ_[ℓ] :=
    { toFun := fun 𝔞 ↦ (Ideal.absNorm 𝔞.val : ℚ_[ℓ]) ^ s
      map_one' := by
        rw [OneMemClass.coe_one, map_one, Nat.cast_one, one_zpow]
      map_mul' := fun 𝔞 𝔟 ↦ by
        rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, mul_zpow] }
  refine ⟨⟨Ideal.span {(ℓ : 𝓞 F)}, mem_nonZeroDivisors_of_ne_zero hℓ⟩, Φ, ?_, fun _ _ ↦ rfl⟩
  intro v hv Q σ hσ
  have hvℓ : ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) := fun h ↦
    hv (Ideal.dvd_span_singleton.mpr (by
      simpa only [eq_intCast, Int.cast_natCast] using
        (Ideal.liesOver_span_iff v.isPrime.ne_top
          (Nat.prime_iff_prime_int.mp Fact.out)).mp h))
  have hχ := galoisCyclotomicChar_geomFrob F Ω ℓ v hvℓ Q σ hσ
  change ((galoisCyclotomicChar F Ω ℓ σ ^ (-s) : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) =
    (Ideal.absNorm v.asIdeal : ℚ_[ℓ]) ^ s
  rw [← hχ, ← Units.val_zpow_eq_zpow_val, ← zpow_mul, neg_one_mul]

/-- Paper: Complete §B.4.1, p. 610. A continuous finite-dimensional `ℚ_ℓ`-representation of
`G_F = Gal(Ω/F)` (with the Krull topology on `Gal(Ω/F)` and the unique Hausdorff `ℚ_ℓ`-vector
space topology on the finite-dimensional carrier). -/
structure LAdicGaloisRep (F Ω : Type u) [Field F] [Field Ω] [Algebra F Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] where
  /-- The underlying `ℚ_ℓ`-vector space. -/
  carrier : Type
  /-- Additive group structure on the carrier. -/
  addCommGroup : AddCommGroup carrier
  /-- `ℚ_ℓ`-module structure on the carrier. -/
  module : Module ℚ_[ℓ] carrier
  /-- Finite-dimensionality over `ℚ_ℓ`. -/
  finite : Module.Finite ℚ_[ℓ] carrier
  /-- Vector space topology on the carrier. -/
  topologicalSpace : TopologicalSpace carrier
  /-- Hausdorffness of the vector space topology. -/
  t2 : T2Space carrier
  /-- Continuity of addition and negation. -/
  isTopologicalAddGroup : IsTopologicalAddGroup carrier
  /-- Continuity of scalar multiplication by `ℚ_ℓ`. -/
  continuousSMul : ContinuousSMul ℚ_[ℓ] carrier
  /-- The Galois action `G_F →* GL_{ℚ_ℓ}(carrier)`. -/
  action : Gal(Ω/F) →* (carrier ≃ₗ[ℚ_[ℓ]] carrier)
  /-- Continuity of every orbit map `σ ↦ action σ x` (equivalent to continuity into `GL(carrier)`
  on a finite-dimensional `ℚ_ℓ`-vector space). -/
  continuous_orbit : ∀ x : carrier, Continuous (fun σ : Gal(Ω/F) ↦ action σ x)

attribute [instance] LAdicGaloisRep.addCommGroup LAdicGaloisRep.module LAdicGaloisRep.finite
  LAdicGaloisRep.topologicalSpace LAdicGaloisRep.t2 LAdicGaloisRep.isTopologicalAddGroup
  LAdicGaloisRep.continuousSMul

/-- Paper: Complete §B.4.2, p. 611. The `r`-th Tate twist `W(r)` of an `ℓ`-adic Galois
representation `W`, obtained by multiplying the action of `σ ∈ Gal(Ω/F)` by `χ_ℓ(σ)^r`.
With our convention (`χ_ℓ(Frob_v) = q_v⁻¹`), `W(r)` divides geometric Frobenius eigenvalues at
`v ∤ ℓ` by `q_v^r`, and `ℚ_ℓ(-1)` has geometric Frobenius eigenvalue `q_v`. -/
@[expose] def LAdicGaloisRep.twist {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ρ : LAdicGaloisRep F Ω ℓ) (r : ℤ) : LAdicGaloisRep F Ω ℓ where
  carrier := ρ.carrier
  addCommGroup := ρ.addCommGroup
  module := ρ.module
  finite := ρ.finite
  topologicalSpace := ρ.topologicalSpace
  t2 := ρ.t2
  isTopologicalAddGroup := ρ.isTopologicalAddGroup
  continuousSMul := ρ.continuousSMul
  action :=
    { toFun := fun σ ↦
        (LinearEquiv.smulOfUnit (R := ℚ_[ℓ]) (M := ρ.carrier)
          (galoisCyclotomicChar F Ω ℓ σ ^ r)) * ρ.action σ
      map_one' := by
        ext x
        change ((galoisCyclotomicChar F Ω ℓ 1 ^ r : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) • ρ.action 1 x = x
        rw [map_one, one_zpow, Units.val_one, one_smul, map_one]
        rfl
      map_mul' := fun σ τ ↦ by
        ext x
        change ((galoisCyclotomicChar F Ω ℓ (σ * τ) ^ r : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) •
            ρ.action (σ * τ) x =
          ((galoisCyclotomicChar F Ω ℓ σ ^ r : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) •
            ρ.action σ (((galoisCyclotomicChar F Ω ℓ τ ^ r : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) •
              ρ.action τ x)
        rw [map_mul, map_mul, mul_zpow, Units.val_mul, map_smul, mul_apply_eq_comp, mul_smul] }
  continuous_orbit := fun x ↦ by
    change Continuous (fun σ : Gal(Ω/F) ↦
      ((galoisCyclotomicChar F Ω ℓ σ ^ r : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) • ρ.action σ x)
    exact (galoisCyclotomicChar_pow_continuous F Ω ℓ r).smul (ρ.continuous_orbit x)

/-- Paper: Complete §B.4.2, p. 611. Characterizing lemma: the action of `σ` on `ρ.twist r`
multiplies `ρ.action σ x` by `χ_ℓ(σ)^r`. -/
theorem LAdicGaloisRep.twist_action_apply {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ρ : LAdicGaloisRep F Ω ℓ) (r : ℤ) (σ : Gal(Ω/F)) (x : ρ.carrier) :
    (ρ.twist r).action σ x =
      ((galoisCyclotomicChar F Ω ℓ σ ^ r : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) • ρ.action σ x :=
  rfl

/-- Paper: Complete §B.4.2, p. 612. The `ℚ_ℓ`-subspace `W^H` of vectors fixed by a subgroup
`H ≤ Gal(Ω/F)`. -/
@[expose] def LAdicGaloisRep.fixedSubspace {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ρ : LAdicGaloisRep F Ω ℓ) (H : Subgroup Gal(Ω/F)) :
    Submodule ℚ_[ℓ] ρ.carrier where
  carrier := { x | ∀ σ ∈ H, ρ.action σ x = x }
  add_mem' {x y} hx hy σ hσ := by rw [map_add, hx σ hσ, hy σ hσ]
  zero_mem' σ _ := map_zero _
  smul_mem' c {x} hx σ hσ := by rw [map_smul, hx σ hσ]

/-- Paper: Complete §B.4.2, p. 612. Characterizing lemma: membership in `W^H`. -/
theorem LAdicGaloisRep.mem_fixedSubspace_iff {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ρ : LAdicGaloisRep F Ω ℓ) (H : Subgroup Gal(Ω/F)) (x : ρ.carrier) :
    x ∈ ρ.fixedSubspace H ↔ ∀ σ ∈ H, ρ.action σ x = x :=
  Iff.rfl

/-- Paper: Complete Proposition B.4.1.1, p. 610. An `ℓ`-adic Galois representation has abelian
image when any two elements of `Gal(Ω/F)` act by commuting automorphisms. -/
@[expose] def IsAbelianRep {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ρ : LAdicGaloisRep F Ω ℓ) : Prop :=
  ∀ σ τ : Gal(Ω/F), ρ.action σ * ρ.action τ = ρ.action τ * ρ.action σ

/-- Paper: Complete §B.4.1–§B.4.2, pp. 610–612. An `ℓ`-adic Galois representation `ρ` is
unramified at a finite prime `v` of `F` when the inertia subgroup of every prime `Q` of `𝓞_Ω`
lying over `v` acts trivially on `ρ`. -/
@[expose] def IsUnramifiedAt (F Ω : Type u) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (v : HeightOneSpectrum (𝓞 F)) (ρ : LAdicGaloisRep F Ω ℓ) : Prop :=
  ∀ (Q : Ideal (𝓞 Ω)), Q.IsPrime → Q.LiesOver v.asIdeal →
    ∀ σ : Gal(Ω/F), (∀ x : 𝓞 Ω, RingOfIntegers.mapAlgEquiv σ x - x ∈ Q) → ρ.action σ = 1

/-- Paper: Complete Proposition B.4.1.1, p. 610. A `ℚ_ℓ`-linear endomorphism `T` of a
finite-dimensional `ℚ_ℓ`-vector space is pure of weight `i` relative to `q` when its
characteristic roots have absolute value `q^(i/2)` under every embedding of the coefficient field
into `ℂ`. -/
@[expose] def IsPureOfWeight {ℓ : ℕ} [Fact ℓ.Prime] {W : Type*} [AddCommGroup W]
    [Module ℚ_[ℓ] W] [Module.Finite ℚ_[ℓ] W] (q : ℕ) (i : ℕ) (T : W →ₗ[ℚ_[ℓ]] W) : Prop :=
  ∀ (j : ℚ_[ℓ] →+* ℂ) (z : ℂ), ((LinearMap.charpoly T).map j).IsRoot z →
    ‖z‖ = (q : ℝ) ^ ((i : ℝ) / 2)

/-- Paper: Complete Theorem B.4.2.1, p. 611. An `ℓ`-adic Galois representation `W` factors through
the narrow ideal class group `Cl^+(F)` when its `Gal(Ω/F)`-action factors through the narrow-class
Artin reciprocity homomorphism `Gal(Ω/F) →* Cl^+(F)`. -/
@[expose] def FactorsThroughNarrowClassGroup (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : LAdicGaloisRep F Ω ℓ) : Prop :=
  ∃ φ : NarrowClassGroup F →* (ρ.carrier ≃ₗ[ℚ_[ℓ]] ρ.carrier),
    ∀ σ : Gal(Ω/F), ρ.action σ = φ (narrowClassArtinHom F Ω σ)

section NarrowArtinSurjectivity

/-- Restriction to the narrow Hilbert class field identifies the Artin image's order. -/
private theorem narrowClassArtinHom_surjective (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] :
    Function.Surjective (narrowClassArtinHom F Ω) := by
  let H := narrowHilbertClassField F Ω
  let χ := narrowClassArtinHom F Ω
  have hH : IsSignedRayField 1 Set.univ H := rayClassField_spec F Ω 1 Set.univ
  have : FiniteDimensional F H := hH.1
  have : IsAbelianGalois F H := hH.2.1
  obtain ⟨e⟩ : Nonempty (Gal(H/F) ≃* NarrowClassGroup F) :=
    narrowHilbertClassField_galoisEquiv F Ω
  have : Finite (NarrowClassGroup F) := Finite.of_equiv _ e.toEquiv
  let r : Gal(Ω/F) →* Gal(H/F) := AlgEquiv.restrictNormalHom H
  have hk : χ.ker = r.ker :=
    (narrowClassArtinHom_ker F Ω).trans H.restrictNormalHom_ker.symm
  let restriction := QuotientGroup.liftEquiv χ.ker
    (AlgEquiv.restrictNormalHom_surjective Ω (K₁ := H)) hk
  let imageIso := (QuotientGroup.quotientKerEquivRange χ).symm.trans (restriction.trans e)
  exact MonoidHom.range_eq_top.mp (χ.range.eq_top_of_card_eq (Nat.card_congr imageIso.toEquiv))

end NarrowArtinSurjectivity

/-- Paper: Complete Theorem B.4.2.1, p. 611. Factoring through `Cl^+(F)` is equivalent to being
trivial on the Galois group `Gal(F̄/F^+)` of the narrow Hilbert class field. -/
theorem factorsThroughNarrowClassGroup_iff_fixingSubgroup_le_ker
    (F Ω : Type u) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ρ : LAdicGaloisRep F Ω ℓ) :
    FactorsThroughNarrowClassGroup F Ω ρ ↔
      (narrowHilbertClassField F Ω).fixingSubgroup ≤ ρ.action.ker := by
  rw [← narrowClassArtinHom_ker F Ω]
  constructor
  · rintro ⟨φ, hφ⟩ σ hσ
    exact MonoidHom.mem_ker.mpr (by rw [hφ, MonoidHom.mem_ker.mp hσ, map_one])
  · intro h
    let χ := narrowClassArtinHom F Ω
    let e := QuotientGroup.quotientKerEquivOfSurjective χ (narrowClassArtinHom_surjective F Ω)
    let lift := QuotientGroup.lift χ.ker ρ.action h
    refine ⟨lift.comp e.symm.toMonoidHom, fun σ ↦ ?_⟩
    have he : e (QuotientGroup.mk σ) = χ σ := rfl
    change ρ.action σ = lift (e.symm (χ σ))
    rw [← he, e.symm_apply_apply]
    rfl

end LAdicRepresentations

/-! ### `p`-adic Hodge theory and cohomological realization interfaces -/

section CohomologyStructures

/-- Paper: Complete §B.4.2, proof of Theorem B.4.2.1, pp. 611–612. Interface packaging the local
`p`-adic Hodge theory at places `w ∣ ℓ` of `F` for continuous `ℚ_ℓ`-representations of `Gal(Ω/F)`:
de Rham and crystalline predicates, Hodge–Tate weight multiplicities, Sen's inertia criterion
combined with crystalline potentially unramified ⇒ unramified ([Sen, Cor. to Thm. 11],
[CT, App. A.1.2 (2)]), and subquotient closure + Serre local algebraicity + Weil–Artin
([CT, App. A.1.1], [Ser, Ch. III, §§1–2], [Weil, pp. 3–4, (4)], [MP, §4]). -/
structure PadicHodgeTheory (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (ℓ : ℕ) [Fact ℓ.Prime] where
  /-- Local de Rham property at a prime `w ∣ ℓ`. -/
  IsDeRhamAt : ∀ (w : HeightOneSpectrum (𝓞 F)),
    w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) → LAdicGaloisRep F Ω ℓ → Prop
  /-- Local crystalline property at a prime `w ∣ ℓ`. -/
  IsCrystallineAt : ∀ (w : HeightOneSpectrum (𝓞 F)),
    w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) → LAdicGaloisRep F Ω ℓ → Prop
  /-- Multiplicity of Hodge–Tate weight `k ∈ ℤ` at `w ∣ ℓ` (with `ℚ_ℓ(-r)` of weight `r`). -/
  htWeightMult : ∀ (w : HeightOneSpectrum (𝓞 F)),
    w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) → LAdicGaloisRep F Ω ℓ → ℤ → ℕ
  /-- Every crystalline representation at `w ∣ ℓ` is de Rham at `w`. -/
  crystalline_imp_deRham : ∀ (w : HeightOneSpectrum (𝓞 F))
    (hw : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})) (ρ : LAdicGaloisRep F Ω ℓ),
    IsCrystallineAt w hw ρ → IsDeRhamAt w hw ρ
  /-- Tate twists preserve crystallinity at `w ∣ ℓ`. -/
  crystalline_twist : ∀ (w : HeightOneSpectrum (𝓞 F))
    (hw : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})) (ρ : LAdicGaloisRep F Ω ℓ) (r : ℤ),
    IsCrystallineAt w hw ρ → IsCrystallineAt w hw (ρ.twist r)
  /-- Twisting by `χ_ℓ^r` shifts Hodge–Tate weights by `-r`: weight `k` of `ρ(r)` is weight `k + r`
  of `ρ`. -/
  htWeightMult_twist : ∀ (w : HeightOneSpectrum (𝓞 F))
    (hw : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})) (ρ : LAdicGaloisRep F Ω ℓ) (r k : ℤ),
    IsDeRhamAt w hw ρ → htWeightMult w hw (ρ.twist r) k = htWeightMult w hw ρ (k + r)
  /-- Only finitely many integers occur as Hodge–Tate weights of a de Rham representation. -/
  htWeightMult_finiteSupport : ∀ (w : HeightOneSpectrum (𝓞 F))
    (hw : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})) (ρ : LAdicGaloisRep F Ω ℓ),
    IsDeRhamAt w hw ρ → (Function.support (htWeightMult w hw ρ)).Finite
  /-- Hodge–Tate weight multiplicities of a de Rham representation sum to its `ℚ_ℓ`-dimension. -/
  htWeightMult_sum : ∀ (w : HeightOneSpectrum (𝓞 F))
    (hw : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})) (ρ : LAdicGaloisRep F Ω ℓ),
    IsDeRhamAt w hw ρ → ∑ᶠ k : ℤ, htWeightMult w hw ρ k = Module.finrank ℚ_[ℓ] ρ.carrier
  /-- Interface assumption using [Sen, Corollary to Theorem 11] and [CT, Appendix A.1.2, (2)]. A crystalline
  representation at `w ∣ ℓ` whose Hodge–Tate weights are all zero is unramified at `w`. -/
  crystalline_weight_zero_unramified : ∀ (w : HeightOneSpectrum (𝓞 F))
    (hw : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})) (ρ : LAdicGaloisRep F Ω ℓ),
    IsCrystallineAt w hw ρ → (∀ k : ℤ, k ≠ 0 → htWeightMult w hw ρ k = 0) →
    IsUnramifiedAt F Ω w ρ
  /-- Interface assumption using [CT, Appendix A.1.1], [Ser, Ch. III, §1.2 and §§2.1–2.3],
  [Weil, pp. 3–4, (4)], and [MP, §4, p. 15]. When `F` contains no CM subfield, any continuous
  abelian `ℚ_ℓ`-representation of `Gal(Ω/F)` that is de Rham at all `w ∣ ℓ` has, over a finite
  extension `L / ℚ_ℓ`, continuous character constituents `ψ_j`. Each `ψ_j` is locally algebraic,
  and the infinity type of its algebraic Hecke character is an integral power `s_j` of the norm.
  The `s_j` realize the Hodge–Tate weight multiplicities at every `w ∣ ℓ`. The finite order of
  `ψ_j · χ_ℓ^{s_j}` is not part of this input. It is proved in
  `PadicHodgeTheory.abelian_deRham_noCM_constituents`. -/
  abelian_deRham_noCM_normInfinityType :
    ¬ ContainsCMSubfield F → ∀ (ρ : LAdicGaloisRep F Ω ℓ),
      IsAbelianRep ρ →
      (∀ (w : HeightOneSpectrum (𝓞 F)) (hw : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})),
        IsDeRhamAt w hw ρ) →
      ∃ (L : Type) (_ : NormedField L) (_ : NormedAlgebra ℚ_[ℓ] L)
        (_ : FiniteDimensional ℚ_[ℓ] L)
        (s : Fin (Module.finrank ℚ_[ℓ] ρ.carrier) → ℤ)
        (ψ : Fin (Module.finrank ℚ_[ℓ] ρ.carrier) → (Gal(Ω/F) →* Lˣ)),
        (∀ j, Continuous fun σ : Gal(Ω/F) ↦ (ψ j σ : L)) ∧
        (∀ j, HasNormInfinityType F Ω (ψ j) (s j)) ∧
        (∀ σ : Gal(Ω/F),
          (LinearMap.charpoly (ρ.action σ).toLinearMap).map (algebraMap ℚ_[ℓ] L) =
            ∏ j : Fin (Module.finrank ℚ_[ℓ] ρ.carrier),
              (Polynomial.X - Polynomial.C (ψ j σ : L))) ∧
        (∀ (w : HeightOneSpectrum (𝓞 F)) (hw : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}))
          (k : ℤ), htWeightMult w hw ρ k = (Finset.univ.filter fun j ↦ s j = k).card)

/-- Paper: Complete §§B.4.1–B.4.2, pp. 610–612. Abstract cohomological comparison data for
the deductions in §B.4. The fields are premises for these deductions. The geometric realization
relates them to the actual fibres, cohomology theories and maps. -/
structure CohomologyRealization (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (PHT : PadicHodgeTheory F Ω ℓ) (𝒳 : SmoothProjectiveFullLambdaScheme F) where
  /-- `V_ℓ^i = H^i_ét(V, ℚ_ℓ)` as a continuous `ℓ`-adic Galois representation of `Gal(Ω/F)`. -/
  etaleCoh : ℕ → LAdicGaloisRep F Ω ℓ
  /-- Contravariant pullback `ψ_𝔞^*` on `V_ℓ^i` induced by the lift `ψ_𝔞`. -/
  psiPullback : ∀ (i : ℕ), (Ideal (𝓞 F))⁰ →
    (etaleCoh i).carrier →ₗ[ℚ_[ℓ]] (etaleCoh i).carrier
  /-- Functoriality at the unit ideal: `ψ_1^* = id`. -/
  psiPullback_one : ∀ i : ℕ, psiPullback i 1 = LinearMap.id
  /-- Contravariant functoriality: `ψ_{𝔞𝔟}^* = ψ_𝔟^* ∘ ψ_𝔞^*`. -/
  psiPullback_mul : ∀ (i : ℕ) (a b : (Ideal (𝓞 F))⁰),
    psiPullback i (a * b) = (psiPullback i b).comp (psiPullback i a)
  /-- Since `ψ_𝔞` is defined over `F`, `ψ_𝔞^*` commutes with the entire Galois group `Gal(Ω/F)`. -/
  psiPullback_galois_comm : ∀ (i : ℕ) (a : (Ideal (𝓞 F))⁰) (σ : Gal(Ω/F))
    (x : (etaleCoh i).carrier),
    (etaleCoh i).action σ (psiPullback i a x) = psiPullback i a ((etaleCoh i).action σ x)
  /-- Special-fibre étale cohomology `H^i_ét(𝒳_{k̄_v}, ℚ_ℓ)`. -/
  specialCoh : HeightOneSpectrum (𝓞 F) → ℕ → Type
  /-- Additive group structure on `H^i_ét(𝒳_{k̄_v}, ℚ_ℓ)`. -/
  specialCoh_addCommGroup : ∀ v i, AddCommGroup (specialCoh v i)
  /-- `ℚ_ℓ`-module structure on `H^i_ét(𝒳_{k̄_v}, ℚ_ℓ)`. -/
  specialCoh_module : ∀ v i, @Module ℚ_[ℓ] (specialCoh v i) _ (specialCoh_addCommGroup v i).toAddCommMonoid
  /-- Finite-dimensionality of `H^i_ét(𝒳_{k̄_v}, ℚ_ℓ)`. -/
  specialCoh_finite : ∀ v i,
    letI := specialCoh_addCommGroup v i
    letI := specialCoh_module v i
    Module.Finite ℚ_[ℓ] (specialCoh v i)
  /-- Contravariant pullback `g^*` on `H^i_ét(𝒳_{k̄_v}, ℚ_ℓ)` along an endomorphism `g` of the
  geometric special fibre, as a scheme. It need not be `k̄_v`-linear. -/
  specialPullback : ∀ (v : HeightOneSpectrum (𝓞 F)) (i : ℕ),
    letI := specialCoh_addCommGroup v i
    letI := specialCoh_module v i
    (geomSpecialFiber F 𝒳.scheme v ⟶ geomSpecialFiber F 𝒳.scheme v) →
      (specialCoh v i →ₗ[ℚ_[ℓ]] specialCoh v i)
  /-- Functoriality on the special fibre: `id^* = id`. -/
  specialPullback_id : ∀ v i, specialPullback v i (𝟙 _) = LinearMap.id
  /-- Contravariant functoriality on the special fibre: `(g ∘ f)^* = f^* ∘ g^*`. -/
  specialPullback_comp : ∀ v i (f g : geomSpecialFiber F 𝒳.scheme v ⟶ geomSpecialFiber F 𝒳.scheme v),
    letI := specialCoh_addCommGroup v i
    letI := specialCoh_module v i
    specialPullback v i (f ≫ g) = (specialPullback v i f).comp (specialPullback v i g)
  /-- The absolute `q_v`-power Frobenius of `𝒳_{k̄_v}` acts as the identity on étale cohomology
  (Stacks Tag 03SP). -/
  specialPullback_absoluteFrobenius : ∀ v i
    (g : geomSpecialFiber F 𝒳.scheme v ⟶ geomSpecialFiber F 𝒳.scheme v),
    IsPowerFrobenius (Ideal.absNorm v.asIdeal) g → specialPullback v i g = LinearMap.id
  /-- The operator `(Frob_{q_v})^*` on `H^i_ét(𝒳_{k̄_v}, ℚ_ℓ)`. -/
  specialFrob : ∀ v i,
    letI := specialCoh_addCommGroup v i
    letI := specialCoh_module v i
    specialCoh v i →ₗ[ℚ_[ℓ]] specialCoh v i
  /-- `(Frob_{q_v})^*` is pullback along `f × id`, where `f` is the `k_v`-linear `q_v`-power
  Frobenius of the `v`-fibre. The lift `ψ_v` does not occur here. -/
  specialFrob_eq_pullback : ∀ (v : HeightOneSpectrum (𝓞 F)) (i : ℕ)
    (f : residueFiber F 𝒳.scheme v ⟶ residueFiber F 𝒳.scheme v)
    (hf : f ≫ (show residueFiber F 𝒳.scheme v ⟶ specResidue F v from
        pullback.snd (𝒳.scheme ↘ specA F) (specResidueToSpecA F v)) =
      (show residueFiber F 𝒳.scheme v ⟶ specResidue F v from
        pullback.snd (𝒳.scheme ↘ specA F) (specResidueToSpecA F v))),
    IsPowerFrobenius (Ideal.absNorm v.asIdeal) f →
      specialFrob v i = specialPullback v i (geomSpecialFiberEndo F v f hf)
  /-- Smooth proper base change ([SGA4, Exp. XVI, Cor. 2.2]): `V_ℓ^i` is unramified at every
  finite prime `v ∤ ℓ`. -/
  unramified_away_from_ell : ∀ (i : ℕ) (v : HeightOneSpectrum (𝓞 F)),
    ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) → IsUnramifiedAt F Ω v (etaleCoh i)
  /-- Smooth proper base change ([SGA4, Exp. XVI, Cor. 2.2]): for `v ∤ ℓ`, the choice of a prime
  `Q ∣ v` of `𝓞_Ω` gives a specialization isomorphism `sp : V_ℓ^i ≃ H^i_ét(𝒳_{k̄_v}, ℚ_ℓ)`. -/
  specializationIso : ∀ (i : ℕ) (v : HeightOneSpectrum (𝓞 F)),
    ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) →
    ∀ (Q : Ideal (𝓞 Ω)), Q.IsPrime → Q.LiesOver v.asIdeal →
      letI := specialCoh_addCommGroup v i
      letI := specialCoh_module v i
      (etaleCoh i).carrier ≃ₗ[ℚ_[ℓ]] specialCoh v i
  /-- Functoriality of specialization for endomorphisms of the model: for every nonzero ideal `𝔞`,
  `sp` carries `ψ_𝔞^*` on the generic fibre to the pullback along the reduction of `ψ_𝔞` modulo
  `v`, extended to `k̄_v`. That the reduction of `ψ_v` is Frobenius is not assumed here. -/
  specializationIso_psiPullback : ∀ (i : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (hv : ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}))
    (Q : Ideal (𝓞 Ω)) (hQ : Q.IsPrime) (hQv : Q.LiesOver v.asIdeal)
    (𝔞 : (Ideal (𝓞 F))⁰) (x : (etaleCoh i).carrier),
    specializationIso i v hv Q hQ hQv (psiPullback i 𝔞 x) =
      specialPullback v i (geomSpecialFiberLift F (𝒳.lambda.psi 𝔞) v)
        (specializationIso i v hv Q hQ hQv x)
  /-- Galois equivariance of specialization: `sp` carries a geometric Frobenius at `Q` to the
  action of the geometric Frobenius of `k̄_v / k_v`, i.e., to pullback along its Galois map on
  `𝒳_{k̄_v}`. Neither `ψ_v` nor `(Frob_{q_v})^*` occurs here. -/
  specializationIso_galois : ∀ (i : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (hv : ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}))
    (Q : Ideal (𝓞 Ω)) (σ : Gal(Ω/F)) (hσ : IsGeomFrobAt F Ω v Q σ)
    (g : geomSpecialFiber F 𝒳.scheme v ⟶ geomSpecialFiber F 𝒳.scheme v),
    IsGeomFrobGaloisMap F 𝒳.scheme v g → ∀ x : (etaleCoh i).carrier,
      specializationIso i v hv Q hσ.1 hσ.2.1 ((etaleCoh i).action σ x) =
        specialPullback v i g (specializationIso i v hv Q hσ.1 hσ.2.1 x)
  /-- Deligne's purity theorem ([Del2, Theorem 1.6]) on the smooth proper `v`-fibre: for `v ∤ ℓ`,
  `(Frob_{q_v})^*` on `H^i_ét(𝒳_{k̄_v}, ℚ_ℓ)` is pure of weight `i` relative to `q_v`. -/
  specialFrob_pure : ∀ (i : ℕ) (v : HeightOneSpectrum (𝓞 F)),
    ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) →
    letI := specialCoh_addCommGroup v i
    letI := specialCoh_module v i
    letI := specialCoh_finite v i
    IsPureOfWeight (Ideal.absNorm v.asIdeal) i (specialFrob v i)
  /-- Smooth proper crystalline comparison ([BMS1, Theorem 1.1(i)]): at every prime `w ∣ ℓ`,
  `V_ℓ^i` is crystalline (hence de Rham). -/
  crystalline_at_ell : ∀ (i : ℕ) (w : HeightOneSpectrum (𝓞 F))
    (hw : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})),
    PHT.IsCrystallineAt w hw (etaleCoh i)
  /-- The Hodge numbers `h^{a,b}(V_ℂ) = dim_ℂ H^b(V_ℂ, Ω^a)`. -/
  hodgeNumber : ℕ → ℕ → ℕ
  /-- Hodge symmetry: `h^{a,b}(V_ℂ) = h^{b,a}(V_ℂ)`. -/
  hodge_symmetry : ∀ a b : ℕ, hodgeNumber a b = hodgeNumber b a
  /-- Hodge–Tate decomposition ([Fal1, Ch. III, Thm. 4.1], [Sch1, Cor. 1.8]): for `w ∣ ℓ`, the
  Hodge–Tate weight multiplicity of `k ∈ ℤ` in `V_ℓ^i` equals `h^{k, i - k}(V_ℂ)` when
  `0 ≤ k ≤ i` and `0` otherwise. -/
  htWeightMult_eq_hodgeNumber : ∀ (i : ℕ) (w : HeightOneSpectrum (𝓞 F))
    (hw : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})) (k : ℤ),
    PHT.htWeightMult w hw (etaleCoh i) k =
      if 0 ≤ k ∧ k ≤ (i : ℤ) then hodgeNumber k.toNat (i - k.toNat) else 0
  /-- Rational Betti cohomology `H^i_B(V_ℂ, ℚ)`. -/
  bettiCoh : ℕ → Type
  /-- Additive group structure on `H^i_B(V_ℂ, ℚ)`. -/
  bettiCoh_addCommGroup : ∀ i, AddCommGroup (bettiCoh i)
  /-- `ℚ`-vector space structure on `H^i_B(V_ℂ, ℚ)`. -/
  bettiCoh_module : ∀ i, @Module ℚ (bettiCoh i) _ (bettiCoh_addCommGroup i).toAddCommMonoid
  /-- Finite-dimensionality of `H^i_B(V_ℂ, ℚ)`. -/
  bettiCoh_finite : ∀ i,
    letI := bettiCoh_addCommGroup i
    letI := bettiCoh_module i
    Module.Finite ℚ (bettiCoh i)
  /-- Betti–étale comparison isomorphism `H^i_B(V_ℂ, ℚ) ⊗_ℚ ℚ_ℓ ≃ V_ℓ^i`
  ([SGA4, Exp. XVI, Theorem 4.1]). -/
  bettiEtaleIso : ∀ i,
    letI := bettiCoh_addCommGroup i
    letI := bettiCoh_module i
    (ℚ_[ℓ] ⊗[ℚ] bettiCoh i) ≃ₗ[ℚ_[ℓ]] (etaleCoh i).carrier
  /-- Rational Chow group `CH^r(𝒳_K) ⊗_ℤ ℚ` for an intermediate field `F ⊆ K ⊆ Ω`. -/
  chowGroup : IntermediateField F Ω → ℕ → Type
  /-- Additive group structure on `CH^r(𝒳_K)_ℚ`. -/
  chowGroup_addCommGroup : ∀ K r, AddCommGroup (chowGroup K r)
  /-- `ℚ`-vector space structure on `CH^r(𝒳_K)_ℚ`. -/
  chowGroup_module : ∀ K r, @Module ℚ (chowGroup K r) _ (chowGroup_addCommGroup K r).toAddCommMonoid
  /-- Rational Betti cycle class map from the Chow group over each intermediate field. -/
  cycleMapBetti : ∀ K r,
    letI := chowGroup_addCommGroup K r
    letI := chowGroup_module K r
    letI := bettiCoh_addCommGroup (2 * r)
    letI := bettiCoh_module (2 * r)
    chowGroup K r →ₗ[ℚ] bettiCoh (2 * r)
  /-- `ℓ`-adic cycle class map
  `cl_ℓ^r : CH^r(𝒳_{F^+}) ⊗_ℤ ℚ_ℓ → H^{2r}_ét(V, ℚ_ℓ(r))^{G_{F^+}}`. -/
  cycleMapEtale : ∀ r,
    letI := chowGroup_addCommGroup (narrowHilbertClassField F Ω) r
    letI := chowGroup_module (narrowHilbertClassField F Ω) r
    (ℚ_[ℓ] ⊗[ℚ] chowGroup (narrowHilbertClassField F Ω) r) →ₗ[ℚ_[ℓ]]
      ((etaleCoh (2 * r)).twist r).fixedSubspace (narrowHilbertClassField F Ω).fixingSubgroup
  /-- Compatibility of the Betti–étale comparison with cycle classes
  ([SGA4, Exp. XVI, Theorem 4.1], [MaP, §9.1]). -/
  bettiEtale_cycleMap_compat : ∀ (r : ℕ),
    letI := chowGroup_addCommGroup (narrowHilbertClassField F Ω) r
    letI := chowGroup_module (narrowHilbertClassField F Ω) r
    letI := bettiCoh_addCommGroup (2 * r)
    letI := bettiCoh_module (2 * r)
    ∀ z : chowGroup (narrowHilbertClassField F Ω) r,
      bettiEtaleIso (2 * r) ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] cycleMapBetti (narrowHilbertClassField F Ω) r z) =
        (cycleMapEtale r ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] z)).val
  /-- Rational divisor classes over every intermediate field have Hodge type `(1,1)`, so their
  span has dimension at most `h^{1,1}(V_ℂ)`. When `h^{0,2}(V_ℂ) = 0`, divisor classes over
  `Ω` span degree-two Betti cohomology by Lefschetz `(1,1)`, GAGA ([SGA1, Exp. XII, Thm. 4.4]),
  and Néron–Severi invariance ([MaP, Prop. 3.1]). -/
  lefschetz_divisors :
    letI := bettiCoh_addCommGroup 2
    letI := bettiCoh_module 2
    (∀ K : IntermediateField F Ω,
      letI := chowGroup_addCommGroup K 1
      letI := chowGroup_module K 1
      Module.finrank ℚ (LinearMap.range (cycleMapBetti K 1)) ≤ hodgeNumber 1 1) ∧
    (letI := chowGroup_addCommGroup ⊤ 1
     letI := chowGroup_module ⊤ 1
     hodgeNumber 0 2 = 0 → Function.Surjective (cycleMapBetti ⊤ 1))
  /-- Paper: Complete Example B.4.2.2, p. 612. Finite Galois descent of rational cycles supplies a
  cycle over `K` whose class is the sum of conjugates of the class over `Ω` under representatives
  of a finite Galois quotient of `Gal(Ω/K)`. The equality is taken in the étale realization. -/
  cycleMapBetti_transfer : ∀ (K : IntermediateField F Ω) (r : ℕ),
    letI := bettiCoh_addCommGroup (2 * r)
    letI := bettiCoh_module (2 * r)
    letI := chowGroup_addCommGroup K r
    letI := chowGroup_module K r
    letI := chowGroup_addCommGroup ⊤ r
    letI := chowGroup_module ⊤ r
    ∀ z : chowGroup ⊤ r, ∃ (S : Finset Gal(Ω/F)) (w : chowGroup K r),
      S.Nonempty ∧ (∀ σ ∈ S, σ ∈ K.fixingSubgroup) ∧
      bettiEtaleIso (2 * r) ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] cycleMapBetti K r w) =
        ∑ σ ∈ S, ((etaleCoh (2 * r)).twist r).action σ
          (bettiEtaleIso (2 * r) ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] cycleMapBetti ⊤ r z))

attribute [instance] CohomologyRealization.specialCoh_addCommGroup
  CohomologyRealization.specialCoh_module CohomologyRealization.specialCoh_finite
  CohomologyRealization.bettiCoh_addCommGroup CohomologyRealization.bettiCoh_module
  CohomologyRealization.bettiCoh_finite CohomologyRealization.chowGroup_addCommGroup
  CohomologyRealization.chowGroup_module

section SpecialFibreOperators

variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
variable {ℓ : ℕ} [Fact ℓ.Prime] {PHT : PadicHodgeTheory F Ω ℓ}
variable {𝒳 : SmoothProjectiveFullLambdaScheme F}

/-- Paper: Complete §B.4.1 and (B.4.1.2), p. 610. Since `ψ_v` reduces to the `q_v`-power Frobenius
on the `v`-fibre (the full `Λ` condition), the pullback along its reduction is `(Frob_{q_v})^*`.
Deviation: Uses the accepted stand-in `CohomologyRealization` (`Masullo.AppendixB.CohomologyRealization`, Ruling C) axiomatizing rational Betti, étale, and de Rham realizations with their comparison isomorphisms and Hodge filtration rather than constructing them natively for algebraic varieties. -/
theorem CohomologyRealization.specialPullback_lift_eq_specialFrob
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳) (v : HeightOneSpectrum (𝓞 F)) (i : ℕ) :
    coh.specialPullback v i (geomSpecialFiberLift F (𝒳.lambda.psi (primeIdeal v)) v) =
      coh.specialFrob v i :=
  (coh.specialFrob_eq_pullback v i _ (residueFiberEndo_comp_snd F _ v)
    (𝒳.lambda.frobenius v)).symm

/-- Paper: Complete Proposition B.4.1.1, proof, p. 610. The bottom arrow `(Frob_{q_v})^*` of
(B.4.1.2) acts as geometric Frobenius on `H^i_ét(𝒳_{k̄_v}, ℚ_ℓ)`.
Deviation: Uses the accepted stand-in `CohomologyRealization` (`Masullo.AppendixB.CohomologyRealization`, Ruling C) axiomatizing rational Betti, étale, and de Rham realizations with their comparison isomorphisms and Hodge filtration rather than constructing them natively for algebraic varieties. -/
theorem CohomologyRealization.specialPullback_geomFrob_eq_specialFrob
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳) (v : HeightOneSpectrum (𝓞 F)) (i : ℕ)
    {g : geomSpecialFiber F 𝒳.scheme v ⟶ geomSpecialFiber F 𝒳.scheme v}
    (hg : IsGeomFrobGaloisMap F 𝒳.scheme v g) :
    coh.specialPullback v i g = coh.specialFrob v i := by
  have hψ := 𝒳.lambda.frobenius v
  have hf := residueFiberEndo_comp_snd F (𝒳.lambda.psi (primeIdeal v)) v
  obtain ⟨g', -, hg', habs⟩ := geomSpecialFiberEndo_comp_inv_isPowerFrobenius F v hf hψ hg
  have h₁ := coh.specialPullback_absoluteFrobenius v i _ habs
  have h₂ := congrArg (coh.specialPullback v i) hg'
  rw [coh.specialPullback_comp] at h₁ h₂
  rw [coh.specialPullback_id] at h₂
  rw [coh.specialFrob_eq_pullback v i _ hf hψ]
  calc coh.specialPullback v i g
      = ((coh.specialPullback v i (geomSpecialFiberEndo F v _ hf)).comp
          (coh.specialPullback v i g')).comp (coh.specialPullback v i g) := by
        rw [h₁, LinearMap.id_comp]
    _ = coh.specialPullback v i (geomSpecialFiberEndo F v _ hf) := by
        rw [LinearMap.comp_assoc, h₂, LinearMap.comp_id]

end SpecialFibreOperators

/-- Paper: Complete §B.4.2, p. 611. `V` has diagonal Hodge numbers when `h^{a,b}(V_ℂ) = 0` for
all `a ≠ b`.
Deviation: Uses the accepted stand-in `CohomologyRealization` (`Masullo.AppendixB.CohomologyRealization`, Ruling C) axiomatizing rational Betti, étale, and de Rham realizations with their comparison isomorphisms and Hodge filtration rather than constructing them natively for algebraic varieties. -/
@[expose] def CohomologyRealization.HasDiagonalHodgeNumbers {F Ω : Type u} [Field F]
    [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    {PHT : PadicHodgeTheory F Ω ℓ} {𝒳 : SmoothProjectiveFullLambdaScheme F}
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳) : Prop :=
  ∀ a b : ℕ, a ≠ b → coh.hodgeNumber a b = 0

/-- Paper: Complete Theorem B.4.2.1, p. 611. The rational Tate conjecture over the narrow Hilbert
class field `F^+` ([Tat2, Conjecture 1]): the `ℓ`-adic cycle class map
`CH^r(𝒳_{F^+}) ⊗ ℚ_ℓ → H^{2r}_ét(V, ℚ_ℓ(r))^{G_{F^+}}` is surjective in every codimension `r`. -/
@[expose] def CohomologyRealization.RationalTateConjectureOverNarrowHilbert {F Ω : Type u}
    [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    {PHT : PadicHodgeTheory F Ω ℓ} {𝒳 : SmoothProjectiveFullLambdaScheme F}
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳) : Prop :=
  ∀ r : ℕ, Function.Surjective (coh.cycleMapEtale r)

/-- Paper: Complete §B.4.2, pp. 611–612. Hodge–Betti dimension identity:
`∑_{a=0}^i h^{a, i - a}(V_ℂ) = dim_ℚ H^i_B(V_ℂ, ℚ) = dim_{ℚ_ℓ} V_ℓ^i`.
Deviation: Uses the accepted stand-in `CohomologyRealization` (`Masullo.AppendixB.CohomologyRealization`, Ruling C) axiomatizing rational Betti, étale, and de Rham realizations with their comparison isomorphisms and Hodge filtration rather than constructing them natively for algebraic varieties. -/
theorem CohomologyRealization.sum_hodgeNumber_eq_betti_finrank {F Ω : Type u} [Field F]
    [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    {PHT : PadicHodgeTheory F Ω ℓ} {𝒳 : SmoothProjectiveFullLambdaScheme F}
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳) (i : ℕ) :
    ∑ a ∈ Finset.range (i + 1), coh.hodgeNumber a (i - a) =
      Module.finrank ℚ (coh.bettiCoh i) ∧
    Module.finrank ℚ (coh.bettiCoh i) = Module.finrank ℚ_[ℓ] (coh.etaleCoh i).carrier := by
  have hBetti := (coh.bettiEtaleIso i).finrank_eq
  rw [Module.finrank_baseChange] at hBetti
  refine ⟨?_, hBetti⟩
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : ℓ.Prime)
  have hp₀ : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ) ≠ ⊥ :=
    fun h ↦ hp.ne_zero (Ideal.span_singleton_eq_bot.mp h)
  have hmax : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).IsMaximal :=
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal hp₀
  obtain ⟨P, hP, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 F) (Ideal.span {(ℓ : ℤ)})
  have hP₀ : P ≠ ⊥ := by
    intro e
    exact hp₀ (hover.over.trans (e ▸ Ideal.under_bot (A := ℤ) (B := 𝓞 F)))
  let w : HeightOneSpectrum (𝓞 F) := ⟨P, hP.isPrime, hP₀⟩
  have hw : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) := hover
  have hDeRham := PHT.crystalline_imp_deRham w hw (coh.etaleCoh i) (coh.crystalline_at_ell i w hw)
  let weights := PHT.htWeightMult w hw (coh.etaleCoh i)
  let asInt : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat.inj h⟩
  let degrees := (Finset.range (i + 1)).map asInt
  have support_le : Function.support weights ⊆ (degrees : Set ℤ) := by
    intro k hk
    have hBounds : 0 ≤ k ∧ k ≤ (i : ℤ) := by
      by_contra h
      exact hk (by dsimp only [weights]; rw [coh.htWeightMult_eq_hodgeNumber, ite_eq_right h])
    refine Finset.mem_map.mpr ⟨k.toNat, Finset.mem_range.mpr ?_, Int.toNat_of_nonneg hBounds.1⟩
    omega
  have hsum : (∑ᶠ k : ℤ, weights k) = Module.finrank ℚ_[ℓ] (coh.etaleCoh i).carrier :=
    PHT.htWeightMult_sum w hw (coh.etaleCoh i) hDeRham
  rw [← hBetti, finsum_eq_sum_of_support_subset _ support_le] at hsum
  rw [← hsum]
  change (∑ a ∈ Finset.range (i + 1), coh.hodgeNumber a (i - a)) =
    ∑ k ∈ (Finset.range (i + 1)).map asInt, weights k
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_le : a ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  have ha_bounds : 0 ≤ (a : ℤ) ∧ (a : ℤ) ≤ (i : ℤ) :=
    ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr ha_le⟩
  change coh.hodgeNumber a (i - a) = PHT.htWeightMult w hw (coh.etaleCoh i) (a : ℤ)
  rw [coh.htWeightMult_eq_hodgeNumber, ite_eq_left ha_bounds, Int.toNat_natCast]

end CohomologyStructures

end Masullo.AppendixB
