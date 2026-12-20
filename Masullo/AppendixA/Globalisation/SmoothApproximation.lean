module

public import Masullo.AppendixA.Globalisation.FramedTheorem
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.CategoryTheory.Limits.Final
import Masullo.AppendixA.Globalisation.SmoothApproximation_Imports

/-! Complete, Appendix A.

ADI v1, §5.10, pp. 79–80 (TeX lines 5548–5633): smooth approximation and inherited étale
coordinates, the concluding part of §5. Definition 5.10.1 (`def:i46-regular-morphism`) with the
Artin–Popescu theorem, Example 5.10.1 ("A finite free map without smooth approximation"),
Definition 5.10.2 (`def:i46-regular-algebra`), Lemma 5.10.3 (`lem:i46-smooth-finality`), Lemma
5.10.4 (`lem:i46-approx-fibre`), Definition 5.10.5 (`def:i46-inherited-colimit`) and Lemma 5.10.6
(`lem:i46-inherited-colimit`).

This module imports the whole chain `Sec5a`–`Sec5u` (including `Sec5s2` and `Sec5t2`), so it gives
all of ADI §5.

Conventions (whole file).
* `S = ℤ[q]`, `h = q − 1`, `Ŝ = ℤ[[h]]`; `S → A` is an `S`-algebra with `A : Type`.
* "The coherent diagram of all smooth affines provided by the site of smooth `S`-schemes at the end
  of the proof of Proposition 5.6.2" is recorded by a `CqSystem`: models of `𝒦_{Spec B}` for all
  smooth `S`-algebras `B` together with strictly functorial chain-level pullbacks
  `C_q(Spec B) → C_q(Spec B')`, required to be *admissible* (`Admissible`): they are the pullbacks
  `pb` of an actual sheaf pullback (`Action`, `Sec5u`) reducing modulo `h` to the ordinary de Rham
  pullbacks (`OrdinarySquares`), and the whole diagram over every index category of Definition
  5.10.2 reduces modulo `h` to the de Rham diagram of the special fibres (`AffineReduction`). Every
  §5.10 statement takes this evidence together with the system.
* Homotopy colimits are strict cocones realizing the colimit in the localized diagram category
  (`realizesColimit`, `Sec4m2`); the derived completion `LΛ_h` is characterized by derived
  `h`-completeness of the target and a quasi-isomorphism modulo `h` (Deviation: equivalent to the
  printed `R lim_m (M ⊗^L Ŝ/hᵐ)`, by Lemma 5.10.4's proof).
* Filtered colimits of rings are recorded elementwise (joint surjectivity and kernels killed at a
  later stage). -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (diagramEquivalences)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-! ### Definition 5.10.1, the Artin–Popescu theorem and Example 5.10.1 -/

section Regularity

/-- Paper: Complete Definition A.5.10.1, p. 561, `def:i46-regular-morphism`, TeX 5551–5555. The homomorphism
`S → A` of noetherian rings is regular: `A` is noetherian, flat over `S`, and every fibre
`A ⊗_S κ(𝔭)` is geometrically regular (regular after base change to every finite extension of
`κ(𝔭)`). -/
@[expose] def IsRegularMap (A : Type) [CommRing A] [Algebra S A] : Prop :=
  IsNoetherianRing A ∧ Module.Flat S A ∧
    ∀ (𝔭 : Ideal S) [𝔭.IsPrime] (K : Type) [Field K] [Algebra 𝔭.ResidueField K]
      [FiniteDimensional 𝔭.ResidueField K],
      IsRegularRing (TensorProduct 𝔭.ResidueField K (TensorProduct S 𝔭.ResidueField A))

/-- Paper: Complete Definition A.5.10.1, p. 561 ("The Artin–Popescu theorem then expresses `A` as a filtered
colimit of smooth finitely presented `S`-algebras"). A regular homomorphism of noetherian rings
`S → A` makes `A` a filtered colimit of smooth (finitely presented) `S`-algebras.

This is an ordinary project theorem (not a literature assumption): it is to be derived from the
pinned StacksFrontier formalization of Popescu's theorem,
`Stacks.Smoothing.indSmooth_of_isRegularRingMap S A hreg`, after reassociating the fibre tensor
product in `IsRegularMap` and transporting the filtered colimit from the under category to
`CommAlgCat`. -/
theorem popescu (A : Type) [CommRing A] [Algebra S A] (_hA : IsRegularMap A) :
    ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (B : J ⥤ CommAlgCat.{0} S)
      (c : Cocone B), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ CommAlgCat.of S A) ∧
        ∀ j, Algebra.Smooth S (B.obj j) := by
  have : IsNoetherianRing A := _hA.1
  have hreg : Stacks.Smoothing.IsRegularRingMap S A := by
    refine ⟨_hA.2.1, ?_⟩
    intro p hp K hK hAlg hFin
    let : Algebra S K :=
      ((algebraMap p.ResidueField K).comp (algebraMap S p.ResidueField)).toAlgebra
    have : IsScalarTower S p.ResidueField K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have := _hA.2.2 p K
    let e := Algebra.TensorProduct.cancelBaseChange S p.ResidueField K K A
    have hKreg := IsRegularRing.of_ringEquiv e.toRingEquiv
    exact ⟨inferInstance, hKreg⟩
  obtain ⟨J, _, _, pres, hp⟩ := Stacks.Smoothing.indSmooth_of_isRegularRingMap S A hreg
  let E := commAlgCatEquivUnder (CommRingCat.of S)
  exact ⟨J, inferInstance, inferInstance, pres.diag ⋙ E.inverse,
    E.inverse.mapCocone pres.cocone, ⟨isColimitOfPreserves E.inverse pres.isColimit⟩,
    ⟨(E.unitIso.app (CommAlgCat.of S A)).symm⟩,
    fun j ↦ RingHom.smooth_algebraMap.mp (hp j)⟩

section

open Polynomial
open scoped TensorProduct

local notation "f₂" => (X ^ 2 - C h : Polynomial S)
local notation "pₕ" => (Ideal.span (singleton h) : Ideal S)

section

private theorem sec5_counter_root_sq :
    AdjoinRoot.root f₂ ^ 2 = algebraMap S (AdjoinRoot f₂) h := by
  have hz := AdjoinRoot.mk_self (f := f₂)
  rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at hz

private def sec5_counter_ring_equiv : AdjoinRoot f₂ ≃+* S := by
  let eval : S →+* S := eval₂RingHom (Int.castRingHom S) (1 + X ^ 2)
  have hroot : eval₂ eval X f₂ = 0 := by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval, Masullo.ADII.h, map_sub,
      coe_eval₂RingHom, eval₂_one, add_sub_cancel_left, sub_self]
  let g := AdjoinRoot.lift eval X hroot
  let k := eval₂RingHom (Int.castRingHom _) (AdjoinRoot.root f₂)
  have hgX : g (AdjoinRoot.of f₂ X) = 1 + X ^ 2 := by
    calc
      _ = eval X := AdjoinRoot.lift_of hroot
      _ = _ := eval₂_X _ _
  have hgz : g (AdjoinRoot.root f₂) = X := AdjoinRoot.lift_root hroot
  have hkX : k X = AdjoinRoot.root f₂ := eval₂_X _ _
  have hC (a : ℤ) : (C a : S) = (a : S) := by
    simpa only [Int.cast_id] using (C_eq_intCast (R := ℤ) a)
  refine RingEquiv.ofRingHom g k ?_ ?_
  · apply Polynomial.ringHom_ext
    · intro a
      simp only [hC, map_intCast]
    · rw [RingHom.comp_apply, hkX, hgz, RingHom.id_apply]
  · apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        simp only [hC, map_intCast]
      · simp only [RingHom.comp_apply, RingHom.id_apply, hgX, map_add, map_one, map_pow, hkX]
        rw [sec5_counter_root_sq, AdjoinRoot.algebraMap_eq, ← (AdjoinRoot.of f₂).map_one,
          ← map_add, Masullo.ADII.h, ← add_sub_assoc, add_sub_cancel_left]
    · rw [RingHom.comp_apply, hgz, hkX, RingHom.id_apply]

private theorem sec5_counter_prime : Ideal.IsPrime pₕ := by
  simpa only [ker_evalRingHom, C_1, Masullo.ADII.h] using
    (RingHom.ker_isPrime (evalRingHom (1 : ℤ)))

attribute [local instance] sec5_counter_prime

/-- Evaluation at one identifies the quotient with ℤ, so its fraction field is ℚ. -/
private def sec5_counter_residue : Ideal.ResidueField pₕ ≃+* ℚ := by
  let e : (S ⧸ pₕ) ≃+* ℤ := (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  let : Algebra (S ⧸ pₕ) ℚ := ((algebraMap ℤ ℚ).comp e.toRingHom).toAlgebra
  let : IsFractionRing (S ⧸ pₕ) ℚ := IsFractionRing.of_ringEquiv_left e fun _ ↦ rfl
  exact (IsLocalization.algEquiv (nonZeroDivisors (S ⧸ pₕ))
    (Ideal.ResidueField pₕ) ℚ).toRingEquiv

private def sec5_counter_fibre :
    (Ideal.ResidueField pₕ ⊗[S] AdjoinRoot f₂) ≃+* AdjoinRoot ((X : Polynomial ℚ) ^ 2) := by
  let K := Ideal.ResidueField pₕ
  let u := Algebra.TensorProduct.rid S K K
  have hh : algebraMap S K h = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (Ideal.mem_span_singleton_self h)
  refine (AdjoinRoot.tensorAlgEquiv f₂ (Polynomial.map Algebra.TensorProduct.includeRight.toRingHom f₂)
    rfl).toRingEquiv.trans (AdjoinRoot.mapRingEquiv
      (u.toRingEquiv.trans sec5_counter_residue) _ _ ?_)
  apply Associated.of_eq
  rw [Polynomial.map_map, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  have hz : (u.toRingEquiv.trans sec5_counter_residue)
      (Algebra.TensorProduct.includeRight (R := S) (A := K) h) = 0 := by
    rw [RingEquiv.trans_apply]
    change sec5_counter_residue (u (1 ⊗ₜ[S] h)) = 0
    rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one, hh, map_zero]
  change X ^ 2 - C ((u.toRingEquiv.trans sec5_counter_residue)
    (Algebra.TensorProduct.includeRight (R := S) (A := K) h)) = _
  rw [hz, C_0, sub_zero]

local notation "D₂" => AdjoinRoot ((X : Polynomial ℚ) ^ 2)
local notation "z₂" => AdjoinRoot.root ((X : Polynomial ℚ) ^ 2)

private theorem sec5_dual_root_ne : (z₂ : D₂) ≠ 0 :=
  AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow 2) X_ne_zero
    (by simp only [natDegree_X, natDegree_X_pow]; decide)

private theorem sec5_dual_root_sq : (z₂ : D₂) ^ 2 = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

private theorem sec5_dual_not_regular : ¬ IsRegularRing D₂ := by
  intro hr
  have : IsReduced D₂ := isReduced_ofLocalizationMaximal D₂ fun p _ ↦ by
    have := IsRegularLocalRing.isDomain (Localization.AtPrime p)
    infer_instance
  exact sec5_dual_root_ne (IsNilpotent.eq_zero ⟨2, sec5_dual_root_sq⟩)

/-- The generator and its quadratic relation lift to a stage, which then retracts onto the
quadratic algebra. The retraction persists on the fibre at (h). -/
private theorem sec5_counter_no_approximation
    {J : Type} [SmallCategory J] [IsFiltered J] (B : J ⥤ CommAlgCat.{0} S)
    (c : Cocone B) (hc : IsColimit c) (e : c.pt ≅ CommAlgCat.of S (AdjoinRoot f₂))
    (hB : ∀ j, Algebra.Smooth S (B.obj j)) : False := by
  let K := Ideal.ResidueField pₕ
  let τ : ∀ j, B.obj j →ₐ[S] AdjoinRoot f₂ := fun j ↦ (c.ι.app j ≫ e.hom).hom
  let F := forget (CommAlgCat.{0} S)
  have hc' := isColimitOfPreserves F hc
  obtain ⟨i, x₀, hx⟩ :=
    Types.jointly_surjective_of_isColimit hc' (e.inv (AdjoinRoot.root f₂))
  let x : B.obj i := x₀
  have hx' : τ i x = AdjoinRoot.root f₂ := by
    change e.hom (c.ι.app i x) = _
    rw [show c.ι.app i x = e.inv (AdjoinRoot.root f₂) from hx]
    exact ConcreteCategory.congr_hom e.inv_hom_id _
  have hr : (c.ι.app i) (x ^ 2) = (c.ι.app i) (algebraMap S (B.obj i) h) := by
    apply (CommAlgCat.algEquivOfIso e).injective
    change τ i (x ^ 2) = τ i (algebraMap S (B.obj i) h)
    rw [map_pow, hx', AlgHom.commutes, sec5_counter_root_sq]
  obtain ⟨j, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (F := B ⋙ F) hc' (x ^ 2) (algebraMap S (B.obj i) h)).mp hr
  let y := (B.map u).hom x
  have hy : y ^ 2 = algebraMap S (B.obj j) h := by
    change (B.map u).hom (x ^ 2) = (B.map u).hom (algebraMap S (B.obj i) h) at hu
    rwa [map_pow, AlgHom.commutes] at hu
  have hy' : τ j y = AdjoinRoot.root f₂ := by
    have hw := congrArg (fun a : B.obj i ⟶ c.pt ↦ a x) (c.w u)
    exact (congrArg e.hom hw).trans hx'
  let σ : AdjoinRoot f₂ →ₐ[S] B.obj j :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) y (by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
      exact hy)
  have hs : (τ j).comp σ = AlgHom.id S _ := AdjoinRoot.algHom_ext (by
    rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, AlgHom.id_apply, hy'])
  let σK := Algebra.TensorProduct.map (AlgHom.id S K) σ
  let τK := Algebra.TensorProduct.map (AlgHom.id S K) (τ j)
  have hK : Function.Injective σK := by
    apply Function.LeftInverse.injective (g := τK)
    intro x
    have h : τK.comp σK = AlgHom.id S _ := by
      rw [← Algebra.TensorProduct.map_comp, hs, AlgHom.comp_id, Algebra.TensorProduct.map_id]
    exact DFunLike.congr_fun h x
  let : Algebra.Smooth S (B.obj j) := hB j
  have hred : IsReduced (K ⊗[S] B.obj j) := Masullo.isReduced_of_smooth_of_isNoetherianRing K _
  let eF := sec5_counter_fibre
  have hz : IsNilpotent (z₂ : D₂) := ⟨2, sec5_dual_root_sq⟩
  have hrK : IsNilpotent (σK (eF.symm z₂)) :=
    hz.map (σK.toRingHom.comp eF.symm.toRingHom)
  apply sec5_dual_root_ne
  apply eF.symm.injective
  apply hK
  rw [map_zero, map_zero]
  exact hrK.eq_zero

end

/-- Paper: Complete Example A.5.10.2, p. 561, display (A.5.10.1), TeX 5557–5564. For `A = S[z]/(z² − h)`, the
displayed ring isomorphism `A ≃ ℤ[z]` (`q ↦ 1 + z²`) holds, `A` is finite free over `S` and regular
as a ring, the ideal `(h)` of `S` is prime with fibre `A ⊗_S κ((h)) ≃ ℚ[z]/(z²)`, `S → A` is not
regular, and `A` admits no smooth approximation: it is not a filtered colimit of smooth
`S`-algebras (base change to `ℚ` would make `ℚ[z]/(z²)` a filtered colimit of reduced rings). -/
theorem noSmoothApproximation :
    let A := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C h : Polynomial S)
    let 𝔭 : Ideal S := Ideal.span {h}
    Nonempty (A ≃+* Polynomial ℤ) ∧
    (∃ _ : 𝔭.IsPrime, Nonempty (TensorProduct S 𝔭.ResidueField A ≃+*
      Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2})) ∧
    Module.Free S A ∧ Module.Finite S A ∧ IsRegularRing A ∧ ¬ IsRegularMap A ∧
      ¬ ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (B : J ⥤ CommAlgCat.{0} S)
        (c : Cocone B), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ CommAlgCat.of S A) ∧
          ∀ j, Algebra.Smooth S (B.obj j) := by
  dsimp only
  let : Ideal.IsPrime pₕ := sec5_counter_prime
  have hm : Polynomial.Monic f₂ := Polynomial.monic_X_pow_sub_C h (n := 2) (by decide)
  refine ⟨⟨sec5_counter_ring_equiv⟩, ⟨sec5_counter_prime, ⟨sec5_counter_fibre⟩⟩,
    hm.free_adjoinRoot, hm.finite_adjoinRoot, IsRegularRing.of_ringEquiv sec5_counter_ring_equiv.symm,
    ?_, ?_⟩
  · intro hA
    let K := Ideal.ResidueField pₕ
    let : IsRegularRing (K ⊗[K] (K ⊗[S] AdjoinRoot f₂)) := hA.2.2 pₕ K
    let e := (Algebra.TensorProduct.lid K (K ⊗[S] AdjoinRoot f₂)).toRingEquiv
    exact sec5_dual_not_regular (IsRegularRing.of_ringEquiv (e.trans sec5_counter_fibre))
  · rintro ⟨J, _, _, B, c, ⟨hc⟩, ⟨e⟩, hB⟩
    exact sec5_counter_no_approximation B c hc e hB

end

end Regularity

/-! ### Definition 5.10.2: the complex of a regular algebra -/

section RegularComplex

/-- Paper: Complete Definition A.5.10.3, p. 561, TeX 5568–5574 ("the coherent diagram of all smooth affines
provided by the site of smooth `S`-schemes at the end of the proof of Proposition 5.6.2"). Models
of `𝒦_{Spec B}` for all smooth `S`-algebras `B`, with strictly functorial chain-level pullbacks
`θ_φ : C_q(Spec B) → C_q(Spec B')` along `S`-algebra maps `φ : B → B'`. -/
structure CqSystem where
  /-- The models `𝒦_{Spec B}`. -/
  M : ∀ (B : CommAlgCat.{0} S), Algebra.Smooth S B →
    GlobalModel (Spec.map (CommRingCat.ofHom (algebraMap S B)))
  /-- The pullbacks on derived global sections. -/
  θ : ∀ {B B' : CommAlgCat.{0} S} (hB : Algebra.Smooth S B) (hB' : Algebra.Smooth S B'),
    (B →ₐ[S] B') → (Cq (M B hB) ⟶ Cq (M B' hB'))
  /-- Pullback along the identity. -/
  map_id : ∀ (B : CommAlgCat.{0} S) (hB : Algebra.Smooth S B), θ hB hB (AlgHom.id S B) = 𝟙 _
  /-- Pullbacks compose. -/
  map_comp : ∀ {B B' B'' : CommAlgCat.{0} S} (hB : Algebra.Smooth S B)
    (hB' : Algebra.Smooth S B') (hB'' : Algebra.Smooth S B'') (φ : B →ₐ[S] B')
    (ψ : B' →ₐ[S] B''), θ hB hB'' (ψ.comp φ) = θ hB hB' φ ≫ θ hB' hB'' ψ

/-- Paper: Complete Definition A.5.10.3, p. 561 ("the index category has objects `S`-maps `B → A` with such a
domain"). An object of the index category: a smooth `S`-algebra `B` with an `S`-map `B → A`. -/
structure SmoothPt (A : Type) [CommRing A] [Algebra S A] where
  /-- The smooth `S`-algebra. -/
  B : CommAlgCat.{0} S
  /-- `B` is smooth (and finitely presented) over `S`. -/
  smooth : Algebra.Smooth S B
  /-- The structure map to `A`. -/
  β : B →ₐ[S] A

/-- Paper: Complete Definition A.5.10.3, p. 561 ("arrows the `S`-maps over `A`"). -/
instance instCategorySmoothPtSec5 (A : Type) [CommRing A] [Algebra S A] :
    Category (SmoothPt A) where
  Hom b b' := {φ : b.B →ₐ[S] b'.B // b'.β.comp φ = b.β}
  id b := ⟨AlgHom.id S b.B, AlgHom.comp_id _⟩
  comp φ ψ := ⟨ψ.1.comp φ.1, by rw [← AlgHom.comp_assoc, ψ.2, φ.2]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Paper: Complete Definition A.5.10.3, p. 561. The coherent diagram `(B → A) ↦ L(B) = C_q(Spec B)`. -/
@[expose] def cqDiagram (T : CqSystem) (A : Type) [CommRing A] [Algebra S A] :
    SmoothPt A ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ where
  obj b := Cq (T.M b.B b.smooth)
  map φ := T.θ _ _ φ.1
  map_id b := T.map_id b.B b.smooth
  map_comp φ ψ := T.map_comp _ _ _ φ.1 ψ.1

/-- Paper: Complete Definition A.5.10.3, p. 561, and Definition 5.9.1, p. 77. The pullbacks of a system are
those of an actual sheaf pullback `D` (`Action`, `Sec5u`): for every smooth `B` the model `T.M B` is
`D.M` on `Spec B → Spec S`, and `T.θ φ` is `pb D (Spec φ)` under these identifications. -/
@[expose] def FromAction (D : Action) (T : CqSystem) : Prop :=
  let s := fun B : CommAlgCat.{0} S ↦ Spec.map (CommRingCat.ofHom (algebraMap S B))
  ∃ (sm : ∀ B : CommAlgCat.{0} S, Algebra.Smooth S B → Smooth (s B))
    (e : ∀ (B : CommAlgCat.{0} S) (hB : Algebra.Smooth S B), T.M B hB = D.M (s B) (sm B hB)),
    ∀ {B B' : CommAlgCat.{0} S} (hB : Algebra.Smooth S B) (hB' : Algebra.Smooth S B')
      (φ : B →ₐ[S] B'),
      ∃ ha : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ s B = s B',
        T.θ hB hB' φ ≫ eqToHom (congrArg Cq (e B' hB')) =
          eqToHom (congrArg Cq (e B hB)) ≫
            pb D (Spec.map (CommRingCat.ofHom φ.toRingHom)) ha (sm B' hB') (sm B hB)

/-- Paper: Complete Lemma A.5.10.5, p. 561 ("`L(A) ⊗^L_Ŝ ℤ ≃ Ω^•_{(A/hA)/ℤ}`"), at the level of the diagram of
Definition 5.10.2. The whole diagram `(B → A) ↦ C_q(Spec B)` reduces modulo `h` to the strict de
Rham diagram `(B → A) ↦ Ω^•_{(B/hB)/ℤ}` with the ordinary de Rham pullbacks (`Reduces`). -/
@[expose] def AffineReduction (T : CqSystem) (A : Type) [CommRing A] [Algebra S A] : Prop :=
  let F := fun b : SmoothPt A ↦ CommRingCat.of (b.B ⧸ hIdeal b.B)
  ∃ (G : SmoothPt A ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) (e : ∀ b, G.obj b ≅ dr (F b)),
    (∀ {b b' : SmoothPt A} (u : b ⟶ b'),
      G.map u ≫ (e b').hom =
        (e b).hom ≫ drMap (B := F b) (C := F b') (CommRingCat.ofHom (fibreHom u.1))) ∧
    Reduces (cqDiagram T A) G

/-- Paper: Complete Definitions A.5.9.1 and A.5.10.3, pp. 559, 561 ("the coherent diagram of all smooth affines
provided by the site of smooth `S`-schemes at the end of the proof of Proposition 5.6.2"). A system
is admissible: its pullbacks come from an actual sheaf pullback reducing modulo `h` to the ordinary
de Rham pullbacks (`OrdinarySquares`, `FromAction`), and its diagrams over the index categories of
Definition 5.10.2 reduce modulo `h` to the de Rham diagrams (`AffineReduction`). -/
@[expose] def Admissible (T : CqSystem) : Prop :=
  (∃ D : Action, OrdinarySquares D ∧ FromAction D T) ∧
    ∀ (A : Type) [CommRing A] [Algebra S A], AffineReduction T A

/-- Paper: Complete Definition A.5.10.3, p. 561, TeX 5567–5575. The site of smooth `S`-schemes of Proposition
5.6.2 provides an admissible coherent system of the complexes `C_q(Spec B)` (`Admissible`): the
pullbacks of the sheaf pullback, with the chart and fibre identifications of Theorem 5.8.21. -/
theorem exists_cqSystem : ∃ T : CqSystem, Admissible T := by
  sorry

/-- Paper: Complete Definition A.5.10.3, p. 561 ("`LΛ_h(M) = R lim_m (M ⊗^L_Ŝ Ŝ/(hᵐ))` denotes derived
completion"). A map `κ : Y → L` is the derived `h`-completion of `Y`: `L` is derived
`h`-complete and `κ` is a quasi-isomorphism modulo `h`. -/
@[expose] def IsDerivedCompletion {Y L : CochainComplex (ModuleCat.{0} Sh) ℤ} (κ : Y ⟶ L) : Prop :=
  IsHComplete L ∧ QuasiIso (derivedRedMap 1 κ)

/-- Paper: Complete Definition A.5.10.3, p. 561, display (A.5.10.2), TeX 5567–5575.
`L(A) = LΛ_h(hocolim_{(B → A)} L(B))`: `L` is the derived completion of the apex of a homotopy
colimit cocone of the coherent diagram `cqDiagram`. -/
@[expose] def IsRegularComplex (T : CqSystem) (A : Type) [CommRing A] [Algebra S A]
    (L : CochainComplex (ModuleCat.{0} Sh) ℤ) : Prop :=
  ∃ (Y : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (c : cqDiagram T A ⟶ (Functor.const (SmoothPt A)).obj Y) (κ : Y ⟶ L),
    realizesColimit c ∧ IsDerivedCompletion κ

end RegularComplex

/-! ### Lemmas 5.10.3 and 5.10.4: finality and the special fibre -/

section SmoothApproximation

variable {A : Type} [CommRing A] [Algebra S A]

/-- Paper: Complete Lemma A.5.10.4, p. 561. A filtered system of `S`-algebras `B_j` with compatible maps
`τ_j : B_j → A` presents `A` as its colimit: every element of `A` comes from some `B_j`, and an
element of `B_j` dying in `A` dies at a later stage. -/
@[expose] def IsRingColimit {J : Type} [SmallCategory J] (B : J ⥤ CommAlgCat.{0} S)
    (τ : ∀ j, B.obj j →ₐ[S] A) : Prop :=
  (∀ {j k} (u : j ⟶ k), (τ k).comp (B.map u).hom = τ j) ∧ (∀ a : A, ∃ j x, τ j x = a) ∧
    ∀ j (x : B.obj j), τ j x = 0 → ∃ (k : J) (u : j ⟶ k), (B.map u).hom x = 0

/-- Paper: Complete Lemma A.5.10.4, p. 561. The identities of the system are identities over `A`. -/
theorem approx_map_id {J : Type} [SmallCategory J] (B : J ⥤ CommAlgCat.{0} S)
    (j : J) : (B.map (𝟙 j)).hom = AlgHom.id S (B.obj j) := by
  rw [B.map_id]
  rfl

/-- Paper: Complete Lemma A.5.10.4, p. 561. Composites of the system are composites over `A`. -/
theorem approx_map_comp {J : Type} [SmallCategory J] (B : J ⥤ CommAlgCat.{0} S) {i j k : J}
    (u : i ⟶ j) (v : j ⟶ k) : (B.map (u ≫ v)).hom = (B.map v).hom.comp (B.map u).hom := by
  rw [B.map_comp]
  rfl

/-- Paper: Complete Lemma A.5.10.4, p. 561. The functor `j ↦ (B_j → A)` into the index category of
Definition 5.10.2, for a system of smooth `S`-algebras over `A`. -/
@[expose] def approxFunctor {J : Type} [SmallCategory J] (B : J ⥤ CommAlgCat.{0} S)
    (hB : ∀ j, Algebra.Smooth S (B.obj j)) (τ : ∀ j, B.obj j →ₐ[S] A)
    (hτ : ∀ {j k} (u : j ⟶ k), (τ k).comp (B.map u).hom = τ j) : J ⥤ SmoothPt A where
  obj j := ⟨B.obj j, hB j, τ j⟩
  map u := ⟨(B.map u).hom, hτ u⟩
  map_id j := Subtype.ext (approx_map_id B j)
  map_comp u v := Subtype.ext (approx_map_comp B u v)

end SmoothApproximation

section

/-- Paper: Complete Lemma A.5.10.4, p. 561 (finality of a smooth approximation). For a filtered
system of smooth `S`-algebras `B_j` with compatible maps `τ_j : B_j → A` presenting `A` as a colimit
(`IsRingColimit`), the functor `j ↦ (B_j → A)` into the index category of smooth `S`-algebras over
`A` is final. Finite presentation gives factorizations and eventual equality of factorizations. -/
theorem sec5_final_approximation {A : Type} [CommRing A] [Algebra S A]
    {J : Type} [SmallCategory J] [IsFiltered J]
    (B : J ⥤ CommAlgCat.{0} S) (hB : ∀ j, Algebra.Smooth S (B.obj j))
    (τ : ∀ j, B.obj j →ₐ[S] A) (hτ : IsRingColimit B τ) :
    (approxFunctor B hB τ hτ.1).Final := by
  let F := B ⋙ forget₂ (CommAlgCat.{0} S) CommRingCat
  let α : (Functor.const J).obj (CommRingCat.of S) ⟶ F :=
    { app := fun j ↦ CommRingCat.ofHom (algebraMap S (B.obj j))
      naturality := fun i j u ↦ by
        rw [Functor.const_obj_map]
        erw [Category.id_comp]
        apply CommRingCat.hom_ext
        exact RingHom.ext fun x ↦ ((B.map u).hom.commutes x).symm }
  let c : Cocone F :=
    { pt := CommRingCat.of A
      ι :=
        { app := fun j ↦ CommRingCat.ofHom (τ j).toRingHom
          naturality := fun i j u ↦ by
            rw [Functor.const_obj_map]
            erw [Category.comp_id]
            apply CommRingCat.hom_ext
            exact congrArg AlgHom.toRingHom (hτ.1 u) } }
  have hc : IsColimit c := by
    apply isColimitOfReflects (forget CommRingCat)
    apply Types.FilteredColimit.isColimitOf'
    · intro x
      obtain ⟨j, y, hy⟩ := hτ.2.1 x
      exact ⟨j, y, hy.symm⟩
    · intro j x y hxy
      have hzero : τ j (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
      obtain ⟨k, u, hu⟩ := hτ.2.2 j (x - y) hzero
      exact ⟨k, u, sub_eq_zero.mp ((map_sub (B.map u).hom x y).symm.trans hu)⟩
  apply Functor.final_of_exists_of_isFiltered
  · intro d
    let f := CommRingCat.ofHom (algebraMap S d.B)
    have hf : f.hom.FinitePresentation := RingHom.finitePresentation_algebraMap.mpr
      (by let := d.smooth; infer_instance)
    obtain ⟨i, g, hg, hg'⟩ :=
      RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit _ F α f c hc hf
        (CommRingCat.ofHom d.β.toRingHom) (by
          intro j
          apply CommRingCat.hom_ext
          exact RingHom.ext fun x ↦ (d.β.commutes x).trans ((τ j).commutes x).symm)
    refine ⟨i, ⟨⟨{ __ := g.hom, commutes' := fun x ↦ ?_ }, ?_⟩⟩⟩
    · exact ConcreteCategory.congr_hom hg x
    · exact AlgHom.ext fun x ↦ (ConcreteCategory.congr_hom hg' x).symm
  · intro d j a b
    let f := CommRingCat.ofHom (algebraMap S d.B)
    let g := CommRingCat.ofHom a.val.toRingHom
    let k := CommRingCat.ofHom b.val.toRingHom
    let := d.smooth
    have hf : f.hom.EssFiniteType := (RingHom.finiteType_algebraMap.mpr
      (inferInstance : Algebra.FiniteType S d.B)).essFiniteType
    have hg : f ≫ g = α.app j := CommRingCat.hom_ext (RingHom.ext a.val.commutes)
    have hk : f ≫ k = α.app j := CommRingCat.hom_ext (RingHom.ext b.val.commutes)
    have he : g ≫ c.ι.app j = k ≫ c.ι.app j :=
      CommRingCat.hom_ext (congrArg AlgHom.toRingHom (a.property.trans b.property.symm))
    obtain ⟨i, u, v, huv⟩ :=
      RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit _ F α f c hc hf g hg k hk he
    refine ⟨IsFiltered.coeq u v, u ≫ IsFiltered.coeqHom u v, Subtype.ext (AlgHom.ext fun x ↦ ?_)⟩
    have h := congrArg (fun m ↦ m ≫ F.map (IsFiltered.coeqHom u v)) huv
    erw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
      ← IsFiltered.coeq_condition u v] at h
    exact ConcreteCategory.congr_hom h x
end

section

open Masullo.ADII.Higher.IAlgebra (derivedConst)

/-- Exact colimits preserve objectwise quasi-isomorphisms. -/
private theorem sec5_colim_quasiIso {R : Type} [CommRing R] {J : Type*} [Category* J]
    [HasColimitsOfShape J (ModuleCat.{0} R)] [HasExactColimitsOfShape J (ModuleCat.{0} R)]
    {X Y : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (f : X ⟶ Y)
    (hf : ∀ j, QuasiIso (f.app j)) : QuasiIso (colimMap f) := by
  apply (quasiIso_iff _).mpr
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (.up ℤ) n
  let : PreservesColimitsOfShape J H :=
    Stacks.HomologyColimit.preservesColimitsOfShape_homologyFunctor _ _
  have (j : J) : IsIso ((Functor.whiskerRight f H).app j) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp (hf j) n)
  have : IsIso (Functor.whiskerRight f H) := NatIso.isIso_of_isIso_app _
  have h : H.map (colimMap f) = (preservesColimitIso H X).hom ≫
      colimMap (Functor.whiskerRight f H) ≫ (preservesColimitIso H Y).inv := by
    apply (isColimitOfPreserves H (colimit.isColimit X)).hom_ext
    intro j
    change H.map (colimit.ι X j) ≫ H.map (colimMap f) = H.map (colimit.ι X j) ≫ _
    rw [← H.map_comp, ι_colimMap, H.map_comp, ι_preservesColimitIso_hom_assoc,
      ι_colimMap_assoc, Functor.whiskerRight_app, ← ι_preservesColimitIso_hom]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change IsIso (H.map (colimMap f))
  rw [h]
  infer_instance

/-- The strict colimit of an exact shape represents coherent cocones after localization. -/
private theorem sec5_realizesColimit_iff {R : Type} [CommRing R] {J : Type*} [Category* J]
    [HasColimitsOfShape J (ModuleCat.{0} R)] [HasExactColimitsOfShape J (ModuleCat.{0} R)]
    {X : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ} {Y : CochainComplex (ModuleCat.{0} R) ℤ}
    (c : X ⟶ (Functor.const J).obj Y) :
    realizesColimit c ↔ IsIso ((qis R).Q.map (colimit.desc X (.mk Y c))) := by
  let W := qis R
  let D := diagramEquivalences W J
  let F' := derivedConst W J
  let fac : W.Q ⋙ F' = Functor.const J ⋙ D.Q := Localization.Construction.fac _ _
  let G : (J ⥤ CochainComplex (ModuleCat.{0} R) ℤ) ⥤ _ := colim
  have hG : D.IsInvertedBy (G ⋙ W.Q) :=
    fun _ _ f hf ↦ W.Q_inverts _ (sec5_colim_quasiIso f hf)
  let G' := Localization.Construction.lift (G ⋙ W.Q) hG
  let sqG : CatCommSq G D.Q W.Q G' := ⟨eqToIso (Localization.Construction.fac _ hG).symm⟩
  let sqF : CatCommSq (Functor.const J) W.Q D.Q F' := ⟨eqToIso fac.symm⟩
  let adj' := (colimConstAdj (J := J) (C := CochainComplex (ModuleCat.{0} R) ℤ)).localization
    D.Q D W.Q W G' F'
  let g := colimit.desc X (.mk Y c)
  let u : G'.obj (D.Q.obj X) ⟶ W.Q.obj Y := sqG.iso.inv.app X ≫ W.Q.map g
  have hcu : (colimConstAdj (J := J)).unit.app X ≫ (Functor.const J).map g = c := by
    apply NatTrans.ext
    funext j
    exact colimit.ι_desc (.mk Y c) j
  have key (T : CochainComplex (ModuleCat.{0} R) ℤ) (f : W.Q.obj Y ⟶ W.Q.obj T) :
      D.Q.map c ≫ eqToHom (Functor.congr_obj fac Y).symm ≫ F'.map f =
        adj'.homEquiv (D.Q.obj X) (W.Q.obj T) (u ≫ f) := by
    have h1 : sqF.iso.hom.app Y = eqToHom (Functor.congr_obj fac Y).symm := eqToHom_app fac.symm Y
    have h2 := sqF.iso.hom.naturality g
    have h3 : sqG.iso.hom.app X ≫ u = W.Q.map g := Iso.hom_inv_id_app_assoc _ _ _
    have h4 : adj'.unit.app (D.Q.obj X) = D.Q.map ((colimConstAdj (J := J)).unit.app X) ≫
        sqF.iso.hom.app (G.obj X) ≫ F'.map (sqG.iso.hom.app X) :=
      Adjunction.localization_unit_app _ _ _ _ _ _ _ _
    rw [Adjunction.homEquiv_unit, h4, ← h1, ← hcu]
    simp only [Category.assoc, Functor.map_comp]
    congr 1
    rw [← Functor.map_comp_assoc, h3]
    exact (reassoc_of% h2) _
  have equiv (T : CochainComplex (ModuleCat.{0} R) ℤ) :
      Function.Bijective (fun f : W.Q.obj Y ⟶ W.Q.obj T ↦
        D.Q.map c ≫ eqToHom (Functor.congr_obj fac Y).symm ≫ F'.map f) ↔
      Function.Bijective (fun f : W.Q.obj Y ⟶ W.Q.obj T ↦ u ≫ f) := by
    rw [funext (key T)]
    exact (adj'.homEquiv _ _).bijective.of_comp_iff' _
  rw [show realizesColimit c ↔ ∀ T : CochainComplex (ModuleCat.{0} R) ℤ,
    Function.Bijective (fun f : W.Q.obj Y ⟶ W.Q.obj T ↦ u ≫ f) from forall_congr' equiv]
  constructor
  · intro test
    obtain ⟨s, hs⟩ := (test (G.obj X)).2 (sqG.iso.inv.app X)
    have hu : (W.Q.map g) ≫ s = 𝟙 _ := by
      apply (cancel_epi (sqG.iso.inv.app X)).mp
      change sqG.iso.inv.app X ≫ (W.Q.map g ≫ s) =
        sqG.iso.inv.app X ≫ 𝟙 (W.Q.obj (G.obj X))
      exact (Category.assoc _ _ _).symm.trans (hs.trans (Category.comp_id _).symm)
    have hv : s ≫ W.Q.map g = 𝟙 _ := (test Y).1 (by
      dsimp [u]
      rw [Category.comp_id, Category.assoc, ← Category.assoc (W.Q.map g), hu, Category.id_comp])
    exact ⟨⟨s, hu, hv⟩⟩
  · intro hg T
    have : IsIso u := IsIso.comp_isIso
    exact ⟨fun a b h ↦ (cancel_epi u).mp h, fun v ↦ ⟨inv u ≫ v, IsIso.hom_inv_id_assoc u v⟩⟩
end

section

/-- A filtered colimit in commutative algebras has the elementwise presentation used by finality. -/
private theorem sa338_ringColimit {A J : Type} [CommRing A] [Algebra S A]
    [SmallCategory J] [IsFiltered J]
    {B : J ⥤ CommAlgCat.{0} S} (c : Cocone B) (hc : IsColimit c)
    (e : c.pt ≅ CommAlgCat.of S A) :
    IsRingColimit B (fun j ↦ (c.ι.app j ≫ e.hom).hom) := by
  let τ : ∀ j, B.obj j →ₐ[S] A := fun j ↦ (c.ι.app j ≫ e.hom).hom
  have hτ {j k : J} (u : j ⟶ k) : (τ k).comp (B.map u).hom = τ j := by
    exact congrArg CommAlgCat.Hom.hom ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ e.hom) (c.w u)))
  let G := forget (CommAlgCat.{0} S)
  have : PreservesFilteredColimitsOfSize.{0,0} G :=
    Stacks.CommAlgCat.forget_preservesFilteredColimitsOfSize
  let d := G.mapCocone c
  have hd : IsColimit d := isColimitOfPreserves G hc
  let e' := G.mapIso e
  refine ⟨hτ, ?_, ?_⟩
  · intro a
    obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit hd (e'.inv a)
    exact ⟨j, x, (congrArg e'.hom hx).trans (ConcreteCategory.congr_hom e'.inv_hom_id a)⟩
  · intro j x hx
    have hx' : d.ι.app j x = d.ι.app j (0 : B.obj j) := by
      apply (ConcreteCategory.bijective_of_isIso (G.map e.hom)).injective
      exact hx.trans (map_zero (τ j)).symm
    obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' hd x (0 : B.obj j)).mp hx'
    exact ⟨k, u, hu.trans (map_zero (B.map u).hom)⟩

end

section

open CochainComplex Pretriangulated
open scoped Pointwise

variable {R : Type} [CommRing R]
local notation:max "Cx" R:arg => CochainComplex (ModuleCat R) ℤ
local notation "I[" r "]" => Ideal.span ({r} : Set R)
local notation "π[" r "]" => Ideal.Quotient.mk (I[r])

/-- The quotient sequence for multiplication by a scalar. -/
private def sa338_quotientSequence (r : R) (P : Cx R) :
    ShortComplex (Cx R) := by
  let adj := ModuleCat.extendRestrictScalarsAdj π[r]
  let u := (NatTrans.mapHomologicalComplex adj.unit (.up ℤ)).app P
  refine ShortComplex.mk (r • 𝟙 P) u ?_
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change adj.unit.app (P.X i) (r • x) = 0
  let e := TensorProduct.quotTensorEquivQuotSMul (P.X i) (I[r])
  apply e.injective
  have he (a : P.X i) : e (adj.unit.app (P.X i) a) = Submodule.Quotient.mk a :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ a
  erw [he, map_zero,
    Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨x, Submodule.mem_top, rfl⟩

private theorem sa338_quotientSequence_exact (r : R) (hr : IsRegular r) (P : Cx R)
    (hP : ∀ i, Module.Flat R (P.X i)) : (sa338_quotientSequence r P).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  let adj := ModuleCat.extendRestrictScalarsAdj π[r]
  let e := TensorProduct.quotTensorEquivQuotSMul (P.X i) (I[r])
  have he (x : P.X i) : e (adj.unit.app (P.X i) x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x
  have := hP i
  dsimp only [sa338_quotientSequence, ShortComplex.mk, ShortComplex.map,
    HomologicalComplex.eval, NatTrans.mapHomologicalComplex]
  apply ModuleCat.shortComplex_shortExact
  · intro x
    change adj.unit.app (P.X i) x = 0 ↔ x ∈ Set.range (fun a : P.X i ↦ r • a)
    erw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · exact Module.Flat.isSMulRegular_of_isRegular (M := P.X i) hr
  · intro y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

private def sa338_scalarCone (r : R) : Cx R ⥤ Cx R where
  obj := fun K ↦ mappingCone (r • 𝟙 K)
  map := fun g ↦ mappingCone.map _ _ g g
    (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  map_id _ := mappingCone.map_id _
  map_comp _ _ := mappingCone.map_comp _ _ _ _ _ _ _ _ _

private theorem sa338_scalarCone_preservesQuasiIso (r : R) {K L : Cx R}
    (g : K ⟶ L) (hg : QuasiIso g) : QuasiIso ((sa338_scalarCone r).map g) := by
  let T := DerivedCategory.Q.mapTriangle.map
    (mappingCone.triangleMap (r • 𝟙 K) (r • 𝟙 L) g g
      (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]))
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (isIso₃_of_isIso₁₂ T (DerivedCategory.mappingCone_triangle_distinguished _)
      (DerivedCategory.mappingCone_triangle_distinguished _) (by exact inferInstanceAs
        (IsIso (DerivedCategory.Q.map g))) (by exact inferInstanceAs
        (IsIso (DerivedCategory.Q.map g))))

private theorem sa338_scalarCone_quasiIso_of_flat (r : R) (hr : IsRegular r)
    {P N : Cx R} (b : P ⟶ N) (hP : P.KFlat) (hN : N.KFlat)
    (hp : ∀ i, Module.Flat R (P.X i)) (hn : ∀ i, Module.Flat R (N.X i))
    (hi : IsIso ((DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} π[r]).functor.map
      (DerivedCategory.Q.map b))) : QuasiIso ((sa338_scalarCone r).map b) := by
  let D := DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} π[r]
  let E := (ModuleCat.extendScalars π[r]).mapHomologicalComplex (.up ℤ)
  let U := (ModuleCat.restrictScalars π[r]).mapHomologicalComplex (.up ℤ)
  let η (K : Cx R) : D.functor.obj (DerivedCategory.Q.obj K) ⟶ DerivedCategory.Q.obj (E.obj K) :=
    D.comparison.app K
  have hηP : IsIso (η P) := D.comparison_isIso_of_kFlat P hP
  have hηN : IsIso (η N) := D.comparison_isIso_of_kFlat N hN
  have hbq : QuasiIso (E.map b) := by
    apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    have h : D.functor.map (DerivedCategory.Q.map b) ≫ η N =
        η P ≫ DerivedCategory.Q.map (E.map b) := D.comparison.naturality b
    have hi : IsIso (D.functor.map (DerivedCategory.Q.map b) ≫ η N) := inferInstance
    exact (isIso_comp_left_iff (η P) _).mp (h ▸ hi)
  let m : sa338_quotientSequence r P ⟶ sa338_quotientSequence r N := by
    dsimp only [sa338_quotientSequence, ShortComplex.mk]
    refine ⟨b, b, U.map (E.map b), ?_, ?_⟩
    · rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
    · exact (NatTrans.mapHomologicalComplex
        (ModuleCat.extendRestrictScalarsAdj π[r]).unit (.up ℤ)).naturality b
  have hnat := mappingCone.map_descShortComplex _ _ m
  have hPq : QuasiIso (mappingCone.descShortComplex (sa338_quotientSequence r P)) :=
    mappingCone.quasiIso_descShortComplex (sa338_quotientSequence_exact r hr P hp)
  have hNq : QuasiIso (mappingCone.descShortComplex (sa338_quotientSequence r N)) :=
    mappingCone.quasiIso_descShortComplex (sa338_quotientSequence_exact r hr N hn)
  have hbred : QuasiIso (mappingCone.map _ _ b b m.comm₁₂.symm) := by
    apply (quasiIso_iff_comp_right _ (mappingCone.descShortComplex (sa338_quotientSequence r N))).mp
    have he := hnat
    change _ ≫ _ = _ ≫ U.map (E.map b) at he
    erw [he]
    have hbU : QuasiIso (U.map (E.map b)) := by
      let := hbq
      infer_instance
    exact quasiIso_comp _ _ (hφ := hPq) (hφ' := hbU)
  exact hbred

/-- Flatness of the two-term product, as in StacksFrontier's K-flat factorization. -/
private theorem sa338_flat_prod {M N : Type} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module.Flat R M] [Module.Flat R N] :
    Module.Flat R (M × N) := by
  rw [Module.Flat.iff_rTensor_injectiveₛ]
  intro P _ _ U x y hxy
  have key {L : Type} [AddCommMonoid L] [Module R L] [Module.Flat R L]
      (p : M × N →ₗ[R] L) : p.lTensor U x = p.lTensor U y := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := L) U.subtype
      Subtype.val_injective
    simpa only [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor] using congrArg (p.lTensor P) hxy
  have hprod (z : TensorProduct R U (M × N)) : TensorProduct.prodRight R R U M N z =
      ((LinearMap.fst R M N).lTensor U z, (LinearMap.snd R M N).lTensor U z) := by
    induction z using TensorProduct.inductionOn with
    | tmul => rfl
    | add _ _ hx hy => simp only [map_add, hx, hy, Prod.mk_add_mk]
  apply (TensorProduct.prodRight R R U M N).injective
  rw [hprod, hprod]
  exact Prod.ext (key _) (key _)

/-- Compare the scalar cone with derived extension of scalars along the principal quotient. -/
private theorem sa338_cone_scalar_quasiIso (r : R) (hr : IsRegular r)
    {X Y : Cx R} (f : X ⟶ Y)
    (hf : IsIso ((DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} π[r]).functor.map
      (DerivedCategory.Q.map f))) :
    QuasiIso (mappingCone.map (r • 𝟙 X) (r • 𝟙 Y) f f
      (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])) := by
  obtain ⟨P, p, hP, hp, hqp, _⟩ := KFlat.exists_kFlat_resolution X
  obtain ⟨M, q, hM, hm, hq, _⟩ := KFlat.exists_kFlat_resolution (mappingCone (p ≫ f))
  obtain ⟨N, b, _, c, e, _, hc, hqc, hT⟩ :=
    KFlat.exists_factorization_of_quasiIso_toMappingCone (p ≫ f) q hq
  have hN : N.KFlat := (KFlat.kFlat_two_out_of_three_of_distTriang _ _ _ hT).2.1 hP hM
  have hn (i : ℤ) : Module.Flat R (N.X i) := by
    have := hp i
    have := hm i
    have : Module.Flat R (P.X i × M.X i) := sa338_flat_prod
    have : Module.Flat R (↑((P.X i) ⊞ (M.X i)) : Type) :=
      Module.Flat.of_linearEquiv (ModuleCat.biprodIsoProd (P.X i) (M.X i)).toLinearEquiv
    exact Module.Flat.of_linearEquiv (e i).toLinearEquiv
  let D := DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} π[r]
  have heq : DerivedCategory.Q.map (p ≫ f) = DerivedCategory.Q.map (b ≫ c) :=
    congrArg DerivedCategory.Q.map hc.symm
  have hi : IsIso (D.functor.map (DerivedCategory.Q.map b)) := by
    simp only [Functor.map_comp] at heq
    have he := congrArg D.functor.map heq
    simp only [Functor.map_comp] at he
    have hi : IsIso (D.functor.map (DerivedCategory.Q.map p) ≫
        D.functor.map (DerivedCategory.Q.map f)) := inferInstance
    rw [he] at hi
    exact (isIso_comp_right_iff _ _).mp hi
  let F := sa338_scalarCone r
  have eqred : DerivedCategory.Q.map (F.map (p ≫ f)) = DerivedCategory.Q.map (F.map (b ≫ c)) :=
    congrArg (fun z ↦ DerivedCategory.Q.map (F.map z)) hc.symm
  have hpF : QuasiIso (F.map p) := sa338_scalarCone_preservesQuasiIso r p hqp
  have : QuasiIso (F.map c) := sa338_scalarCone_preservesQuasiIso r c hqc
  have : QuasiIso (F.map b) := sa338_scalarCone_quasiIso_of_flat r hr b hP hN hp hn hi
  have hcomp : IsIso (DerivedCategory.Q.map (F.map b) ≫ DerivedCategory.Q.map (F.map c)) :=
    inferInstance
  simp only [Functor.map_comp] at eqred
  rw [← eqred] at hcomp
  have hIsoP : IsIso (DerivedCategory.Q.map (F.map p)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hpF
  show QuasiIso (F.map f)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    ((isIso_comp_left_iff (DerivedCategory.Q.map (F.map p)) _).mp hcomp)

end

section

open CochainComplex DerivedCompletion
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

/-- Derived extension to the quotient inverts an arrow universal for complete targets. -/
private theorem sa338_quotient_inverts_reflection {R : Type} [CommRing R] (I : Ideal R)
    {K K' : DerivedCategory (ModuleCat R)} (η : K ⟶ K')
    (hη : ∀ E, IsDerivedComplete I E → Function.Bijective (fun g : K' ⟶ E ↦ η ≫ g)) :
    IsIso ((DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
      (Ideal.Quotient.mk I)).functor.map η) := by
  let φ := Ideal.Quotient.mk I
  let D := DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} φ
  let U := (ModuleCat.restrictScalars φ).mapDerivedCategory
  let adj := @DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{0,0,0}
    R (R ⧸ I) _ _ φ _ _ D.functor D.comparison D.isLeftDerived
  rw [isIso_iff_coyoneda_map_bijective]
  intro T
  have ht : IsDerivedComplete I (U.obj T) := by
    apply (isDerivedComplete_restrictScalars_iff R (R ⧸ I) φ I T).mpr
    rw [Ideal.map_quotient_self]
    intro x hx
    obtain rfl := Ideal.mem_bot.mp hx
    exact isDerivedCompleteAt_of_isNilpotent (by simp)
  have hEq : (fun g : D.functor.obj K' ⟶ T ↦ D.functor.map η ≫ g) =
      (adj.homEquiv K T).symm ∘ (fun g ↦ η ≫ g) ∘ adj.homEquiv K' T := by
    funext g
    simp only [Function.comp_apply]
    rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  rw [hEq]
  exact (adj.homEquiv K T).symm.bijective.comp ((hη (U.obj T) ht).comp
    (adj.homEquiv K' T).bijective)

/-- Represent the principal completion arrow by a chain map with the same source. -/
private theorem sa338_exists_completion (Y : CochainComplex (ModuleCat Sh) ℤ) :
    ∃ (L : CochainComplex (ModuleCat Sh) ℤ) (κ : Y ⟶ L), IsDerivedCompletion κ := by
  let r : Sh := hSh ^ (1 : ℕ)
  let I := Ideal.span {r}
  let φ := Ideal.Quotient.mk I
  let family : Fin 1 → Sh := fun _ ↦ r
  let K := DerivedCategory.Q.obj Y
  let K' := (derivedCompletionFunctor Sh family).obj K
  let η := (derivedCompletionUnit Sh family).app K
  have href := derivedCompletion_isReflection Sh family
  have hI : Ideal.span (Set.range family) = I := by rw [show Set.range family = {r} from Set.range_const]
  rw [hI] at href
  let e := (DerivedCategory.Q (C := ModuleCat Sh)).objObjPreimageIso K'
  obtain ⟨L, κ, s, hs, he⟩ := DerivedCategory.left_fac (η ≫ e.inv)
  let u : K' ≅ DerivedCategory.Q.obj L := e.symm ≪≫ asIso (DerivedCategory.Q.map s)
  have hu : η ≫ u.hom = DerivedCategory.Q.map κ := by
    calc
      _ = (η ≫ e.inv) ≫ DerivedCategory.Q.map s := (Category.assoc _ _ _).symm
      _ = _ := by rw [he, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hl : IsHComplete L := by
    apply (Derived.complete_iff_derivedComplete _).mpr
    let U := ModuleCat.restrictScalars (algebraMap S Sh)
    have eL := U.mapDerivedCategoryFactors.app L
    have hC : IsDerivedComplete (hIdeal S) (U.mapDerivedCategory.obj (DerivedCategory.Q.obj L)) := by
      apply (isDerivedComplete_restrictScalars_iff S Sh (algebraMap S Sh) (hIdeal S)
        (DerivedCategory.Q.obj L)).mpr
      have hmap : (hIdeal S).map (algebraMap S Sh) = I := by
        simp only [hIdeal, Algebra.algebraMap_self_apply, Ideal.map_span, Set.image_singleton]
        exact congrArg (fun x : Sh ↦ Ideal.span {x}) (pow_one hSh).symm
      rw [hmap]
      exact fun a ha ↦ (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso u a).mp
        (href.1 K a ha)
    exact fun a ha ↦ (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso eL a).mp (hC a ha)
  refine ⟨L, κ, hl, ?_⟩
  let D := DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} φ
  have hi : IsIso (D.functor.map η) := sa338_quotient_inverts_reflection I η (href.2 K)
  have hκ : IsIso (D.functor.map (DerivedCategory.Q.map κ)) := by
    rw [← hu, Functor.map_comp]
    infer_instance
  have hr : IsRegular r := by
    obtain ⟨e, he⟩ := Masullo.ADI.completion_base
    let e' : Sh ≃+* PowerSeries ℤ := e
    have he' : e' hSh = PowerSeries.X := he
    have : IsDomain Sh := e'.toMulEquiv.isDomain
    apply isRegular_iff_ne_zero.mpr
    rw [show r = hSh from pow_one hSh]
    intro hz
    exact PowerSeries.X_ne_zero ((he'.symm.trans (congrArg e' hz)).trans e'.map_zero)
  exact sa338_cone_scalar_quasiIso r hr κ hκ

end

/-- Paper: Complete Definition A.5.10.3, p. 561. For an admissible system and `S → A` regular the complex
`L(A)` exists. -/
theorem exists_regularComplex (T : CqSystem) (_hT : Admissible T) (A : Type) [CommRing A]
    [Algebra S A] (_hA : IsRegularMap A) : ∃ L, IsRegularComplex T A L := by
  obtain ⟨J, _, _, B, c, ⟨hc⟩, ⟨e⟩, hB⟩ := popescu A _hA
  let τ : ∀ j, B.obj j →ₐ[S] A := fun j ↦ (c.ι.app j ≫ e.hom).hom
  have hτ : IsRingColimit B τ := sa338_ringColimit c hc e
  let F := approxFunctor B hB τ hτ.1
  have : F.Final := sec5_final_approximation B hB τ hτ
  let : HasColimitsOfShape (SmoothPt A) (ModuleCat.{0} Sh) :=
    Functor.Final.hasColimitsOfShape_of_final F
  have : HasExactColimitsOfShape (SmoothPt A) (ModuleCat.{0} Sh) :=
    hasExactColimitsOfShape_of_final _ F
  let G := cqDiagram T A
  obtain ⟨L, κ, hκ⟩ := sa338_exists_completion (colimit G)
  refine ⟨L, colimit G, (colimit.cocone G).ι, κ, ?_, hκ⟩
  rw [sec5_realizesColimit_iff]
  have hdesc : colimit.desc G (Cocone.mk (colimit G) (colimit.cocone G).ι) = 𝟙 _ := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc, Category.comp_id]
    rfl
  rw [hdesc, (qis Sh).Q.map_id]
  infer_instance

section SmoothApproximation

variable {A : Type} [CommRing A] [Algebra S A]

/-- Paper: Complete Lemma A.5.10.4, p. 561, `lem:i46-smooth-finality`, TeX 5576–5583. Let `S → A` be a regular
map of noetherian rings (the standing hypothesis of Definitions 5.10.1–5.10.2) and `T` an admissible
system. If `A = lim→_j B_j` is a filtered smooth approximation by finitely presented `S`-algebras,
the system `(B_j → A)_j` computes the derived colimit of Definition 5.10.2: a strict cocone of the
coherent diagram realizes its homotopy colimit iff its restriction along `j ↦ (B_j → A)` does. -/
theorem smoothFinality (T : CqSystem) (_hA : IsRegularMap A) (_hT : Admissible T)
    {J : Type} [SmallCategory J] [IsFiltered J]
    (B : J ⥤ CommAlgCat.{0} S) (hB : ∀ j, Algebra.Smooth S (B.obj j)) (τ : ∀ j, B.obj j →ₐ[S] A)
    (hτ : IsRingColimit B τ) (Y : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (c : cqDiagram T A ⟶ (Functor.const (SmoothPt A)).obj Y) :
    realizesColimit c ↔ realizesColimit
      (Functor.whiskerLeft (approxFunctor B hB τ hτ.1) c :
        approxFunctor B hB τ hτ.1 ⋙ cqDiagram T A ⟶ (Functor.const J).obj Y) := by
  let F := approxFunctor B hB τ hτ.1
  have : F.Final := sec5_final_approximation B hB τ hτ
  let : HasColimitsOfShape (SmoothPt A) (ModuleCat.{0} Sh) :=
    Functor.Final.hasColimitsOfShape_of_final F
  have : HasExactColimitsOfShape (SmoothPt A) (ModuleCat.{0} Sh) :=
    hasExactColimitsOfShape_of_final _ F
  rw [sec5_realizesColimit_iff, sec5_realizesColimit_iff]
  let e := Functor.Final.colimitIso F (cqDiagram T A)
  have he : colimit.desc (F ⋙ cqDiagram T A) (.mk Y (Functor.whiskerLeft F c)) =
      e.hom ≫ colimit.desc (cqDiagram T A) (.mk Y c) := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc, Functor.Final.ι_colimitIso_hom_assoc, colimit.ι_desc]
    rfl
  rw [he, Functor.map_comp]
  exact (isIso_comp_left_iff _ _).symm

end SmoothApproximation

section
variable {J : Type} [SmallCategory J] [IsFiltered J]
variable {A : Type} [CommRing A] [Algebra S A]

/-- The special-fibre ring diagram of a smooth approximation. -/
private def fibreDiagram (B : J ⥤ CommAlgCat.{0} S) : J ⥤ CommRingCat.{0} where
  obj i := CommRingCat.of (B.obj i ⧸ hIdeal (B.obj i))
  map u := CommRingCat.ofHom (fibreHom (B.map u).hom)
  map_id i := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext x
    rw [approx_map_id B]
    rfl
  map_comp u v := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext x
    rw [approx_map_comp B]
    rfl

private def fibreCocone (B : J ⥤ CommAlgCat.{0} S) (τ : ∀ i, B.obj i →ₐ[S] A)
    (hτ : IsRingColimit B τ) : Cocone (fibreDiagram B) where
  pt := CommRingCat.of (A ⧸ hIdeal A)
  ι :=
    { app := fun i ↦ CommRingCat.ofHom (fibreHom (τ i))
      naturality := fun i k u ↦ by
        rw [Functor.const_obj_map]
        erw [Category.comp_id]
        apply CommRingCat.hom_ext
        apply Ideal.Quotient.ringHom_ext
        ext x
        exact congrArg (Ideal.Quotient.mk (hIdeal A)) (AlgHom.congr_fun (hτ.1 u) x) }

/-- Specialization at h = 0 commutes with the given filtered ring colimit. -/
private def fibreColimit (B : J ⥤ CommAlgCat.{0} S) (τ : ∀ i, B.obj i →ₐ[S] A)
    (hτ : IsRingColimit B τ) : IsColimit (fibreCocone B τ hτ) := by
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨i, y, hy⟩ := hτ.2.1 x
    exact ⟨i, Ideal.Quotient.mk _ y, congrArg (Ideal.Quotient.mk (hIdeal A)) hy.symm⟩
  · intro i x y hxy
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    have hxy' : (Ideal.Quotient.mk (hIdeal A)) (τ i x') =
        (Ideal.Quotient.mk (hIdeal A)) (τ i y') := hxy
    have hx : τ i (x' - y') ∈ hIdeal A := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_sub, hxy', sub_self]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx
    obtain ⟨j, b, hb⟩ := hτ.2.1 a
    let k := IsFiltered.max i j
    let u := IsFiltered.leftToMax i j
    let v := IsFiltered.rightToMax i j
    let z := (B.map u).hom (x' - y') - (B.map v).hom b * algebraMap S (B.obj k) h
    have hz : τ k z = 0 := by
      have hu := AlgHom.congr_fun (hτ.1 u) (x' - y')
      have hv := AlgHom.congr_fun (hτ.1 v) b
      dsimp only [z]
      rw [map_sub, map_mul, AlgHom.commutes, show τ k ((B.map u).hom (x' - y')) = _ from hu,
        show τ k ((B.map v).hom b) = _ from hv, hb, ha, sub_self]
    obtain ⟨l, w, hw⟩ := hτ.2.2 k z hz
    have hzero : Ideal.Quotient.mk (hIdeal (B.obj l)) ((B.map (u ≫ w)).hom (x' - y')) = 0 := by
      have hw' : (B.map w).hom ((B.map u).hom (x' - y')) =
          (B.map w).hom ((B.map v).hom b) * algebraMap S (B.obj l) h := by
        dsimp only [z] at hw
        rw [map_sub, map_mul, AlgHom.commutes, sub_eq_zero] at hw
        exact hw
      rw [approx_map_comp B, AlgHom.comp_apply, hw']
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
    refine ⟨l, u ≫ w, ?_⟩
    change Ideal.Quotient.mk (hIdeal (B.obj l)) ((B.map (u ≫ w)).hom x') =
      Ideal.Quotient.mk (hIdeal (B.obj l)) ((B.map (u ≫ w)).hom y')
    rw [map_sub, map_sub, sub_eq_zero] at hzero
    exact hzero
end

section

open KaehlerDifferential

section
variable {B C D' : Type} [CommRing B] [CommRing C] [CommRing D']
/-- The semilinear map on Kähler differentials induced by a ring homomorphism. -/
private def kMap (f : B →+* C) : Ω[B⁄ℤ] →ₛₗ[f] Ω[C⁄ℤ] :=
  let : Algebra B C := f.toAlgebra
  let : IsScalarTower ℤ B C := IsScalarTower.of_algebraMap_eq fun z ↦ (map_intCast f z).symm
  { toFun := map ℤ ℤ B C
    map_add' := map_add _
    map_smul' := fun a x ↦ by
      rw [(map ℤ ℤ B C).map_smul, ← algebraMap_smul C]
      rfl }
private theorem kMap_D (f : B →+* C) (a : B) : kMap f (D ℤ B a) = D ℤ C (f a) := by
  let : Algebra B C := f.toAlgebra
  let : IsScalarTower ℤ B C := IsScalarTower.of_algebraMap_eq fun z ↦ (map_intCast f z).symm
  exact map_D ℤ ℤ B C a
private theorem kMap_ext {P : Type} [AddCommGroup P] [Module C P] {f : B →+* C}
    {a b : Ω[B⁄ℤ] →ₛₗ[f] P} (h : ∀ x, a (D ℤ B x) = b (D ℤ B x)) : a = b := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span B (Set.range (D ℤ B)) := by rw [span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨z, rfl⟩ := hy; exact h z
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul r y _ hy => rw [map_smulₛₗ, map_smulₛₗ, hy]
private theorem kMap_comp (f : B →+* C) (g : C →+* D') (x : Ω[B⁄ℤ]) :
    kMap g (kMap f x) = kMap (g.comp f) x := by
  let : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  exact LinearMap.congr_fun (kMap_ext (a := (kMap g).comp (kMap f)) (b := kMap (g.comp f))
    fun a ↦ by rw [LinearMap.comp_apply, kMap_D, kMap_D, kMap_D]; rfl) x
private theorem kMap_id (x : Ω[B⁄ℤ]) : kMap (RingHom.id B) x = x :=
  LinearMap.congr_fun (kMap_ext (a := kMap (RingHom.id B)) (b := LinearMap.id)
    fun a ↦ by rw [kMap_D]; rfl) x
end

section
variable {J : Type} [SmallCategory J] [IsFiltered J]
variable (F : J ⥤ CommRingCat.{0}) (c : Cocone F) (hc : IsColimit c)

private def extMap {B C : CommRingCat.{0}} (f : B ⟶ C) :
    ExteriorAlgebra B Ω[B⁄ℤ] →+* ExteriorAlgebra C Ω[C⁄ℤ] :=
  ExteriorAlgebra.mapₛₗ f.hom (kMap f.hom)

private theorem extMap_comp {B C D : CommRingCat.{0}} (f : B ⟶ C) (g : C ⟶ D) :
    extMap (f ≫ g) = (extMap g).comp (extMap f) := by
  apply RingHom.ext
  intro x
  exact ExteriorAlgebra.mapₛₗ_eq_comp _ _ _ (fun _ ↦ rfl)
    (fun m ↦ (kMap_comp f.hom g.hom m).symm) x

/-- The diagram of full exterior algebras of differentials, over varying coefficient rings. -/
private def extDiag : J ⥤ RingCat.{0} where
  obj i := RingCat.of (ExteriorAlgebra (F.obj i) Ω[F.obj i⁄ℤ])
  map f := RingCat.ofHom (extMap (F.map f))
  map_id i := by
    rw [F.map_id]
    apply RingCat.hom_ext
    apply RingHom.ext
    intro x
    exact ExteriorAlgebra.mapₛₗ_eq_self _ (fun _ ↦ rfl) (fun m ↦ kMap_id m) x
  map_comp f g := by
    rw [F.map_comp, extMap_comp]
    rfl

end


section
variable {J : Type} [SmallCategory J] [IsFiltered J]
variable {F : J ⥤ CommRingCat.{0}} {c : Cocone F}

/-- A relation between exterior forms in the colimit already holds at a later stage.
Construct a central algebra map and a derivation into the filtered colimit of the exterior
algebras, then use the universal property of Kähler differentials and the exterior algebra. -/
private theorem exteriorEventuallyZero (hc : IsColimit c) (i : J)
    (z : ExteriorAlgebra (F.obj i) Ω[F.obj i⁄ℤ]) (hz : extMap (c.ι.app i) z = 0) :
    ∃ (k : J) (u : i ⟶ k), extMap (F.map u) z = 0 := by
  let : Nonempty J := IsFiltered.nonempty
  let E := extDiag F
  let C := colimit E
  let t (i : J) : ExteriorAlgebra (F.obj i) Ω[F.obj i⁄ℤ] →+* C :=
    (colimit.ι E i).hom
  let hc' := isColimitOfPreserves (forget CommRingCat) hc
  let hE := isColimitOfPreserves (forget RingCat) (colimit.isColimit E)
  have ht {i k : J} (u : i ⟶ k) (x : ExteriorAlgebra (F.obj i) Ω[F.obj i⁄ℤ]) :
      t k (extMap (F.map u) x) = t i x :=
    ConcreteCategory.congr_hom (colimit.w E u) x
  let aC : Cocone (F ⋙ forget CommRingCat) :=
    { pt := C
      ι :=
        { app := fun i ↦ ↾fun x ↦ t i (algebraMap (F.obj i) _ x)
          naturality := fun i k u ↦ by
            ext x
            change t k (algebraMap (F.obj k) _ (F.map u x)) = t i (algebraMap (F.obj i) _ x)
            rw [← ExteriorAlgebra.mapₛₗ_algebraMap (F.map u).hom (kMap (F.map u).hom)]
            exact ht u _ } }
  let a := hc'.desc aC
  have ha (i : J) (x : F.obj i) : a (c.ι.app i x) = t i (algebraMap (F.obj i) _ x) :=
    ConcreteCategory.congr_hom (hc'.fac aC i) x
  have ha₂ (x y : c.pt) : ∃ (i : J) (x' y' : F.obj i),
      c.ι.app i x' = x ∧ c.ι.app i y' = y :=
    Types.FilteredColimit.jointly_surjective_of_isColimit₂ hc' x y
  let a' : c.pt →+* C :=
    { toFun := a
      map_zero' := by
        let i := Classical.arbitrary J
        rw [← (c.ι.app i).hom.map_zero, ha, map_zero, map_zero]
      map_one' := by
        let i := Classical.arbitrary J
        rw [← (c.ι.app i).hom.map_one, ha, map_one, map_one]
      map_add' := fun x y ↦ by
        obtain ⟨i, x', y', rfl, rfl⟩ := ha₂ x y
        rw [← (c.ι.app i).hom.map_add, ha, ha, ha, map_add, map_add]
      map_mul' := fun x y ↦ by
        obtain ⟨i, x', y', rfl, rfl⟩ := ha₂ x y
        rw [← (c.ι.app i).hom.map_mul, ha, ha, ha, map_mul, map_mul] }
  have ha' (i : J) (x : F.obj i) :
      a' (c.ι.app i x) = t i (algebraMap (F.obj i) _ x) := ha i x
  have hcentral (x : c.pt) (y : C) : a' x * y = y * a' x := by
    obtain ⟨i, x', rfl⟩ := Types.jointly_surjective_of_isColimit hc' x
    obtain ⟨j, y', rfl⟩ := Types.jointly_surjective_of_isColimit hE y
    let k := IsFiltered.max i j
    let u := IsFiltered.leftToMax i j
    let v := IsFiltered.rightToMax i j
    have eqx : c.ι.app k (F.map u x') = c.ι.app i x' := ConcreteCategory.congr_hom (c.w u) x'
    change a' (c.ι.app i x') * t j y' = t j y' * a' (c.ι.app i x')
    rw [← eqx, ha', ← ht v y', ← map_mul, ← map_mul, Algebra.commutes]
  let : Algebra c.pt C := a'.toAlgebra' hcentral
  let dC : Cocone (F ⋙ forget CommRingCat) :=
    { pt := C
      ι :=
        { app := fun i ↦ ↾fun x ↦ t i (ExteriorAlgebra.ι (F.obj i) (D ℤ (F.obj i) x))
          naturality := fun i k u ↦ by
            ext x
            change t k (ExteriorAlgebra.ι (F.obj k) (D ℤ (F.obj k) (F.map u x))) = _
            rw [← kMap_D (F.map u).hom, ← ExteriorAlgebra.mapₛₗ_ι]
            exact ht u _ } }
  let d := hc'.desc dC
  have hd (i : J) (x : F.obj i) : d (c.ι.app i x) =
      t i (ExteriorAlgebra.ι (F.obj i) (D ℤ (F.obj i) x)) :=
    ConcreteCategory.congr_hom (hc'.fac dC i) x
  let d' : c.pt →+ C :=
    { toFun := d
      map_zero' := by
        let i := Classical.arbitrary J
        rw [← (c.ι.app i).hom.map_zero, hd, map_zero, map_zero, map_zero]
      map_add' := fun x y ↦ by
        obtain ⟨i, x', y', rfl, rfl⟩ := ha₂ x y
        rw [← (c.ι.app i).hom.map_add, hd, hd, hd, map_add, map_add, map_add] }
  let δ : Derivation ℤ c.pt C := Derivation.mk' d'.toIntLinearMap (fun x y ↦ by
    obtain ⟨i, x', y', rfl, rfl⟩ := ha₂ x y
    change d (c.ι.app i x' * c.ι.app i y') = _ + _
    rw [← (c.ι.app i).hom.map_mul, hd, Algebra.smul_def, Algebra.smul_def]
    change _ = a' (c.ι.app i x') * d (c.ι.app i y') + a' (c.ι.app i y') * d (c.ι.app i x')
    rw [ha', ha', hd, hd, Derivation.leibniz, map_add, map_smul, map_smul,
      Algebra.smul_def, Algebra.smul_def, map_add, map_mul, map_mul])
  have hδ (i : J) (x : F.obj i) :
      δ (c.ι.app i x) = t i (ExteriorAlgebra.ι (F.obj i) (D ℤ (F.obj i) x)) := hd i x
  let γ := δ.liftKaehlerDifferential
  let f (i : J) : F.obj i →+* c.pt := (c.ι.app i).hom
  have hγat (i : J) (z : Ω[F.obj i⁄ℤ]) :
      γ (kMap (f i) z) = t i (ExteriorAlgebra.ι (F.obj i) z) := by
    have hz : z ∈ Submodule.span (F.obj i) (Set.range (D ℤ (F.obj i))) := by
      rw [span_range_derivation]; trivial
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      rw [kMap_D]
      change δ.liftKaehlerDifferential (D ℤ c.pt (f i x)) = _
      rw [Derivation.liftKaehlerDifferential_comp_D]
      exact hδ i x
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | smul a x _ hx =>
      simp only [map_smulₛₗ, hx, Algebra.smul_def, map_mul]
      exact congrArg (· * t i (ExteriorAlgebra.ι (F.obj i) x)) (ha' i a)
  have hγ (m : Ω[c.pt⁄ℤ]) : γ m * γ m = 0 := by
    -- Every differential is a finite sum of scalar multiples of generators;
    -- compare with a common stage through the semilinear Kähler map.
    have hgen : ∀ m : Ω[c.pt⁄ℤ], ∃ (i : J) (m' : Ω[F.obj i⁄ℤ]), kMap (c.ι.app i).hom m' = m := by
      intro m
      have hm : m ∈ Submodule.span c.pt (Set.range (D ℤ c.pt)) := by
        rw [span_range_derivation]; trivial
      induction hm using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, rfl⟩ := hy
        obtain ⟨i, x', rfl⟩ := Types.jointly_surjective_of_isColimit hc' x
        exact ⟨i, D ℤ (F.obj i) x', kMap_D _ _⟩
      | zero =>
        exact ⟨Classical.arbitrary J, 0, map_zero _⟩
      | add x y _ _ hx hy =>
        obtain ⟨i, x', rfl⟩ := hx
        obtain ⟨j, y', rfl⟩ := hy
        let k := IsFiltered.max i j
        let u := IsFiltered.leftToMax i j
        let v := IsFiltered.rightToMax i j
        refine ⟨k, kMap (F.map u).hom x' + kMap (F.map v).hom y', ?_⟩
        rw [map_add, kMap_comp, kMap_comp]
        exact congrArg₂ (· + ·)
          (congrArg (fun f : F.obj i →+* c.pt ↦ kMap f x') (congrArg CommRingCat.Hom.hom (c.w u)))
          (congrArg (fun f : F.obj j →+* c.pt ↦ kMap f y') (congrArg CommRingCat.Hom.hom (c.w v)))
      | smul a x _ hx =>
        obtain ⟨i, a', rfl⟩ := Types.jointly_surjective_of_isColimit hc' a
        obtain ⟨j, x', rfl⟩ := hx
        let k := IsFiltered.max i j
        let u := IsFiltered.leftToMax i j
        let v := IsFiltered.rightToMax i j
        refine ⟨k, (F.map u a') • kMap (F.map v).hom x', ?_⟩
        rw [map_smulₛₗ, kMap_comp]
        exact congrArg₂ (· • ·) (ConcreteCategory.congr_hom (c.w u) a')
          (congrArg (fun f : F.obj j →+* c.pt ↦ kMap f x') (congrArg CommRingCat.Hom.hom (c.w v)))
    obtain ⟨i, m', rfl⟩ := hgen m
    rw [hγat i m', ← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]
  let p := ExteriorAlgebra.lift c.pt ⟨γ, hγ⟩
  have he (i : J) : p.toRingHom.comp (extMap (c.ι.app i)) = t i := by
    apply ExteriorAlgebra.ringHom_ext
    · intro a
      change p (ExteriorAlgebra.mapₛₗ (f i) (kMap (f i)) (algebraMap (F.obj i) _ a)) = _
      rw [ExteriorAlgebra.mapₛₗ_algebraMap, AlgHom.commutes]
      exact ha' i a
    · intro z
      change p (ExteriorAlgebra.mapₛₗ (f i) (kMap (f i)) (ExteriorAlgebra.ι (F.obj i) z)) = _
      rw [ExteriorAlgebra.mapₛₗ_ι, ExteriorAlgebra.lift_ι_apply]
      exact hγat i z
  have hzero : t i z = t i 0 := by
    rw [← RingHom.congr_fun (he i) z]
    change p (extMap (c.ι.app i) z) = t i 0
    rw [hz, map_zero, map_zero]
  obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' hE z 0).mp hzero
  change extMap (F.map u) z = extMap (F.map u) 0 at hu
  exact ⟨k, u, hu.trans (map_zero _)⟩
end

section
open Masullo.ADI.EtaleSite
variable {A B : Type} [CommRing A] [CommRing B]

/-- The ordinary pullback on a fixed degree agrees with the graded exterior-algebra map. -/
private theorem ordinaryMap_coe (u : A →+* B) (r : ℕ) (x : ⋀[A]^r Ω[A⁄ℤ]) :
    ((ordinaryMap u).f r x : ⋀[B]^r Ω[B⁄ℤ]).val =
      ExteriorAlgebra.mapₛₗ u (kMap u) x := by
  let g : ⋀[A]^r Ω[A⁄ℤ] →ₗ[ℤ] ⋀[B]^r Ω[B⁄ℤ] := ((ordinaryMap u).f r).hom
  change (g x).val = _
  have hs := Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ) (D ℤ A)
    (span_range_derivation ℤ A) r
  have hx : x ∈ Submodule.span ℤ
      (Set.range fun b : Fin (r + 1) → A ↦
        b 0 • exteriorPower.ιMulti A r (fun k ↦ D ℤ A (b k.succ))) := by
    rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    have he := ordinaryMap_apply u r (b 0) (fun k ↦ b k.succ)
    change g (b 0 • exteriorPower.ιMulti A r (fun k ↦ D ℤ A (b k.succ))) = _ at he
    rw [he]
    change u (b 0) • (ExteriorAlgebra.ιMulti B r (fun k ↦ D ℤ B (u (b k.succ)))) =
      ExteriorAlgebra.mapₛₗ u (kMap u)
        (b 0 • ExteriorAlgebra.ιMulti A r (fun k ↦ D ℤ A (b k.succ)))
    rw [ExteriorAlgebra.mapₛₗ_smul, ExteriorAlgebra.mapₛₗ_ιMulti]
    simp only [kMap_D]
  | zero => simp only [map_zero, Submodule.coe_zero]
  | add x y _ _ hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | smul a x _ hx =>
    rw [map_smul]
    change a • (g x).val = ExteriorAlgebra.mapₛₗ u (kMap u) (a • x.val)
    rw [map_zsmul, hx]
end

section
open Masullo.ADI.EtaleSite
variable {J : Type} [SmallCategory J] [IsFiltered J]
variable {F : J ⥤ CommRingCat.{0}} {c : Cocone F}

private theorem formsEventuallyZero (hc : IsColimit c) (i : J) (r : ℕ)
    (z : ⋀[F.obj i]^r Ω[F.obj i⁄ℤ]) (hz : (ordinaryMap (c.ι.app i).hom).f r z = 0) :
    ∃ (k : J) (u : i ⟶ k), (ordinaryMap (F.map u).hom).f r z = 0 := by
  have h0 : extMap (c.ι.app i) z = 0 := by
    exact (ordinaryMap_coe (c.ι.app i).hom r z).symm.trans (congrArg Subtype.val hz)
  obtain ⟨k, u, hu⟩ := exteriorEventuallyZero hc i z h0
  refine ⟨k, u, Subtype.ext ?_⟩
  exact (ordinaryMap_coe (F.map u).hom r z).trans hu
end

open Masullo.ADI.EtaleSite
section
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

private theorem ordinaryComp (f : A →+* B) (g : B →+* C) :
    ordinaryMap (g.comp f) = ordinaryMap f ≫ ordinaryMap g := by
  apply (exists_ordinaryMap (g.comp f)).unique
  · exact ordinaryMap_apply (g.comp f)
  · intro r b a
    change (ordinaryMap g).f r ((ordinaryMap f).f r _) = _
    rw [ordinaryMap_apply, ordinaryMap_apply]
    rfl

private theorem ordinaryId : ordinaryMap (RingHom.id A) = 𝟙 (deRhamComplex ℤ A) := by
  apply (exists_ordinaryMap (RingHom.id A)).unique
  · exact ordinaryMap_apply _
  · intro r b a
    rfl
end

section
variable {J : Type} [SmallCategory J] [IsFiltered J]
variable {F : J ⥤ CommRingCat.{0}} {c : Cocone F}

/-- A finite tuple of elements in a filtered ring colimit lifts to a single stage. -/
private theorem liftTuple (hc : IsColimit c) (n : ℕ) (b : Fin n → c.pt) :
    ∃ (i : J) (a : Fin n → F.obj i), ∀ k, c.ι.app i (a k) = b k := by
  let hC := isColimitOfPreserves (forget CommRingCat) hc
  induction n with
  | zero => exact ⟨IsFiltered.nonempty.some, Fin.elim0, fun k ↦ k.elim0⟩
  | succ n ih =>
    obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit hC (b 0)
    obtain ⟨j, a, ha⟩ := ih (fun k ↦ b k.succ)
    let k := IsFiltered.max i j
    let u := IsFiltered.leftToMax i j
    let v := IsFiltered.rightToMax i j
    refine ⟨k, Fin.cons (F.map u x) (fun l ↦ F.map v (a l)), ?_⟩
    intro l
    refine Fin.cases ?_ (fun l ↦ ?_) l
    · exact (ConcreteCategory.congr_hom (c.w u) x).trans hx
    · exact (ConcreteCategory.congr_hom (c.w v) (a l)).trans (ha l)

/-- Elementary differential forms lift to a stage, as do finite sums of them. -/
private theorem formsJointlySurj (hc : IsColimit c) (r : ℕ) (x : ⋀[c.pt]^r Ω[c.pt⁄ℤ]) :
    ∃ (i : J) (y : ⋀[F.obj i]^r Ω[F.obj i⁄ℤ]), (ordinaryMap (c.ι.app i).hom).f r y = x := by
  have hs := Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ) (D ℤ c.pt)
    (span_range_derivation ℤ c.pt) r
  have hx : x ∈ Submodule.span ℤ
      (Set.range fun b : Fin (r + 1) → c.pt ↦
        b 0 • exteriorPower.ιMulti c.pt r (fun k ↦ D ℤ c.pt (b k.succ))) := by
    rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    obtain ⟨i, a, ha⟩ := liftTuple hc (r + 1) b
    refine ⟨i, a 0 • exteriorPower.ιMulti (F.obj i) r (fun k ↦ D ℤ (F.obj i) (a k.succ)), ?_⟩
    rw [ordinaryMap_apply, ha 0]
    congr 2
    funext k
    exact congrArg (D ℤ c.pt) (ha k.succ)
  | zero =>
    exact ⟨IsFiltered.nonempty.some, 0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, a, rfl⟩ := hx
    obtain ⟨j, b, rfl⟩ := hy
    let k := IsFiltered.max i j
    let u := IsFiltered.leftToMax i j
    let v := IsFiltered.rightToMax i j
    refine ⟨k, (ordinaryMap (F.map u).hom).f r a + (ordinaryMap (F.map v).hom).f r b, ?_⟩
    rw [map_add]
    exact congrArg₂ (· + ·)
      (by
        have h := ordinaryComp (F.map u).hom (c.ι.app k).hom
        rw [show (c.ι.app k).hom.comp (F.map u).hom = (c.ι.app i).hom from
          congrArg CommRingCat.Hom.hom (c.w u)] at h
        exact (ConcreteCategory.congr_hom (congrArg (fun (f : deRhamComplex ℤ (F.obj i) ⟶ deRhamComplex ℤ c.pt) ↦ f.f r) h) a).symm)
      (by
        have h := ordinaryComp (F.map v).hom (c.ι.app k).hom
        rw [show (c.ι.app k).hom.comp (F.map v).hom = (c.ι.app j).hom from
          congrArg CommRingCat.Hom.hom (c.w v)] at h
        exact (ConcreteCategory.congr_hom (congrArg (fun (f : deRhamComplex ℤ (F.obj j) ⟶ deRhamComplex ℤ c.pt) ↦ f.f r) h) b).symm)
  | smul a x _ hx =>
    obtain ⟨i, y, rfl⟩ := hx
    exact ⟨i, a • y, ((ordinaryMap (c.ι.app i).hom).f r).hom.map_smul a y⟩

end

section

@[implicit_reducible] private def ordinaryFunctor : CommRingCat.{0} ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ where
  obj B := deRhamComplex ℤ B
  map u := ordinaryMap u.hom
  map_id _ := ordinaryId
  map_comp u v := ordinaryComp u.hom v.hom

/-- The ordinary de Rham complex preserves the filtered colimit of rings. -/
private def ordinaryColimit {J : Type} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommRingCat.{0}} {c : Cocone F} (hc : IsColimit c) :
    IsColimit (ordinaryFunctor.mapCocone c) := by
  apply HomologicalComplex.isColimitOfEval
  intro r
  apply isColimitOfReflects (forget (ModuleCat.{0} ℤ))
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨i, y, hy⟩ := formsJointlySurj hc r x
    exact ⟨i, y, hy.symm⟩
  · intro i x y hxy
    change ⋀[F.obj i]^r Ω[F.obj i⁄ℤ] at x y
    let g : ⋀[F.obj i]^r Ω[F.obj i⁄ℤ] →ₗ[ℤ] ⋀[c.pt]^r Ω[c.pt⁄ℤ] :=
      ((ordinaryMap (c.ι.app i).hom).f r).hom
    change g x = g y at hxy
    have hzero : g (x-y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    obtain ⟨k, u, hu⟩ := formsEventuallyZero hc i r (x-y) hzero
    exact ⟨k, u, sub_eq_zero.mp ((map_sub ((ordinaryMap (F.map u).hom).f r).hom x y).symm.trans hu)⟩

local notation "emb" => ComplexShape.embeddingUpNat

private def ordinarySh : CommRingCat.{0} ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  ordinaryFunctor ⋙ (ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _

private theorem extendPreservesColimit {J : Type} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh)) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  by_cases hn : ∃ k, ComplexShape.embeddingUpNat.f k = n
  · obtain ⟨k, hk⟩ := hn
    exact preservesColimitsOfShape_of_natIso (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso _ hk).symm
  · apply Functor.preservesColimitsOfShape_of_isZero
    apply (IsZero.iff_id_eq_zero _).mpr
    apply NatTrans.ext
    funext X
    exact (X.isZero_extend_X emb n (fun k hk ↦ hn ⟨k, hk⟩)).eq_of_src _ _

/-- The same colimit after restriction of scalars and extension to integer degrees. -/
private def ordinaryShColimit {J : Type} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommRingCat.{0}} {c : Cocone F} (hc : IsColimit c) :
    IsColimit (ordinarySh.mapCocone c) := by
  let E := (ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)
  have : PreservesColimitsOfShape J E := by
    apply HomologicalComplex.preservesColimitsOfShape_of_eval
    intro n
    exact inferInstanceAs (PreservesColimitsOfShape J
      (HomologicalComplex.eval _ _ n ⋙ ModuleCat.restrictScalars ADII.completedBaseAug))
  let : PreservesColimitsOfShape J (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh)) :=
    extendPreservesColimit
  exact isColimitOfPreserves (E ⋙ ComplexShape.embeddingUpNat.extendFunctor _) (ordinaryColimit hc)

end

end

section

open CochainComplex CochainComplex.mappingCone
local notation:max "Cx" R:arg => CochainComplex (ModuleCat R) ℤ

section
variable {J : Type} [SmallCategory J]
variable {F : J ⥤ Cx Sh} {c : Cocone F} [HasColimitsOfShape J (ModuleCat.{0} Sh)]

/-- The scalar cone commutes with colimits, degreewise by the universal property of its
two summands. -/
private def derivedRedColimit (hc : IsColimit c) (m : ℕ+) :
    IsColimit ((derivedRedFunctor m).mapCocone c) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  let s (X : Cx Sh) : X ⟶ X := (hSh ^ (m : ℕ)) • 𝟙 X
  let l (X : Cx Sh) : X.X (n+1) ⟶ (derivedRed m X).X n :=
    (mappingCone.inl (s X)).v (n+1) n (by omega)
  let r (X : Cx Sh) : X.X n ⟶ (derivedRed m X).X n :=
    (mappingCone.inr (s X)).f n
  let p (X : Cx Sh) : (derivedRed m X).X n ⟶ X.X (n+1) :=
    (mappingCone.fst (s X)).val.v n (n+1) rfl
  let q (X : Cx Sh) : (derivedRed m X).X n ⟶ X.X n :=
    (mappingCone.snd (s X)).v n n (add_zero n)
  have hl {X Y : Cx Sh} (u : X ⟶ Y) :
      l X ≫ (derivedRedMap m u).f n = u.f (n+1) ≫ l Y := by
    dsimp only [l, s, derivedRedMap, mappingCone.map]
    erw [mappingCone.inl_v_desc_f,
      HomComplex.Cochain.comp_v _ _ (zero_add (-1)) (n+1) (n+1) n (add_zero _) (by omega),
      HomComplex.Cochain.ofHom_v]
    rfl
  have hr {X Y : Cx Sh} (u : X ⟶ Y) :
      r X ≫ (derivedRedMap m u).f n = u.f n ≫ r Y := by
    dsimp only [r, s, derivedRedMap, mappingCone.map]
    erw [mappingCone.inr_f_desc_f, HomologicalComplex.comp_f]
  have huv (X : Cx Sh) {W : ModuleCat.{0} Sh} (a : X.X (n+1) ⟶ W) (b : X.X n ⟶ W) :
      l X ≫ (p X ≫ a + q X ≫ b) = a ∧ r X ≫ (p X ≫ a + q X ≫ b) = b := by
    constructor
    · dsimp only [l, p, q, s]
      erw [Preadditive.comp_add, inl_v_fst_v_assoc, inl_v_snd_v_assoc, zero_comp, add_zero]
    · dsimp only [r, p, q, s]
      erw [Preadditive.comp_add, inr_f_fst_v_assoc, inr_f_snd_v_assoc, zero_comp, zero_add]
  let E := HomologicalComplex.eval (ModuleCat.{0} Sh) (.up ℤ)
  let hc₁ := isColimitOfPreserves (E (n+1)) hc
  let hc₂ := isColimitOfPreserves (E n) hc
  let V := (E n).mapCocone ((derivedRedFunctor m).mapCocone c)
  let a (t : Cocone ((F ⋙ derivedRedFunctor m) ⋙ E n)) : Cocone (F ⋙ E (n+1)) :=
    { pt := t.pt
      ι :=
        { app := fun i ↦ l (F.obj i) ≫ t.ι.app i
          naturality := fun i j u ↦ by
            erw [Functor.const_obj_map, Category.comp_id]
            have h := t.w u
            change (derivedRedMap m (F.map u)).f n ≫ t.ι.app j = t.ι.app i at h
            change (F.map u).f (n+1) ≫ l (F.obj j) ≫ t.ι.app j = _
            erw [← Category.assoc, ← hl, Category.assoc, h] } }
  let b (t : Cocone ((F ⋙ derivedRedFunctor m) ⋙ E n)) : Cocone (F ⋙ E n) :=
    { pt := t.pt
      ι :=
        { app := fun i ↦ r (F.obj i) ≫ t.ι.app i
          naturality := fun i j u ↦ by
            erw [Functor.const_obj_map, Category.comp_id]
            have h := t.w u
            change (derivedRedMap m (F.map u)).f n ≫ t.ι.app j = t.ι.app i at h
            change (F.map u).f n ≫ r (F.obj j) ≫ t.ι.app j = _
            erw [← Category.assoc, ← hr, Category.assoc, h] } }
  let d (t : Cocone ((F ⋙ derivedRedFunctor m) ⋙ E n)) : V.pt ⟶ t.pt :=
    p c.pt ≫ hc₁.desc (a t) + q c.pt ≫ hc₂.desc (b t)
  have hd₁ (t : Cocone ((F ⋙ derivedRedFunctor m) ⋙ E n)) :
      l c.pt ≫ d t = hc₁.desc (a t) := (huv _ _ _).1
  have hd₂ (t : Cocone ((F ⋙ derivedRedFunctor m) ⋙ E n)) :
      r c.pt ≫ d t = hc₂.desc (b t) := (huv _ _ _).2
  refine { desc := d, fac := ?_, uniq := ?_ }
  · intro t i
    change (derivedRedMap m (c.ι.app i)).f n ≫ d t = t.ι.app i
    apply mappingCone.ext_from (s (F.obj i)) (n+1) n rfl
    · change l (F.obj i) ≫ _ = _
      erw [← Category.assoc, hl, Category.assoc, hd₁]
      exact hc₁.fac (a t) i
    · change r (F.obj i) ≫ _ = _
      erw [← Category.assoc, hr, Category.assoc, hd₂]
      exact hc₂.fac (b t) i
  · intro t e he
    apply mappingCone.ext_from (s c.pt) (n+1) n rfl
    · change l c.pt ≫ e = l c.pt ≫ d t
      rw [hd₁]
      apply hc₁.hom_ext
      intro i
      have hi := he i
      change (derivedRedMap m (c.ι.app i)).f n ≫ e = t.ι.app i at hi
      change (c.ι.app i).f (n+1) ≫ l c.pt ≫ e = _
      erw [← Category.assoc, ← hl, Category.assoc, hi]
      exact (hc₁.fac (a t) i).symm
    · change r c.pt ≫ e = r c.pt ≫ d t
      rw [hd₂]
      apply hc₂.hom_ext
      intro i
      have hi := he i
      change (derivedRedMap m (c.ι.app i)).f n ≫ e = t.ι.app i at hi
      change (c.ι.app i).f n ≫ r c.pt ≫ e = _
      erw [← Category.assoc, ← hr, Category.assoc, hi]
      exact (hc₂.fac (b t) i).symm

end

end

section

open Pretriangulated CochainComplex CochainComplex.mappingCone
open Masullo.ADIV.PrimeComparison.FiniteFixed (exchangeIso)

section
variable {R : Type} [CommRing R]
local notation:max "Cx" R:arg => CochainComplex (ModuleCat R) ℤ

private theorem scalarComm (r : R) {X Y : Cx R} (f : X ⟶ Y) :
    (r • 𝟙 X) ≫ f = f ≫ (r • 𝟙 Y) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

private theorem scalarMap (r : R) {X Y : Cx R} (f : X ⟶ Y) :
    mappingCone.map f f (r • 𝟙 X) (r • 𝟙 Y) (scalarComm r f).symm =
      r • 𝟙 (mappingCone f) := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  simp [mappingCone.map, Linear.smul_comp, Linear.comp_smul]

/-- A scalar reduction of a morphism is a quasi-isomorphism precisely when that scalar
acts invertibly on the morphism’s cone in the derived category. -/
private theorem scalarConeQuasiIso_iff (r : R) {X Y : Cx R} (f : X ⟶ Y) :
    QuasiIso (mappingCone.map (r • 𝟙 X) (r • 𝟙 Y) f f (scalarComm r f)) ↔
      IsIso (r • 𝟙 (DerivedCategory.Q.obj (mappingCone f))) := by
  let a := mappingCone.map (r • 𝟙 X) (r • 𝟙 Y) f f (scalarComm r f)
  let b := mappingCone.map f f (r • 𝟙 X) (r • 𝟙 Y) (scalarComm r f).symm
  let e : mappingCone a ≅ mappingCone b :=
    exchangeIso (r • 𝟙 X) (r • 𝟙 Y) f f (scalarComm r f)
  have hT (K L : Cx R) (u : K ⟶ L) :
      IsZero (DerivedCategory.Q.obj (mappingCone u)) ↔ IsIso (DerivedCategory.Q.map u) :=
    (DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle u)).isZero₃_iff_isIso₁
      (DerivedCategory.mappingCone_triangle_distinguished u)
  change QuasiIso a ↔ _
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← hT, ← DerivedCategory.Q.map_id,
    ← Functor.Linear.map_smul, ← scalarMap r f, ← hT]
  exact ⟨fun h ↦ h.of_iso (DerivedCategory.Q.mapIso e).symm,
    fun h ↦ h.of_iso (DerivedCategory.Q.mapIso e)⟩


end
section

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

private theorem hCompleteAt (X : CochainComplex (ModuleCat.{0} Sh) ℤ) (hc : IsHComplete X) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj X) hSh := by
  let U := ModuleCat.restrictScalars (algebraMap S Sh)
  have hC : IsDerivedComplete (hIdeal S)
      (DerivedCategory.Q.obj (restrictSh.obj X)) :=
    (Derived.complete_iff_derivedComplete _).mp hc
  have hh : IsDerivedComplete (hIdeal S) (U.mapDerivedCategory.obj (DerivedCategory.Q.obj X)) := by
    intro a ha
    exact (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
      (U.mapDerivedCategoryFactors.app X) a).mpr (hC a ha)
  have h' := (isDerivedComplete_restrictScalars_iff S Sh (algebraMap S Sh) (hIdeal S)
    (DerivedCategory.Q.obj X)).mp hh
  apply h'
  rw [hIdeal, Algebra.algebraMap_self_apply, Ideal.map_span, Set.image_singleton]
  exact Ideal.mem_span_singleton_self _

/-- On derived-complete complexes, a quasi-isomorphism modulo h is a quasi-isomorphism. -/
private theorem completeConeNakayama {X Y : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (f : X ⟶ Y) (hX : IsHComplete X) (hY : IsHComplete Y)
    (hf : QuasiIso (derivedRedMap 1 f)) : QuasiIso f := by
  have hi : IsIso (hSh • 𝟙 (DerivedCategory.Q.obj (mappingCone f))) := by
    let r : Sh := hSh ^ ((1 : ℕ+) : ℕ)
    have hr : r = hSh := pow_one _
    rw [← hr]
    exact (scalarConeQuasiIso_iff r f).mp hf
  let T := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)
  have : IsIso (hSh • 𝟙 T.obj₃) := hi
  have hT : T ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished f
  have hcomplete : IsDerivedCompleteAt T.obj₃ hSh :=
    isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang _ hT))
      (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor _ (1 : ℤ)) _ _ (hCompleteAt X hX))
      (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor _ (1 : ℤ)) _ _ (hCompleteAt Y hY))
  have hbij : Function.Bijective (fun g : T.obj₃ ⟶ T.obj₃ ↦ (hSh • 𝟙 T.obj₃) ≫ g) :=
    ⟨fun _ _ e ↦ (cancel_epi _).mp e,
      fun g ↦ ⟨inv (hSh • 𝟙 T.obj₃) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩
  have hz : IsZero T.obj₃ := (IsZero.iff_id_eq_zero _).mpr
    (DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hcomplete hbij (𝟙 _))
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact (T.isZero₃_iff_isIso₁ hT).mp hz
end

section
open Masullo.ADI.AffineDiagram
/-- The constructed localization at quasi-isomorphisms also detects quasi-isomorphisms. -/
private theorem sec5_quasiIso_of_qis_iso {X Y : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (f : X ⟶ Y) (hf : IsIso ((qis Sh).Q.map f)) : QuasiIso f := by
  have hinv : (qis Sh).IsInvertedBy (DerivedCategory.Q (C := ModuleCat.{0} Sh)) :=
    fun _ _ u hu ↦ (DerivedCategory.isIso_Q_map_iff_quasiIso _ u).mpr hu
  let H := Localization.Construction.lift (DerivedCategory.Q (C := ModuleCat.{0} Sh)) hinv
  have hfac : (qis Sh).Q ⋙ H = DerivedCategory.Q :=
    Localization.Construction.fac _ hinv
  have hiso : IsIso (((qis Sh).Q ⋙ H).map f) :=
    inferInstanceAs (IsIso (H.map ((qis Sh).Q.map f)))
  rw [hfac] at hiso
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hiso

/-- Recover the smooth complex using the singleton identity approximation and derived Nakayama. -/
private theorem approxSmoothClause {A : Type} [CommRing A] [Algebra S A]
    (T : CqSystem) (hA : IsRegularMap A) (hT : Admissible T)
    (L : CochainComplex (ModuleCat.{0} Sh) ℤ) (hL : IsRegularComplex T A L)
    (hs : Algebra.Smooth S A) :
    Nonempty (DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj (Cq (T.M (CommAlgCat.of S A) hs))) := by
  obtain ⟨Y, c, κ, hc, hκ⟩ := hL
  let J := Discrete PUnit
  let B : J ⥤ CommAlgCat.{0} S := (Functor.const J).obj (CommAlgCat.of S A)
  let τ : ∀ j, B.obj j →ₐ[S] A := fun _ ↦ AlgHom.id S _
  have hB (j : J) : Algebra.Smooth S (B.obj j) := hs
  have hτ : IsRingColimit B τ :=
    ⟨fun _ ↦ AlgHom.comp_id _, fun a ↦ ⟨⟨PUnit.unit⟩, a, rfl⟩,
      fun i x hx ↦ ⟨i, 𝟙 i, hx⟩⟩
  let F := approxFunctor B hB τ hτ.1
  let G := F ⋙ cqDiagram T A
  let X := Cq (T.M (CommAlgCat.of S A) hs)
  let j : J := ⟨PUnit.unit⟩
  let cX : Cocone G :=
    { pt := X,
      ι :=
        { app := fun i ↦ 𝟙 X
          naturality := fun i k u ↦ by
            rw [Functor.const_obj_map]
            change T.θ hs hs (AlgHom.id S A) ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X
            rw [T.map_id] } }
  have hcX : IsColimit cX :=
    { desc := fun s ↦ s.ι.app j
      fac := fun s i ↦ by
        rw [show i = j from Subsingleton.elim _ _]
        exact Category.id_comp _
      uniq := fun s m e ↦ (Category.id_comp m).symm.trans (e j) }
  have hcv := (smoothFinality T hA hT B hB τ hτ Y c).mp hc
  rw [sec5_realizesColimit_iff] at hcv
  let cY := Cocone.mk Y (Functor.whiskerLeft F c)
  let e := hcX.coconePointUniqueUpToIso (colimit.isColimit G)
  let g : X ⟶ Y := hcX.desc cY
  have hg : g = e.hom ≫ colimit.desc G cY := by
    apply hcX.hom_ext
    intro i
    rw [hcX.fac, ← Category.assoc, IsColimit.comp_coconePointUniqueUpToIso_hom]
    exact (colimit.ι_desc cY i).symm
  have hgq : QuasiIso g := by
    have hi : IsIso ((qis Sh).Q.map g) := by
      rw [hg, Functor.map_comp]
      exact IsIso.comp_isIso
    exact sec5_quasiIso_of_qis_iso g hi
  have hf : QuasiIso (derivedRedMap 1 (g ≫ κ)) := by
    change QuasiIso ((derivedRedFunctor 1).map (g ≫ κ))
    rw [Functor.map_comp]
    exact quasiIso_comp _ _ (hφ := derivedRedMap_quasiIso 1 g hgq) (hφ' := hκ.2)
  have hcomplete : IsHComplete X := (T.M (CommAlgCat.of S A) hs).global.2.1 _
  have hq := completeConeNakayama (g ≫ κ) hcomplete hκ.1 hf
  let : IsIso (DerivedCategory.Q.map (g ≫ κ)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  exact ⟨(asIso (DerivedCategory.Q.map (g ≫ κ))).symm⟩
end

end

section SmoothApproximation

variable {A : Type} [CommRing A] [Algebra S A]

/-- Paper: Complete Lemma A.5.10.5, p. 561, `lem:i46-approx-fibre`, display (A.5.10.3), TeX 5585–5601. For
`S → A` regular and an admissible system, `L(A) ⊗^L_Ŝ ℤ ≃ Ω^•_{(A/hA)/ℤ}` (with the derived reduction represented by the
cofibre of `h` and the de Rham complex regarded over `Ŝ` through `q ↦ 1`). If `A` is smooth (and
finitely presented) over `S`, the construction recovers `C_q(Spec A)`. -/
theorem approxFibre (T : CqSystem) (_hA : IsRegularMap A) (_hT : Admissible T)
    (L : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (_hL : IsRegularComplex T A L) :
    Nonempty (DerivedCategory.Q.obj (derivedRed 1 L) ≅ DerivedCategory.Q.obj
      ((((ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)).obj
        (KaehlerDifferential.deRhamComplex ℤ (A ⧸ hIdeal A))).extend
          ComplexShape.embeddingUpNat)) ∧
      ∀ hs : Algebra.Smooth S A,
        Nonempty (DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj (Cq (T.M (CommAlgCat.of S A) hs))) := by
  refine ⟨?_, fun hs ↦ approxSmoothClause T _hA _hT L _hL hs⟩
  obtain ⟨J, _, _, B, cB, ⟨hcB⟩, ⟨eB⟩, hB⟩ := popescu A _hA
  let τ : ∀ j, B.obj j →ₐ[S] A := fun j ↦ (cB.ι.app j ≫ eB.hom).hom
  have hτ : IsRingColimit B τ := sa338_ringColimit cB hcB eB
  let P := approxFunctor B hB τ hτ.1
  let X := P ⋙ cqDiagram T A
  obtain ⟨Y, c, κ, hc, hκ⟩ := _hL
  have hc' := (smoothFinality T _hA _hT B hB τ hτ Y c).mp hc
  rw [sec5_realizesColimit_iff] at hc'
  let g := colimit.desc X (Cocone.mk Y (Functor.whiskerLeft P c))
  have hg : QuasiIso g := sec5_quasiIso_of_qis_iso g hc'
  have hred : QuasiIso (derivedRedMap 1 (g ≫ κ)) := by
    change QuasiIso ((derivedRedFunctor 1).map (g ≫ κ))
    rw [Functor.map_comp]
    exact quasiIso_comp _ _ (hφ := derivedRedMap_quasiIso 1 g hg) (hφ' := hκ.2)
  obtain ⟨G, e, he, D, d, hd, Z, l, r, hZ⟩ := _hT.2 A
  let eD : P ⋙ D ≅ X ⋙ derivedRedFunctor 1 :=
    NatIso.ofComponents (fun j ↦ d (P.obj j)) (fun u ↦ hd (P.map u))
  let eG : P ⋙ G ≅ fibreDiagram B ⋙ ordinarySh :=
    NatIso.ofComponents (fun j ↦ e (P.obj j)) (fun u ↦ he (P.map u))
  let l' := Functor.whiskerLeft P l
  let r' := Functor.whiskerLeft P r
  have hl' := sec5_colim_quasiIso l' (fun j ↦ (hZ (P.obj j)).1)
  have hr' := sec5_colim_quasiIso r' (fun j ↦ (hZ (P.obj j)).2)
  let eR := (colimit.isColimit (X ⋙ derivedRedFunctor 1)).coconePointUniqueUpToIso
    (derivedRedColimit (colimit.isColimit X) 1)
  let eC := (colimit.isColimit (fibreDiagram B ⋙ ordinarySh)).coconePointUniqueUpToIso
    (ordinaryShColimit (fibreColimit B τ hτ))
  let Q := DerivedCategory.Q (C := ModuleCat.{0} Sh)
  let : IsIso (Q.map (derivedRedMap 1 (g ≫ κ))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hred
  let : IsIso (Q.map (colimMap l')) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hl'
  let : IsIso (Q.map (colimMap r')) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hr'
  exact ⟨(asIso (Q.map (derivedRedMap 1 (g ≫ κ)))).symm ≪≫ Q.mapIso eR.symm ≪≫
    Q.mapIso (colim.mapIso eD).symm ≪≫ (asIso (Q.map (colimMap l'))).symm ≪≫
    asIso (Q.map (colimMap r')) ≪≫ Q.mapIso (colim.mapIso eG) ≪≫ Q.mapIso eC⟩

end SmoothApproximation

/-! ### Definition 5.10.5 and Lemma 5.10.6: inherited étale coordinates -/

section InheritedColimit

/-- Paper: Complete Definition A.5.10.6, p. 562, `def:i46-inherited-colimit`, first sentence, TeX 5603–5615. A
smooth `S`-algebra `B` with étale coordinates `t₁, …, t_d` (an affine chart), and a presentation of
`A = lim→_i B_i` by a filtered system of étale `B`-algebras with transition maps over `B`, each `B_i`
carrying the inherited coordinates (Definition 3.5.4). -/
structure InheritedPresentation (A : Type) [CommRing A] [Algebra S A] where
  /-- The base algebra `B` with its étale coordinates. -/
  base : AffineChart
  /-- The filtered index category. -/
  J : Type
  /-- The index category. -/
  [cat : SmallCategory J]
  /-- The index category is filtered. -/
  [filt : IsFiltered J]
  /-- The system `B_i` with its inherited coordinates. -/
  sys : J ⥤ AffineChart
  /-- The étale maps `B → B_i`. -/
  ι : ∀ i, base.ring →ₐ[S] (sys.obj i).ring
  /-- `B → B_i` is étale and the coordinates of `B_i` are inherited from `B`. -/
  inherited : ∀ i, EtaleSite.Inherited base (sys.obj i) (ι i)
  /-- Transition maps are over `B`. -/
  «over» : ∀ {i k} (u : i ⟶ k), AlgHom.comp (sys.map u) (ι i) = ι k
  /-- The maps `B_i → A`. -/
  τ : ∀ i, (sys.obj i).ring →ₐ[S] A
  /-- `A` is the colimit of the system. -/
  colim : (∀ {i k} (u : i ⟶ k), (τ k).comp (sys.map u) = τ i) ∧ (∀ a : A, ∃ i x, τ i x = a) ∧
    ∀ i (x : (sys.obj i).ring), τ i x = 0 → ∃ (k : J) (u : i ⟶ k),
      (show (sys.obj i).ring →ₐ[S] (sys.obj k).ring from sys.map u) x = 0

attribute [instance] InheritedPresentation.cat InheritedPresentation.filt

variable {A : Type} [CommRing A] [Algebra S A]

/-- Paper: Complete Definition A.5.10.6, p. 562. A strict diagram `Jd` of the completed Aomoto–Jackson
complexes `q-Ω^•_{B_i, t}` in the inherited coordinates, with the inherited restrictions as
transition maps: each transition acts coefficientwise by a completed algebra map extending
`B_i → B_k`, retaining the ordered tuple of exterior indices (as in
`EtaleSite.inherited_restriction`). -/
@[expose] def IsJacksonSystem (P : InheritedPresentation A)
    (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ) : Prop :=
  ∃ e : ∀ i, Jd.obj i ≅ (P.sys.obj i).chart.complex,
    ∀ {i k} (u : i ⟶ k), ∃ (v : (P.sys.obj i).dim = (P.sys.obj k).dim)
      (α : AdicCompletion (hIdeal (P.sys.obj i).ring) (P.sys.obj i).ring →ₐ[S]
        AdicCompletion (hIdeal (P.sys.obj k).ring) (P.sys.obj k).ring),
      (∀ x, α (algebraMap (P.sys.obj i).ring _ x) = algebraMap (P.sys.obj k).ring _
        ((show (P.sys.obj i).ring →ₐ[S] (P.sys.obj k).ring from P.sys.map u) x)) ∧
      ∀ r x (I : Fin r ↪o Fin (P.sys.obj i).dim),
        ((e i).inv ≫ Jd.map u ≫ (e k).hom).f r x (I.trans (Fin.castOrderIso v).toOrderEmbedding) =
          α (x I)

/-- Paper: Complete Definition A.5.10.6, p. 562, display (A.5.10.4), TeX 5603–5615. `J_m(A) = lim→_i J_m(B_i)`,
with coefficient ring `A/hᵐA` and exterior symbols `dt_j`: for a colimit cocone `c` of the strict
system of Aomoto–Jackson complexes with apex `Jc`, `J_m(A)` is the reduction `Jc/hᵐ`.

Deviation: `lim→_i (J(B_i)/hᵐ)` is computed as `(lim→_i J(B_i))/hᵐ` (cokernels commute with
colimits), with `J_m(B_i) = J(B_i)/hᵐ` the reduction of the completed complex. -/
@[expose] def jacksonColimit (m : ℕ) (Jc : CochainComplex (ModuleCat.{0} S) ℕ) :
    CochainComplex (ModuleCat.{0} S) ℕ :=
  cokernel ((h ^ m) • 𝟙 Jc)

/-- Paper: Complete Definition A.5.10.3 and Lemma A.5.10.7, pp. 561, 562, TeX 5567–5575 and 5618–5633. The
diagram of Definition 5.10.2 restricted to an inherited presentation: the complexes
`C_q(Spec B_i)` with the pullbacks `θ` of the system along the transition maps, realized by a strict
diagram `F` termwise identified with them, are equivalent as a diagram (after forgetting to
`S`-modules) to the strict system `Jd` of Aomoto–Jackson complexes (`common`). -/
@[expose] def InheritedDiagram (T : CqSystem) (P : InheritedPresentation A)
    (hs : ∀ i, Algebra.Smooth S (P.sys.obj i).ring)
    (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ) : Prop :=
  ∃ (F : P.J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
    (e : ∀ i, F.obj i ≅ Cq (T.M (P.sys.obj i).ring (hs i))),
    (∀ {i k} (u : i ⟶ k), F.map u ≫ (e k).hom = (e i).hom ≫ T.θ (hs i) (hs k) (P.sys.map u)) ∧
      common (F ⋙ restrictSh) (Jd ⋙ ComplexShape.embeddingUpNat.extendFunctor _)

/-- Paper: Complete Lemma A.5.10.7, p. 562, `lem:i46-inherited-colimit`, proof, TeX 5618–5633 ("the inherited
restrictions are the pullbacks of the coherent diagram"). For an admissible system, `S → A` regular,
a presentation by smooth finitely presented `B_i` with inherited coordinates and a strict system
`Jd` of Aomoto–Jackson complexes with the inherited restrictions, the diagram of the system on the
`B_i` is equivalent to `Jd` (`InheritedDiagram`). -/
theorem inherited_diagram (T : CqSystem) (_hA : IsRegularMap A) (_hT : Admissible T)
    (P : InheritedPresentation A) (hs : ∀ i, Algebra.Smooth S (P.sys.obj i).ring)
    (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ) (_hJd : IsJacksonSystem P Jd) :
    InheritedDiagram T P hs Jd := by
  sorry

end InheritedColimit

section

open scoped Pointwise
local notation "Cₕ" R:arg => (AdicCompletion (hIdeal R) R)

/-- Maps of completed algebras are determined at each precision by their values on the ring. -/
private theorem sec5_completed_hom_ext {R R' : Type} [CommRing R] [CommRing R']
    [Algebra S R] [Algebra S R'] {f g : Cₕ R →ₐ[S] Cₕ R'}
    (he : ∀ x : R, f (algebraMap R _ x) = g (algebraMap R _ x)) : f = g := by
  refine AlgHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  let p := AdicCompletion.evalₐ (hIdeal R) n
  let q := AdicCompletion.evalₐ (hIdeal R') n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (p x)
  have hzero : p (x - algebraMap R _ a) = 0 := by
    rw [map_sub, sub_eq_zero, ← ha]
    exact AdicCompletion.evalₐ_of _ _ _
  have hle : (hIdeal R) ^ n ≤ (hIdeal R) ^ n • ⊤ := by rw [smul_eq_mul, Ideal.mul_top]
  have hb' : x - algebraMap R _ a ∈ (hIdeal R) ^ n • (⊤ : Submodule R (Cₕ R)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (by exact Submodule.fg_span_singleton _),
      LinearMap.mem_ker, ← AdicCompletion.factor_evalₐ_eq_eval _ _ hle]
    exact (congrArg (Ideal.Quotient.factor hle) hzero).trans (map_zero _)
  have hmem : x - algebraMap R _ a ∈ ((hIdeal R) ^ n).map (algebraMap R (Cₕ R)) := by
    change x - algebraMap R _ a ∈
      (((hIdeal R) ^ n).map (algebraMap R (Cₕ R))).restrictScalars R
    rw [← Ideal.smul_top_eq_map]
    exact hb'
  have hR : hIdeal R = Ideal.span {algebraMap S R h} := rfl
  have hpow : hIdeal R ^ n = Ideal.span {algebraMap S R (h ^ n)} := by
    rw [hR, Ideal.span_singleton_pow, map_pow]
  have hmap := congrArg (Ideal.map (algebraMap R (Cₕ R))) hpow
  rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply S R (Cₕ R)] at hmap
  rw [hmap, Ideal.mem_span_singleton] at hmem
  obtain ⟨b, hb⟩ := hmem
  have hq : q (algebraMap S (Cₕ R') (h ^ n)) = 0 := by
    rw [IsScalarTower.algebraMap_apply S R' (Cₕ R'), AdicCompletion.algebraMap_apply,
      AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
  have heval (k : Cₕ R →ₐ[S] Cₕ R') :
      q (k x) = q (k (algebraMap R _ a)) := by
    have hz : q (k (x - algebraMap R _ a)) = 0 := by
      rw [hb, map_mul, AlgHom.commutes, map_mul, hq, zero_mul]
    rwa [map_sub, map_sub, sub_eq_zero] at hz
  exact (heval f).trans ((congrArg q (he a)).trans (heval g).symm)
end

section

/-- Transitions over the common base are étale and preserve the inherited coordinates. -/
private theorem sec5_inherited_transition {A : Type} [CommRing A] [Algebra S A]
    (P : InheritedPresentation A) {i k : P.J} (u : i ⟶ k) :
    EtaleSite.Inherited (P.sys.obj i) (P.sys.obj k) (P.sys.map u) := by
  let f := (P.ι i).toRingHom
  let g := (show (P.sys.obj i).ring →ₐ[S] (P.sys.obj k).ring from P.sys.map u).toRingHom
  have hgf : g.comp f = (P.ι k).toRingHom := congrArg AlgHom.toRingHom (P.over u)
  have hf : f.Etale := (P.inherited i).1
  have hft : f.FiniteType := by
    let : Algebra P.base.ring (P.sys.obj i).ring := f.toAlgebra
    have : Algebra.Etale P.base.ring (P.sys.obj i).ring := hf
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine ⟨RingHom.Etale.of_comp (RingHom.Etale.formallyUnramified f hf) hft
    (hgf.symm ▸ (P.inherited k).1), ?_⟩
  obtain ⟨vi, hi⟩ := (P.inherited i).2
  obtain ⟨vk, hk⟩ := (P.inherited k).2
  refine ⟨vi.symm.trans vk, fun j ↦ ?_⟩
  have hj := hi (Fin.cast vi.symm j)
  rw [show Fin.cast vi (Fin.cast vi.symm j) = j from Fin.ext rfl] at hj
  rw [← hj, ← AlgHom.comp_apply, P.over u, hk]
  congr 2

private theorem sec5_cast_indices {r a b c : ℕ} (e : a = b) (f : b = c) (g : a = c)
    (I : Fin r ↪o Fin a) :
    (I.trans (Fin.castOrderIso e).toOrderEmbedding).trans (Fin.castOrderIso f).toOrderEmbedding =
      I.trans (Fin.castOrderIso g).toOrderEmbedding := by
  subst b
  subst c
  exact DFunLike.ext _ _ fun _ ↦ rfl
end

section InheritedColimit

variable {A : Type} [CommRing A] [Algebra S A]

local notation "Cₕ" R:arg => (AdicCompletion (hIdeal R) R)

/-- Paper: Complete Definition A.5.10.6, p. 562, display (A.5.10.4), with Lemma 5.10.6, display (A.5.10.5). For `S → A`
regular and a presentation by smooth finitely presented `B_i` with inherited coordinates, a strict
system of Aomoto–Jackson complexes with the inherited restrictions exists, and it has a colimit. -/
theorem jacksonSystem_exists (_hA : IsRegularMap A) (P : InheritedPresentation A)
    (_hs : ∀ i, Algebra.Smooth S (P.sys.obj i).ring) :
    ∃ (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ) (c : Cocone Jd),
      IsJacksonSystem P Jd ∧ Nonempty (IsColimit c) := by
  classical
  have hr (i k : P.J) (u : i ⟶ k) :
      ∃ (v : (P.sys.obj i).dim = (P.sys.obj k).dim)
        (ρ : (P.sys.obj i).chart.complex ⟶ (P.sys.obj k).chart.complex)
        (α : Cₕ (P.sys.obj i).ring →ₐ[S] Cₕ (P.sys.obj k).ring),
        (∀ x, α (algebraMap (P.sys.obj i).ring _ x) =
          algebraMap (P.sys.obj k).ring _ ((show _ →ₐ[S] _ from P.sys.map u) x)) ∧
        ∀ r x (I : Fin r ↪o Fin (P.sys.obj i).dim),
          (ρ.f r x) (I.trans (Fin.castOrderIso v).toOrderEmbedding) = α (x I) := by
    obtain ⟨hu, v, hv⟩ := sec5_inherited_transition P u
    obtain ⟨ρ, α, hα, hρ, _⟩ := EtaleSite.inherited_restriction (P.sys.map u) v hu hv
    exact ⟨v, ρ, α, hα, hρ⟩
  choose v ρ α hα hρ using hr
  have hid (i : P.J) : α i i (𝟙 i) = AlgHom.id S _ := by
    apply sec5_completed_hom_ext
    intro x
    rw [hα, AlgHom.id_apply]
    have hi := P.sys.map_id i
    change (P.sys.map (𝟙 i) : (P.sys.obj i).ring →ₐ[S] (P.sys.obj i).ring) = AlgHom.id S _ at hi
    rw [hi, AlgHom.id_apply]
  have hcomp {i j k : P.J} (u : i ⟶ j) (w : j ⟶ k) :
      α i k (u ≫ w) = (α j k w).comp (α i j u) := by
    apply sec5_completed_hom_ext
    intro x
    rw [hα, AlgHom.comp_apply, hα, hα]
    exact congrArg (fun f : (P.sys.obj i).ring →ₐ[S] (P.sys.obj k).ring ↦ algebraMap _ _ (f x))
      (P.sys.map_comp u w)
  let Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ :=
    { obj := fun i ↦ (P.sys.obj i).chart.complex
      map := fun {i k} u ↦ ρ i k u
      map_id := fun i ↦ by
        ext r x : 3
        funext I
        have h := hρ i i (𝟙 i) r x I
        rw [show v i i (𝟙 i) = rfl from Subsingleton.elim _ _] at h
        have hI : I.trans (Fin.castOrderIso (rfl : (P.sys.obj i).dim = _)).toOrderEmbedding = I :=
          DFunLike.ext _ _ fun _ ↦ rfl
        simpa only [hI, hid, AlgHom.id_apply, HomologicalComplex.id_f, ModuleCat.hom_id,
          LinearMap.id_apply] using h
      map_comp := fun {i j k} u w ↦ by
        ext r x : 3
        funext K
        let I := K.trans (Fin.castOrderIso (v i k (u ≫ w)).symm).toOrderEmbedding
        have hI : I.trans (Fin.castOrderIso (v i k (u ≫ w))).toOrderEmbedding = K :=
          DFunLike.ext _ _ fun a ↦ Fin.ext rfl
        rw [← hI, hρ, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, hcomp]
        rw [← sec5_cast_indices (v i j u) (v j k w) (v i k (u ≫ w)) I,
          hρ, hρ, AlgHom.comp_apply] }
  refine ⟨Jd, colimit.cocone Jd, ?_, ⟨colimit.isColimit Jd⟩⟩
  refine ⟨fun _ ↦ Iso.refl _, fun {i k} u ↦ ⟨v i k u, α i k u, hα i k u, ?_⟩⟩
  intro r x I
  simp only [Iso.refl_inv, Iso.refl_hom, Category.comp_id]
  erw [Category.id_comp]
  exact hρ i k u r x I

/-- Paper: Complete Lemma A.5.10.7, p. 562, display (A.5.10.5) ("`L(A) ≃ R lim_m J_m(A)`"). `L` is derived
`h`-complete and the tower of its derived reductions `m ↦ L/hᵐ` (as `S`-modules, with the actual
transition maps `Derived.step`) is isomorphic, in the localization of `ℕᵒᵖ`-towers at objectwise
quasi-isomorphisms, to the tower of compatible quotients `J_m(A) = Jc/hᵐ` of the colimit `Jc` (the
cokernels `π_n` of `hⁿ⁺¹` on `Jc`, with the natural quotient maps as transitions, forced by the cone
condition on `π`). -/
@[expose] def JacksonLimit (L : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (Jc : CochainComplex (ModuleCat.{0} S) ℕ) : Prop :=
  let T := restrictSh.obj L
  let Q := (diagramEquivalences (qis S) ℕᵒᵖ).Q
  let R := Functor.ofOpSequence (X := Derived.stage T) (Derived.step T)
  IsHComplete L ∧
    ∃ (D : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} S) ℕ) (π : (Functor.const ℕᵒᵖ).obj Jc ⟶ D),
      (∀ n : ℕ, ∃ w : ((h ^ (n + 1)) • 𝟙 Jc) ≫ π.app (op n) = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ (π.app (op n)) w))) ∧
      Nonempty (Q.obj R ≅ Q.obj (D ⋙ ComplexShape.embeddingUpNat.extendFunctor _))

/-- Paper: Complete Lemma A.5.10.7, p. 562, `lem:i46-inherited-colimit`, display (A.5.10.5), TeX 5618–5633. Let
`S → A` be regular with a presentation as in Definition 5.10.5 by smooth finitely presented `B_i`,
`T` an admissible system and `L(A)` as in Definition 5.10.2. Then `L(A) ≃ R lim_m J_m(A)`
(`JacksonLimit`: `L(A)` is derived `h`-complete and its tower of derived reductions is the tower of
quotients `J_m(A)` with its natural transitions). Moreover the scalings are characterized by their
values on the `t_j` and reduction to the identity modulo `h`: for every `m ≥ 1` and `j` there is a
unique `S`-algebra endomorphism `γ` of `A/hᵐA` with `γ(t_j) = q t_j`, `γ(t_k) = t_k` for `k ≠ j`,
and `γ ≡ id` modulo `h`. -/
theorem inheritedCalculation (T : CqSystem) (_hA : IsRegularMap A) (_hT : Admissible T)
    (P : InheritedPresentation A)
    (_hs : ∀ i, Algebra.Smooth S (P.sys.obj i).ring) (L : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (_hL : IsRegularComplex T A L) (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ)
    (_hJd : IsJacksonSystem P Jd) (Jc : CochainComplex (ModuleCat.{0} S) ℕ)
    (c : Jd ⟶ (Functor.const P.J).obj Jc) (_hc : Nonempty (IsColimit (Cocone.mk Jc c))) :
    JacksonLimit L Jc ∧
      ∀ (m : ℕ+) (j : Fin P.base.dim),
        let t := fun (i : P.J) (k : Fin P.base.dim) ↦ Ideal.Quotient.mk (hIdeal A ^ (m : ℕ))
          (P.τ i (P.ι i (P.base.chart.map (MvPolynomial.X k))))
        ∃! γ : (A ⧸ hIdeal A ^ (m : ℕ)) →ₐ[S] (A ⧸ hIdeal A ^ (m : ℕ)),
          (∀ i k, γ (t i k) = if k = j then algebraMap S _ Polynomial.X * t i k else t i k) ∧
            ∀ a, γ a - a ∈ (hIdeal A).map (Ideal.Quotient.mk (hIdeal A ^ (m : ℕ))) := by
  sorry

end InheritedColimit

/-! ### Joint non-vacuity -/

section

open scoped TensorProduct

local notation "A₁" => MvPolynomial (Fin 1) S
local notation "ℒ" => (AffineChart.mk (CommAlgCat.of S A₁) 1 (Graph.identityChart 1))

private theorem sec5_line_regular : IsRegularMap A₁ := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro p hp K hK hA hfin
  let : Algebra S K := ((algebraMap p.ResidueField K).comp (algebraMap S p.ResidueField)).toAlgebra
  let : IsScalarTower S p.ResidueField K := .of_algebraMap_eq' rfl
  let e := (Algebra.TensorProduct.cancelBaseChange S p.ResidueField K K A₁).trans
    (MvPolynomial.algebraTensorAlgEquiv S K (σ := Fin 1))
  exact IsRegularRing.of_ringEquiv e.symm.toRingEquiv

private theorem sec5_line_cq_nonzero (T : CqSystem) (hs : Algebra.Smooth S A₁) :
    ¬ IsZero (DerivedCategory.Q.obj (Cq (T.M (CommAlgCat.of S A₁) hs))) := by
  let B := CommAlgCat.of S A₁
  let X := Spec (CommRingCat.of A₁)
  let f := Spec.map (CommRingCat.ofHom (algebraMap S A₁))
  let c : EtaleChartOver f :=
    { R := B, dim := 1, chart := Graph.identityChart 1, map := 𝟙 X,
      etale := inferInstance, «over» := Category.id_comp f }
  have hc : IsIso c.fibreTo := c.isPullback_fibreTo.isIso_snd_of_isIso
  let v := @asIso _ _ _ _ c.fibreTo hc
  let u : c.fibreObj ≅ topEtale (EtaleSite.thickening f 0) :=
    MorphismProperty.Over.isoMk v (Category.comp_id _)
  let M := T.M B hs
  let e := (DerivedCategory.Q.mapIso ((secFunctor Sh M.I).mapIso u.op)).trans
    (M.chartIso c)
  obtain ⟨_, _, _, _, hn, _⟩ := EtaleSite.affine_line_witness
  exact fun hzero ↦ hn (hzero.of_iso e.symm)

private theorem sec5_line_jackson_zero_degree :
    ¬ IsZero ((jacksonColimit 1 (AffineChart.chart ℒ).complex).X 0) := by
  let I : Fin 0 ↪o Fin 1 := Fin.castLEOrderEmb (Nat.zero_le 1)
  let q := AdicCompletion.evalOneₐ (hIdeal A₁)
  let C := (AffineChart.chart ℒ).complex
  let φ : C.X 0 ⟶ ModuleCat.of S (A₁ ⧸ hIdeal A₁) :=
    ModuleCat.ofHom (((q.restrictScalars S).toLinearMap).comp (LinearMap.proj I))
  let ev : A₁ →+* ℤ := (Polynomial.evalRingHom 1).comp (MvPolynomial.eval fun _ ↦ 0)
  have he : hIdeal A₁ ≤ RingHom.ker ev := by
    refine (Ideal.span_singleton_le_iff_mem _).mpr ?_
    rw [RingHom.mem_ker, RingHom.comp_apply, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
      Masullo.ADII.h, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_one, sub_self]
  have : Nontrivial (A₁ ⧸ hIdeal A₁) :=
    (Ideal.Quotient.lift _ ev (fun _ hx ↦ he hx)).domain_nontrivial
  have hφ : φ ≠ 0 := by
    intro e
    have h1 := congrArg (fun g : C.X 0 ⟶ ModuleCat.of S (A₁ ⧸ hIdeal A₁) ↦
      g (fun _ ↦ (1 : AdicCompletion (hIdeal A₁) A₁))) e
    change q 1 = 0 at h1
    exact one_ne_zero ((map_one q).symm.trans h1)
  have hw : (((h ^ 1) • 𝟙 C).f 0) ≫ φ = 0 := by
    apply ModuleCat.hom_ext
    ext1 x
    have h0 : algebraMap S (A₁ ⧸ hIdeal A₁) h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)
    change (q.restrictScalars S) ((h ^ 1) • x I) = 0
    rw [pow_one, map_smul, Algebra.smul_def, h0, zero_mul]
  intro hz
  let E := HomologicalComplex.eval (ModuleCat.{0} S) (.up ℕ) 0
  let e := PreservesCokernel.iso E ((h ^ 1) • 𝟙 C)
  have hz' : IsZero (cokernel (((h ^ 1) • 𝟙 C).f 0)) := hz.of_iso e.symm
  have hz'' := hz'.eq_of_src (cokernel.desc (((h ^ 1) • 𝟙 C).f 0) φ hw) 0
  exact hφ (by rw [← cokernel.π_desc _ _ hw, hz'', comp_zero])

private def sec5_line_presentation : InheritedPresentation A₁ where
  base := ℒ
  J := Discrete PUnit
  sys := (Functor.const _).obj ℒ
  ι := fun _ ↦ AlgHom.id S _
  inherited := fun _ ↦ ⟨RingHom.Etale.of_bijective Function.bijective_id, rfl, fun _ ↦ rfl⟩
  «over» := fun _ ↦ AlgHom.comp_id _
  τ := fun _ ↦ AlgHom.id S _
  colim := ⟨fun _ ↦ AlgHom.comp_id _, fun a ↦ ⟨⟨PUnit.unit⟩, a, rfl⟩,
    fun i _ hx ↦ ⟨i, 𝟙 i, hx⟩⟩

private theorem sec5_line_jackson_witness :
    let P := sec5_line_presentation
    ∃ (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ) (c : Cocone Jd),
      IsJacksonSystem P Jd ∧ Nonempty (IsColimit c) ∧ ¬ IsZero ((jacksonColimit 1 c.pt).X 0) := by
  intro P
  let C := (AffineChart.chart ℒ).complex
  let Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ := (Functor.const _).obj C
  refine ⟨Jd, Cocone.mk C (𝟙 Jd), ?_, ?_, sec5_line_jackson_zero_degree⟩
  · refine ⟨fun _ ↦ Iso.refl C, fun {i k} u ↦ ⟨rfl, AlgHom.id S _, fun _ ↦ rfl, ?_⟩⟩
    intro r x I
    have hI : I.trans (Fin.castOrderIso (rfl : (1 : ℕ) = 1)).toOrderEmbedding = I :=
      DFunLike.ext _ _ fun _ ↦ rfl
    change (((𝟙 C ≫ 𝟙 C ≫ 𝟙 C).f r) x) _ = x I
    simp only [Category.id_comp, HomologicalComplex.id_f]
    change x (I.trans (Fin.castOrderIso (rfl : (1 : ℕ) = 1)).toOrderEmbedding) = x I
    exact congrArg (fun j ↦ x j) hI
  · have hu (j : P.J) : j = ⟨PUnit.unit⟩ := by
      rcases j with ⟨⟨⟩⟩
      rfl
    refine ⟨{ desc := fun s ↦ s.ι.app ⟨PUnit.unit⟩, fac := ?_, uniq := ?_ }⟩
    · intro s i
      rw [hu i]
      exact Category.id_comp _
    · intro s f hf
      exact (Category.id_comp f).symm.trans (hf ⟨PUnit.unit⟩)

end

section Witness

/-- Paper: Complete §A.5.10 (joint non-vacuity for Definitions 5.10.1–5.10.5 and Lemmas
5.10.3–5.10.6). For `A = S[x]` there is an admissible system `T`, and
* a filtered smooth approximation of `A` with a cocone realizing the homotopy colimit of the diagram
  of Definition 5.10.2 with nonzero apex (the hypotheses of `smoothFinality`, jointly);
* a presentation by smooth `B_i` with inherited coordinates in dimension one (e.g. the singleton
  identity diagram on `S[x]` with `t = x`, where `γ(x) = (1 + h) x ≠ x` modulo `h²`), a strict
  Aomoto–Jackson system with a colimit whose first quotient `J₁(A)` is nonzero in degree zero, and
  a nonzero complex `L(A)` (the hypotheses of `inheritedCalculation`, jointly). -/
theorem regularComplex_joint :
    let A := MvPolynomial (Fin 1) S
    ∃ T : CqSystem, Admissible T ∧
      (∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (B : J ⥤ CommAlgCat.{0} S)
        (τ : ∀ j, B.obj j →ₐ[S] A) (Y : CochainComplex (ModuleCat.{0} Sh) ℤ)
        (c : cqDiagram T A ⟶ (Functor.const (SmoothPt A)).obj Y),
        IsRegularMap A ∧ (∀ j, Algebra.Smooth S (B.obj j)) ∧ IsRingColimit B τ ∧
          realizesColimit c ∧ ¬ IsZero (DerivedCategory.Q.obj Y)) ∧
      ∃ (P : InheritedPresentation A) (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ)
        (c : Cocone Jd) (L : CochainComplex (ModuleCat.{0} Sh) ℤ),
        IsRegularMap A ∧ (∀ i, Algebra.Smooth S (P.sys.obj i).ring) ∧
        IsRegularComplex T A L ∧ IsJacksonSystem P Jd ∧ Nonempty (IsColimit c) ∧
        P.base.dim = 1 ∧ ¬ IsZero ((jacksonColimit 1 c.pt).X 0) ∧
        ¬ IsZero (DerivedCategory.Q.obj L) := by
  intro A
  obtain ⟨T, hT⟩ := exists_cqSystem
  let J := Discrete PUnit
  let B : J ⥤ CommAlgCat.{0} S := (Functor.const J).obj (CommAlgCat.of S A)
  let τ : ∀ j, B.obj j →ₐ[S] A := fun _ ↦ AlgHom.id S _
  have hs : Algebra.Smooth S A := inferInstance
  have hB (j : J) : Algebra.Smooth S (B.obj j) := hs
  have hA : IsRegularMap A := sec5_line_regular
  have hτ : IsRingColimit B τ :=
    ⟨fun _ ↦ AlgHom.comp_id _, fun a ↦ ⟨⟨PUnit.unit⟩, a, rfl⟩, fun i x hx ↦ ⟨i, 𝟙 i, hx⟩⟩
  let Y := Cq (T.M (CommAlgCat.of S A) hs)
  let c : cqDiagram T A ⟶ (Functor.const (SmoothPt A)).obj Y :=
    { app := fun d ↦ T.θ (B' := CommAlgCat.of S A) d.smooth hs d.β
      naturality := fun d d' u ↦ by
        rw [Functor.const_obj_map]
        erw [Category.comp_id]
        change T.θ d.smooth d'.smooth u.1 ≫ T.θ (B' := CommAlgCat.of S A) d'.smooth hs d'.β =
          T.θ (B' := CommAlgCat.of S A) d.smooth hs d.β
        rw [← T.map_comp, u.2] }
  have hY : ¬ IsZero (DerivedCategory.Q.obj Y) := sec5_line_cq_nonzero T hs
  have hcolim : realizesColimit c := by
    apply (smoothFinality T hA hT B hB τ hτ Y c).mpr
    rw [sec5_realizesColimit_iff]
    let F := approxFunctor B hB τ hτ.1 ⋙ cqDiagram T A
    let cv : Cocone F := Cocone.mk Y (Functor.whiskerLeft (approxFunctor B hB τ hτ.1) c)
    let j : J := ⟨PUnit.unit⟩
    have hcv : cv.ι.app j = 𝟙 Y := T.map_id _ hs
    have hc : IsColimit cv :=
      { desc := fun s ↦ s.ι.app j
        fac := fun s i ↦ by
          rw [show i = j from Subsingleton.elim _ _, hcv]
          exact Category.id_comp _
        uniq := fun s m e ↦ by
          have he := e j
          rw [hcv] at he
          exact (Category.id_comp _).symm.trans he }
    let e := (colimit.isColimit F).coconePointUniqueUpToIso hc
    exact inferInstanceAs (IsIso ((qis Sh).Q.map e.hom))
  have hcomplete : IsHComplete Y := (T.M (CommAlgCat.of S A) hs).global.2.1 _
  have hid : derivedRedMap 1 (𝟙 Y) = 𝟙 (derivedRed 1 Y) :=
    CochainComplex.mappingCone.map_id _
  have hL : IsRegularComplex T A Y :=
    ⟨Y, c, 𝟙 Y, hcolim, hcomplete, by rw [hid]; infer_instance⟩
  obtain ⟨Jd, d, hJd, hd, hn⟩ := sec5_line_jackson_witness
  exact ⟨T, hT, ⟨J, inferInstance, inferInstance, B, τ, Y, c, hA, hB, hτ, hcolim, hY⟩,
    sec5_line_presentation, Jd, d, Y, hA, fun _ ↦ hs, hL, hJd, hd, rfl, hn, hY⟩

end Witness

end Masullo.ADI.Globalization
