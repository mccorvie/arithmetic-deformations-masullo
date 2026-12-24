module

public import Masullo.PartI.Chapter3.Periods.LoopQuotientFrames
public import Mathlib.CategoryTheory.Sites.LeftExact
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
public import TauCeti.CategoryTheory.Sites.CosetSheaf.Basic
import Masullo.PartI.Chapter3.Periods.LoopQuotientSheaf_Imports

/-!
# The fpqc quotient of comparisons by integral frames

Paper: Complete Proposition I.3.5.3.3(2), p. 105, label `1:prop:hab-moduli`,
TeX 8139–8143 and 8173–8187 (2026-12-13).

Use the displayed loop quotient as the definition of the affine Grassmannian. The
group law on linear automorphisms is composition, so precomposition gives the
cosets `g L⁺GL(E)`. We identify the two presheaves before sheafification. The
coefficient ring lives in `Type`, hence the affine site in `Type 1`. Both presheaves
are lifted to `Type 1` for sheafification.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices

open CategoryTheory Opposite
open TauCeti.CommAlgCat (fpqcTopology)
open TauCeti.CategoryTheory (cosetPresheaf cosetSheaf)
open scoped TensorProduct

local notation "B(" N ")" => Localization.Away (N : ℤ)
local notation "D(" N ")" => PowerSeries (Localization.Away (N : ℤ))
local notation "L(" N ")" => LaurentSeries (Localization.Away (N : ℤ))

variable {N : ℕ+}

section Site

/-- View a map of functors on algebras as a map of presheaves on affine test objects. -/
@[expose] def onDoubleOp {C : Type 1} [Category.{0} C] {F G : C ⥤ GrpCat.{0}} (i : F ⟶ G) :
    unopUnop C ⋙ F ⟶ unopUnop C ⋙ G :=
  Functor.whiskerLeft _ i

/-- Lift a functor of points to the universe of the affine site. -/
@[expose] def fpqcPresheaf (P : CommAlgCat.{0} B(N) ⥤ Type) :
    (CommAlgCat.{0} B(N))ᵒᵖᵒᵖ ⥤ Type 1 :=
  unopUnop _ ⋙ P ⋙ uliftFunctor.{1}

/-- The associated fpqc sheaf of a functor of points. -/
@[expose] def fpqcSheaf (P : CommAlgCat.{0} B(N) ⥤ Type) :
    Sheaf (fpqcTopology B(N)) (Type 1) :=
  (presheafToSheaf (fpqcTopology B(N)) (Type 1)).obj (fpqcPresheaf P)

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The affine Grassmannian
`(LGL(E) / L⁺GL(E))_fpqc` in the loop quotient description. -/
@[expose] def grGL (E : Type) [AddCommGroup E] [Module B(N) E] :
    Sheaf (fpqcTopology B(N)) (Type 1) :=
  cosetSheaf.{1} (fpqcTopology B(N)) (onDoubleOp (positiveE (N := N) E))

/-- Send an orbit representative to the associated fpqc sheaf. -/
@[expose] def fpqcClass (P : CommAlgCat.{0} B(N) ⥤ Type) {R : CommAlgCat.{0} B(N)} (x : P.obj R) :
    (fpqcSheaf P).obj.obj (op (op R)) :=
  (toSheafify (fpqcTopology B(N)) (fpqcPresheaf P)).app (op (op R)) (ULift.up x)

/-- The fpqc class of a loop. -/
@[expose] def grGLClass (E : Type) [AddCommGroup E] [Module B(N) E] {R : CommAlgCat.{0} B(N)}
    (a : (autFunctor N B(N) E).obj R) : (grGL (N := N) E).obj.obj (op (op R)) :=
  (cosetSheaf.π.{1} (fpqcTopology B(N)) (onDoubleOp (positiveE (N := N) E))).app (op (op R))
    (ULift.up a)

end Site

section BaseChange

variable {A D K K' : Type} [CommRing A] [CommRing D] [CommRing K] [CommRing K']
  [Algebra A D] [Algebra D K] [Algebra A K] [IsScalarTower A D K]
  [Algebra D K'] [Algebra A K'] [IsScalarTower A D K']
  {E M : Type} [AddCommGroup E] [Module A E] [AddCommGroup M] [Module D M]

/-- Extend a frame over the disc along the structure map to any disc or punctured disc. -/
private def changeFrame (e : (D ⊗[A] E) ≃ₗ[D] M) (K : Type) [CommRing K]
    [Algebra D K] [Algebra A K] [IsScalarTower A D K] :
    (K ⊗[A] E) ≃ₗ[K] (K ⊗[D] M) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange A D K K E).symm ≪≫ₗ
    e.baseChange D K _ _

private theorem changeFrame_tmul (e : (D ⊗[A] E) ≃ₗ[D] M) (k : K) (x : E) :
    changeFrame e K (k ⊗ₜ[A] x) = k ⊗ₜ[D] e (1 ⊗ₜ[A] x) := by
  rw [changeFrame, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul]

private theorem changeFrame_naturality (e : (D ⊗[A] E) ≃ₗ[D] M) (φ : K →ₐ[D] K') :
    extendEquiv φ (changeFrame e K) = changeFrame e K' := by
  refine equiv_ext_scalarMap φ fun x => ?_
  rw [extendEquiv_scalarMap]
  induction x using TensorProduct.inductionOn with
  | tmul k x => rw [changeFrame_tmul, scalarMap_tmul, scalarMap_tmul, changeFrame_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end BaseChange

section Frame

-- The first action is through the algebra map and the last is coefficientwise.
private local instance baseLaurentTower :
    @IsScalarTower B(N) L(N) L(N) Algebra.toSMul _ HahnSeries.instSMul :=
  @IsScalarTower.mk B(N) L(N) L(N) Algebra.toSMul _ HahnSeries.instSMul fun b p x => by
    change (algebraMap B(N) L(N) b * p) * x = b • (p * x)
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, mul_assoc, HahnSeries.C_mul_eq_smul]
    rfl

private local instance baseDiscLaurent : IsScalarTower B(N) D(N) L(N) where
  smul_assoc b p x := by
    change ((b • p : D(N)) : L(N)) * x = b • ((p : L(N)) * x)
    simp only [PowerSeries.coe_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]

variable {Q : Type} [AddCommGroup Q] [Module D(N) Q] [Module L(N) Q] [IsScalarTower D(N) L(N) Q]
  (Λ : Submodule D(N) Q) [IsLocalizedModule (.powers (PowerSeries.X : D(N))) Λ.subtype]
  (E : Type) [AddCommGroup E] [Module B(N) E]
  (e : (D(N) ⊗[B(N)] E) ≃ₗ[D(N)] Λ)

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. Invert the parameter on an integral
frame using the given inclusion of the lattice in `Q`. -/
def localizedFrame : (L(N) ⊗[B(N)] E) ≃ₗ[L(N)] Q :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange B(N) D(N) L(N) L(N) E).symm ≪≫ₗ
    e.baseChange D(N) L(N) _ _ ≪≫ₗ
    (IsLocalizedModule.isBaseChange (.powers (PowerSeries.X : D(N))) L(N) Λ.subtype).equiv

theorem localizedFrame_tmul (k : L(N)) (x : E) :
    localizedFrame Λ E e (k ⊗ₜ[B(N)] x) = k • (e (1 ⊗ₜ[B(N)] x) : Q) := by
  rw [localizedFrame, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul,
    IsBaseChange.equiv_tmul]
  rfl

/-- The frame after arbitrary coefficient change and inversion of the parameter. -/
def loopFrame (R : CommAlgCat.{0} B(N)) :
    (loopRing N R ⊗[B(N)] E) ≃ₗ[loopRing N R] (loopRing N R ⊗[L(N)] Q) :=
  changeFrame e (loopRing N R) ≪≫ₗ latticeEquiv Λ R

variable {R S : CommAlgCat.{0} B(N)}

theorem loopFrame_tmul (k : loopRing N R) (x : E) :
    loopFrame Λ E e R (k ⊗ₜ[B(N)] x) = k ⊗ₜ[L(N)] (e (1 ⊗ₜ[B(N)] x) : Q) := by
  rw [loopFrame, LinearEquiv.trans_apply, changeFrame_tmul, latticeEquiv_tmul]

/-- The localized frame extends to the same loop frame as the integral one. -/
theorem loopFrame_localized (k : loopRing N R) (x : E) :
    loopFrame Λ E e R (k ⊗ₜ[B(N)] x) =
      k ⊗ₜ[L(N)] localizedFrame Λ E e (1 ⊗ₜ[B(N)] x) := by
  rw [loopFrame_tmul, localizedFrame_tmul, one_smul]

theorem loopFrame_naturality (φ : R ⟶ S) :
    extendEquiv (loopMap φ) (loopFrame Λ E e R) = loopFrame Λ E e S := by
  refine equiv_ext_scalarMap (loopMap φ) fun x => ?_
  rw [extendEquiv_scalarMap]
  induction x using TensorProduct.inductionOn with
  | tmul k x => rw [loopFrame_tmul, scalarMap_tmul, scalarMap_tmul, loopFrame_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem loopFrame_integral (x : PowerSeries R ⊗[B(N)] E) :
    loopFrame Λ E e R (scalarMap B(N) E (discInclusion R) x) =
      latticeInclusion Λ R (changeFrame e (PowerSeries R) x) := by
  rw [loopFrame, LinearEquiv.trans_apply, latticeInclusion_apply,
    ← extendEquiv_scalarMap, changeFrame_naturality]

/-- The loop representing the comparison in this frame. -/
@[expose] def comparisonLoop (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    (autFunctor N B(N) E).obj R :=
  loopFrame Λ E e R ≪≫ₗ g

theorem comparisonLoop_naturality (φ : R ⟶ S) (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    (autFunctor N B(N) E).map φ (comparisonLoop Λ E e g) =
      comparisonLoop Λ E e ((isomFunctor N L(N) B(N) Q E).map φ g) := by
  change (loopRing N R ⊗[L(N)] Q) ≃ₗ[loopRing N R] (loopRing N R ⊗[B(N)] E) at g
  change extendEquiv (loopMap φ) (loopFrame Λ E e R ≪≫ₗ g) =
    loopFrame Λ E e S ≪≫ₗ extendEquiv (loopMap φ) g
  rw [extendEquiv_trans, loopFrame_naturality]

end Frame

section LoopLattice

variable (E : Type) [AddCommGroup E] [Module B(N) E] {R : CommAlgCat.{0} B(N)}

/-- The restriction of a loop to the standard integral module. -/
def loopOnIntegral (a : (autFunctor N B(N) E).obj R) :
    (PowerSeries R ⊗[B(N)] E) →ₗ[PowerSeries R] (loopRing N R ⊗[B(N)] E) :=
  ((TensorProduct.AlgebraTensorModule.cancelBaseChange B(N) (PowerSeries R) (loopRing N R)
    (loopRing N R) E ≪≫ₗ a).toLinearMap.restrictScalars (PowerSeries R)) ∘ₗ
      TensorProduct.mk (PowerSeries R) (loopRing N R) (PowerSeries R ⊗[B(N)] E) 1

theorem loopOnIntegral_apply
    (a : (loopRing N R ⊗[B(N)] E) ≃ₗ[loopRing N R] (loopRing N R ⊗[B(N)] E))
    (x : PowerSeries R ⊗[B(N)] E) :
    loopOnIntegral E a x = a (scalarMap B(N) E (discInclusion R) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul o m =>
    change a (TensorProduct.AlgebraTensorModule.cancelBaseChange B(N) (PowerSeries R)
      (loopRing N R) (loopRing N R) E (1 ⊗ₜ[PowerSeries R] (o ⊗ₜ[B(N)] m))) = _
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_one,
      scalarMap_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The lattice obtained by applying
a loop to the standard integral lattice. -/
def loopLattice (a : (autFunctor N B(N) E).obj R) :
    Submodule (PowerSeries R) (loopRing N R ⊗[B(N)] E) :=
  LinearMap.range (loopOnIntegral E a)

/-- Membership in the loop lattice is represented by an integral vector. -/
theorem mem_loopLattice_iff
    (a : (loopRing N R ⊗[B(N)] E) ≃ₗ[loopRing N R] (loopRing N R ⊗[B(N)] E))
    (y : loopRing N R ⊗[B(N)] E) :
    y ∈ loopLattice E a ↔ ∃ x, a (scalarMap B(N) E (discInclusion R) x) = y := by
  change (∃ x, loopOnIntegral E a x = y) ↔ _
  exact exists_congr fun x => by rw [loopOnIntegral_apply]

private theorem loopOnIntegral_mul (a : (autFunctor N B(N) E).obj R)
    (b : (PowerSeries R ⊗[B(N)] E) ≃ₗ[PowerSeries R] (PowerSeries R ⊗[B(N)] E))
    (x : PowerSeries R ⊗[B(N)] E) :
    loopOnIntegral E (a * (positiveE E).app R b) x = loopOnIntegral E a (b x) := by
  change (loopRing N R ⊗[B(N)] E) ≃ₗ[loopRing N R] (loopRing N R ⊗[B(N)] E) at a
  exact (loopOnIntegral_apply E (extendEquiv (discInclusion R) b ≪≫ₗ a) x).trans
    ((congrArg a (extendEquiv_scalarMap (discInclusion R) b x)).trans
      (loopOnIntegral_apply E a (b x)).symm)

private theorem loopOnIntegral_ext {a b : (autFunctor N B(N) E).obj R}
    (h : ∀ x, loopOnIntegral E a x = loopOnIntegral E b x) : a = b := by
  change (loopRing N R ⊗[B(N)] E) ≃ₗ[loopRing N R] (loopRing N R ⊗[B(N)] E) at a b
  refine equiv_ext_scalarMap (discInclusion R) fun x => ?_
  exact (loopOnIntegral_apply E a x).symm.trans ((h x).trans (loopOnIntegral_apply E b x))

/-- The class of a loop before sheafification. -/
@[expose] def loopCoset (a : (autFunctor N B(N) E).obj R) :
    (cosetPresheaf.{1} (onDoubleOp (positiveE (N := N) E))).obj (op (op R)) :=
  cosetPresheaf.mk _ _ a

theorem loopCoset_eq_iff (a b : (autFunctor N B(N) E).obj R) :
    loopCoset E a = loopCoset E b ↔ ∃ c, a * (positiveE E).app R c = b := by
  rw [loopCoset, loopCoset, cosetPresheaf.mk_eq_mk_iff]
  change (∃ c, (positiveE E).app R c = a⁻¹ * b) ↔ _
  exact exists_congr fun _ => eq_inv_mul_iff_mul_eq

end LoopLattice

section Ranges

private theorem frameOfRangeEq {O M V : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    [AddCommGroup V] [Module O V] (f g : M →ₗ[O] V) (hf : Function.Injective f)
    (hg : Function.Injective g) (h : LinearMap.range f = LinearMap.range g) :
    ∃ a : M ≃ₗ[O] M, ∀ x, f (a x) = g x := by
  refine ⟨LinearEquiv.ofInjective g hg ≪≫ₗ LinearEquiv.ofEq _ _ h.symm ≪≫ₗ
    (LinearEquiv.ofInjective f hf).symm, fun x => ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.ofInjective_symm_apply,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]

end Ranges

section Stabilizer

variable (E : Type) [AddCommGroup E] [Module B(N) E] {R : CommAlgCat.{0} B(N)}

private theorem loopLattice_eq_iff (a b : (autFunctor N B(N) E).obj R)
    (ha : Function.Injective (loopOnIntegral E a))
    (hb : Function.Injective (loopOnIntegral E b)) :
    loopLattice E a = loopLattice E b ↔ loopCoset E a = loopCoset E b := by
  rw [loopCoset_eq_iff]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := frameOfRangeEq _ _ ha hb h
    exact ⟨c, loopOnIntegral_ext E fun x => (loopOnIntegral_mul E a c x).trans (hc x)⟩
  · rintro ⟨c, rfl⟩
    change (PowerSeries R ⊗[B(N)] E) ≃ₗ[PowerSeries R] (PowerSeries R ⊗[B(N)] E) at c
    have h : loopOnIntegral E (a * (positiveE E).app R c) =
        loopOnIntegral E a ∘ₗ c.toLinearMap := LinearMap.ext (loopOnIntegral_mul E a c)
    rw [loopLattice, loopLattice, h, c.range_comp]

private theorem loopOnIntegral_injective [Module.Free B(N) E]
    (a : (autFunctor N B(N) E).obj R) : Function.Injective (loopOnIntegral E a) := by
  change (loopRing N R ⊗[B(N)] E) ≃ₗ[loopRing N R] (loopRing N R ⊗[B(N)] E) at a
  have hinj : Function.Injective (scalarMap B(N) E (discInclusion R)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := E)
      ((discInclusion R).restrictScalars B(N)).toLinearMap (discInclusion_injective R)
  intro x y h
  exact hinj (a.injective ((loopOnIntegral_apply E a x).symm.trans
    (h.trans (loopOnIntegral_apply E a y))))

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. A loop preserves the standard
lattice exactly when it comes from a unique integral automorphism. -/
theorem loopLattice_stabilizer [Module.Free B(N) E] (a : (autFunctor N B(N) E).obj R) :
    loopLattice E 1 = loopLattice E a ↔ ∃! b, (positiveE E).app R b = a := by
  rw [loopLattice_eq_iff E 1 a (loopOnIntegral_injective E _) (loopOnIntegral_injective E _),
    loopCoset_eq_iff]
  simp only [one_mul]
  exact ⟨fun ⟨b, hb⟩ => ⟨b, hb, fun _ hc => positiveE_app_injective E R (hc.trans hb.symm)⟩,
    ExistsUnique.exists⟩

end Stabilizer

section Comparison

variable {Q : Type} [AddCommGroup Q] [Module D(N) Q] [Module L(N) Q] [IsScalarTower D(N) L(N) Q]
  (Λ : Submodule D(N) Q) [IsLocalizedModule (.powers (PowerSeries.X : D(N))) Λ.subtype]
  (E : Type) [AddCommGroup E] [Module B(N) E]
  (e : (D(N) ⊗[B(N)] E) ≃ₗ[D(N)] Λ)
  {R : CommAlgCat.{0} B(N)}

private theorem comparisonLoop_integral (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    loopOnIntegral E (comparisonLoop Λ E e g) =
      comparisonOnLattice Λ E g ∘ₗ (changeFrame e (PowerSeries R)).toLinearMap := by
  change (loopRing N R ⊗[L(N)] Q) ≃ₗ[loopRing N R] (loopRing N R ⊗[B(N)] E) at g
  refine LinearMap.ext fun x => ?_
  exact (loopOnIntegral_apply E (loopFrame Λ E e R ≪≫ₗ g) x).trans
    ((congrArg g (loopFrame_integral Λ E e x)).trans
      (comparisonOnLattice_apply Λ E g _).symm)

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The loop of a comparison sends the
standard lattice to the transported lattice, for every choice of frame. -/
theorem comparisonLoop_lattice (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    loopLattice E (comparisonLoop Λ E e g) = transportedLattice Λ E g := by
  rw [loopLattice, comparisonLoop_integral, (changeFrame e (PowerSeries R)).range_comp]
  exact Submodule.ext fun y => (mem_transportedLattice_iff Λ E g y).symm

/-- Changing the frame multiplies every comparison loop on the right by the same
positive loop over `R`. -/
theorem comparisonLoop_changeFrame (e' : (D(N) ⊗[B(N)] E) ≃ₗ[D(N)] Λ)
    (R : CommAlgCat.{0} B(N)) :
    ∃ b : (integralAut (N := N) E).obj R, ∀ g : (isomFunctor N L(N) B(N) Q E).obj R,
      comparisonLoop Λ E e g * (positiveE E).app R b = comparisonLoop Λ E e' g := by
  let b := changeFrame e' (PowerSeries R) ≪≫ₗ (changeFrame e (PowerSeries R)).symm
  refine ⟨b, fun g => loopOnIntegral_ext E fun x => ?_⟩
  rw [loopOnIntegral_mul, comparisonLoop_integral, comparisonLoop_integral,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap]
  exact congrArg (comparisonOnLattice Λ E g) ((changeFrame e (PowerSeries R)).apply_symm_apply _)

theorem comparisonLoop_coset_independent (e' : (D(N) ⊗[B(N)] E) ≃ₗ[D(N)] Λ)
    (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    loopCoset E (comparisonLoop Λ E e g) = loopCoset E (comparisonLoop Λ E e' g) := by
  obtain ⟨b, hb⟩ := comparisonLoop_changeFrame Λ E e e' R
  exact (loopCoset_eq_iff E _ _).mpr ⟨b, hb g⟩

variable [Module.Free D(N) Λ] [Module.Finite D(N) Λ]

private theorem comparisonLoop_injectiveOnIntegral
    (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    Function.Injective (loopOnIntegral E (comparisonLoop Λ E e g)) := by
  rw [comparisonLoop_integral]
  exact (comparisonOnLattice_injective Λ E g).comp (changeFrame e (PowerSeries R)).injective

/-- The fibres of the comparison-to-coset map are exactly the integral-frame orbits. -/
theorem comparisonLoop_coset_eq_iff (g g' : (isomFunctor N L(N) B(N) Q E).obj R) :
    loopCoset E (comparisonLoop Λ E e g) = loopCoset E (comparisonLoop Λ E e g') ↔
      (toLatticeOrbits Λ E).app R g = (toLatticeOrbits Λ E).app R g' := by
  rw [← loopLattice_eq_iff E _ _ (comparisonLoop_injectiveOnIntegral Λ E e g)
    (comparisonLoop_injectiveOnIntegral Λ E e g'), comparisonLoop_lattice,
    comparisonLoop_lattice, transportedLattice_eq_iff]

end Comparison

section Fibres

open Function

private def identifyQuotients {X Y : Type} {Z : Type 1} (f : X → Y) (g : X → Z)
    (hf : Surjective f) (hg : Surjective g) (h : ∀ x y, g x = g y ↔ f x = f y) :
    ULift.{1} Y ≃ Z where
  toFun y := g (surjInv hf y.down)
  invFun z := ULift.up (f (surjInv hg z))
  left_inv y := congrArg ULift.up (((h _ _).mp (surjInv_eq hg _)).trans (surjInv_eq hf y.down))
  right_inv z := ((h _ _).mpr (surjInv_eq hf _)).trans (surjInv_eq hg z)

private theorem identifyQuotients_apply {X Y : Type} {Z : Type 1} (f : X → Y) (g : X → Z)
    (hf : Surjective f) (hg : Surjective g) (h : ∀ x y, g x = g y ↔ f x = f y) (x : X) :
    identifyQuotients f g hf hg h (ULift.up (f x)) = g x :=
  (h _ _).mpr (surjInv_eq hf (f x))

end Fibres

section Orbits

variable {Q : Type} [AddCommGroup Q] [Module D(N) Q] [Module L(N) Q] [IsScalarTower D(N) L(N) Q]
  (Λ : Submodule D(N) Q) [IsLocalizedModule (.powers (PowerSeries.X : D(N))) Λ.subtype]
  (E : Type) [AddCommGroup E] [Module B(N) E]
  [Module.Free D(N) Λ] [Module.Finite D(N) Λ]
  (e : (D(N) ⊗[B(N)] E) ≃ₗ[D(N)] Λ)

private theorem comparisonLoop_surjective (R : CommAlgCat.{0} B(N)) :
    Function.Surjective (fun g : (isomFunctor N L(N) B(N) Q E).obj R =>
      loopCoset E (comparisonLoop Λ E e g)) := by
  intro q
  obtain ⟨a, rfl⟩ := cosetPresheaf.mk_surjective (onDoubleOp (positiveE (N := N) E)) (op (op R)) q
  change (loopRing N R ⊗[B(N)] E) ≃ₗ[loopRing N R] (loopRing N R ⊗[B(N)] E) at a
  refine ⟨(loopFrame Λ E e R).symm ≪≫ₗ a, congrArg (loopCoset E (R := R)) ?_⟩
  change loopFrame Λ E e R ≪≫ₗ ((loopFrame Λ E e R).symm ≪≫ₗ a) = a
  exact LinearEquiv.ext fun x => congrArg a ((loopFrame Λ E e R).symm_apply_apply x)

private def orbitEquiv (R : CommAlgCat.{0} B(N)) :
    ULift.{1} ((latticeOrbits Λ E).obj R) ≃
      (cosetPresheaf.{1} (onDoubleOp (positiveE (N := N) E))).obj (op (op R)) :=
  identifyQuotients ((toLatticeOrbits Λ E).app R)
    (fun g => loopCoset E (comparisonLoop Λ E e g))
    (toLatticeOrbits_surjective Λ E R) (comparisonLoop_surjective Λ E e R)
    (comparisonLoop_coset_eq_iff Λ E e)

private theorem orbitEquiv_apply (R : CommAlgCat.{0} B(N))
    (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    orbitEquiv Λ E e R (ULift.up ((toLatticeOrbits Λ E).app R g)) =
      loopCoset E (comparisonLoop Λ E e g) :=
  identifyQuotients_apply _ _ _ _ _ g

private theorem loopCoset_map {R S : CommAlgCat.{0} B(N)} (φ : R ⟶ S)
    (a : (autFunctor N B(N) E).obj R) :
    (cosetPresheaf.{1} (onDoubleOp (positiveE (N := N) E))).map φ.op.op (loopCoset E a) =
      loopCoset E ((autFunctor N B(N) E).map φ a) :=
  cosetPresheaf.map_mk _ _ _

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. Comparison orbits are functorially
identified with loop cosets already on the level of presheaves. -/
def quotientGrPresheaf :
    fpqcPresheaf (latticeOrbits Λ E) ≅ cosetPresheaf.{1} (onDoubleOp (positiveE (N := N) E)) :=
  NatIso.ofComponents (fun X => (orbitEquiv Λ E e X.unop.unop).toIso) fun {X Y} φ =>
    ConcreteCategory.hom_ext _ _ fun q => by
      change ULift.{1} ((latticeOrbits Λ E).obj X.unop.unop) at q
      obtain ⟨q⟩ := q
      obtain ⟨g, rfl⟩ := toLatticeOrbits_surjective Λ E _ q
      change orbitEquiv Λ E e Y.unop.unop
        (ULift.up ((latticeOrbits Λ E).map φ.unop.unop ((toLatticeOrbits Λ E).app _ g))) =
        (cosetPresheaf.{1} (onDoubleOp (positiveE (N := N) E))).map φ
          (orbitEquiv Λ E e X.unop.unop (ULift.up ((toLatticeOrbits Λ E).app _ g)))
      rw [← NatTrans.naturality_apply (toLatticeOrbits Λ E), orbitEquiv_apply,
        orbitEquiv_apply, ← comparisonLoop_naturality]
      exact (loopCoset_map E φ.unop.unop _).symm

end Orbits

section Quotient

variable {Q : Type} [AddCommGroup Q] [Module D(N) Q] [Module L(N) Q] [IsScalarTower D(N) L(N) Q]
  (Λ : Submodule D(N) Q) [IsLocalizedModule (.powers (PowerSeries.X : D(N))) Λ.subtype]
  (E : Type) [AddCommGroup E] [Module B(N) E]
  [Module.Free D(N) Λ] [Module.Finite D(N) Λ]
  (e : (D(N) ⊗[B(N)] E) ≃ₗ[D(N)] Λ)

/-- Effect of the presheaf isomorphism on a comparison. -/
theorem quotientGrPresheaf_apply {R : CommAlgCat.{0} B(N)}
    (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    (quotientGrPresheaf Λ E e).hom.app (op (op R))
      (ULift.up ((toLatticeOrbits Λ E).app R g)) = loopCoset E (comparisonLoop Λ E e g) :=
  orbitEquiv_apply Λ E e R g

theorem quotientGrPresheaf_independent (e' : (D(N) ⊗[B(N)] E) ≃ₗ[D(N)] Λ) :
    quotientGrPresheaf Λ E e = quotientGrPresheaf Λ E e' := by
  apply Iso.ext
  refine NatTrans.ext (funext fun X => ConcreteCategory.hom_ext _ _ fun q => ?_)
  change ULift.{1} ((latticeOrbits Λ E).obj X.unop.unop) at q
  obtain ⟨q⟩ := q
  obtain ⟨g, rfl⟩ := toLatticeOrbits_surjective Λ E _ q
  exact (quotientGrPresheaf_apply Λ E e g).trans ((comparisonLoop_coset_independent Λ E e e' g).trans
    (quotientGrPresheaf_apply Λ E e' g).symm)

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The fpqc quotient by changes of
integral frame is the affine Grassmannian. The inclusion of `Λ` supplies the localization
isomorphism `localizedFrame`, so no independent choice of a comparison over `L` is needed. -/
def quotientGrOfEquiv : fpqcSheaf (latticeOrbits Λ E) ≅ grGL (N := N) E :=
  (presheafToSheaf (fpqcTopology B(N)) (Type 1)).mapIso (quotientGrPresheaf Λ E e)

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The quotient identification is
independent of the integral frame. -/
theorem quotientGrOfEquiv_independent (e' : (D(N) ⊗[B(N)] E) ≃ₗ[D(N)] Λ) :
    quotientGrOfEquiv Λ E e = quotientGrOfEquiv Λ E e' := by
  rw [quotientGrOfEquiv, quotientGrOfEquiv, quotientGrPresheaf_independent Λ E e e']

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The image of a comparison under
the quotient identification is the class of the loop carrying the standard lattice
to its transported lattice (`comparisonLoop_lattice`). -/
theorem quotientGrOfEquiv_apply {R : CommAlgCat.{0} B(N)}
    (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    (quotientGrOfEquiv Λ E e).hom.hom.app (op (op R))
      (fpqcClass (latticeOrbits Λ E) ((toLatticeOrbits Λ E).app R g)) =
        grGLClass E (comparisonLoop Λ E e g) := by
  have h := toSheafify_naturality (fpqcTopology B(N)) (quotientGrPresheaf Λ E e).hom
  refine (congrArg (fun t => t.app (op (op R)) (ULift.up ((toLatticeOrbits Λ E).app R g)))
    h.symm).trans ?_
  exact (congrArg ((toSheafify (fpqcTopology B(N))
    (cosetPresheaf.{1} (onDoubleOp (positiveE (N := N) E)))).app (op (op R)))
    (quotientGrPresheaf_apply Λ E e g)).trans
      (cosetSheaf.π_app_up (fpqcTopology B(N)) (onDoubleOp (positiveE (N := N) E))
        (op (op R)) (comparisonLoop Λ E e g)).symm

end Quotient

section Descent

private theorem baseDomain (N : ℕ+) : IsDomain B(N) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
    (Int.natCast_ne_zero.mpr N.ne_zero))

open Matrix (GeneralLinearGroup)

private theorem liftMatrix {ι A K : Type} [Fintype ι] [DecidableEq ι]
    [CommRing A] [CommRing K] (f : A →+* K) (M : Matrix ι ι K)
    (h : ∀ i j, ∃ x, f x = M i j) : ∃ P : Matrix ι ι A, f.mapMatrix P = M := by
  choose P hP using h
  exact ⟨Matrix.of P, Matrix.ext hP⟩

private theorem liftGL {ι A K : Type} [Fintype ι] [DecidableEq ι]
    [CommRing A] [CommRing K] (f : A →+* K) (hf : Function.Injective f)
    (M : GeneralLinearGroup ι K) (h : ∀ i j, ∃ x, f x = M.val i j)
    (h' : ∀ i j, ∃ x, f x = (M⁻¹).val i j) :
    ∃ P, GeneralLinearGroup.map f P = M := by
  obtain ⟨P, hP⟩ := liftMatrix f _ h
  obtain ⟨Q, hQ⟩ := liftMatrix f _ h'
  have hi : Function.Injective (f.mapMatrix (m := ι)) := fun X Y he =>
    Matrix.ext fun i j => hf (congrArg (fun Z => Z i j) he)
  have hPQ : P * Q = 1 := hi (by rw [map_mul, hP, hQ, map_one]; exact M.val_inv)
  have hQP : Q * P = 1 := hi (by rw [map_mul, hP, hQ, map_one]; exact M.inv_val)
  exact ⟨⟨P, Q, hPQ, hQP⟩, Units.ext hP⟩

variable {R : CommAlgCat.{0} B(N)}

private theorem discInclusion_coeff (x : PowerSeries R) (n : ℤ) :
    loopCoeff (discInclusion R x) n = if n < 0 then 0 else PowerSeries.coeff n.natAbs x :=
  PowerSeries.coeff_coe x n

/-- Negative Laurent coefficients vanish if they vanish on a jointly faithful family. -/
private theorem integral_of_cover {d : ℕ} {S : Fin d → CommAlgCat.{0} B(N)}
    (f : ∀ i, R ⟶ S i) (hf : (RingHom.pi fun i => (f i).hom.toRingHom).FaithfullyFlat)
    (z : loopRing N R) (h : ∀ i, ∃ y, discInclusion (S i) y = loopMap (f i) z) :
    ∃ x, discInclusion R x = z := by
  refine ⟨PowerSeries.mk (fun n => loopCoeff z n), loopRing_ext fun n => ?_⟩
  rw [discInclusion_coeff]
  split_ifs with hn
  · apply hf.injective
    funext i
    change (f i).hom 0 = (f i).hom (loopCoeff z n)
    obtain ⟨y, hy⟩ := h i
    rw [map_zero, ← loopCoeff_loopMap, ← hy, discInclusion_coeff, ite_eq_left hn]
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (le_of_not_gt hn)]

private theorem integralGL_of_cover {ι : Type} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {S : Fin d → CommAlgCat.{0} B(N)} (f : ∀ i, R ⟶ S i)
    (hf : (RingHom.pi fun i => (f i).hom.toRingHom).FaithfullyFlat)
    (M : GeneralLinearGroup ι (loopRing N R))
    (h : ∀ i, ∃ P, GeneralLinearGroup.map (discInclusion (S i)).toRingHom P =
      GeneralLinearGroup.map (loopMap (f i)).toRingHom M) :
    ∃ P, GeneralLinearGroup.map (discInclusion R).toRingHom P = M := by
  refine liftGL _ (discInclusion_injective R) M (fun j k => integral_of_cover f hf _ ?_)
    (fun j k => integral_of_cover f hf _ ?_)
  · intro i
    obtain ⟨P, hP⟩ := h i
    exact ⟨P.val j k, congrArg (fun U => U.val j k) hP⟩
  · intro i
    obtain ⟨P, hP⟩ := h i
    exact ⟨(P⁻¹).val j k, congrArg (fun U => (U⁻¹).val j k) hP⟩

end Descent

section Separated

open Matrix (GeneralLinearGroup)

variable (E : Type) [AddCommGroup E] [Module B(N) E] {R : CommAlgCat.{0} B(N)}

private theorem frameAut_positive_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι B(N) E) (M : GeneralLinearGroup ι (loopRing N R)) :
    frameAut b (loopRing N R) M ∈ ((positiveE E).app R).hom.range ↔
      ∃ P, GeneralLinearGroup.map (discInclusion R).toRingHom P = M := by
  constructor
  · rintro ⟨a, ha⟩
    change (PowerSeries R ⊗[B(N)] E) ≃ₗ[PowerSeries R] (PowerSeries R ⊗[B(N)] E) at a
    obtain ⟨P, rfl⟩ := (frameAut b (PowerSeries R)).surjective a
    exact ⟨P, (frameAut b (loopRing N R)).injective
      ((extendEquiv_frameAut b (discInclusion R) P).symm.trans ha)⟩
  · rintro ⟨P, rfl⟩
    exact ⟨frameAut b (PowerSeries R) P, extendEquiv_frameAut b (discInclusion R) P⟩

private theorem positive_of_cover {d : ℕ} {S : Fin d → CommAlgCat.{0} B(N)}
    (b : Module.Basis (Fin (Module.finrank B(N) E)) B(N) E)
    (f : ∀ i, R ⟶ S i) (hf : (RingHom.pi fun i => (f i).hom.toRingHom).FaithfullyFlat)
    (a : (autFunctor N B(N) E).obj R)
    (h : ∀ i, (autFunctor N B(N) E).map (f i) a ∈ ((positiveE E).app (S i)).hom.range) :
    a ∈ ((positiveE E).app R).hom.range := by
  change (loopRing N R ⊗[B(N)] E) ≃ₗ[loopRing N R] (loopRing N R ⊗[B(N)] E) at a
  obtain ⟨M, rfl⟩ := (frameAut b (loopRing N R)).surjective a
  refine (frameAut_positive_iff E b M).mpr (integralGL_of_cover f hf M fun i => ?_)
  apply (frameAut_positive_iff E b _).mp
  rw [← extendEquiv_frameAut]
  exact h i

/-- For finite free `E`, integrality of an automorphism can be tested fpqc locally.
Thus the presheaf of loop cosets is separated. -/
theorem loopCoset_separated [Module.Free B(N) E] [Module.Finite B(N) E] :
    Presieve.IsSeparated (fpqcTopology B(N))
      (cosetPresheaf.{1} (onDoubleOp (positiveE (N := N) E))) := by
  rw [cosetPresheaf.isSeparated_iff]
  intro X T hT a ha
  obtain ⟨d, S, f, hf, hS⟩ := TauCeti.CommAlgCat.mem_fpqcTopology_iff (A := X.unop) |>.mp hT
  have := baseDomain N
  exact positive_of_cover E (Module.finBasis B(N) E) f hf a fun i => ha (f i).op (hS i)

variable [Module.Free B(N) E] [Module.Finite B(N) E]

/-- Equality of fpqc classes of loops is exactly equality of their integral lattices. -/
theorem grGLClass_eq_iff (a b : (autFunctor N B(N) E).obj R) :
    grGLClass E a = grGLClass E b ↔ loopLattice E a = loopLattice E b := by
  rw [loopLattice_eq_iff E a b (loopOnIntegral_injective E _) (loopOnIntegral_injective E _)]
  exact (cosetSheaf.π_app_eq_iff (fpqcTopology B(N)) (onDoubleOp (positiveE (N := N) E))
    (loopCoset_separated E) (op (op R)) a b).trans
      (cosetPresheaf.mk_eq_mk_iff.{1} (onDoubleOp (positiveE (N := N) E)) (op (op R)) a b).symm

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The fpqc quotient has exactly
the positive loops as stabilizer of its base point on every test algebra. -/
theorem grGL_stabilizer (a : (autFunctor N B(N) E).obj R) :
    grGLClass E 1 = grGLClass E a ↔ ∃! b, (positiveE E).app R b = a :=
  (grGLClass_eq_iff E 1 a).trans (loopLattice_stabilizer E a)

end Separated

section FibresAfterSheafification

variable {Q : Type} [AddCommGroup Q] [Module D(N) Q] [Module L(N) Q] [IsScalarTower D(N) L(N) Q]
  (Λ : Submodule D(N) Q) [IsLocalizedModule (.powers (PowerSeries.X : D(N))) Λ.subtype]
  (E : Type) [AddCommGroup E] [Module B(N) E]
  [Module.Free D(N) Λ] [Module.Finite D(N) Λ]
  (e : (D(N) ⊗[B(N)] E) ≃ₗ[D(N)] Λ)
  [Module.Free B(N) E] [Module.Finite B(N) E] {R : CommAlgCat.{0} B(N)}

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The image of the comparison in
the affine Grassmannian is characterized by the lattice it transports. -/
theorem quotientGrOfEquiv_eq_iff (g : (isomFunctor N L(N) B(N) Q E).obj R)
    (a : (autFunctor N B(N) E).obj R) :
    (quotientGrOfEquiv Λ E e).hom.hom.app (op (op R))
      (fpqcClass (latticeOrbits Λ E) ((toLatticeOrbits Λ E).app R g)) = grGLClass E a ↔
      transportedLattice Λ E g = loopLattice E a := by
  rw [quotientGrOfEquiv_apply, grGLClass_eq_iff, comparisonLoop_lattice]

/-- Sheafification identifies no further comparison orbits. -/
theorem fpqcClass_eq_iff_transportedLattice (g g' : (isomFunctor N L(N) B(N) Q E).obj R)
    (frame : (D(N) ⊗[B(N)] E) ≃ₗ[D(N)] Λ) :
    fpqcClass (latticeOrbits Λ E) ((toLatticeOrbits Λ E).app R g) =
      fpqcClass (latticeOrbits Λ E) ((toLatticeOrbits Λ E).app R g') ↔
      transportedLattice Λ E g = transportedLattice Λ E g' := by
  constructor
  · intro h
    have h' := congrArg ((quotientGrOfEquiv Λ E frame).hom.hom.app (op (op R))) h
    rw [quotientGrOfEquiv_apply, quotientGrOfEquiv_apply, grGLClass_eq_iff,
      comparisonLoop_lattice, comparisonLoop_lattice] at h'
    exact h'
  · intro h
    exact congrArg (fpqcClass (latticeOrbits Λ E) (R := R))
      ((transportedLattice_eq_iff Λ E g g').mp h)

end FibresAfterSheafification

section Basis

private theorem cosetMap_cancel {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    {U V G H : Cᵒᵖ ⥤ GrpCat.{0}} (i : U ⟶ G) (j : V ⟶ H) (f : G ⟶ H) (g : H ⟶ G)
    (hf : ∀ X, ∀ a ∈ (i.app X).hom.range, f.app X a ∈ (j.app X).hom.range)
    (hg : ∀ X, ∀ a ∈ (j.app X).hom.range, g.app X a ∈ (i.app X).hom.range)
    (h : f ≫ g = 𝟙 G) :
    cosetSheaf.map.{1} J (i := i) (i' := j) f hf ≫ cosetSheaf.map J g hg =
      𝟙 (cosetSheaf J i) := by
  rw [cosetSheaf.map_comp_map]
  simp only [h, cosetSheaf.map_id]

variable {E F : Type} [AddCommGroup E] [Module B(N) E] [AddCommGroup F] [Module B(N) F]
  {r : ℕ} (b : Module.Basis (Fin r) B(N) E) (c : Module.Basis (Fin r) B(N) F)

private def basedLoop (R : CommAlgCat.{0} B(N)) :
    Matrix.GeneralLinearGroup (Fin r) (loopRing N R) ≃* (autFunctor N B(N) E).obj R :=
  frameAut b (loopRing N R)

private def basisLoopIso : loopGroup.{0} N r ≅ autFunctor N B(N) E :=
  NatIso.ofComponents (fun R => MulEquiv.toGrpIso (basedLoop b R)) fun {_ _} φ =>
    ConcreteCategory.hom_ext _ _ fun M => (extendEquiv_frameAut b (loopMap φ) M).symm

private def changeLoopBasis : autFunctor.{0} N B(N) E ⟶ autFunctor N B(N) F :=
  (basisLoopIso b).inv ≫ (basisLoopIso c).hom

private theorem changeLoopBasis_apply {R : CommAlgCat.{0} B(N)}
    (M : Matrix.GeneralLinearGroup (Fin r) (loopRing N R)) :
    (changeLoopBasis b c).app R (basedLoop b R M) = basedLoop c R M := by
  have h : (basisLoopIso b).hom ≫ changeLoopBasis b c = (basisLoopIso c).hom :=
    Iso.hom_inv_id_assoc _ _
  have hr := NatTrans.congr_app h R
  rw [NatTrans.comp_app] at hr
  have hm := ConcreteCategory.congr_hom hr (show (loopGroup N r).obj R from M)
  rw [GrpCat.comp_apply] at hm
  exact hm

private theorem changeLoopBasis_mem (R : CommAlgCat.{0} B(N))
    (a : (autFunctor N B(N) E).obj R) (ha : a ∈ ((positiveE E).app R).hom.range) :
    (changeLoopBasis b c).app R a ∈ ((positiveE F).app R).hom.range := by
  obtain ⟨M, rfl⟩ := (basedLoop b R).surjective a
  rw [changeLoopBasis_apply]
  exact (frameAut_positive_iff F c M).mpr ((frameAut_positive_iff E b M).mp ha)

private def changeGrBasis : grGL (N := N) E ⟶ grGL (N := N) F :=
  cosetSheaf.map.{1} (fpqcTopology B(N))
    (i := onDoubleOp (positiveE (N := N) E)) (i' := onDoubleOp (positiveE (N := N) F))
    (onDoubleOp (changeLoopBasis b c)) fun X => changeLoopBasis_mem b c X.unop.unop

private theorem changeGrBasis_cancel :
    changeGrBasis b c ≫ changeGrBasis c b = 𝟙 (grGL (N := N) E) := by
  refine cosetMap_cancel (fpqcTopology B(N)) (onDoubleOp (positiveE (N := N) E))
    (onDoubleOp (positiveE (N := N) F)) (onDoubleOp (changeLoopBasis b c))
    (onDoubleOp (changeLoopBasis c b)) (fun X => changeLoopBasis_mem b c X.unop.unop)
    (fun X => changeLoopBasis_mem c b X.unop.unop) ?_
  have h : changeLoopBasis b c ≫ changeLoopBasis c b = 𝟙 _ := by
    rw [changeLoopBasis, changeLoopBasis, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
  exact congrArg onDoubleOp h

private theorem changeGrBasis_loop {R : CommAlgCat.{0} B(N)} (a : (autFunctor N B(N) E).obj R) :
    (changeGrBasis b c).hom.app (op (op R)) (grGLClass E a) =
      grGLClass F ((changeLoopBasis b c).app R a) := by
  have h := cosetSheaf.map_app_π_app.{1} (fpqcTopology B(N))
    (i := onDoubleOp (positiveE (N := N) E)) (i' := onDoubleOp (positiveE (N := N) F))
    (onDoubleOp (changeLoopBasis b c)) (fun X => changeLoopBasis_mem b c X.unop.unop)
    (op (op R)) a
  exact h

private theorem changeGrBasis_apply {R : CommAlgCat.{0} B(N)}
    (M : Matrix.GeneralLinearGroup (Fin r) (loopRing N R)) :
    (changeGrBasis b c).hom.app (op (op R)) (grGLClass E (basedLoop b R M)) =
      grGLClass F (basedLoop c R M) := by
  rw [changeGrBasis_loop, changeLoopBasis_apply]

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. Choosing a Betti basis identifies
the affine Grassmannian with the one for the coordinate module of rank `r`. -/
def grGLOfBasis : grGL (N := N) E ≅ grGL (N := N) (Fin r → B(N)) where
  hom := changeGrBasis b (Pi.basisFun B(N) (Fin r))
  inv := changeGrBasis (Pi.basisFun B(N) (Fin r)) b
  hom_inv_id := changeGrBasis_cancel b _
  inv_hom_id := changeGrBasis_cancel _ b

/-- The basis identification carries the class of a loop to the class of its matrix. -/
theorem grGLOfBasis_apply {R : CommAlgCat.{0} B(N)}
    (M : Matrix.GeneralLinearGroup (Fin r) (loopRing N R)) :
    (grGLOfBasis b).hom.hom.app (op (op R)) (grGLClass E (frameAut b (loopRing N R) M)) =
      grGLClass (Fin r → B(N)) (frameAut (Pi.basisFun B(N) (Fin r)) (loopRing N R) M) :=
  changeGrBasis_apply b (Pi.basisFun B(N) (Fin r)) M

end Basis

section Specialization

open AlgebraicGeometry
open Masullo.ADI.Scholze (bettiCoh bettiCoh_finite_int)

private theorem basePrincipal (N : ℕ+) : IsPrincipalIdealRing B(N) := by
  refine ⟨fun I => ?_⟩
  rw [← IsLocalization.map_under (Submonoid.powers (N : ℤ)) B(N) I]
  exact (IsPrincipalIdealRing.principal _).map_ringHom _

private theorem finiteIntBaseChange (B M : Type) [CommRing B] [mB : Module ℤ B]
    [@SMulCommClass ℤ B B mB.toSMul _] [AddCommGroup M] [Module ℤ M] [Module.Finite ℤ M] :
    Module.Finite B (B ⊗[ℤ] M) := by
  obtain rfl : mB = (Algebra.toModule : Module ℤ B) := Subsingleton.elim _ _
  exact Module.Finite.base_change ℤ B M

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))

/-- Finite freeness from integral Betti finiteness, independent of a period comparison. -/
theorem bettiFree_finite_free (hg : Smooth g) (i : ℤ) (hp : IsProper g) :
    Module.Finite B(N) (bettiFree g i) ∧ Module.Free B(N) (bettiFree g i) := by
  have := baseDomain N
  have := basePrincipal N
  have : Module.Finite ℤ (bettiCoh g i) := by
    cases i with
    | ofNat n => exact bettiCoh_finite_int g hg hp n
    | negSucc n =>
      have : Subsingleton (bettiCoh g (.negSucc n)) := inferInstanceAs (Subsingleton PUnit)
      exact Module.Finite.of_finite
  have : Module.Finite B(N) (B(N) ⊗[ℤ] bettiCoh g i) :=
    finiteIntBaseChange B(N) (bettiCoh g i)
  have hfin : Module.Finite B(N) (bettiFree g i) := inferInstanceAs (Module.Finite B(N)
    ((B(N) ⊗[ℤ] bettiCoh g i) ⧸ Submodule.torsion B(N) (B(N) ⊗[ℤ] bettiCoh g i)))
  have : Module.IsTorsionFree B(N) (bettiFree g i) := inferInstanceAs (Module.IsTorsionFree B(N)
    ((B(N) ⊗[ℤ] bettiCoh g i) ⧸ Submodule.torsion B(N) (B(N) ⊗[ℤ] bettiCoh g i)))
  exact ⟨hfin, Module.free_of_finite_type_torsion_free'⟩

instance instFreeLambdaQ (hg : Smooth g) (i : ℤ) (hp : IsProper g) :
    Module.Free D(N) (LambdaQ g hg i hp) :=
  (lambda_intrinsic g hg i hp).2.1.1.1

instance instFiniteLambdaQ (hg : Smooth g) (i : ℤ) (hp : IsProper g) :
    Module.Finite D(N) (LambdaQ g hg i hp) :=
  (lambda_intrinsic g hg i hp).2.1.1.2.1

instance instLocalizedLambdaQ (hg : Smooth g) (i : ℤ) (hp : IsProper g) :
    IsLocalizedModule (.powers (PowerSeries.X : D(N))) (LambdaQ g hg i hp).subtype :=
  (lambda_intrinsic g hg i hp).2.2.2

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. Apply the frame-independent
identification to the canonical lattice with the Betti rank equality as input. -/
def quotientGr (hg : Smooth g) (i : ℤ) (hp : IsProper g)
    (hr : Module.finrank D(N) (LambdaQ g hg i hp) = Module.finrank B(N) (bettiFree g i)) :
    fpqcSheaf (latticeOrbits (LambdaQ g hg i hp) (bettiFree g i)) ≅ grGL (N := N) (bettiFree g i) := by
  have := baseDomain N
  have := (bettiFree_finite_free g hg i hp).1
  have := (bettiFree_finite_free g hg i hp).2
  exact quotientGrOfEquiv _ _ (LinearEquiv.ofFinrankEq _ _ (Module.finrank_baseChange.trans hr.symm))

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. With the free coordinate module of
the intrinsic Laurent rank as target, the canonical lattice yields the quotient
identification without any comparison or Betti rank hypothesis. -/
def quotientGrIntrinsic (hg : Smooth g) (i : ℤ) (hp : IsProper g) :
    fpqcSheaf (latticeOrbits (LambdaQ g hg i hp) (Fin (Module.finrank L(N) (QYfree g hg i)) → B(N))) ≅
      grGL (N := N) (Fin (Module.finrank L(N) (QYfree g hg i)) → B(N)) := by
  have := baseDomain N
  refine quotientGrOfEquiv _ _ (LinearEquiv.ofFinrankEq _ _ ?_)
  rw [Module.finrank_baseChange, Module.finrank_pi, Fintype.card_fin]
  exact (lambda_intrinsic g hg i hp).2.2.1.symm

/-- Compute the Betti identification with any chosen frame. -/
theorem quotientGr_eq (hg : Smooth g) (i : ℤ) (hp : IsProper g)
    (hr : Module.finrank D(N) (LambdaQ g hg i hp) = Module.finrank B(N) (bettiFree g i))
    (e : (D(N) ⊗[B(N)] bettiFree g i) ≃ₗ[D(N)] (LambdaQ g hg i hp)) :
    quotientGr g hg i hp hr = quotientGrOfEquiv (LambdaQ g hg i hp) (bettiFree g i) e := by
  rw [quotientGr]
  apply quotientGrOfEquiv_independent

/-- Compute the intrinsic identification with any chosen frame. -/
theorem quotientGrIntrinsic_eq (hg : Smooth g) (i : ℤ) (hp : IsProper g)
    (e : (D(N) ⊗[B(N)] (Fin (Module.finrank L(N) (QYfree g hg i)) → B(N))) ≃ₗ[D(N)]
      (LambdaQ g hg i hp)) :
    quotientGrIntrinsic g hg i hp = quotientGrOfEquiv (LambdaQ g hg i hp)
      (Fin (Module.finrank L(N) (QYfree g hg i)) → B(N)) e := by
  rw [quotientGrIntrinsic]
  apply quotientGrOfEquiv_independent

end Specialization

end Masullo.Complete.BettiLattices
