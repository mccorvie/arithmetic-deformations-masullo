module

public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact

/-!
# Integral frames and comparison orbits

Paper: Complete Proposition I.3.5.3.3(2), pp. 104–105, label `1:prop:hab-moduli`.

We take orbits before sheafification. An integral frame acts on the right by precomposition.
We first invert `h` on the given lattice and then extend the resulting equivalence to `K_R`.
Only the lattice needs to be free for the integral embedding. A change of coefficients may be
an arbitrary map of `B`-algebras.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices

open CategoryTheory
open scoped TensorProduct

universe u

local notation "B(" N ")" => Localization.Away (N : ℤ)
local notation "D(" N ")" => PowerSeries (Localization.Away (N : ℤ))
local notation "L(" N ")" => LaurentSeries (Localization.Away (N : ℤ))

variable {N : ℕ+}

section Coefficients

variable (R : CommAlgCat.{u} B(N))

/-- The action of the base disc on the punctured disc factors through the integral series. -/
instance instAlgebraDiscLoopRing : Algebra D(N) (loopRing N R) :=
  ((algebraMap (PowerSeries R) (loopRing N R)).comp (algebraMap D(N) (PowerSeries R))).toAlgebra

instance instTowerDiscIntegralLoop :
    IsScalarTower D(N) (PowerSeries R) (loopRing N R) :=
  .of_algebraMap_eq fun _ => rfl

instance instTowerDiscLaurentLoop : IsScalarTower D(N) L(N) (loopRing N R) :=
  .of_algebraMap_eq fun p => ((HahnSeries.mapRingHom_apply (algebraMap B(N) R)
    (HahnSeries.ofPowerSeries ℤ B(N) p)).trans (HahnSeries.map_ofPowerSeries _ p)).symm

instance instTowerBaseDiscIntegral : IsScalarTower B(N) D(N) (PowerSeries R) :=
  .of_algebraMap_eq fun b => by
    rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply'', PowerSeries.algebraMap_eq,
      PowerSeries.map_C]

instance instTowerBaseIntegralLoop : IsScalarTower B(N) (PowerSeries R) (loopRing N R) :=
  .of_algebraMap_eq fun b => HahnSeries.algebraMap_apply' (Γ := ℤ) (R := R) b

instance instTowerBaseDiscLoop : IsScalarTower B(N) D(N) (loopRing N R) :=
  .to₁₂₄ B(N) D(N) (PowerSeries R) (loopRing N R)

/-- Inclusion of integral series as a map of `D`-algebras. -/
@[expose] def discInclusion : PowerSeries R →ₐ[D(N)] loopRing N R :=
  IsScalarTower.toAlgHom D(N) (PowerSeries R) (loopRing N R)

theorem discInclusion_injective : Function.Injective (discInclusion R) :=
  HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := R)

variable {R} {S T : CommAlgCat.{u} B(N)}

/-- The map of integral discs acts on coefficients and fixes `h`. -/
@[expose] def discMap (φ : R ⟶ S) : PowerSeries R →ₐ[D(N)] PowerSeries S where
  toRingHom := PowerSeries.map φ.hom.toRingHom
  commutes' p := by
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (PowerSeries.map φ.hom.toRingHom
      (PowerSeries.map (algebraMap B(N) R) p)) =
      PowerSeries.coeff n (PowerSeries.map (algebraMap B(N) S) p)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact φ.hom.commutes _

theorem discMap_id : discMap (𝟙 R) = AlgHom.id D(N) (PowerSeries R) :=
  AlgHom.ext fun x => PowerSeries.ext fun n => PowerSeries.coeff_map (RingHom.id R) n x

theorem discMap_comp (φ : R ⟶ S) (ψ : S ⟶ T) :
    discMap (φ ≫ ψ) = (discMap ψ).comp (discMap φ) := by
  refine AlgHom.ext fun x => PowerSeries.ext fun n => ?_
  exact (PowerSeries.coeff_map (φ ≫ ψ).hom.toRingHom n x).trans
    ((PowerSeries.coeff_map ψ.hom.toRingHom n (discMap φ x)).trans
      (congrArg ψ.hom (PowerSeries.coeff_map φ.hom.toRingHom n x))).symm

/-- Inverting `h` commutes with any change of coefficients. -/
theorem discInclusion_naturality (φ : R ⟶ S) :
    (discInclusion S).comp (discMap φ) =
      ((loopMap φ).restrictScalars D(N)).comp (discInclusion R) :=
  AlgHom.ext fun p => ((HahnSeries.mapRingHom_apply φ.hom.toRingHom
    (HahnSeries.ofPowerSeries ℤ R p)).trans (HahnSeries.map_ofPowerSeries _ p)).symm

end Coefficients

/-- A finite free module on the base disc, with no choice of basis. -/
structure FiniteFreeD (N : ℕ+) where
  carrier : Type
  [addGroup : AddCommGroup carrier]
  [moduleD : Module D(N) carrier]
  [free : Module.Free D(N) carrier]
  [finite : Module.Finite D(N) carrier]

attribute [instance] FiniteFreeD.addGroup FiniteFreeD.moduleD FiniteFreeD.free FiniteFreeD.finite

instance instCoeSortFiniteFreeD : CoeSort (FiniteFreeD N) Type := ⟨FiniteFreeD.carrier⟩

/-- Bundle an existing finite free module without changing its carrier. -/
@[expose] def FiniteFreeD.of (N : ℕ+) (M : Type) [AddCommGroup M] [Module D(N) M]
    [Module.Free D(N) M] [Module.Finite D(N) M] : FiniteFreeD N where
  carrier := M

section IntegralAutomorphisms

variable (N) (A : Type) [CommRing A] [Algebra A D(N)]
  [∀ R : CommAlgCat.{u} B(N), Algebra A (PowerSeries R)]
  [∀ R : CommAlgCat.{u} B(N), IsScalarTower A D(N) (PowerSeries R)]
  (M : Type) [AddCommGroup M] [Module A M]

/-- Integral automorphisms over either coefficient ring, `A = D` or `A = B`. -/
@[expose] def discAut : CommAlgCat.{u} B(N) ⥤ GrpCat.{u} where
  obj R := GrpCat.of ((PowerSeries R ⊗[A] M) ≃ₗ[PowerSeries R] (PowerSeries R ⊗[A] M))
  map φ := GrpCat.ofHom (MonoidHom.mk' (fun a => extendEquiv (discMap φ) a)
    fun a b => extendEquiv_trans (discMap φ) b a)
  map_id R := ConcreteCategory.hom_ext _ _ fun a => by
    change extendEquiv (discMap (𝟙 R)) a = a
    rw [discMap_id, extendEquiv_id]
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun a => by
    change extendEquiv (discMap (φ ≫ ψ)) a = extendEquiv (discMap ψ) (extendEquiv (discMap φ) a)
    rw [discMap_comp, extendEquiv_comp]

variable [Algebra A L(N)] [∀ R : CommAlgCat.{u} B(N), Algebra A (loopRing N R)]
  [∀ R : CommAlgCat.{u} B(N), IsScalarTower A D(N) (loopRing N R)]
  [∀ R : CommAlgCat.{u} B(N), IsScalarTower A L(N) (loopRing N R)]

/-- Extend a frame to the punctured disc. The naturality square is the coefficient square. -/
@[expose] def discAutToLoop : discAut.{u} N A M ⟶ autFunctor N A M where
  app R := GrpCat.ofHom (MonoidHom.mk' (fun a => extendEquiv (discInclusion R) a)
    fun a b => extendEquiv_trans (discInclusion R) b a)
  naturality R S φ := ConcreteCategory.hom_ext _ _ fun a => by
    change (PowerSeries R ⊗[A] M) ≃ₗ[PowerSeries R] (PowerSeries R ⊗[A] M) at a
    change extendEquiv (discInclusion S) (extendEquiv (discMap φ) a) =
      extendEquiv ((loopMap φ).restrictScalars D(N)) (extendEquiv (discInclusion R) a)
    rw [← extendEquiv_comp, ← extendEquiv_comp, discInclusion_naturality]

end IntegralAutomorphisms

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. Changes of integral frame of `M` over `O_R`. -/
@[expose] def frames (M : FiniteFreeD N) : CommAlgCat.{u} B(N) ⥤ GrpCat.{u} :=
  discAut N D(N) M

section Betti

variable (E : Type) [AddCommGroup E] [Module B(N) E]

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The positive loop group of `GL(E)`. -/
@[expose] def integralAut : CommAlgCat.{u} B(N) ⥤ GrpCat.{u} :=
  discAut N B(N) E

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The positive-loop map into the loop group. -/
@[expose] def positiveE : integralAut.{u} (N := N) E ⟶ autFunctor N B(N) E :=
  discAutToLoop N B(N) E

theorem positiveE_app_apply (R : CommAlgCat.{u} B(N))
    (a : (PowerSeries R ⊗[B(N)] E) ≃ₗ[PowerSeries R] (PowerSeries R ⊗[B(N)] E)) :
    (positiveE (N := N) E).app R a = extendEquiv (discInclusion R) a := rfl

end Betti

section Injectivity

variable {A K K' D : Type*} [CommRing A] [CommRing K] [CommRing K'] [CommRing D]
  [Algebra D K] [Algebra D K'] [Algebra A D] [Algebra A K] [Algebra A K']
  [IsScalarTower A D K] [IsScalarTower A D K']
  (M : Type*) [AddCommGroup M] [Module A M] [Module.Free A M]

private theorem scalarMap_injective_of_free (f : K →ₐ[D] K') (hf : Function.Injective f) :
    Function.Injective (scalarMap A M f) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := M) (f.restrictScalars A).toLinearMap hf

private theorem extendAut_injective (f : K →ₐ[D] K') (hf : Function.Injective f) :
    Function.Injective (fun a : (K ⊗[A] M) ≃ₗ[K] (K ⊗[A] M) => extendEquiv f a) := by
  intro a b hab
  refine LinearEquiv.ext fun x => scalarMap_injective_of_free M f hf ?_
  change extendEquiv f a = extendEquiv f b at hab
  rw [← extendEquiv_scalarMap, ← extendEquiv_scalarMap, hab]

end Injectivity

/-- For a free Betti module a positive loop is determined by its restriction to the punctured disc. -/
theorem positiveE_app_injective (E : Type) [AddCommGroup E] [Module B(N) E] [Module.Free B(N) E]
    (R : CommAlgCat.{u} B(N)) : Function.Injective ((positiveE (N := N) E).app R) :=
  extendAut_injective (A := B(N)) E (discInclusion R) (discInclusion_injective R)

/-- The Betti positive-loop map is a monomorphism for a free Betti module. -/
theorem positiveE_mono (E : Type) [AddCommGroup E] [Module B(N) E] [Module.Free B(N) E] :
    Mono (positiveE.{u} (N := N) E) := by
  have : ∀ R, Mono ((positiveE.{u} (N := N) E).app R) := fun R =>
    ConcreteCategory.mono_of_injective _ (positiveE_app_injective E R)
  exact NatTrans.mono_of_mono_app _

section Lattice

variable {Q : Type} [AddCommGroup Q] [Module D(N) Q] [Module L(N) Q] [IsScalarTower D(N) L(N) Q]
  (Λ : Submodule D(N) Q) [IsLocalizedModule (.powers (PowerSeries.X : D(N))) Λ.subtype]
  (R : CommAlgCat.{u} B(N))

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The inclusion of `Λ` identifies
`K_R ⊗_D Λ` with `K_R ⊗_L Q` since it already gives an isomorphism over `L`. -/
def latticeEquiv : (loopRing N R ⊗[D(N)] Λ) ≃ₗ[loopRing N R] (loopRing N R ⊗[L(N)] Q) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange D(N) L(N) (loopRing N R)
    (loopRing N R) Λ).symm ≪≫ₗ
  (IsLocalizedModule.isBaseChange (.powers (PowerSeries.X : D(N))) L(N) Λ.subtype).equiv.baseChange
    L(N) (loopRing N R) _ _

theorem latticeEquiv_tmul (k : loopRing N R) (m : Λ) :
    latticeEquiv Λ R (k ⊗ₜ[D(N)] m) = k ⊗ₜ[L(N)] (m : Q) := by
  rw [latticeEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul,
    IsBaseChange.equiv_tmul, one_smul]
  rfl

variable {R} {S : CommAlgCat.{u} B(N)}

/-- Compatibility of the localized inclusion with extension of comparison isomorphisms. -/
theorem latticeEquiv_naturality (φ : R ⟶ S) :
    extendEquiv (loopMap φ) (latticeEquiv Λ R) = latticeEquiv Λ S := by
  refine equiv_ext_scalarMap (loopMap φ) fun x => ?_
  rw [extendEquiv_scalarMap]
  induction x using TensorProduct.inductionOn with
  | tmul k m => rw [latticeEquiv_tmul, scalarMap_tmul, scalarMap_tmul, latticeEquiv_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable (R)

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. Inverting `h` after integral base change
gives the same extended module. -/
def localizedLatticeEquiv :
    (loopRing N R ⊗[PowerSeries R] (PowerSeries R ⊗[D(N)] Λ)) ≃ₗ[loopRing N R]
      (loopRing N R ⊗[L(N)] Q) :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange D(N) (PowerSeries R) (loopRing N R)
    (loopRing N R) Λ ≪≫ₗ latticeEquiv Λ R

/-- The integral lattice in the extended source of the comparisons. -/
def latticeInclusion :
    (PowerSeries R ⊗[D(N)] Λ) →ₗ[PowerSeries R] (loopRing N R ⊗[L(N)] Q) :=
  (localizedLatticeEquiv Λ R).toLinearMap.restrictScalars (PowerSeries R) ∘ₗ
    TensorProduct.mk (PowerSeries R) (loopRing N R) (PowerSeries R ⊗[D(N)] Λ) 1

/-- The integral inclusion is precisely localization at the parameter, even over rings
with zero divisors. -/
theorem latticeInclusion_isLocalizedModule :
    IsLocalizedModule (.powers (PowerSeries.X : PowerSeries R)) (latticeInclusion Λ R) := by
  have := loopRing_isLocalization N R
  exact (isLocalizedModule_iff_isBaseChange _ (loopRing N R) _).mpr
    (.of_equiv (localizedLatticeEquiv Λ R) fun _ => rfl)

theorem localizedLatticeEquiv_tmul (k : loopRing N R) (x : PowerSeries R ⊗[D(N)] Λ) :
    localizedLatticeEquiv Λ R (k ⊗ₜ[PowerSeries R] x) = k • latticeInclusion Λ R x := by
  have h : k ⊗ₜ[PowerSeries R] x = k • ((1 : loopRing N R) ⊗ₜ[PowerSeries R] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul]
  rfl

theorem latticeInclusion_apply (x : PowerSeries R ⊗[D(N)] Λ) :
    latticeInclusion Λ R x = latticeEquiv Λ R (scalarMap D(N) Λ (discInclusion R) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul o m =>
    change localizedLatticeEquiv Λ R ((1 : loopRing N R) ⊗ₜ[PowerSeries R] (o ⊗ₜ[D(N)] m)) = _
    rw [localizedLatticeEquiv, LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_one,
      scalarMap_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem latticeInclusion_tmul (o : PowerSeries R) (m : Λ) :
    latticeInclusion Λ R (o ⊗ₜ[D(N)] m) = discInclusion R o ⊗ₜ[L(N)] (m : Q) := by
  rw [latticeInclusion_apply, scalarMap_tmul, latticeEquiv_tmul]

/-- Freeness of `Λ` preserves injectivity of `O_R → K_R` upon tensoring over `D`. -/
theorem latticeInclusion_injective [Module.Free D(N) Λ] :
    Function.Injective (latticeInclusion Λ R) := by
  intro x y h
  rw [latticeInclusion_apply, latticeInclusion_apply] at h
  exact scalarMap_injective_of_free (A := D(N)) Λ (discInclusion R)
    (discInclusion_injective R) ((latticeEquiv Λ R).injective h)

variable {R}

/-- Changing coefficients commutes with the inclusion of integral lattices. -/
theorem latticeInclusion_naturality (φ : R ⟶ S) (x : PowerSeries R ⊗[D(N)] Λ) :
    latticeInclusion Λ S (scalarMap D(N) Λ (discMap φ) x) =
      scalarMap L(N) Q (loopMap φ) (latticeInclusion Λ R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul o m =>
    rw [scalarMap_tmul, latticeInclusion_tmul, latticeInclusion_tmul, scalarMap_tmul]
    exact congrArg (fun k : loopRing N S => k ⊗ₜ[L(N)] (m : Q))
      (AlgHom.congr_fun (discInclusion_naturality φ) o)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end Lattice

section Conjugation

variable {K U V : Type*} [CommRing K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

private def conjugateFrame (e : U ≃ₗ[K] V) : (U ≃ₗ[K] U) →* (V ≃ₗ[K] V) :=
  MonoidHom.mk' (fun a => e.symm ≪≫ₗ a ≪≫ₗ e) fun a b => LinearEquiv.ext fun v => by
    change e (a (b (e.symm v))) = e (a (e.symm (e (b (e.symm v)))))
    rw [LinearEquiv.symm_apply_apply]

private theorem precompose_mul {G : Type*} [Group G] (F : G →* (U ≃ₗ[K] U))
    (g : U ≃ₗ[K] V) (a b : G) :
    F (a * b) ≪≫ₗ g = F b ≪≫ₗ (F a ≪≫ₗ g) := by
  rw [map_mul]
  rfl

end Conjugation

section FrameLoops

variable {Q : Type} [AddCommGroup Q] [Module D(N) Q] [Module L(N) Q] [IsScalarTower D(N) L(N) Q]
  (Λ : Submodule D(N) Q) [IsLocalizedModule (.powers (PowerSeries.X : D(N))) Λ.subtype]

private theorem latticeEquiv_symm_naturality {R S : CommAlgCat.{u} B(N)} (φ : R ⟶ S) :
    extendEquiv (loopMap φ) (latticeEquiv Λ R).symm = (latticeEquiv Λ S).symm := by
  refine equiv_ext_scalarMap (loopMap φ) fun x => ?_
  rw [extendEquiv_scalarMap]
  apply (latticeEquiv Λ S).injective
  rw [LinearEquiv.apply_symm_apply, ← latticeEquiv_naturality Λ φ, extendEquiv_scalarMap,
    LinearEquiv.apply_symm_apply]

/-- Transport automorphisms along the localized lattice identification. -/
private def latticeConjugation : autFunctor.{u} N D(N) Λ ⟶ autFunctor N L(N) Q where
  app R := GrpCat.ofHom (conjugateFrame (latticeEquiv Λ R))
  naturality R S φ := ConcreteCategory.hom_ext _ _ fun a => by
    change (loopRing N R ⊗[D(N)] Λ) ≃ₗ[loopRing N R] (loopRing N R ⊗[D(N)] Λ) at a
    change ((latticeEquiv Λ S).symm ≪≫ₗ extendEquiv (loopMap φ) a ≪≫ₗ latticeEquiv Λ S) =
      extendEquiv (loopMap φ) ((latticeEquiv Λ R).symm ≪≫ₗ a ≪≫ₗ latticeEquiv Λ R)
    rw [extendEquiv_trans, extendEquiv_trans, latticeEquiv_naturality, latticeEquiv_symm_naturality]

variable [Module.Free D(N) Λ] [Module.Finite D(N) Λ]

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. A change of integral frame of `Λ`
gives an automorphism of the extended source `Q_R` of the comparisons. -/
def frameLoop : frames.{u} (FiniteFreeD.of N Λ) ⟶ autFunctor N L(N) Q :=
  discAutToLoop N D(N) Λ ≫ latticeConjugation Λ

variable {R : CommAlgCat.{u} B(N)}

/-- The component of `frameLoop` with its underlying linear equivalences explicit. -/
@[expose] def frameExtension (R : CommAlgCat.{u} B(N)) :
    ((PowerSeries R ⊗[D(N)] Λ) ≃ₗ[PowerSeries R] (PowerSeries R ⊗[D(N)] Λ)) →*
      ((loopRing N R ⊗[L(N)] Q) ≃ₗ[loopRing N R] (loopRing N R ⊗[L(N)] Q)) :=
  ((frameLoop Λ).app R).hom

theorem frameExtension_apply
    (a : (PowerSeries R ⊗[D(N)] Λ) ≃ₗ[PowerSeries R] (PowerSeries R ⊗[D(N)] Λ)) :
    frameExtension Λ R a =
      (latticeEquiv Λ R).symm ≪≫ₗ extendEquiv (discInclusion R) a ≪≫ₗ latticeEquiv Λ R := by
  rfl

/-- The induced loop acts on the integral lattice by the original automorphism. -/
theorem frameExtension_latticeInclusion
    (a : (PowerSeries R ⊗[D(N)] Λ) ≃ₗ[PowerSeries R] (PowerSeries R ⊗[D(N)] Λ))
    (x : PowerSeries R ⊗[D(N)] Λ) :
    frameExtension Λ R a (latticeInclusion Λ R x) = latticeInclusion Λ R (a x) := by
  rw [frameExtension_apply, latticeInclusion_apply, latticeInclusion_apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, extendEquiv_scalarMap]

theorem frameLoop_app_injective (R : CommAlgCat.{u} B(N)) :
    Function.Injective ((frameLoop Λ).app R) := by
  intro a b h
  change (PowerSeries R ⊗[D(N)] Λ) ≃ₗ[PowerSeries R] (PowerSeries R ⊗[D(N)] Λ) at a b
  change frameExtension Λ R a = frameExtension Λ R b at h
  refine LinearEquiv.ext fun x => latticeInclusion_injective Λ R ?_
  rw [← frameExtension_latticeInclusion, ← frameExtension_latticeInclusion, h]

end FrameLoops

section Orbits

variable {Q : Type} [AddCommGroup Q] [Module D(N) Q] [Module L(N) Q] [IsScalarTower D(N) L(N) Q]
  (Λ : Submodule D(N) Q) [IsLocalizedModule (.powers (PowerSeries.X : D(N))) Λ.subtype]
  [Module.Free D(N) Λ] [Module.Finite D(N) Λ]
  (E : Type) [AddCommGroup E] [Module B(N) E]
  {R S : CommAlgCat.{u} B(N)}

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. Right action by precomposition with
the automorphism obtained from an integral change of frame. -/
@[expose] def frameAction (g : (isomFunctor N L(N) B(N) Q E).obj R)
    (a : (frames (FiniteFreeD.of N Λ)).obj R) : (isomFunctor N L(N) B(N) Q E).obj R :=
  frameExtension Λ R a ≪≫ₗ g

theorem frameAction_one (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    frameAction Λ E g 1 = g :=
  congrArg (fun z => z ≪≫ₗ g) (map_one (frameExtension Λ R))

theorem frameAction_mul (g : (isomFunctor N L(N) B(N) Q E).obj R)
    (a b : (frames (FiniteFreeD.of N Λ)).obj R) :
    frameAction Λ E g (a * b) = frameAction Λ E (frameAction Λ E g a) b :=
  precompose_mul (frameExtension Λ R) g a b

/-- Frame changes and coefficient extension commute on the comparison functor itself. -/
theorem frameAction_map (φ : R ⟶ S) (g : (isomFunctor N L(N) B(N) Q E).obj R)
    (a : (frames (FiniteFreeD.of N Λ)).obj R) :
    (isomFunctor N L(N) B(N) Q E).map φ (frameAction Λ E g a) =
      frameAction Λ E ((isomFunctor N L(N) B(N) Q E).map φ g)
        ((frames (FiniteFreeD.of N Λ)).map φ a) :=
  (extendEquiv_trans (loopMap φ) (frameExtension Λ R a) g).trans
    (congrArg (fun z => z ≪≫ₗ extendEquiv (loopMap φ) g) ((frameLoop Λ).naturality_apply φ a).symm)

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. Two comparisons are equivalent if
one is obtained from the other by an integral change of frame of the lattice. -/
@[expose] def frameSetoid (R : CommAlgCat.{u} B(N)) :
    Setoid ((isomFunctor N L(N) B(N) Q E).obj R) where
  r g g' := ∃ a, frameAction Λ E g a = g'
  iseqv := {
    refl := fun g => ⟨1, frameAction_one Λ E g⟩
    symm := by
      rintro g _ ⟨a, rfl⟩
      exact ⟨a⁻¹, by rw [← frameAction_mul, mul_inv_cancel, frameAction_one]⟩
    trans := by
      rintro g _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a * b, frameAction_mul Λ E g a b⟩ }

/-- The orbit relation is stable under arbitrary coefficient changes. -/
theorem frameSetoid_map (φ : R ⟶ S) {g g' : (isomFunctor N L(N) B(N) Q E).obj R}
    (h : (frameSetoid Λ E R).r g g') :
    (frameSetoid Λ E S).r ((isomFunctor N L(N) B(N) Q E).map φ g)
      ((isomFunctor N L(N) B(N) Q E).map φ g') := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, (frameAction_map Λ E φ g a).symm⟩

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The functor of comparison orbits
under changes of integral frame, before fpqc sheafification. Here `Q` is inferred from `Λ`. -/
@[expose] def latticeOrbits : CommAlgCat.{u} B(N) ⥤ Type u where
  obj R := Quotient (frameSetoid Λ E R)
  map φ := TypeCat.ofHom (Quotient.map ((isomFunctor N L(N) B(N) Q E).map φ)
    fun _ _ h => frameSetoid_map Λ E φ h)
  map_id R := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quotient.inductionOn with
    | _ g => exact congrArg (Quotient.mk (frameSetoid Λ E R)) (extendEquiv_loopMap_id g)
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quotient.inductionOn with
    | _ g => exact congrArg (Quotient.mk (frameSetoid Λ E _)) (extendEquiv_loopMap_comp φ ψ g)

/-- Projection from comparisons to their integral-frame orbits. -/
@[expose] def toLatticeOrbits :
    isomFunctor.{u} N L(N) B(N) Q E ⟶ latticeOrbits Λ E where
  app R := TypeCat.ofHom (Quotient.mk (frameSetoid Λ E R))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Compute the transition map on an orbit representative. -/
theorem latticeOrbits_map (φ : R ⟶ S) (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    (latticeOrbits Λ E).map φ ((toLatticeOrbits Λ E).app R g) =
      (toLatticeOrbits Λ E).app S (extendEquiv (loopMap φ) g) := by
  rfl

theorem toLatticeOrbits_surjective (R : CommAlgCat.{u} B(N)) :
    Function.Surjective ((toLatticeOrbits Λ E).app R) :=
  Quotient.mk_surjective

theorem toLatticeOrbits_eq_iff (g g' : (isomFunctor N L(N) B(N) Q E).obj R) :
    (toLatticeOrbits Λ E).app R g = (toLatticeOrbits Λ E).app R g' ↔
      ∃ a, frameAction Λ E g a = g' :=
  Quotient.eq (r := frameSetoid Λ E R) (x := g) (y := g')

end Orbits

section Ranges

private theorem range_eq_iff_change {O M V : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    [AddCommGroup V] [Module O V] (f g : M →ₗ[O] V) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    LinearMap.range f = LinearMap.range g ↔ ∃ a : M ≃ₗ[O] M, ∀ x, f (a x) = g x := by
  constructor
  · intro h
    refine ⟨LinearEquiv.ofInjective g hg ≪≫ₗ LinearEquiv.ofEq _ _ h.symm ≪≫ₗ
      (LinearEquiv.ofInjective f hf).symm, fun x => ?_⟩
    simp only [LinearEquiv.trans_apply, LinearEquiv.ofInjective_symm_apply,
      LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]
  · rintro ⟨a, ha⟩
    have e : f ∘ₗ a.toLinearMap = g := LinearMap.ext ha
    rw [← e, a.range_comp]

end Ranges

section Transported

variable {Q : Type} [AddCommGroup Q] [Module D(N) Q] [Module L(N) Q] [IsScalarTower D(N) L(N) Q]
  (Λ : Submodule D(N) Q) [IsLocalizedModule (.powers (PowerSeries.X : D(N))) Λ.subtype]
  (E : Type) [AddCommGroup E] [Module B(N) E] {R : CommAlgCat.{u} B(N)}

/-- A comparison evaluated on the integral lattice. -/
def comparisonOnLattice (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    (PowerSeries R ⊗[D(N)] Λ) →ₗ[PowerSeries R] (loopRing N R ⊗[B(N)] E) :=
  (LinearEquiv.restrictScalars (PowerSeries R) g).toLinearMap ∘ₗ latticeInclusion Λ R

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The `O_R`-lattice in the extended Betti
module transported by the comparison. -/
def transportedLattice (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    Submodule (PowerSeries R) (loopRing N R ⊗[B(N)] E) :=
  LinearMap.range (comparisonOnLattice Λ E g)

theorem comparisonOnLattice_apply
    (g : (loopRing N R ⊗[L(N)] Q) ≃ₗ[loopRing N R] (loopRing N R ⊗[B(N)] E))
    (x : PowerSeries R ⊗[D(N)] Λ) :
    comparisonOnLattice Λ E g x = g (latticeInclusion Λ R x) := by rfl

theorem mem_transportedLattice_iff (g : (isomFunctor N L(N) B(N) Q E).obj R)
    (y : loopRing N R ⊗[B(N)] E) :
    y ∈ transportedLattice Λ E g ↔ ∃ x, comparisonOnLattice Λ E g x = y := by rfl

/-- The transported integral map commutes with an arbitrary change of coefficients. -/
theorem comparisonOnLattice_map {S : CommAlgCat.{u} B(N)} (φ : R ⟶ S)
    (g : (loopRing N R ⊗[L(N)] Q) ≃ₗ[loopRing N R] (loopRing N R ⊗[B(N)] E))
    (x : PowerSeries R ⊗[D(N)] Λ) :
    comparisonOnLattice Λ E (extendEquiv (loopMap φ) g) (scalarMap D(N) Λ (discMap φ) x) =
      scalarMap B(N) E (loopMap φ) (comparisonOnLattice Λ E g x) := by
  rw [comparisonOnLattice_apply, latticeInclusion_naturality, extendEquiv_scalarMap,
    comparisonOnLattice_apply]

theorem comparisonOnLattice_injective [Module.Free D(N) Λ]
    (g : (isomFunctor N L(N) B(N) Q E).obj R) : Function.Injective (comparisonOnLattice Λ E g) :=
  (LinearEquiv.injective g).comp (latticeInclusion_injective Λ R)

/-- The comparison is determined by its values on the integral lattice, since `h` has
already been inverted in the target. -/
theorem comparisonOnLattice_ext {g g' : (isomFunctor N L(N) B(N) Q E).obj R}
    (h : ∀ x, comparisonOnLattice Λ E g x = comparisonOnLattice Λ E g' x) : g = g' := by
  have := loopRing_isLocalization N R
  have := latticeInclusion_isLocalizedModule Λ R
  have hbc := IsLocalizedModule.isBaseChange (.powers (PowerSeries.X : PowerSeries R))
    (loopRing N R) (latticeInclusion Λ R)
  exact LinearEquiv.toLinearMap_injective (hbc.algHom_ext _ _ h)

variable [Module.Free D(N) Λ] [Module.Finite D(N) Λ]

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The transported lattice is finite
free over the integral ring and spans the Betti module upon inverting `h`. -/
theorem transportedLattice_spec (g : (isomFunctor N L(N) B(N) Q E).obj R) :
    Module.Free (PowerSeries R) (transportedLattice Λ E g) ∧
    Module.Finite (PowerSeries R) (transportedLattice Λ E g) ∧
    IsLocalizedModule (.powers (PowerSeries.X : PowerSeries R)) (transportedLattice Λ E g).subtype := by
  let f := comparisonOnLattice Λ E g
  let e := LinearEquiv.ofInjective f (comparisonOnLattice_injective Λ E g)
  refine ⟨Module.Free.of_equiv e, Module.Finite.equiv e, ?_⟩
  have := latticeInclusion_isLocalizedModule Λ R
  have : IsLocalizedModule (.powers (PowerSeries.X : PowerSeries R)) f :=
    IsLocalizedModule.of_linearEquiv _ (latticeInclusion Λ R)
      (LinearEquiv.restrictScalars (PowerSeries R) g)
  have he : (transportedLattice Λ E g).subtype = f ∘ₗ e.symm.toLinearMap :=
    LinearMap.ext fun x => (LinearEquiv.ofInjective_symm_apply f x).symm
  rw [he]
  exact IsLocalizedModule.of_linearEquiv_right _ f e.symm

theorem comparisonOnLattice_frameAction (g : (isomFunctor N L(N) B(N) Q E).obj R)
    (a : (PowerSeries R ⊗[D(N)] Λ) ≃ₗ[PowerSeries R] (PowerSeries R ⊗[D(N)] Λ))
    (x : PowerSeries R ⊗[D(N)] Λ) :
    comparisonOnLattice Λ E (frameAction Λ E g a) x = comparisonOnLattice Λ E g (a x) :=
  congrArg (LinearEquiv.toLinearMap g) (frameExtension_latticeInclusion Λ a x)

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. Two comparisons give the same
lattice exactly when they differ by a change of integral frame. -/
theorem transportedLattice_eq_iff (g g' : (isomFunctor N L(N) B(N) Q E).obj R) :
    transportedLattice Λ E g = transportedLattice Λ E g' ↔
      (toLatticeOrbits Λ E).app R g = (toLatticeOrbits Λ E).app R g' := by
  rw [toLatticeOrbits_eq_iff, transportedLattice, transportedLattice, range_eq_iff_change _ _
    (comparisonOnLattice_injective Λ E g) (comparisonOnLattice_injective Λ E g')]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, comparisonOnLattice_ext Λ E fun x =>
      (comparisonOnLattice_frameAction Λ E g a x).trans (ha x)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun x => (comparisonOnLattice_frameAction Λ E g a x).symm⟩

end Transported

end Masullo.Complete.BettiLattices
