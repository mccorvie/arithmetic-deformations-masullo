module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Coordinates
import Mathlib.Algebra.Module.TransferInstance

/-! Complete III.4.2.3.3–III.4.2.3.5, pp. 317–319.
Changing the coefficient module in the divided-difference complex. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField CategoryTheory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {l : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}

section RestrictedFamilies

variable {N N' : Type*} [AddCommGroup N] [AddCommGroup N'] [Module (𝓞 H) N] [Module (𝓞 H) N']

private theorem restricted_comp {a : ℕ} (e : N →ₗ[𝓞 H] N')
    (u : (Fin a → NonzeroMultiIndex l) → N) (hu : u ∈ dividedDiffSubmodule M N l a) :
    (fun i ↦ e (u i)) ∈ dividedDiffSubmodule M N' l a := by
  rw [mem_dividedDiffSubmodule_iff] at hu ⊢
  intro r
  refine (hu r).subset fun i hi ⟨n, hn⟩ ↦ hi ⟨e n, ?_⟩
  rw [hn, map_smul]

private theorem cochain_equiv (e : N ≃ₗ[𝓞 H] N') (l a : ℕ) :
    ∃ E : dividedDiffCochains M N l a ≃ₗ[𝓞 H] dividedDiffCochains M N' l a,
      ∀ u i, dividedDiffCochainsCoeff M (E u) i = e (dividedDiffCochainsCoeff M u i) := by
  obtain ⟨s, hs⟩ := dividedDiffCochainsCoeff_equiv M (N := N) (l := l) (a := a)
  obtain ⟨s', hs'⟩ := dividedDiffCochainsCoeff_equiv M (N := N') (l := l) (a := a)
  let p : ((Fin a → NonzeroMultiIndex l) → N) ≃ₗ[𝓞 H] ((Fin a → NonzeroMultiIndex l) → N') :=
    LinearEquiv.piCongrRight fun _ ↦ e
  have h : Submodule.map p.toLinearMap (dividedDiffSubmodule M N l a) =
      dividedDiffSubmodule M N' l a := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact restricted_comp M e.toLinearMap v hv
    · intro hu
      exact ⟨p.symm u, restricted_comp M e.symm.toLinearMap u hu, p.apply_symm_apply u⟩
  refine ⟨(s.trans (p.ofSubmodules _ _ h)).trans s'.symm, fun u i ↦ ?_⟩
  rw [← hs', ← hs, LinearEquiv.trans_apply, s'.apply_symm_apply, LinearEquiv.trans_apply,
    LinearEquiv.ofSubmodules_apply]
  rfl

variable [Module R N] [IsScalarTower (𝓞 H) R N] [Module R N'] [IsScalarTower (𝓞 H) R N']

private theorem equiv_differential (d : RamifiedConnectionOperators M t N)
    (d' : RamifiedConnectionOperators M t N') (e : N ≃ₗ[𝓞 H] N')
    (he : ∀ ν x, e (d.op ν x) = d'.op ν (e x))
    (E : ∀ a, dividedDiffCochains M N l a ≃ₗ[𝓞 H] dividedDiffCochains M N' l a)
    (hE : ∀ a u i, dividedDiffCochainsCoeff M (E a u) i = e (dividedDiffCochainsCoeff M u i))
    (a : ℕ) (u : dividedDiffCochains M N l a) :
    dividedDiffDifferential M d' a (E a u) = E (a+1) (dividedDiffDifferential M d a u) := by
  apply dividedDiffCochains_ext
  intro i
  rw [hE, dividedDiffDifferential_coeff, dividedDiffDifferential_coeff, map_add, map_sum, he, hE]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, map_smul, hE]

private theorem pull_connection (d' : RamifiedConnectionOperators M t N')
    (e : N ≃ₗ[𝓞 H] N') (he : ∀ (b : R) x, e (b • x) = b • e x) :
    ∃ d : RamifiedConnectionOperators M t N, ∀ ν x, e (d.op ν x) = d'.op ν (e x) := by
  let op := fun ν ↦ e.symm.conj (d'.op ν)
  have hop (ν) (x : N) : e (op ν x) = d'.op ν (e x) := e.apply_symm_apply _
  refine ⟨⟨op, ?_, ?_, ?_, ?_⟩, hop⟩
  · ext x
    apply e.injective
    rw [hop, d'.op_zero, LinearMap.id_apply, LinearMap.id_apply]
  · intro ν a x
    apply e.injective
    rw [hop, he, d'.leibniz, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_smul, he, hop]
  · intro α β x
    apply e.injective
    rw [hop, hop, d'.comp, map_smul, hop]
  · intro x r hr
    refine (d'.quasiNilpotent (e x) r hr).subset fun ν h ⟨y, hy⟩ ↦ h ⟨e.symm y, e.injective ?_⟩
    rw [hop, hy, map_smul, e.apply_symm_apply]

end RestrictedFamilies

section ChangeCoefficients

variable {N N' : Type 1} [AddCommGroup N] [AddCommGroup N'] [Module (𝓞 H) N] [Module (𝓞 H) N']
    [Module R N'] [IsScalarTower (𝓞 H) R N']

/-- Paper: Complete (III.4.2.3.5)–(III.4.2.3.6), p. 317. A linear identification
with the coefficient module transports its action and operators. Applying it to
each restricted coefficient gives the corresponding isomorphism of complexes. -/
theorem RamifiedConnectionOperators.changeCoefficients (d' : RamifiedConnectionOperators M t N')
    (e : N ≃ₗ[𝓞 H] N') :
    ∃ (_ : Module R N) (_ : IsScalarTower (𝓞 H) R N) (d : RamifiedConnectionOperators M t N),
      (∀ ν x, e (d.op ν x) = d'.op ν (e x)) ∧
      Nonempty (dividedDiffComplexWithConn M d ≅ dividedDiffComplexWithConn M d') := by
  let := e.toAddEquiv.module R
  have := e.isScalarTower R
  obtain ⟨d, hd⟩ := pull_connection M d' e (fun b x ↦ (e.toAddEquiv.linearEquiv R).map_smul b x)
  choose E hE using fun a ↦ cochain_equiv M e l a
  let i a := eqToIso (dividedDiffComplexWithConn_X M d a)
  let i' a := eqToIso (dividedDiffComplexWithConn_X M d' a)
  refine ⟨inferInstance, inferInstance, d, hd, ⟨HomologicalComplex.Hom.isoOfComponents
    (fun a ↦ i a ≪≫ (E a).toModuleIso ≪≫ (i' a).symm) ?_⟩⟩
  intro a b h
  obtain rfl : a + 1 = b := h
  have hcomm : (E a).toModuleIso.hom ≫ ModuleCat.ofHom (dividedDiffDifferential M d' a) =
      ModuleCat.ofHom (dividedDiffDifferential M d a) ≫ (E (a+1)).toModuleIso.hom :=
    ModuleCat.hom_ext (LinearMap.ext (equiv_differential M d d' e hd E hE a))
  simp only [i, i', Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
    dividedDiffComplexWithConn_d, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, reassoc_of% hcomm]

end ChangeCoefficients

section LiftCoefficients

/-- Changing the universe of a module commutes with forming restricted
cochains and their differential. The lifted operators act coefficientwise. -/
theorem RamifiedConnectionOperators.liftCoefficients (d' : RamifiedConnectionOperators M t R) :
    let res := ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
    ∃ d : RamifiedConnectionOperators M t (ULift.{1} R),
      (∀ ν x, (d.op ν x).down = d'.op ν x.down) ∧
      Nonempty (dividedDiffComplexWithConn M d ≅
        (res.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (((moduleCatLift (𝓞 H)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
            (dividedDiffComplexWithConn M d'))) := by
  intro res
  let U := moduleCatLift (𝓞 H) ⋙ res
  let e : ULift.{1} R ≃ₗ[𝓞 H] R := ULift.moduleEquiv
  obtain ⟨d, hd⟩ := pull_connection M d' e (fun _ _ ↦ rfl)
  choose E hE using fun a ↦ cochain_equiv M e l a
  let i a := eqToIso (dividedDiffComplexWithConn_X M d a)
  let i' a := eqToIso (dividedDiffComplexWithConn_X M d' a)
  let j (a : ℕ) : ModuleCat.of (𝓞 H) (dividedDiffCochains M (ULift.{1} R) l a) ≅
      U.obj (ModuleCat.of (𝓞 H) (dividedDiffCochains M R l a)) :=
    ((E a).trans ULift.moduleEquiv.symm).toModuleIso
  refine ⟨d, hd, ⟨HomologicalComplex.Hom.isoOfComponents
    (fun a ↦ i a ≪≫ j a ≪≫ U.mapIso (i' a).symm) ?_⟩⟩
  intro a b h
  obtain rfl : a + 1 = b := h
  have hcomm : (j a).hom ≫ U.map (ModuleCat.ofHom (dividedDiffDifferential M d' a)) =
      ModuleCat.ofHom (dividedDiffDifferential M d a) ≫ (j (a+1)).hom :=
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ congrArg ULift.up
      (equiv_differential M d d' e hd E hE a x))
  change _ ≫ U.map ((dividedDiffComplexWithConn M d').d a (a+1)) = _
  simp only [i, i', Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
    Functor.mapIso_hom, dividedDiffComplexWithConn_d, Category.assoc, Functor.map_comp,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_map,
    reassoc_of% hcomm]

end LiftCoefficients

end Masullo.ADIII
