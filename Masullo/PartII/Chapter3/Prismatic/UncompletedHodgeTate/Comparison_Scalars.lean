module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Fractions
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Scalars_Imports

/-! Complete §II.3.1.2, p. 173. Transport of the comparison through flat scalar extension. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison

open CategoryTheory Limits Masullo.ADIV
open scoped TensorProduct ChangeOfRings

section
open KaehlerDifferential

-- The exterior power map is the restriction of a single multiplicative map.
private theorem wedge_map {R T X Y : Type} [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module T Y] [Module R Y]
    [IsScalarTower R T Y] (f : X →ₗ[R] Y) (i j : ℕ)
    (x : ⋀[R]^i X) (y : ⋀[R]^j X) (z : ⋀[R]^(i+j) X) (hz : z.val = x.val * y.val) :
    (IsLocalization.exteriorPowerMap T f (i+j) z).val =
      (IsLocalization.exteriorPowerMap T f i x).val *
        (IsLocalization.exteriorPowerMap T f j y).val := by
  let : Algebra R (ExteriorAlgebra T Y) :=
    Algebra.compHom _ (algebraMap R T)
  have : IsScalarTower R T (ExteriorAlgebra T Y) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : X →ₗ[R] ExteriorAlgebra T Y :=
    { toFun := fun a => ExteriorAlgebra.ι T (f a)
      map_add' := by intros; rw [map_add, map_add]
      map_smul' := by
        intro r x
        rw [map_smul, ← algebraMap_smul T r (f x), map_smul]; rfl }
  let F := ExteriorAlgebra.lift R (A := ExteriorAlgebra T Y)
    ⟨g, fun x => ExteriorAlgebra.ι_sq_zero (f x)⟩
  have he (n : ℕ) (w : ⋀[R]^n X) :
      F w.val = (IsLocalization.exteriorPowerMap T f n w).val := by
    have hw : w ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n (M := X))) :=
      (exteriorPower.ιMulti_span R n X).ge Submodule.mem_top
    induction hw using Submodule.span_induction with
    | zero => rw [map_zero, Submodule.coe_zero, Submodule.coe_zero, map_zero]
    | add a b _ _ ha hb => rw [map_add, Submodule.coe_add, Submodule.coe_add, map_add, ha, hb]
    | smul r a _ ha =>
      rw [map_smul, Submodule.coe_smul_of_tower, map_smul, ha]
      rfl
    | mem a ha =>
      obtain ⟨a, rfl⟩ := ha
      rw [IsLocalization.exteriorPowerMap_ιMulti, exteriorPower.ιMulti_apply_coe,
        exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
        ExteriorAlgebra.ιMulti_apply, map_list_prod]
      simp only [List.map_ofFn, F, Function.comp_def, ExteriorAlgebra.lift_ι_apply]
      rfl
  rw [← he, ← he, ← he, hz, map_mul]

variable {S T L U : Type} [CommRing S] [CommRing T] [CommRing L] [CommRing U]
  [Algebra S L] [Algebra T U] (g : S →+* T)
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj g)
local notation "X" => deRhamComplex S L
local notation "Y" => deRhamComplex T U

-- Use the base-change theorem for the differential and retain its value on
-- non-decomposable products. This also works over a nonreduced coefficient ring.
/-- Ordinary base change of forms preserves functions, wedges and differentials. -/
theorem form_change (e : letI := g.toAlgebra; (T ⊗[S] L) ≃ₐ[T] U) :
    letI := g.toAlgebra
    ∃ b : ∀ i, (ModuleCat.extendScalars g).obj ((X).X i) ≅ (Y).X i,
      let a := fun (i : ℕ) (x : (X).X i) => (b i).hom ((η).app _ x)
      (∀ l : L, a 0 (l • exteriorPower.ιMulti L 0 Fin.elim0) =
        e (1 ⊗ₜ[S] l) • exteriorPower.ιMulti U 0 Fin.elim0) ∧
      (∀ (i j : ℕ) (x : (X).X i) (y : (X).X j) (z : (X).X (i+j)),
        z.val = x.val * y.val → (a (i+j) z).val = (a i x).val * (a j y).val) ∧
      ∀ (i : ℕ) (x : (X).X i), a (i+1) ((X).d i (i+1) x) = (Y).d i (i+1) (a i x) := by
  let := g.toAlgebra
  let := ((algebraMap T U).comp g).toAlgebra
  have : IsScalarTower S T U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : L →ₐ[S] U := (e.toAlgHom.restrictScalars S).comp Algebra.TensorProduct.includeRight
  let := j.toAlgebra
  have : IsScalarTower S L U := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  have : Algebra.IsPushout S T L U := ⟨IsBaseChange.of_equiv e.toLinearEquiv fun _ => rfl⟩
  let ψ := IsLocalization.exteriorPowerMap U (KaehlerDifferential.map S T L U)
  have hw := IsLocalization.exteriorPowerMap_ιMulti U (KaehlerDifferential.map S T L U)
  have h := isBaseChange_exteriorPower_and_deRhamDifferential_comm
    (A := S) (A' := T) (B := L) (B' := U) ψ hw
  let b : ∀ i, (ModuleCat.extendScalars g).obj ((X).X i) ≅ (Y).X i :=
    fun i => (h.1 i).equiv.toModuleIso
  have hb (i : ℕ) (x : (X).X i) : (b i).hom ((η).app _ x) = ψ i x := by
    exact ((h.1 i).equiv_tmul 1 x).trans (one_smul _ _)
  refine ⟨b, ?_, ?_, ?_⟩
  · intro l
    beta_reduce
    erw [hb, map_smul, hw]
    have eq : (fun i : Fin 0 => KaehlerDifferential.map S T L U
        (Fin.elim0 i)) = Fin.elim0 := Subsingleton.elim _ _
    rw [eq]
    exact (algebraMap_smul U l (exteriorPower.ιMulti U 0 (Fin.elim0 : Fin 0 → Ω[U⁄T]))).symm
  · intro i j x y z hz
    beta_reduce
    erw [hb, hb, hb]
    exact wedge_map (KaehlerDifferential.map S T L U) i j x y z hz
  · intro i x
    beta_reduce
    erw [hb, hb, deRhamComplex_d, deRhamComplex_d]
    exact h.2 i x

end

section FlatComparison

variable {R B T : Type} [CommRing R] [CommRing B] [CommRing T]

/-- Flat extension preserves the cycle inclusion and the projection to homology
simultaneously, by transporting the kernel and cokernel that define them. -/
private theorem flat_homology (g : B →+* T) (hg : g.Flat)
    (Y : CochainComplex (ModuleCat.{0} B) ℤ) (i : ℤ) :
    let F := ModuleCat.extendScalars g
    let Z := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y
    ∃ e : F.obj (Y.homology i) ≅ Z.homology i, ∀ z : Y.cycles i, ∃ z' : Z.cycles i,
      Z.iCycles i z' = (1 : T) ⊗ₜ[B,g] (Y.iCycles i z) ∧
      e.hom ((1 : T) ⊗ₜ[B,g] (Y.homologyπ i z)) = Z.homologyπ i z' := by
  intro F Z
  have : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  let h := (ShortComplex.LeftHomologyData.canonical (Y.sc i)).map F
  refine ⟨h.homologyIso.symm, fun z => ?_⟩
  let u : F.obj (Y.cycles i) := (1 : T) ⊗ₜ[B,g] z
  refine ⟨h.cyclesIso.inv u, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom h.cyclesIso_inv_comp_iCycles u).trans
      (ModuleCat.ExtendScalars.map_tmul g (Y.iCycles i) 1 z)
  · have hπ : F.map (Y.homologyπ i) ≫ h.homologyIso.inv =
        h.cyclesIso.inv ≫ Z.homologyπ i :=
      ShortComplex.LeftHomologyData.π_comp_homologyIso_inv _ h
    exact ConcreteCategory.congr_hom hπ u

/-- The change from iterated to direct extension sends a double base-changed
representative to the single base-changed one. -/
private theorem comp_inv_tmul (f : R →+* B) (g : B →+* T) (M : ModuleCat.{0} R) (x : M) :
    (ModuleCat.extendScalarsComp f g).inv.app M
      ((1 : T) ⊗ₜ[B,g] ((1 : B) ⊗ₜ[R,f] x)) = (1 : T) ⊗ₜ[R,g.comp f] x := by
  let e := (ModuleCat.extendScalarsComp f g).app M
  let y : (ModuleCat.extendScalars (g.comp f)).obj M := (1 : T) ⊗ₜ[R,g.comp f] x
  have he := ModuleCat.extendScalarsComp_hom_app_one_tmul f g M x
  exact (congrArg e.inv he.symm).trans (ModuleCat.inv_hom_apply e y)

-- Transport a cocycle representative through a flat change of coefficients.
private theorem hom_change (f : R →+* B) (g : B →+* T) (hg : g.Flat)
    (q : R →+* T) (hq : g.comp f = q)
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) :
    let Y := ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj K
    let X := ((ModuleCat.extendScalars q).mapHomologicalComplex (.up ℤ)).obj K
    ∃ e : (ModuleCat.extendScalars g).obj (Y.homology i) ≅ X.homology i,
      ∀ (x : K.X i) (z : Y.cycles i) (w : X.cycles i),
        Y.iCycles i z = (1 : B) ⊗ₜ[R,f] x →
        X.iCycles i w = (1 : T) ⊗ₜ[R,q] x →
        e.hom ((1 : T) ⊗ₜ[B,g] (Y.homologyπ i z)) = X.homologyπ i w := by
  subst q
  intro Y X
  let F := ModuleCat.extendScalars g
  let Z := (F.mapHomologicalComplex (.up ℤ)).obj Y
  let c := ModuleCat.extendScalarsComp f g
  let d : Z ≅ X := (Functor.mapHomologicalComplexCompIso c.symm (.up ℤ)).app K
  obtain ⟨b, hb⟩ := flat_homology g hg Y i
  refine ⟨b ≪≫ HomologicalComplex.homologyMapIso d i, fun x z w hx hw => ?_⟩
  obtain ⟨z', hz', hπ⟩ := hb z
  let u := (ModuleCat.extendRestrictScalarsAdj g).unit
  have hi : d.hom.f i (Z.iCycles i z') = (1 : T) ⊗ₜ[R,g.comp f] x :=
    (congrArg (d.hom.f i) (hz'.trans (congrArg (u.app (Y.X i)) hx))).trans
      (comp_inv_tmul f g (K.X i) x)
  have he : HomologicalComplex.cyclesMap d.hom i z' = w := by
    apply (ModuleCat.mono_iff_injective (X.iCycles i)).mp inferInstance
    exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i d.hom i) z').trans
      (hi.trans hw.symm)
  exact (congrArg (HomologicalComplex.homologyMap d.hom i) hπ).trans
    ((ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality d.hom i) z').trans
      (congrArg (X.homologyπ i) he))

end FlatComparison

section
open Masullo.ADII.Hab (decalageCycles)
variable {A : Type} [CommRing A] {G : AllOrders.Prism A}
  (n : DivisorOrder) (M M' : Submonoid (A ⧸ G.J n.val))
  (g : Coeff n M →+* Coeff n M')
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj g)
local notation "F" => ModuleCat.extendScalars g
local notation "D" => Coeff n M
local notation "E" => Coeff n M'
local notation "A₀" => A ⧸ G.I

private theorem forms_local (hg : g.comp (toCoeff n M) = toCoeff n M') (R : SmoothAlg G) :
    ∃ b : ∀ i, (F).obj (((forms n M).obj R).X i) ≅ ((forms n M').obj R).X i,
      let a := fun (i : ℕ) (x : ((forms n M).obj R).X i) => (b i).hom ((η).app _ x)
      (∀ l : R.obj, a 0 (functionForm n M R (1 ⊗ₜ[A₀] l)) =
        functionForm n M' R (1 ⊗ₜ[A₀] l)) ∧
      (∀ i j x y z, IsWedge n M R (i := i) (j := j) x y z →
        IsWedge n M' R (a i x) (a j y) (a (i+j) z)) ∧
      ∀ i x, a (i+1) (((forms n M).obj R).d i (i+1) x) =
        ((forms n M').obj R).d i (i+1) (a i x) := by
  let := g.toAlgebra
  have : IsScalarTower A₀ D E := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (RingHom.congr_fun hg (G.psi n.val n.ne_zero z)).symm
  let e := Algebra.TensorProduct.cancelBaseChange A₀ D E E R.obj
  obtain ⟨b, hb, hw, hd⟩ := form_change (L := D ⊗[A₀] R.obj) (U := E ⊗[A₀] R.obj) g e
  refine ⟨b, fun l => ?_, hw, hd⟩
  have he : e (1 ⊗ₜ[D] ((1 : D) ⊗ₜ[A₀] l)) = (1 : E) ⊗ₜ[A₀] l :=
    e.eq_symm_apply.mp (Algebra.TensorProduct.cancelBaseChange_symm_tmul _ _ _ _ _ _ _).symm
  exact (hb _).trans (congrArg (fun t => functionForm n M' R t) he)

private theorem classes_local (hg : g.comp (toCoeff n M) = toCoeff n M') (hf : g.Flat)
    (N : AllOrders.Normalized G) (B : CosimplicialObject (CommAlgCat.{0} A)) (i : ℕ) :
    ∃ e : (F).obj ((cohomology n M i).obj B) ≅ (cohomology n M' i).obj B,
      ∀ x, e.hom ((η).app _ (cocycleClass n M N B i x)) = cocycleClass n M' N B i x := by
  obtain ⟨e, he⟩ := hom_change (toCoeff n M) g hf (toCoeff n M') hg ((cochains A).obj B) i
  exact ⟨e, fun x => he x.val (cocycle n M N B i x) (cocycle n M' N B i x)
    (iCycles_cocycle n M N B i x) (iCycles_cocycle n M' N B i x)⟩

/-- Paper: Complete Lemma II.3.1.2.1, p. 173. A calculation made over the larger
coefficient ring gives the comparison after flat localization of the original terms.
The Adams pullback on forms and ordinary scalar extension on cochains use different maps. -/
theorem localize_chart (hg : g.comp (toCoeff n M) = toCoeff n M') (hf : g.Flat)
    (N : AllOrders.Normalized G) (k : AllOrders.Choice) (P : Pair G)
    (e : ∀ i, ((forms n M').obj P.alg).X i ≅ (cohomology n M' i).obj (fractionNerve N k P))
    (he : ClassRules n M' N k P fun i ω c => (e i).hom ω = c) :
    ∃ a : ∀ i, (F).obj (((forms n M).obj P.alg).X i) ≅
        (F).obj ((cohomology n M i).obj (fractionNerve N k P)),
      ClassRules n M N k P fun i ω c => (a i).hom ((η).app _ ω) = (η).app _ c := by
  obtain ⟨b, hb, hw, hd⟩ := forms_local n M M' g hg P.alg
  choose d h using classes_local n M M' g hg hf N (fractionNerve N k P)
  let a (i : ℕ) := b i ≪≫ e i ≪≫ (d i).symm
  let u (i : ℕ) (x : ((forms n M).obj P.alg).X i) := (b i).hom ((η).app _ x)
  have ha (i : ℕ) (ω : ((forms n M).obj P.alg).X i) (x) :
      (a i).hom ((η).app _ ω) = (η).app _ (cocycleClass n M N (fractionNerve N k P) i x) ↔
        (e i).hom (u i ω) = cocycleClass n M' N (fractionNerve N k P) i x :=
    (d i).toLinearEquiv.symm_apply_eq.trans (congrArg ((e i).hom (u i ω) = ·) (h i x)).to_iff
  refine ⟨a, ?_⟩
  constructor
  · intro f
    obtain ⟨x, hx, hx'⟩ := he.function f
    exact ⟨x, hx, (ha _ _ _).mpr ((congrArg (e 0).hom (hb _)).trans hx')⟩
  · intro i j x y ω μ ν hω hμ hν
    obtain ⟨z, hz, hz'⟩ := he.wedge i j x y (u i ω) (u j μ) (u (i+j) ν)
      ((ha _ _ _).mp hω) ((ha _ _ _).mp hμ) (hw i j ω μ ν hν)
    exact ⟨z, hz, (ha _ _ _).mpr hz'⟩
  · intro i x ω hω
    obtain ⟨z, hz, hz'⟩ := he.differential i x (u i ω) ((ha _ _ _).mp hω)
    exact ⟨z, hz, (ha _ _ _).mpr ((congrArg (e (i+1)).hom (hd i ω)).trans hz')⟩

end

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
