module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Scalars
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_CompletedChange

/-!
# Composing semilinear maps on cohomology
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Cohomology

open CategoryTheory Limits DerivedCategory PerfectTower
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

local notation "U(" σ ")" => ModuleCat.restrictScalars σ
local notation "E(" σ ")" => ModuleCat.extendScalars σ
local notation "adj(" σ ")" => ModuleCat.extendRestrictScalarsAdj σ
local notation "res(" σ ")" => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)
local notation "rc(" σ ")" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℤ)
local notation "ec(" σ ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars σ) (ComplexShape.up ℤ)
local notation "H(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R) i
local notation "fac(" σ ")" => Functor.mapDerivedCategoryFactors (ModuleCat.restrictScalars σ)

variable {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T} (i : ℤ)
  {K L : DerivedCategory (ModuleCat.{u} R)} {V W : DerivedCategory (ModuleCat.{u} S)}
  {Y Z : DerivedCategory (ModuleCat.{u} T)}

theorem change_pre (p : K ⟶ res(σ).obj V) (a : L ⟶ K) (x : H(R,i).obj L) :
    change σ i (a ≫ p) x = change σ i p (H(R,i).map a x) := by
  rw [change, Functor.map_comp]
  rfl

theorem change_post (p : K ⟶ res(σ).obj V) (b : V ⟶ W) (x : H(R,i).obj K) :
    change σ i (p ≫ res(σ).map b) x = H(S,i).map b (change σ i p x) := by
  have h := change_square σ i p _ (𝟙 _) b (Category.id_comp _)
  rw [H(R,i).map_id, Category.id_comp] at h
  exact congrArg (fun f ↦ f x) h

private theorem project_apply {P : CochainComplex (ModuleCat.{u} R) ℤ}
    {B : CochainComplex (ModuleCat.{u} S) ℤ} (p : P ⟶ rc(σ).obj B) (x : P.cycles i) :
    change σ i (scalarQ σ p) (project i P x) = project i B (cycles σ i p x) :=
  congrArg (fun f ↦ f x) (project_change σ i p)

private theorem cycles_apply {P : CochainComplex (ModuleCat.{u} R) ℤ}
    {B : CochainComplex (ModuleCat.{u} S) ℤ} (p : P ⟶ rc(σ).obj B) (x : P.cycles i) :
    B.iCycles i (cycles σ i p x) = p.f i (P.iCycles i x) :=
  congrArg (fun f ↦ f x) (cycles_i σ i p)

private theorem scalarQ_id (σ : R →+* S) (B : CochainComplex (ModuleCat.{u} S) ℤ) :
    scalarQ σ (𝟙 (rc(σ).obj B)) = (fac(σ)).inv.app B := by
  rw [scalarQ, Q.map_id, Category.id_comp]

private theorem change_fac (h : τ.comp σ = ρ) (P : CochainComplex (ModuleCat.{u} T) ℤ)
    (x : H(R,i).obj (Q.obj (rc(σ).obj (rc(τ).obj P)))) :
    change ρ i (scalarComp h ((fac(σ)).inv.app (rc(τ).obj P)) ((fac(τ)).inv.app P)) x =
      change τ i ((fac(τ)).inv.app P) (change σ i ((fac(σ)).inv.app (rc(τ).obj P)) x) := by
  let B := rc(τ).obj P
  let A := rc(σ).obj B
  let p : A ⟶ rc(ρ).obj P :=
    (NatTrans.mapHomologicalComplex (restrictTriangle σ τ ρ h) (.up ℤ)).app P
  have hc : scalarComp h ((fac(σ)).inv.app B) ((fac(τ)).inv.app P) = scalarQ ρ p := by
    erw [scalarComp, restrictComp_Q, ← Category.assoc (res(σ).map _), ← Functor.map_comp,
      Iso.inv_hom_id_app, res(σ).map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]
    rfl
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (project i A)).mp inferInstance x
  rw [hc, ← scalarQ_id τ, ← scalarQ_id σ, project_apply, project_apply]
  refine Eq.trans ?_ (project_apply (σ := τ) i (𝟙 B) (cycles σ i (𝟙 A) z)).symm
  apply congrArg (project i P)
  apply (ModuleCat.mono_iff_injective (P.iCycles i)).mp inferInstance
  refine (cycles_apply i p z).trans (Eq.trans ?_ (cycles_apply (σ := τ) i (𝟙 B) (cycles σ i (𝟙 A) z)).symm)
  change A.iCycles i z = B.iCycles i (cycles σ i (𝟙 A) z)
  exact (cycles_apply (σ := σ) i (𝟙 A) z).symm

private theorem change_fac_left (h : τ.comp σ = ρ) (P : CochainComplex (ModuleCat.{u} T) ℤ)
    (a : K ⟶ res(σ).obj (Q.obj (rc(τ).obj P))) (x : H(R,i).obj K) :
    change ρ i (scalarComp h a ((fac(τ)).inv.app P)) x =
      change τ i ((fac(τ)).inv.app P) (change σ i a x) := by
  let B := rc(τ).obj P
  let p := a ≫ (fac(σ)).hom.app B
  have e : a = p ≫ (fac(σ)).inv.app B := by
    unfold p
    erw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [e, scalarComp_precomp, change_pre, change_pre]
  exact change_fac i h P _

private theorem change_fac_both (h : τ.comp σ = ρ) (P : CochainComplex (ModuleCat.{u} T) ℤ)
    (a : K ⟶ res(σ).obj V) (b : V ⟶ res(τ).obj (Q.obj P)) (x : H(R,i).obj K) :
    change ρ i (scalarComp h a b) x = change τ i b (change σ i a x) := by
  let p := b ≫ (fac(τ)).hom.app P
  have e : b = p ≫ (fac(τ)).inv.app P := by
    unfold p
    erw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [e, ← scalarComp_middle, change_fac_left, change_post]
  exact (change_pre i ((fac(τ)).inv.app P) p (change σ i a x)).symm

/-- The map on cohomology of a semilinear composite acts by the composite
on elements, including the derived restriction associator. -/
theorem change_comp (h : τ.comp σ = ρ) (a : K ⟶ res(σ).obj V) (b : V ⟶ res(τ).obj Z)
    (x : H(R,i).obj K) :
    change ρ i (scalarComp h a b) x = change τ i b (change σ i a x) := by
  let e := Q.objObjPreimageIso Z
  let p := b ≫ res(τ).map e.inv
  have hb : b = p ≫ res(τ).map e.hom := by
    unfold p
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, res(τ).map_id, Category.comp_id]
  rw [hb, ← scalarComp_postcomp, change_post, change_fac_both]
  exact (change_post i p e.hom (change σ i a x)).symm

theorem change_id (ε : R →+* R) (h : ε = RingHom.id R) (X : DerivedCategory (ModuleCat.{u} R))
    (x : H(R,i).obj X) : change ε i (scalarId ε h X) x = x := by
  subst ε
  let a := scalarId (RingHom.id R) rfl X
  have : IsIso (change (RingHom.id R) i a) := by
    unfold a scalarId change
    infer_instance
  apply (ModuleCat.mono_iff_injective (change (RingHom.id R) i a)).mp inferInstance
  exact (change_comp i rfl a a x).symm.trans
    (congrArg (fun z ↦ change (RingHom.id R) i z x) (scalarComp_id rfl rfl a))

end Masullo.PartII.Chapter3.EtaleMixed.Cohomology
