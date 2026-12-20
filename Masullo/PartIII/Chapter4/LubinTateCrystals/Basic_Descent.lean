module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Basic_Pullback
import Masullo.PartIII.Chapter4.LubinTateCrystals.Basic_Descent_Imports

/-! Restriction of crystals to whole charts for Complete III.4.3.1.3, p. 326. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals.Pullback

open NumberField IsDedekindDomain CategoryTheory Opposite AlgebraicGeometry
open Masullo.ADIV ModuleCat MonoidalCategory
open scoped TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory}

local notation "Site" => DeformationSiteObj M X

/-- The base change condition on affine objects, without a sheaf hypothesis. -/
@[expose] def OnAffines (P : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)) : Prop :=
  ∀ ⦃o o' : Site⦄ (f : o' ⟶ o), IsAffine o.etale.left → IsAffine o'.etale.left →
    IsIso (chartPullback (siteRings M X) P f.op)

variable {P Q : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)}

section Affines

private def affineArrows (o : Site) : Presieve o := fun ⦃u⦄ _ ↦ IsAffine u.etale.left

private theorem covers (o : Site) :
    Sieve.generate (affineArrows o) ∈ deformationSiteTopology M X o := by
  rw [deformationSiteTopology, GrothendieckTopology.mem_sInf]
  intro J hJ
  apply hJ
  intro x
  let U := o.etale.left.affineCover
  let p := U.f (U.idx x)
  have hp : Etale p := inferInstanceAs (Etale (o.etale.left.affineCover.f _))
  let W : (deformationChartScheme M o.chart).Etale :=
    MorphismProperty.Over.mk ⊤ (p ≫ o.etale.hom) inferInstance
  let f : DeformationSiteHom M ⟨o.chart, W⟩ o :=
    ⟨𝟙 o.chart, p, by rw [schemeMap_id]; exact (Category.comp_id _).symm⟩
  exact ⟨W, f, Sieve.le_generate (affineArrows o) _ f
    (inferInstanceAs (IsAffine (o.etale.left.affineCover.X (U.idx x)))), rfl, hp, U.covers x⟩

private theorem localSheaf (hQ : IsCrystal M X Q) (o : Site) :
    Presieve.IsSheafFor (Q.presheaf ⋙ forget _) (affineArrows o) := by
  have h := Presieve.isSheaf_iso _ (Functor.isoWhiskerLeft Q.presheaf
    AddCommGrpCat.coyonedaObjIsoForget) (hQ.1 _)
  exact h.isSheafFor _ (covers o)

private theorem sep (hQ : IsCrystal M X Q) {o : Site} {a b : Q.obj (op o)}
    (h : ∀ ⦃u : Site⦄ (f : u ⟶ o), IsAffine u.etale.left → Q.map f.op a = Q.map f.op b) :
    a = b :=
  (localSheaf hQ o).isSeparatedFor.ext (t₁ := a) (t₂ := b) h

private def sub (P : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    {u o : Site} (f : u ⟶ o) (x : P.obj (op o)) : P.obj (op u) := P.map f.op x

private theorem res_comp (P : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    {u v o : Site} (f : u ⟶ v) (g : v ⟶ o) (x : P.obj (op o)) :
    sub P f (sub P g x) = sub P (f ≫ g) x :=
  (P.map_comp_apply g.op f.op x).symm

private theorem res_id (P : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    (o : Site) (x : P.obj (op o)) : P.map (𝟙 o).op x = x := by
  change P.map (𝟙 (op o)) x = _
  rw [P.map_id]
  rfl

private theorem glue (hQ : IsCrystal M X Q)
    (L : ∀ o : Site, IsAffine o.etale.left → (P.obj (op o) ⟶ Q.obj (op o)))
    (hL : ∀ ⦃u o : Site⦄ (f : u ⟶ o) hu ho (x : P.obj (op o)),
      sub Q f (L o ho x) = L u hu (sub P f x)) (o : Site) (x : P.obj (op o)) :
    ∃ y : Q.obj (op o), ∀ ⦃u : Site⦄ (f : u ⟶ o) (hu : IsAffine u.etale.left),
      sub Q f y = L u hu (sub P f x) := by
  let a : Presieve.FamilyOfElements (Q.presheaf ⋙ forget _) (affineArrows o) :=
    fun {u} f hu ↦ L u hu (sub P f x)
  apply (localSheaf hQ o a ?_).exists
  intro u v z g k f t hu hv he
  apply sep hQ
  intro w p hw
  change sub Q p (sub Q g (L u hu (sub P f x))) =
    sub Q p (sub Q k (L v hv (sub P t x)))
  rw [res_comp, res_comp]
  refine (hL (p ≫ g) hw hu _).trans (Eq.trans ?_ (hL (p ≫ k) hw hv _).symm)
  rw [res_comp, res_comp, Category.assoc, Category.assoc, he]

private theorem glueMap (hQ : IsCrystal M X Q)
    (L : ∀ o : Site, IsAffine o.etale.left → (P.obj (op o) ⟶ Q.obj (op o)))
    (hL : ∀ ⦃u o : Site⦄ (f : u ⟶ o) hu ho (x : P.obj (op o)),
      Q.map f.op (L o ho x) = L u hu (P.map f.op x)) :
    ∃ ψ : P ⟶ Q, ∀ o ho, PresheafOfModules.Hom.app ψ (op o) = L o ho := by
  choose T hT using glue hQ L hL
  have ht (o : Site) (x : P.obj (op o)) {u : Site} (f : u ⟶ o) (hu : IsAffine u.etale.left) :
      Q.map f.op (T o x) = L u hu (P.map f.op x) := hT o x f hu
  let A (o : Site) : P.obj (op o) ⟶ Q.obj (op o) := ModuleCat.homEquiv.symm
    { toFun := T o
      map_add' := fun x y ↦ by
        apply sep hQ
        intro u f hu
        rw [map_add, ht _ _ _ hu, ht _ _ _ hu, ht _ _ _ hu, map_add]
        exact map_add (L u hu).hom _ _
      map_smul' := fun b x ↦ by
        apply sep hQ
        intro u f hu
        rw [RingHom.id_apply, Q.map_smul, ht _ _ _ hu, ht _ _ _ hu, P.map_smul]
        exact map_smul (L u hu).hom _ _ }
  let ψ : P ⟶ Q :=
    { app := fun o ↦ A o.unop
      naturality := fun {u v} f ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        symm
        refine sep hQ (o := v.unop) (a := Q.map f.unop.op (T u.unop x))
          (b := T v.unop (P.map f.unop.op x)) ?_
        intro w p hw
        change sub Q p (sub Q f.unop (T u.unop x)) =
          sub Q p (T v.unop (sub P f.unop x))
        rw [res_comp, hT _ _ _ hw, hT _ _ _ hw, res_comp] }
  refine ⟨ψ, fun o ho ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)⟩
  have he := ht o x (𝟙 o) ho
  rw [res_id, res_id] at he
  exact he

end Affines


-- Each affine object maps to its whole chart. The Cartesian condition on
-- the source makes the extension of a morphism along this map unique.
section Extension

private theorem comp_formula {C : Type 1} [Category.{0} C] (R : Cᵒᵖ ⥤ CommRingCat.{0})
    (P Q : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat)) {i j : Cᵒᵖ}
    (p : i ⟶ j) (ψ : P.obj i ⟶ Q.obj i) (χ : P.obj j ⟶ Q.obj j) :
    (∀ x, χ (P.map p x) = Q.map p (ψ x)) ↔ chartPullback R P p ≫ χ =
        (extendScalars (R.map p).hom).map ψ ≫ chartPullback R Q p := by
  constructor
  · intro h
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    have h₁ := chartPullback_one_tmul R P p x
    have h₂ := chartPullback_one_tmul R Q p (ψ x)
    rw [extendRestrictScalarsAdj_unit_app_apply] at h₁ h₂
    exact (congrArg χ h₁).trans ((h x).trans h₂.symm)
  · intro h x
    exact (congrArg χ (chartPullback_one_tmul R P p x).symm).trans
      ((congrArg (fun k => k ((extendRestrictScalarsAdj (R.map p).hom).unit.app _ x)) h).trans
        (chartPullback_one_tmul R Q p (ψ x)))

private theorem base_ext {C : Type 1} [Category.{0} C] (R : Cᵒᵖ ⥤ CommRingCat.{0})
    (P : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat)) {i j : Cᵒᵖ}
    (p : i ⟶ j) (hp : IsIso (chartPullback R P p)) {D : ModuleCat.{0} (R.obj j)}
    (a b : P.obj j ⟶ D) (he : ∀ x, a (P.map p x) = b (P.map p x)) : a = b := by
  rw [← cancel_epi (chartPullback R P p)]
  apply ((extendRestrictScalarsAdj (R.map p).hom).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := chartPullback_one_tmul R P p x
  exact (congrArg a h).trans ((he x).trans (congrArg b h.symm))

private def overChart (o : Site) : o ⟶ wholeChart (M := M) o.chart :=
  ⟨𝟙 o.chart, o.etale.hom, congrArg (o.etale.hom ≫ ·) (schemeMap_id o.chart).symm⟩

private theorem overChart_square {o u : Site} (f : u ⟶ o) :
    f ≫ overChart o = overChart u ≫ wholeChartHom f.chartHom :=
  DeformationSiteHom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) f.comm

private theorem isAffineChart (ch : DeformationChart X) :
    IsAffine (wholeChart (M := M) ch).etale.left := by
  change IsAffine (Spec (CommRingCat.of (deformationChartRing M ch)))
  infer_instance

private theorem isoChart (ch : (DeformationChart X)ᵒᵖ) :
    IsIso ((chartRingsToSite M X).app ch) :=
  inferInstanceAs (IsIso (Scheme.ΓSpecIso (CommRingCat.of (deformationChartRing M ch.unop))).inv)

private def onWhole (φ : wholeRestriction.obj P ⟶ wholeRestriction.obj Q) (ch : DeformationChart X) :
    P.obj (op (wholeChart ch)) ⟶ Q.obj (op (wholeChart ch)) :=
  ModuleCat.homEquiv.symm
    { toFun := φ.app (op ch)
      map_add' := map_add _
      map_smul' := fun b x ↦ by
        have := isoChart (M := M) (op ch)
        let e := (asIso ((chartRingsToSite M X).app (op ch))).commRingCatIsoToRingEquiv
        obtain ⟨a, rfl⟩ := e.surjective b
        exact map_smul (φ.app (op ch)).hom a (show (wholeRestriction.obj P).obj (op ch) from x) }

private theorem affineApp (hP : OnAffines P)
    (φ : wholeRestriction.obj P ⟶ wholeRestriction.obj Q) (o : Site) (ho : IsAffine o.etale.left) :
    ∃ L : P.obj (op o) ⟶ Q.obj (op o), ∀ x,
      L (P.map (overChart o).op x) = Q.map (overChart o).op (onWhole φ o.chart x) := by
  have := hP (overChart o) (isAffineChart _) ho
  let p := (overChart o).op
  refine ⟨inv (chartPullback (siteRings M X) P p) ≫
    (extendScalars ((siteRings M X).map p).hom).map (onWhole φ o.chart) ≫
    chartPullback (siteRings M X) Q p, ?_⟩
  exact (comp_formula _ _ _ _ _ _).mpr (IsIso.hom_inv_id_assoc _ _)

private theorem affineNatural (hP : OnAffines P)
    (φ : wholeRestriction.obj P ⟶ wholeRestriction.obj Q)
    (L : ∀ o : Site, IsAffine o.etale.left → (P.obj (op o) ⟶ Q.obj (op o)))
    (hL : ∀ o ho x, L o ho (sub P (overChart o) x) = sub Q (overChart o) (onWhole φ o.chart x))
    {u o : Site} (f : u ⟶ o) (hu : IsAffine u.etale.left) (ho : IsAffine o.etale.left)
    (x : P.obj (op o)) : Q.map f.op (L o ho x) = L u hu (P.map f.op x) := by
  let R := (siteRings M X ⋙ forget₂ _ RingCat)
  let a := L o ho ≫ Q.map f.op
  let b := P.map f.op ≫ (restrictScalars (R.map f.op).hom).map (L u hu)
  suffices a = b from congrArg (fun z ↦ z x) this
  apply base_ext (siteRings M X) P (overChart o).op (hP _ (isAffineChart _) ho) a b
  intro y
  let k := wholeChartHom (M := M) f.chartHom
  have eq : sub Q k (onWhole φ o.chart y) = onWhole φ u.chart (sub P k y) :=
    (PresheafOfModules.naturality_apply φ f.chartHom.op y).symm
  change sub Q f (L o ho (sub P (overChart o) y)) = L u hu (sub P f (sub P (overChart o) y))
  rw [hL, res_comp, res_comp, overChart_square, ← res_comp, ← res_comp, hL, eq]

/-- A map on the whole charts extends to the site by scalar extension on
affines followed by sheaf gluing. -/
theorem extend_map (hP : OnAffines P) (hQ : IsCrystal M X Q)
    (φ : wholeRestriction.obj P ⟶ wholeRestriction.obj Q) :
    ∃ ψ : P ⟶ Q, wholeRestriction.map ψ = φ := by
  choose L hL using affineApp hP φ
  obtain ⟨ψ, hψ⟩ := glueMap hQ L (fun {_ _} f ↦ affineNatural hP φ L hL f)
  refine ⟨ψ, ?_⟩
  apply PresheafOfModules.hom_ext
  intro ch
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let o := wholeChart (M := M) ch.unop
  have ho : IsAffine o.etale.left := isAffineChart ch.unop
  have h : L o ho x = onWhole φ o.chart x :=
    (congrArg (L o ho) (res_id P o x).symm).trans ((hL o ho x).trans (res_id Q o _))
  rw [← hψ] at h
  exact h

/-- Morphisms into a crystal are determined on whole charts when their
source satisfies base change on affine objects. -/
theorem map_ext (hP : OnAffines P) (hQ : IsCrystal M X Q)
    {a b : P ⟶ Q} (h : wholeRestriction.map a = wholeRestriction.map b) : a = b := by
  have ha (u : Site) (hu : IsAffine u.etale.left) : a.app (op u) = b.app (op u) := by
    apply base_ext (siteRings M X) P (overChart u).op (hP _ (isAffineChart _) hu)
    intro x
    rw [PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply]
    exact congrArg (Q.map (overChart u).op)
      (congrArg (fun z ↦ PresheafOfModules.Hom.app z (op u.chart) x) h)
  apply PresheafOfModules.hom_ext
  intro o
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine sep hQ (o := o.unop) ?_
  intro u f hu
  exact (PresheafOfModules.naturality_apply a f.op x).symm.trans
    ((congrArg (fun t ↦ t (P.map f.op x)) (ha u hu)).trans (PresheafOfModules.naturality_apply b f.op x))

/-- An isomorphism after restriction is already an isomorphism on affines. -/
theorem iso_on_affines (hP : OnAffines P) (hQ : IsCrystal M X Q)
    (a : P ⟶ Q) (ha : IsIso (wholeRestriction.map a))
    (o : Site) (ho : IsAffine o.etale.left) : IsIso (a.app (op o)) := by
  let p := (overChart o).op
  have hp := hP (overChart o) (isAffineChart _) ho
  have hq := hQ.2 (overChart o) (isAffineChart _) ho
  have hi : IsIso (a.app (op (wholeChart (M := M) o.chart))) := by
    let E := PresheafOfModules.evaluation (chartRings M X ⋙ forget₂ _ RingCat) (op o.chart)
    have h := (ConcreteCategory.isIso_iff_bijective (E.map (wholeRestriction.map a))).mp (by infer_instance)
    exact (ConcreteCategory.isIso_iff_bijective _).mpr h
  have eq := (comp_formula (siteRings M X) P Q p (a.app _) (a.app _)).mp
    (PresheafOfModules.naturality_apply a p)
  rw [← isIso_comp_left_iff (chartPullback (siteRings M X) P p), eq]
  infer_instance

end Extension

/-- An isomorphism on whole charts between crystals is an isomorphism. -/
theorem iso_of_whole (hP : IsCrystal M X P) (hQ : IsCrystal M X Q)
    (a : P ⟶ Q) (ha : IsIso (wholeRestriction.map a)) : IsIso a := by
  obtain ⟨b, hb⟩ := extend_map hQ.2 hP (inv (wholeRestriction.map a))
  refine ⟨b, map_ext hP.2 hP ?_, map_ext hQ.2 hQ ?_⟩
  · rw [Functor.map_comp, hb, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  · rw [Functor.map_comp, hb, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]

/-- The unit presheaf is already a crystal. -/
theorem unit_crystal (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory) :
    IsCrystal M X (𝟙_ _) := by
  refine ⟨?_, fun {_ _} f _ _ ↦ (finiteCartesian_unit (siteRings M X)).2 f.op⟩
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab.{0})
  rw [isSheaf_iff_isSheaf_of_type]
  have h := (deformationStructureSheaf M X).property
  rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget _), isSheaf_iff_isSheaf_of_type] at h
  intro o S hS
  refine Presieve.isSheafFor_of_nat_equiv (P₁ := (deformationStructureSheaf M X).obj ⋙ forget _)
    (fun {u} ↦ ((deformationStructureSheaf_obj_iso M u).toLinearEquiv.toEquiv.trans Equiv.ulift))
    ?_ (h S hS)
  intro u v f x
  exact deformationStructureSheaf_map_apply M f x

/-- The presheaf tensor product satisfies base change on affine objects. -/
theorem OnAffines.tensor (hP : OnAffines P) (hQ : OnAffines Q) : OnAffines (P ⊗ Q) :=
  fun {_ _} f ho hu ↦ cartesian_tensor (siteRings M X) P Q f.op (hP f ho hu) (hQ f ho hu)

end Masullo.ADIII.LTCrystals.Pullback
