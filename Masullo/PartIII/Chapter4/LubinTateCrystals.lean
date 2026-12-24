module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Operators
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward
public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.Models
public import Masullo.PartIII.Chapter4.LubinTateCrystals.Examples
import Masullo.PartIII.Chapter4.LubinTateCrystals_Imports

/-! Complete, Part III, Chapter 4, §III.4.3 "Lubin–Tate crystals" (PDF pp. 325–335; TeX lines
29227–30205). This file contains §III.4.3.5, the reduction at `h = 0`.

The earlier parts of the section are in
* `LubinTateCrystals/Basic.lean`: §III.4.3.1, crystals and Grothendieck connections;
* `LubinTateCrystals/Basis.lean`: §§III.4.3.2–III.4.3.3, divided polynomials and coefficients;
* `LubinTateCrystals/Operators.lean`: §§III.4.3.3–III.4.3.4, series and higher operators;
* `LubinTateCrystals/Examples.lean`: Examples III.4.3.4.3 and III.4.3.4.4.

Here `ThickeningLift` records the lifts of the generators to a thickening, `ReductionData` describes
the functor `ℳ ↦ ℳ_0`, and `crystal_specialization` is Theorem III.4.3.5.1. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Simplicial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

/-! ### Crystals as sheaves of `S`-modules -/

section FkGSheafHelpers

private theorem fkG_type_isSheaf_of_ab {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {P : Cᵒᵖ ⥤ Ab.{0}} (h : Presheaf.IsSheaf J P) : Presieve.IsSheaf J (P ⋙ forget _) := by
  have : PreservesLimitsOfSize.{0, 1} (forget Ab.{0}) :=
    preservesLimits_of_natIso AddCommGrpCat.coyonedaObjIsoForget
  rw [← isSheaf_iff_isSheaf_of_type]
  exact Presheaf.isSheaf_comp_of_isSheaf J P (forget _) h

private theorem fkG_ab_isSheaf_of_type {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {P : Cᵒᵖ ⥤ Ab.{0}} (h : Presieve.IsSheaf J (P ⋙ forget _)) : Presheaf.IsSheaf J P := by
  have : ReflectsLimitsOfSize.{0, 1} AddCommGrpCat.uliftFunctor.{1, 0} :=
    inferInstance
  apply Presheaf.isSheaf_of_isSheaf_comp J P AddCommGrpCat.uliftFunctor.{1, 0}
  rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget _), isSheaf_iff_isSheaf_of_type]
  intro T s hs
  exact Presieve.isSheafFor_of_nat_equiv (P₁ := P ⋙ forget _)
    (P₂ := (P ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ⋙ forget _)
    (fun {_} ↦ Equiv.ulift.symm) (fun _ _ _ _ ↦ rfl) (h s hs)

end FkGSheafHelpers

section Scalars

variable (X : (smoothBSchemes H).FullSubcategory)

/-- The restriction maps of the structure sheaf of `𝒮_G(X)` are `S`-linear. -/
theorem siteRings_map_scalar {o o' : (DeformationSiteObj M X)ᵒᵖ} (f : o ⟶ o') (s : S) :
    ((siteRings M X).map f).hom (deformationObjAlgMap M o.unop s) =
      deformationObjAlgMap M o'.unop s := by
  let 𝒪 := deformationStructureSheaf M X
  let x : 𝒪.obj.obj o := (deformationStructureSheaf_obj_iso M o.unop).inv (ULift.up 1)
  have hl := deformationStructureSheaf_map_apply M f.unop ((ULift.up s : ULift.{1} S) • x)
  have hr := deformationStructureSheaf_map_apply M f.unop x
  rw [map_smul, map_smul, map_smul] at hl
  have h1 : (deformationStructureSheaf_obj_iso M o.unop).hom x = ULift.up 1 :=
    ConcreteCategory.congr_hom (deformationStructureSheaf_obj_iso M o.unop).inv_hom_id _
  rw [h1] at hl hr
  have hl' : deformationObjAlgMap M o'.unop s *
      ((deformationStructureSheaf_obj_iso M o'.unop).hom (𝒪.obj.map f x)).down =
        f.unop.schemeHom.appTop.hom (deformationObjAlgMap M o.unop s * 1) := hl
  have hr' : ((deformationStructureSheaf_obj_iso M o'.unop).hom (𝒪.obj.map f x)).down =
      f.unop.schemeHom.appTop.hom 1 := hr
  rw [hr', map_one, mul_one, mul_one] at hl'
  exact hl'.symm

/-- The sections of a sheaf of `𝒪`-modules on `𝒮_G(X)` as modules over `S`. -/
@[expose] def scalarSections (ℳ : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)) :
    (DeformationSiteObj M X)ᵒᵖ ⥤ ModuleCat.{0} S where
  obj o := (ModuleCat.restrictScalars (deformationObjAlgMap M o.unop)).obj (ℳ.obj o)
  map {o o'} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (deformationObjAlgMap M o.unop)).obj (ℳ.obj o))
    (Y := (ModuleCat.restrictScalars (deformationObjAlgMap M o'.unop)).obj (ℳ.obj o'))
    { toFun := fun m ↦ ℳ.map f m
      map_add' := fun m n ↦ map_add (ℳ.map f).hom m n
      map_smul' := fun s m ↦ (ℳ.map_smul f (deformationObjAlgMap M o.unop s) m).trans
        (congrArg (· • ℳ.map f m) (siteRings_map_scalar M X f s)) }
  map_id o := ModuleCat.hom_ext (LinearMap.ext fun m ↦
    ConcreteCategory.congr_hom (congrArg (forget₂ _ Ab).map (ℳ.map_id o)) m)
  map_comp f f' := ModuleCat.hom_ext (LinearMap.ext fun m ↦
    ConcreteCategory.congr_hom (congrArg (forget₂ _ Ab).map (ℳ.map_comp f f')) m)

theorem scalarSections_obj (ℳ : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    (o : (DeformationSiteObj M X)ᵒᵖ) :
    (scalarSections M X ℳ).obj o =
      (ModuleCat.restrictScalars (deformationObjAlgMap M o.unop)).obj (ℳ.obj o) := by rfl

/-- The restriction maps of `scalarSections ℳ` are those of `ℳ`, on the same underlying sets. -/
theorem scalarSections_map_apply (ℳ : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    {o o' : (DeformationSiteObj M X)ᵒᵖ} (f : o ⟶ o') (m : ℳ.obj o) :
    ((scalarSections M X ℳ).map f).hom m = ℳ.map f m := by rfl

/-- The sections of `ℳ` as `S`-modules in the universe used for sheaf cohomology on the site. -/
@[expose] def scalarPresheaf : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat) ⥤
    ((DeformationSiteObj M X)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} S)) where
  obj ℳ := scalarSections M X ℳ ⋙ moduleCatLift S
  map φ := Functor.whiskerRight
    { app := fun o ↦ (ModuleCat.restrictScalars (deformationObjAlgMap M o.unop)).map (φ.app o)
      naturality := fun _ _ f ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦
        PresheafOfModules.naturality_apply φ f m) } (moduleCatLift S)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem scalarPresheaf_obj (ℳ : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)) :
    (scalarPresheaf M X).obj ℳ = scalarSections M X ℳ ⋙ moduleCatLift S := by rfl

/-- The map of `S`-modules of sections induced by a map `φ` of sheaves of modules is `φ` on the
same underlying sets (lifted to the larger universe). -/
theorem scalarPresheaf_map_app_apply {ℳ 𝒩 : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)}
    (φ : ℳ ⟶ 𝒩) (o : (DeformationSiteObj M X)ᵒᵖ) (m : ℳ.obj o) :
    (((scalarPresheaf M X).map φ).app o).hom (ULift.up m) =
      ULift.up (PresheafOfModules.Hom.app φ o m) := by rfl

/-- A crystal is a sheaf of `S`-modules. -/
theorem scalarPresheaf_isSheaf (ℳ : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    (_h : IsCrystal M X ℳ) :
    Presheaf.IsSheaf (deformationSiteTopology M X) ((scalarPresheaf M X).obj ℳ) := by
  have h := fkG_type_isSheaf_of_ab _h.1
  rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget _), isSheaf_iff_isSheaf_of_type]
  intro T s hs
  exact Presieve.isSheafFor_of_nat_equiv (P₁ := ℳ.presheaf ⋙ forget _)
    (P₂ := (scalarPresheaf M X).obj ℳ ⋙ forget _)
    (fun {_} ↦ Equiv.ulift.symm) (fun _ _ _ _ ↦ rfl) (h s hs)


/-- Paper: Complete Theorem III.4.3.5.1, p. 334. A finite locally free crystal as a sheaf of
`S`-modules on `𝒮_G(X)`. -/
def crystalSheaf : (IsLocallyFreeCrystal M X).FullSubcategory ⥤
    Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) :=
  ObjectProperty.lift _ ((IsLocallyFreeCrystal M X).ι ⋙ scalarPresheaf M X)
    fun ℳ ↦ scalarPresheaf_isSheaf M X ℳ.obj ℳ.property.1

/-- The sections of `crystalSheaf` on an object are the sections of the crystal. -/
def crystalSheafEquiv (ℳ : (IsLocallyFreeCrystal M X).FullSubcategory) (o : DeformationSiteObj M X) :
    ℳ.obj.obj (op o) ≃+ ((crystalSheaf M X).obj ℳ).obj.obj (op o) where
  toFun m := ULift.up m
  invFun z := ULift.down z
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem crystalSheafEquiv_smul (ℳ : (IsLocallyFreeCrystal M X).FullSubcategory)
    (o : DeformationSiteObj M X) (s : S) (m : ℳ.obj.obj (op o)) :
    let b : (siteRings M X ⋙ forget₂ CommRingCat RingCat).obj (op o) := deformationObjAlgMap M o s
    crystalSheafEquiv M X ℳ o (b • m) =
      (ULift.up s : ULift.{1} S) • crystalSheafEquiv M X ℳ o m := by rfl

theorem crystalSheafEquiv_map (ℳ : (IsLocallyFreeCrystal M X).FullSubcategory)
    {o o' : DeformationSiteObj M X} (f : o' ⟶ o) (m : ℳ.obj.obj (op o)) :
    crystalSheafEquiv M X ℳ o' (ℳ.obj.map f.op m) =
      ((crystalSheaf M X).obj ℳ).obj.map f.op (crystalSheafEquiv M X ℳ o m) := by rfl

theorem crystalSheafEquiv_hom {ℳ 𝒩 : (IsLocallyFreeCrystal M X).FullSubcategory} (φ : ℳ ⟶ 𝒩)
    (o : DeformationSiteObj M X) (m : ℳ.obj.obj (op o)) :
    crystalSheafEquiv M X 𝒩 o
        (PresheafOfModules.Hom.app ((IsLocallyFreeCrystal M X).ι.map φ) (op o) m) =
      ((crystalSheaf M X).map φ).hom.app (op o) (crystalSheafEquiv M X ℳ o m) := by rfl

end Scalars

/-! ### Finite locally free crystals on `Cris_A(X/B)` -/

section Cris

variable (X : Over (specB H))

/-- Paper: Complete Theorem III.4.3.5.1, p. 334. A finite locally free crystal on `Cris_A(X/B)`:
on every affine thickening the sections are a finite projective module. -/
structure FiniteCrisCrystal extends RamifiedCrisCrystal M X where
  finite_projective (T : RamifiedCrisObj M X) (_ : IsAffine T.T.left) :
    letI := modStruct T
    Module.Finite Γ(T.T.left, ⊤) (sheaf.obj.obj (op T)) ∧
      Module.Projective Γ(T.T.left, ⊤) (sheaf.obj.obj (op T))

variable {M X}

/-- A morphism of crystals is a map of sheaves which is linear over the structure sheaf. -/
@[ext] structure FiniteCrisCrystal.Hom (C D : FiniteCrisCrystal M X) where
  hom : C.sheaf ⟶ D.sheaf
  linear (T : RamifiedCrisObj M X) (b : Γ(T.T.left, ⊤)) (m : C.sheaf.obj.obj (op T)) :
    hom.hom.app (op T) ((C.modStruct T).smul b m) =
      (D.modStruct T).smul b (hom.hom.app (op T) m)

instance instCategoryFiniteCrisCrystal : Category.{1} (FiniteCrisCrystal M X) where
  Hom := FiniteCrisCrystal.Hom
  id C := ⟨𝟙 C.sheaf, fun _ _ _ ↦ rfl⟩
  comp φ ψ := ⟨φ.hom ≫ ψ.hom, fun T b m ↦
    (congrArg (ψ.hom.hom.app (op T)) (φ.linear T b m)).trans (ψ.linear T b _)⟩
  id_comp _ := FiniteCrisCrystal.Hom.ext (Category.id_comp _)
  comp_id _ := FiniteCrisCrystal.Hom.ext (Category.comp_id _)
  assoc _ _ _ := FiniteCrisCrystal.Hom.ext (Category.assoc _ _ _)

variable (M X)

/-- The underlying sheaf of `B`-modules. -/
@[expose] def FiniteCrisCrystal.forget : FiniteCrisCrystal M X ⥤
    Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) where
  obj C := C.sheaf
  map φ := FiniteCrisCrystal.Hom.hom φ

end Cris

/-! ### Lifts of the generators to a thickening, and the functor `ℳ ↦ ℳ_0` -/

section Reduction

variable {X : (smoothBSchemes H).FullSubcategory}

/-- Paper: Complete Theorem III.4.3.5.1, p. 334, in the proof. A list of `a + 1` lifts of the
generators `U` to a thickening `V ↪ T`, with the resulting map `A_r^a → Γ(T, 𝒪_T)`. The map is zero
on `h`, reduces to the given map `V → Y` on every coordinate, and respects the divided powers: if
`c_n w = z^n` modulo `h` for an element `z` of the kernel `K^a`, then the image of `w` is the `n`th
divided power of the image of `z`. By the universal property of the divided envelope the map is
determined by the images of the coordinates. -/
structure ThickeningLift (T : RamifiedCrisObj M X.obj) (P : Presentation X) (r : ℕ+) (a : ℕ) where
  y : T.U.left ⟶ Scheme.Spec.obj P.Y.left
  over : y ≫ P.Y.hom = T.U.hom
  map : ringAt M (P.index r) a →+* Γ(T.T.left, ⊤)
  base (s : S) : map (algebraMap S (ringAt M (P.index r) a) s) =
    overSpecBAlgMap (T := T.T) ⊤ s.constantCoeff
  coord (j : Fin (a + 1)) (x : P.U) :
    T.i.appTop.hom (map (P.toRing M a r (algebraMap P[Fin (a + 1) × P.U]
      (adamsEnvelope M (vertexIdeal (H := H) P.coord a)) (MvPolynomial.X (j, x))))) =
        y.appTop.hom ((Scheme.ΓSpecIso P.Y.left.unop).inv.hom x.val)
  divided (n : ℕ) (z : P[Fin (a + 1) × P.U]) (_ : z ∈ vertexIdeal (H := H) P.coord a)
    (w w' : adamsEnvelope M (vertexIdeal (H := H) P.coord a)) :
    algebraMap S _ (PowerSeries.C (scalarFactorial M n)) * w =
        algebraMap P[Fin (a + 1) × P.U] _ z ^ n + algebraMap S _ PowerSeries.X * w' →
      letI : Algebra (𝓞 H) Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
      map (P.toRing M a r w) =
        (T.dpow ⊤).dpow n (map (P.toRing M a r (algebraMap P[Fin (a + 1) × P.U] _ z)))

section ThickeningHelpers

open scoped TensorProduct

local notation "B₀" => 𝓞 H
local notation "S₀" => PowerSeries B₀

-- Transfer the factorial bound to an affine open of a crystalline thickening.
private theorem lift_bound_of_surjective {R A : Type} [CommRing R] [CommRing A]
    [Algebra B₀ R] [Algebra B₀ A] {I : Ideal R} {J : Ideal A}
    {γ : RamifiedDividedPowers M I} {δ : RamifiedDividedPowers M J}
    (q : R →ₐ[B₀] A) (hq : Function.Surjective q) (heq : I.map q.toRingHom = J)
    (hδ : γ.IsDPMorphism δ q) (r : ℕ) (h : γ.factorialFiltration r = ⊥) :
    δ.factorialFiltration r = ⊥ := by
  have hf : δ.dpFiltration r ≤ (γ.dpFiltration r).map q.toRingHom := by
    rw [RamifiedDividedPowers.dpFiltration, Ideal.span_le]
    rintro _ ⟨k, x, n, hx, hn, rfl⟩
    choose y hy he using fun i ↦
      (show ∃ y ∈ I, q y = x i from (Ideal.mem_map_iff_of_surjective _ hq).mp
        (heq.symm ▸ hx i))
    have hz : (∏ i, δ.dpow (n i) (x i)) = q (∏ i, γ.dpow (n i) (y i)) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hδ.2 _ _ (hy i), he]
    rw [hz]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨k, y, n, hy, hn, rfl⟩)
  have he : (γ.factorialFiltration r).map q.toRingHom = ⊥ := by rw [h, Ideal.map_bot]
  rw [RamifiedDividedPowers.factorialFiltration, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    show q.toRingHom (algebraMap B₀ R (scalarFactorial M r)) = _ from
      q.commutes (scalarFactorial M r)] at he
  exact le_bot_iff.mp ((Ideal.mul_mono_right hf).trans he.le)

private theorem lift_ker_baseChange
    {X₀ X Y₀ Y : Scheme.{0}} (iX : X₀ ⟶ X) (iY : Y₀ ⟶ Y)
    (f : Y ⟶ X) (g : Y₀ ⟶ X₀) [IsClosedImmersion iX] [IsClosedImmersion iY]
    (h : IsPullback iY g f iX)
    (V : X.affineOpens) (W : Y.affineOpens) (hW : W.val ≤ f ⁻¹ᵁ V.val) :
    (RingHom.ker (iX.app V.val).hom).map (f.appLE V.val W.val hW).hom =
      RingHom.ker (iY.app W.val).hom := by
  have hle : iY ⁻¹ᵁ W.val ≤ g ⁻¹ᵁ (iX ⁻¹ᵁ V.val) := by
    intro z hz
    have hz' := hW hz
    have he := congrArg (fun k : Y₀ ⟶ X ↦ k z) h.w
    change f (iY z) = iX (g z) at he
    change iX (g z) ∈ V.val
    rwa [← he]
  have hUY : iY ⁻¹ᵁ W.val = g ⁻¹ᵁ (iX ⁻¹ᵁ V.val) ⊓ iY ⁻¹ᵁ W.val :=
    (inf_eq_right.mpr hle).symm
  have hp := (isIso_pushoutSection_iff h.flip hW le_rfl hUY).mp
    (isIso_pushoutSection_of_isAffineOpen h.flip hW le_rfl hUY
      V.property W.property (V.property.preimage iX))
  have he := CommRingCat.ker_inr_of_isPushout _ _ _ _ hp
    (by simpa [Scheme.Hom.appLE] using iX.app_surjective V.val V.property)
  rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_eq_app] at he
  exact he.symm

private theorem lift_affine_bound (T : RamifiedCrisObj M X.obj) (t : T.T.left) :
    ∃ (D : RamifiedCrisObj M X.obj) (f : D ⟶ T) (r : ℕ+),
      IsRamifiedCrisEtaleArrow M f ∧ t ∈ Set.range f.t.left.base ∧ IsAffine D.T.left ∧
      (letI : Algebra B₀ Γ(D.T.left, ⊤) := (overSpecBAlgMap (T := D.T) ⊤).toAlgebra
       (D.dpow ⊤).factorialFiltration r.val = ⊥) := by
  obtain ⟨V, ht, hV, r, hr⟩ := T.local_bound t
  obtain ⟨D, f, e, hf, he⟩ := T.exists_etale_lift hV.fromSpec
  let : IsOpenImmersion f.t.left := he.symm ▸
    (inferInstance : IsOpenImmersion (e.hom ≫ hV.fromSpec))
  have hv : f.t.left.opensRange = V := by
    simp only [he, Scheme.Hom.opensRange_comp_of_isIso, hV.opensRange_fromSpec]
  have hw : f.t.left ⁻¹ᵁ V = ⊤ := hv ▸ f.t.left.preimage_opensRange
  let : IsAffine D.T.left := isAffine_of_isAffineHom e.hom
  let := T.isClosed
  let := D.isClosed
  refine ⟨D, f, r, hf, (show t ∈ f.t.left.opensRange by rw [hv]; exact ht), inferInstance, ?_⟩
  have hW : IsAffineOpen (f.t.left ⁻¹ᵁ V) := hw.symm ▸ isAffineOpen_top D.T.left
  have hk := lift_ker_baseChange T.i D.i _ _ hf.2 ⟨V, hV⟩ ⟨_, hW⟩ le_rfl
  dsimp only at hk
  rw [Scheme.Hom.appLE_eq_app] at hk
  let : Algebra B₀ Γ(T.T.left, V) := (overSpecBAlgMap (T := T.T) V).toAlgebra
  let : Algebra B₀ Γ(D.T.left, f.t.left ⁻¹ᵁ V) :=
    (overSpecBAlgMap (T := D.T) (f.t.left ⁻¹ᵁ V)).toAlgebra
  let : IsIso (f.t.left.app V) := f.t.left.isIso_app V hv.ge
  have hq : Function.Surjective (overSpecBAlgHom f.t V).toRingHom := by
    rw [overSpecBAlgHom_toRingHom]
    exact (ConcreteCategory.bijective_of_isIso (f.t.left.app V)).2
  have hb := lift_bound_of_surjective M (overSpecBAlgHom f.t V) hq
    (by rw [overSpecBAlgHom_toRingHom]; exact hk) (f.dp_compat V) r.val hr
  exact hw ▸ hb

private theorem lift_presentation (T : RamifiedCrisObj M X.obj) [IsAffine T.T.left] :
    ∃ (P : Presentation X) (y : T.U.left ⟶ Scheme.Spec.obj P.Y.left),
      y ≫ P.Y.hom = T.U.hom := by
  obtain ⟨P, y, hy⟩ := Points.affine_presentation (X := X) T
  exact ⟨P, y.hom, hy⟩

private theorem lift_presentationMap_surjective {X : (smoothBSchemes H).FullSubcategory}
    (P : Presentation X) :
    Function.Surjective (presentationMap H P.coord) := by
  intro y
  have hy : y ∈ (⊤ : Subalgebra (𝓞 H) P.ring) := trivial
  have hgen : Algebra.adjoin (𝓞 H) (Set.range P.coord) = ⊤ := by
    have h := P.gen
    have hr : Set.range P.coord = ((P.U : Set P.Y.left.unop)) := by
      ext z
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
    rw [hr]
    exact h
  rw [← hgen, Algebra.adjoin_range_eq_range_aeval] at hy
  obtain ⟨p, hp⟩ := hy
  refine ⟨MvPolynomial.map PowerSeries.C p, ?_⟩
  rw [← hp, presentationMap, MvPolynomial.eval₂Hom_map_hom]
  simp only [MvPolynomial.coe_eval₂Hom]
  have hc : ((algebraMap (𝓞 H) P.ring).comp PowerSeries.constantCoeff).comp
      (PowerSeries.C (R := 𝓞 H)) = algebraMap (𝓞 H) P.ring := by
    ext b
    simp only [RingHom.comp_apply, PowerSeries.constantCoeff_C]
  rw [hc]
  rfl

private theorem lift_vertex_presentation_surjective
    {X : (smoothBSchemes H).FullSubcategory} (P : Presentation X) (a : ℕ) :
    Function.Surjective (presentationMap H (fun p : Fin (a + 1) × P.U ↦ P.coord p.2)) := by
  intro z
  obtain ⟨p, hp⟩ := lift_presentationMap_surjective P z
  refine ⟨MvPolynomial.rename (fun x ↦ (0, x)) p, ?_⟩
  simpa only [presentationMap, MvPolynomial.eval₂Hom_rename, Function.comp_def] using hp

private theorem lift_special_poly {ι R : Type} [CommRing R] [Algebra B₀ R] (u : ι → R) :
    let K := RingHom.ker (presentationMap H u)
    ∃ π : specialFibrePoly H ι →ₐ[B₀] R,
      (∀ z, π (toSpecialFibrePoly H ι z) = presentationMap H u z) ∧
      specialFibreIdeal K ≤ RingHom.ker π.toRingHom := by
  intro K
  let v := presentationMap H u
  let v₀ : MvPolynomial ι S₀ →ₐ[B₀] R :=
    { v with
      commutes' := fun b ↦ by
        change v (MvPolynomial.C (PowerSeries.C b)) = algebraMap B₀ R b
        simp only [v, presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          PowerSeries.constantCoeff_C] }
  have hv : ∀ z ∈ Ideal.span {MvPolynomial.C (PowerSeries.X : S₀)}, v₀ z = 0 :=
    fun z hz ↦ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (presentationMap_ker_mem_h (H := H) u)) :
      Ideal.span {MvPolynomial.C PowerSeries.X} ≤ K) hz
  let π : specialFibrePoly H ι →ₐ[B₀] R := Ideal.Quotient.liftₐ _ v₀ hv
  have hπ (z) : π (toSpecialFibrePoly H ι z) = v z := by rfl
  have hJ : specialFibreIdeal K ≤ RingHom.ker π.toRingHom := by
    rw [specialFibreIdeal, Ideal.map_le_iff_le_comap]
    intro z hz
    exact (hπ z).trans hz
  exact ⟨π, hπ, hJ⟩

private theorem lift_integral_range {ι R : Type} [Finite ι] [CommRing R] [Algebra B₀ R]
    (u : ι → R) (hs : Algebra.Smooth B₀ R) (hu : Function.Surjective (presentationMap H u))
    (π : specialFibrePoly H ι →ₐ[B₀] R)
    (hJ : specialFibreIdeal (RingHom.ker (presentationMap H u)) ≤ RingHom.ker π.toRingHom) :
    let K := RingHom.ker (presentationMap H u)
    let j : R →ₐ[B₀] TensorProduct B₀ R H := Algebra.TensorProduct.includeLeft
    let τ := Algebra.TensorProduct.map π (AlgHom.id B₀ H)
    ∀ z, τ (specialFibreToRat M K z) ∈ j.range := by
  intro K j τ z
  let l : specialFibrePoly H ι →ₐ[B₀] TensorProduct B₀ (specialFibrePoly H ι) H :=
    Algebra.TensorProduct.includeLeft
  have ht (z) : τ (l z) = j (π z) := by
    change Algebra.TensorProduct.map π (AlgHom.id B₀ H) (z ⊗ₜ[B₀] (1 : H)) =
      π z ⊗ₜ[B₀] (1 : H)
    rw [Algebra.TensorProduct.map_tmul, map_one]
  have hrange : specialFibreToRat M K z ∈ ramifiedPDEnvelope M (specialFibreIdeal K) := by
    rw [← SetLike.mem_coe, ← Taylor.divided_range M u hs hu]
    exact ⟨z, rfl⟩
  suffices ∀ w ∈ ramifiedPDEnvelope M (specialFibreIdeal K), τ w ∈ j.range from this _ hrange
  intro w hw
  induction hw using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨p, hp, n, hn, rfl⟩ := hw
    change Algebra.TensorProduct.map π (AlgHom.id B₀ H) (_ ⊗ₜ[B₀] _) ∈ j.range
    have hp₀ : π p = 0 := hJ hp
    rw [Algebra.TensorProduct.map_tmul, map_pow, hp₀,
      zero_pow (Nat.ne_of_gt hn), TensorProduct.zero_tmul]
    exact j.range.zero_mem
  | algebraMap p => exact ⟨π p, (ht p).symm⟩
  | add x y _ _ hx hy => rw [map_add]; exact j.range.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact j.range.mul_mem hx hy

private theorem lift_integral_augmentation {ι R : Type} [Finite ι]
    [CommRing R] [Algebra B₀ R] (u : ι → R)
    (hs : Algebra.Smooth B₀ R) (hu : Function.Surjective (presentationMap H u)) (r : ℕ+) :
    let K := RingHom.ker (presentationMap H u)
    let E := adamsEnvelope M K
    ∃ f : E →+* R,
      f.comp (algebraMap (MvPolynomial ι S₀) E) = presentationMap H u ∧
      hFactorialFiltration M K (presentationMap_ker_mem_h (H := H) u) r ≤ RingHom.ker f := by
  intro K E
  obtain ⟨π, hπ, hJ⟩ := lift_special_poly (H := H) u
  let v := presentationMap H u
  let C := TensorProduct B₀ R H
  let j : R →ₐ[B₀] C := Algebra.TensorProduct.includeLeft
  let l : specialFibrePoly H ι →ₐ[B₀] TensorProduct B₀ (specialFibrePoly H ι) H :=
    Algebra.TensorProduct.includeLeft
  let τ := Algebra.TensorProduct.map π (AlgHom.id B₀ H)
  have ht (z) : τ (l z) = j (π z) := by
    change Algebra.TensorProduct.map π (AlgHom.id B₀ H) (z ⊗ₜ[B₀] (1 : H)) =
      π z ⊗ₜ[B₀] (1 : H)
    rw [Algebra.TensorProduct.map_tmul, map_one]
  have hJn : (specialFibreIdeal K ^ (r : ℕ)).map l.toRingHom ≤ RingHom.ker τ.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    have h : specialFibreIdeal K ≤ (RingHom.ker τ.toRingHom).comap l.toRingHom := by
      intro z hz
      exact (ht z).trans ((congrArg j (hJ hz : π z = 0)).trans (map_zero j))
    exact (Ideal.pow_le_self r.ne_zero).trans h
  let ρ := toSpecialFibreEnvelope M K
  let ra := specialFibreToRat M K
  let a : E →+* C := τ.toRingHom.comp (ra.comp ρ)
  have ha (z : E) : a z ∈ j.range := lift_integral_range M u hs hu π hJ (ρ z)
  have : Module.Flat B₀ R := Algebra.Smooth.flat B₀ R
  let e := AlgEquiv.ofInjective j
    (Algebra.TensorProduct.includeLeft_injective (IsFractionRing.injective B₀ H))
  let f : E →+* R := e.symm.toRingHom.comp (a.codRestrict j.range.toSubring ha)
  have hf (z : E) : j (f z) = a z :=
    congrArg Subtype.val (e.apply_symm_apply (⟨a z, ha z⟩ : j.range))
  refine ⟨f, RingHom.ext fun z ↦ e.injective (Subtype.ext ?_), fun z hz ↦ ?_⟩
  · change j (f (algebraMap (MvPolynomial ι S₀) E z)) = j (v z)
    rw [hf]
    change τ (ra (ρ (algebraMap (MvPolynomial ι S₀) E z))) = j (v z)
    rw [← RingHom.comp_apply ρ, ← polyToSpecialFibreEnvelope_comp,
      RingHom.comp_apply, ← RingHom.comp_apply ra, specialFibreToRat_comp]
    exact (ht (toSpecialFibrePoly H ι z)).trans (congrArg j (hπ z))
  · have hc := (hFactorialFiltration_cofinal M hs u hu r.val r.pos).2
    have hz' : ρ z ∈ (specialFactorialSystem M K).level r := hc (Ideal.mem_map_of_mem _ hz)
    rw [specialFactorialSystem_level] at hz'
    have ho : ρ z ∈ specialOrderIdeal M K r := Ideal.mul_le_right hz'
    have ha₀ : a z = 0 := hJn ho
    exact e.injective (Subtype.ext ((hf z).trans (ha₀.trans (map_zero j).symm)))

private theorem lift_presentation_smooth
    {X : (smoothBSchemes H).FullSubcategory} (P : Presentation X) : Algebra.Smooth B₀ P.ring := by
  let : Etale P.Y.hom := P.Y.prop
  let : Smooth X.obj.hom := X.property
  let a : CommRingCat.of B₀ ⟶ P.Y.left.unop := (Scheme.Spec.preimage (P.Y.hom ≫ X.obj.hom)).unop
  have ha : Spec.map a = P.Y.hom ≫ X.obj.hom :=
    Functor.map_preimage Scheme.Spec (P.Y.hom ≫ X.obj.hom)
  have h : Smooth (Spec.map a) := ha.symm ▸ (inferInstance : Smooth (P.Y.hom ≫ X.obj.hom))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h

private theorem lift_map_divided_relation {ι R : Type} [CommRing R] [Algebra B₀ R]
    {K : Ideal (MvPolynomial ι S₀)} (f : adamsEnvelope M K →+* R)
    (hconst : ∀ s : S₀, f (algebraMap S₀ (adamsEnvelope M K) s) =
      algebraMap B₀ R s.constantCoeff)
    {n : ℕ} {z : MvPolynomial ι S₀} {w w' : adamsEnvelope M K}
    (hz : f (algebraMap (MvPolynomial ι S₀) (adamsEnvelope M K) z) = 0)
    (hw : algebraMap S₀ _ (PowerSeries.C (scalarFactorial M n)) * w =
      algebraMap (MvPolynomial ι S₀) _ z ^ n + algebraMap S₀ _ PowerSeries.X * w') :
    algebraMap B₀ R (scalarFactorial M n) * f w = (0 : R) ^ n := by
  have hfEq := (map_mul f _ _).symm.trans
    ((congrArg (fun x : adamsEnvelope M K ↦ f x) hw).trans (map_add f _ _))
  have hleft := (hconst (PowerSeries.C (scalarFactorial M n))).trans
    (congrArg (algebraMap B₀ R) (PowerSeries.constantCoeff_C _))
  have hright := (hconst PowerSeries.X).trans
    ((congrArg (algebraMap B₀ R) PowerSeries.constantCoeff_X).trans (map_zero _))
  have hsum := (congrArg₂ (· + ·) ((map_pow f _ _).trans (congrArg (· ^ n) hz))
    ((map_mul f _ _).trans (congrArg (· * f w') hright))).trans
      ((congrArg ((0 : R) ^ n + ·) (zero_mul _)).trans (add_zero _))
  exact (congrArg (· * f w) hleft.symm).trans (hfEq.trans hsum)

private theorem lift_chart_scalar (T : RamifiedCrisObj M X.obj) (P : Presentation X)
    (y : T.U.left ⟶ Scheme.Spec.obj P.Y.left) (hy : y ≫ P.Y.hom = T.U.hom) (b : B₀) :
    y.appTop.hom ((Scheme.ΓSpecIso P.Y.left.unop).inv.hom (algebraMap B₀ P.ring b)) =
      T.i.appTop.hom (overSpecBAlgMap (T := T.T) ⊤ b) := by
  let a : CommRingCat.of B₀ ⟶ P.Y.left.unop := (Scheme.Spec.preimage (P.Y.hom ≫ X.obj.hom)).unop
  have e : a ≫ (Scheme.ΓSpecIso _).inv ≫ y.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of B₀)).inv ≫ T.T.hom.appTop ≫ T.i.appTop := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      ← Scheme.Hom.comp_appTop]
    have ha : Spec.map a = P.Y.hom ≫ X.obj.hom :=
      Functor.map_preimage Scheme.Spec (P.Y.hom ≫ X.obj.hom)
    have hy' : y ≫ Spec.map a = T.i ≫ T.T.hom :=
      (congrArg (y ≫ ·) ha).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ X.obj.hom) hy).trans T.overBase.symm))
    exact congrArg ((Scheme.ΓSpecIso (CommRingCat.of B₀)).inv ≫ ·)
      ((congrArg Scheme.Hom.appTop hy').trans (Scheme.Hom.comp_appTop T.i T.T.hom))
  have htop : T.T.hom.appLE ⊤ ⊤ le_rfl = T.T.hom.appTop :=
    Scheme.Hom.appLE_eq_app T.T.hom
  exact (congrArg (fun k ↦ k.hom b) e).trans
    (congrArg (fun k ↦ T.i.appTop.hom (k.hom ((Scheme.ΓSpecIso
      (CommRingCat.of B₀)).inv.hom b))) htop.symm)

private theorem lift_smooth_sections {R A C : Type} [CommRing R] [CommRing A] [CommRing C]
    [Algebra B₀ R] [Algebra B₀ A] [Algebra.Smooth B₀ R]
    (q : A →+* C) (hq : Function.Surjective q) (hn : Ideal.IsLocallyNilpotent (RingHom.ker q))
    (v : R →+* C) (hv : ∀ b, v (algebraMap B₀ R b) = q (algebraMap B₀ A b)) :
    ∃ s : R →ₐ[B₀] A, ∀ x, q (s x) = v x := by
  let : Algebra B₀ C := (q.comp (algebraMap B₀ A)).toAlgebra
  let q' : A →ₐ[B₀] C := { q with commutes' := fun _ ↦ rfl }
  let v' : R →ₐ[B₀] C := { v with commutes' := hv }
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := q') hq
  obtain ⟨s, hs⟩ := main_theorem07K4 B₀ R A (RingHom.ker q) hn (e.symm.toAlgHom.comp v')
  refine ⟨s, fun x ↦ ?_⟩
  exact (Ideal.quotientKerAlgEquivOfSurjective_mk (f := q') hq (s x)).symm.trans
    ((congrArg e (DFunLike.congr_fun hs x)).trans (e.apply_symm_apply _))

-- Lift the whole smooth algebra. All the relations then vanish before scalar extension.
private theorem lift_coordinates (T : RamifiedCrisObj M X.obj) [IsAffine T.T.left]
    (r : ℕ+) (hr : letI : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
      (T.dpow ⊤).factorialFiltration r.val = ⊥)
    (P : Presentation X) (y : T.U.left ⟶ Scheme.Spec.obj P.Y.left)
    (hy : y ≫ P.Y.hom = T.U.hom) :
    letI : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
    ∃ s : P.ring →ₐ[B₀] Γ(T.T.left, ⊤),
      ∀ x, T.i.appTop.hom (s x) = y.appTop.hom ((Scheme.ΓSpecIso P.Y.left.unop).inv.hom x) := by
  let := T.isClosed
  let : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  let := lift_presentation_smooth P
  exact lift_smooth_sections (H := H) (R := P.ring) T.i.appTop.hom (T.i.app_surjective ⊤ (isAffineOpen_top _))
    (fun x hx ↦ ((T.dpow ⊤).isNil_of_factorialFiltration_eq_bot r.val hr x hx).2)
    (y.appTop.hom.comp (Scheme.ΓSpecIso P.Y.left.unop).inv.hom) (lift_chart_scalar M T P y hy)

private theorem lift_divided_zero {R A : Type} [CommRing R] [CommRing A]
    [Algebra B₀ R] [Algebra B₀ A] [Module.Flat B₀ R] {I : Ideal A}
    (γ : RamifiedDividedPowers M I) (s : R →ₐ[B₀] A) (n : ℕ) (w : R)
    (hw : algebraMap B₀ R (scalarFactorial M n) * w = (0 : R) ^ n) :
    s w = γ.dpow n 0 := by
  have hz : (0 : A) ∈ I := Ideal.zero_mem _
  cases n with
  | zero =>
    rw [scalarFactorial_zero, map_one, one_mul, pow_zero] at hw
    rw [hw, map_one, γ.dpow_zero hz]
  | succ n =>
    rw [zero_pow (Nat.succ_ne_zero n)] at hw
    have hw₀ : w = 0 := (smul_eq_zero_iff_right (scalarFactorial_ne_zero M (n + 1))).mp
      ((Algebra.smul_def _ _).trans hw)
    have h := γ.dpow_mul (n := n + 1) (a := 0) hz
    rw [hw₀, map_zero]
    simpa only [zero_mul, zero_pow (Nat.succ_ne_zero n)] using h.symm

private theorem lift_from_sections (T : RamifiedCrisObj M X.obj) (P : Presentation X)
    (y : T.U.left ⟶ Scheme.Spec.obj P.Y.left) (hy : y ≫ P.Y.hom = T.U.hom)
    (r : ℕ+) (a : ℕ) :
    letI : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
    ∀ s : P.ring →ₐ[B₀] Γ(T.T.left, ⊤),
      (∀ x, T.i.appTop.hom (s x) = y.appTop.hom ((Scheme.ΓSpecIso P.Y.left.unop).inv.hom x)) →
        Nonempty (ThickeningLift M T P r a) := by
  let : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  intro s hs
  let u : Fin (a + 1) × P.U → P.ring := fun p ↦ P.coord p.2
  have hu : Function.Surjective (presentationMap H u) :=
    lift_vertex_presentation_surjective P a
  have hsm := lift_presentation_smooth P
  obtain ⟨f, hf, hker⟩ := lift_integral_augmentation M u hsm hu r
  let K := vertexIdeal (H := H) P.coord a
  let E := adamsEnvelope M K
  let φ : E →+* ringAt M (P.index r) a := P.toRing M a r
  have hk : RingHom.ker φ ≤ RingHom.ker f := (P.toRing_surjective_ker M a r).2.le.trans hker
  let q := φ.liftOfSurjective (P.toRing_surjective_ker M a r).1 ⟨f, hk⟩
  have hq (z : E) : q (φ z) = f z := φ.liftOfSurjective_comp_apply _ _ z
  have hfpoly (p : MvPolynomial (Fin (a + 1) × P.U) S₀) :
      f (algebraMap (MvPolynomial (Fin (a + 1) × P.U) S₀) E p) = presentationMap H u p :=
    DFunLike.congr_fun hf p
  have hconst (b : S₀) : f (algebraMap S₀ E b) = algebraMap B₀ P.ring b.constantCoeff :=
    (hfpoly (MvPolynomial.C b)).trans (MvPolynomial.eval₂Hom_C _ _ _)
  have hφ (b : S₀) : φ (algebraMap S₀ E b) = algebraMap S₀ (ringAt M (P.index r) a) b := by
    rw [show φ _ = P.toRing M a r (algebraMap S₀ E b) from rfl, P.toRing_def]
    exact (deformationChartRingEquiv M ((P.index r).chart ⦋a⦌)).commutes b
  refine ⟨⟨y, hy, s.toRingHom.comp q, ?_, ?_, ?_⟩⟩
  · intro b
    exact (congrArg (s.toRingHom.comp q) (hφ b).symm).trans
      ((congrArg s ((hq _).trans (hconst b))).trans (s.commutes _))
  · intro j x
    let z := MvPolynomial.X (R := S₀) (j, x)
    have hv : presentationMap H u z = P.coord x := MvPolynomial.eval₂Hom_X' _ _ _
    exact (congrArg (fun b ↦ T.i.appTop.hom (s b))
      ((hq _).trans ((hfpoly z).trans hv))).trans (hs _)
  · intro n z hz w w' hw
    have hz' : presentationMap H u z = 0 := hz
    have hw' := lift_map_divided_relation M f hconst ((hfpoly z).trans hz') hw
    let : Module.Flat B₀ P.ring := Algebra.Smooth.flat B₀ P.ring
    have hzero := (congrArg s ((hq _).trans ((hfpoly z).trans hz'))).trans (map_zero s)
    exact (congrArg s (hq w)).trans ((lift_divided_zero M (T.dpow ⊤) s n (f w) hw').trans
      (congrArg ((T.dpow ⊤).dpow n) hzero.symm))

end ThickeningHelpers

/-- Paper: Complete Theorem III.4.3.5.1, p. 334, in the proof. On a thickening the generators lift
locally, and for a suitable `r` the factorial bound holds. The lifts then give a map from the
divided envelope modulo its filtration.

The factorial bound `c_r I^{⟨r⟩} = 0` on `T'` is asserted at the same order `r` at which the lifts
are given: the local bound of the thickening can otherwise hold only at a different order. -/
theorem exists_thickeningLift (T : RamifiedCrisObj M X.obj) (t : T.T.left) :
    ∃ (T' : RamifiedCrisObj M X.obj) (f : T' ⟶ T) (P : Presentation X) (r : ℕ+),
      IsRamifiedCrisEtaleArrow M f ∧ t ∈ Set.range f.t.left.base ∧ IsAffine T'.T.left ∧
        (letI : Algebra (𝓞 H) Γ(T'.T.left, ⊤) := (overSpecBAlgMap (T := T'.T) ⊤).toAlgebra
         (T'.dpow ⊤).factorialFiltration r.val = ⊥) ∧
        ∀ a, Nonempty (ThickeningLift M T' P r a) := by
  obtain ⟨D, f, r, hf, ht, hD, hr⟩ := lift_affine_bound M T t
  obtain ⟨P, y, hy⟩ := lift_presentation M D
  obtain ⟨s, hs⟩ := lift_coordinates M D r hr P y hy
  exact ⟨D, f, P, r, hf, ht, hD, hr, fun a ↦ lift_from_sections M D P y hy r a s hs⟩

variable {M}

/-- Paper: Complete Theorem III.4.3.5.1, p. 334, in the proof. The description of the functor
`ℳ ↦ ℳ_0`. For every lift of the generators to an affine thickening `T`, the sections of `ℳ_0` on `T`
are the extension of scalars of `N_r` along the map `A_r^0 → Γ(T, 𝒪_T)`. These identifications are
compatible with maps of thickenings, with the change of presentation and order, and with maps of
crystals. Two lifts are compared by the reduction of `T_r` on the double envelope.

Locally on every thickening there are such lifts, so these conditions determine `ℳ_0`. -/
structure ReductionData
    (red : (IsLocallyFreeCrystal M X).FullSubcategory ⥤ FiniteCrisCrystal M X.obj) where
  value (ℳ : (IsLocallyFreeCrystal M X).FullSubcategory) {T : RamifiedCrisObj M X.obj}
    (_ : IsAffine T.T.left) {P : Presentation X} {r : ℕ+} (u : ThickeningLift M T P r 0) :
    VertexTensor u.map Γ(T.T.left, ⊤) (Value ((evaluation M X).obj ℳ.obj) (P.index r)) ≃+
      (red.obj ℳ).sheaf.obj.obj (op T)
  value_smul (ℳ) {T : RamifiedCrisObj M X.obj} (hT : IsAffine T.T.left) {P : Presentation X}
    {r : ℕ+} (u : ThickeningLift M T P r 0) (b : Γ(T.T.left, ⊤))
    (z : VertexTensor u.map Γ(T.T.left, ⊤) (Value ((evaluation M X).obj ℳ.obj) (P.index r))) :
    value ℳ hT u (b • z) = ((red.obj ℳ).modStruct T).smul b (value ℳ hT u z)
  thickening (ℳ) {T T' : RamifiedCrisObj M X.obj} (hT : IsAffine T.T.left)
    (hT' : IsAffine T'.T.left) (f : T' ⟶ T) {P : Presentation X} {r : ℕ+}
    (u : ThickeningLift M T P r 0) (u' : ThickeningLift M T' P r 0)
    (_ : u'.map = f.t.left.appTop.hom.comp u.map)
    (m : Value ((evaluation M X).obj ℳ.obj) (P.index r)) :
    (red.obj ℳ).sheaf.obj.map f.op (value ℳ hT u (VertexTensor.tmul _ 1 m)) =
      value ℳ hT' u' (VertexTensor.tmul _ 1 m)
  presentation (ℳ) {T : RamifiedCrisObj M X.obj} (hT : IsAffine T.T.left) {P Q : Presentation X}
    (α : Presentation.Hom Q P) {r' r : ℕ+} (h : r' ≤ r)
    (u : ThickeningLift M T P r 0) (u' : ThickeningLift M T Q r' 0)
    (_ : u.map = u'.map.comp (ringMap M (α.atLevel h) (𝟙 ⦋0⦌)).toRingHom)
    (m : Value ((evaluation M X).obj ℳ.obj) (P.index r)) :
    value ℳ hT u (VertexTensor.tmul _ 1 m) =
      value ℳ hT u' (VertexTensor.tmul _ 1 (Value.change _ (α.atLevel h) m))
  crystal {ℳ 𝒩 : (IsLocallyFreeCrystal M X).FullSubcategory} (φ : ℳ ⟶ 𝒩)
    {T : RamifiedCrisObj M X.obj} (hT : IsAffine T.T.left) {P : Presentation X} {r : ℕ+}
    (u : ThickeningLift M T P r 0) (m : Value ((evaluation M X).obj ℳ.obj) (P.index r)) :
    (FiniteCrisCrystal.Hom.hom (red.map φ)).hom.app (op T)
        (value ℳ hT u (VertexTensor.tmul _ 1 m)) =
      value 𝒩 hT u (VertexTensor.tmul _ 1
        (Value.map (((IsLocallyFreeCrystal M X).ι ⋙ evaluation M X).map φ) (P.index r) m))
  /-- If `1 ⊗ m` at the second vertex is `∑ b_l ⊗ x_l` at the first on the double chart, the same
  relation holds between the identifications for the two lifts. -/
  transport (ℳ) {T : RamifiedCrisObj M X.obj} (hT : IsAffine T.T.left) {P : Presentation X}
    {r : ℕ+} (u : ThickeningLift M T P r 1) (u₀ u₁ : ThickeningLift M T P r 0)
    (_ : u₀.map = u.map.comp (vertexMap M (P.index r) 1 0).toRingHom)
    (_ : u₁.map = u.map.comp (vertexMap M (P.index r) 1 1).toRingHom)
    (m : Value ((evaluation M X).obj ℳ.obj) (P.index r)) {n : ℕ}
    (b : Fin n → ringAt M (P.index r) 1)
    (x : Fin n → Value ((evaluation M X).obj ℳ.obj) (P.index r)) :
    vertexSection ℳ.obj (P.index r) 1 m =
        ∑ l, (edgeFunction (P.index r) (b l) • vertexSection ℳ.obj (P.index r) 0 (x l) :
          ℳ.obj.obj (op (wholeChart ((P.index r).chart ⦋1⦌)))) →
      value ℳ hT u₁ (VertexTensor.tmul _ 1 m) =
        ∑ l, value ℳ hT u₀ (VertexTensor.tmul _ (u.map (b l)) (x l))

end Reduction

/-! ### Theorem III.4.3.5.1 -/

section Cohomology

attribute [local instance] HasDerivedCategory.standard

section Sections

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (Λ : Type) [CommRing Λ]

/-- Global sections `lim_o ℱ(o)` on a large site. -/
@[expose] def globalSections :
    Sheaf J (ModuleCat.{1} (ULift.{1} Λ)) ⥤ ModuleCat.{1} (ULift.{1} Λ) :=
  sheafToPresheaf J _ ⋙ lim

instance instPreservesZeroGlobalSections : (globalSections J Λ).PreservesZeroMorphisms where
  map_zero ℱ 𝒢 := by
    apply limit.hom_ext
    intro o
    refine (limMap_π ((sheafToPresheaf J (ModuleCat.{1} (ULift.{1} Λ))).map (0 : ℱ ⟶ 𝒢)) o).trans ?_
    exact Limits.comp_zero.trans Limits.zero_comp.symm

variable {J Λ}

/-- The complex computing `RΓ(𝒮, ℱ)` by a functorial injective resolution. -/
@[expose] def sectionsComplex [HasSheafify J (ModuleCat.{1} (ULift.{1} Λ))]
    (R : Resolutions (Sheaf J (ModuleCat.{1} (ULift.{1} Λ)))) :
    Sheaf J (ModuleCat.{1} (ULift.{1} Λ)) ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} Λ)) ℤ :=
  R.I ⋙ (globalSections J Λ).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _

end Sections

section FkGResolutionHelpers

private theorem fkG_resolution_compare {A B : Type*} [Category* A] [Abelian A] [Category* B]
    [Abelian B] [HasDerivedCategory B] (G : A ⥤ B) [G.Additive] {Z : A}
    (I J : InjectiveResolution Z) :
    Nonempty (DerivedCategory.Q.obj (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I.cocomplex).extend ComplexShape.embeddingUpNat) ≅
      DerivedCategory.Q.obj (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        J.cocomplex).extend ComplexShape.embeddingUpNat)) := by
  let e := G.mapHomotopyEquiv (InjectiveResolution.homotopyEquiv I J)
  have h₁ : QuasiIso e.hom := inferInstance
  have h₂ : QuasiIso (HomologicalComplex.extendMap e.hom ComplexShape.embeddingUpNat) := by
    rw [HomologicalComplex.quasiIso_extendMap_iff]
    exact h₁
  exact ⟨asIso (DerivedCategory.Q.map
    (HomologicalComplex.extendMap e.hom ComplexShape.embeddingUpNat))⟩

private theorem fkG_globalSections_additive {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) (Λ : Type) [CommRing Λ] : (globalSections J Λ).Additive where
  map_add {ℱ 𝒢 φ ψ} := by
    apply limit.hom_ext
    intro o
    refine Eq.trans ?_ (Preadditive.add_comp _ _ _ ((globalSections J Λ).map φ)
      ((globalSections J Λ).map ψ) (limit.π _ o)).symm
    refine (limMap_π ((sheafToPresheaf J (ModuleCat.{1} (ULift.{1} Λ))).map (φ + ψ)) o).trans ?_
    have h₁ := limMap_π ((sheafToPresheaf J (ModuleCat.{1} (ULift.{1} Λ))).map φ) o
    have h₂ := limMap_π ((sheafToPresheaf J (ModuleCat.{1} (ULift.{1} Λ))).map ψ) o
    exact (Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·) h₁ h₂).symm

end FkGResolutionHelpers

variable (X : (smoothBSchemes H).FullSubcategory)

/-- Sheaves on `𝒮_G(X)` have functorial injective resolutions. -/
theorem exists_deformationSiteResolutions :
    Nonempty (Resolutions
      (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)))) :=
  exists_deformationResolutions M X

/-- The functorial complex computes the derived global sections of `deformationSiteSheafComplex`. -/
theorem sectionsComplex_deformationSite
    (R : Resolutions (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))))
    (ℱ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    Nonempty (DerivedCategory.Q.obj ((sectionsComplex R).obj ℱ) ≅
      DerivedCategory.Q.obj (deformationSiteSheafComplex M X ℱ)) := by
  obtain ⟨I, ι, hι, hI, ⟨e⟩⟩ := deformationSiteSheafComplex_spec M X ℱ
  have hA := fkG_globalSections_additive (deformationSiteTopology M X) S
  let I₁ : InjectiveResolution ℱ :=
    { cocomplex := R.I.obj ℱ, ι := R.ι.app ℱ, quasiIso := R.qi ℱ, injective := R.inj ℱ }
  let I₂ : InjectiveResolution ℱ := { cocomplex := I, ι := ι, quasiIso := hι, injective := hI }
  obtain ⟨e'⟩ := fkG_resolution_compare (globalSections (deformationSiteTopology M X) S) I₁ I₂
  exact ⟨e' ≪≫ DerivedCategory.Q.mapIso e.symm⟩


/-- The functorial complex computes `ramifiedCrisSheafCohomology`. -/
theorem sectionsComplex_ramifiedCris
    (R : Resolutions (Sheaf (ramifiedCrisTopology M X.obj) (ModuleCat.{1} (ULift.{1} (𝓞 H)))))
    (ℱ : Sheaf (ramifiedCrisTopology M X.obj) (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :
    Nonempty (DerivedCategory.Q.obj ((sectionsComplex R).obj ℱ) ≅
      ramifiedCrisSheafCohomology M X.obj ℱ) := by
  let h := exists_ramifiedCris_injectiveResolution M X.obj ℱ
  let I₁ : InjectiveResolution ℱ :=
    { cocomplex := R.I.obj ℱ, ι := R.ι.app ℱ, quasiIso := R.qi ℱ, injective := R.inj ℱ }
  let I₂ : InjectiveResolution ℱ :=
    { cocomplex := h.choose, ι := h.choose_spec.choose,
      quasiIso := h.choose_spec.choose_spec.1, injective := h.choose_spec.choose_spec.2 }
  let G := globalSections (ramifiedCrisTopology M X.obj) (𝓞 H)
  have : G.Additive := fkG_globalSections_additive _ _
  let : (sheafToPresheaf (ramifiedCrisTopology M X.obj)
      (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙ lim).PreservesZeroMorphisms :=
    inferInstanceAs G.PreservesZeroMorphisms
  rw [ramifiedCrisSheafCohomology_eq]
  exact fkG_resolution_compare G I₁ I₂

/-- Derived reduction `K ↦ K ⊗ᴸ_S B` at `h = 0`, in the universe of the large sites. -/
@[expose] def derivedReduction (H : Type) [Field H] [NumberField H] :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H)))) ⥤
      DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))) :=
  (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{1, 1, 1}
    (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))).functor

section ChartComparison

open ChartLimit

-- Using all sections on each whole chart incorporates transport on the first face:
-- at the second vertex the identification with the first is the crystal pullback.
private def chartCoefficients : (IsLocallyFreeCrystal M X).FullSubcategory ⥤
    ((DeformationChart X)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} S)) :=
  crystalSheaf M X ⋙ chartRestriction M X (ULift.{1} S)

private theorem chartCoefficients_onto (A : (IsLocallyFreeCrystal M X).FullSubcategory)
    (i : Index X) (n : ℕ) :
    Function.Surjective (((chartCoefficients M X).obj A).map ((step X n).app i)) := by
  let f := wholeChartHom (M := M) ((step X n).app i).unop
  intro y
  obtain ⟨z, rfl⟩ := (crystalSheafEquiv M X A
    (wholeChart ((i.P.index n.succPNat).chart i.a))).surjective y
  obtain ⟨x, hx⟩ := step_onto M A i n z
  exact ⟨crystalSheafEquiv M X A _ x, (crystalSheafEquiv_map M X A f x).symm.trans
    (congrArg (crystalSheafEquiv M X A _) hx)⟩

private theorem chartCoefficients_torsion (A : (IsLocallyFreeCrystal M X).FullSubcategory)
    (i : Index X) (n : ℕ)
    (z : ((chartCoefficients M X).obj A).obj ((level X (n + 1)).obj i))
    (hz : (ULift.up (PowerSeries.X : S) : ULift.{1} S) • z = 0) :
    ((chartCoefficients M X).obj A).map ((step X n).app i) z = 0 := by
  let f := wholeChartHom (M := M) ((step X n).app i).unop
  let o := wholeChart (M := M) ((i.P.index (n.succPNat + 1)).chart i.a)
  obtain ⟨x, rfl⟩ := (crystalSheafEquiv M X A o).surjective z
  refine (crystalSheafEquiv_map M X A f x).symm.trans ?_
  let b : (siteRings M X).obj (op o) := deformationObjAlgMap M o PowerSeries.X
  have hx : b • x = 0 :=
    (crystalSheafEquiv M X A o).injective ((crystalSheafEquiv_smul M X A o PowerSeries.X x).trans
      (hz.trans (map_zero _).symm))
  have he := step_torsion M A i n (lift_presentation_smooth i.P)
    (lift_vertex_presentation_surjective i.P i.a.len) x hx
  exact (congrArg (crystalSheafEquiv M X A _) he).trans (map_zero _)

private theorem chartCoefficients_reduction :
    let q := uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H))
    Nonempty (model (level X) (step X) (chartCoefficients M X) ⋙ derivedReduction H ≅
      model (level X) (step X) (reduced q (chartCoefficients M X))) := by
  intro q
  let h := (ULift.up (PowerSeries.X : S) : ULift.{1} S)
  have hs : Function.Surjective q :=
    fun b ↦ ⟨ULift.up (PowerSeries.C b.down), congrArg ULift.up (PowerSeries.constantCoeff_C _)⟩
  have hk : RingHom.ker q = Ideal.span {h} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := PowerSeries.X_dvd_iff.mpr
        (show x.down.constantCoeff = 0 from congrArg ULift.down hx)
      exact ⟨ULift.up y, congrArg ULift.up hy⟩
    · rintro ⟨y, rfl⟩
      rw [map_mul, show q h = 0 from congrArg ULift.up PowerSeries.constantCoeff_X, zero_mul]
  have hr : IsRegular h :=
    IsRegular.of_ne_zero (fun e ↦ PowerSeries.X_ne_zero (congrArg ULift.down e))
  exact derived_iso q h (level X) (step X) (chartCoefficients M X) hs hk hr
    (chartCoefficients_onto M X) (chartCoefficients_torsion M X)

section ReductionConstruction

open Points
open Points.Lifts
open Pullback

variable {M X}

variable {T U : RamifiedCrisObj M X.obj} {P : Presentation X} {r : ℕ+} {a : ℕ}
local notation "B₀" => 𝓞 H
local notation "S₀" => PowerSeries (𝓞 H)
local notation "Poly" => MvPolynomial (Fin (a + 1) × P.U) S₀

-- Taking n = 1 detects membership in the divided power ideal, even with torsion.
private theorem lift_mem (u : ThickeningLift M T P r a) (z : Poly)
    (hz : z ∈ vertexIdeal (H := H) P.coord a) :
    u.map (P.toRing M a r (algebraMap Poly _ z)) ∈ RingHom.ker T.i.appTop.hom := by
  let : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  have he := u.divided 1 z hz (algebraMap Poly _ z) 0 (by
    rw [scalarFactorial_one, map_one, map_one, one_mul, pow_one, mul_zero, add_zero])
  by_contra hn
  exact hn ((he.trans ((T.dpow ⊤).dpow_null hn)).symm ▸ Ideal.zero_mem _)

private theorem pull_dpow (f : U ⟶ T) (n : ℕ) (z : Γ(T.T.left, ⊤))
    (hz : z ∈ RingHom.ker T.i.appTop.hom) :
    letI : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
    letI : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
    f.t.left.appTop.hom ((T.dpow ⊤).dpow n z) =
      (U.dpow ⊤).dpow n (f.t.left.appTop.hom z) := by
  let : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  let : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
  have he (x : Γ(T.T.left, ⊤)) : overSpecBAlgHom f.t ⊤ x = f.t.left.appTop.hom x :=
    DFunLike.congr_fun (overSpecBAlgHom_toRingHom f.t ⊤) x
  exact (he _).symm.trans (((f.dp_compat ⊤).2 n z hz).trans (congrArg ((U.dpow ⊤).dpow n) (he _)))

private theorem pull_lift (f : U ⟶ T) (u : ThickeningLift M T P r a) :
    ∃ v : ThickeningLift M U P r a, v.map = f.t.left.appTop.hom.comp u.map := by
  let : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  let : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
  let : Algebra B₀ Γ(U.T.left, f.t.left ⁻¹ᵁ ⊤) := (overSpecBAlgMap (T := U.T) (f.t.left ⁻¹ᵁ ⊤)).toAlgebra
  refine ⟨⟨f.u.left ≫ u.y, by rw [Category.assoc, u.over]; exact f.u.w,
    f.t.left.appTop.hom.comp u.map, ?_, ?_, ?_⟩, rfl⟩
  · intro b
    rw [RingHom.comp_apply, u.base]
    exact (DFunLike.congr_fun (overSpecBAlgHom_toRingHom f.t ⊤) _).symm.trans
      ((overSpecBAlgHom f.t ⊤).commutes b.constantCoeff)
  · intro j x
    have h : f.t.left.appTop ≫ U.i.appTop = T.i.appTop ≫ f.u.left.appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, f.comm]
    rw [Scheme.Hom.comp_appTop, RingHom.comp_apply]
    exact (ConcreteCategory.congr_hom h _).trans
      (congrArg f.u.left.appTop.hom (u.coord j x))
  · intro n z hz w w' hw
    rw [RingHom.comp_apply, u.divided n z hz w w' hw, RingHom.comp_apply]
    exact pull_dpow f n _ (lift_mem u z hz)

private def liftSystem (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory) :
    Lifts M X.obj (chartRings M X) where
  ok T i p := ∃ u : ThickeningLift M T ⟨i.unop.Y, i.unop.U, i.unop.gen⟩ i.unop.r i.unop.a.len,
    u.map = p
  stable f := by
    rintro i p ⟨u, rfl⟩
    exact pull_lift f u

private theorem lift_ok (u : ThickeningLift M T P r a) :
    (liftSystem M X).ok T (op ((P.index r).chart ⦋a⦌)) u.map := ⟨u, rfl⟩

private theorem affine_lift (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory)
    (T : RamifiedCrisObj M X.obj) (hT : IsAffine T.T.left) :
    ∃ i p, (liftSystem M X).ok T i p := by
  have := T.isClosed
  have hn : Ideal.IsLocallyNilpotent (RingHom.ker T.i.appTop.hom) := by
    have he : T.T.left.zeroLocus (RingHom.ker T.i.appTop.hom : Set Γ(T.T.left, ⊤)) = Set.univ := by
      refine Set.eq_univ_of_forall fun t ↦ ?_
      have ht : t ∈ T.i.ker.support := by
        change t ∈ (T.i.ker.support : Set T.T.left)
        rw [T.i.support_ker, Set.range_eq_univ.mpr (Points.thickening_surjective T),
          closure_univ]
        exact Set.mem_univ _
      have hv := (Scheme.IdealSheafData.mem_support_iff_of_mem
        (U := ⟨⊤, isAffineOpen_top _⟩) (show t ∈ (⊤ : T.T.left.Opens) from trivial)).mp ht
      rw [Scheme.Hom.ker_apply] at hv
      exact hv
    exact fun _ hx ↦ mem_nilradical.mp
      ((Scheme.zeroLocus_eq_univ_iff_subset_nilradical _).mp he hx)
  obtain ⟨P, y, hy⟩ := lift_presentation M T
  let : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  have := lift_presentation_smooth P
  obtain ⟨s, hs⟩ := lift_smooth_sections (H := H) (R := P.ring) T.i.appTop.hom
    (T.i.app_surjective ⊤ (isAffineOpen_top _)) hn
    (y.appTop.hom.comp (Scheme.ΓSpecIso P.Y.left.unop).inv.hom) (lift_chart_scalar M T P y hy)
  obtain ⟨u⟩ := lift_from_sections M T P y hy 1 0 s hs
  exact ⟨_, _, lift_ok u⟩

private theorem lift_lists (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory)
    (T : RamifiedCrisObj M X.obj) (hT : IsAffine T.T.left) :
    Universal.AllLists (liftSystem M X) T := by
  intro i hr y hy v hv
  let : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  obtain ⟨s, hs⟩ := lift_coordinates M T i.unop.r hr (pres i) y hy
  obtain ⟨p, hp, hd, hcoord⟩ := Points.realize i (lift_presentation_smooth (pres i))
    (lift_vertex_presentation_surjective (pres i) i.unop.a.len) v hr s
    (fun k b ↦ (hv k b).trans (hs _).symm)
  refine ⟨p, ⟨⟨y, hy, p, hp, ?_, hd⟩, rfl⟩, hcoord⟩
  exact fun k b ↦ (congrArg T.i.appTop.hom (hcoord k b)).trans (hv k b)

private theorem lift_detect (x y : (liftSystem M X).Point T) (a : x.i ⟶ y.i)
    (h : ∀ k b, coords x k b = coords y (a.unop.θ.toOrderHom k) ((subst a).onVariables b)) :
    ∀ z, x.p z = y.p (((chartRings M X).map a).hom z) := by
  obtain ⟨i, p, u, rfl⟩ := x
  obtain ⟨j, q, v, rfl⟩ := y
  refine DFunLike.congr_fun (coordinate_ext i (lift_presentation_smooth (pres i))
    (lift_vertex_presentation_surjective (pres i) i.unop.a.len) u.map
    (v.map.comp ((chartRings M X).map a).hom) u.divided (DividedAt.comp a _ v.divided)
    u.base ?_ ?_)
  · exact fun s ↦ (congrArg v.map ((deformationChartRingHom M a.unop).commutes s)).trans (v.base s)
  · exact fun k b ↦ (h k b).trans (congrArg v.map (variableAt_map a k b).symm)

private theorem lift_raise (u : ThickeningLift M T P r a) {s : ℕ+} (h : r ≤ s) :
    ∃ w : ThickeningLift M T P s a,
      w.map = u.map.comp (ringMap M (P.idHom.atLevel h) (𝟙 ⦋a⦌)).toRingHom := by
  let l := ringMap M (P.idHom.atLevel h) (𝟙 ⦋a⦌)
  let : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  refine ⟨⟨u.y, u.over, u.map.comp l.toRingHom, ?_, ?_, ?_⟩, rfl⟩
  · intro b
    exact (congrArg u.map (l.commutes b)).trans (u.base b)
  · intro k b
    exact (congrArg (fun t ↦ T.i.appTop.hom (u.map t))
      (P.toRing_compatible M a _ h)).trans (u.coord k b)
  · intro n z hz w w' hw
    exact (congrArg u.map (P.toRing_compatible M a w h)).trans
      ((u.divided n z hz w w' hw).trans (congrArg ((T.dpow ⊤).dpow n)
        (congrArg u.map (P.toRing_compatible M a _ h)).symm))

private theorem lifts_contractible (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory) :
    Lifts.Point.LocallyContractible (liftSystem M X) := by
  intro T s hs
  apply (GrothendieckTopology.mem_sInf _ s).mpr
  intro J hJ
  apply hJ
  intro t
  obtain ⟨U, f, r, hf, ht, hU, hr⟩ := lift_affine_bound M T t
  obtain ⟨Q, e, he⟩ := affine_presentation (X := X) U
  refine ⟨U, f, hs f (Universal.contractible Q e (lift_lists M X U hU) he hU r hr lift_detect ?_ ?_), hf, ht⟩
  · rintro ⟨i, p, u, rfl⟩
    exact ⟨u.y, u.over, u.coord⟩
  · rintro ⟨i, p, u, rfl⟩ s h
    exact lift_raise u h

/-- Paper: Complete III.4.3.5.1, p. 334. A tensor at any chosen lift extends
uniquely to compatible tensors after every restriction and change of chart. -/
private theorem affine_evaluation (A : (IsLocallyFreeCrystal M X).FullSubcategory)
    (T : RamifiedCrisObj M X.obj) (i : (DeformationChart X)ᵒᵖ)
    (p : (chartRings M X).obj i →+* Γ(T.T.left, ⊤))
    (hp : (liftSystem M X).ok T i p) :
    let D := liftSystem M X
    let N := wholeRestriction.obj A.obj
    Function.Bijective (fun z : D.sections N T ↦ D.get N z (𝟙 T) hp) :=
  Lifts.Point.evaluation_bijective (wholeRestriction.obj A.obj)
    (fun _ _ a ↦ wholeRestriction_cartesian A.obj A.property.1 a)
    (lifts_contractible M X) (chart_finite A) ⟨i, p, hp⟩

private theorem ready (A : (IsLocallyFreeCrystal M X).FullSubcategory) :
    (liftSystem M X).Ready (wholeRestriction.obj A.obj) :=
  ⟨chart_finite A, affine_lift M X, fun T _ ↦ affine_evaluation A T⟩

private theorem dep_eq {α β : Type*} {r : α → Prop} (f : ∀ a, r a → β)
    {a b : α} (ha : r a) (hb : r b) (h : a = b) : f a ha = f b hb := by
  subst b
  rfl

private def specialize (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory) :
    (IsLocallyFreeCrystal M X).FullSubcategory ⥤ FiniteCrisCrystal M X.obj where
  obj A := ⟨Lifts.crystal (ready A), Lifts.finite_projective (ready A)⟩
  map {A B} φ :=
    ⟨Lifts.map (ready A) (ready B) (wholeRestriction.map φ.hom),
      Lifts.map_linear (ready A) (ready B) (wholeRestriction.map φ.hom)⟩
  map_id A := FiniteCrisCrystal.Hom.ext (Lifts.map_id (ready A))
  map_comp {A B C} φ ψ := FiniteCrisCrystal.Hom.ext
    (Lifts.map_comp (ready A) (ready B) (ready C) (wholeRestriction.map φ.hom)
      (wholeRestriction.map ψ.hom))

private def specValue (A : (IsLocallyFreeCrystal M X).FullSubcategory) (hT : IsAffine T.T.left)
    (u : ThickeningLift M T P r 0) :
    VertexTensor u.map Γ(T.T.left, ⊤) (Value ((evaluation M X).obj A.obj) (P.index r)) ≃+
      ((specialize M X).obj A).sheaf.obj.obj (op T) :=
  (retag u.map (rawVertex A (P.index r))).toAddEquiv.trans
    (Lifts.value (ready A) hT (lift_ok u))

private theorem specValue_tmul (A : (IsLocallyFreeCrystal M X).FullSubcategory)
    (hT : IsAffine T.T.left) (u : ThickeningLift M T P r 0) (b : Γ(T.T.left, ⊤))
    (m : Value ((evaluation M X).obj A.obj) (P.index r)) :
    specValue A hT u (VertexTensor.tmul _ b m) =
      Lifts.value (ready A) hT (lift_ok u) (VertexTensor.tmul (N := ↑(secAt (wholeRestriction.obj A.obj) (P.index r) 0))
          u.map b (rawVertex A (P.index r) m)) :=
  congrArg (Lifts.value (ready A) hT (lift_ok u))
    (retag_tmul u.map (rawVertex A (P.index r)) b m)

private theorem spec_change (A : (IsLocallyFreeCrystal M X).FullSubcategory)
    (hT : IsAffine T.T.left) {i j : (DeformationChart X)ᵒᵖ} (a : i ⟶ j)
    {p : (chartRings M X).obj i →+* Γ(T.T.left, ⊤)} {q : (chartRings M X).obj j →+* Γ(T.T.left, ⊤)}
    (hp : (liftSystem M X).ok T i p) (hq : (liftSystem M X).ok T j q)
    (h : ∀ x, p x = q (((chartRings M X).map a).hom x)) (b : Γ(T.T.left, ⊤))
    (m : (wholeRestriction.obj A.obj).obj i) :
    Lifts.value (ready A) hT hp (VertexTensor.tmul p b m) =
      Lifts.value (ready A) hT hq (VertexTensor.tmul (N := ↑((wholeRestriction.obj A.obj).obj j))
        q b ((wholeRestriction.obj A.obj).map a m)) :=
  (Lifts.value_change (ready A) hT a hp hq h _).trans
    (congrArg _ (Lifts.change_tmul _ a h b m))

private theorem spec_edge (A : (IsLocallyFreeCrystal M X).FullSubcategory) (hT : IsAffine T.T.left)
    (u : ThickeningLift M T P r 1) (v : ThickeningLift M T P r 0) (k : Fin 2)
    (h : v.map = u.map.comp (vertexMap M (P.index r) 1 k).toRingHom) (b : Γ(T.T.left, ⊤))
    (m : Value ((evaluation M X).obj A.obj) (P.index r)) :
    specValue A hT v (VertexTensor.tmul _ b m) =
      Lifts.value (ready A) hT (lift_ok u)
        (VertexTensor.tmul (N := ↑(secAt (wholeRestriction.obj A.obj) (P.index r) 1))
          u.map b (vertexSection A.obj (P.index r) k m)) := by
  rw [specValue_tmul]
  refine (spec_change A hT
    (ConnIndex.chartHom (𝟙 (P.index r)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)).op
    (lift_ok v) (lift_ok u) (DFunLike.congr_fun h) b (rawVertex A (P.index r) m)).trans ?_
  rw [vertexSection_apply]
  rfl

private theorem spec_transport (A : (IsLocallyFreeCrystal M X).FullSubcategory)
    (hT : IsAffine T.T.left) (u : ThickeningLift M T P r 1) (u₀ u₁ : ThickeningLift M T P r 0)
    (h₀ : u₀.map = u.map.comp (vertexMap M (P.index r) 1 0).toRingHom)
    (h₁ : u₁.map = u.map.comp (vertexMap M (P.index r) 1 1).toRingHom)
    (m : Value ((evaluation M X).obj A.obj) (P.index r)) {n : ℕ} (b : Fin n → ringAt M (P.index r) 1)
    (x : Fin n → Value ((evaluation M X).obj A.obj) (P.index r))
    (h : vertexSection A.obj (P.index r) 1 m =
        ∑ l, (edgeFunction (P.index r) (b l) • vertexSection A.obj (P.index r) 0 (x l) :
          A.obj.obj (op (wholeChart ((P.index r).chart ⦋1⦌))))) :
    specValue A hT u₁ (VertexTensor.tmul _ 1 m) =
      ∑ l, specValue A hT u₀ (VertexTensor.tmul _ (u.map (b l)) (x l)) := by
  let V := secAt (wholeRestriction.obj A.obj) (P.index r) 1
  let t : V →+ VertexTensor u.map Γ(T.T.left, ⊤) V :=
    AddMonoidHom.mk' (VertexTensor.tmul u.map 1) (VertexTensor.tmul_add _ _)
  let e : VertexTensor u.map Γ(T.T.left, ⊤) V ≃+ (Lifts.crystal (ready A)).sheaf.obj.obj (op T) :=
    Lifts.value (ready A) hT (lift_ok u)
  let y : Fin n → V := fun l ↦ vertexSection A.obj (P.index r) 0 (x l)
  have he : t (vertexSection A.obj (P.index r) 1 m) =
      ∑ l, t (b l • y l) :=
    (congrArg t h).trans (map_sum t _ _)
  rw [spec_edge A hT u u₁ 1 h₁]
  refine (congrArg e he).trans ((map_sum e _ _).trans ?_)
  apply Finset.sum_congr rfl
  intro l _
  rw [spec_edge A hT u u₀ 0 h₀]
  apply congrArg e
  exact (VertexTensor.tmul_smul u.map (b l) (1 : Γ(T.T.left, ⊤))
    (y l)).trans
      (congrArg (fun a ↦ VertexTensor.tmul (N := ↑V) u.map a
        (vertexSection A.obj (P.index r) 0 (x l))) (mul_one _))

private def specializationData (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory) :
    ReductionData (specialize M X) where
  value := fun A _ hT _ _ u ↦ specValue A hT u
  value_smul A {T} hT {P r} u b z :=
    (congrArg (Lifts.value (ready A) hT (lift_ok u))
      ((retag u.map (rawVertex A _)).map_smul b z)).trans (Lifts.value_smul _ _ _ _ _)
  thickening A {T U} hT hU f {P r} u v h m := by
    rw [specValue_tmul, specValue_tmul]
    refine (Lifts.value_pull (ready A) hT hU f (lift_ok u) _).trans ?_
    let i := op ((P.index r).chart ⦋0⦌)
    let z := rawVertex A (P.index r) m
    refine (congrArg (Lifts.value (ready A) hU ((liftSystem M X).stable f (lift_ok u)))
      (pull_tmul u.map (res f) 1 z)).trans ?_
    rw [map_one]
    exact dep_eq (r := (liftSystem M X).ok U i) (fun p hp ↦ Lifts.value (ready A) hU hp
      (VertexTensor.tmul (N := ↑((wholeRestriction.obj A.obj).obj i)) p 1 z)) _ _ h.symm
  presentation A {T} hT {P Q} α {s r} h u v he m := by
    rw [specValue_tmul, specValue_tmul]
    refine (spec_change A hT (ConnIndex.chartHom (α.atLevel h) (𝟙 ⦋0⦌)).op
      (lift_ok u) (lift_ok v) (DFunLike.congr_fun he) 1 (rawVertex A _ m)).trans ?_
    exact congrArg (fun t ↦ Lifts.value (ready A) hT (lift_ok v) (VertexTensor.tmul _ 1 t))
      (evaluationEquiv_change A.obj (α.atLevel h) m).symm
  crystal {A B} φ {T} hT {P r} u m := by
    rw [specValue_tmul, specValue_tmul]
    refine (Lifts.value_map (ready A) (ready B) (wholeRestriction.map φ.hom) hT
      (lift_ok u) _).trans ?_
    refine (congrArg (Lifts.value (ready B) hT (lift_ok u))
      (Lifts.act_tmul (i := op ((P.index r).chart ⦋0⦌)) (wholeRestriction.map φ.hom)
        u.map 1 (rawVertex A (P.index r) m))).trans ?_
    exact congrArg (fun t ↦ Lifts.value (ready B) hT (lift_ok u) (VertexTensor.tmul _ 1 t))
      (evaluationEquiv_map φ.hom _ m).symm
  transport := fun A _ hT _ _ u u₀ u₁ h₀ h₁ m _ b x ↦ spec_transport A hT u u₀ u₁ h₀ h₁ m b x

end ReductionConstruction

/-- Paper: Complete Theorem III.4.3.5.1, p. 334, construction of the functor. Descend the
vertex modules by double-envelope transport with its triple-envelope cocycle, with the
identifications for arbitrary lifts on affine thickenings. -/
private theorem exists_reductionData :
    ∃ red : (IsLocallyFreeCrystal M X).FullSubcategory ⥤ FiniteCrisCrystal M X.obj,
      Nonempty (ReductionData red) := by
  exact ⟨specialize M X, ⟨specializationData M X⟩⟩

/-- Paper: Complete (III.4.3.5.2), p. 334. A locally free crystal is acyclic for sections
over one whole affine chart. This is the affine étale acyclicity step, before taking
limits in the order or varying the presentation. -/
private theorem wholeChart_acyclic
    (R : Resolutions (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))))
    (A : (IsLocallyFreeCrystal M X).FullSubcategory) (ch : DeformationChart X) :
    QuasiIso ((((CategoryTheory.evaluation _ _).obj (op (wholeChart ch))).mapHomologicalComplex
      (.up ℕ)).map (((sheafToPresheaf _ _).mapHomologicalComplex _).map
        (R.ι.app ((crystalSheaf M X).obj A)))) :=
  chart_acyclic M ch R A ((crystalSheaf M X).obj A) (Iso.refl _)

private theorem deformation_chart_comparison
    (R : Resolutions (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)))) :
    Nonempty (crystalSheaf M X ⋙ sectionsComplex R ⋙ DerivedCategory.Q ≅
      model (level X) (step X) (chartCoefficients M X)) :=
  chart_comparison M X _ R (crystalSheaf M X) (chartCoefficients_onto M X)
    (wholeChart_acyclic M X R)

section CrystallineDiagram

open Points
open Points.DividedCharts

variable {M X}

local notation "Ch" => (DeformationChart X)ᵒᵖ
local notation "LC" => ObjectProperty.FullSubcategory (IsLocallyFreeCrystal M X)
local notation "B₀" => 𝓞 H

variable {red : (IsLocallyFreeCrystal M X).FullSubcategory ⥤ FiniteCrisCrystal M X.obj}

/-- Paper: Complete Theorem III.4.3.5.1, pp. 334–335, applying III.4.2.3.2.
For one polynomial embedding and one order r, the spectrum of the special
fibre modulo cᵣ Jᵣ is an affine crystalline thickening of the base chart.
The divided operations on the polynomial relations are the images of the
integral divided generators. -/
private theorem affine_quotient (M : IntegralModel c) (i : Ch) :
    Nonempty (AffineQuotient M i) := by
  have hs := lift_presentation_smooth (pres i)
  have hu := lift_vertex_presentation_surjective (pres i) i.unop.a.len
  obtain ⟨f, hf, hk⟩ := lift_integral_augmentation M (chartVariables i) hs hu 1
  exact AffineQuotient.construct i hs hu f hf hk

/-- Every bounded affine test pair can be mapped into the quotient uniquely
from the choice of lifts, by Taylor expansion along a smooth section. -/
private theorem affine_envelope (M : IntegralModel c) (i : Ch) :
    Nonempty (AffineEnvelope M i) := by
  obtain ⟨A⟩ := affine_quotient M i
  refine ⟨⟨A, ?_⟩⟩
  intro U hU hr a ha v hv
  let : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
  obtain ⟨s, hs⟩ := lift_coordinates M U i.unop.r hr (pres i) a ha
  exact A.represents (lift_presentation_smooth (pres i))
    (lift_vertex_presentation_surjective (pres i) i.unop.a.len)
    (lift_chart_scalar M A.T (pres i) A.y A.over) hU hr a ha
    (lift_chart_scalar M U (pres i) a ha) v hv s hs

/-- Paper: Complete (III.4.3.5.4), p. 334. Assemble the comparison maps for
all presentations using both filtration bounds and detection on coordinates. -/
private theorem universal_charts (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory) :
    ∃ E : DividedCharts M X, Nonempty (Universal E (liftSystem M X)) := by
  let A := fun i : (DeformationChart X)ᵒᵖ ↦ Classical.choice (affine_envelope M i)
  refine AffineEnvelope.assemble A (fun i ↦ lift_presentation_smooth (pres i))
    (fun i ↦ lift_vertex_presentation_surjective (pres i) i.unop.a.len) ?_ lift_detect
  intro i p hp hc hd
  refine ⟨⟨(A i).y, (A i).over, p, hp, ?_, hd⟩, rfl⟩
  exact fun k b ↦ (congrArg (A i).T.i.appTop.hom (hc k b)).trans ((A i).coord k b)

private def Points.Universal.v {E : DividedCharts M X}
    (U : Universal E (liftSystem M X)) (i : Ch) (k : Fin (i.unop.a.len + 1)) :
    ThickeningLift M (E.diagram.obj i).unop (pres i) i.unop.r 0 :=
  Classical.choose (U.restrict (vertex i k))

private theorem Points.Universal.v_eq {E : DividedCharts M X}
    (U : Universal E (liftSystem M X)) (i : Ch) (k : Fin (i.unop.a.len + 1)) :
    (U.v i k).map = (E.p i).comp ((chartRings M X).map (vertex i k)).hom :=
  Classical.choose_spec (U.restrict (vertex i k))

private theorem eval_exists {E : DividedCharts M X}
    (U : Universal E (liftSystem M X)) (D : ReductionData red) (A : LC) (i : Ch) :
    ∃ e : E.Evaluation A (red.obj A).toRamifiedCrisCrystal i,
      ∀ m, e.app (generator A i 0 m) =
        D.value A (E.affine i) (U.v i 0) (VertexTensor.tmul _ 1 m) :=
  evaluation_exists A (red.obj A).toRamifiedCrisCrystal i (U.v i 0).map
    (DFunLike.congr_fun (U.v_eq i 0)) _ (D.value_smul A (E.affine i) (U.v i 0))

private def evalAt {E : DividedCharts M X}
    (U : Universal E (liftSystem M X)) (D : ReductionData red) (A : LC) (i : Ch) :
    E.Evaluation A (red.obj A).toRamifiedCrisCrystal i :=
  (eval_exists U D A i).choose

private theorem eval_first {E : DividedCharts M X}
    (U : Universal E (liftSystem M X)) (D : ReductionData red) (A : LC) (i : Ch)
    (m : Value ((evaluation M X).obj A.obj) (idx i)) :
    (evalAt U D A i).app (generator A i 0 m) =
      D.value A (E.affine i) (U.v i 0) (VertexTensor.tmul _ 1 m) :=
  (eval_exists U D A i).choose_spec m

private theorem eval_vertex {E : DividedCharts M X}
    (U : Universal E (liftSystem M X)) (D : ReductionData red) (A : LC) (i : Ch) (k : Fin (i.unop.a.len + 1))
    (m : Value ((evaluation M X).obj A.obj) (idx i)) :
    (evalAt U D A i).app (generator A i k m) =
      D.value A (E.affine i) (U.v i k) (VertexTensor.tmul _ 1 m) := by
  obtain ⟨w, hw⟩ := U.restrict (edge i k)
  have h₀ : (U.v i 0).map = w.map.comp (vertexMap M (idx i) 1 0).toRingHom := by
    rw [U.v_eq, hw]
    exact RingHom.ext fun b ↦ congrArg (E.p i)
      (edgeMap_vertexMap M (idx i) i.unop.a.len 0 k (Fin.zero_le _) b).1.symm
  have h₁ : (U.v i k).map = w.map.comp (vertexMap M (idx i) 1 1).toRingHom := by
    rw [U.v_eq, hw]
    exact RingHom.ext fun b ↦ congrArg (E.p i)
      (edgeMap_vertexMap M (idx i) i.unop.a.len 0 k (Fin.zero_le _) b).2.symm
  obtain ⟨n, b, x, he, hk⟩ := edge_relation A i k m
  refine (congrArg (evalAt U D A i).app hk).trans ((map_sum _ _ _).trans
    (Eq.trans ?_ (D.transport A (E.affine i) w (U.v i 0) (U.v i k) h₀ h₁ m b x he).symm))
  apply Finset.sum_congr rfl
  intro l _
  rw [Evaluation.smul, eval_first]
  let y : Value ((evaluation M X).obj A.obj) ((pres i).index i.unop.r) := x l
  let z := VertexTensor.tmul (U.v i 0).map (1 : Γ((E.diagram.obj i).unop.T.left, ⊤)) y
  refine Eq.trans ?_ ((D.value_smul A (E.affine i) (U.v i 0) (w.map (b l)) z).symm.trans ?_)
  · rw [hw]
    rfl
  apply congrArg (D.value A _ _)
  exact (VertexTensor.smul_tmul _ _ _ _).trans
    (congrArg (fun t ↦ VertexTensor.tmul (U.v i 0).map t y) (mul_one _))

private theorem eval_along {E : DividedCharts M X}
    (U : Universal E (liftSystem M X)) (D : ReductionData red) (A : LC) {i j : Ch} (a : i ⟶ j)
    (x : raw A i) :
    (evalAt U D A j).app (along A a x) =
      (red.obj A).sheaf.obj.map (E.diagram.map a) ((evalAt U D A i).app x) := by
  apply Evaluation.natural
  intro m
  rw [eval_first]
  refine (eval_vertex U D A j (firstImage a)
    (Value.change _ ((subst a).atLevel a.unop.levelLE) m)).trans ?_
  obtain ⟨w, hw⟩ := pull_lift (E.arrow a) (U.v i 0)
  have h : w.map = (U.v j (firstImage a)).map.comp
      (ringMap M ((subst a).atLevel a.unop.levelLE) (𝟙 ⦋0⦌)).toRingHom := by
    let R := chartRings M X
    let b := (ConnIndex.chartHom ((subst a).atLevel a.unop.levelLE) (𝟙 ⦋0⦌)).op
    have hR : R.map (vertex i 0) ≫ R.map a = R.map b ≫ R.map (vertex j (firstImage a)) :=
      (R.map_comp _ _).symm.trans ((congrArg R.map (vertex_comp a)).trans (R.map_comp _ _))
    rw [hw, U.v_eq, U.v_eq]
    exact RingHom.ext fun y ↦ (E.comm a (((chartRings M X).map (vertex i 0)).hom y)).trans
      (congrArg (E.p j) (ConcreteCategory.congr_hom hR y))
  exact (D.presentation A (E.affine j) (subst a) a.unop.levelLE w (U.v j (firstImage a)) h m).symm.trans
    (D.thickening A (E.affine i) (E.affine j) (E.arrow a) (U.v i 0) w hw m).symm

private theorem eval_coeff {E : DividedCharts M X}
    (U : Universal E (liftSystem M X)) (D : ReductionData red) {A B : LC} (φ : A ⟶ B) (i : Ch)
    (x : raw A i) :
    (evalAt U D B i).app (Evaluation.coeffMap φ i x) =
      (FiniteCrisCrystal.Hom.hom (red.map φ)).hom.app (E.diagram.obj i)
        ((evalAt U D A i).app x) := by
  refine Evaluation.coeff φ _ _ _ ((red.map φ).linear _) (fun m ↦ ?_) _
  rw [eval_first, eval_first]
  exact (D.crystal φ (E.affine i) (U.v i 0) m).symm

private def wrap (A : LC) (i : Ch) :
    raw A i ≃+ ((chartCoefficients M X).obj A).obj i :=
  crystalSheafEquiv M X A (wholeChart i.unop)

private theorem wrap_scalar (A : LC) (i : Ch) (s : S) (x : raw A i) :
    wrap A i (Points.scalar M i s • x) = (ULift.up s : ULift.{1} S) • wrap A i x := by
  let Y := deformationChartScheme M i.unop
  let b := ((chartRingsToSite M X).app i).hom (Points.scalar M i s)
  have h : b = deformationObjAlgMap M (wholeChart i.unop) s :=
    (congrArg (fun k : Γ(Y, ⊤) ⟶ Γ(Y, ⊤) ↦ k.hom b) (Scheme.Hom.id_appTop (X := Y))).symm
  let y : A.obj.obj (op (wholeChart i.unop)) := x
  exact (congrArg (fun t : (siteRings M X).obj (op (wholeChart i.unop)) ↦
    crystalSheafEquiv M X A _ (t • y)) h).trans
      (crystalSheafEquiv_smul M X A _ _ _)

private def pdSections {I : Type 1} [Category.{0} I]
    (K : I ⥤ (RamifiedCrisObj M X.obj)ᵒᵖ) : FiniteCrisCrystal M X.obj ⥤
    (I ⥤ ModuleCat.{1} (ULift.{1} B₀)) :=
  FiniteCrisCrystal.forget M X.obj ⋙ sheafToPresheaf _ _ ⋙
    (Functor.whiskeringLeft _ _ _).obj K

private def toDivided {E : DividedCharts M X}
    (U : Universal E (liftSystem M X)) (D : ReductionData red) (A : LC) (i : Ch) :
    ((chartCoefficients M X).obj A).obj i ⟶ (ModuleCat.restrictScalars.{1,1,1}
      (uliftRingHom (PowerSeries.constantCoeff (R := B₀)))).obj
        (((red ⋙ pdSections E.diagram).obj A).obj i) := by
  let q := uliftRingHom (PowerSeries.constantCoeff (R := B₀))
  let V := ((chartCoefficients M X).obj A).obj i
  let W := (ModuleCat.restrictScalars.{1,1,1} q).obj (((red ⋙ pdSections E.diagram).obj A).obj i)
  exact ModuleCat.ofHom (R := ULift.{1} S) (X := V) (Y := W)
    { __ := (evalAt U D A i).app.comp (wrap A i).symm.toAddMonoidHom
      map_smul' := by
        rintro ⟨s⟩ x
        obtain ⟨z, rfl⟩ := (wrap A i).surjective x
        change (evalAt U D A i).app ((wrap A i).symm ((ULift.up s : ULift.{1} S) • wrap A i z)) =
          (ULift.up s.constantCoeff : ULift.{1} B₀) •
            (evalAt U D A i).app ((wrap A i).symm (wrap A i z))
        rw [← wrap_scalar, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
        exact Evaluation.scalar _ _ _ }

private theorem toDivided_apply {E : DividedCharts M X}
    (U : Universal E (liftSystem M X)) (D : ReductionData red) (A : LC) (i : Ch)
    (x : raw A i) :
    toDivided U D A i (wrap A i x) = (evalAt U D A i).app x :=
  congrArg (evalAt U D A i).app ((wrap A i).symm_apply_apply x)

private theorem wrap_along (A : LC) {i j : Ch} (a : i ⟶ j) (x : raw A i) :
    wrap A j (along A a x) = ((chartCoefficients M X).obj A).map a (wrap A i x) :=
  crystalSheafEquiv_map M X A (wholeChartHom a.unop) x

private theorem wrap_coeff {A B : LC} (φ : A ⟶ B) (i : Ch) (x : raw A i) :
    wrap B i (Evaluation.coeffMap φ i x) = ((chartCoefficients M X).map φ).app i (wrap A i x) :=
  crystalSheafEquiv_hom M X φ (wholeChart i.unop) x

private theorem unit_kill {Λ Δ : Type 1} [CommRing Λ] [CommRing Δ] (q : Λ →+* Δ)
    (V : ModuleCat.{1} Λ) (t : Λ) (ht : q t = 0) (z : V) :
    (ModuleCat.extendRestrictScalarsAdj.{1,1,1} q).unit.app V (t • z) = 0 := by
  let e := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} q).unit.app V
  refine (e.hom.map_smul t z).trans ?_
  let y : (ModuleCat.extendScalars.{1,1,1} q).obj V := e z
  change q t • y = 0
  rw [ht, zero_smul]

private def dividedComparison {E : DividedCharts M X} (U : Universal E (liftSystem M X)) (D : ReductionData red) :
    Comparison (uliftRingHom (PowerSeries.constantCoeff (R := B₀))) (chartCoefficients M X)
      (red ⋙ pdSections E.diagram) where
  app := toDivided U D
  chart A {i j} a x := by
    obtain ⟨y, rfl⟩ := (wrap A i).surjective x
    rw [← wrap_along, toDivided_apply, toDivided_apply]
    exact eval_along U D A a y
  coeff {A B} φ i x := by
    obtain ⟨y, rfl⟩ := (wrap A i).surjective x
    rw [← wrap_coeff, toDivided_apply, toDivided_apply]
    exact eval_coeff U D φ i y
  onto A i := by
    intro z
    obtain ⟨x, hx⟩ := (evalAt U D A i).onto z
    exact ⟨wrap A i x, (toDivided_apply U D A i x).trans hx⟩
  kernel A i n x hx := by
    obtain ⟨y, rfl⟩ := (wrap A ((level X (3*n)).obj i)).surjective x
    have hz := (toDivided_apply U D A _ y).symm.trans hx
    obtain ⟨z, he⟩ := Evaluation.kernel (i := i) (n := n) (evalAt U D A _) y hz
    rw [← wrap_along, he, wrap_scalar]
    exact unit_kill _ _ _ (congrArg ULift.up PowerSeries.constantCoeff_X) _

/-- Paper: Complete Theorem III.4.3.5.1, p. 335. Changing presentations is
compatible with descent because maps to the envelopes contract locally. -/
private theorem divided_cover {E : DividedCharts M X} (U : Universal E (liftSystem M X)) :
    LocalContraction E.diagram := by
  intro T s hs
  apply (GrothendieckTopology.mem_sInf _ s).mpr
  intro J hJ
  apply hJ
  intro t
  obtain ⟨V, f, r, hf, ht, hV, hr⟩ := lift_affine_bound M T t
  refine ⟨V, f, hs f (U.contracts hV r hr lift_detect ?_), hf, ht⟩
  rintro ⟨i, p, u, rfl⟩
  exact ⟨u.y, u.over, u.coord⟩

/-- Paper: Complete Theorem III.4.3.5.1, p. 335, applying III.4.2.3.2.
On an affine crystalline thickening, evaluation of the augmented injective
resolution of a finite locally free crystal is a quasi-isomorphism. -/
private theorem affine_crystal_acyclic (T : RamifiedCrisObj M X.obj) (_ : IsAffine T.T.left)
    (A : FiniteCrisCrystal M X.obj)
    (R' : Resolutions (Sheaf (ramifiedCrisTopology M X.obj) (ModuleCat.{1} (ULift.{1} B₀)))) :
    QuasiIso ((((CategoryTheory.evaluation _ _).obj (op T)).mapHomologicalComplex (.up ℕ)).map
      (((sheafToPresheaf _ _).mapHomologicalComplex _).map (R'.ι.app A.sheaf))) := by
  have hT : IsAffine T.T.left := by assumption
  exact ChartLimit.CrystallineFibre.acyclic T hT A.toRamifiedCrisCrystal
    (A.finite_projective T hT).1 R'

-- The diagram category has small homs, while the module category and
-- the objects of the diagram live in universe one.
private instance instCrisLimitAdditive {I : Type 1} [Category.{0} I]
    {B : Type 1} [CommRing B] [HasLimitsOfShape I (ModuleCat.{1} B)] :
    (lim : (I ⥤ ModuleCat.{1} B) ⥤ ModuleCat.{1} B).Additive where
  map_add {F G f g} := by
    refine limit.hom_ext fun j ↦ ?_
    simp only [lim_map, limMap_π, Preadditive.add_comp, NatTrans.app_add, Preadditive.comp_add]

/-- Paper: Complete Theorem III.4.3.5.1, p. 335, étale descent.
If the categories of maps into a diagram contract locally, restriction of
an injective sheaf to the diagram has zero higher inverse limits.
This only concerns injectives, with no crystal or affineness hypothesis. -/
private theorem injective_limit_acyclic {I : Type 1} [Category.{0} I]
    [EnoughInjectives (I ⥤ ModuleCat.{1} (ULift.{1} B₀))]
    (K : I ⥤ (RamifiedCrisObj M X.obj)ᵒᵖ) (_ : LocalContraction K)
    (P : Sheaf (ramifiedCrisTopology M X.obj) (ModuleCat.{1} (ULift.{1} B₀)))
    (_ : Injective P) :
    _root_.Stacks.RightDerivedComp.acyclic lim (K ⋙ P.obj) := by
  have : Injective P := by assumption
  exact acyclic_of_contracts K (by assumption) P

/-- Paper: Complete Theorem III.4.3.5.1, p. 335, descent step. An affine diagram
whose categories of maps are locally contractible computes crystalline sections
by the derived limit of the values of a finite locally free crystal. The diagram
can have any shape, with no choice of orders or transition maps. -/
private theorem affine_diagram_descent {I : Type 1} [Category.{0} I]
    (K : I ⥤ (RamifiedCrisObj M X.obj)ᵒᵖ)
    (ha : ∀ i, IsAffine (K.obj i).unop.T.left) (hc : LocalContraction K)
    (J : Resolutions (I ⥤ ModuleCat.{1} (ULift.{1} B₀)))
    (R' : Resolutions (Sheaf (ramifiedCrisTopology M X.obj) (ModuleCat.{1} (ULift.{1} B₀)))) :
    Nonempty (pdSections K ⋙ J.I ⋙ lim.mapHomologicalComplex (.up ℕ) ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q ≅
      FiniteCrisCrystal.forget M X.obj ⋙ sectionsComplex R' ⋙ DerivedCategory.Q) := by
  let E := sheafToPresheaf (ramifiedCrisTopology M X.obj) (ModuleCat.{1} (ULift.{1} B₀)) ⋙
    (Functor.whiskeringLeft _ _ _).obj K
  have : E.Additive := ⟨by intros; rfl⟩
  have : EnoughInjectives (I ⥤ ModuleCat.{1} (ULift.{1} B₀)) := ChartLimit.enough J
  have hu (A : FiniteCrisCrystal M X.obj) :
      QuasiIso ((E.mapHomologicalComplex _).map (R'.ι.app A.sheaf)) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    exact fun i ↦ affine_crystal_acyclic _ (ha i) A R'
  obtain ⟨e⟩ := compare_restriction (FiniteCrisCrystal.forget M X.obj) E
    (globalSections _ B₀) lim R' J (hc.sections _) hu (injective_limit_acyclic K hc)
  exact ⟨e.symm⟩

end CrystallineDiagram

/-- Paper: Complete Theorem III.4.3.5.1, p. 335, comparison on universal divided thickenings.
For a given reduction, the embedding comparison and étale descent compute crystalline sections
by the diagram of levelwise reduced sections, using (III.4.3.5.4) to change filtrations. -/
private theorem crystalline_chart_comparison
    {red : (IsLocallyFreeCrystal M X).FullSubcategory ⥤ FiniteCrisCrystal M X.obj}
    (D : ReductionData red)
    (R' : Resolutions (Sheaf (ramifiedCrisTopology M X.obj) (ModuleCat.{1} (ULift.{1} (𝓞 H))))) :
    let q := uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H))
    Nonempty (model (level X) (step X) (reduced q (chartCoefficients M X)) ≅
      red ⋙ FiniteCrisCrystal.forget M X.obj ⋙ sectionsComplex R' ⋙ DerivedCategory.Q) := by
  intro q
  obtain ⟨E, ⟨U⟩⟩ := universal_charts M X
  have hs : Function.Surjective q :=
    fun b ↦ ⟨ULift.up (PowerSeries.C b.down), congrArg ULift.up (PowerSeries.constantCoeff_C _)⟩
  obtain ⟨e⟩ := (dividedComparison U D).iso hs
  obtain ⟨J⟩ := diagram_resolutions (DeformationChart X) (ULift.{1} (𝓞 H))
  obtain ⟨v⟩ := order_comparison X (pdSections E.diagram)
    (fun A ↦ E.step_surjective A.toRamifiedCrisCrystal) J
  obtain ⟨f⟩ := affine_diagram_descent E.diagram E.affine (divided_cover U) J R'
  exact ⟨e ≪≫ Functor.isoWhiskerLeft red (v.symm ≪≫ f)⟩

end ChartComparison

/-- Paper: Complete Theorem III.4.3.5.1 (Specialization of Lubin–Tate crystals), p. 334. Reduction
at `h = 0` gives a functor `ℳ ↦ ℳ_0` from `Crys^lf_G(X)` to finite locally free crystals on
`Cris_A(X/B)`, described by `ReductionData`, and there is an isomorphism (III.4.3.5.3)
`RΓ(𝒮_G(X), ℳ) ⊗ᴸ_S B ≃ RΓ(Cris_A(X/B), ℳ_0)` natural in `ℳ`.

The derived global sections are computed by any functorial injective resolutions `R` and `R'`. By
`sectionsComplex_deformationSite` and `sectionsComplex_ramifiedCris` the values are the derived
global sections used in §III.4.2. -/
theorem crystal_specialization
    (R : Resolutions (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))))
    (R' : Resolutions
      (Sheaf (ramifiedCrisTopology M X.obj) (ModuleCat.{1} (ULift.{1} (𝓞 H))))) :
    ∃ red : (IsLocallyFreeCrystal M X).FullSubcategory ⥤ FiniteCrisCrystal M X.obj,
      Nonempty (ReductionData red) ∧
      Nonempty (crystalSheaf M X ⋙ sectionsComplex R ⋙ DerivedCategory.Q ⋙ derivedReduction H ≅
        red ⋙ FiniteCrisCrystal.forget M X.obj ⋙ sectionsComplex R' ⋙ DerivedCategory.Q) := by
  obtain ⟨red, ⟨D⟩⟩ := exists_reductionData M X
  obtain ⟨e⟩ := deformation_chart_comparison M X R
  obtain ⟨u⟩ := chartCoefficients_reduction M X
  obtain ⟨v⟩ := crystalline_chart_comparison M X D R'
  exact ⟨red, ⟨D⟩, ⟨Functor.isoWhiskerRight e (derivedReduction H) ≪≫ u ≪≫ v⟩⟩

section PrincipalCompletionHelpers

open Pretriangulated CochainComplex CountableMilnorTower
open CochainComplex.DerivedExtensionScalars

universe u

variable {A B : Type u} [CommRing A] [CommRing B]
local notation "Q" => DerivedCategory.Q

-- Derived extension annihilates scalars in the kernel of the ring map.
private theorem reduction_map_scalar_zero (φ : A →+* B) (t : A) (ht : φ t = 0)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (Q ⋙ (derivedExtensionScalarsGeneral.{u, u, u} φ).functor).map (t • 𝟙 K) = 0 := by
  let E := derivedExtensionScalarsGeneral.{u, u, u} φ
  let G := Q ⋙ E.functor
  obtain ⟨P, p, hP, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} K
  have hi := E.comparison_isIso_of_kFlat P hP
  have : IsIso (G.map p) := inferInstanceAs (IsIso (E.functor.map ((Q).map p)))
  have hz : ((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℤ)).map (t • 𝟙 P) = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    change (ModuleCat.extendScalars φ).map (t • 𝟙 (P.X i)) = 0
    let : Algebra A B := φ.toAlgebra
    apply ModuleCat.hom_ext
    change (t • (LinearMap.id : P.X i →ₗ[A] P.X i)).baseChange B = 0
    rw [LinearMap.baseChange_smul, LinearMap.baseChange_id]
    change φ t • (LinearMap.id : TensorProduct A B (P.X i) →ₗ[B]
        TensorProduct A B (P.X i)) = 0
    rw [ht, zero_smul]
  have hzero : G.map (t • 𝟙 P) = 0 := by
    apply (cancel_mono (E.comparison.app P)).mp
    rw [E.comparison.naturality]
    change E.comparison.app P ≫ (Q).map
      (((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℤ)).map (t • 𝟙 P)) = _
    rw [hz, Functor.map_zero]
    exact (Limits.comp_zero).trans Limits.zero_comp.symm
  apply (cancel_epi (G.map p)).mp
  rw [← G.map_comp, show p ≫ (t • 𝟙 K) = (t • 𝟙 P) ≫ p by
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id],
    G.map_comp, hzero, zero_comp, comp_zero]

private def completionTower (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) : Tower (A := A) :=
  Functor.ofOpSequence (derivedElemStep t K)

private def scalarTower (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) : Tower (A := A) :=
  Functor.ofOpSequence (X := fun _ => K) (fun _ => t • 𝟙 K)

private theorem completionTower_step (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℕ) :
    (completionTower t K).map (homOfLE (Nat.le_succ n)).op = derivedElemStep t K n :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

private theorem scalarTower_step (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℕ) :
    (scalarTower t K).map (homOfLE (Nat.le_succ n)).op = t • 𝟙 K :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

private theorem step_square (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℕ) :
    (t ^ (n + 2) • 𝟙 K) ≫ 𝟙 K = (t • 𝟙 K) ≫ (t ^ (n + 1) • 𝟙 K) := by
  simp only [Category.comp_id, Linear.comp_smul, smul_smul, pow_succ t (n + 1), mul_comm]

private def completionAugment (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (Functor.const ℕᵒᵖ).obj K ⟶ completionTower t K :=
  NatTrans.ofOpSequence (fun n => mappingCone.inr (t ^ (n + 1) • 𝟙 K)) (fun n => by
    rw [completionTower_step, derivedElemStep_def]
    exact ((mappingCone.triangleMap _ _ _ _ (step_square t K n)).comm₂.trans
      (Category.id_comp _)).symm)

private def completionProjection (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    completionTower t K ⟶ scalarTower t (K⟦(1 : ℤ)⟧) :=
  NatTrans.ofOpSequence (fun n => (mappingCone.triangle (t ^ (n + 1) • 𝟙 K)).mor₃) (fun n => by
    rw [completionTower_step, scalarTower_step, derivedElemStep_def]
    have he := (mappingCone.triangleMap _ _ _ _ (step_square t K n)).comm₃.symm
    change _ ≫ _ = _ ≫ (t • 𝟙 K)⟦(1 : ℤ)⟧' at he
    have hs : (t • 𝟙 K)⟦(1 : ℤ)⟧' = t • 𝟙 (K⟦(1 : ℤ)⟧) := by
      apply HomologicalComplex.hom_ext
      intro i
      rfl
    rw [hs] at he
    exact he)

-- The degreewise split sequence of towers divides each cone into its two terms.
private def completionSequence (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    ShortComplex (Tower (A := A)) :=
  ShortComplex.mk (completionAugment t K) (completionProjection t K) (by
    apply NatTrans.ext
    funext n
    exact (mappingCone.triangleRotateShortComplex (t ^ (n.unop + 1) • 𝟙 K)).zero)

private theorem completionSequence_exact (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (completionSequence t K).ShortExact := by
  apply ShortComplex.shortExact_of_app
  intro n
  exact HomologicalComplex.shortExact_of_degreewise_shortExact
    (mappingCone.triangleRotateShortComplex (t ^ (n.unop + 1) • 𝟙 K))
    (fun i => (mappingCone.triangleRotateShortComplexSplitting _ i).shortExact)

-- The Milnor endomorphism of the scalar-transition tower becomes the identity after reduction.
private theorem scalarMilnor_zero (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (G : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [G.CommShift ℤ] [G.IsTriangulated]
    (hz : ∀ L : CochainComplex (ModuleCat.{u} A) ℤ, (Q ⋙ G).map (t • 𝟙 L) = 0) :
    IsZero (G.obj ((Q).obj (countableMilnorFunctor.obj (scalarTower t K)))) := by
  let X := ∏ᶜ (fun _ : ℕ => K)
  let d : X ⟶ X := oneMinusShift (scalarTower t K)
  let s : X ⟶ X := Pi.lift fun n : ℕ => Pi.π (fun _ : ℕ => K) (n + 1)
  have hd : d = 𝟙 X - (t • 𝟙 X) ≫ s := by
    apply Pi.hom_ext
    intro n
    have hπ : d ≫ Pi.π (fun _ : ℕ => K) n = Pi.π (fun _ : ℕ => K) n -
        Pi.π (fun _ : ℕ => K) (n + 1) ≫ (t • 𝟙 K) :=
      (oneMinusShift_π (scalarTower t K) n).trans
        (congrArg (fun g : K ⟶ K => Pi.π (fun _ : ℕ => K) n -
          Pi.π (fun _ : ℕ => K) (n + 1) ≫ g) (scalarTower_step t K n))
    have hsπ : s ≫ Pi.π (fun _ : ℕ => K) n = Pi.π (fun _ : ℕ => K) (n + 1) :=
      Pi.lift_comp_π _ _
    have hπ' : (𝟙 X - (t • 𝟙 X) ≫ s) ≫ Pi.π (fun _ : ℕ => K) n =
        Pi.π (fun _ : ℕ => K) n - Pi.π (fun _ : ℕ => K) (n + 1) ≫ (t • 𝟙 K) := by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hsπ,
        Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
    exact hπ.trans hπ'.symm
  apply (Triangle.isZero₁_iff_isIso₂ _ (G.map_distinguished _
    (DerivedCategory.mappingCocone_triangle_distinguished d))).mpr
  change IsIso ((Q ⋙ G).map d)
  rw [hd, Functor.map_sub, Functor.map_comp, hz, zero_comp, sub_zero, CategoryTheory.Functor.map_id]
  infer_instance

private def constantAugment (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    TowerAugmentation (A := A) ((Functor.const ℕᵒᵖ).obj K) :=
  TowerAugmentation.ofCone (constCone ℕᵒᵖ K)

private theorem constantAugment_quasiIso (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    QuasiIso (constantAugment K).augmentationMap := by
  have : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
    fun _ => inferInstanceAs (Epi (𝟙 K))
  apply quasiIso_augmentationMap_ofCone
  refine ⟨fun s => s.π.app ⟨0⟩, fun s n => ?_, fun s m hm => ?_⟩
  · have he := s.w (homOfLE (Nat.zero_le n.unop)).op
    change _ ≫ 𝟙 K = _ at he ⊢
    rw [Category.comp_id] at he ⊢
    exact he.symm
  · exact (Category.comp_id m).symm.trans (hm ⟨0⟩)

private def towerAugment (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    TowerAugmentation (completionTower t K) where
  source := K
  app n := mappingCone.inr (t ^ (n + 1) • 𝟙 K)
  naturality n := by
    rw [completionTower_step, derivedElemStep_def]
    exact (mappingCone.triangleMap _ _ _ _ (step_square t K n)).comm₂.trans
      (Category.id_comp _)

private theorem towerAugment_isIso (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (G : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [G.CommShift ℤ] [G.IsTriangulated]
    (hz : ∀ L : CochainComplex (ModuleCat.{u} A) ℤ, (Q ⋙ G).map (t • 𝟙 L) = 0) :
    IsIso ((Q ⋙ G).map (towerAugment t K).augmentationMap) := by
  have hd := DerivedCategory.triangleOfSES_distinguished
    (countableMilnorFunctor_map_shortExact _ (completionSequence_exact t K))
  have hi : IsIso ((Q ⋙ G).map (countableMilnorFunctor.map (completionAugment t K))) :=
    (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hd)).mp
      (scalarMilnor_zero t (K⟦(1 : ℤ)⟧) G hz)
  have hn := TowerAugmentation.augmentationMap_naturality (constantAugment K)
    (towerAugment t K) (𝟙 K) (completionAugment t K) (fun n => by
      exact (Category.id_comp _).trans (Category.id_comp _).symm)
  have he : (towerAugment t K).augmentationMap = _ := (Category.id_comp _).symm.trans hn
  have := constantAugment_quasiIso K
  have h₁ : IsIso ((Q ⋙ G).map (constantAugment K).augmentationMap) :=
    inferInstanceAs (IsIso (G.map ((Q).map (constantAugment K).augmentationMap)))
  have hcomp := (Q ⋙ G).map_comp (constantAugment K).augmentationMap
    (countableMilnorFunctor.map (completionAugment t K))
  have h₂ : IsIso ((Q ⋙ G).map (constantAugment K).augmentationMap ≫
      (Q ⋙ G).map (countableMilnorFunctor.map (completionAugment t K))) := IsIso.comp_isIso' h₁ hi
  exact ((congrArg (Q ⋙ G).map he).trans hcomp).symm ▸ h₂

private theorem completionMap_isIso (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (G : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [G.CommShift ℤ] [G.IsTriangulated]
    (hz : ∀ L : CochainComplex (ModuleCat.{u} A) ℤ, (Q ⋙ G).map (t • 𝟙 L) = 0) :
    IsIso ((Q ⋙ G).map (derivedElemCompletionMap t K)) := by
  -- Identify the strict tower model with the specified completion, including its unit.
  have hd : derivedElemOneMinusShift t K = oneMinusShift (completionTower t K) := by
    apply Pi.hom_ext
    intro n
    exact (derivedElemOneMinusShift_π t K n).trans
      (((oneMinusShift_π (completionTower t K) n).trans
        (congrArg (fun g : derivedElemStage t K (n + 1) ⟶ derivedElemStage t K n =>
          Pi.π (derivedElemStage t K) n - Pi.π (derivedElemStage t K) (n + 1) ≫ g)
            (completionTower_step t K n))).symm)
  obtain ⟨h, hm⟩ := derivedElemCompletionMap_lift t K
  rw [hm]
  have aux (d : (∏ᶜ derivedElemStage t K) ⟶ (∏ᶜ derivedElemStage t K))
      (hd : d = oneMinusShift (completionTower t K))
      (hc : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom
        (Pi.lift (fun n : ℕ => mappingCone.inr (t ^ (n + 1) • 𝟙 K)) ≫ d) = 0) :
      IsIso ((Q ⋙ G).map (mappingCocone.lift d
        (Pi.lift (fun n : ℕ => mappingCone.inr (t ^ (n + 1) • 𝟙 K))) 0 hc)) := by
    subst d
    exact towerAugment_isIso t K G hz
  exact aux _ hd h

private theorem specialization_completion_general (φ : A →+* B) (t : A) (ht : φ t = 0)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsIso ((derivedExtensionScalarsGeneral.{u, u, u} φ).functor.map
      (DerivedCategory.Q.map (derivedElemCompletionMap t K))) :=
  completionMap_isIso t K _ (reduction_map_scalar_zero φ t ht)

end PrincipalCompletionHelpers

section CompletionNaturality

open CochainComplex HomComplex

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]

private theorem completion_lift_f {K L N : CochainComplex 𝒜 ℤ} (d : K ⟶ L) (i : N ⟶ K)
    (h : δ (-1) 0 (0 : Cochain N L (-1)) + Cochain.ofHom (i ≫ d) = 0) (p : ℤ) :
    (mappingCocone.lift d i 0 h).f p = i.f p ≫ (mappingCocone.inl d).v p p (add_zero p) := by
  rw [← Category.comp_id ((mappingCocone.lift d i 0 h).f p),
    ← mappingCocone.id_X d p (p + -1) rfl, Preadditive.comp_add,
    mappingCocone.lift_f_fst_f_assoc, mappingCocone.lift_f_snd_v_assoc,
    Cochain.zero_v, zero_comp, add_zero]

private theorem completion_inl_map {K L K' L' : CochainComplex 𝒜 ℤ} (d : K ⟶ L) (e : K' ⟶ L')
    (a : K ⟶ K') (b : L ⟶ L') (h : d ≫ b = a ≫ e) (p : ℤ) :
    (mappingCocone.inl d).v p p (add_zero p) ≫
        ((mappingCone.map d e a b h)⟦(-1 : ℤ)⟧').f p =
      a.f p ≫ (mappingCocone.inl e).v p p (add_zero p) := by
  simp only [Int.reduceNeg, shiftFunctor_obj_X', mappingCocone, mappingCocone.inl,
    Cochain.rightShift_v _ (-1) 0 (zero_add _) p p (add_zero p) (p + -1) rfl,
    shiftFunctor_obj_X, shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv,
    Category.comp_id, mappingCone.map, shiftFunctor_map_f', mappingCone.inl_v_desc_f,
    Cochain.zero_cochain_comp_v, Cochain.ofHom_v]

private theorem completion_lift_natural {K L U V : CochainComplex 𝒜 ℤ} (f : K ⟶ L)
    (d : U ⟶ U) (e : V ⟶ V) (a : U ⟶ V) (h : d ≫ a = a ≫ e)
    (i : K ⟶ U) (j : L ⟶ V)
    (hi : δ (-1) 0 (0 : Cochain K U (-1)) + Cochain.ofHom (i ≫ d) = 0)
    (hj : δ (-1) 0 (0 : Cochain L V (-1)) + Cochain.ofHom (j ≫ e) = 0)
    (hf : f ≫ j = i ≫ a) :
    f ≫ mappingCocone.lift e j 0 hj =
      mappingCocone.lift d i 0 hi ≫ (mappingCone.map d e a a h)⟦(-1 : ℤ)⟧' := by
  let m : mappingCocone d ⟶ mappingCocone e := (mappingCone.map d e a a h)⟦(-1 : ℤ)⟧'
  have hm (p : ℤ) : (mappingCocone.inl d).v p p (add_zero p) ≫ m.f p =
      a.f p ≫ (mappingCocone.inl e).v p p (add_zero p) :=
    completion_inl_map d e a a h p
  suffices f ≫ mappingCocone.lift e j 0 hj = mappingCocone.lift d i 0 hi ≫ m from this
  apply HomologicalComplex.hom_ext
  intro p
  have hp := congrArg (fun g ↦ g.f p) hf
  simp only [HomologicalComplex.comp_f] at hp ⊢
  rw [completion_lift_f, completion_lift_f, Category.assoc, hm,
    ← Category.assoc, hp, Category.assoc]

private theorem completion_product_natural {C : Type*} [Category* C] {K L : C}
    {U V : ℕ → C} [HasProduct U] [HasProduct V] (f : K ⟶ L)
    (g : ∀ n, U n ⟶ V n) (i : ∀ n, K ⟶ U n) (j : ∀ n, L ⟶ V n)
    (h : ∀ n, f ≫ j n = i n ≫ g n) :
    f ≫ Pi.lift j = Pi.lift i ≫ Limits.Pi.map g := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, Pi.lift_comp_π, Category.assoc, Pi.map_π, Pi.lift_comp_π_assoc, h]

variable {Λ : Type*} [CommRing Λ] [Linear Λ 𝒜] [HasProductsOfShape ℕ 𝒜]

private theorem completion_map_natural (t : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) :
    f ≫ derivedElemCompletionMap t L =
      derivedElemCompletionMap t K ≫ derivedElemCompletionMapF t f := by
  obtain ⟨hK, eK⟩ := derivedElemCompletionMap_lift t K
  obtain ⟨hL, eL⟩ := derivedElemCompletionMap_lift t L
  let g : ∀ n, derivedElemStage t K n ⟶ derivedElemStage t L n :=
    fun _ ↦ mappingCone.map _ _ f f (by
      simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  rw [eK, eL, derivedElemCompletionMapF_def]
  refine completion_lift_natural f (derivedElemOneMinusShift t K) (derivedElemOneMinusShift t L)
    (Limits.Pi.map g) ?_ _ _ hK hL ?_
  refine completion_product_natural f g
    (fun n ↦ mappingCone.inr (t ^ (n + 1) • 𝟙 K))
    (fun n ↦ mappingCone.inr (t ^ (n + 1) • 𝟙 L)) ?_
  intro n
  have sq : (t ^ (n + 1) • 𝟙 K) ≫ f = f ≫ (t ^ (n + 1) • 𝟙 L) := by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  exact (mappingCone.triangleMap _ _ f f sq).comm₂.symm

end CompletionNaturality

/-- Paper: Complete Theorem III.4.3.5.1, (III.4.3.5.3), p. 334. Naturality after completion: the
completion map `K ⟶ LΛ_t K` of the functorial complexes `K(ℳ) = RΓ(𝒮_G(X), ℳ)` becomes an isomorphism
after derived reduction, for every crystal, and these isomorphisms are natural in `ℳ` with respect
to the map induced by completion on the same functorial resolution. Inverting these components and
composing with the first comparison gives the isomorphism (III.4.3.5.3) in the completed form. -/
theorem completion_reduction_natural
    (R : Resolutions (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)))) :
    let K := crystalSheaf M X ⋙ sectionsComplex R
    let t := (ULift.up (PowerSeries.X : S) : ULift.{1} S)
    let D := DerivedCategory.Q ⋙ derivedReduction H
    (∀ A, IsIso (D.map (derivedElemCompletionMap t (K.obj A)))) ∧
    ∀ A B (f : A ⟶ B),
      D.map (K.map f) ≫ D.map (derivedElemCompletionMap t (K.obj B)) =
        D.map (derivedElemCompletionMap t (K.obj A)) ≫
          D.map (derivedElemCompletionMapF t (K.map f)) := by
  intro K t D
  constructor
  · intro A
    exact specialization_completion_general (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))
      t (congrArg ULift.up PowerSeries.constantCoeff_X) (K.obj A)
  · intro A B f
    rw [← D.map_comp, ← D.map_comp, completion_map_natural]

/-- Paper: Complete Theorem III.4.3.5.1, p. 334. The conditions of `ReductionData` determine the
functor `ℳ ↦ ℳ_0` up to a unique isomorphism compatible with the identifications. -/
theorem reductionData_unique
    {red red' : (IsLocallyFreeCrystal M X).FullSubcategory ⥤ FiniteCrisCrystal M X.obj}
    (D : ReductionData red) (D' : ReductionData red') :
    ∃! e : red ≅ red', ∀ (ℳ : (IsLocallyFreeCrystal M X).FullSubcategory)
      {T : RamifiedCrisObj M X.obj} (hT : IsAffine T.T.left) {P : Presentation X} {r : ℕ+}
      (u : ThickeningLift M T P r 0)
      (z : VertexTensor u.map Γ(T.T.left, ⊤) (Value ((evaluation M X).obj ℳ.obj) (P.index r))),
      (FiniteCrisCrystal.Hom.hom (e.hom.app ℳ)).hom.app (op T) (D.value ℳ hT u z) =
        D'.value ℳ hT u z := by sorry

/-- Paper: Complete Theorem III.4.3.5.1, p. 334. The same formula holds on first taking the derived
`h`-adic completion of the complex on the left before reduction: the completion map becomes an
isomorphism after derived reduction. -/
theorem crystal_specialization_completed (ℳ : (IsLocallyFreeCrystal M X).FullSubcategory) :
    IsIso ((derivedReduction H).map (DerivedCategory.Q.map
      (derivedElemCompletionMap (ULift.up (PowerSeries.X : S))
        (deformationSiteSheafComplex M X ((crystalSheaf M X).obj ℳ))))) := by
  exact specialization_completion_general (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H))) _
    (congrArg ULift.up PowerSeries.constantCoeff_X) _

end Cohomology

/-! ### Joint witnesses -/

section Witness

private theorem fkG_unit_presheaf_isSheaf (X : (smoothBSchemes H).FullSubcategory) :
    Presheaf.IsSheaf (deformationSiteTopology M X)
      (PresheafOfModules.unit (siteRings M X ⋙ forget₂ _ RingCat)).presheaf := by
  have h := (deformationStructureSheaf M X).property
  rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget _), isSheaf_iff_isSheaf_of_type] at h
  apply fkG_ab_isSheaf_of_type
  intro T s hs
  refine Presieve.isSheafFor_of_nat_equiv (P₁ := (deformationStructureSheaf M X).obj ⋙ forget _)
    (P₂ := (PresheafOfModules.unit (siteRings M X ⋙ forget₂ _ RingCat)).presheaf ⋙ forget _)
    (fun {o} ↦ ((forget _).mapIso (deformationStructureSheaf_obj_iso M o)).toEquiv.trans
      Equiv.ulift) (fun _ _ f x ↦ ?_) (h s hs)
  exact deformationStructureSheaf_map_apply M f x

/-- The structure sheaf is a finite locally free crystal. -/
theorem structureSheaf_isLocallyFreeCrystal (X : (smoothBSchemes H).FullSubcategory) :
    IsLocallyFreeCrystal M X (PresheafOfModules.unit _) := by
  have h := Masullo.ADIV.finiteCartesian_unit (siteRings M X)
  exact ⟨⟨fkG_unit_presheaf_isSheaf M X, fun _ _ f _ _ ↦ h.2 f.op⟩, fun o _ ↦ h.1 (op o)⟩


/-- The hypotheses of the section hold jointly: over `ℚ`, with `π_p = p` at every prime, there are
the multiplicative model, the divided polynomials of Example III.4.3.4.3, the usual presentation of
the line with its coordinate function, the extension of Example III.4.3.4.4 at every place, and
a finite locally free crystal. -/
theorem lubinTateCrystals_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (W : DividedBasis M) (e : ℕ → (PowerSeries (𝓞 ℚ))ˣ)
      (X : (smoothBSchemes ℚ).FullSubcategory) (P : Presentation X) (x : P.U)
      (ξ : GlobalFunction X) (f : PolynomialLifts ξ),
      (∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) ∧ IsMultiplicativeBasis M W e ∧
      IsLinePresentation P x ∧ ξ.val P = P.coord x ∧
      (∀ v, Nonempty (UnipotentExtension M f v)) ∧
      Nonempty (IsLocallyFreeCrystal M X).FullSubcategory := by
  obtain ⟨g, c, hc, _⟩ := rationalExample
  obtain ⟨M⟩ := globalRelativeFormalModule c
  obtain ⟨W, e, hW⟩ := multiplicative_dividedBasis M hc
  obtain ⟨X, P, x, ξ, hx, hξ⟩ := exists_linePresentation ℚ
  obtain ⟨f⟩ := exists_polynomialLifts ξ
  exact ⟨g, c, M, W, e, X, P, x, ξ, f, hc, hW, hx, hξ, exists_unipotentExtension M f,
    ⟨⟨_, structureSheaf_isLocallyFreeCrystal M X⟩⟩⟩

section ForkLineWitness

/-- The structure map of the polynomial line. -/
private def fkL2_map (H : Type) [Field H] [NumberField H] :
    CommRingCat.of (𝓞 H) ⟶ CommRingCat.of (Polynomial (𝓞 H)) :=
  CommRingCat.ofHom (Polynomial.C : 𝓞 H →+* Polynomial (𝓞 H))

/-- The polynomial line over `B`. -/
private def fkL2_line (H : Type) [Field H] [NumberField H] :
    (smoothBSchemes H).FullSubcategory where
  obj := Over.mk (Scheme.Spec.map (fkL2_map H).op)
  property := by
    change Smooth (Spec.map (fkL2_map H))
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    have h : (algebraMap (𝓞 H) (Polynomial (𝓞 H))).Smooth :=
      by
      have : Algebra.FormallySmooth (𝓞 H) (Polynomial (𝓞 H)) := inferInstance
      have : Algebra.FinitePresentation (𝓞 H) (Polynomial (𝓞 H)) := inferInstance
      exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
    exact h

private theorem fkL2_etale_id (Y : Scheme.{0}) : Etale (𝟙 Y) := inferInstance

private def fkL2_chart (H : Type) [Field H] [NumberField H] :
    (fkL2_line H).obj.left.AffineEtale :=
  letI R : CommRingCat := CommRingCat.of (Polynomial (𝓞 H))
  @Scheme.AffineEtale.mk (Spec R) R (𝟙 (Spec R)) (fkL2_etale_id (Spec R))

private theorem fkL2_preimage (H : Type) [Field H] [NumberField H] :
    Scheme.Spec.preimage ((fkL2_chart H).hom ≫ (fkL2_line H).obj.hom) = (fkL2_map H).op := by
  apply Scheme.Spec.map_injective
  rw [Functor.map_preimage]
  exact Category.id_comp _

private theorem fkL2_algebraMap (H : Type) [Field H] [NumberField H] (b : 𝓞 H) :
    (Scheme.Spec.preimage ((fkL2_chart H).hom ≫ (fkL2_line H).obj.hom)).unop.hom b =
      (Polynomial.C b : Polynomial (𝓞 H)) := by
  rw [fkL2_preimage]
  rfl

private theorem fkL2_gen (H : Type) [Field H] [NumberField H] :
    letI : Algebra (𝓞 H) (fkL2_chart H).left.unop :=
      (Scheme.Spec.preimage ((fkL2_chart H).hom ≫ (fkL2_line H).obj.hom)).unop.hom.toAlgebra
    Algebra.adjoin (𝓞 H) (({(Polynomial.X : Polynomial (𝓞 H))} :
      Finset (fkL2_chart H).left.unop) : Set (fkL2_chart H).left.unop) = ⊤ := by
  let : Algebra (𝓞 H) (fkL2_chart H).left.unop :=
    (Scheme.Spec.preimage ((fkL2_chart H).hom ≫ (fkL2_line H).obj.hom)).unop.hom.toAlgebra
  refine eq_top_iff.mpr fun p _ ↦ ?_
  let A := Algebra.adjoin (𝓞 H) (({(Polynomial.X : Polynomial (𝓞 H))} :
      Finset (fkL2_chart H).left.unop) : Set (fkL2_chart H).left.unop)
  have hX : (Polynomial.X : Polynomial (𝓞 H)) ∈ A.toSubring :=
    Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
  have hC (b : 𝓞 H) : (Polynomial.C b : Polynomial (𝓞 H)) ∈ A.toSubring := by
    rw [← fkL2_algebraMap H b]
    exact A.algebraMap_mem b
  have h (q : Polynomial (𝓞 H)) : q ∈ A.toSubring := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => exact A.toSubring.add_mem hp hq
    | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact A.toSubring.mul_mem (hC b) (A.toSubring.pow_mem hX n)
  exact h p

private def fkL2_presentation (H : Type) [Field H] [NumberField H] : Presentation (fkL2_line H) :=
  ⟨fkL2_chart H, {(Polynomial.X : Polynomial (𝓞 H))}, fkL2_gen H⟩

private def fkL2_gen₀ (H : Type) [Field H] [NumberField H] : (fkL2_presentation H).U :=
  ⟨(Polynomial.X : Polynomial (𝓞 H)), Finset.mem_singleton_self _⟩

private theorem fkL2_w {T : Scheme.{0}} {W W' : T.AffineEtale} (g : W' ⟶ W) :
    Spec.map g.left.unop ≫ W.hom = W'.hom := by simpa using g.w

private def fkL2_coordinate (H : Type) [Field H] [NumberField H] : GlobalFunction (fkL2_line H) where
  val P := (Scheme.Spec.preimage (X := P.Y.left)
    (Y := op (CommRingCat.of (Polynomial (𝓞 H)))) P.Y.hom).unop.hom Polynomial.X
  restrict {P Q} f := by
    have h : f.y.left ≫ Scheme.Spec.preimage (X := P.Y.left)
        (Y := op (CommRingCat.of (Polynomial (𝓞 H)))) P.Y.hom =
        Scheme.Spec.preimage (X := Q.Y.left)
          (Y := op (CommRingCat.of (Polynomial (𝓞 H)))) Q.Y.hom := by
      apply Scheme.Spec.map_injective
      refine (CategoryTheory.Functor.map_comp Scheme.Spec _ _).trans ?_
      refine (congrArg (Scheme.Spec.map f.y.left ≫ ·) (Functor.map_preimage Scheme.Spec _)).trans ?_
      exact (fkL2_w f.y).trans (Functor.map_preimage Scheme.Spec _).symm
    rw [← h]
    rfl

private theorem fkL2_coordinate_val (H : Type) [Field H] [NumberField H] :
    (fkL2_coordinate H).val (fkL2_presentation H) = (fkL2_presentation H).coord (fkL2_gen₀ H) := by
  have h : Scheme.Spec.preimage (X := (fkL2_chart H).left)
      (Y := op (CommRingCat.of (Polynomial (𝓞 H)))) (fkL2_chart H).hom = 𝟙 _ := by
    apply Scheme.Spec.map_injective
    exact (Functor.map_preimage Scheme.Spec _).trans
      (CategoryTheory.Functor.map_id Scheme.Spec _).symm
  exact congrArg (fun k ↦ k.unop.hom (Polynomial.X : Polynomial (𝓞 H))) h

private theorem fkL2_isLine (H : Type) [Field H] [NumberField H] :
    IsLinePresentation (fkL2_presentation H) (fkL2_gen₀ H) := by
  refine ⟨fun y ↦ Subtype.ext (Finset.mem_singleton.mp y.2), ?_⟩
  have h : ∀ p : Polynomial (𝓞 H),
      Polynomial.aeval (R := 𝓞 H) ((fkL2_presentation H).coord (fkL2_gen₀ H)) p =
        (show (fkL2_presentation H).ring from p) := by
    intro p
    let e : Polynomial (𝓞 H) →+* (fkL2_presentation H).ring := RingHom.id (Polynomial (𝓞 H))
    have he : (Polynomial.aeval (R := 𝓞 H)
        ((fkL2_presentation H).coord (fkL2_gen₀ H))).toRingHom = e := by
      refine Polynomial.ringHom_ext (fun b ↦ ?_) ?_
      · exact (Polynomial.aeval_C _ b).trans (fkL2_algebraMap H b)
      · exact Polynomial.aeval_X _
    exact DFunLike.congr_fun he p
  exact ⟨fun p q hpq ↦ (h p).symm.trans (hpq.trans (h q)), fun p ↦ ⟨p, h p⟩⟩

private theorem fkL2_lift_variable (H : Type) [Field H] [NumberField H] :
    presentationMap H (fkL2_presentation H).coord (MvPolynomial.X (fkL2_gen₀ H)) =
      (fkL2_coordinate H).val (fkL2_presentation H) := by
  rw [presentationMap, MvPolynomial.eval₂Hom_X', fkL2_coordinate_val]

section
variable {H : Type} [Field H] [NumberField H]
/-- The presentation map of a presentation is surjective. -/
private theorem fkL2_presentationMap_surjective {X : (smoothBSchemes H).FullSubcategory}
    (P : Presentation X) :
    Function.Surjective (presentationMap H P.coord) := by
  intro y
  have hy : y ∈ (⊤ : Subalgebra (𝓞 H) P.ring) := trivial
  have hgen : Algebra.adjoin (𝓞 H) (Set.range P.coord) = ⊤ := by
    have h := P.gen
    have hr : Set.range P.coord = ((P.U : Set P.Y.left.unop)) := by
      ext z
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
    rw [hr]
    exact h
  rw [← hgen, Algebra.adjoin_range_eq_range_aeval] at hy
  obtain ⟨p, hp⟩ := hy
  refine ⟨MvPolynomial.map PowerSeries.C p, ?_⟩
  rw [← hp, presentationMap, MvPolynomial.eval₂Hom_map_hom]
  simp only [MvPolynomial.coe_eval₂Hom]
  have hc : ((algebraMap (𝓞 H) P.ring).comp PowerSeries.constantCoeff).comp
      (PowerSeries.C (R := 𝓞 H)) = algebraMap (𝓞 H) P.ring := by
    ext b
    simp only [RingHom.comp_apply, PowerSeries.constantCoeff_C]
  rw [hc]
  rfl

end

open scoped Classical in
private theorem fkL2_lifts (H : Type) [Field H] [NumberField H] :
    ∃ f : PolynomialLifts (fkL2_coordinate H),
      f.poly (fkL2_presentation H) = MvPolynomial.X (fkL2_gen₀ H) := by
  let f : PolynomialLifts (fkL2_coordinate H) :=
    ⟨fun P ↦ (fkL2_presentationMap_surjective P ((fkL2_coordinate H).val P)).choose,
      fun P ↦ (fkL2_presentationMap_surjective P ((fkL2_coordinate H).val P)).choose_spec⟩
  refine ⟨⟨fun Q ↦ if h : Q = fkL2_presentation H then
      h ▸ (MvPolynomial.X (fkL2_gen₀ H)) else f.poly Q, fun Q ↦ ?_⟩, ?_⟩
  · by_cases h : Q = fkL2_presentation H
    · subst h
      rw [dite_eq_left rfl]
      exact fkL2_lift_variable H
    · rw [dite_eq_right h]
      exact f.lifts Q
  · exact dite_eq_left rfl


end ForkLineWitness

/-! #### Ingredients of the joint witness on the line

The lemmas below are the individual facts about the line used by `line_witness`; each is a precise
statement about the polynomial line over `ℚ`. -/

/-- The line has a usual presentation whose chart is the whole of `X` (the structure map `Y → X` is
an isomorphism), with the coordinate function `ξ` and a polynomial lift which is the variable. -/
theorem exists_linePresentation_iso (H : Type) [Field H] [NumberField H] :
    ∃ (X : (smoothBSchemes H).FullSubcategory) (P : Presentation X) (x : P.U)
      (ξ : GlobalFunction X) (f : PolynomialLifts ξ),
      IsIso P.Y.hom ∧ IsLinePresentation P x ∧ ξ.val P = P.coord x ∧
        f.poly P = MvPolynomial.X x := by
  obtain ⟨f, hf⟩ := fkL2_lifts H
  refine ⟨fkL2_line H, fkL2_presentation H, fkL2_gen₀ H, fkL2_coordinate H, f, ?_, fkL2_isLine H,
    fkL2_coordinate_val H, hf⟩
  exact (inferInstance : IsIso (𝟙 (Spec (CommRingCat.of (Polynomial (𝓞 H))))))


/-- There is a place of `ℚ` with residue field of two elements. -/
theorem exists_heightOne_absNorm_two :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal.absNorm = 2 := by
  have hn : Ideal.absNorm (Ideal.span {algebraMap ℤ (𝓞 ℚ) 2}) = 2 := by
    rw [Ideal.absNorm_span_singleton, Algebra.norm_algebraMap, RingOfIntegers.rank,
      Module.finrank_self]
    simp
  have hp : (Ideal.span {algebraMap ℤ (𝓞 ℚ) 2}).IsPrime := by
    apply Ideal.isPrime_of_irreducible_absNorm
    rw [hn]; exact Nat.prime_two
  have hb : Ideal.span {algebraMap ℤ (𝓞 ℚ) 2} ≠ ⊥ := by
    intro h
    rw [h] at hn
    simp at hn
  exact ⟨⟨_, hp, hb⟩, hn⟩

section
local notation "B₀" => 𝓞 ℚ
local notation "Series" => PowerSeries B₀
local notation "D" => TrivSqZeroExt ℚ ℚ
local notation "Pℚ[" ι "]" => MvPolynomial ι Series

private theorem sw339_43_orderTwo_test {ι : Type} (K : Ideal Pℚ[ι])
    (ev : Pℚ[ι] →ₐ[B₀] D)
    (hK : K ≤ (TrivSqZeroExt.kerIdeal ℚ ℚ).comap ev.toRingHom) :
    ∃ l : TensorProduct B₀ (Pℚ[ι] ⧸ K ^ 2) ℚ →ₐ[B₀] D,
      ∀ z : Pℚ[ι], l (Algebra.TensorProduct.includeLeftRingHom (R := B₀) (B := ℚ)
        (Ideal.Quotient.mk (K ^ 2) z)) = ev z := by
  have hk : K ^ 2 ≤ RingHom.ker ev.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap] at hK
    apply (Ideal.map_le_iff_le_comap).mp
    rw [Ideal.map_pow]
    rw [← TrivSqZeroExt.kerIdeal_sq ℚ ℚ, pow_two, pow_two]
    exact Ideal.mul_mono hK hK
  let q := Ideal.Quotient.liftₐ (K ^ 2) ev fun z hz ↦ hk hz
  let i := Algebra.ofId ℚ D
  let l := Algebra.TensorProduct.lift i q (fun _ _ ↦ Commute.all _ _)
  refine ⟨(l.restrictScalars B₀).comp (Algebra.TensorProduct.comm B₀ _ ℚ).toAlgHom, fun z ↦ ?_⟩
  change l ((Algebra.TensorProduct.comm B₀ _ ℚ) (Ideal.Quotient.mk (K ^ 2) z ⊗ₜ[B₀] 1)) = ev z
  rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

private theorem sw339_43_line_test
    {X : (smoothBSchemes ℚ).FullSubcategory} (P : Presentation X) (x : P.U)
    (hx : IsLinePresentation P x) :
    ∃ l : TensorProduct B₀ (Pℚ[Fin 2 × P.U] ⧸ vertexIdeal (H := ℚ) P.coord 1 ^ 2) ℚ →ₐ[B₀] D,
      l (Algebra.TensorProduct.includeLeftRingHom (R := B₀) (B := ℚ)
        (Ideal.Quotient.mk (vertexIdeal (H := ℚ) P.coord 1 ^ 2)
          (MvPolynomial.X (1, x) ^ 2 - MvPolynomial.X (0, x) ^ 2))) ≠ 0 := by
  classical
  let e := AlgEquiv.ofBijective (Polynomial.aeval (R := B₀) (P.coord x)) hx.2
  let atOne : P.ring →ₐ[B₀] ℚ := (Polynomial.aeval (R := B₀) (1 : ℚ)).comp e.symm.toAlgHom
  have hOne : ∀ y, atOne (P.coord y) = 1 := by
    intro y
    rw [hx.1 y, ← Polynomial.aeval_X (R := B₀) (P.coord x)]
    exact (congrArg (Polynomial.aeval (R := B₀) (1 : ℚ)) (e.symm_apply_apply Polynomial.X)).trans
      (Polynomial.aeval_X _)
  let vars : Fin 2 × P.U → D := fun p ↦ if p.1 = 0 then 1 else 1 + TrivSqZeroExt.inr 1
  let ev₀ := presentationMap ℚ vars
  let ev : Pℚ[Fin 2 × P.U] →ₐ[B₀] D :=
    { ev₀ with
      commutes' := fun b ↦ by
        change ev₀ (MvPolynomial.C (PowerSeries.C b)) = algebraMap B₀ D b
        simp only [ev₀, presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          PowerSeries.constantCoeff_C] }
  let fst := TrivSqZeroExt.fstHom ℚ ℚ ℚ
  have h : fst.toRingHom.comp ev.toRingHom =
      atOne.toRingHom.comp (presentationMap ℚ (fun p : Fin 2 × P.U ↦ P.coord p.2)) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      change fst (ev₀ (MvPolynomial.C s)) = atOne (presentationMap ℚ _ (MvPolynomial.C s))
      simp only [ev₀, presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.commutes]
      exact ((fst.restrictScalars B₀).commutes _)
    · intro p
      change fst (presentationMap ℚ vars (MvPolynomial.X p)) =
        atOne (presentationMap ℚ (fun p : Fin 2 × P.U ↦ P.coord p.2) (MvPolynomial.X p))
      simp only [presentationMap, MvPolynomial.eval₂Hom_X', hOne]
      by_cases hp : p.1 = 0
      · simp only [vars, hp, ite_true, map_one]
      · simp only [vars, hp, ite_false, map_add, map_one, fst, TrivSqZeroExt.fstHom_apply,
          TrivSqZeroExt.fst_inr, add_zero]
  obtain ⟨l, hl⟩ := sw339_43_orderTwo_test (vertexIdeal (H := ℚ) P.coord 1) ev (fun z hz ↦ by
    change fst (ev z) = 0
    change presentationMap ℚ (fun p : Fin 2 × P.U ↦ P.coord p.2) z = 0 at hz
    exact (DFunLike.congr_fun h z).trans (by rw [RingHom.comp_apply, hz, map_zero]))
  refine ⟨l, ?_⟩
  rw [hl, map_sub, map_pow, map_pow]
  have he (j : Fin 2) : ev (MvPolynomial.X (j, x)) = vars (j, x) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [he, he]
  intro hz
  have hfalse := congrArg TrivSqZeroExt.snd hz
  norm_num [vars, pow_two, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
    TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one] at hfalse

private theorem sw339_43_tensor_ne_zero {A A' N : Type} [CommRing A] [CommRing A']
    [AddCommGroup N] [Module A N] (p : A →+* A') (l : N →ₗ[A] A) {m : N} (hm : l m = 1)
    {a : A'} (ha : a ≠ 0) : VertexTensor.tmul p a m ≠ 0 := by
  let β : A' →+ N →+ A' :=
    AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (fun m ↦ p (l m) * a)
      fun m n ↦ by rw [map_add, map_add, add_mul])
      fun a b ↦ AddMonoidHom.ext fun m ↦ mul_add _ _ _
  have hb (b : A) (a : A') (n : N) : β (p b • a) n = β a (b • n) := by
    change p (l n) * (p b * a) = p (l (b • n)) * a
    rw [map_smul, smul_eq_mul, map_mul, mul_left_comm, mul_assoc]
  intro h
  have eq := congrArg (VertexTensor.lift p β hb) h
  rw [VertexTensor.lift_tmul, map_zero] at eq
  apply ha
  change p (l m) * a = 0 at eq
  simpa only [hm, map_one, one_mul] using eq


private theorem sw339_43_vertexFraction_ne_zero {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) {X : (smoothBSchemes ℚ).FullSubcategory}
    {ξ : GlobalFunction X} (f : PolynomialLifts ξ)
    {v : HeightOneSpectrum B₀} (hv : v.asIdeal.absNorm = 2) (P : Presentation X) (x : P.U)
    (hx : IsLinePresentation P x) (hf : f.poly P = MvPolynomial.X x) :
    P.toRing M 1 2 (vertexFraction M f v P) ≠ 0 := by
  let K := vertexIdeal (H := ℚ) P.coord 1
  let e := evalOrderMap M K (vertexIdeal_mem_h P.coord 1) 2
  obtain ⟨l, hl⟩ := sw339_43_line_test P x hx
  intro hz
  have hzK : vertexFraction M f v P ∈ RingHom.ker (P.toRing M 1 2) := hz
  rw [(P.toRing_surjective_ker M 1 2).2] at hzK
  have he : e (vertexFraction M f v P) = 0 := Ideal.mul_le_right hzK
  have h := congrArg e (vertexFraction_line M (f := f) v P x hf)
  rw [map_mul, he, mul_zero, hv, evalOrderMap_algebraMap] at h
  exact hl ((congrArg l h.symm).trans (map_zero _))

end

/-- Paper: Complete Example III.4.3.4.4, p. 333. At the place of norm `2` of `ℚ`, with `π_p = p`, the
extension of the structure crystal by itself has a nonzero connection on the second basis vector at
order `r = 2`: the entry `(Y^2 - X^2) / (2 - h)` survives modulo `2 - h`, so `m_1` is not horizontal
already on the usual presentation of the line. -/
theorem unipotentExtension_conn_ne_zero {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (_hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ))
    {X : (smoothBSchemes ℚ).FullSubcategory} {ξ : GlobalFunction X} (f : PolynomialLifts ξ)
    {v : HeightOneSpectrum (𝓞 ℚ)} (_hv : v.asIdeal.absNorm = 2) (C : UnipotentExtension M f v)
    (P : Presentation X) (x : P.U) (_hx : IsLinePresentation P x) (_hξ : ξ.val P = P.coord x)
    (_hf : f.poly P = MvPolynomial.X x) :
    C.system.conn (P.index 2) (C.basis P 2 1) ≠ 0 := by
  obtain ⟨a, ha, hconn⟩ := C.conn_one P 2
  intro h
  rw [hconn] at h
  have he := congrArg (ConnTarget.toPullback C.system.N (P.index 2)) h
  rw [ConnTarget.toPullback_tmul, map_zero (ConnTarget.toPullback C.system.N (P.index 2))] at he
  have hc₀ : (C.basis P 2).coord 0 (C.basis P 2 0) = 1 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have ha₀ : a.val ≠ 0 := by
    rw [ha]
    exact sw339_43_vertexFraction_ne_zero M f _hv P x _hx _hf
  exact sw339_43_tensor_ne_zero (vertexMap M (P.index 2) 1 0).toRingHom
    ((C.basis P 2).coord 0) hc₀ ha₀ he

section

open scoped TensorProduct

local notation "B₀" => 𝓞 ℚ
local notation "S₀" => PowerSeries B₀

private theorem sw339_43_vertex_presentation_surjective
    {X : (smoothBSchemes ℚ).FullSubcategory} (P : Presentation X) (a : ℕ) :
    Function.Surjective (presentationMap ℚ (fun p : Fin (a + 1) × P.U ↦ P.coord p.2)) := by
  intro z
  obtain ⟨p, hp⟩ := fkL2_presentationMap_surjective P z
  refine ⟨MvPolynomial.rename (fun x ↦ (0, x)) p, ?_⟩
  simpa only [presentationMap, MvPolynomial.eval₂Hom_rename, Function.comp_def] using hp

private theorem sw339_43_integral_augmentation {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) {ι R : Type} [Finite ι]
    [CommRing R] [Algebra B₀ R] (u : ι → R)
    (hs : Algebra.Smooth B₀ R) (hu : Function.Surjective (presentationMap ℚ u)) (r : ℕ+) :
    let K := RingHom.ker (presentationMap ℚ u)
    let E := adamsEnvelope M K
    ∃ f : E →+* R,
      f.comp (algebraMap (MvPolynomial ι S₀) E) = presentationMap ℚ u ∧
      hFactorialFiltration M K (presentationMap_ker_mem_h (H := ℚ) u) r ≤ RingHom.ker f := by
  intro K E
  let v := presentationMap ℚ u
  let v₀ : MvPolynomial ι S₀ →ₐ[B₀] R :=
    { v with
      commutes' := fun b ↦ by
        change v (MvPolynomial.C (PowerSeries.C b)) = algebraMap B₀ R b
        simp only [v, presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          PowerSeries.constantCoeff_C] }
  have hv : ∀ z ∈ Ideal.span {MvPolynomial.C (PowerSeries.X : S₀)}, v₀ z = 0 :=
    fun z hz ↦ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (presentationMap_ker_mem_h (H := ℚ) u)) :
      Ideal.span {MvPolynomial.C PowerSeries.X} ≤ K) hz
  let π : specialFibrePoly ℚ ι →ₐ[B₀] R := Ideal.Quotient.liftₐ _ v₀ hv
  have hπ (z) : π (toSpecialFibrePoly ℚ ι z) = v z := by rfl
  have hJ : specialFibreIdeal K ≤ RingHom.ker π.toRingHom := by
    rw [specialFibreIdeal, Ideal.map_le_iff_le_comap]
    intro z hz
    exact (hπ z).trans hz
  let C := TensorProduct B₀ R ℚ
  let j : R →ₐ[B₀] C := Algebra.TensorProduct.includeLeft
  let l : specialFibrePoly ℚ ι →ₐ[B₀] TensorProduct B₀ (specialFibrePoly ℚ ι) ℚ :=
    Algebra.TensorProduct.includeLeft
  let τ := Algebra.TensorProduct.map π (AlgHom.id B₀ ℚ)
  have ht (z) : τ (l z) = j (π z) := by
    change Algebra.TensorProduct.map π (AlgHom.id B₀ ℚ) (z ⊗ₜ[B₀] (1 : ℚ)) =
      π z ⊗ₜ[B₀] (1 : ℚ)
    rw [Algebra.TensorProduct.map_tmul, map_one]
  have hJn : (specialFibreIdeal K ^ (r : ℕ)).map l.toRingHom ≤ RingHom.ker τ.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    have h : specialFibreIdeal K ≤ (RingHom.ker τ.toRingHom).comap l.toRingHom := by
      intro z hz
      exact (ht z).trans ((congrArg j (hJ hz : π z = 0)).trans (map_zero j))
    exact (Ideal.pow_le_self r.ne_zero).trans h
  let ρ := toSpecialFibreEnvelope M K
  let ra := specialFibreToRat M K
  let a : E →+* C := τ.toRingHom.comp (ra.comp ρ)
  -- The divided generators evaluate to zero, and polynomial evaluations lie in the integral ring.
  have ha (z : E) : a z ∈ j.range := by
    change τ (ra (ρ z)) ∈ j.range
    have hrange : ra (ρ z) ∈ ramifiedPDEnvelope M (specialFibreIdeal K) := by
      rw [← SetLike.mem_coe, ← specialFibreToRat_range M hs u hu]
      exact ⟨ρ z, rfl⟩
    suffices ∀ w ∈ ramifiedPDEnvelope M (specialFibreIdeal K), τ w ∈ j.range from this _ hrange
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨p, hp, n, hn, rfl⟩ := hw
      change Algebra.TensorProduct.map π (AlgHom.id B₀ ℚ) (_ ⊗ₜ[B₀] _) ∈ j.range
      have hp₀ : π p = 0 := hJ hp
      rw [Algebra.TensorProduct.map_tmul, map_pow, hp₀,
        zero_pow (Nat.ne_of_gt hn), TensorProduct.zero_tmul]
      exact j.range.zero_mem
    | algebraMap p => exact ⟨π p, (ht p).symm⟩
    | add x y _ _ hx hy => rw [map_add]; exact j.range.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact j.range.mul_mem hx hy
  have : Module.Flat B₀ R := Algebra.Smooth.flat B₀ R
  let e := AlgEquiv.ofInjective j
    (Algebra.TensorProduct.includeLeft_injective (IsFractionRing.injective B₀ ℚ))
  let f : E →+* R := e.symm.toRingHom.comp (a.codRestrict j.range.toSubring ha)
  have hf (z : E) : j (f z) = a z :=
    congrArg Subtype.val (e.apply_symm_apply (⟨a z, ha z⟩ : j.range))
  refine ⟨f, RingHom.ext fun z ↦ e.injective (Subtype.ext ?_), fun z hz ↦ ?_⟩
  · change j (f (algebraMap (MvPolynomial ι S₀) E z)) = j (v z)
    rw [hf]
    change τ (ra (ρ (algebraMap (MvPolynomial ι S₀) E z))) = j (v z)
    rw [← RingHom.comp_apply ρ, ← polyToSpecialFibreEnvelope_comp,
      RingHom.comp_apply, ← RingHom.comp_apply ra, specialFibreToRat_comp]
    exact (ht (toSpecialFibrePoly ℚ ι z)).trans (congrArg j (hπ z))
  · have hc := (hFactorialFiltration_cofinal M hs u hu r.val r.pos).2
    have hz' : ρ z ∈ (specialFactorialSystem M K).level r := hc (Ideal.mem_map_of_mem _ hz)
    rw [specialFactorialSystem_level] at hz'
    have ho : ρ z ∈ specialOrderIdeal M K r := Ideal.mul_le_right hz'
    have ha₀ : a z = 0 := hJn ho
    exact e.injective (Subtype.ext ((hf z).trans (ha₀.trans (map_zero j).symm)))

private theorem sw339_43_presentation_smooth
    {X : (smoothBSchemes ℚ).FullSubcategory} (P : Presentation X) : Algebra.Smooth B₀ P.ring := by
  let : Etale P.Y.hom := P.Y.prop
  let : Smooth X.obj.hom := X.property
  let a : CommRingCat.of B₀ ⟶ P.Y.left.unop := (Scheme.Spec.preimage (P.Y.hom ≫ X.obj.hom)).unop
  have ha : Spec.map a = P.Y.hom ≫ X.obj.hom :=
    Functor.map_preimage Scheme.Spec (P.Y.hom ≫ X.obj.hom)
  have h : Smooth (Spec.map a) := ha.symm ▸ (inferInstance : Smooth (P.Y.hom ≫ X.obj.hom))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h

private theorem sw339_43_chart_sections_scalar
    {X : (smoothBSchemes ℚ).FullSubcategory} (P : Presentation X)
    (y : X.obj.left ⟶ Scheme.Spec.obj P.Y.left) (hy : y ≫ P.Y.hom = 𝟙 _) (b : B₀) :
    y.appTop.hom ((Scheme.ΓSpecIso P.Y.left.unop).inv.hom (algebraMap B₀ P.ring b)) =
      overSpecBAlgMap (T := X.obj) ⊤ b := by
  let a : CommRingCat.of B₀ ⟶ P.Y.left.unop := (Scheme.Spec.preimage (P.Y.hom ≫ X.obj.hom)).unop
  have e : a ≫ (Scheme.ΓSpecIso _).inv ≫ y.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of B₀)).inv ≫ X.obj.hom.appTop := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc, ← Scheme.Hom.comp_appTop]
    have ha : Spec.map a = P.Y.hom ≫ X.obj.hom :=
      Functor.map_preimage Scheme.Spec (P.Y.hom ≫ X.obj.hom)
    have hy' : y ≫ Spec.map a = X.obj.hom :=
      (congrArg (y ≫ ·) ha).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ X.obj.hom) hy).trans (Category.id_comp _)))
    exact congrArg (fun f ↦ (Scheme.ΓSpecIso (CommRingCat.of B₀)).inv ≫ f.appTop) hy'
  have ha' : a.hom b = algebraMap B₀ P.ring b := by rfl
  have htop : X.obj.hom.appLE ⊤ ⊤ le_rfl = X.obj.hom.appTop :=
    Scheme.Hom.appLE_eq_app X.obj.hom
  exact (congrArg (fun x ↦ y.appTop.hom ((Scheme.ΓSpecIso P.Y.left.unop).inv.hom x)) ha'.symm).trans
    ((congrArg (fun k ↦ k.hom b) e).trans
      (congrArg (fun k ↦ k.hom ((Scheme.ΓSpecIso (CommRingCat.of B₀)).inv.hom b)) htop.symm))

private theorem sw339_43_map_divided_relation {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) {ι R : Type} [CommRing R] [Algebra B₀ R]
    {K : Ideal (MvPolynomial ι S₀)} (f : adamsEnvelope M K →+* R)
    (hconst : ∀ s : S₀, f (algebraMap S₀ (adamsEnvelope M K) s) =
      algebraMap B₀ R s.constantCoeff)
    {n : ℕ} {z : MvPolynomial ι S₀} {w w' : adamsEnvelope M K}
    (hz : f (algebraMap (MvPolynomial ι S₀) (adamsEnvelope M K) z) = 0)
    (hw : algebraMap S₀ _ (PowerSeries.C (scalarFactorial M n)) * w =
      algebraMap (MvPolynomial ι S₀) _ z ^ n + algebraMap S₀ _ PowerSeries.X * w') :
    algebraMap B₀ R (scalarFactorial M n) * f w = (0 : R) ^ n := by
  have hfEq := (map_mul f _ _).symm.trans
    ((congrArg (fun x : adamsEnvelope M K ↦ f x) hw).trans (map_add f _ _))
  have hleft := (hconst (PowerSeries.C (scalarFactorial M n))).trans
    (congrArg (algebraMap B₀ R) (PowerSeries.constantCoeff_C _))
  have hright := (hconst PowerSeries.X).trans
    ((congrArg (algebraMap B₀ R) PowerSeries.constantCoeff_X).trans (map_zero _))
  have hsum := (congrArg₂ (· + ·) ((map_pow f _ _).trans (congrArg (· ^ n) hz))
    ((map_mul f _ _).trans (congrArg (· * f w') hright))).trans
      ((congrArg ((0 : R) ^ n + ·) (zero_mul _)).trans (add_zero _))
  exact (congrArg (· * f w) hleft.symm).trans (hfEq.trans hsum)

/-- The trivial thickening `X ↪ X` carries lifts of the generators at every order, when the chart is
the whole of `X`. -/
theorem thickeningLift_trivial_nonempty {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) {X : (smoothBSchemes ℚ).FullSubcategory} (P : Presentation X)
    (_hY : IsIso P.Y.hom) (r : ℕ+) (a : ℕ) :
    Nonempty (ThickeningLift M (trivialRamifiedCrisObj M X.obj) P r a) := by
  let u : Fin (a + 1) × P.U → P.ring := fun p ↦ P.coord p.2
  have hu : Function.Surjective (presentationMap ℚ u) :=
    sw339_43_vertex_presentation_surjective P a
  have hsm := sw339_43_presentation_smooth P
  obtain ⟨f, hf, hker⟩ := sw339_43_integral_augmentation M u hsm hu r
  let K := vertexIdeal (H := ℚ) P.coord a
  let E := adamsEnvelope M K
  let φ : E →+* ringAt M (P.index r) a := P.toRing M a r
  have hk : RingHom.ker φ ≤ RingHom.ker f := (P.toRing_surjective_ker M a r).2.le.trans hker
  let q := φ.liftOfSurjective (P.toRing_surjective_ker M a r).1 ⟨f, hk⟩
  have hq (z : E) : q (φ z) = f z := φ.liftOfSurjective_comp_apply _ _ z
  let y : X.obj.left ⟶ Scheme.Spec.obj P.Y.left := inv P.Y.hom
  have hy : y ≫ P.Y.hom = 𝟙 _ := IsIso.inv_hom_id _
  let Γy := (Scheme.ΓSpecIso P.Y.left.unop).inv ≫ y.appTop
  have hfpoly (p : MvPolynomial (Fin (a + 1) × P.U) S₀) :
      f (algebraMap (MvPolynomial (Fin (a + 1) × P.U) S₀) E p) = presentationMap ℚ u p :=
    DFunLike.congr_fun hf p
  have hconst (s : S₀) : f (algebraMap S₀ E s) = algebraMap B₀ P.ring s.constantCoeff := by
    exact (hfpoly (MvPolynomial.C s)).trans (MvPolynomial.eval₂Hom_C _ _ _)
  have hφ (s : S₀) : φ (algebraMap S₀ E s) = algebraMap S₀ (ringAt M (P.index r) a) s := by
    rw [show φ _ = P.toRing M a r (algebraMap S₀ E s) from rfl, P.toRing_def]
    exact (deformationChartRingEquiv M ((P.index r).chart ⦋a⦌)).commutes s
  refine ⟨⟨y, hy, Γy.hom.comp q, ?_, ?_, ?_⟩⟩
  · intro s
    exact (congrArg (Γy.hom.comp q) (hφ s).symm).trans
      ((congrArg Γy.hom ((hq _).trans (hconst s))).trans
        (sw339_43_chart_sections_scalar P y hy _))
  · intro j x
    let var := MvPolynomial.X (R := S₀) (j, x)
    have hv : presentationMap ℚ u var = P.coord x := MvPolynomial.eval₂Hom_X' _ _ _
    have hi : (𝟙 X.obj.left : X.obj.left ⟶ X.obj.left).appTop = 𝟙 _ :=
      Scheme.Hom.id_appTop
    change (𝟙 X.obj.left : X.obj.left ⟶ X.obj.left).appTop.hom
      (Γy.hom (q (φ (algebraMap _ E var)))) = Γy.hom (P.coord x)
    exact (congrArg (fun k : Γ(X.obj.left, ⊤) ⟶ Γ(X.obj.left, ⊤) ↦
      k.hom (Γy.hom (q (φ (algebraMap _ E var))))) hi).trans
      (congrArg Γy.hom ((hq _).trans ((hfpoly var).trans hv)))
  · intro n z hz w w' hw
    have hz' : presentationMap ℚ u z = 0 := hz
    have hw' := sw339_43_map_divided_relation M f hconst ((hfpoly z).trans hz') hw
    let T := trivialRamifiedCrisObj M X.obj
    let : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
    change Γy.hom (q (φ w)) = (T.dpow ⊤).dpow n (Γy.hom (q (φ _)))
    have hg₀ : Γy.hom (0 : P.ring) = 0 := map_zero Γy.hom
    rw [hq, hq, hfpoly, hz', hg₀]
    have hz₀ : (0 : Γ(T.T.left, ⊤)) ∈ RingHom.ker (T.i.app ⊤).hom := Ideal.zero_mem _
    cases n with
    | zero =>
      rw [scalarFactorial_zero, map_one (algebraMap B₀ P.ring), one_mul, pow_zero] at hw'
      exact (congrArg Γy.hom hw').trans ((map_one Γy.hom).trans
        ((T.dpow ⊤).dpow_zero hz₀).symm)
    | succ n =>
      rw [zero_pow (Nat.succ_ne_zero n)] at hw'
      let : Module.Flat B₀ P.ring := Algebra.Smooth.flat B₀ P.ring
      have hw₀ : f w = 0 := (smul_eq_zero_iff_right (scalarFactorial_ne_zero M (n + 1))).mp
        ((Algebra.smul_def _ _).trans hw')
      have h := (T.dpow ⊤).dpow_mul (n := n + 1) (a := 0) hz₀
      have hp : (T.dpow ⊤).dpow (n + 1) 0 = 0 := by
        simpa only [zero_mul, zero_pow (Nat.succ_ne_zero n)] using h
      exact (congrArg Γy.hom hw₀).trans (hg₀.trans hp.symm)

end

section FkCReflHelpers

variable {M}
variable {X : (smoothBSchemes H).FullSubcategory}
variable {P : Presentation X} {N : VertexModules M X}

private theorem fkC2_towerSum_reindex {V : ℕ+ → Type} [∀ r, AddCommGroup (V r)] {J K : Type}
    (e : J ≃ K) {x : K → ∀ r, V r} {x' : J → ∀ r, V r} {y : ∀ r, V r}
    (hx : ∀ j r, x' j r = x (e j) r) (h : HasTowerSum x' y) : HasTowerSum x y := by
  classical
  intro r
  obtain ⟨s, hs, hy⟩ := h r
  refine ⟨s.map e.toEmbedding, fun k hk ↦ ?_, ?_⟩
  · have := hs (e.symm k) fun hm ↦ hk (Finset.mem_map.mpr ⟨_, hm, e.apply_symm_apply k⟩)
    rw [hx, e.apply_symm_apply] at this
    exact this
  · rw [hy, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ hx j r

private theorem fkC2_seriesTerm_one (W : DividedBasis M)
    (m : (Fin 1 → P.U → ℕ) → completedModule P N) (ν : Fin 1 → P.U → ℕ) (r : ℕ+) :
    seriesTerm W 1 m ν r = taylorTerm W (ν 0) (m ν) r := by
  rw [seriesTerm, taylorTerm, successiveElement, Fin.prod_univ_one]
  rfl

private theorem fkC2_successiveDegree_one {ι : Type} [Fintype ι] (ν : Fin 1 → ι → ℕ) :
    ∑ l, totalDegree (ν l) = totalDegree (ν 0) := Fin.sum_univ_one _

/-- The Taylor series of a decaying family converges. -/
private theorem fkC2_taylor_converges (W : DividedBasis M) (hN : IsProjectiveCartesian M X N)
    (m : (P.U → ℕ) → completedModule P N) (hm : Decays totalDegree m) :
    ∃ z : completedPullback P N 1, HasTowerSum (fun ν ↦ taylorTerm W ν (m ν)) z.val := by
  obtain ⟨z, hz, _⟩ := series_converges W hN 1 (fun ν ↦ m (ν 0)) fun r ↦ by
    obtain ⟨l, hl⟩ := hm r
    exact ⟨l, fun ν hν ↦ hl (ν 0) (hν.trans_eq (fkC2_successiveDegree_one ν))⟩
  exact ⟨z, fkC2_towerSum_reindex (Equiv.funUnique (Fin 1) (P.U → ℕ))
    (fun ν r ↦ fkC2_seriesTerm_one W _ ν r) hz⟩

end FkCReflHelpers

/-- A system of operators has the same Taylor series as itself, under the identity: the series
converge. -/
theorem haveSameTaylorSeries_refl {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    {M : IntegralModel c} {X : (smoothBSchemes ℚ).FullSubcategory} {W : DividedBasis M}
    (D : OperatorSystem X W) : HaveSameTaylorSeries D D (𝟙 D.N) := by
  intro P m
  obtain ⟨z, hz⟩ := fkC2_taylor_converges W D.projective (fun ν ↦ D.op P ν m) (D.quasiNilpotent P m)
  refine ⟨z, ?_, ?_⟩
  · simp only [completedMap_id]
    exact hz
  · simp only [completedMap_id]
    exact hz

section
variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes ℚ).FullSubcategory}

local notation "S₀" => PowerSeries (𝓞 ℚ)
local notation "𝒪" => PresheafOfModules.unit (siteRings M X ⋙ forget₂ _ RingCat)

private def sw339_43_valueIso {N N' : VertexModules M X} (e : N ≅ N') (i : ConnIndex X) :
    Value N i ≃ₗ[ringAt M i 0] Value N' i :=
  LinearEquiv.ofLinearMap (Value.map e.hom i) (Value.map e.inv i)
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, ← Value.map_comp_apply, Iso.inv_hom_id, Value.map_id_apply]
      rfl)
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, ← Value.map_comp_apply, Iso.hom_inv_id, Value.map_id_apply]
      rfl)

private def sw339_43_chartRingEquiv (i : ConnIndex X) :
    ringAt M i 0 ≃+* (siteRings M X).obj (op (wholeChart (i.chart ⦋0⦌))) :=
  RingEquiv.ofBijective ((chartRingsToSite M X).app (op (i.chart ⦋0⦌))).hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso
      (CommRingCat.of (ringAt M i 0))).inv)

private def sw339_43_unitBasis {N : VertexModules M X}
    (e : N ≅ (evaluation M X).obj 𝒪) (i : ConnIndex X) :
    Value N i ≃ₗ[ringAt M i 0] ringAt M i 0 :=
  (sw339_43_valueIso e i).trans
    { toAddEquiv := (evaluationEquiv 𝒪 i).trans (sw339_43_chartRingEquiv (M := M) i).symm.toAddEquiv
      map_smul' := fun b m ↦ by
        let q := sw339_43_chartRingEquiv (M := M) i
        change q.symm (evaluationEquiv 𝒪 i (b • m)) = b * q.symm (evaluationEquiv 𝒪 i m)
        let v : (siteRings M X).obj (op (wholeChart (i.chart ⦋0⦌))) := evaluationEquiv 𝒪 i m
        have hv : evaluationEquiv 𝒪 i (b • m) = q b * v := evaluationEquiv_smul 𝒪 i b m
        rw [hv, map_mul, q.symm_apply_apply] }

private theorem sw339_43_unitBasis_apply {N : VertexModules M X}
    (e : N ≅ (evaluation M X).obj 𝒪) (i : ConnIndex X) (x : Value N i) :
    evaluationEquiv 𝒪 i (Value.map e.hom i x) =
      sw339_43_chartRingEquiv (M := M) i (sw339_43_unitBasis e i x) :=
  ((sw339_43_chartRingEquiv (M := M) i).apply_symm_apply _).symm

private theorem sw339_43_unitBasis_generator {N : VertexModules M X}
    (e : N ≅ (evaluation M X).obj 𝒪) (i : ConnIndex X) :
    evaluationEquiv 𝒪 i (Value.map e.hom i ((sw339_43_unitBasis e i).symm 1)) =
      (1 : (siteRings M X).obj (op (wholeChart (i.chart ⦋0⦌)))) := by
  rw [sw339_43_unitBasis_apply, LinearEquiv.apply_symm_apply, map_one]

private theorem sw339_43_unitBasis_compatible {N : VertexModules M X}
    (e : N ≅ (evaluation M X).obj 𝒪) {i i' : ConnIndex X} (f : i' ⟶ i) :
    Value.change N f ((sw339_43_unitBasis e i).symm 1) = (sw339_43_unitBasis e i').symm 1 := by
  apply (sw339_43_valueIso e i').injective
  apply (evaluationEquiv 𝒪 i').injective
  change evaluationEquiv 𝒪 i' (Value.map e.hom i' (Value.change N f _)) =
    evaluationEquiv 𝒪 i' (Value.map e.hom i' ((sw339_43_unitBasis e i').symm 1))
  rw [Value.map_change, evaluationEquiv_change, sw339_43_unitBasis_generator,
    sw339_43_unitBasis_generator]
  exact PresheafOfModules.unit_map_one _ _

private theorem sw339_43_basis_smul_one {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (e : V ≃ₗ[A] A) (b : A) :
    b • e.symm 1 = e.symm b := by
  rw [← map_smul, smul_eq_mul, mul_one]

private theorem sw339_43_completed_basis {N : VertexModules M X} (P : Presentation X)
    (e : (r : ℕ+) → Value N (P.index r) ≃ₗ[ringAt M (P.index r) 0] ringAt M (P.index r) 0)
    (m : completedModule P N) (hm : ∀ r, m.val r = (e r).symm 1) :
    Function.Bijective (fun b : completedRing M P 0 ↦ b • m) := by
  have he (r : ℕ+) (b : ringAt M (P.index r) 0) : (e r) (b • m.val r) = b := by
    rw [hm, sw339_43_basis_smul_one, LinearEquiv.apply_symm_apply]
  constructor
  · intro a b hab
    apply Subtype.ext
    funext r
    have hr := congrArg (fun z : completedModule P N ↦ (e r) (z.val r)) hab
    simpa only [completed_smul_val, he] using hr
  · intro z
    let b : completedRing M P 0 := ⟨fun r ↦ e r (z.val r), fun r' r h ↦ by
      have hz (r : ℕ+) : z.val r = (e r) (z.val r) • m.val r := by
        rw [hm, sw339_43_basis_smul_one, LinearEquiv.symm_apply_apply]
      have hc := z.property h
      rw [hz r, (Value.change N _).map_smulₛₗ, m.property h] at hc
      exact (he r' _).symm.trans (congrArg (e r') hc)⟩
    refine ⟨b, Subtype.ext (funext fun r ↦ (e r).injective ?_)⟩
    exact he r _

private theorem sw339_43_connTarget_generated {N : VertexModules M X}
    (i : ConnIndex X) (e : Value N i ≃ₗ[ringAt M i 0] ringAt M i 0)
    (z : ConnTarget N i) :
    ∃ b : diagonalIdeal M i, z = ConnTarget.tmul b (e.symm 1) := by
  induction z using VertexTensor.inductionOn with
  | tmul b x =>
    let p := (vertexMap M i 1 0).toRingHom
    have hx : x = e x • e.symm 1 :=
      (e.symm_apply_apply x).symm.trans (sw339_43_basis_smul_one e (e x)).symm
    refine ⟨p (e x) • b, (congrArg (VertexTensor.tmul p b) hx).trans ?_⟩
    exact VertexTensor.tmul_smul p _ _ _
  | add z w hz hw =>
    obtain ⟨a, ha⟩ := hz
    obtain ⟨b, hb⟩ := hw
    refine ⟨a + b, (congrArg₂ (· + ·) ha hb).trans ?_⟩
    exact (VertexTensor.add_tmul _ _ _ _).symm

private theorem sw339_43_structure_horizontal (A : ConnSystem M X)
    (j : A.N ≅ (evaluation M X).obj 𝒪) (hj : IsDifferenceConnection 𝒪 A j.hom)
    (i : ConnIndex X) :
    A.conn i ((sw339_43_unitBasis j i).symm 1) = 0 := by
  let m := (sw339_43_unitBasis j i).symm 1
  obtain ⟨a, ha⟩ := sw339_43_connTarget_generated i (sw339_43_unitBasis j i) (A.conn i m)
  have hSection (k : Fin 2) :
      vertexSection 𝒪 i k (Value.map j.hom i m) =
        (1 : (siteRings M X).obj (op (wholeChart (i.chart ⦋1⦌)))) := by
    rw [vertexSection_apply, sw339_43_unitBasis_generator]
    exact PresheafOfModules.unit_map_one _ _
  have hsum : A.conn i m = ∑ _ : Fin 1, ConnTarget.tmul a m :=
    ha.trans (Fin.sum_univ_one (fun _ : Fin 1 ↦ ConnTarget.tmul a m)).symm
  have h := hj i m (fun _ : Fin 1 ↦ a) (fun _ ↦ m) hsum
  rw [hSection 1, hSection 0, Fin.sum_univ_one] at h
  have hz : edgeFunction (M := M) i a.val = 0 := by
    have h' : (1 : (siteRings M X).obj (op (wholeChart (i.chart ⦋1⦌)))) =
        1 + edgeFunction i a.val * 1 := h
    rw [mul_one] at h'
    exact (add_left_cancel ((add_zero _).trans h')).symm
  have hinj : Function.Injective (edgeFunction (M := M) i) :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso
      (CommRingCat.of (ringAt M i 1))).inv).1
  have ha₀ : a = 0 := Subtype.ext (hinj (hz.trans (map_zero _).symm))
  have hm : ConnTarget.tmul (N := A.N) (0 : diagonalIdeal M i) m = 0 := by
    have hAdd := VertexTensor.add_tmul (vertexMap M i 1 0).toRingHom
      (0 : diagonalIdeal M i) 0 m
    rw [zero_add] at hAdd
    exact (add_left_cancel ((add_zero _).trans hAdd)).symm
  exact ha.trans ((congrArg (fun a ↦ ConnTarget.tmul a m) ha₀).trans hm)

private theorem sw339_43_taylor_zero {W : DividedBasis M} {P : Presentation X}
    {N : VertexModules M X} (ν : P.U → ℕ) (r : ℕ+) :
    taylorTerm W ν (0 : completedModule P N) r = 0 := by
  let p := (vertexMap M (P.index r) 1 0).toRingHom
  let b := edgeElement P W 1 0 1 ν r
  have h := VertexTensor.tmul_add p b (0 : Value N (P.index r)) 0
  rw [zero_add] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

private theorem sw339_43_positive_taylor_coefficients {W : DividedBasis M} {P : Presentation X}
    {N : VertexModules M X} (hN : IsProjectiveCartesian M X N)
    (f : (P.U → ℕ) → completedModule P N) (hd : Decays totalDegree f)
    (ht : HasTowerSum (fun ν : {ν : P.U → ℕ // 0 < totalDegree ν} ↦
      taylorTerm W ν.val (f ν.val)) (0 : ∀ r, VertexPullback N (P.index r) 1 0)) :
    ∀ ν : P.U → ℕ, 0 < totalDegree ν → f ν = 0 := by
  classical
  let F : (Fin 1 → P.U → ℕ) → completedModule P N :=
    fun ν ↦ if 0 < totalDegree (ν 0) then f (ν 0) else 0
  have hF : Decays (successiveDegree 1) F := by
    intro r
    obtain ⟨l, hl⟩ := hd r
    refine ⟨l, fun ν hν ↦ ?_⟩
    by_cases h : 0 < totalDegree (ν 0)
    · simpa only [F, ite_eq_left h] using hl (ν 0) (hν.trans_eq (Fin.sum_univ_one _))
    · have hv : F ν = 0 := ite_eq_right h
      exact ⟨0, hv.trans (smul_zero _).symm⟩
  let emb : {ν : P.U → ℕ // 0 < totalDegree ν} ↪ (Fin 1 → P.U → ℕ) :=
    ⟨fun ν _ ↦ ν.val, fun x y h ↦ Subtype.ext (congrFun h 0)⟩
  have ht' (ν : {ν : P.U → ℕ // 0 < totalDegree ν}) (r : ℕ+) :
      seriesTerm W 1 F (emb ν) r = taylorTerm W ν.val (f ν.val) r := by
    rw [fkC2_seriesTerm_one]
    exact congrArg (fun x ↦ taylorTerm W ν.val x r) (ite_eq_left ν.property)
  have hs : HasTowerSum (seriesTerm W 1 F) (0 : completedPullback P N 1).val := by
    intro r
    obtain ⟨s, hs, he⟩ := ht r
    refine ⟨s.map emb, fun ν hν ↦ ?_, ?_⟩
    · by_cases h : 0 < totalDegree (ν 0)
      · let k : {ν : P.U → ℕ // 0 < totalDegree ν} := ⟨ν 0, h⟩
        have hk : emb k = ν := funext fun j ↦ congrArg ν (Subsingleton.elim 0 j)
        exact (congrArg (fun i ↦ seriesTerm W 1 F i r) hk.symm).trans
          ((ht' k r).trans (hs k (fun hm ↦ hν (Finset.mem_map.mpr ⟨k, hm, hk⟩))))
      · rw [fkC2_seriesTerm_one, show F ν = 0 from ite_eq_right h]
        exact sw339_43_taylor_zero _ _
    · rw [Finset.sum_map]
      exact he.trans (Finset.sum_congr rfl fun ν _ ↦ (ht' ν r).symm)
  have hzero : HasTowerSum (seriesTerm W 1 (fun _ ↦ 0)) (0 : completedPullback P N 1).val := by
    intro r
    refine ⟨∅, fun ν _ ↦ ?_, ?_⟩
    · rw [fkC2_seriesTerm_one]
      exact sw339_43_taylor_zero _ _
    · exact Finset.sum_empty.symm
  have hz : Decays (successiveDegree 1)
      (fun _ : Fin 1 → P.U → ℕ ↦ (0 : completedModule P N)) :=
    fun _ ↦ ⟨0, fun _ _ ↦ ⟨0, (smul_zero _).symm⟩⟩
  have h₀ := (series_expansion W hN 1 (0 : completedPullback P N 1)).unique ⟨hF, hs⟩ ⟨hz, hzero⟩
  intro ν hν
  exact (ite_eq_left hν : F (fun _ ↦ ν) = f ν).symm.trans (congrFun h₀ fun _ ↦ ν)

private theorem sw339_43_completedMap_smul {N N' : VertexModules M X}
    (φ : N ⟶ N') (P : Presentation X) (s : S₀) (m : completedModule P N) :
    completedMap φ P (s • m) = s • completedMap φ P m := by
  apply Subtype.ext
  funext r
  rw [completedMap_val]
  change Value.map φ (P.index r) (algebraMap S₀ (ringAt M (P.index r) 0) s • m.val r) =
    algebraMap S₀ (ringAt M (P.index r) 0) s • (completedMap φ P m).val r
  rw [map_smul, completedMap_val]

private theorem sw339_43_line_vertex_one_ne_zero (P : Presentation X) (x : P.U)
    (hx : IsLinePresentation P x) : (1 : ringAt M (P.index 1) 0) ≠ 0 := by
  let u : Fin 1 × P.U → P.ring := fun p ↦ P.coord p.2
  have hu : Function.Surjective (presentationMap ℚ u) :=
    sw339_43_vertex_presentation_surjective P 0
  obtain ⟨f, _, hker⟩ := sw339_43_integral_augmentation M u (sw339_43_presentation_smooth P) hu 1
  let φ := P.toRing M 0 1
  have hk : RingHom.ker φ ≤ RingHom.ker f := (P.toRing_surjective_ker M 0 1).2.le.trans hker
  let q := φ.liftOfSurjective (P.toRing_surjective_ker M 0 1).1 ⟨f, hk⟩
  have hP : (1 : P.ring) ≠ 0 := by
    let p := Polynomial.aeval (R := 𝓞 ℚ) (P.coord x)
    intro h
    exact one_ne_zero (hx.2.1 ((map_one p).trans (h.trans (map_zero p).symm)))
  intro h
  exact hP ((map_one q).symm.trans ((congrArg q h).trans (map_zero q)))

private theorem sw339_43_structure_generator {W : DividedBasis M} {e : ℕ → S₀ˣ}
    (hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) (hW : IsMultiplicativeBasis M W e)
    (P : Presentation X) (x : P.U) (hx : IsLinePresentation P x)
    (D : OperatorSystem X W) (A : ConnSystem M X) (i : D.N ≅ A.N)
    (j : A.N ≅ (evaluation M X).obj 𝒪) (hi : IsTaylorSeries D A i.hom)
    (hj : IsDifferenceConnection 𝒪 A j.hom)
    (hn : (1 : ringAt M (P.index 1) 0) ≠ 0) :
    ∃ m : completedModule P D.N,
      Function.Bijective (fun b : completedRing M P 0 ↦ b • m) ∧ m ≠ 0 ∧
        D.op P (fun _ ↦ 1) (polynomialScalar (M := M) P (MvPolynomial.X x) • m) = m := by
  let m : completedModule P D.N :=
    ⟨fun r ↦ (sw339_43_unitBasis (i ≪≫ j) (P.index r)).symm 1,
      fun _ _ h ↦ sw339_43_unitBasis_compatible (i ≪≫ j) (P.idHom.atLevel h)⟩
  have hm (r : ℕ+) : (completedMap i.hom P m).val r = (sw339_43_unitBasis j (P.index r)).symm 1 := by
    apply (evaluationEquiv 𝒪 (P.index r)).injective.comp (sw339_43_valueIso j (P.index r)).injective
    change evaluationEquiv 𝒪 (P.index r) (Value.map j.hom (P.index r) ((completedMap i.hom P m).val r)) =
      evaluationEquiv 𝒪 (P.index r) (Value.map j.hom (P.index r)
        ((sw339_43_unitBasis j (P.index r)).symm 1))
    rw [completedMap_val, ← Value.map_comp_apply]
    exact (sw339_43_unitBasis_generator (i ≪≫ j) (P.index r)).trans
      (sw339_43_unitBasis_generator j (P.index r)).symm
  have hb : IsProjectiveCartesian M X A.N := by
    refine ⟨?_, A.cartesian⟩
    intro k
    rcases k with ⟨k⟩
    let : Module (ringAt M k 0) (A.N.obj (op k)) :=
      inferInstanceAs (Module ((vertexRings M X).obj (op k)) (A.N.obj (op k)))
    let v : Value A.N k ≃ₗ[ringAt M k 0] A.N.obj (op k) :=
      { toAddEquiv := valueEquiv A.N k
        map_smul' := valueEquiv_smul A.N k }
    let ek := (sw339_43_unitBasis j k).symm.trans v
    have hf : Module.Finite (ringAt M k 0) (A.N.obj (op k)) :=
      Module.Finite.of_surjective ek.toLinearMap ek.surjective
    have hp : Module.Projective (ringAt M k 0) (A.N.obj (op k)) :=
      Module.Projective.of_equiv' ek
    exact ⟨hf, hp⟩
  have hsum := hi P m
  have hzero (r : ℕ+) :
      ConnTarget.toPullback A.N (P.index r)
        (A.conn (P.index r) ((completedMap i.hom P m).val r)) = 0 := by
    rw [hm, sw339_43_structure_horizontal A j hj, map_zero]
  have hd : Decays totalDegree (fun ν ↦ completedMap i.hom P (D.op P ν m)) := by
    intro r
    obtain ⟨l, hl⟩ := D.quasiNilpotent P m r
    refine ⟨l, fun ν hν ↦ ?_⟩
    obtain ⟨v, hv⟩ := hl ν hν
    exact ⟨completedMap i.hom P v, (congrArg _ hv).trans (sw339_43_completedMap_smul _ _ _ _)⟩
  have he : (fun r ↦ ConnTarget.toPullback A.N (P.index r)
      (A.conn (P.index r) ((completedMap i.hom P m).val r))) = 0 := funext hzero
  have ht := sw339_43_positive_taylor_coefficients hb _ hd (he ▸ hsum)
  have hpos : 0 < totalDegree (fun _ : P.U ↦ 1) :=
    Nat.succ_le_iff.mp (Finset.single_le_sum (f := fun _ : P.U ↦ (1 : ℕ)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ x))
  have hop : D.op P (fun _ ↦ 1) m = 0 := by
    have h := congrArg (completedMap i.inv P) (ht (fun _ ↦ 1) hpos)
    rw [← completedMap_comp, Iso.hom_inv_id, completedMap_id] at h
    apply h.trans
    exact Subtype.ext (funext fun r ↦ (completedMap_val i.inv P 0 r).trans (map_zero _))
  refine ⟨m, sw339_43_completed_basis P _ m (fun _ ↦ rfl), ?_, ?_⟩
  · intro h
    exact hn ((LinearEquiv.apply_symm_apply (sw339_43_unitBasis (i ≪≫ j) (P.index 1)) 1).symm.trans
      ((congrArg (fun z : completedModule P D.N ↦ sw339_43_unitBasis (i ≪≫ j) (P.index 1)
        (z.val 1)) h).trans (map_zero _)))
  · rw [(multiplicative_operators hc hW D P x hx).2 m, hop, smul_zero, smul_zero, zero_add]

end

/-- The system of operators of the structure crystal on the line has the generator `1`: the module
is free on it, and `∇_1(x · 1) = 1`, since the Grothendieck connection of the structure sheaf is
`∇(b) = p_1(b) - p_0(b)` and `∇(1) = 0`. Here `D` is any system of operators with the Taylor series
of the difference connection `A` of the structure crystal. -/
theorem structure_operator_generator {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    {M : IntegralModel c} (_hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ))
    {W : DividedBasis M} {e : ℕ → (PowerSeries (𝓞 ℚ))ˣ} (_hW : IsMultiplicativeBasis M W e)
    {X : (smoothBSchemes ℚ).FullSubcategory} (P : Presentation X) (x : P.U)
    (_hx : IsLinePresentation P x) (D : OperatorSystem X W) (A : ConnSystem M X) (i : D.N ≅ A.N)
    (j : A.N ≅ (evaluation M X).obj (PresheafOfModules.unit (siteRings M X ⋙ forget₂ _ RingCat)))
    (_hi : IsTaylorSeries D A i.hom)
    (_hj : IsDifferenceConnection (PresheafOfModules.unit (siteRings M X ⋙ forget₂ _ RingCat)) A
      j.hom) :
    ∃ m : completedModule P D.N,
      Function.Bijective (fun b : completedRing M P 0 ↦ b • m) ∧ m ≠ 0 ∧
        D.op P (fun _ ↦ 1) (polynomialScalar (M := M) P (MvPolynomial.X x) • m) = m := by
  exact sw339_43_structure_generator _hc _hW P x _hx D A i j _hi _hj
    (sw339_43_line_vertex_one_ne_zero (M := M) P x _hx)

/-- Paper: Complete Theorems III.4.3.1.3, III.4.3.4.2, III.4.3.5.1 and Examples III.4.3.4.3–III.4.3.4.4,
pp. 326, 331–334. The hypotheses of the section hold jointly on the polynomial line itself, with
nonzero data: over `ℚ` with `π_p = p`, the multiplicative model and divided polynomials, the usual
presentation of the line (the chart is the whole of `X`) with `ξ` the coordinate and the lift `f` the
variable, the place `v` of norm `2` with the extension of Example III.4.3.4.4 at order `2`, whose
connection on `m_1` is nonzero, a system of operators `D` with the generator `m` (`D(xm) = m`, the
module free on `m`), a lift of the generators to the trivial thickening, and a finite locally free
crystal `L` with its connection system `A`, the identifications of its Taylor series with `D`, and
the reduction functor with its data. -/
theorem line_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (W : DividedBasis M) (e : ℕ → (PowerSeries (𝓞 ℚ))ˣ)
      (X : (smoothBSchemes ℚ).FullSubcategory) (P : Presentation X) (x : P.U)
      (ξ : GlobalFunction X) (f : PolynomialLifts ξ)
      (v : HeightOneSpectrum (𝓞 ℚ)) (C : UnipotentExtension M f v)
      (D : OperatorSystem X W) (m : completedModule P D.N),
      (∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) ∧ IsMultiplicativeBasis M W e ∧
      IsIso P.Y.hom ∧ IsLinePresentation P x ∧ ξ.val P = P.coord x ∧
      f.poly P = MvPolynomial.X x ∧ v.asIdeal.absNorm = 2 ∧
      C.system.conn (P.index 2) (C.basis P 2 1) ≠ 0 ∧
      Function.Bijective (fun b : completedRing M P 0 ↦ b • m) ∧ m ≠ 0 ∧
      D.op P (fun _ ↦ 1) (polynomialScalar (M := M) P (MvPolynomial.X x) • m) = m ∧
      Nonempty (ThickeningLift M (trivialRamifiedCrisObj M X.obj) P 1 1) ∧
      ∃ (L : (IsLocallyFreeCrystal M X).FullSubcategory) (A : ConnSystem M X)
        (i : D.N ≅ A.N) (j : A.N ≅ (evaluation M X).obj L.obj)
        (red : (IsLocallyFreeCrystal M X).FullSubcategory ⥤ FiniteCrisCrystal M X.obj),
        IsTaylorSeries D A i.hom ∧ IsDifferenceConnection L.obj A j.hom ∧
        HaveSameTaylorSeries D D (𝟙 D.N) ∧ Nonempty (ReductionData red) := by
  obtain ⟨g, c, hc, _⟩ := rationalExample
  obtain ⟨M⟩ := globalRelativeFormalModule c
  obtain ⟨W, e, hW⟩ := multiplicative_dividedBasis M hc
  obtain ⟨X, P, x, ξ, f, hY, hx, hξ, hf⟩ := exists_linePresentation_iso ℚ
  obtain ⟨v, hv⟩ := exists_heightOne_absNorm_two
  obtain ⟨C⟩ := exists_unipotentExtension M f v
  obtain ⟨R⟩ := exists_deformationSiteResolutions M X
  obtain ⟨R'⟩ := exists_ramifiedCrisResolutions M X.obj
  obtain ⟨red, ⟨hred⟩, _⟩ := crystal_specialization M X R R'
  let L : (IsLocallyFreeCrystal M X).FullSubcategory := ⟨_, structureSheaf_isLocallyFreeCrystal M X⟩
  obtain ⟨eO, κO, hO⟩ := crystals_equiv_operators (X := X) W
  obtain ⟨_, _, eC, κC, _, hC⟩ := crystals_equiv_connections M X
  let A : ConnSystem M X := (eC.functor.obj L).obj
  let j : A.N ≅ (evaluation M X).obj L.obj := κC.app L
  let D : OperatorSystem X W := eO.functor.obj L
  let i : D.N ≅ A.N := (κO.app L : D.N ≅ (evaluation M X).obj L.obj) ≪≫ j.symm
  have hi : IsTaylorSeries D A i.hom := hO L A j (hC L)
  obtain ⟨m, hbij, hm, hop⟩ := structure_operator_generator hc hW P x hx D A i j hi (hC L)
  exact ⟨g, c, M, W, e, X, P, x, ξ, f, v, C, D, m, hc, hW, hY, hx, hξ, hf, hv,
    unipotentExtension_conn_ne_zero M hc f hv C P x hx hξ hf, hbij, hm, hop,
    thickeningLift_trivial_nonempty M P hY 1 1, L, A, i, j, red, hi, hC L,
    haveSameTaylorSeries_refl D, ⟨hred⟩⟩

end Witness

end Masullo.ADIII.LTCrystals
