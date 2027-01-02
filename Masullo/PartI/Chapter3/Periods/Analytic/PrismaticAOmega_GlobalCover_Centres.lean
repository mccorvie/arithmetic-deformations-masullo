module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Post

/-!
# Specialization and open immersions on a separated model

Paper: Complete I.3.5.3.2, pp. 103–104. Extend the valuation-centre
argument of FormalGluing.AnalyticModel to the separated targets which
occur for general integral models. Only the formal windows are needed.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.SchemeCentres

open CategoryTheory Limits AlgebraicGeometry
open Analytification AnalyticSite
open scoped NormedField Valued TensorProduct
attribute [local instance 2000] NormedField.toValued

section Centres

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open AOmega.Specialization (point centre integral integral_generic point_chart mem_centre)
open TauCeti.PreAdicSpace (comp_base_apply)

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {X Y : Scheme.{0}} {r : X ⟶ Spec (CommRingCat.of 𝒪[K])}
    {t : Y ⟶ Spec (CommRingCat.of 𝒪[K])} (D : ModelCover r) (E : ModelCover t)

private theorem valued_centre {B : Test} (x : B.space.obj)
    {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ)
    (ρ : B.R →+* F) (hw : comap ρ (ofValuation w) = (B.valuations x).val) :
    ∃ l : B.pair.plus →+* w.valuationSubring,
      (algebraMap w.valuationSubring F).comp l = ρ.comp B.pair.plus.subtype ∧
      sp l (IsLocalRing.closedPoint _) = centre B x := by
  have hb (b : B.pair.plus) : ρ b ∈ w.valuationSubring := by
    have h := ((mem_spa_iff _ _).mp (B.valuations x).property).2 _ b.property
    rw [← hw, comap_vle, map_one, vle_ofValuation, map_one] at h
    exact h
  let l := (ρ.comp B.pair.plus.subtype).codRestrict w.valuationSubring hb
  refine ⟨l, rfl, PrimeSpectrum.ext ?_⟩
  ext b
  change l b ∈ IsLocalRing.maximalIdeal _ ↔ b ∈ (centre B x).asIdeal
  rw [Valuation.mem_maximalIdeal_iff, mem_centre, ← hw, ← not_le, ← not_le,
    ← map_one (comap ρ (ofValuation w)).valuation, valuation_le_iff, comap_vle,
    vle_ofValuation, map_one, map_one]
  rfl

-- Localize only after checking integrality at the valuation centre.
private theorem bound (U : ModelOpen r) {F Γ : Type} [Field F]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ) (b : U.R →+* F)
    (hb : ∀ x, b x ∈ w.valuationSubring)
    (hu : IsUnit (b (algebraMap 𝒪[K] U.R U.π))) :
    ∃ φ : U.A →+* F, sp φ ≫ U.generic = sp b ≫ U.j ∧
      ∀ i, (ofValuation w).toValuativeRel.vle (φ ((U.domain .formal).z i)) 1 := by
  let φ : U.A →+* F := IsLocalization.Away.lift (algebraMap 𝒪[K] U.R U.π) hu
  have hφ : φ.comp (algebraMap U.R U.A) = b := RingHom.ext (IsLocalization.Away.lift_eq _ hu)
  refine ⟨φ, ?_, ?_⟩
  · rw [ModelOpen.generic, ← Category.assoc, ← sp_comp, hφ]
  change ∀ i : Fin U.P.d, (ofValuation w).toValuativeRel.vle (φ (U.P.coord 0 i)) 1
  intro i
  have hz : U.P.coord 0 i = algebraMap U.R U.A (U.M.q (MvPolynomial.X i)) := by
    rw [U.M.gen]
    change algebraMap K U.A (U.P.π ^ 0) * _ = _
    rw [pow_zero, map_one, one_mul]
  rw [hz, ← RingHom.comp_apply, hφ, vle_ofValuation, map_one]
  exact hb _

private theorem valued_lift (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ t = r)
    {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ)
    (y : Spec (CommRingCat.of w.valuationSubring) ⟶ Y)
    (hy : y (IsLocalRing.closedPoint _) ∈ Set.range f)
    (a : Spec (CommRingCat.of F) ⟶ Y)
    (ha : sp (algebraMap w.valuationSubring F) ≫ y = a)
    (k : K →+* F) (hk : a ≫ t = sp (k.comp (𝒪[K]).subtype)) :
    ∃ (i : D.I) (φ : (D.U i).A →+* F), a = sp φ ≫ (D.U i).generic ≫ f ∧
      ∀ j, (ofValuation w).toValuativeRel.vle (φ (((D.U i).domain .formal).z j)) 1 := by
  obtain ⟨x, hx⟩ := hy
  obtain ⟨i, z, hz⟩ := D.cover x
  let U := D.U i
  have hs : Set.range y ⊆ Set.range (U.j ≫ f) := by
    rintro _ ⟨u, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint u).map y.continuous).mem_open
      (U.j ≫ f).isOpenEmbedding.isOpen_range ⟨z, by rw [Scheme.Hom.comp_apply, hz, hx]⟩
  obtain ⟨b, he⟩ := Spec.map_surjective (IsOpenImmersion.lift (U.j ≫ f) y hs)
  let l := (algebraMap w.valuationSubring F).comp b.hom
  have hl : sp l ≫ U.j ≫ f = a := by
    unfold l
    rw [sp_comp, Category.assoc, show sp b.hom = _ from he,
      IsOpenImmersion.lift_fac, ha]
  have hu : IsUnit (l (algebraMap 𝒪[K] U.R U.π)) := by
    rw [← hl, Category.assoc, Category.assoc, hf, U.base_eq, ← sp_comp] at hk
    exact (DFunLike.congr_fun (sp_inj hk) U.π).symm ▸ U.hπ.isUnit.map k
  obtain ⟨φ, hφ, h⟩ := bound U w l (fun x => (b.hom x).property) hu
  exact ⟨i, φ, by rw [← Category.assoc, hφ, Category.assoc, hl], h⟩

private theorem lift_near (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ t = r)
    (j : E.I) {B : Test} (u : B.space.obj ⟶ ((E.atlas .formal).U j).X) (x : B.space.obj)
    (hx : integral (E.U j) u (centre B x) ∈ Set.range f) :
    ∃ (i : D.I) (C : Test) (b : C.space ⟶ B.space)
      (v : C.space.obj ⟶ ((D.atlas .formal).U i).X), x ∈ Set.range b.hom.base ∧
      ((D.atlas .formal).U i).alg v ≫ f = ((E.atlas .formal).U j).alg (b.hom ≫ u) := by
  let V := (B.valuations x).val
  let w := residueFieldValuation V
  let ρ := algebraMap B.R V.supp.ResidueField
  have hw : comap ρ (ofValuation w) = V := comap_algebraMap_residueField_ofValuation V
  obtain ⟨l, hl, he⟩ := valued_centre x w ρ hw
  let a := ((E.atlas .formal).U j).alg u
  obtain ⟨k, hk⟩ := ((E.U j).window .formal).base_map u
  have ha : sp (algebraMap w.valuationSubring _) ≫ sp l ≫ integral (E.U j) u = sp ρ ≫ a := by
    erw [← Category.assoc, ← sp_comp, hl, sp_comp, Category.assoc, integral_generic (B := B)]
    rfl
  have hk1 : (sp ρ ≫ a) ≫ t = sp ((ρ.comp k.toRingHom).comp (𝒪[K]).subtype) := by
    rw [Category.assoc, RingHom.comp_assoc, sp_comp]
    exact congrArg (fun z => sp ρ ≫ z) hk
  obtain ⟨i, φ, hφ, hb⟩ := valued_lift D f hf w (sp l ≫ integral (E.U j) u) (by erw [Scheme.Hom.comp_apply, he]; exact hx)
    _ ha _ hk1
  have hc : a ≫ t = sp (k.toRingHom.comp (𝒪[K]).subtype) := hk
  let W := (D.U i).window .formal
  let T : Window t :=
    { A := W.A, j := W.j ≫ f, D := W.D,
      base_eq := by rw [Category.assoc, hf, W.base_eq] }
  obtain ⟨C, b, v, _, h, hv⟩ := T.near x a k hc ρ (ofValuation w) hw φ hφ hb
  refine ⟨i, C, b, v, h, ?_⟩
  rw [Patch.res]
  refine Eq.trans ?_ hv.symm
  let z : C.space ⟶ W.D.space := ObjectProperty.homMk v
  exact Category.assoc (sp (W.D.fn z)) W.j f

/-- Paper: Complete I.3.5.3.2, p. 103. An open immersion into a separated integral model
has formal image exactly the inverse image of its range under specialization. -/
theorem formal_range [IsSeparated r] [IsSeparated t] (f : X ⟶ Y) [IsOpenImmersion f]
    (hf : f ≫ t = r) (y : E.rigid.obj) :
    y ∈ Set.range (AOmega.formalMap D E f hf).hom.base ↔ point E y ∈ Set.range f := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨point D x, congrArg Subtype.val (AOmega.formalMap_specialization D E f hf x)⟩
  intro h
  obtain ⟨j, z, hz⟩ := (E.atlas .formal).cover y
  obtain ⟨B, u, _, ⟨x, hx⟩, _⟩ :=
    Local.near ((E.atlas .formal).U j).adic isOpen_univ (Set.mem_univ z)
  have he : (u ≫ AOmega.Specialization.inclusion E j).base x = y := by
    erw [comp_base_apply, hx]
    exact hz
  erw [← he, point_chart E j u x] at h
  obtain ⟨i, C, b, v, ⟨w, hw⟩, hv⟩ := lift_near D E f hf j u x h
  have h1 := (AOmega.formalCovered D E f hf).over.restrict (i := i) (j := j)
    C.space.property (Patch.Along.of_eq hv)
  refine ⟨(v ≫ (D.atlas .formal).incl i).base w, ?_⟩
  erw [← comp_base_apply, Category.assoc, h1, Category.assoc, comp_base_apply, hw]
  exact he

private def extend (U : ModelOpen r) (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ t = r) :
    ModelOpen t :=
  { U with j := U.j ≫ f, opened := IsOpenImmersion.comp _ _,
           base_eq := by rw [Category.assoc, hf, U.base_eq] }

private def addChart (U : ModelOpen t) : ModelCover t where
  I := Option E.I
  U := fun i => i.elim U E.U
  cover y := by
    obtain ⟨i, hi⟩ := E.cover y
    exact ⟨some i, hi⟩

theorem inclusion_open [IsSeparated t] (f : X ⟶ Y) [IsOpenImmersion f]
    (hf : f ≫ t = r) (i : D.I) :
    TauCeti.PreAdicSpace.IsOpenImmersion
      ((D.atlas .formal).incl i ≫ (AOmega.formalMap D E f hf).hom) := by
  let A := addChart E (extend (D.U i) f hf)
  have along : ((D.atlas .formal).U i).Along ((A.atlas .formal).U none) f (𝟙 _) (𝟙 _) := by
    intro x
    obtain ⟨B, u, hu, hx, _⟩ :=
      Local.near ((D.atlas .formal).U i).adic isOpen_univ (Set.mem_univ x)
    refine ⟨B, u, hu, hx, ?_⟩
    erw [Category.comp_id]
    let z : B.space ⟶ ((D.U i).domain .formal).space := ObjectProperty.homMk u
    change (sp (((D.U i).domain .formal).fn z) ≫ (D.U i).generic) ≫ f =
      sp (((D.U i).domain .formal).fn z) ≫ sp (algebraMap (D.U i).R (D.U i).A) ≫ (D.U i).j ≫ f
    rw [Category.assoc, ModelOpen.generic, Category.assoc]
  have he := (AOmega.formalCovered D A f hf).over.restrict (i := i) (j := none)
    ((D.atlas .formal).U i).adic along
  erw [Category.id_comp, Category.id_comp] at he
  let e := Atlas.comparison (AOmega.formalCovered A E _ (Category.id_comp t))
    (AOmega.formalCovered E A _ (Category.id_comp t))
  have h : AOmega.formalMap D A f hf ≫ e.hom = AOmega.formalMap D E f hf := by
    have h1 := (AOmega.formalCovered D A f hf).over.comp
      (AOmega.formalCovered A E _ (Category.id_comp t)).over
    rw [Category.comp_id] at h1
    exact h1.unique (AOmega.formalCovered D E f hf).over
  erw [← h, ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, he]
  exact @TauCeti.PreAdicSpace.IsOpenImmersion.comp _ _ _ _ _
    ((A.atlas .formal).incl_open none) (inferInstanceAs
      (TauCeti.PreAdicSpace.IsOpenImmersion e.hom.hom))

end Centres

end Masullo.Foundations.PrismaticSite.SchemeCentres
