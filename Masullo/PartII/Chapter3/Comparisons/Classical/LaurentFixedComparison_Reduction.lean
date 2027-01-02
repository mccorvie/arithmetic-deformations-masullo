module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Devissage
public import StacksFrontier.Homology.Tor.DerivedBaseChangeSquareLocalization

/-!
# Derived reduction and exact functors

Complete, Theorem II.3.8.4.1 and Equations (II.3.8.4.3)–(II.3.8.4.4), p. 211 (`2:thm:p-etale`,
lines 17487–17523).

Derived reduction modulo `m` is the cone of multiplication by `m`, also on complexes with torsion.
We prove that it is linear and that it commutes with every exact functor. The comparison
`mapReduction` is given on complexes by the components of the cone (`mapReduction_Q`) and is
compatible with composition of functors (`mapReduction_comp`). Multiplication by `m ^ 2` is zero on
the reduction, so an element congruent to a unit modulo a divisor of `m` acts invertibly on it.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.FiniteFixed

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CochainComplex
  DerivedCategory

section Cone

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E]

local notation:max "Cpx" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- An additive functor commutes with the cone of multiplication by an integer. -/
def mapCone (F : C ⥤ D) [F.Additive] (m : ℕ) (K : CochainComplex C ℤ) :
    (Cpx F).obj ((reduction m).obj K) ⟶ (reduction m).obj ((Cpx F).obj K) :=
  (mappingCone.mapHomologicalComplexIso (m • 𝟙 K) F).hom ≫
    mappingCone.map _ _ (𝟙 _) (𝟙 _) (by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])

variable (F : C ⥤ D) [F.Additive] (m : ℕ) (K : CochainComplex C ℤ)

/-- The first component of `mapCone`. -/
theorem mapCone_fst (i j : ℤ) (h : i + 1 = j) :
    (mapCone F m K).f i ≫ (mappingCone.fst (m • 𝟙 ((Cpx F).obj K))).1.v i j h =
      F.map ((mappingCone.fst (m • 𝟙 K)).1.v i j h) := by
  simp [mapCone, mappingCone.map, mappingCone.mapHomologicalComplexIso,
    mappingCone.mapHomologicalComplexXIso_eq _ F i j h]

/-- The second component of `mapCone`. -/
theorem mapCone_snd (i : ℤ) :
    (mapCone F m K).f i ≫ (mappingCone.snd (m • 𝟙 ((Cpx F).obj K))).v i i (add_zero i) =
      F.map ((mappingCone.snd (m • 𝟙 K)).v i i (add_zero i)) := by
  simp [mapCone, mappingCone.map, mappingCone.mapHomologicalComplexIso,
    mappingCone.mapHomologicalComplexXIso_eq _ F i (i + 1) rfl]

/-- The first component of a map of scalar cones. -/
theorem reduction_map_fst {K L : CochainComplex C ℤ} (f : K ⟶ L) (i j : ℤ) (h : i + 1 = j) :
    ((reduction m).map f).f i ≫ (mappingCone.fst (m • 𝟙 L)).1.v i j h =
      (mappingCone.fst (m • 𝟙 K)).1.v i j h ≫ f.f j := by
  simp [reduction, mappingCone.map, mappingCone.ext_from_iff _ j i h]

/-- The second component of a map of scalar cones. -/
theorem reduction_map_snd {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ) :
    ((reduction m).map f).f i ≫ (mappingCone.snd (m • 𝟙 L)).v i i (add_zero i) =
      (mappingCone.snd (m • 𝟙 K)).v i i (add_zero i) ≫ f.f i := by
  simp [reduction, mappingCone.map, mappingCone.ext_from_iff _ (i + 1) i rfl]

/-- Maps into a scalar cone are determined by their two components. -/
theorem reduction_hom_ext {W : CochainComplex C ℤ} {f g : W ⟶ (reduction m).obj K}
    (h₁ : ∀ i, f.f i ≫ (mappingCone.fst (m • 𝟙 K)).1.v i (i + 1) rfl =
      g.f i ≫ (mappingCone.fst (m • 𝟙 K)).1.v i (i + 1) rfl)
    (h₂ : ∀ i, f.f i ≫ (mappingCone.snd (m • 𝟙 K)).v i i (add_zero i) =
      g.f i ≫ (mappingCone.snd (m • 𝟙 K)).v i i (add_zero i)) : f = g :=
  HomologicalComplex.hom_ext _ _ fun i =>
    (mappingCone.ext_to_iff (m • 𝟙 K) i (i + 1) rfl _ _).mpr ⟨h₁ i, h₂ i⟩

/-- The comparison of scalar cones is an isomorphism. -/
theorem mapCone_isIso : IsIso (mapCone F m K) := by
  have h : (Cpx F).map (m • 𝟙 K) = m • 𝟙 _ := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have hi : IsIso (mappingCone.map ((Cpx F).map (m • 𝟙 K)) (m • 𝟙 ((Cpx F).obj K)) (𝟙 _) (𝟙 _)
      (by rw [h, Category.comp_id, Category.id_comp])) := by
    refine ⟨mappingCone.map _ _ (𝟙 _) (𝟙 _) (by rw [h, Category.comp_id, Category.id_comp]),
      ?_, ?_⟩
    · rw [← mappingCone.map_comp]
      simp only [Category.comp_id]
      exact mappingCone.map_id _
    · rw [← mappingCone.map_comp]
      simp only [Category.comp_id]
      exact mappingCone.map_id _
  exact IsIso.comp_isIso

/-- Naturality in the complex. -/
theorem mapCone_natural {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    (Cpx F).map ((reduction m).map f) ≫ mapCone F m L =
      mapCone F m K ≫ (reduction m).map ((Cpx F).map f) := by
  apply reduction_hom_ext
  · intro i
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      mapCone_fst, reduction_map_fst, ← Category.assoc, mapCone_fst]
    exact (F.map_comp _ _).symm.trans ((congrArg F.map (reduction_map_fst m f i _ rfl)).trans
      (F.map_comp _ _))
  · intro i
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      mapCone_snd, reduction_map_snd, ← Category.assoc, mapCone_snd]
    exact (F.map_comp _ _).symm.trans ((congrArg F.map (reduction_map_snd m f i)).trans
      (F.map_comp _ _))

/-- Compatibility with composition of functors. -/
theorem mapCone_comp (V : D ⥤ E) [V.Additive] (W : C ⥤ E) [W.Additive] (α : F ⋙ V ≅ W) :
    (Cpx V).map (mapCone F m K) ≫ mapCone V m ((Cpx F).obj K) ≫
        (reduction m).map ((Functor.mapHomologicalComplexCompIso α (.up ℤ)).hom.app K) =
      (Functor.mapHomologicalComplexCompIso α (.up ℤ)).hom.app ((reduction m).obj K) ≫
        mapCone W m K := by
  apply reduction_hom_ext
  · intro i
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      Category.assoc, Category.assoc, Category.assoc,
      mapCone_fst, reduction_map_fst, ← Category.assoc (((mapCone V m _)).f i), mapCone_fst]
    have h := α.hom.naturality ((mappingCone.fst (m • 𝟙 K)).1.v i (i + 1) rfl)
    have h' := congrArg V.map (mapCone_fst F m K i _ rfl)
    rw [Functor.map_comp] at h'
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ α.hom.app _) h').trans h)
  · intro i
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      Category.assoc, Category.assoc, Category.assoc,
      mapCone_snd, reduction_map_snd, ← Category.assoc (((mapCone V m _)).f i), mapCone_snd]
    have h := α.hom.naturality ((mappingCone.snd (m • 𝟙 K)).v i i (add_zero i))
    have h' := congrArg V.map (mapCone_snd F m K i)
    rw [Functor.map_comp] at h'
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ α.hom.app _) h').trans h)

end Cone

section Derived

attribute [local instance] mapCone_isIso

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]

local notation:max "Cpx" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (m : ℕ)

/-- Derived reduction commutes with exact functors. -/
def mapReduction :
    F.mapDerivedCategory ⋙ derivedReduction m ≅ derivedReduction m ⋙ F.mapDerivedCategory :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso C (.up ℤ))
    (Q ⋙ F.mapDerivedCategory ⋙ derivedReduction m)
    (Q ⋙ derivedReduction m ⋙ F.mapDerivedCategory) _ _
    (Functor.isoWhiskerRight F.mapDerivedCategoryFactors (derivedReduction m) ≪≫
      Functor.isoWhiskerLeft (Cpx F) (derivedReductionIso m) ≪≫
      (NatIso.ofComponents (fun K => Q.mapIso (asIso (mapCone F m K)).symm) (fun {K L} f => by
        have h := congrArg Q.map (mapCone_natural F m f)
        rw [Functor.map_comp, Functor.map_comp] at h
        exact ((Iso.eq_inv_comp (Q.mapIso (asIso (mapCone F m K)))).mpr
          ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq (Q.mapIso
            (asIso (mapCone F m L)))).mpr h.symm)))) :
        Cpx F ⋙ reduction m ⋙ Q ≅ reduction m ⋙ Cpx F ⋙ Q) ≪≫
      Functor.isoWhiskerLeft (reduction m) F.mapDerivedCategoryFactors.symm ≪≫
      Functor.isoWhiskerRight (derivedReductionIso m).symm F.mapDerivedCategory)

/-- The comparison on a complex is `mapCone`. -/
theorem mapReduction_Q (K : CochainComplex C ℤ) :
    (mapReduction F m).hom.app (Q.obj K) ≫
        F.mapDerivedCategory.map ((derivedReductionIso m).hom.app K) ≫
          F.mapDerivedCategoryFactors.hom.app ((reduction m).obj K) ≫ Q.map (mapCone F m K) =
      (derivedReduction m).map (F.mapDerivedCategoryFactors.hom.app K) ≫
        (derivedReductionIso m).hom.app ((Cpx F).obj K) := by
  have h : (mapReduction F m).hom.app (Q.obj K) =
      (derivedReduction m).map (F.mapDerivedCategoryFactors.hom.app K) ≫
        (derivedReductionIso m).hom.app ((Cpx F).obj K) ≫ Q.map (inv (mapCone F m K)) ≫
          F.mapDerivedCategoryFactors.inv.app ((reduction m).obj K) ≫
            F.mapDerivedCategory.map ((derivedReductionIso m).inv.app K) := by
    simp [mapReduction, Localization.liftNatTrans_app]
  have h₁ : F.mapDerivedCategory.map ((derivedReductionIso m).inv.app K) ≫
      F.mapDerivedCategory.map ((derivedReductionIso m).hom.app K) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact CategoryTheory.Functor.map_id _ _
  have h₂ : Q.map (inv (mapCone F m K)) ≫ Q.map (mapCone F m K) = 𝟙 _ := by
    rw [← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [h]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, Iso.inv_hom_id_app_assoc, h₂]
  exact congrArg _ (Category.comp_id _)

private theorem mapReduction_comp_Q (V : D ⥤ E) [V.Additive] [PreservesFiniteLimits V]
    [PreservesFiniteColimits V] (W : C ⥤ E) [W.Additive] [PreservesFiniteLimits W]
    [PreservesFiniteColimits W] (α : F ⋙ V ≅ W) (K : CochainComplex C ℤ) :
    let d := RingTheory.TorIndependence.mapDerivedCategoryCompNatIso F V W α
    (mapReduction V m).hom.app (F.mapDerivedCategory.obj (Q.obj K)) ≫
        V.mapDerivedCategory.map ((mapReduction F m).hom.app (Q.obj K)) ≫
          d.hom.app ((derivedReduction m).obj (Q.obj K)) =
      (derivedReduction m).map (d.hom.app (Q.obj K)) ≫ (mapReduction W m).hom.app (Q.obj K) := by
  intro d
  let R := (reduction m).obj K
  let δ := (derivedReductionIso (C := C) m).hom
  let δE := (derivedReductionIso (C := E) m).hom
  let fF := F.mapDerivedCategoryFactors.hom
  let fV := V.mapDerivedCategoryFactors.hom
  let fW := W.mapDerivedCategoryFactors.hom
  let c := (Functor.mapHomologicalComplexCompIso α (.up ℤ)).hom
  have hd (P : CochainComplex C ℤ) : d.hom.app (Q.obj P) ≫ fW.app P =
      V.mapDerivedCategory.map (fF.app P) ≫ fV.app _ ≫ Q.map (c.app P) := by
    dsimp only [d]
    rw [RingTheory.TorIndependence.mapDerivedCategoryCompNatIso_hom_app_Q]
    simp only [Category.assoc]
    refine congrArg _ (congrArg _ ((congrArg _ (W.mapDerivedCategoryFactors.inv_hom_id_app P)).trans
      (Category.comp_id _)))
  have hm : IsIso (W.mapDerivedCategory.map (δ.app K) ≫ fW.app R ≫ Q.map (mapCone W m K)) :=
    inferInstance
  rw [← cancel_mono (W.mapDerivedCategory.map (δ.app K) ≫ fW.app R ≫ Q.map (mapCone W m K))]
  have h₁ := d.hom.naturality (δ.app K)
  have h₂ := hd R
  have h₃ := congrArg Q.map (mapCone_comp F m K V W α)
  have h₄ := fV.naturality (mapCone F m K)
  have h₅ := congrArg V.mapDerivedCategory.map (mapReduction_Q F m K)
  have h₆ := (mapReduction V m).hom.naturality (fF.app K)
  have h₇ := mapReduction_Q V m ((Cpx F).obj K)
  have h₈ := mapReduction_Q W m K
  have h₉ := congrArg (derivedReduction m).map (hd K)
  have h₁₀ := δE.naturality (c.app K)
  simp only [Functor.map_comp, Functor.comp_map] at h₁ h₃ h₄ h₅ h₆ h₉ h₁₀
  simp only [Category.assoc]
  rw [← reassoc_of% h₁, reassoc_of% h₂, ← h₃, ← reassoc_of% h₄, reassoc_of% h₅, ← reassoc_of% h₆,
    reassoc_of% h₇, h₈, reassoc_of% h₉, h₁₀]
  rfl

/-- Coherence of `mapReduction` for a composite of exact functors. -/
theorem mapReduction_comp (V : D ⥤ E) [V.Additive] [PreservesFiniteLimits V]
    [PreservesFiniteColimits V] (W : C ⥤ E) [W.Additive] [PreservesFiniteLimits W]
    [PreservesFiniteColimits W] (α : F ⋙ V ≅ W) (X : DerivedCategory C) :
    let d := RingTheory.TorIndependence.mapDerivedCategoryCompNatIso F V W α
    (mapReduction V m).hom.app (F.mapDerivedCategory.obj X) ≫
        V.mapDerivedCategory.map ((mapReduction F m).hom.app X) ≫
          d.hom.app ((derivedReduction m).obj X) =
      (derivedReduction m).map (d.hom.app X) ≫ (mapReduction W m).hom.app X := by
  intro d
  let a : (F.mapDerivedCategory ⋙ V.mapDerivedCategory) ⋙ derivedReduction m ⟶
      derivedReduction m ⋙ W.mapDerivedCategory :=
    (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft F.mapDerivedCategory (mapReduction V m).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (mapReduction F m).hom V.mapDerivedCategory ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (derivedReduction m) d.hom
  let b : (F.mapDerivedCategory ⋙ V.mapDerivedCategory) ⋙ derivedReduction m ⟶
      derivedReduction m ⋙ W.mapDerivedCategory :=
    Functor.whiskerRight d.hom (derivedReduction m) ≫ (mapReduction W m).hom
  have hab : a = b := by
    refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso C (.up ℤ)) fun K => ?_
    have h := mapReduction_comp_Q F m V W α K
    simpa [a, b] using h
  have h := congrArg (fun t => t.app X) hab
  simpa [a, b] using h

/-- An exact functor which inverts a map inverts its derived reduction. -/
theorem isIso_map_derivedReduction {X Y : DerivedCategory C} (f : X ⟶ Y)
    (h : IsIso (F.mapDerivedCategory.map f)) :
    IsIso (F.mapDerivedCategory.map ((derivedReduction m).map f)) :=
  ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (Arrow.isoOfNatIso (mapReduction F m) (Arrow.mk f))).mp
      (inferInstanceAs (IsIso ((derivedReduction m).map (F.mapDerivedCategory.map f))))

end Derived

section Linear

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (m : ℕ)

/-- Derived reduction is linear. -/
theorem derivedReduction_linear (S : Type*) [CommRing S] [Linear S C] :
    Functor.Linear S (derivedReduction (C := C) m) := by
  have : Functor.Linear S (reduction (C := C) m ⋙ Q) := by
    refine ⟨fun {K L} f s => ?_⟩
    have h : (reduction m).map (s • f) = s • (reduction m).map f := by
      apply reduction_hom_ext
      · intro i
        rw [reduction_map_fst, HomologicalComplex.smul_f_apply, HomologicalComplex.smul_f_apply,
          Linear.smul_comp, reduction_map_fst, Linear.comp_smul]
      · intro i
        rw [reduction_map_snd, HomologicalComplex.smul_f_apply, HomologicalComplex.smul_f_apply,
          Linear.smul_comp, reduction_map_snd, Linear.comp_smul]
    rw [Functor.comp_map, h, Functor.map_smul, Functor.comp_map]
  let : Localization.Lifting (Q (C := C)) (HomologicalComplex.quasiIso C (.up ℤ))
      (reduction m ⋙ Q) (derivedReduction m) := ⟨derivedReductionIso m⟩
  exact (Localization.functor_linear_iff (Q (C := C)) (HomologicalComplex.quasiIso C (.up ℤ)) S
    (reduction m ⋙ Q) (derivedReduction m)).mp inferInstance

/-- The square of `m` annihilates the derived reduction modulo `m`. -/
theorem nsmul_derivedReduction (X : DerivedCategory C) :
    (m * m) • 𝟙 ((derivedReduction m).obj X) = 0 := by
  let K := Q.objPreimage X
  let j : (derivedReduction m).obj X ≅ Q.obj (mappingCone (m • 𝟙 K)) :=
    (derivedReduction m).mapIso (Q.objObjPreimageIso X).symm ≪≫ (derivedReductionIso m).app K
  have ht := mappingCone_triangle_distinguished (m • 𝟙 K)
  let t := Q.mapTriangle.obj (mappingCone.triangle (m • 𝟙 K))
  have h₁ : t.mor₁ = m • 𝟙 _ := by
    change Q.map (m • 𝟙 K) = _
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  have h₂ : t.mor₂ ≫ (m • 𝟙 t.obj₃) = 0 := by
    rw [Preadditive.comp_nsmul, Category.comp_id, ← comp_distTriang_mor_zero₁₂ t ht, h₁,
      Preadditive.nsmul_comp]
    exact congrArg (m • ·) (Category.id_comp _).symm
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ t ht _ h₂
  have h₃ : m • t.mor₃ = 0 := by
    rw [← comp_distTriang_mor_zero₃₁ t ht, h₁, Functor.map_nsmul, CategoryTheory.Functor.map_id,
      Preadditive.comp_nsmul]
    exact congrArg (m • ·) (Category.comp_id _).symm
  have h₄ : (m * m) • 𝟙 t.obj₃ = 0 := by
    rw [mul_smul, hg, ← Preadditive.nsmul_comp, h₃, zero_comp]
  have h₅ : (m * m) • 𝟙 ((derivedReduction m).obj X) = j.hom ≫ ((m * m) • 𝟙 t.obj₃) ≫ j.inv := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul]
    exact congrArg _ ((congrArg (j.hom ≫ ·) (Category.id_comp j.inv)).trans j.hom_inv_id).symm
  rw [h₅, h₄, zero_comp, comp_zero]

end Linear

end Masullo.ADIV.PrimeComparison.FiniteFixed
