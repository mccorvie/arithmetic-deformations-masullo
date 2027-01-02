module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheafification_Exact
public import TauCeti.CategoryTheory.Shift.CommShift

/-!
# Connecting maps and the cohomology of the derived underlying object

Complete, Theorem II.3.8.3.1, p. 209. The comparisons of `HodgeTateSheafification_Exact` respect
the maps `Hⁿ(K) ⟶ Hⁿ⁺ˢ(K')` induced by a morphism `K ⟶ K'⟦s⟧` of the derived category, in
particular the connecting maps of distinguished triangles.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem map_eqIso (M : CochainComplex C ℤ) {i j : ℤ} (h : i = j) :
    F.map (HomologicalComplex.XIsoOfEq M h).hom =
      (HomologicalComplex.XIsoOfEq ((F.mapHomologicalComplex (.up ℤ)).obj M) h).hom := by
  subst h
  exact F.map_id _

private theorem shortComplex_shift (M : CochainComplex C ℤ) (s n n' : ℤ) (h : s + n = n') :
    (HomologicalComplex.shortComplexFunctor D (.up ℤ) n).map
        (((F.mapHomologicalComplex (.up ℤ)).commShiftIso s).hom.app M) ≫
      (CochainComplex.shiftShortComplexFunctorIso D s n n' h).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj M) =
      F.mapShortComplex.map
        ((CochainComplex.shiftShortComplexFunctorIso C s n n' h).hom.app M) := by
  ext
  · simp [CochainComplex.shiftShortComplexFunctorIso, Functor.map_units_smul, map_eqIso]
  · simp [CochainComplex.shiftShortComplexFunctorIso, map_eqIso]
  · simp [CochainComplex.shiftShortComplexFunctorIso, Functor.map_units_smul, map_eqIso]

private theorem complex_shift (M : CochainComplex C ℤ) (s n n' : ℤ) (h : s + n = n') :
    (HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftMap
        (((F.mapHomologicalComplex (.up ℤ)).commShiftIso s).hom.app M) n n' h ≫
      (F.mapHomologicalComplexHomologyIso (.up ℤ) n').hom.app M =
    (F.mapHomologicalComplexHomologyIso (.up ℤ) n).hom.app (M⟦s⟧) ≫
      F.map (((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftIso s n n' h).hom.app M) := by
  have e₁ := CochainComplex.ShiftSequence.shiftIso_hom_app (C := D) s n n' h
    ((F.mapHomologicalComplex (.up ℤ)).obj M)
  have e₂ := CochainComplex.ShiftSequence.shiftIso_hom_app (C := C) s n n' h M
  have k : ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor D (.up ℤ) n).map
        (((F.mapHomologicalComplex (.up ℤ)).commShiftIso s).hom.app M)) ≫
      ShortComplex.homologyMap ((CochainComplex.shiftShortComplexFunctorIso D s n n' h).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj M)) =
      ShortComplex.homologyMap (F.mapShortComplex.map
        ((CochainComplex.shiftShortComplexFunctorIso C s n n' h).hom.app M)) := by
    rw [← ShortComplex.homologyMap_comp, shortComplex_shift]
  have k' := (congrArg (· ≫ (ShortComplex.mapHomologyIso
    ((HomologicalComplex.shortComplexFunctor C (.up ℤ) n').obj M) F).hom) k).trans
    (ShortComplex.mapHomologyIso_hom_naturality
      ((CochainComplex.shiftShortComplexFunctorIso C s n n' h).hom.app M) F)
  exact (congrArg (fun t => (_ ≫ t) ≫ _) e₁).trans
    (k'.trans (congrArg (fun t => _ ≫ F.map t) e₂.symm))

private theorem shift_paste {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {a b : B} {c d e d' : B} {x y z w : A} {q : a ⟶ b} {p : b ⟶ d'} {p' : a ⟶ c}
    {r : c ⟶ d} {t : d ⟶ e} {i : e ≅ d'} {m : e ⟶ F.obj z} {j : w ≅ z}
    {n : d ⟶ F.obj x} {k : y ≅ x} {v : x ⟶ z} {θ : b ⟶ F.obj w} {θ' : a ⟶ F.obj y} {v' : y ⟶ w}
    (h₁ : q ≫ p = p' ≫ r ≫ t ≫ i.hom) (h₂ : θ = p ≫ i.inv ≫ m ≫ F.map j.inv)
    (h₃ : t ≫ m = n ≫ F.map v) (h₄ : θ' = p' ≫ r ≫ n ≫ F.map k.inv)
    (h₅ : v' = k.hom ≫ v ≫ j.inv) : q ≫ θ = θ' ≫ F.map v' := by
  subst h₂ h₄ h₅
  rw [reassoc_of% h₁, Iso.hom_inv_id_assoc, reassoc_of% h₃]
  simp only [Category.assoc, ← F.map_comp, Iso.inv_hom_id_assoc]

/-- The canonical map `Q(M⟦s⟧) ⟶ Q(M)⟦s⟧`, as a shifted morphism. -/
private def modelShift {A : Type*} [Category* A] [Abelian A] (M : CochainComplex A ℤ) (s : ℤ) :
    ShiftedHom (DerivedCategory.Q.obj (M⟦s⟧)) (DerivedCategory.Q.obj M) s :=
  ShiftedHom.map (𝟙 (M⟦s⟧)) DerivedCategory.Q

private theorem modelShift_factors (M : CochainComplex C ℤ) (s : ℤ) :
    ShiftedHom.map (modelShift M s) F.mapDerivedCategory ≫
        (F.mapDerivedCategoryFactors.hom.app M)⟦s⟧' =
      F.mapDerivedCategoryFactors.hom.app (M⟦s⟧) ≫
        ShiftedHom.map (((F.mapHomologicalComplex (.up ℤ)).commShiftIso s).hom.app M)
          DerivedCategory.Q := by
  have h := ShiftedHom.map_naturality (M := ℤ) (a := s) (X := M⟦s⟧) (Y := M) (𝟙 (M⟦s⟧))
    F.mapDerivedCategoryFactors.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map] at h
  refine h.trans (congrArg (fun t => _ ≫ ShiftedHom.map t DerivedCategory.Q) ?_)
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)

private theorem model_shift (M : CochainComplex C ℤ) (s n n' : ℤ) (h : s + n = n') :
    (DerivedCategory.homologyFunctor D 0).shiftMap
        (ShiftedHom.map (modelShift M s) F.mapDerivedCategory) n n' h ≫
      (F.mapDerivedCategoryHomologyIso n').hom.app (DerivedCategory.Q.obj M) =
    (F.mapDerivedCategoryHomologyIso n).hom.app (DerivedCategory.Q.obj (M⟦s⟧)) ≫
      F.map ((DerivedCategory.homologyFunctor C 0).shiftMap (modelShift M s) n n' h) := by
  let H := DerivedCategory.homologyFunctor D 0
  have h₁ := (H.shiftMap_comp (ShiftedHom.map (modelShift M s) F.mapDerivedCategory)
    (F.mapDerivedCategoryFactors.hom.app M) n n' h).symm.trans
      ((congrArg (fun t => H.shiftMap t n n' h) (modelShift_factors F M s)).trans
        ((H.shiftMap_comp' _ _ n n' h).trans
          (congrArg (_ ≫ ·) (DerivedCategory.shiftMap_homologyFunctor_map_Q _ n n' h))))
  have h₅ := DerivedCategory.shiftMap_homologyFunctor_map_Q (K := M⟦s⟧) (L := M) (𝟙 _) n n' h
  have e : (HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap (𝟙 (M⟦s⟧)) n n' h =
      ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftIso s n n' h).hom.app M :=
    (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
  rw [e] at h₅
  refine shift_paste F (i := ((DerivedCategory.homologyFunctorFactors D n').app _).symm)
    (j := (DerivedCategory.homologyFunctorFactors C n').app M)
    (k := (DerivedCategory.homologyFunctorFactors C n).app (M⟦s⟧)) h₁
    (F.mapDerivedCategoryHomologyIso_hom_app_Q n' M) (complex_shift F M s n n' h)
    (F.mapDerivedCategoryHomologyIso_hom_app_Q n (M⟦s⟧)) h₅

private theorem slide {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) {a b c d : B}
    {x y z w : A} {k : a ⟶ b} {m : b ⟶ c} {g : c ⟶ d} {θ₁ : a ⟶ F.obj x} {θ₂ : b ⟶ F.obj y}
    {θ₃ : c ⟶ F.obj z} {θ₄ : d ⟶ F.obj w} {k' : x ⟶ y} {m' : y ⟶ z} {g' : z ⟶ w}
    (h₁ : k ≫ θ₂ = θ₁ ≫ F.map k') (h₂ : m ≫ θ₃ = θ₂ ≫ F.map m') (h₃ : g ≫ θ₄ = θ₃ ≫ F.map g') :
    (k ≫ m ≫ g) ≫ θ₄ = θ₁ ≫ F.map (k' ≫ m' ≫ g') := by
  simp only [Category.assoc, F.map_comp]
  rw [h₃, reassoc_of% h₂, reassoc_of% h₁]

private theorem shiftMap_three {A B : Type*} [Category* A] [Category* B] [HasShift A ℤ] (H : A ⥤ B)
    [H.ShiftSequence ℤ] {x y z w : A} (k : x ⟶ y) {s : ℤ} (f : ShiftedHom y z s) (g : z ⟶ w)
    (n n' : ℤ) (h : s + n = n') : H.shiftMap (k ≫ f ≫ g⟦s⟧') n n' h =
      (H.shift n).map k ≫ H.shiftMap f n n' h ≫ (H.shift n').map g := by
  rw [H.shiftMap_comp', H.shiftMap_comp]

private theorem shifted_three {A B : Type*} [Category* A] [Category* B] [HasShift A ℤ]
    [HasShift B ℤ] (G : A ⥤ B) [G.CommShift ℤ] {x y z w : A} (k : x ⟶ y) {s : ℤ}
    (f : ShiftedHom y z s) (g : z ⟶ w) :
    ShiftedHom.map (show ShiftedHom x w s from k ≫ f ≫ g⟦s⟧') G =
      G.map k ≫ ShiftedHom.map f G ≫ (G.map g)⟦s⟧' := by
  simp only [ShiftedHom.map, G.map_comp, Category.assoc, Functor.commShiftIso_hom_naturality]

private theorem modelShift_isIso {A : Type*} [Category* A] [Abelian A] (M : CochainComplex A ℤ)
    (s : ℤ) : IsIso (modelShift M s) :=
  inferInstanceAs (IsIso (DerivedCategory.Q.map (𝟙 (M⟦s⟧)) ≫
    (DerivedCategory.Q.commShiftIso s).hom.app M))

private theorem factor_shifted {A : Type*} [Category* A] [HasShift A ℤ] {x y z w : A} {s : ℤ}
    (f : ShiftedHom x w s) (m : ShiftedHom y z s) [IsIso m] (e : z ≅ w) :
    f = (f ≫ e.inv⟦s⟧' ≫ inv m) ≫ m ≫ e.hom⟦s⟧' := by
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- An exact functor carries the map on cohomology induced by a morphism `K ⟶ K'⟦s⟧` to the map
induced by its image. For `s = 1` these are the connecting maps. -/
theorem exactHomology_shiftMap {K K' : DerivedCategory C} {s : ℤ} (f : ShiftedHom K K' s)
    (n n' : ℤ) (h : s + n = n') :
    (DerivedCategory.homologyFunctor D 0).shiftMap (ShiftedHom.map f F.mapDerivedCategory) n n' h ≫
      (F.mapDerivedCategoryHomologyIso n').hom.app K' =
    (F.mapDerivedCategoryHomologyIso n).hom.app K ≫
      F.map ((DerivedCategory.homologyFunctor C 0).shiftMap f n n' h) := by
  let M := DerivedCategory.Q.objPreimage K'
  let e : DerivedCategory.Q.obj M ≅ K' := DerivedCategory.Q.objObjPreimageIso K'
  have := modelShift_isIso M s
  have hf := factor_shifted f (modelShift M s) e
  generalize f ≫ e.inv⟦s⟧' ≫ inv (modelShift M s) = k at hf
  subst hf
  rw [shifted_three, shiftMap_three, shiftMap_three]
  exact slide F ((F.mapDerivedCategoryHomologyIso n).hom.naturality k) (model_shift F M s n n' h)
    ((F.mapDerivedCategoryHomologyIso n').hom.naturality e.hom)

end Exact

section Reflection

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
  {L : B ⥤ D} {U : D ⥤ B} [L.Additive] [U.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [TauCeti.HasKInjectiveResolutions D] (a : L ⊣ U)

omit [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [TauCeti.HasKInjectiveResolutions D] in
private theorem homotopyUnit_shift :
    NatTrans.CommShift (a.mapHomotopyCategory (.up ℤ)).unit ℤ := by
  let u : 𝟭 (CochainComplex B ℤ) ⟶
      L.mapHomologicalComplex (.up ℤ) ⋙ U.mapHomologicalComplex (.up ℤ) :=
    (Functor.mapHomologicalComplexIdIso B (.up ℤ)).inv ≫
      NatTrans.mapHomologicalComplex a.unit (.up ℤ) ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (L ⋙ U)) (.up ℤ)).inv
  have h : Functor.whiskerLeft (HomotopyCategory.quotient B (.up ℤ))
      (a.mapHomotopyCategory (.up ℤ)).unit =
      (HomotopyCategory.quotient B (.up ℤ)).rightUnitor.hom ≫
      (HomotopyCategory.quotient B (.up ℤ)).leftUnitor.inv ≫
      Functor.whiskerRight u _ ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ (U.mapHomotopyCategoryFactors _).inv ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (L.mapHomotopyCategoryFactors _).inv _ ≫
      (Functor.associator _ _ _).hom := by
    ext K
    have e : (NatTrans.mapHomologicalComplex a.unit (.up ℤ)).app K = u.app K := by
      ext i
      simp [u]
    simp only [Functor.mapHomotopyCategoryFactors, Functor.whiskerLeft_app, NatTrans.comp_app]
    simp only [Functor.comp_obj, Functor.id_obj, Functor.mapHomotopyCategory_obj,
      Adjunction.mapHomotopyCategory_unit_app, Functor.rightUnitor_hom_app,
      Functor.leftUnitor_inv_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Quotient.lift.isLift_inv, Functor.associator_inv_app, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]
    exact congrArg (HomotopyCategory.quotient B (.up ℤ)).map e
  have : NatTrans.CommShift (Functor.whiskerLeft (HomotopyCategory.quotient B (.up ℤ))
      (a.mapHomotopyCategory (.up ℤ)).unit) ℤ := by
    rw [h]
    infer_instance
  exact TauCeti.natTrans_commShift_of_whiskerLeft (HomotopyCategory.quotient B (.up ℤ))

private theorem derivedUnit_app (K : HomotopyCategory B (.up ℤ)) :
    (derivedReflection a).unit.app (DerivedCategory.Qh.obj K) ≫
        U.rightDerivedFunctor.map (L.mapDerivedCategoryFactorsh.hom.app K) =
      DerivedCategory.Qh.map ((a.mapHomotopyCategory (.up ℤ)).unit.app K) ≫
        U.rightDerivedFunctorUnith.app ((L.mapHomotopyCategory (.up ℤ)).obj K) := by
  have : L.mapDerivedCategory.IsLeftDerivedFunctor L.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso B (.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ L.mapDerivedCategoryFactorsh
  have : (L.mapDerivedCategory ⋙ U.rightDerivedFunctor).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫
        Functor.whiskerRight L.mapDerivedCategoryFactorsh.hom U.rightDerivedFunctor)
      (HomotopyCategory.quasiIso B (.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight L.mapDerivedCategoryFactorsh U.rightDerivedFunctor)
  exact (a.mapHomotopyCategory (.up ℤ)).derivedη_fac_app (HomotopyCategory.quasiIso B (.up ℤ))
    L.mapDerivedCategoryFactorsh.hom U.rightDerivedFunctorUnith K

/-- The derived reflection is compatible with shifts. -/
theorem derivedReflection_shift : (derivedReflection a).CommShift ℤ := by
  have := homotopyUnit_shift a
  refine Adjunction.CommShift.mk' _ _ ?_
  have h : Functor.whiskerLeft DerivedCategory.Qh (derivedReflection a).unit =
      DerivedCategory.Qh.rightUnitor.hom ≫ DerivedCategory.Qh.leftUnitor.inv ≫
      Functor.whiskerRight (a.mapHomotopyCategory (.up ℤ)).unit DerivedCategory.Qh ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ U.rightDerivedFunctorUnith ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight L.mapDerivedCategoryFactorsh.inv _ ≫
      (Functor.associator _ _ _).hom := by
    ext K
    rw [← cancel_mono (U.rightDerivedFunctor.map (L.mapDerivedCategoryFactorsh.hom.app K))]
    simp [derivedUnit_app, ← Functor.map_comp]
  have : NatTrans.CommShift
      (Functor.whiskerLeft DerivedCategory.Qh (derivedReflection a).unit) ℤ := by
    rw [h]
    infer_instance
  have := Localization.essSurj (DerivedCategory.Qh (C := B))
    (HomotopyCategory.quasiIso B (.up ℤ))
  exact TauCeti.natTrans_commShift_of_whiskerLeft (DerivedCategory.Qh (C := B))

private theorem reflect_paste {A : Type*} [Category* A] {a b c d d' e : A} {f : a ⟶ b}
    {i : c ≅ a} {j : d ≅ b} {g : c ⟶ d} {p : d ⟶ d'} {q : c ⟶ e} {k : e ⟶ d'}
    (h₁ : g ≫ j.hom = i.hom ≫ f) (h₂ : g ≫ p = q ≫ k) :
    f ≫ j.inv ≫ p = (i.inv ≫ q) ≫ k := by
  rw [Category.assoc, ← h₂, Iso.eq_inv_comp, ← reassoc_of% h₁, Iso.hom_inv_id_assoc]

/-- The reflected comparison respects the maps on cohomology induced by a morphism `K ⟶ K'⟦s⟧`. -/
theorem reflectHomologyHom_shiftMap {K K' : DerivedCategory D} {s : ℤ} (f : ShiftedHom K K' s)
    (n n' : ℤ) (h : s + n = n') :
    L.map ((DerivedCategory.homologyFunctor B 0).shiftMap
        (ShiftedHom.map f U.rightDerivedFunctor) n n' h) ≫ (reflectHomologyHom a n').app K' =
      (reflectHomologyHom a n).app K ≫
        (DerivedCategory.homologyFunctor D 0).shiftMap f n n' h := by
  have := derivedReflection_shift a
  let H := DerivedCategory.homologyFunctor D 0
  have h₂ := ShiftedHom.map_naturality f (derivedReflection a).counit
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.id_map, ShiftedHom.comp_map] at h₂
  exact reflect_paste (i := (L.mapDerivedCategoryHomologyIso n).app _)
    (j := (L.mapDerivedCategoryHomologyIso n').app _)
    (exactHomology_shiftMap L (ShiftedHom.map f U.rightDerivedFunctor) n n' h)
    ((H.shiftMap_comp _ _ n n' h).symm.trans
      ((congrArg (fun t => H.shiftMap t n n' h) h₂).trans (H.shiftMap_comp' _ _ n n' h)))

/-- The underlying map respects the maps on cohomology induced by a morphism `K ⟶ K'⟦s⟧`. -/
theorem underlyingHomology_shiftMap {K K' : DerivedCategory D} {s : ℤ} (f : ShiftedHom K K' s)
    (n n' : ℤ) (h : s + n = n') :
    (DerivedCategory.homologyFunctor B 0).shiftMap
        (ShiftedHom.map f U.rightDerivedFunctor) n n' h ≫ (underlyingHomology a n').app K' =
      (underlyingHomology a n).app K ≫
        U.map ((DerivedCategory.homologyFunctor D 0).shiftMap f n n' h) := by
  have h₁ := a.unit.naturality ((DerivedCategory.homologyFunctor B 0).shiftMap
    (ShiftedHom.map f U.rightDerivedFunctor) n n' h)
  have h₂ := congrArg U.map (reflectHomologyHom_shiftMap a f n n' h)
  rw [Functor.map_comp, Functor.map_comp] at h₂
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

end Reflection

end Masullo.ADIV.PrimeComparison.HodgeTateChart
