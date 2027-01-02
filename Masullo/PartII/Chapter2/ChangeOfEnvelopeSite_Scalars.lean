module

public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Cohomology
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsTheta
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.ScalarUnit
import StacksFrontier.Homology.DerivedIndexing.SingleDegreeUnit
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons

/-!
# Restriction of derived sections and restriction of scalars

Complete, Part II, Lemma II.3.3.3.1, p. 179 (setup). Let `α` and `β` be exact functors, such as
restriction of scalars for sheaves and for modules, and let `F` and `G` be functors of global
sections with `α ⋙ G ≅ F ⋙ β`. A map `θ : M₀ → α M` induces `scalarMap : RG(M₀) → β(RF(M))`. This
module proves that `scalarMap` commutes with restriction of derived sections
(`scalarMap_restrict`). The case of interest is the map `RΓ(O) → RΓ(Ô)`. The computation of the base
change isomorphism on units follows `Chapter3.PrimewiseComparisonStructure_ChartStringsTheta`, where
the corresponding statements are private.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.ChartSite Stacks.Cohomology.BoundedBelowComplexes
open Masullo.ADIV Masullo.ADIV.StringCobar Stacks.DerivedCategoryComparisons
open Masullo.PartII.Chapter3.EtaleRestriction Masullo.ADIV.PrimewiseComparisonUncompleted

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (U : C ⥤ D) [U.Additive]

/-- The bounded below complex of the image of an object in degree zero. -/
@[expose] def singleImage (M : C) : inDegreeZero (U.obj M) ⟶
    U.mapCochainComplexPlus.obj (inDegreeZero M) :=
  ObjectProperty.homMk
    ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app M)

variable [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- An exact functor on the bounded below derived categories and on complexes. -/
@[expose] def plusFactors :
    Plus.Q ⋙ U.mapDerivedCategoryPlus ≅ U.mapCochainComplexPlus ⋙ Plus.Q :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _ (U.mapDerivedCategoryFactors.app K.obj))
    (by intro K M g; apply ObjectProperty.hom_ext
        exact U.mapDerivedCategoryFactors.hom.naturality g.hom)

private theorem scalar_factorPlus (K : CochainComplex.Plus C) :
    (Plus.quotientCompQhIso D).inv.app (U.mapCochainComplexPlus.obj K) ≫
        U.mapDerivedCategoryPlusFactorsh.inv.app ((HomotopyCategory.Plus.quotient _).obj K) =
      (plusFactors U).inv.app K ≫
        U.mapDerivedCategoryPlus.map ((Plus.quotientCompQhIso C).inv.app K) := by
  apply Plus.ι.map_injective
  rw [Functor.map_comp, Functor.map_comp]
  have h := mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom U K.obj
  have eh : (U.mapDerivedCategoryFactorsh.app
        ((HomotopyCategory.quotient _ _).obj K.obj) ≪≫
          (quotientCompQhIso D).app ((U.mapHomologicalComplex (.up ℤ)).obj K.obj)) =
      U.mapDerivedCategory.mapIso ((quotientCompQhIso C).app K.obj) ≪≫
        U.mapDerivedCategoryFactors.app K.obj := Iso.ext h
  exact congrArg Iso.inv eh

private theorem scalar_factorPlus_hom (K : CochainComplex.Plus C) :
    (Plus.quotientCompQhIso D).hom.app (U.mapCochainComplexPlus.obj K) ≫
        (plusFactors U).inv.app K =
      U.mapDerivedCategoryPlusFactorsh.inv.app ((HomotopyCategory.Plus.quotient _).obj K) ≫
        U.mapDerivedCategoryPlus.map ((Plus.quotientCompQhIso C).hom.app K) := by
  apply (cancel_epi ((Plus.quotientCompQhIso D).inv.app (U.mapCochainComplexPlus.obj K))).mp
  erw [Iso.inv_hom_id_app_assoc, ← Category.assoc, scalar_factorPlus, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, U.mapDerivedCategoryPlus.map_id, Category.comp_id]

omit [Abelian C] [Abelian D] in
private theorem scalar_chain {X₀ X₁ X₂ X₃ X₄ X₅ : C}
    {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {d : X₃ ⟶ X₄} {l : X₂ ⟶ X₅} {s : X₅ ⟶ X₄}
    {a' : X₁ ⟶ X₀} {f : X₀ ⟶ X₅} {t : X₀ ⟶ X₄} (h₀ : t = a ≫ b ≫ c ≫ d)
    (h₁ : c ≫ d = l ≫ s) (h₂ : b ≫ l = a' ≫ f) (h₃ : a ≫ a' = 𝟙 _) : t = f ≫ s := by
  rw [h₀, h₁, reassoc_of% h₂, reassoc_of% h₃]

private theorem scalar_mapSingle_hom (M : C) : (U.mapDerivedCategorySingleFunctor 0).hom.app M =
    U.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C 0).obj M) ≫
      Q.map ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).hom.app M) :=
  ((Iso.hom_inv_id_app_assoc U.mapDerivedCategoryFactors _ _).symm.trans (congrArg (_ ≫ ·)
    (U.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app M)))

private theorem scalar_single_hom [EnoughInjectives C] (M : C) :
    Plus.ι.map (U.mapDerivedCategoryPlusObjSingleIso M).hom =
      (U.mapDerivedCategorySingleFunctor 0).hom.app M := by
  have h := congrArg Plus.ι.map (U.mapDerivedCategoryPlusObjSingleIso_hom M)
  have hC := (Stacks.DerivedIndexing.ι_map_singleFunctorPlusIsoCompQh_hom_app (C := C) 0 M).trans
    (Stacks.DerivedIndexing.singleFunctorIsoCompQh_hom_app 0 M)
  have hD : Plus.ι.map ((Functor.singleFunctorPlusIsoCompQh (A := D) 0).inv.app (U.obj M)) =
      (quotientCompQhIso D).hom.app ((CochainComplex.singleFunctor D 0).obj (U.obj M)) :=
    congrArg Iso.inv (Iso.ext
      ((Stacks.DerivedIndexing.ι_map_singleFunctorPlusIsoCompQh_hom_app (C := D) 0 (U.obj M)).trans
        (Stacks.DerivedIndexing.singleFunctorIsoCompQh_hom_app 0 (U.obj M))) :
      Plus.ι.mapIso ((Functor.singleFunctorPlusIsoCompQh (A := D) 0).app (U.obj M)) =
        ((quotientCompQhIso D).app _).symm)
  have hs := quotientCompQhIso_hom_naturality
    ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).hom.app M)
  have hf := mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom
    U ((HomologicalComplex.single C (.up ℤ) 0).obj M)
  have hq : U.mapDerivedCategory.map ((quotientCompQhIso C).inv.app
        ((HomologicalComplex.single C (.up ℤ) 0).obj M)) ≫
      U.mapDerivedCategory.map ((quotientCompQhIso C).hom.app
        ((HomologicalComplex.single C (.up ℤ) 0).obj M)) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have hm : Plus.ι.map (Plus.Qh.map (U.mapHomotopyCategoryPlusObjSingleIso 0 M).hom) =
      Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).hom.app M)) :=
    congrArg Qh.map ((HomotopyCategory.Plus.ι D).map_preimage _)
  have hh : Plus.ι.map (U.mapDerivedCategoryPlusObjSingleIso M).hom =
      U.mapDerivedCategory.map ((quotientCompQhIso C).inv.app
        ((HomologicalComplex.single C (.up ℤ) 0).obj M)) ≫
      U.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient _ _).obj
        ((HomologicalComplex.single C (.up ℤ) 0).obj M)) ≫
      Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).hom.app M)) ≫
      (quotientCompQhIso D).hom.app ((CochainComplex.singleFunctor D 0).obj (U.obj M)) := by
    refine h.trans ?_
    erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hm, hD]
    exact congrArg (· ≫ _) (congrArg U.mapDerivedCategory.map hC)
  exact (scalar_chain hh hs hf hq).trans (scalar_mapSingle_hom U M).symm

omit [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] [Abelian D] in
private theorem scalar_zeroIso_hom (M : C) : Plus.ι.map (zeroIso M).hom =
    𝟙 (Q.obj ((CochainComplex.singleFunctor C 0).obj M)) :=
  (Plus.ι.map_preimage _).trans (Category.comp_id _)

omit [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] [Abelian D] in
private theorem scalar_zeroIso_inv (M : C) : Plus.ι.map (zeroIso M).inv =
    𝟙 (Q.obj ((CochainComplex.singleFunctor C 0).obj M)) :=
  congrArg Iso.inv (Iso.ext (scalar_zeroIso_hom M) :
    Plus.ι.mapIso (zeroIso M) = Iso.refl (Q.obj ((CochainComplex.singleFunctor C 0).obj M)))

private theorem scalar_single_inv [EnoughInjectives C] (M : C) :
    Plus.ι.map (U.mapDerivedCategoryPlusObjSingleIso M).inv =
      (U.mapDerivedCategorySingleFunctor 0).inv.app M :=
  congrArg Iso.inv (Iso.ext (scalar_single_hom U M) :
    Plus.ι.mapIso (U.mapDerivedCategoryPlusObjSingleIso M) =
      (U.mapDerivedCategorySingleFunctor 0).app M)

private theorem scalar_mapSingle_inv (M : C) : (U.mapDerivedCategorySingleFunctor 0).inv.app M =
    Q.map ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app M) ≫
      U.mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor C 0).obj M) :=
  congrArg Iso.inv (Iso.ext (scalar_mapSingle_hom U M) :
    (U.mapDerivedCategorySingleFunctor 0).app M =
      U.mapDerivedCategoryFactors.app ((CochainComplex.singleFunctor C 0).obj M) ≪≫
        Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).app M))

omit [Abelian C] in
private theorem scalar_drop {X Y : C} {a : X ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Y} (ha : a = 𝟙 _)
    (hc : c = 𝟙 _) : a ≫ b ≫ c = b := by
  rw [ha, hc, Category.id_comp, Category.comp_id]

/-- The comparison of `U M` in degree zero with the image of `M` in degree zero, by complexes. -/
theorem single_restrict [EnoughInjectives C] (M : C) :
    (zeroIso (U.obj M)).hom ≫ (U.mapDerivedCategoryPlusObjSingleIso M).inv ≫
        U.mapDerivedCategoryPlus.map (zeroIso M).inv =
      Plus.Q.map (singleImage U M) ≫ (plusFactors U).inv.app (inDegreeZero M) := by
  apply Plus.ι.map_injective
  refine Eq.trans ?_ ((scalar_mapSingle_inv U M).trans
    (Plus.ι.map_comp (Plus.Q.map (singleImage U M))
      ((plusFactors U).inv.app (inDegreeZero M))).symm)
  refine (Plus.ι.map_comp _ _).trans ((congrArg (_ ≫ ·) (Plus.ι.map_comp _ _)).trans ?_)
  exact (scalar_drop (scalar_zeroIso_hom _) ((congrArg U.mapDerivedCategory.map
    (scalar_zeroIso_inv M)).trans (U.mapDerivedCategory.map_id _))).trans (scalar_single_inv U M)

end Exact

section Exchange

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B]
  (α : A ⥤ A') [α.Additive] [PreservesFiniteLimits α] [PreservesFiniteColimits α]
  (β : B ⥤ B') [β.Additive] [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  (F : A ⥤ B) [F.Additive] (G : A' ⥤ B') [G.Additive]

omit [EnoughInjectives B] in
private theorem scalar_unitPlus (K : CochainComplex.Plus A) :
    F.rightDerivedFunctorPlusUnit.app K =
      (Plus.quotientCompQhIso B).inv.app (F.mapCochainComplexPlus.obj K) ≫
        F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient _).obj K) ≫
          F.rightDerivedFunctorPlus.map ((Plus.quotientCompQhIso A).hom.app K) := by
  have h : F.quotientCompMapHomotopyCategoryPlusIso.inv.app K = 𝟙 _ := rfl
  have aux : F.rightDerivedFunctorPlusUnit.app K =
      (Plus.quotientCompQhIso B).inv.app (F.mapCochainComplexPlus.obj K) ≫
        Plus.Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K) ≫
        F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient _).obj K) ≫
          F.rightDerivedFunctorPlus.map ((Plus.quotientCompQhIso A).hom.app K) :=
    F.rightDerivedFunctorPlusUnit_app K
  rw [aux]
  erw [h, Plus.Qh.map_id, Category.id_comp]

/-- The base change isomorphism of derived functors on the units of the derived functors. -/
theorem scalar_exchange (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) (K : CochainComplex.Plus A) :
    G.rightDerivedFunctorPlusUnit.app (α.mapCochainComplexPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map ((plusFactors α).inv.app K) ≫
        (derivedBaseChangePlusIso α β F G e ha).hom.app (Plus.Q.obj K) =
      Plus.Q.map (e.hom.mapCochainComplexPlus.app K) ≫
        (plusFactors β).inv.app (F.mapCochainComplexPlus.obj K) ≫
          β.mapDerivedCategoryPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  let d := derivedBaseChangePlusIso α β F G e ha
  have hd := d.hom.naturality ((Plus.quotientCompQhIso A).hom.app K)
  dsimp only [Functor.comp_map] at hd
  have he := (Plus.quotientCompQhIso B').inv.naturality (e.hom.mapCochainComplexPlus.app K)
  dsimp only [Functor.comp_map] at he
  have h := PrimeComparison.CrystallineTower.Linear.Transition.scalar_unit α β F G e ha
    ((HomotopyCategory.Plus.quotient _).obj K)
  erw [scalar_unitPlus G, scalar_unitPlus F, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc,
    scalar_factorPlus_hom, Functor.map_comp, Category.assoc (G.rightDerivedFunctorPlus.map _), hd,
    ← Category.assoc _ (d.hom.app _), ← Category.assoc (G.rightDerivedFunctorPlusUnith.app _), h]
  erw [← Category.assoc, ← Category.assoc, ← he, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc ((Plus.quotientCompQhIso B').inv.app _),
    scalar_factorPlus β (F.mapCochainComplexPlus.obj K),
    Category.assoc, β.mapDerivedCategoryPlus.map_comp ((Plus.quotientCompQhIso B).inv.app _),
    β.mapDerivedCategoryPlus.map_comp (F.rightDerivedFunctorPlusUnith.app _)]

omit [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B] [Abelian A] [Abelian A']
  [Abelian B] [Abelian B'] in
private theorem paste_natural {X₀ X₁ X₂ X₃ X₄ X₅ : B'} {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₀ ⟶ X₃}
    {d : X₃ ⟶ X₂} {m : X₂ ⟶ X₄} {n : X₃ ⟶ X₅} {q : X₅ ⟶ X₄} (h : a ≫ b = c ≫ d)
    (h' : d ≫ m = n ≫ q) : a ≫ b ≫ m = (c ≫ n) ≫ q := by
  rw [reassoc_of% h, h', Category.assoc]

/-- The base change map `RG(α K) → β(RF(K))` for a complex `K`. -/
@[expose] def scalarArrow (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) (K : CochainComplex.Plus A) :
    G.rightDerivedFunctorPlus.obj (Plus.Q.obj (α.mapCochainComplexPlus.obj K)) ⟶
      β.mapDerivedCategoryPlus.obj (F.rightDerivedFunctorPlus.obj (Plus.Q.obj K)) :=
  G.rightDerivedFunctorPlus.map ((plusFactors α).inv.app K) ≫
    (derivedBaseChangePlusIso α β F G e ha).hom.app (Plus.Q.obj K)

/-- The base change map on the units of the derived functors. -/
theorem unit_scalarArrow (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) (K : CochainComplex.Plus A) :
    G.rightDerivedFunctorPlusUnit.app (α.mapCochainComplexPlus.obj K) ≫
        scalarArrow α β F G e ha K =
      Plus.Q.map (e.hom.mapCochainComplexPlus.app K) ≫
        (plusFactors β).inv.app (F.mapCochainComplexPlus.obj K) ≫
          β.mapDerivedCategoryPlus.map (F.rightDerivedFunctorPlusUnit.app K) :=
  scalar_exchange α β F G e ha K

/-- The base change map is natural in the complex. -/
theorem scalarArrow_natural (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) {K L : CochainComplex.Plus A}
    (t : K ⟶ L) :
    G.rightDerivedFunctorPlus.map (Plus.Q.map (α.mapCochainComplexPlus.map t)) ≫
        scalarArrow α β F G e ha L =
      scalarArrow α β F G e ha K ≫
        β.mapDerivedCategoryPlus.map (F.rightDerivedFunctorPlus.map (Plus.Q.map t)) := by
  have h₁ := congrArg G.rightDerivedFunctorPlus.map ((plusFactors α).inv.naturality t)
  have h₂ := (derivedBaseChangePlusIso α β F G e ha).hom.naturality (Plus.Q.map t)
  exact paste_natural ((G.rightDerivedFunctorPlus.map_comp _ _).symm.trans
    (h₁.trans (G.rightDerivedFunctorPlus.map_comp _ _))) h₂

end Exchange

/-! ### Two diagram chases -/

section Paste

variable {M : Type*} [Category* M]

private theorem paste_unit {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ X₁₁ : M}
    {u : X₀ ⟶ X₁} {s : X₁ ⟶ X₂} {a : X₀ ⟶ X₃} {f : X₃ ⟶ X₄} {v : X₄ ⟶ X₂} {p : X₂ ⟶ X₅}
    {rr : X₄ ⟶ X₆} {w : X₆ ⟶ X₅} {br : X₃ ⟶ X₇} {f' : X₇ ⟶ X₆}
    {p' : X₁ ⟶ X₈} {c : X₀ ⟶ X₉} {u' : X₉ ⟶ X₈} {gs : X₉ ⟶ X₁₀} {u'' : X₁₀ ⟶ X₁₁}
    {rs : X₈ ⟶ X₁₁} {s' : X₁₁ ⟶ X₅} {a' : X₁₀ ⟶ X₇}
    (hu : IsIso u) (h₁ : u ≫ s = a ≫ f ≫ v) (h₂ : v ≫ p = rr ≫ w) (h₃ : br ≫ f' = f ≫ rr)
    (h₄ : u ≫ p' = c ≫ u') (h₅ : gs ≫ u'' = u' ≫ rs) (h₆ : u'' ≫ s' = a' ≫ f' ≫ w)
    (h₇ : a ≫ br = c ≫ gs ≫ a') : s ≫ p = p' ≫ rs ≫ s' := by
  rw [← cancel_epi u, reassoc_of% h₁, h₂, ← reassoc_of% h₃, reassoc_of% h₇, reassoc_of% h₄,
    ← reassoc_of% h₅, h₆]

private theorem paste_cancel {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ Y₀ Y₁ : M}
    {a : X₀ ⟶ Y₀} {s : Y₀ ⟶ Y₁} {s₀ : X₀ ⟶ X₁} {b : X₁ ⟶ Y₁} {p : Y₁ ⟶ X₃} {p₀ : X₁ ⟶ X₂}
    {X : X₂ ⟶ X₃} {q : Y₀ ⟶ X₅} {q₀ : X₀ ⟶ X₄} {c : X₄ ⟶ X₅} {t : X₅ ⟶ X₇} {t₀ : X₄ ⟶ X₆}
    {d : X₆ ⟶ X₇} {z : X₇ ⟶ X₃} {z₀ : X₆ ⟶ X₂} (hX : IsIso X)
    (h₁ : a ≫ s = s₀ ≫ b) (h₂ : b ≫ p = p₀ ≫ X) (h₃ : a ≫ q = q₀ ≫ c) (h₄ : c ≫ t = t₀ ≫ d)
    (h₅ : d ≫ z = z₀ ≫ X) (h : s ≫ p = q ≫ t ≫ z) : s₀ ≫ p₀ = q₀ ≫ t₀ ≫ z₀ := by
  rw [← cancel_mono X, Category.assoc, ← h₂, ← reassoc_of% h₁, h, reassoc_of% h₃,
    reassoc_of% h₄, h₅]
  simp only [Category.assoc]

private theorem paste_four {X₀ X₁ X₂ X₃ X₄ : M} {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₁ ⟶ X₃}
    {d : X₃ ⟶ X₂} {x : X₂ ⟶ X₄} {t : X₀ ⟶ X₃} (h : b = c ≫ d) (h' : t = a ≫ c) :
    a ≫ b ≫ x = t ≫ d ≫ x := by
  rw [h, h', Category.assoc, Category.assoc]

private theorem paste_five {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : M} {t : X₀ ⟶ X₁} {s : X₁ ⟶ X₂}
    {z : X₂ ⟶ X₃} {o : X₃ ⟶ X₄} {o' : X₁ ⟶ X₅} {m : X₅ ⟶ X₄} {u : X₀ ⟶ X₅} {z₀ : X₀ ⟶ X₆}
    {u₁ : X₆ ⟶ X₄} {i : X₆ ⟶ X₇} {j : X₇ ⟶ X₃}
    (h : o' ≫ m = s ≫ z ≫ o) (h' : t ≫ o' = u) (h₁ : u ≫ m = z₀ ≫ u₁)
    (h₂ : i ≫ j ≫ o = u₁) : (t ≫ s ≫ z) ≫ o = (z₀ ≫ i ≫ j) ≫ o := by
  simp only [Category.assoc]
  rw [h₂, ← h₁, ← h', ← h, Category.assoc]

private theorem paste_zero {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ : M}
    {t : X₀ ⟶ X₁} {s : X₁ ⟶ X₂} {p : X₂ ⟶ X₃} {f : X₃ ⟶ X₄} {q : X₁ ⟶ X₅} {g : X₅ ⟶ X₆}
    {s₁ : X₆ ⟶ X₃} {q₀ : X₀ ⟶ X₇} {t' : X₇ ⟶ X₅} {z : X₆ ⟶ X₈} {s₂ : X₈ ⟶ X₄} {z₀ : X₇ ⟶ X₉}
    {t₁ : X₉ ⟶ X₈} (h₁ : s ≫ p = q ≫ g ≫ s₁) (h₂ : t ≫ q = q₀ ≫ t') (h₃ : z ≫ s₂ = s₁ ≫ f)
    (h₄ : t' ≫ g ≫ z = z₀ ≫ t₁) : (t ≫ s) ≫ p ≫ f = (q₀ ≫ z₀) ≫ t₁ ≫ s₂ := by
  rw [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, ← h₃, Category.assoc, ← reassoc_of% h₄]

end Paste

/-! ### Maps of complexes in degree zero -/

section ZeroMaps

variable {B E E' : Type*} [Category* B] [Category* E] [Category* E'] [Abelian B] [Abelian E]
  [Abelian E'] (P : B ⥤ E) [P.Additive]

/-- A map of objects as a map of complexes in degree zero. -/
@[expose] def degreeZeroMap {X Y : B} (θ : X ⟶ Y) : inDegreeZero X ⟶ inDegreeZero Y :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor _ 0).map θ)

/-- The map `P(X)[0] → P(X[0])` is a section of `zeroMap`. -/
theorem singleImage_zeroMap {X : B} {Y : E} (e : P.obj X ⟶ Y) :
    singleImage P X ≫ zeroMap P e = degreeZeroMap e :=
  ObjectProperty.hom_ext _
    (Iso.inv_hom_id_assoc ((HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).app X) _)

/-- Composition of `zeroMap` with a map of the target. -/
theorem zeroMap_degreeZeroMap {X : B} {Y Z : E} (e : P.obj X ⟶ Y) (θ : Y ⟶ Z) :
    zeroMap P e ≫ degreeZeroMap θ = zeroMap P (e ≫ θ) :=
  ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((HomologicalComplex.single E (.up ℤ) 0).map_comp e θ).symm))

/-- Composition of `zeroMap` with a map of the source. -/
theorem map_degreeZeroMap_zeroMap {X Y : B} {Z : E} (θ : X ⟶ Y) (e : P.obj Y ⟶ Z) :
    P.mapCochainComplexPlus.map (degreeZeroMap θ) ≫ zeroMap P e = zeroMap P (P.map θ ≫ e) := by
  have h := (HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).hom.naturality θ
  refine ObjectProperty.hom_ext _ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))
  exact ((HomologicalComplex.single E (.up ℤ) 0).map_comp _ _).symm

end ZeroMaps

/-! ### Compatibility with restriction -/

section Restriction

variable {A A' B B' A₁ A₁' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Category* A₁] [Category* A₁'] [Abelian A] [Abelian A'] [Abelian B] [Abelian B'] [Abelian A₁]
  [Abelian A₁'] [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B]
  [EnoughInjectives A₁] [EnoughInjectives A₁']
  (α : A ⥤ A') [α.Additive] [PreservesFiniteLimits α] [PreservesFiniteColimits α]
  (α₁ : A₁ ⥤ A₁') [α₁.Additive] [PreservesFiniteLimits α₁] [PreservesFiniteColimits α₁]
  (β : B ⥤ B') [β.Additive] [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  (F : A ⥤ B) [F.Additive] (G : A' ⥤ B') [G.Additive]
  (F₁ : A₁ ⥤ B) [F₁.Additive] (G₁ : A₁' ⥤ B') [G₁.Additive]
  (P : A ⥤ A₁) [P.Additive] (P' : A' ⥤ A₁') [P'.Additive]

private theorem scalarArrow_restrict_injective (e : α ⋙ G ≅ F ⋙ β) (e₁ : α₁ ⋙ G₁ ≅ F₁ ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I))
    (ha₁ : ∀ I : A₁, Injective I → G₁.rightAcyclic (α₁.obj I))
    (hα : ∀ I : A, Injective I → Injective (α.obj I))
    (σ : α ⋙ P' ⟶ P ⋙ α₁) (r : F ⟶ P ⋙ F₁) (r' : G ⟶ P' ⋙ G₁)
    (ρ : Plus.Q ⋙ F.rightDerivedFunctorPlus ⟶
      P.mapCochainComplexPlus ⋙ Plus.Q ⋙ F₁.rightDerivedFunctorPlus)
    (ρ' : Plus.Q ⋙ G.rightDerivedFunctorPlus ⟶
      P'.mapCochainComplexPlus ⋙ Plus.Q ⋙ G₁.rightDerivedFunctorPlus)
    (hρ : ∀ K, F.rightDerivedFunctorPlusUnit.app K ≫ ρ.app K =
      Plus.Q.map (r.mapCochainComplexPlus.app K) ≫
        F₁.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj K))
    (hρ' : ∀ K, G.rightDerivedFunctorPlusUnit.app K ≫ ρ'.app K =
      Plus.Q.map (r'.mapCochainComplexPlus.app K) ≫
        G₁.rightDerivedFunctorPlusUnit.app (P'.mapCochainComplexPlus.obj K))
    (h : ∀ M : A, e.hom.app M ≫ β.map (r.app M) =
      r'.app (α.obj M) ≫ G₁.map (σ.app M) ≫ e₁.hom.app (P.obj M))
    (K : CochainComplex.Plus A) (hK : ∀ n, Injective (K.obj.X n)) :
    scalarArrow α β F G e ha K ≫ β.mapDerivedCategoryPlus.map (ρ.app K) =
      ρ'.app (α.mapCochainComplexPlus.obj K) ≫
        G₁.rightDerivedFunctorPlus.map (Plus.Q.map (σ.mapCochainComplexPlus.app K)) ≫
          scalarArrow α₁ β F₁ G₁ e₁ ha₁ (P.mapCochainComplexPlus.obj K) := by
  have hu : IsIso (G.rightDerivedFunctorPlusUnit.app (α.mapCochainComplexPlus.obj K)) :=
    unit_isIso_of_injective G _ (fun n => hα _ (hK n))
  have h₁ := unit_scalarArrow α β F G e ha K
  have h₂ := congrArg β.mapDerivedCategoryPlus.map (hρ K)
  have h₃ := (plusFactors β).inv.naturality (r.mapCochainComplexPlus.app K)
  have h₄ := hρ' (α.mapCochainComplexPlus.obj K)
  have h₅ := G₁.rightDerivedFunctorPlusUnit.naturality (σ.mapCochainComplexPlus.app K)
  have h₆ := unit_scalarArrow α₁ β F₁ G₁ e₁ ha₁ (P.mapCochainComplexPlus.obj K)
  have h₇ : e.hom.mapCochainComplexPlus.app K ≫
        β.mapCochainComplexPlus.map (r.mapCochainComplexPlus.app K) =
      r'.mapCochainComplexPlus.app (α.mapCochainComplexPlus.obj K) ≫
        G₁.mapCochainComplexPlus.map (σ.mapCochainComplexPlus.app K) ≫
          e₁.hom.mapCochainComplexPlus.app (P.mapCochainComplexPlus.obj K) := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    exact h (K.obj.X n)
  refine paste_unit hu h₁ ((β.mapDerivedCategoryPlus.map_comp _ _).symm.trans
    (h₂.trans (β.mapDerivedCategoryPlus.map_comp _ _))) h₃ h₄ h₅ h₆ ?_
  exact (Plus.Q.map_comp _ _).symm.trans ((congrArg Plus.Q.map h₇).trans
    ((Plus.Q.map_comp _ _).trans (congrArg (_ ≫ ·) (Plus.Q.map_comp _ _))))

/-- Let `ρ` and `ρ'` be the maps of derived functors induced by maps `r : F → F₁ P` and
`r' : G → G₁ P'` of sections. If the base change isomorphisms of the underived functors commute with
`r` and `r'`, the base change maps of the derived functors commute with `ρ` and `ρ'`. -/
theorem scalarArrow_restrict (e : α ⋙ G ≅ F ⋙ β) (e₁ : α₁ ⋙ G₁ ≅ F₁ ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I))
    (ha₁ : ∀ I : A₁, Injective I → G₁.rightAcyclic (α₁.obj I))
    (hα : ∀ I : A, Injective I → Injective (α.obj I))
    (σ : α ⋙ P' ⟶ P ⋙ α₁) (r : F ⟶ P ⋙ F₁) (r' : G ⟶ P' ⋙ G₁)
    (ρ : Plus.Q ⋙ F.rightDerivedFunctorPlus ⟶
      P.mapCochainComplexPlus ⋙ Plus.Q ⋙ F₁.rightDerivedFunctorPlus)
    (ρ' : Plus.Q ⋙ G.rightDerivedFunctorPlus ⟶
      P'.mapCochainComplexPlus ⋙ Plus.Q ⋙ G₁.rightDerivedFunctorPlus)
    (hρ : ∀ K, F.rightDerivedFunctorPlusUnit.app K ≫ ρ.app K =
      Plus.Q.map (r.mapCochainComplexPlus.app K) ≫
        F₁.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj K))
    (hρ' : ∀ K, G.rightDerivedFunctorPlusUnit.app K ≫ ρ'.app K =
      Plus.Q.map (r'.mapCochainComplexPlus.app K) ≫
        G₁.rightDerivedFunctorPlusUnit.app (P'.mapCochainComplexPlus.obj K))
    (hP : ∀ K : CochainComplex.Plus A, IsIso (Plus.Q.map
      (P.mapCochainComplexPlus.map (toInjectiveModel K))))
    (h : ∀ M : A, e.hom.app M ≫ β.map (r.app M) =
      r'.app (α.obj M) ≫ G₁.map (σ.app M) ≫ e₁.hom.app (P.obj M))
    (K : CochainComplex.Plus A) :
    scalarArrow α β F G e ha K ≫ β.mapDerivedCategoryPlus.map (ρ.app K) =
      ρ'.app (α.mapCochainComplexPlus.obj K) ≫
        G₁.rightDerivedFunctorPlus.map (Plus.Q.map (σ.mapCochainComplexPlus.app K)) ≫
          scalarArrow α₁ β F₁ G₁ e₁ ha₁ (P.mapCochainComplexPlus.obj K) := by
  have hi := hP K
  have hn₁ := scalarArrow_natural α β F G e ha (toInjectiveModel K)
  have hn₂ := congrArg β.mapDerivedCategoryPlus.map (ρ.naturality (toInjectiveModel K))
  have hn₃ := ρ'.naturality (α.mapCochainComplexPlus.map (toInjectiveModel K))
  have hn₄ := congrArg (fun z => G₁.rightDerivedFunctorPlus.map (Plus.Q.map z))
    (σ.mapCochainComplexPlus.naturality (toInjectiveModel K))
  have hn₅ := scalarArrow_natural α₁ β F₁ G₁ e₁ ha₁
    (P.mapCochainComplexPlus.map (toInjectiveModel K))
  have hL := scalarArrow_restrict_injective α α₁ β F G F₁ G₁ P P' e e₁ ha ha₁ hα σ r r' ρ ρ' hρ hρ'
    h
    (injectiveModel K) (injectiveModel_injective K)
  refine paste_cancel (X := β.mapDerivedCategoryPlus.map (F₁.rightDerivedFunctorPlus.map
    (Plus.Q.map (P.mapCochainComplexPlus.map (toInjectiveModel K))))) inferInstance hn₁
    ((β.mapDerivedCategoryPlus.map_comp _ _).symm.trans
      (hn₂.trans (β.mapDerivedCategoryPlus.map_comp _ _))) hn₃ ?_ hn₅ hL
  exact ((congrArg G₁.rightDerivedFunctorPlus.map (Plus.Q.map_comp _ _)).trans
    (G₁.rightDerivedFunctorPlus.map_comp _ _)).symm.trans (hn₄.trans
      ((congrArg G₁.rightDerivedFunctorPlus.map (Plus.Q.map_comp _ _)).trans
        (G₁.rightDerivedFunctorPlus.map_comp _ _)))

omit [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B] [EnoughInjectives A₁]
  [EnoughInjectives A₁'] in
private theorem scalarZero_square (σ : α ⋙ P' ⟶ P ⋙ α₁) {M : A} {M₀ : A'} (θ : M₀ ⟶ α.obj M)
    {N : A₁} {N₀ : A₁'} (θ₁ : N₀ ⟶ α₁.obj N) (a : P.obj M ⟶ N) (a₀ : P'.obj M₀ ⟶ N₀)
    (hs : P'.map θ ≫ σ.app M ≫ α₁.map a = a₀ ≫ θ₁) :
    P'.mapCochainComplexPlus.map (degreeZeroMap θ ≫ singleImage α M) ≫
        σ.mapCochainComplexPlus.app (inDegreeZero M) ≫
          α₁.mapCochainComplexPlus.map (zeroMap P a) =
      zeroMap P' a₀ ≫ degreeZeroMap θ₁ ≫ singleImage α₁ N := by
  have hz := zeroMap_isIso α₁ (𝟙 (α₁.obj N)) inferInstance
  refine (cancel_mono (zeroMap α₁ (𝟙 (α₁.obj N)))).mp ?_
  have h := zeroMap_square α P' P α₁ σ (𝟙 (α.obj M)) (σ.app M ≫ α₁.map a) a (𝟙 (α₁.obj N))
    (by rw [P'.map_id, Category.id_comp, Category.comp_id])
  have h₁ : degreeZeroMap θ ≫ singleImage α M ≫ zeroMap α (𝟙 (α.obj M)) = degreeZeroMap θ := by
    rw [singleImage_zeroMap]
    exact ObjectProperty.hom_ext _
      (((CochainComplex.singleFunctor _ 0).map_comp θ (𝟙 _)).symm.trans
        (congrArg (CochainComplex.singleFunctor _ 0).map (Category.comp_id θ)))
  have h₂ : degreeZeroMap θ₁ ≫ singleImage α₁ N ≫ zeroMap α₁ (𝟙 (α₁.obj N)) =
      degreeZeroMap θ₁ := by
    rw [singleImage_zeroMap]
    exact ObjectProperty.hom_ext _
      (((CochainComplex.singleFunctor _ 0).map_comp θ₁ (𝟙 _)).symm.trans
        (congrArg (CochainComplex.singleFunctor _ 0).map (Category.comp_id θ₁)))
  have h₃ : P'.mapCochainComplexPlus.map (degreeZeroMap θ ≫ singleImage α M) ≫
      P'.mapCochainComplexPlus.map (zeroMap α (𝟙 (α.obj M))) =
        P'.mapCochainComplexPlus.map (degreeZeroMap θ) :=
    (P'.mapCochainComplexPlus.map_comp _ _).symm.trans
      (congrArg P'.mapCochainComplexPlus.map ((Category.assoc _ _ _).trans h₁))
  have h₄ := map_degreeZeroMap_zeroMap P' θ (σ.app M ≫ α₁.map a)
  have h₅ := zeroMap_degreeZeroMap P' a₀ θ₁
  exact paste_five h h₃ (h₄.trans ((congrArg (zeroMap P') hs).trans h₅.symm)) h₂

/-- The map `RG(M₀) → β(RF(M))` given by a map `θ : M₀ → α(M)` of objects in degree zero. -/
@[expose] def scalarMap (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) {M : A} {M₀ : A'} (θ : M₀ ⟶ α.obj M) :
    G.rightDerivedFunctorPlus.obj (Plus.Q.obj (inDegreeZero M₀)) ⟶
      β.mapDerivedCategoryPlus.obj (F.rightDerivedFunctorPlus.obj (Plus.Q.obj (inDegreeZero M))) :=
  G.rightDerivedFunctorPlus.map (Plus.Q.map (degreeZeroMap θ)) ≫
    G.rightDerivedFunctorPlus.map ((zeroIso (α.obj M)).hom ≫
      (α.mapDerivedCategoryPlusObjSingleIso M).inv ≫
        α.mapDerivedCategoryPlus.map (zeroIso M).inv) ≫
    (derivedBaseChangePlusIso α β F G e ha).hom.app (Plus.Q.obj (inDegreeZero M))

omit [EnoughInjectives A₁] [EnoughInjectives A₁'] in
/-- The map `scalarMap` is the map of complexes `M₀[0] → α(M[0])` followed by base change. -/
theorem scalarMap_eq (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) {M : A} {M₀ : A'} (θ : M₀ ⟶ α.obj M) :
    scalarMap α β F G e ha θ =
      G.rightDerivedFunctorPlus.map (Plus.Q.map (degreeZeroMap θ ≫ singleImage α M)) ≫
        scalarArrow α β F G e ha (inDegreeZero M) := by
  have h₁ := (congrArg G.rightDerivedFunctorPlus.map (single_restrict α M)).trans
    (G.rightDerivedFunctorPlus.map_comp _ _)
  have h₂ := (congrArg G.rightDerivedFunctorPlus.map
    (Plus.Q.map_comp (degreeZeroMap θ) (singleImage α M))).trans
      (G.rightDerivedFunctorPlus.map_comp _ _)
  exact paste_four h₁ h₂

/-- The map `RG(M₀) → β(RF(M))` of a map `θ : M₀ → α(M)` commutes with restriction. -/
theorem scalarMap_restrict (e : α ⋙ G ≅ F ⋙ β) (e₁ : α₁ ⋙ G₁ ≅ F₁ ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I))
    (ha₁ : ∀ I : A₁, Injective I → G₁.rightAcyclic (α₁.obj I))
    (hα : ∀ I : A, Injective I → Injective (α.obj I))
    (σ : α ⋙ P' ⟶ P ⋙ α₁) (r : F ⟶ P ⋙ F₁) (r' : G ⟶ P' ⋙ G₁)
    (ρ : Plus.Q ⋙ F.rightDerivedFunctorPlus ⟶
      P.mapCochainComplexPlus ⋙ Plus.Q ⋙ F₁.rightDerivedFunctorPlus)
    (ρ' : Plus.Q ⋙ G.rightDerivedFunctorPlus ⟶
      P'.mapCochainComplexPlus ⋙ Plus.Q ⋙ G₁.rightDerivedFunctorPlus)
    (hρ : ∀ K, F.rightDerivedFunctorPlusUnit.app K ≫ ρ.app K =
      Plus.Q.map (r.mapCochainComplexPlus.app K) ≫
        F₁.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj K))
    (hρ' : ∀ K, G.rightDerivedFunctorPlusUnit.app K ≫ ρ'.app K =
      Plus.Q.map (r'.mapCochainComplexPlus.app K) ≫
        G₁.rightDerivedFunctorPlusUnit.app (P'.mapCochainComplexPlus.obj K))
    (hP : ∀ K : CochainComplex.Plus A, IsIso (Plus.Q.map
      (P.mapCochainComplexPlus.map (toInjectiveModel K))))
    (h : ∀ M : A, e.hom.app M ≫ β.map (r.app M) =
      r'.app (α.obj M) ≫ G₁.map (σ.app M) ≫ e₁.hom.app (P.obj M))
    {M : A} {M₀ : A'} (θ : M₀ ⟶ α.obj M) {N : A₁} {N₀ : A₁'} (θ₁ : N₀ ⟶ α₁.obj N)
    (a : P.obj M ⟶ N) (a₀ : P'.obj M₀ ⟶ N₀)
    (hs : P'.map θ ≫ σ.app M ≫ α₁.map a = a₀ ≫ θ₁) :
    scalarMap α β F G e ha θ ≫ β.mapDerivedCategoryPlus.map (ρ.app (inDegreeZero M) ≫
        F₁.rightDerivedFunctorPlus.map (Plus.Q.map (zeroMap P a))) =
      (ρ'.app (inDegreeZero M₀) ≫
        G₁.rightDerivedFunctorPlus.map (Plus.Q.map (zeroMap P' a₀))) ≫
          scalarMap α₁ β F₁ G₁ e₁ ha₁ θ₁ := by
  have h₁ := scalarArrow_restrict α α₁ β F G F₁ G₁ P P' e e₁ ha ha₁ hα σ r r' ρ ρ' hρ hρ' hP h
    (inDegreeZero M)
  have h₂ := ρ'.naturality (degreeZeroMap θ ≫ singleImage α M)
  have h₃ := scalarArrow_natural α₁ β F₁ G₁ e₁ ha₁ (zeroMap P a)
  have h₄ := congrArg (fun z => G₁.rightDerivedFunctorPlus.map (Plus.Q.map z))
    (scalarZero_square α α₁ P P' σ θ θ₁ a a₀ hs)
  rw [scalarMap_eq, scalarMap_eq]
  refine (congrArg (_ ≫ ·) (β.mapDerivedCategoryPlus.map_comp _ _)).trans ?_
  refine paste_zero h₁ h₂ h₃ ?_
  have c : ∀ {X Y Z : CochainComplex.Plus A₁'} (x : X ⟶ Y) (y : Y ⟶ Z),
      G₁.rightDerivedFunctorPlus.map (Plus.Q.map (x ≫ y)) =
        G₁.rightDerivedFunctorPlus.map (Plus.Q.map x) ≫
          G₁.rightDerivedFunctorPlus.map (Plus.Q.map y) :=
    fun x y => (Plus.Q ⋙ G₁.rightDerivedFunctorPlus).map_comp x y
  exact ((c _ _).trans (congrArg (_ ≫ ·) (c _ _))).symm.trans (h₄.trans (c _ _))

end Restriction

end Masullo.PartII.Chapter2.ChangeOfEnvelope
