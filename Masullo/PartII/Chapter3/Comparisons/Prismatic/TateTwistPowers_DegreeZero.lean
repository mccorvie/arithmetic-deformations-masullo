module

public import Masullo.Foundations.ChartSite.Cohomology
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusCompIsoh

/-!
# Exact functors on objects in degree zero

For an exact functor `F` between abelian categories the derived functor takes an object in degree
zero to the value of `F`, in degree zero. We record that this comparison is compatible with
isomorphisms `F ⋙ G ≅ H` of exact functors. It is used to follow a sheaf through the projection
formula of Complete, §II.3.8.1, p. 206.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations.ChartSite (inDegreeZero)

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]

section One

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The value of an exact functor on an object in degree zero, in the derived category. -/
def degreeZeroMap (M : C) :
    F.mapDerivedCategory.obj (DerivedCategory.Q.obj (inDegreeZero M).obj) ≅
      DerivedCategory.Q.obj (inDegreeZero (F.obj M)).obj :=
  F.mapDerivedCategoryFactors.app (inDegreeZero M).obj ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app M)

/-- The value of an exact functor on an object in degree zero, in the bounded below derived
category. -/
def degreeZeroPlus (M : C) :
    F.mapDerivedCategoryPlus.obj (DerivedCategory.Plus.Q.obj (inDegreeZero M)) ≅
      DerivedCategory.Plus.Q.obj (inDegreeZero (F.obj M)) :=
  DerivedCategory.Plus.ι.preimageIso
    (X := F.mapDerivedCategoryPlus.obj (DerivedCategory.Plus.Q.obj (inDegreeZero M)))
    (Y := DerivedCategory.Plus.Q.obj (inDegreeZero (F.obj M))) (degreeZeroMap F M)

theorem ι_degreeZeroPlus (M : C) :
    DerivedCategory.Plus.ι.map (degreeZeroPlus F M).hom = (degreeZeroMap F M).hom :=
  DerivedCategory.Plus.ι.map_preimage _

/-- A map of objects, in degree zero. -/
@[expose] def degreeZeroHom {M N : D} (f : M ⟶ N) : inDegreeZero M ⟶ inDegreeZero N :=
  ObjectProperty.homMk ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).map f)

theorem degreeZeroPlus_natural {M N : C} (f : M ⟶ N) :
    F.mapDerivedCategoryPlus.map (DerivedCategory.Plus.Q.map (degreeZeroHom f)) ≫
        (degreeZeroPlus F N).hom =
      (degreeZeroPlus F M).hom ≫ DerivedCategory.Plus.Q.map (degreeZeroHom (F.map f)) := by
  apply DerivedCategory.Plus.ι.map_injective
  rw [Functor.map_comp, Functor.map_comp, ι_degreeZeroPlus, ι_degreeZeroPlus]
  change F.mapDerivedCategory.map (DerivedCategory.Q.map _) ≫ _ = _ ≫ DerivedCategory.Q.map _
  have h := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.naturality f
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (F.mapDerivedCategoryFactors.hom.naturality _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((Functor.map_comp _ _ _).symm.trans ((congrArg DerivedCategory.Q.map h).trans
          (Functor.map_comp _ _ _)))).trans (Category.assoc _ _ _).symm)))

end One

section Two

variable {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits H] [PreservesFiniteColimits H] (e : F ⋙ G ≅ H)

private theorem assemble {X : Type*} [Category* X] {x₀ x a b c' d a₁ a₂ a₃ a₄ a₅ a₆ a₇ : X}
    {gq : x₀ ⟶ x} {c₀ : x₀ ⟶ a} {cK : x ⟶ b} {hq : a ⟶ b} {fhH : a ⟶ d} {fH : b ⟶ c'}
    {qi : c' ⟶ a₇} {mh : a₇ ⟶ d} {gfh : x₀ ⟶ a₁} {fhG : a₁ ⟶ a₂} {e' : a₂ ⟶ d} {gf : x ⟶ a₃}
    {gqi : a₃ ⟶ a₄} {gm : a₄ ⟶ a₁} {fhG' : a₄ ⟶ a₅} {gqh : a₄ ⟶ a₃} {fG : a₃ ⟶ a₆}
    {y : X} {qi₂ : a₆ ⟶ y} {mg : y ⟶ a₅} {mg₂ : a₅ ⟶ a₂} {Qe : a₆ ⟶ c'} {Qhe : y ⟶ a₇}
    [Epi gq] [Mono qi] [Mono mh]
    (h₁ : gq ≫ cK = c₀ ≫ hq) (h : c₀ ≫ fhH = (gfh ≫ fhG) ≫ e') (h₂ : fhH = hq ≫ fH ≫ qi ≫ mh)
    (h₃ : gfh = gq ≫ gf ≫ gqi ≫ gm) (h₄ : fhG' = gqh ≫ fG ≫ qi₂ ≫ mg) (h₀ : gqi ≫ gqh = 𝟙 _)
    (h₅ : gm ≫ fhG = fhG' ≫ mg₂) (h₆ : Qe ≫ qi = qi₂ ≫ Qhe) (h₇ : mg ≫ mg₂ ≫ e' = Qhe ≫ mh) :
    cK ≫ fH = gf ≫ fG ≫ Qe := by
  rw [← cancel_epi gq, ← cancel_mono qi, ← cancel_mono mh]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, ← h₂, h, h₃]
  simp only [Category.assoc]
  rw [reassoc_of% h₅, h₄]
  simp only [Category.assoc]
  rw [reassoc_of% h₀, h₇, reassoc_of% h₆]

private theorem assembleSingle {X : Type*} [Category* X] {x a b c' d f g h i : X}
    {t : x ⟶ b} {t₁ : x ⟶ a} {t₂ : a ⟶ b} {fG : b ⟶ c'} {s : c' ⟶ d} {m : d ⟶ f}
    {fG' : a ⟶ g} {s' : g ⟶ c'} {cK : x ⟶ h} {fH : h ⟶ i} {eK : g ⟶ i} {sH : i ⟶ f}
    (h₁ : t = t₁ ≫ t₂) (h₂ : t₂ ≫ fG = fG' ≫ s') (h₃ : cK ≫ fH = t₁ ≫ fG' ≫ eK)
    (h₄ : s' ≫ s ≫ m = eK ≫ sH) : t ≫ (fG ≫ s) ≫ m = cK ≫ fH ≫ sH := by
  rw [h₁, Category.assoc, Category.assoc, reassoc_of% h₂, h₄, reassoc_of% h₃]

private theorem expand {X : Type*} [Category* X] {x a b c' d : X} {f : x ⟶ d} {g : x ⟶ b}
    {m : b ⟶ c'} {i : c' ⟶ d} {s : d ⟶ c'} {g₁ : x ⟶ a} {g₂ : a ⟶ b} (h₁ : f = g ≫ m ≫ i)
    (h₂ : g = g₁ ≫ g₂) (h₃ : i ≫ s = 𝟙 _) : g₁ ≫ g₂ ≫ m = f ≫ s := by
  rw [h₁, h₂, Category.assoc, Category.assoc, Category.assoc, h₃, Category.comp_id]

/-- The composition of derived functors of exact functors, on a complex. -/
theorem compIsoh_Q (K : CochainComplex C ℤ) :
    (Functor.mapDerivedCategoryCompIsoh e).hom.app (DerivedCategory.Q.obj K) ≫
        H.mapDerivedCategoryFactors.hom.app K =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex _).obj K) ≫
          DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.hom _).app K) := by
  let Q' := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let qC := DerivedCategory.quotientCompQhIso C
  let qD := DerivedCategory.quotientCompQhIso D
  let qE := DerivedCategory.quotientCompQhIso E
  let mF := F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)
  let mG := G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)
  let mH := H.mapHomotopyCategoryFactors (ComplexShape.up ℤ)
  let c := Functor.mapDerivedCategoryCompIsoh e
  let FK := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let eK : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj FK ⟶
      (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
    (NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app K
  have h := (Iso.eq_comp_inv (H.mapDerivedCategoryFactorsh.app _)).mp
    ((Functor.mapDerivedCategoryCompIsoh_hom_app_Qh e (Q'.obj K)).trans (by
      simp only [← Category.assoc]; rfl))
  have h₁ := c.hom.naturality (qC.hom.app K)
  have h₂ := H.mapDerivedCategoryFactorsh_hom_app K
  have h₃ := F.mapDerivedCategoryFactorsh_hom_app K
  have h₄ := G.mapDerivedCategoryFactorsh_hom_app FK
  have h₅ := G.mapDerivedCategoryFactorsh.hom.naturality (mF.inv.app K)
  have h₆ := qE.inv.naturality eK
  have h₇ : mG.inv.app FK ≫ (G.mapHomotopyCategory _).map (mF.inv.app K) ≫
      (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).hom.app (Q'.obj K) =
        (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map eK ≫ mH.inv.app K := by
    have k : (G.mapHomotopyCategory _).map (mF.inv.app K) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    exact (congrArg (mG.inv.app FK ≫ ·)
      ((congrArg (· ≫ _) k).trans (Category.id_comp _))).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)
  have : IsIso (G.mapDerivedCategory.map (F.mapDerivedCategory.map (qC.hom.app K))) := inferInstance
  have : IsIso (DerivedCategory.Qh.map (mH.inv.app K)) := inferInstance
  exact assemble h₁ h h₂
    ((congrArg G.mapDerivedCategory.map h₃).trans (by simp only [Functor.map_comp]; rfl)) h₄
    ((G.mapDerivedCategory.map_comp _ _).symm.trans
      ((congrArg _ (qD.inv_hom_id_app FK)).trans (CategoryTheory.Functor.map_id _ _))) h₅ h₆
    ((congrArg (DerivedCategory.Qh.map (mG.inv.app FK) ≫ ·)
      (DerivedCategory.Qh.map_comp _ _).symm).trans ((DerivedCategory.Qh.map_comp _ _).symm.trans
        ((congrArg DerivedCategory.Qh.map h₇).trans (DerivedCategory.Qh.map_comp _ _))))

/-- The composition of derived functors of exact functors, on an object in degree zero. -/
theorem compIsoh_degreeZero (M : C) :
    G.mapDerivedCategoryPlus.map (degreeZeroPlus F M).hom ≫ (degreeZeroPlus G (F.obj M)).hom ≫
        DerivedCategory.Plus.Q.map (degreeZeroHom (e.hom.app M)) =
      (Functor.mapDerivedCategoryPlusCompIsoh e).hom.app
          (DerivedCategory.Plus.Q.obj (inDegreeZero M)) ≫ (degreeZeroPlus H M).hom := by
  let K := (inDegreeZero M).obj
  let sF := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M
  let sG := (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).hom.app
    (F.obj M)
  let sH := (HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) 0).hom.app M
  let eK := (NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app K
  have hs : (G.mapHomologicalComplex _).map sF ≫ sG ≫
      (HomologicalComplex.single E (ComplexShape.up ℤ) 0).map (e.hom.app M) = eK ≫ sH := by
    have h₁ : eK = (HomologicalComplex.singleMapHomologicalComplex (F ⋙ G) _ 0).hom.app M ≫ _ :=
      HomologicalComplex.natTransMapHomologicalComplex_app_single_obj e.hom (ComplexShape.up ℤ) 0 M
    have h₂ := HomologicalComplex.singleMapHomologicalComplex_comp_hom_app F G
      (ComplexShape.up ℤ) 0 M
    have h₃ : (HomologicalComplex.singleMapHomologicalComplex (F ⋙ G) (ComplexShape.up ℤ) 0).hom.app
        M = (G.mapHomologicalComplex _).map sF ≫ sG :=
      h₂.trans (Category.id_comp _)
    exact expand h₁ h₃ (Iso.inv_hom_id_app _ M)
  have hQ := compIsoh_Q e K
  have hn := G.mapDerivedCategoryFactors.hom.naturality sF
  apply DerivedCategory.Plus.ι.map_injective
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ι_degreeZeroPlus, ι_degreeZeroPlus,
    Functor.ι_map_mapDerivedCategoryPlusCompIsoh_hom_app]
  exact assembleSingle ((congrArg G.mapDerivedCategory.map (ι_degreeZeroPlus F M)).trans
    (G.mapDerivedCategory.map_comp _ _)) hn hQ
    ((congrArg (_ ≫ ·) (DerivedCategory.Q.map_comp _ _).symm).trans
      ((DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map hs).trans
        (DerivedCategory.Q.map_comp _ _))))

end Two

end Masullo.ADIV.TateTwist
