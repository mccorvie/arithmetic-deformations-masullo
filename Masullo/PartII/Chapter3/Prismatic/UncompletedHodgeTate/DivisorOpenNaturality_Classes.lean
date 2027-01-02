module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Etale
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-! # Classes of sections of injective resolutions

Complete, Part II, §II.3.1.3, p. 176. The hypercohomology of a bounded below complex is the cohomology
of the sections of an injective resolution. The identification is given by an explicit map, which sends
a cocycle of sections to its class. This map is compatible with the comparison of derived functors
across a commutative square with exact vertical functors, in particular with the restriction of sheaves
on all smooth schemes to the étale site of one of them.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite DerivedCategory

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Classes

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- Paper: Complete §II.3.1.3, p. 176. The canonical map from a functor applied to a bounded below
complex to the right derived functor. -/
@[expose] def derivedUnit [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (K : CochainComplex.Plus C) :
    Plus.Q.obj (F.mapCochainComplexPlus.obj K) ⟶ F.rightDerivedFunctorPlus.obj (Plus.Q.obj K) :=
  (Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj K) ≫
    F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K) ≫
      F.rightDerivedFunctorPlus.map ((Plus.quotientCompQhIso C).hom.app K)

/-- Paper: Complete §II.3.1.3, p. 176. The hypercohomology class of a cocycle of sections. -/
@[expose] def classMap [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (K : CochainComplex.Plus C) (d : ℤ) :
    (F.mapCochainComplexPlus.obj K).obj.homology d ⟶
      (Plus.homologyFunctor D d).obj (F.rightDerivedFunctorPlus.obj (Plus.Q.obj K)) :=
  (homologyFunctorFactors D d).inv.app (F.mapCochainComplexPlus.obj K).obj ≫
    (Plus.homologyFunctor D d).map (derivedUnit F K)

private theorem exactPlusIso_eq (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] (K : CochainComplex.Plus C) : (exactPlusIso U K).hom =
    U.mapDerivedCategoryPlus.map ((Plus.quotientCompQhIso C).inv.app K) ≫
      U.mapDerivedCategoryPlusFactorsh.hom.app ((HomotopyCategory.Plus.quotient C).obj K) ≫
        (Plus.quotientCompQhIso D).hom.app (U.mapCochainComplexPlus.obj K) := by
  refine congrArg (fun z => _ ≫ _ ≫ z) ?_
  refine (congrArg (fun z => z ≫ _) (Plus.Qh.map_id _)).trans ?_
  exact Category.id_comp _

variable {C' D' : Type*} [Category* C'] [Category* D'] [Abelian C'] [Abelian D']
  [EnoughInjectives C] [EnoughInjectives C']
  (F : C ⥤ D) (F' : C' ⥤ D') [F.Additive] [F'.Additive]
  (U : C ⥤ C') [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (E : D ⥤ D') [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  (e : F ⋙ E ≅ U ⋙ F')

omit [EnoughInjectives C] [EnoughInjectives C'] in
private theorem square_plus (K : CochainComplex.Plus C) : CochainComplex.plus D'
    ((E.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj K.obj)) :=
  (E.mapCochainComplexPlus.obj (F.mapCochainComplexPlus.obj K)).property

/-- Paper: Complete §II.3.1.3, p. 176. A commutative square of functors acts on complexes. -/
@[expose] def squareMap (K : CochainComplex.Plus C) :
    E.mapCochainComplexPlus.obj (F.mapCochainComplexPlus.obj K) ⟶
      F'.mapCochainComplexPlus.obj (U.mapCochainComplexPlus.obj K) :=
  ObjectProperty.homMk
    { f := fun a => e.hom.app (K.obj.X a)
      comm' := fun a b _ => (e.hom.naturality (K.obj.d a b)).symm }

private theorem comp_component (K : CochainComplex.Plus C) :
    (Functor.mapHomotopyCategoryPlusCompIso e).hom.app ((HomotopyCategory.Plus.quotient C).obj K) ≫
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ F'))).inv.app
        ((HomotopyCategory.Plus.quotient C).obj K) =
    (HomotopyCategory.Plus.quotient D').map (squareMap F F' U E e K) := by
  apply ObjectProperty.hom_ext
  have h : (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ F'))).inv.app
      ((HomotopyCategory.Plus.quotient C).obj K) = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    exact (HomotopyCategory.quotient D' (.up ℤ)).map_id _
  rw [h, Category.comp_id]
  rfl

private theorem chase {T : Type*} [Category* T] {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ C₁ C₂ C₁' C₂' : T}
    {x₁ : A₀ ⟶ A₁} {x₃ : A₁ ⟶ A₂} {x₄ : A₂ ⟶ A₃} {ψ : A₃ ⟶ B₃} {ψ' : A₂ ⟶ B₂} {t : B₂ ⟶ B₃}
    {t' : B₃ ⟶ B₂} (ht : t ≫ t' = 𝟙 _) {y₂ : B₂ ⟶ B₁} {y₂' : B₁ ⟶ B₂} (hy : y₂' ≫ y₂ = 𝟙 _)
    {y₄ : B₁ ⟶ B₀} {f : A₁ ⟶ C₁} {c : C₁ ⟶ C₂} {u' : C₂ ⟶ B₁} {q : C₁ ⟶ C₁'} {s : C₁' ⟶ C₂'}
    {q' : C₂' ⟶ C₂} (h : x₃ ≫ ψ' = f ≫ c ≫ u' ≫ y₂') (n : x₄ ≫ ψ = ψ' ≫ t) (m : q ≫ s ≫ q' = c) :
    (x₁ ≫ x₃ ≫ x₄) ≫ ψ ≫ t' ≫ y₂ ≫ y₄ = (x₁ ≫ f ≫ q) ≫ s ≫ q' ≫ u' ≫ y₄ := by
  have h₁ : x₃ ≫ x₄ ≫ ψ ≫ t' ≫ y₂ = f ≫ c ≫ u' := by
    rw [← Category.assoc x₄, n, Category.assoc, ← Category.assoc t, ht, Category.id_comp,
      ← Category.assoc, h, Category.assoc, Category.assoc, Category.assoc, hy, Category.comp_id]
  have h₂ : x₃ ≫ x₄ ≫ ψ ≫ t' ≫ y₂ ≫ y₄ = f ≫ c ≫ u' ≫ y₄ := by
    have := congrArg (fun z => z ≫ y₄) h₁
    simpa only [Category.assoc] using this
  simp only [Category.assoc, h₂, ← m]

private theorem unit_square (hU : ∀ I : C, Injective I → F'.rightAcyclic (U.obj I))
    (K : CochainComplex.Plus C) :
    E.mapDerivedCategoryPlus.map (derivedUnit F K) ≫
      (Functor.rightDerivedFunctorPlusExactSquareIso e hU).hom.app (Plus.Q.obj K) ≫
        F'.rightDerivedFunctorPlus.map (exactPlusIso U K).hom =
    (exactPlusIso E (F.mapCochainComplexPlus.obj K)).hom ≫ Plus.Q.map (squareMap F F' U E e K) ≫
        derivedUnit F' (U.mapCochainComplexPlus.obj K) := by
  have h := Functor.rightDerivedFunctorPlusExactSquareIso_hom_app_Qh e hU
    ((HomotopyCategory.Plus.quotient C).obj K)
  rw [comp_component] at h
  have h₁ : E.mapDerivedCategoryPlus.map (derivedUnit F K) = _ :=
    (E.mapDerivedCategoryPlus.map_comp _ _).trans (congrArg (fun z => _ ≫ z)
      (E.mapDerivedCategoryPlus.map_comp _ _))
  have h₂ := (congrArg F'.rightDerivedFunctorPlus.map (exactPlusIso_eq U K)).trans
    ((F'.rightDerivedFunctorPlus.map_comp _ _).trans (congrArg (fun z => _ ≫ z)
      (F'.rightDerivedFunctorPlus.map_comp _ _)))
  rw [h₁, h₂, exactPlusIso_eq E]
  refine chase ?_ ?_ h
    ((Functor.rightDerivedFunctorPlusExactSquareIso e hU).hom.naturality
      ((Plus.quotientCompQhIso C).hom.app K)) ?_
  · refine (F'.rightDerivedFunctorPlus.map_comp _ _).symm.trans ?_
    refine (congrArg F'.rightDerivedFunctorPlus.map ((U.mapDerivedCategoryPlus.map_comp _ _).symm.trans
      ((congrArg U.mapDerivedCategoryPlus.map ((Plus.quotientCompQhIso C).hom_inv_id_app K)).trans
        (U.mapDerivedCategoryPlus.map_id _)))).trans (F'.rightDerivedFunctorPlus.map_id _)
  · refine (F'.rightDerivedFunctorPlus.map_comp _ _).symm.trans ?_
    exact (congrArg F'.rightDerivedFunctorPlus.map
      (U.mapDerivedCategoryPlusFactorsh.inv_hom_id_app _)).trans (F'.rightDerivedFunctorPlus.map_id _)
  · have h₃ := (Plus.quotientCompQhIso D').hom.naturality (squareMap F F' U E e K)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) h₃.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (fun z => _ ≫ z)
      ((Plus.quotientCompQhIso D').hom_inv_id_app _)).trans (Category.comp_id _))

private theorem inverse_chase {T : Type*} [Category* T] {A₀ A₁ B₀ B₁ B₂ : T} {x : A₀ ⟶ A₁}
    {y : A₁ ⟶ A₀} {f : A₁ ⟶ B₁} {m : A₀ ⟶ B₀} {q : B₀ ⟶ B₂} {i : B₂ ⟶ B₁} {q' : B₁ ⟶ B₀}

    (h : f = y ≫ m ≫ q ≫ i) (hx : x ≫ y = 𝟙 _) (hq : q ≫ i ≫ q' = 𝟙 _) : x ≫ f ≫ q' = m := by
  rw [h]
  simp only [Category.assoc, hq, Category.comp_id]
  rw [← Category.assoc, hx, Category.id_comp]

omit [EnoughInjectives C] in
private theorem exactPlusIso_ι (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] (K : CochainComplex.Plus C) :
    Plus.ι.map (exactPlusIso U K).hom = U.mapDerivedCategoryFactors.hom.app K.obj := by
  rw [exactPlusIso_eq]
  have h := U.mapDerivedCategoryFactorsh_hom_app K.obj
  refine inverse_chase h ?_ ?_
  · refine (U.mapDerivedCategory.map_comp _ _).symm.trans ((congrArg U.mapDerivedCategory.map
      ((DerivedCategory.quotientCompQhIso C).inv_hom_id_app K.obj)).trans
        (U.mapDerivedCategory.map_id _))
  · refine (congrArg (fun z => _ ≫ z) ((congrArg (fun z => z ≫ _) (DerivedCategory.Qh.map_id _)).trans
      (Category.id_comp _))).trans ?_
    exact (DerivedCategory.quotientCompQhIso D).inv_hom_id_app _

private theorem triangle_chase {T : Type*} [Category* T] {P₀ P₁ P₂ P₃ P₄ : T} {δ : P₀ ⟶ P₁}
    {δ' : P₁ ⟶ P₀} {m : P₀ ⟶ P₂} {f : P₂ ⟶ P₃} {c : P₃ ⟶ P₄} {a : P₄ ⟶ P₁} {a' : P₁ ⟶ P₄}
    {f' : P₃ ⟶ P₂} {c' : P₄ ⟶ P₃} (h : δ = m ≫ f ≫ c ≫ a) (hδ : δ' ≫ δ = 𝟙 _)
    (ha : a ≫ a' = 𝟙 _) (hf : f ≫ f' = 𝟙 _) (hc : c ≫ c' = 𝟙 _) :
    a ≫ δ' ≫ m = c' ≫ f' := by
  have h₁ : a ≫ δ' ≫ m ≫ f ≫ c = 𝟙 _ := by
    have h₂ : (a ≫ δ' ≫ m ≫ f ≫ c) ≫ a ≫ a' = a ≫ a' := by
      have h₃ : a ≫ (δ' ≫ δ) ≫ a' = a ≫ a' := by rw [hδ, Category.id_comp]
      rw [h] at h₃
      simpa only [Category.assoc] using h₃
    rwa [ha, Category.comp_id] at h₂
  have h₄ : (a ≫ δ' ≫ m ≫ f ≫ c) ≫ c' ≫ f' = c' ≫ f' := by rw [h₁, Category.id_comp]
  have h₅ : f ≫ c ≫ c' ≫ f' = 𝟙 _ := by rw [← Category.assoc c, hc, Category.id_comp, hf]
  simpa only [Category.assoc, h₅, Category.comp_id] using h₄

private theorem final_chase {T : Type*} [Category* T] {P₀ P₁ P₂ Q₁ Q₂ Q₃ Q₄ R₁ R₂ : T}
    {a : P₀ ⟶ P₁} {b : P₁ ⟶ P₂} {δ : P₂ ⟶ Q₂} {ψ : Q₂ ⟶ Q₃} {δ' : P₁ ⟶ Q₁} {b' : Q₁ ⟶ Q₂}
    {x : Q₁ ⟶ Q₄} {s : Q₄ ⟶ R₂} {v : R₂ ⟶ Q₃} {c : P₀ ⟶ R₁} {f : R₁ ⟶ Q₄} {S : T} {s' : R₁ ⟶ S}
    {f' : S ⟶ R₂} (h₁ : b ≫ δ = δ' ≫ b') (h₂ : b' ≫ ψ = x ≫ s ≫ v) (h₃ : s' ≫ f' = f ≫ s)
    (h₄ : a ≫ δ' ≫ x = c ≫ f) : (a ≫ b) ≫ δ ≫ ψ = c ≫ s' ≫ f' ≫ v := by
  rw [Category.assoc, ← Category.assoc b, h₁, Category.assoc, h₂, ← Category.assoc δ',
    ← Category.assoc a, h₄, ← Category.assoc s', h₃]
  simp only [Category.assoc]

omit [EnoughInjectives C] in
private theorem homology_Q (E : C ⥤ D) [E.Additive] [PreservesFiniteLimits E]
    [PreservesFiniteColimits E] (d : ℤ) (K : CochainComplex C ℤ) :
    (Stacks.Homology.derivedHomologyIso E d).hom.app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctor D d).map (E.mapDerivedCategoryFactors.hom.app K) ≫
        (homologyFunctorFactors D d).hom.app ((E.mapHomologicalComplex (.up ℤ)).obj K) ≫
          ((K.sc d).mapHomologyIso E).hom ≫ E.map ((homologyFunctorFactors C d).inv.app K) := by
  rw [← Stacks.Homology.exactHomologyIso_hom_app]
  simp [Stacks.Homology.derivedHomologyIso, Localization.liftNatTrans_app]

/-- Paper: Complete §II.3.1.3, p. 176. Classes of cocycles of sections are compatible with the
comparison of derived functors across a commutative square with exact vertical functors. -/
theorem classMap_square (hU : ∀ I : C, Injective I → F'.rightAcyclic (U.obj I))
    (K : CochainComplex.Plus C) (d : ℤ) :
    E.map (classMap F K d) ≫
      (Stacks.Homology.derivedHomologyIso E d).inv.app (F.rightDerivedFunctorPlus.obj (Plus.Q.obj K)).obj ≫
      (Plus.homologyFunctor D' d).map
        ((Functor.rightDerivedFunctorPlusExactSquareIso e hU).hom.app (Plus.Q.obj K) ≫
          F'.rightDerivedFunctorPlus.map (exactPlusIso U K).hom) =
    (((F.mapCochainComplexPlus.obj K).obj.sc d).mapHomologyIso E).inv ≫
      HomologicalComplex.homologyMap (squareMap F F' U E e K).hom d ≫
        classMap F' (U.mapCochainComplexPlus.obj K) d := by
  let L := F.mapCochainComplexPlus.obj K
  let H := Plus.homologyFunctor D' d
  let δ := Stacks.Homology.derivedHomologyIso E d
  let u := derivedUnit F K
  have h₁ : E.map ((Plus.homologyFunctor D d).map u) ≫
      δ.inv.app (F.rightDerivedFunctorPlus.obj (Plus.Q.obj K)).obj =
      δ.inv.app (Plus.Q.obj L).obj ≫ H.map (E.mapDerivedCategoryPlus.map u) :=
    δ.inv.naturality (Plus.ι.map u)
  have h₂ := (H.map_comp _ _).symm.trans ((congrArg H.map (unit_square F F' U E e hU K)).trans
    ((H.map_comp _ _).trans (congrArg (fun z => _ ≫ z) (H.map_comp _ _))))
  have h₃ := (homologyFunctorFactors D' d).inv.naturality (squareMap F F' U E e K).hom
  have h₄ : E.map ((homologyFunctorFactors D d).inv.app L.obj) ≫ δ.inv.app (Plus.Q.obj L).obj ≫
      H.map (exactPlusIso E L).hom =
      ((L.obj.sc d).mapHomologyIso E).inv ≫ (homologyFunctorFactors D' d).inv.app
        (E.mapCochainComplexPlus.obj L).obj := by
    have h₅ := homology_Q E d L.obj
    have h₆ : H.map (exactPlusIso E L).hom = (DerivedCategory.homologyFunctor D' d).map
        (E.mapDerivedCategoryFactors.hom.app L.obj) :=
      congrArg (DerivedCategory.homologyFunctor D' d).map (exactPlusIso_ι E L)
    rw [h₆]
    refine triangle_chase (a' := E.map ((homologyFunctorFactors D d).hom.app L.obj)) h₅
      (δ.inv_hom_id_app _) ?_ ?_ ?_
    · exact (E.map_comp _ _).symm.trans ((congrArg E.map
        ((homologyFunctorFactors D d).inv_hom_id_app L.obj)).trans (E.map_id _))
    · exact (homologyFunctorFactors D' d).hom_inv_id_app _
    · exact ((L.obj.sc d).mapHomologyIso E).hom_inv_id
  have h₇ : E.map (classMap F K d) = E.map ((homologyFunctorFactors D d).inv.app L.obj) ≫
      E.map ((Plus.homologyFunctor D d).map u) := E.map_comp _ _
  rw [h₇]
  exact final_chase h₁ h₂ h₃ h₄

omit [EnoughInjectives C] in
/-- Paper: Complete §II.3.1.3, p. 176. The degreewise action of an exact functor on the derived
category is natural. -/
theorem exactPlusIso_naturality (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] {K L : CochainComplex.Plus C} (w : K ⟶ L) :
    U.mapDerivedCategoryPlus.map (Plus.Q.map w) ≫ (exactPlusIso U L).hom =
      (exactPlusIso U K).hom ≫ Plus.Q.map (U.mapCochainComplexPlus.map w) := by
  apply Plus.ι.map_injective
  have h := U.mapDerivedCategoryFactors.hom.naturality w.hom
  refine (Plus.ι.map_comp _ _).trans (Eq.trans ?_ (Plus.ι.map_comp _ _).symm)
  rw [exactPlusIso_ι, exactPlusIso_ι]
  exact h

private theorem derivedUnit_isIso (F : C ⥤ D) [F.Additive] (I : CochainComplex.Plus C)
    (hI : ∀ m, Injective (I.obj.X m)) : IsIso (derivedUnit F I) := by
  have h : IsIso (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj I)) :=
    Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic F _ fun m =>
      have := hI m
      F.rightAcyclic_of_injective (I.obj.X m)
  unfold derivedUnit
  infer_instance

/-- Paper: Complete §II.3.1.3, p. 176. Every hypercohomology class is the class of a cocycle of
sections if the terms are injective. -/
theorem classMap_isIso (F : C ⥤ D) [F.Additive] (I : CochainComplex.Plus C)
    (hI : ∀ m, Injective (I.obj.X m)) (d : ℤ) : IsIso (classMap F I d) := by
  have := derivedUnit_isIso F I hI
  exact IsIso.comp_isIso' inferInstance
    ((Plus.homologyFunctor D d).map_isIso (derivedUnit F I))

/-- Paper: Complete §II.3.1.3, p. 176. Hypercohomology is the cohomology of the sections of an
injective resolution. -/
def resolutionClass (F : C ⥤ D) [F.Additive] {K I : CochainComplex.Plus C} (w : K ⟶ I)
    (hw : QuasiIso w.hom) (hI : ∀ m, Injective (I.obj.X m)) (d : ℤ) :
    (Plus.homologyFunctor D d).obj (F.rightDerivedFunctorPlus.obj (Plus.Q.obj K)) ≅
      (F.mapCochainComplexPlus.obj I).obj.homology d :=
  have h : IsIso (Plus.Q.map w) := by
    have : IsIso (Plus.ι.map (Plus.Q.map w)) := inferInstanceAs (IsIso (DerivedCategory.Q.map w.hom))
    exact isIso_of_fully_faithful Plus.ι _
  have := classMap_isIso F I hI d
  (F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D d).mapIso (@asIso _ _ _ _ (Plus.Q.map w) h) ≪≫
    (asIso (classMap F I d)).symm

/-- Paper: Complete §II.3.1.3, p. 176. This isomorphism is determined by the classes of cocycles of
sections of the resolution. -/
theorem resolutionClass_classMap (F : C ⥤ D) [F.Additive] {K I : CochainComplex.Plus C} (w : K ⟶ I)
    (hw : QuasiIso w.hom) (hI : ∀ m, Injective (I.obj.X m)) (d : ℤ) :
    (resolutionClass F w hw hI d).hom ≫ classMap F I d =
      (Plus.homologyFunctor D d).map (F.rightDerivedFunctorPlus.map (Plus.Q.map w)) := by
  have := classMap_isIso F I hI d
  exact (Category.assoc _ _ _).trans ((congrArg (fun z => _ ≫ z)
    (IsIso.inv_hom_id (classMap F I d))).trans (Category.comp_id _))

end Classes

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
