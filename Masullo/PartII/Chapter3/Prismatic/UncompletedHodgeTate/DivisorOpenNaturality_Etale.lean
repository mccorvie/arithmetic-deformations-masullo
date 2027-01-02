module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Derived
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Extension
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Spectral
public import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose

/-! # The hypersheaf of the divisor cochains on all smooth schemes

Complete, Part II, §II.3.1.3, p. 176. The rule `Spec R ↦ C_D(R)` defines one complex of étale sheaves
on all smooth schemes. Its restriction to the small étale site of `X` is the hypersheaf
`𝒞_{H_A,D}` of `X`. So the hypercohomology groups `ℍ^d(X_ét, 𝒞_{H_A,D})` form a contravariant
functor of `X`, for arbitrary morphisms of smooth schemes of finite type.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory Masullo.ADIV
open Masullo.ADII.Scholze (smoothAlgebras)
open Masullo.PartII.Chapter2 (globalSections derivedGlobalSections)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Paper: Complete §II.3.1.3, p. 176. An exact functor acts on the bounded below derived category
by its degreewise action on complexes. -/
@[expose] def exactPlusIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex.Plus C) :
    F.mapDerivedCategoryPlus.obj (Plus.Q.obj K) ≅ Plus.Q.obj (F.mapCochainComplexPlus.obj K) :=
  F.mapDerivedCategoryPlus.mapIso ((Plus.quotientCompQhIso C).app K).symm ≪≫
    F.mapDerivedCategoryPlusFactorsh.app ((HomotopyCategory.Plus.quotient C).obj K) ≪≫
    Plus.Qh.mapIso (F.quotientCompMapHomotopyCategoryPlusIso.app K) ≪≫
    (Plus.quotientCompQhIso D).app (F.mapCochainComplexPlus.obj K)

section Complex

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (R : Type) [CommRing R]
  (Y : (smoothOver (A ⧸ G.I)).FullSubcategory)

local notation "V" => (ModuleCat R : Type 1)
local notation "J" => smoothTopology (A ⧸ G.I)
local notation "B" => ObjectProperty.FullSubcategory (smoothAlgebras (A ⧸ G.I))
local notation "j" => Scheme.AffineEtale.topology Y.obj.left

/-- Paper: Complete §II.3.1.3, p. 176. The sheaf on the charts of `Y` associated to
`Spec T ↦ F(T)` is the restriction of the sheaf of `F` on all smooth schemes. -/
def chartSheafIso : (Functor.whiskeringLeft _ _ V).obj (chartFunctor Y) ⋙ presheafToSheaf j V ≅
    sheafOf (A ⧸ G.I) R ⋙ restrictSheaf Y R :=
  (NatIso.ofComponents (fun F => @asIso _ _ _ _ ((presheafToSheaf j V).map (chartUnit R Y F))
      (chartUnit_sheafify R Y F))
    (fun {F H} u => by
      have h := congrArg (presheafToSheaf j V).map (chartUnit_naturality R Y u)
      exact ((presheafToSheaf j V).map_comp _ _).symm.trans
        (h.trans ((presheafToSheaf j V).map_comp _ _))) :
    _ ≅ (sheafOf (A ⧸ G.I) R ⋙ restrictSheaf Y R) ⋙ sheafToPresheaf j V ⋙ presheafToSheaf j V) ≪≫
  Functor.isoWhiskerLeft (sheafOf (A ⧸ G.I) R ⋙ restrictSheaf Y R)
    (asIso (sheafificationAdjunction j V).counit)

/-- Paper: Complete §II.3.1.3, p. 176. The comparison of associated sheaves is induced by the
canonical maps on charts. -/
theorem chartSheafIso_unit (F : B ⥤ V) :
    toSheafify j (chartFunctor Y ⋙ F) ≫ ((chartSheafIso R Y).hom.app F).hom = chartUnit R Y F := by
  let S := ((sheafOf (A ⧸ G.I) R) ⋙ restrictSheaf Y R).obj F
  have h₁ := (sheafificationAdjunction j V).unit.naturality (chartUnit R Y F)
  have h₂ := (sheafificationAdjunction j V).right_triangle_components S
  let φ := ((presheafToSheaf j V).map (chartUnit R Y F)).hom
  let ε := ((sheafificationAdjunction j V).counit.app S).hom
  have h₃ : ((chartSheafIso R Y).hom.app F).hom = φ ≫ ε := by rfl
  rw [h₃]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ ε) h₁.symm).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t) h₂).trans (Category.comp_id _))

/-- Paper: Complete §II.3.1.3, p. 176. The complex of étale sheaves on all smooth schemes defined by
a complex of functors of smooth algebras. -/
@[expose] def sheafComplex (K : B ⥤ CochainComplex V ℕ) : CochainComplex.Plus (Sheaf J V) :=
  ⟨((sheafOf (A ⧸ G.I) R).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((complexOfDiagrams K).extend ComplexShape.embeddingUpNat), 0, inferInstance⟩

/-- Paper: Complete §II.3.1.3, p. 176. The complex of sheaves on the charts of `Y` associated to
`Spec T ↦ K(T)`. -/
@[expose] def chartSheafComplex (K : B ⥤ CochainComplex V ℕ) : CochainComplex.Plus (Sheaf j V) :=
  ⟨((presheafToSheaf j V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((complexOfDiagrams (chartFunctor Y ⋙ K)).extend ComplexShape.embeddingUpNat), 0, inferInstance⟩

/-- Paper: Complete §II.3.1.3, p. 176. The complex on all smooth schemes restricts to the complex on
the charts of `Y`. -/
@[expose] def restrictComplexIso (K : B ⥤ CochainComplex V ℕ) :
    (restrictSheaf Y R).mapCochainComplexPlus.obj (sheafComplex R K) ≅ chartSheafComplex R Y K :=
  let W := (Functor.whiskeringLeft _ _ V).obj (chartFunctor Y)
  let L := (complexOfDiagrams K).extend ComplexShape.embeddingUpNat
  ObjectProperty.isoMk _ (
    ((NatIso.mapHomologicalComplex (chartSheafIso R Y) (ComplexShape.up ℤ)).app L).symm ≪≫
    ((presheafToSheaf j V).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (W.mapExtendIso (complexOfDiagrams K) ComplexShape.embeddingUpNat))

/-- Paper: Complete §II.3.1.3, p. 176. In the derived category, the complex on all smooth schemes
restricts to the complex on the charts of `Y`. -/
@[expose] def restrictDerivedIso (K : B ⥤ CochainComplex V ℕ) :
    (restrictSheaf Y R).mapDerivedCategoryPlus.obj (Plus.Q.obj (sheafComplex R K)) ≅
      Plus.Q.obj (chartSheafComplex R Y K) :=
  exactPlusIso (restrictSheaf Y R) _ ≪≫ Plus.Q.mapIso (restrictComplexIso R Y K)

end Complex

/-- Paper: Complete §II.3.1.3, p. 176. Transport of a contravariant functor to prescribed
isomorphic values. -/
@[expose] def transportDiagram {C D : Type*} [Category* C] [Category* D] (F : Cᵒᵖ ⥤ D) (T : C → D)
    (e : ∀ c, F.obj (op c) ≅ T c) : Cᵒᵖ ⥤ D where
  obj c := T c.unop
  map {a b} f := (e a.unop).inv ≫ F.map f ≫ (e b.unop).hom
  map_id a := by
    rw [F.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp f g := by
    rw [F.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Paper: Complete §II.3.1.3, p. 176. Transport does not change the functor up to isomorphism. -/
@[expose] def transportDiagramIso {C D : Type*} [Category* C] [Category* D] (F : Cᵒᵖ ⥤ D) (T : C → D)
    (e : ∀ c, F.obj (op c) ≅ T c) : F ≅ transportDiagram F T e :=
  NatIso.ofComponents (fun c => e c.unop) (fun _ => (Iso.hom_inv_id_assoc _ _).symm)

section Hypersheaf

variable {A : Type} [CommRing A] {G : AllOrders.Prism A}

local notation "B" => ObjectProperty.FullSubcategory (smoothAlgebras (A ⧸ G.I))

variable (G) in
/-- Paper: Complete §II.3.1.3, p. 176. Smooth schemes of finite type among all smooth schemes. -/
@[expose] def finiteTypeInclusion : SmFT G ⥤ (smoothOver (A ⧸ G.I)).FullSubcategory where
  obj X := ⟨X.obj, X.property.1⟩
  map f := ObjectProperty.homMk f.hom

variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

/-- Paper: Complete Equation (II.3.1.1.2), p. 173. The rule `T ↦ C_D(T)` on smooth algebras. -/
@[expose] def divisorCochains : B ⥤ CochainComplex (ModuleCat.{0} (Coeff n M)) ℕ :=
  colimitAlgebra N k ⋙ cochainsNat A ⋙
    (ModuleCat.extendScalars (toCoeff n M)).mapHomologicalComplex (ComplexShape.up ℕ)

/-- Paper: Complete §II.3.1.3, p. 176. The hypersheaf `𝒞_{H_A,D}` on all smooth schemes. -/
@[expose] def bigHypersheaf : CochainComplex.Plus
    (Sheaf (smoothTopology (A ⧸ G.I)) (ModuleCat.{0} (Coeff n M))) :=
  sheafComplex (Coeff n M) (divisorCochains n M N k)

/-- Paper: Complete §II.3.1.3, p. 176. The restriction of the hypersheaf on all smooth schemes to
the small étale site of `X` is the hypersheaf `𝒞_{H_A,D}` of `X`. -/
@[expose] def hypersheafIso (X : SmFT G) :
    (restrictSheaf ((finiteTypeInclusion G).obj X) (Coeff n M)).mapDerivedCategoryPlus.obj
      (Plus.Q.obj (bigHypersheaf n M N k)) ≅ Plus.Q.obj (hodgeTateSheaf n M N k X) :=
  restrictDerivedIso (Coeff n M) ((finiteTypeInclusion G).obj X) (divisorCochains n M N k)

/-- Paper: Complete Equation (II.3.1.3.3), p. 176. The étale hypercohomology groups
`ℍ^d(X_ét, 𝒞_{H_A,D})` as a contravariant functor of the smooth scheme `X` of finite type. A
morphism `f : X ⟶ Y` acts by restricting along `f` the classes of the hypersheaf on all smooth
schemes. -/
@[expose] def etaleDiagram (d : ℕ) : (SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff n M) :=
  transportDiagram ((hypercohomology (finiteTypeInclusion G) (Coeff n M) d).obj
      (Plus.Q.obj (bigHypersheaf n M N k))) (fun X => spectralTarget n M N k X d)
    (fun X => hypercohomologyAt (finiteTypeInclusion G) (Coeff n M) X d (hypersheafIso n M N k X))

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. The step `F^i` of the truncation filtration of
`ℍ^d(X_ét, 𝒞_{H_A,D})`: the image of the hypercohomology of `τ_{≤ d-i} 𝒞_{H_A,D}` on the small étale
site of `X`. -/
@[expose] def etaleFiltration (X : SmFT G) (d i : ℕ) : Subobject (spectralTarget n M N k X d) :=
  truncationStep (globalSections (Coeff n M) (Scheme.AffineEtale.topology X.obj.left))
    (Plus.Q.obj (hodgeTateSheaf n M N k X)) d i

end Hypersheaf

section Homology

private def homologyOfDiagrams {C V : Type*} [Category* C] [Category* V] [Abelian V]
    (F : C ⥤ CochainComplex V ℕ) (j : ℕ) :
    F ⋙ HomologicalComplex.homologyFunctor V (ComplexShape.up ℕ) j ≅
      (complexOfDiagrams F).homology j :=
  NatIso.ofComponents
    (fun U => ((complexOfDiagrams F).sc j).mapHomologyIso ((evaluation C V).obj U))
    (fun {U W} g => by
      let S := (complexOfDiagrams F).sc j
      let eU := S.mapHomologyIso ((evaluation C V).obj U)
      let eW := S.mapHomologyIso ((evaluation C V).obj W)
      let f := ShortComplex.homologyMap (S.mapNatTrans ((evaluation C V).map g))
      calc
        f ≫ eW.hom = eU.hom ≫ eU.inv ≫ f ≫ eW.hom :=
          (Iso.hom_inv_id_assoc eU _).symm
        _ = eU.hom ≫ (S.homology.map g) :=
          congrArg (fun z => eU.hom ≫ z)
            (NatTrans.app_homology ((evaluation C V).map g) S).symm)

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (p : Nat.Primes)
  (M : Submonoid (A ⧸ G.J (primeOrder p).val)) (N : AllOrders.Normalized G) (k : AllOrders.Choice)

local notation "B" => ObjectProperty.FullSubcategory (smoothAlgebras (A ⧸ G.I))

/-- Paper: Complete Theorem II.3.1.3.1, p. 175. The cohomology of the complex of functors
`T ↦ C_D(T)` is given by the twisted differential forms. -/
theorem divisorCochains_homology (hG : G.IsICrystalline) (hM : primeDenominators G p ≤ M)
    (hN : UnitsAfterPrime p M N) (j : ℕ) :
    Nonempty ((complexOfDiagrams (divisorCochains (primeOrder p) M N k)).homology j ≅
      (show B ⥤ ModuleCat.{0} (Coeff (primeOrder p) M) from
        twistedForms (primeOrder p) M j)) := by
  obtain ⟨comparison, _⟩ := hodgeTate N k p M hG hM hN
  let V := ModuleCat.{0} (Coeff (primeOrder p) M)
  let e := ComplexShape.embeddingUpNat
  let H := HomologicalComplex.homologyFunctor V (ComplexShape.up ℤ) (j : ℤ)
  let scalars := ModuleCat.extendScalars (toCoeff (primeOrder p) M)
  let D : B ⥤ CochainComplex V ℕ := divisorCochains (primeOrder p) M N k
  let compareExtension := Functor.isoWhiskerLeft (colimitAlgebra N k ⋙ cochainsNat A)
      (Functor.isoWhiskerRight (Stacks.DerivedIndexing.mapExtendNatIso scalars e) H)
  let compareHomology := Functor.isoWhiskerLeft D
      (Stacks.DerivedIndexing.extendHomologyNatIso (A := V) e (j := j) (j' := (j : ℤ)) rfl)
  exact ⟨(homologyOfDiagrams D j).symm ≪≫ compareHomology.symm ≪≫ compareExtension ≪≫
    (comparison j).symm⟩

/-- Paper: Complete Equation (II.3.1.3.4), p. 176. The cohomology sheaves of the hypersheaf on all
smooth schemes are the étale sheaves of twisted differential forms. -/
theorem bigHypersheaf_homology (hG : G.IsICrystalline) (hM : primeDenominators G p ≤ M)
    (hN : UnitsAfterPrime p M N) (j : ℕ) :
    Nonempty ((Plus.homologyFunctor _ (j : ℤ)).obj
        (Plus.Q.obj (bigHypersheaf (primeOrder p) M N k)) ≅
      (sheafOf (A ⧸ G.I) (Coeff (primeOrder p) M)).obj (twistedForms (primeOrder p) M j)) := by
  obtain ⟨a⟩ := divisorCochains_homology p M N k hG hM hN j
  let K := complexOfDiagrams (divisorCochains (primeOrder p) M N k)
  let S := sheafOf (A ⧸ G.I) (Coeff (primeOrder p) M)
  let e := ComplexShape.embeddingUpNat
  exact ⟨(DerivedCategory.homologyFunctorFactors _ (j : ℤ)).app
      (bigHypersheaf (primeOrder p) M N k).obj ≪≫
    ((K.extend e).sc (j : ℤ)).mapHomologyIso S ≪≫
    S.mapIso ((K.extendHomologyIso e (j := j) (j' := (j : ℤ)) rfl) ≪≫ a)⟩

end Homology

section Filtration

private def pushStep {D : Type*} [Category* D] {T T' : D} (e : T ≅ T') (F : Subobject T) :
    Subobject T' := Subobject.mk (F.arrow ≫ e.hom)

private theorem transport_filtration {D : Type*} [Category* D] [Abelian D] {T T' : D} (e : T ≅ T')
    (F : ℕ → Subobject T) (hF : Antitone F) (d : ℕ) (h₀ : F 0 = ⊤) (h₁ : F (d + 1) = ⊥) :
    ∃ hF' : Antitone fun i => pushStep e (F i),
      pushStep e (F 0) = ⊤ ∧ pushStep e (F (d + 1)) = ⊥ ∧
      ∀ i, Nonempty (cokernel (Subobject.ofLE _ _ (hF (Nat.le_succ i))) ≅
        cokernel (Subobject.ofLE _ _ (hF' (Nat.le_succ i)))) := by
  have h (S : Subobject T) : pushStep e S = Subobject.mapIsoToOrderIso e S := by
    conv_rhs => rw [← Subobject.mk_arrow S]
    rfl
  refine ⟨fun a b hab => ?_, ?_, ?_, fun i => ⟨?_⟩⟩
  · simp only [h]
    exact (Subobject.mapIsoToOrderIso e).monotone (hF hab)
  · rw [h, h₀, map_top]
  · rw [h, h₁, map_bot]
  · refine cokernel.mapIso _ _ (Subobject.underlyingIso _).symm (Subobject.underlyingIso _).symm ?_
    rw [← cancel_mono (pushStep e (F i)).arrow]
    have h₂ (S : Subobject T) : (Subobject.underlyingIso (S.arrow ≫ e.hom)).inv ≫
        (pushStep e S).arrow = S.arrow ≫ e.hom := Subobject.underlyingIso_arrow _
    rw [Category.assoc, Category.assoc, Subobject.ofLE_arrow]
    refine (congrArg (fun t => _ ≫ t) (h₂ (F i))).trans (Eq.trans ?_ (h₂ (F (i + 1))).symm)
    rw [← Category.assoc, Subobject.ofLE_arrow]

private theorem pushStep_app {C V : Type*} [Category* C] [Category* V] [Abelian V] {T T' : C ⥤ V}
    (e : T ≅ T') (F : Subobject T) (c : C) :
    imageSubobject ((pushStep e F).arrow.app c) =
      imageSubobject (F.arrow.app c ≫ e.hom.app c) := by
  have h : (pushStep e F).arrow = (Subobject.underlyingIso (F.arrow ≫ e.hom)).hom ≫
      F.arrow ≫ e.hom := (Subobject.underlyingIso_hom_comp_eq_mk _).symm
  have h₁ := (((evaluation C V).obj c).mapIso (Subobject.underlyingIso (F.arrow ≫ e.hom))).isIso_hom
  rw [h]
  exact @imageSubobject_iso_comp _ _ _ _ _ _ _ h₁ _ _

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (n : DivisorOrder)
  (M : Submonoid (A ⧸ G.J n.val)) (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. The natural spectral sequence of the truncation
filtration of the hypersheaf on all smooth schemes of finite type. The abutment is the functor
`ℍ^d(X_ét, 𝒞_{H_A,D})`. Its filtration is at each `X` the truncation filtration on the small étale
site of `X`, so this filtration is preserved by all pullbacks. -/
theorem etale_spectralSequence
    (P : ℕ → ℕ → ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff n M)))
    (hP : ∀ i j : ℕ, Nonempty ((hypercohomology (finiteTypeInclusion G) (Coeff n M) i).obj
      ((Plus.singleFunctor _ 0).obj ((Plus.homologyFunctor _ (j : ℤ)).obj
        (Plus.Q.obj (bigHypersheaf n M N k)))) ≅ P i j)) :
    ∃ E : E₂CohomologicalSpectralSequenceNat ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff n M)),
      (∀ i j, Nonempty ((E.page 2).X (i, j) ≅ P i j)) ∧
      ∀ d : ℕ, ∃ (F : ℕ → Subobject (etaleDiagram n M N k d)) (hF : Antitone F),
        (∀ (i : ℕ) (X : SmFT G), imageSubobject ((F i).arrow.app (op X)) =
          etaleFiltration n M N k X d i) ∧
        F 0 = ⊤ ∧ F (d + 1) = ⊥ ∧
        ∀ i j : ℕ, i + j = d → Nonempty ((E.page (d + 2)).X (i, j) ≅
          cokernel (Subobject.ofLE _ _ (hF (Nat.le_succ i)))) := by
  let K := Plus.Q.obj (bigHypersheaf n M N k)
  have hK : K.IsGE 0 := by
    have : (bigHypersheaf n M N k).obj.IsStrictlyGE 0 := by
      dsimp only [bigHypersheaf, sheafComplex]
      infer_instance
    rw [← Plus.isGE_ι_obj_iff]
    exact (show (DerivedCategory.Q.obj (bigHypersheaf n M N k).obj).IsGE 0 from inferInstance)
  let S := diagramSections (finiteTypeInclusion G) (Coeff n M)
  obtain ⟨E, h₂, hE⟩ := truncation_spectralSequence S K
  refine ⟨E, fun i j => ⟨(h₂ i j).some ≪≫ (hP i j).some⟩, fun d => ?_⟩
  obtain ⟨hF, h₀, h₁, hg⟩ := hE d
  let e : (hypercohomology (finiteTypeInclusion G) (Coeff n M) d).obj K ≅ etaleDiagram n M N k d :=
    transportDiagramIso _ _ _
  obtain ⟨hF', h₀', h₁', hg'⟩ := transport_filtration e _ hF d h₀ h₁
  refine ⟨_, hF', fun i X => ?_, h₀', h₁', fun i j hij => ⟨(hg i j hij).some ≪≫ (hg' i).some⟩⟩
  exact (pushStep_app e _ _).trans (hypercohomology_step (finiteTypeInclusion G) (Coeff n M) X K _
    (hypersheafIso n M N k X) d i)

end Filtration

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
