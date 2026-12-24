module

public import Masullo.PartIII.Chapter4.DecalageComparison
import Masullo.PartIII.Chapter4.SplitFramedComplex.ObstructionSite_Imports

/-! Passage from chosen finite presentations to arbitrary polynomial maps
in the first line of (III.4.6.2.3). -/

public section
noncomputable section
namespace Masullo.ADIII.ObstructionTransport

open NumberField IsDedekindDomain CategoryTheory Limits
open Masullo.ADII.Higher Masullo.ADII.Scholze DeformedDeRhamGlobal

attribute [local instance] HasDerivedCategory.standard

section CompletionMaps

variable {A : Type} [CommRing A] (t : A)

private theorem elem_comp {K L P : (CochainComplex (ModuleCat.{0} A) ℤ)} (f : K ⟶ L) (g : L ⟶ P) :
    derivedElemCompletionMapF t (f ≫ g) =
      derivedElemCompletionMapF t f ≫ derivedElemCompletionMapF t g := by
  let stage {U V : (CochainComplex (ModuleCat.{0} A) ℤ)} (k : U ⟶ V) (n : ℕ) :
      derivedElemStage t U n ⟶ derivedElemStage t V n :=
    CochainComplex.mappingCone.map _ _ k k (by
      simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  have he (n : ℕ) : stage (f ≫ g) n = stage f n ≫ stage g n :=
    CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _
  have hp : Limits.Pi.map (stage (f ≫ g)) = Limits.Pi.map (stage f) ≫ Limits.Pi.map (stage g) := by
    rw [Limits.Pi.map_comp_map]
    exact congrArg Limits.Pi.map (funext he)
  rw [derivedElemCompletionMapF_def, derivedElemCompletionMapF_def, derivedElemCompletionMapF_def]
  erw [← (shiftFunctor (CochainComplex (ModuleCat.{0} A) ℤ) (-1 : ℤ)).map_comp, ← CochainComplex.mappingCone.map_comp]
  apply congrArg ((shiftFunctor (CochainComplex (ModuleCat.{0} A) ℤ) (-1 : ℤ)).map)
  congr 1

private theorem elem_id (K : (CochainComplex (ModuleCat.{0} A) ℤ)) : derivedElemCompletionMapF t (𝟙 K) = 𝟙 _ := by
  rw [derivedElemCompletionMapF_def]
  have hp : Limits.Pi.map (f := derivedElemStage t K) (g := derivedElemStage t K)
      (fun n ↦ CochainComplex.mappingCone.map (t ^ (n+1) • 𝟙 K) (t ^ (n+1) • 𝟙 K) (𝟙 K) (𝟙 K)
        (by rw [Category.id_comp, Category.comp_id])) = 𝟙 _ := by
    apply Pi.hom_ext
    intro n
    erw [Pi.map_π, CochainComplex.mappingCone.map_id, Category.comp_id]
  refine Eq.trans ?_ ((shiftFunctor (CochainComplex (ModuleCat.{0} A) ℤ) (-1 : ℤ)).map_id _)
  apply congrArg ((shiftFunctor (CochainComplex (ModuleCat.{0} A) ℤ) (-1 : ℤ)).map)
  refine Eq.trans ?_ (CochainComplex.mappingCone.map_id _)
  congr 1

/-- Principal Milnor completion, with the specified maps on cochains. -/
@[expose] def principalCompletion : (CochainComplex (ModuleCat.{0} A) ℤ) ⥤ (CochainComplex (ModuleCat.{0} A) ℤ) where
  obj := derivedElemCompletion t
  map := derivedElemCompletionMapF t
  map_id := by exact elem_id t
  map_comp := by exact elem_comp t

end CompletionMaps

section Presentations
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
local notation "S" => PowerSeries (𝓞 H)
local notation "P" => PolynomialAlg (𝓞 H)
local notation "R" => (polynomialAlgebraFunctor (H := H))

/-- The small Adams cochain model completed at the parameter. -/
@[expose] def polynomialAdams : P ⥤ CochainComplex (ModuleCat.{0} S) ℤ :=
  R ⋙ (smoothBAlgebras H).ι ⋙ adamsComplexExtFunctor M ⋙
    principalCompletion (PowerSeries.X : S)

private def normalized : DeformedPresentation (H := H) ⥤ CochainComplex (ModuleCat.{0} S) ℤ :=
  deformedPresentationRings M ⋙ RelativeAlgebra.cochains S ⋙
    ComplexShape.embeddingUpNat.extendFunctor _

private def present (X : P) (U : Finset ((R).obj X).obj)
    (hU : Algebra.adjoin (𝓞 H) (U : Set ((R).obj X).obj) = ⊤) :
    DeformedPresentation (H := H) := ⟨(R).obj X, U, hU⟩

private def presentMap {X Y : P} {U : Finset ((R).obj X).obj} {V : Finset ((R).obj Y).obj}
    {hU : Algebra.adjoin (𝓞 H) (U : Set ((R).obj X).obj) = ⊤}
    {hV : Algebra.adjoin (𝓞 H) (V : Set ((R).obj Y).obj) = ⊤}
    (f : X ⟶ Y) (hf : ∀ x ∈ U, ((R).map f).hom.hom x ∈ V) :
    present X U hU ⟶ present Y V hV := ⟨(R).map f, hf⟩

/-- Paper: Complete (III.4.2.4.5), pp. 322–323, used in (III.4.6.2.3), p. 359.
For polynomial rings with specified finite generators the normalized concrete model
agrees with the principal completion of the intrinsic Adams complex. Only maps
taking generators into the specified generators occur here. -/
private theorem finitePresentationAdams :
    ∃ e : ∀ (X : P) (U : Finset ((R).obj X).obj)
        (hU : Algebra.adjoin (𝓞 H) (U : Set ((R).obj X).obj) = ⊤),
        DerivedCategory.Q.obj ((normalized M).obj (present X U hU)) ≅
          DerivedCategory.Q.obj ((polynomialAdams M).obj X),
      ∀ {X Y : P} {U : Finset ((R).obj X).obj} {V : Finset ((R).obj Y).obj}
        (hU : Algebra.adjoin (𝓞 H) (U : Set ((R).obj X).obj) = ⊤)
        (hV : Algebra.adjoin (𝓞 H) (V : Set ((R).obj Y).obj) = ⊤)
        (f : X ⟶ Y) (hf : ∀ x ∈ U, ((R).map f).hom.hom x ∈ V),
        DerivedCategory.Q.map ((normalized M).map (presentMap (hU := hU) (hV := hV) f hf)) ≫
          (e Y V hV).hom =
            (e X U hU).hom ≫ DerivedCategory.Q.map ((polynomialAdams M).map f) := by
  sorry

-- The two legs of the given multiplicative comparison span and normalization
-- give the isomorphism at each presentation, before any place completion.
private theorem normalizedSite (G : DeformedDeRhamAlgebraModel M) :
    let L := (moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
    let A := deformedPresentationRing ⋙ siteOnAffines M G
    let C := normalized M ⋙ L
    ∃ e : ∀ P₀, C.obj P₀ ≅ A.obj P₀,
      ∀ {P₀ Q} (f : P₀ ⟶ Q), C.map f ≫ (e Q).hom = (e P₀).hom ≫ A.map f := by
  intro L A C
  let U := ChainAlgebra.evaluation (CommRingCat.of S)
  let W := U ⋙ L
  let a := Functor.whiskerRight G.toConcrete W
  let b := Functor.whiskerRight G.toGlobal W
  let k := Functor.whiskerRight
    (Functor.whiskerLeft (deformedPresentationRings M) (RelativeAlgebra.κ S)) L
  obtain ⟨e, _, he⟩ := comparison_of_span a k b
    (fun X ↦ isIso_lift_Q (U.map (G.toConcrete.app X)) (G.concrete_qi X))
    (fun X ↦ isIso_lift_Q _ (deformedDeRham_concrete_comparison M X))
    (fun X ↦ isIso_lift_Q (U.map (G.toGlobal.app X)) (G.global_qi X))
  exact ⟨e, he⟩

private theorem descend {D : Type*} [Category* D] (A B : P ⥤ D)
    (e : ∀ (X : P) (U : Finset ((R).obj X).obj)
      (_ : Algebra.adjoin (𝓞 H) (U : Set ((R).obj X).obj) = ⊤), A.obj X ≅ B.obj X)
    (he : ∀ {X Y : P} {U : Finset ((R).obj X).obj} {V : Finset ((R).obj Y).obj}
      (hU : Algebra.adjoin (𝓞 H) (U : Set ((R).obj X).obj) = ⊤)
      (hV : Algebra.adjoin (𝓞 H) (V : Set ((R).obj Y).obj) = ⊤)
      (f : X ⟶ Y), (∀ x ∈ U, ((R).map f).hom.hom x ∈ V) →
        A.map f ≫ (e Y V hV).hom = (e X U hU).hom ≫ B.map f) : Nonempty (A ≅ B) := by
  classical
  have h (X : P) : ∃ U : Finset ((R).obj X).obj,
      Algebra.adjoin (𝓞 H) (U : Set ((R).obj X).obj) = ⊤ := by
    have : Algebra.Smooth (𝓞 H) ((R).obj X).obj := ((R).obj X).property
    exact (inferInstance : Algebra.FiniteType (𝓞 H) ((R).obj X).obj).out
  choose U hU using h
  refine ⟨NatIso.ofComponents (fun X ↦ e X (U X) (hU X)) ?_⟩
  intro X Y f
  let V := U Y ∪ (U X).image ((R).map f).hom.hom
  have hV : Algebra.adjoin (𝓞 H) (V : Set ((R).obj Y).obj) = ⊤ :=
    top_unique ((hU Y).symm.trans_le (Algebra.adjoin_mono (Finset.subset_union_left)))
  have hi := he (hU Y) hV (𝟙 Y) (fun _ hx ↦ Finset.mem_union_left _ hx)
  rw [A.map_id, B.map_id, Category.id_comp, Category.comp_id] at hi
  rw [← hi]
  exact he _ _ f (fun _ hx ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))

private theorem bridge {D E : Type*} [Category* D] [Category* E] (L : D ⥤ E)
    {X Y : E} {B C : D} {U V : E}
    (i : U ≅ X) (j : V ≅ Y) (a : U ≅ L.obj B) (b : V ≅ L.obj C)
    (f : X ⟶ Y) (g : B ⟶ C) (k : U ⟶ V)
    (hf : k ≫ j.hom = i.hom ≫ f) (hg : k ≫ b.hom = a.hom ≫ L.map g) :
    f ≫ (j.symm ≪≫ b).hom = (i.symm ≪≫ a).hom ≫ L.map g := by
  apply (cancel_epi i.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← hf, Category.assoc, Iso.hom_inv_id_assoc, hg]

/-- Paper: Complete (III.4.6.2.3), p. 359. The site and intrinsic completed
Adams models agree on the entire category of polynomial rings. -/
theorem polynomialSiteAdams (G : DeformedDeRhamAlgebraModel M) :
    Nonempty (R ⋙ siteOnAffines M G ≅
      polynomialAdams M ⋙ DerivedCategory.Q ⋙ (moduleCatLift S).mapDerivedCategory) := by
  obtain ⟨i, hi⟩ := normalizedSite M G
  obtain ⟨a, ha⟩ := finitePresentationAdams M
  let L := (moduleCatLift S).mapDerivedCategory
  let l := (moduleCatLift S).mapDerivedCategoryFactors
  refine descend _ _ (fun X U hU ↦ (i (present X U hU)).symm ≪≫
    ((l.symm.app _) ≪≫ L.mapIso (a X U hU))) ?_
  intro X Y U V hU hV f hf
  let p := presentMap (hU := hU) (hV := hV) f hf
  refine bridge L (i _) (i _) _ _ _ _ _ (hi p) ?_
  have hn := l.inv.naturality ((normalized M).map p)
  dsimp only [Functor.comp_map] at hn
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  erw [← Category.assoc, hn, Category.assoc, ← L.map_comp, ha hU hV f hf,
    L.map_comp, Category.assoc]
  rfl

end Presentations
end Masullo.ADIII.ObstructionTransport
