module
public import Masullo.PartI.Chapter2.Globalisation.ThreeValues
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import StacksFrontier.Homology.Perfect.Basic
import StacksFrontier.Homology.TorAmplitude.Comparison
import StacksFrontier.Homology.Tor.DerivedChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.CategoryTheory.Sites.Adjunction
import StacksFrontier.Homology.TotalComplexTransport
import StacksFrontier.Homology.KFlat.BifunctorBoundedAbove
import StacksFrontier.CategoryTheory.Localization.DerivingAdjoints
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-! Complete, Proposition I.2.3.4.1 (proof), p. 67.

The sections of a bounded below injective hypersheaf model commute with
perfect coefficient extension. A bounded finite projective resolution computes
the derived base change on all complexes. Tensoring the model with this
resolution preserves the sheaf and injectivity conditions, and exact
sheafification preserves the resulting local quasi-isomorphism. The terminal
chart computes sections, so two models of the constant complex give the same
object in the derived category.

The finite-support coproduct argument specializes the local StacksFrontier
`TotalComplexTransportFinite` source. The local quasi-isomorphism and model
comparison arguments adapt the private constructions in `ThreeValues`.
-/

noncomputable section
namespace Masullo.Complete.Globalisation.PerfectTensor
open CategoryTheory Limits Opposite MonoidalCategory HomologicalComplex
  Masullo.ADII Masullo.ADII.Hab
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => (CochainComplex ModH ℤ : Type 1)
local notation "upZ" => ComplexShape.up ℤ

private def tensorDualHomIso (M : ModH) [Module.Finite Habiro M] [Module.Projective Habiro M] :
    tensorRight M ≅ ihom (ModuleCat.of Habiro (Module.Dual Habiro M)) := by
  let E := Module.evalEquiv Habiro M
  refine NatIso.ofComponents (fun N => ?_) ?_
  · let e₁ := TensorProduct.comm Habiro N M
    let e₂ := TensorProduct.congr E (LinearEquiv.refl Habiro N)
    let e₃ := dualTensorHomEquiv Habiro (Module.Dual Habiro M) N
    let e₄ := (ModuleCat.homLinearEquiv (R := Habiro) (S := Habiro)
      (M := ModuleCat.of Habiro (Module.Dual Habiro M)) (N := N)).symm
    exact (e₁.trans (e₂.trans (e₃.trans e₄))).toModuleIso
  · intro X Y f
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    change (g m) • f.hom x = f.hom ((g m) • x)
    rw [map_smul]

private theorem tensorRight_isRightAdjoint (M : ModH) [Module.Finite Habiro M] [Module.Projective Habiro M] :
    (tensorRight M).IsRightAdjoint := Functor.isRightAdjoint_of_iso (tensorDualHomIso M).symm

section Sheaves
variable {C : Type*} [Category.{0} C] (J : GrothendieckTopology C) [HasSheafify J ModH]
local notation "Pr" => (Cᵒᵖ ⥤ ModH)
local notation "Sh" => Sheaf J ModH
local notation "A" => (presheafToSheaf J ModH)
local notation "R" => (sheafToPresheaf J ModH)

/-- Pointwise right tensoring of a presheaf by a module. -/
private def preTensor : Pr ⥤ ModH ⥤ Pr where
  obj P :=
    { obj M := P ⋙ tensorRight M
      map g :=
        { app U := P.obj U ◁ g
          naturality _ _ f := by dsimp; exact (whisker_exchange _ _).symm }
      map_id M := by ext U : 2; simp
      map_comp f g := by ext U : 2; simp }
  map a :=
    { app M := Functor.whiskerRight a (tensorRight M)
      naturality _ _ g := by ext U : 2; simp [whisker_exchange] }
  map_id P := NatTrans.ext <| funext fun M => NatTrans.ext <| funext fun U => by simp
  map_comp a b := NatTrans.ext <| funext fun M => NatTrans.ext <| funext fun U => by simp

private instance preTensor_additive (P : Pr) : ((preTensor (C := C)).obj P).Additive where
  map_add {M M'} a b := by
    ext U : 2
    exact MonoidalPreadditive.whiskerLeft_add _ _

private instance preTensor_additive_left : (preTensor (C := C)).Additive where
  map_add {P P'} a b := NatTrans.ext <| funext fun M => NatTrans.ext <| funext fun U => by
    change (a.app U + b.app U) ▷ M = _
    simp only [NatTrans.app_add, MonoidalPreadditive.add_whiskerRight]
    rfl

private def sheafTensor : Sh ⥤ ModH ⥤ Sh :=
  R ⋙ preTensor ⋙ (Functor.whiskeringRight ModH Pr Sh).obj A

private instance sheafTensor_additive (P : Sh) : (((sheafTensor J).obj P)).Additive :=
  inferInstanceAs (((preTensor (C := C)).obj ((R).obj P) ⋙ A).Additive)

private instance sheafTensor_additive_left : (sheafTensor J).Additive := by
  unfold sheafTensor
  infer_instance

private theorem tensorSheaf_finite_limits (M : ModH) [Module.Finite Habiro M] [Module.Projective Habiro M] :
    PreservesFiniteLimits ((sheafTensor J).flip.obj M) := by
  have := tensorRight_isRightAdjoint M
  change PreservesFiniteLimits (Sheaf.composeAndSheafify J (tensorRight M))
  unfold Sheaf.composeAndSheafify
  infer_instance

private theorem tensorSheaf_finite_colimits (M : ModH) :
    PreservesFiniteColimits ((sheafTensor J).flip.obj M) := by
  change PreservesFiniteColimits (Sheaf.composeAndSheafify J (tensorRight M))
  infer_instance

private theorem tensorSheaf_injective (M : ModH) [Module.Finite Habiro M] [Module.Projective Habiro M]
    (I : Sh) (hI : Injective I) : Injective (((sheafTensor J).obj I).obj M) := by
  let D := ModuleCat.of Habiro (Module.Dual Habiro M)
  have hR := tensorRight_isRightAdjoint M
  let adj : tensorLeft D ⊣ tensorRight M := (ihom.adjunction D).ofNatIsoRight (tensorDualHomIso M).symm
  have htD := tensorRight_isRightAdjoint D
  have hD : (tensorLeft D).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight D).symm
  have : (Sheaf.composeAndSheafify J (tensorLeft D)).PreservesMonomorphisms := by
    unfold Sheaf.composeAndSheafify
    infer_instance
  let h := (Sheaf.adjunction J adj).map_injective I hI
  let e := (asIso (sheafificationAdjunction J ModH).counit).app ((sheafCompose J (tensorRight M)).obj I)
  exact Injective.of_iso e.symm h

/-- Sheafification commutes with right tensoring by a module. -/
private def sheafifyTensorIso (X : Pr) (M : ModH) :
    (A).obj (((preTensor (C := C)).obj X).obj M) ≅ ((sheafTensor J).obj ((A).obj X)).obj M := by
  let u := Functor.whiskerRight (toSheafify J X) (tensorRight M)
  have h : IsIso ((A).map u) := (J.W_iff _).mp (J.W_of_preservesSheafification _ _ (J.W_toSheafify X))
  exact @asIso _ _ _ _ ((A).map u) h

private theorem sheafifyTensorIso_naturality_left {X Y : Pr} (f : X ⟶ Y) (M : ModH) :
    (A).map (((preTensor (C := C)).map f).app M) ≫ (sheafifyTensorIso J Y M).hom =
      (sheafifyTensorIso J X M).hom ≫ ((sheafTensor J).map ((A).map f)).app M := by
  change (A).map (Functor.whiskerRight f (tensorRight M)) ≫
    (A).map (Functor.whiskerRight (toSheafify J Y) (tensorRight M)) =
      (A).map (Functor.whiskerRight (toSheafify J X) (tensorRight M)) ≫
      (A).map (Functor.whiskerRight ((R).map ((A).map f)) (tensorRight M))
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp]
  rw [toSheafify_naturality]
  rfl

private theorem sheafifyTensorIso_naturality_right (X : Pr) {M N : ModH} (f : M ⟶ N) :
    (A).map (((preTensor (C := C)).obj X).map f) ≫ (sheafifyTensorIso J X N).hom =
      (sheafifyTensorIso J X M).hom ≫ ((sheafTensor J).obj ((A).obj X)).map f := by
  change (A).map (((preTensor (C := C)).obj X).map f) ≫
      (A).map (((preTensor (C := C)).map (toSheafify J X)).app N) =
    (A).map (((preTensor (C := C)).map (toSheafify J X)).app M) ≫
      (A).map (((preTensor (C := C)).obj ((R).obj ((A).obj X))).map f)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (A).map (((preTensor (C := C)).map (toSheafify J X)).naturality f)

end Sheaves

section FiniteSupport
open Category Preadditive
variable {C₀ D₀ : Type*} [Category C₀] [Category D₀] [Preadditive C₀] [Preadditive D₀]

private theorem sum_map_dite_comp (G : C₀ ⥤ D₀) [G.Additive] {ι : Type*} [DecidableEq ι]
    (X : ι → C₀) (s : Finset ι) (hs : ∀ i ∉ s, IsZero (X i)) {Z : D₀} (g : ∀ i, G.obj (X i) ⟶ Z)
    (j : ι) :
    ∑ i ∈ s, G.map (if h : j = i then eqToHom (by rw [h]) else 0) ≫ g i = g j := by
  have := Finset.sum_dite_eq s j (fun i h => G.map (eqToHom (congrArg X h)) ≫ g i)
  simp only [apply_dite G.map, dite_comp, G.map_zero, zero_comp, this]
  split_ifs with hj
  · simp
  · exact (G.map_isZero (hs j hj)).eq_of_src _ _

/-- **An additive functor preserves coproducts with finitely many nonzero terms.** -/
private theorem preservesColimit_discrete_of_finite_support (G : C₀ ⥤ D₀) [G.Additive] {ι : Type*}
    (X : ι → C₀) (s : Finset ι) (hs : ∀ i ∉ s, IsZero (X i)) :
    PreservesColimit (Discrete.functor X) G := by
  classical
  constructor
  intro c hc
  let p : ∀ i, c.pt ⟶ X i := fun i => hc.desc (Cofan.mk (X i)
    fun j => if h : j = i then eqToHom (by rw [h]) else 0)
  have hp : ∀ i j, c.ι.app ⟨j⟩ ≫ p i = if h : j = i then eqToHom (by rw [h]; rfl) else 0 :=
    fun i j => by rw [hc.fac]; rfl
  have hid : ∑ i ∈ s, p i ≫ c.ι.app ⟨i⟩ = 𝟙 c.pt := by
    refine hc.hom_ext fun ⟨j⟩ => ?_
    rw [comp_sum, comp_id]
    simp_rw [← assoc, hp]
    exact sum_map_dite_comp (𝟭 C₀) X s hs (fun i => c.ι.app ⟨i⟩) j
  refine ⟨{
    desc t := ∑ i ∈ s, G.map (p i) ≫ t.ι.app ⟨i⟩
    fac t jj := ?_
    uniq t m hm := ?_ }⟩
  · obtain ⟨j⟩ := jj
    change G.map (c.ι.app ⟨j⟩) ≫ _ = _
    rw [comp_sum]
    simp_rw [← assoc, ← G.map_comp, hp]
    exact sum_map_dite_comp G X s hs (fun i => t.ι.app ⟨i⟩) j
  · have : m = G.map (𝟙 c.pt) ≫ m := by rw [G.map_id, id_comp]
    rw [this, ← hid, G.map_sum, sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [G.map_comp, assoc]
    exact congrArg _ (hm ⟨i⟩)

private theorem injective_coproduct_finite_support {ι : Type} (X : ι → C₀)
    [HasCoproduct X] [HasProduct X] (s : Finset ι) (hs : ∀ i ∉ s, IsZero (X i))
    (hI : ∀ i, Injective (X i)) : Injective (∐ X) := by
  classical
  let p : ∀ j, (∐ X) ⟶ X j := fun j => Sigma.desc fun i => if h : i = j then eqToHom (congrArg X h) else 0
  let i : (∐ X) ⟶ ∏ᶜ X := Pi.lift p
  let r : (∏ᶜ X) ⟶ ∐ X := ∑ j ∈ s, Pi.π X j ≫ Sigma.ι X j
  have hir : i ≫ r = 𝟙 _ := by
    apply Sigma.hom_ext
    intro j
    rw [comp_id]
    dsimp only [r]
    rw [comp_sum, comp_sum]
    simp only [i, Pi.lift_comp_π_assoc]
    have hp (l : ι) : Sigma.ι X j ≫ p l = if h : j = l then eqToHom (congrArg X h) else 0 := by
      exact Sigma.ι_comp_desc _ _
    simp_rw [← Category.assoc, hp]
    exact sum_map_dite_comp (𝟭 C₀) X s hs (fun j => Sigma.ι X j) j
  exact (Retract.mk i r hir).injective

end FiniteSupport

section Diagrams

private def asComplex {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cx) :
    CochainComplex (Cᵒᵖ ⥤ ModH) ℤ where
  X := termPresheaf F
  d i j := Functor.whiskerLeft F (HomologicalComplex.dNatTrans ModH (ComplexShape.up ℤ) i j)
  shape i j h := NatTrans.ext (funext fun U => (F.obj U).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k)

private def asComplexMap {C : Type*} [Category* C] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    asComplex F ⟶ asComplex G where
  f n := Functor.whiskerRight f (HomologicalComplex.eval _ _ n)
  comm' i j _ := NatTrans.ext (funext fun U => (f.app U).comm i j)

private def diagramHomologyIso {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cx) (n : ℤ) :
    (F ⋙ HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n) ≅
      (asComplex F).homology n :=
  NatIso.ofComponents
    (fun U => ((asComplex F).sc n).mapHomologyIso ((evaluation _ ModH).obj U))
    (fun {X Y} f => by
      let short := (asComplex F).sc n
      let t := (evaluation _ ModH).map f
      change ShortComplex.homologyMap (short.mapNatTrans t) ≫
        (short.mapHomologyIso ((evaluation _ ModH).obj Y)).hom =
        (short.mapHomologyIso ((evaluation _ ModH).obj X)).hom ≫ t.app short.homology
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])

private theorem localIff {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    IsLocalQuasiIso J f ↔ QuasiIso
      (((presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (asComplexMap f)) := by
  unfold IsLocalQuasiIso
  rw [quasiIso_iff]
  apply forall_congr'
  intro n
  rw [GrothendieckTopology.W_iff, quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  let a := presheafToSheaf J ModH
  let H := HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n
  let sc := HomologicalComplex.shortComplexFunctor (Cᵒᵖ ⥤ ModH) (ComplexShape.up ℤ) n
  let φ := sc.map (asComplexMap f)
  have hn : (Functor.whiskerRight f H) ≫ (diagramHomologyIso G n).hom =
      (diagramHomologyIso F n).hom ≫ ShortComplex.homologyMap φ := by
    apply NatTrans.ext
    funext U
    exact ShortComplex.mapHomologyIso_hom_naturality φ ((evaluation _ ModH).obj U)
  have h : a.map (Functor.whiskerRight f H) ≫ a.map (diagramHomologyIso G n).hom =
      a.map (diagramHomologyIso F n).hom ≫ a.map (ShortComplex.homologyMap φ) := by
    rw [← a.map_comp, ← a.map_comp, hn]
  have h' := ShortComplex.mapHomologyIso_hom_naturality φ a
  change IsIso (a.map (Functor.whiskerRight f H)) ↔
    IsIso (ShortComplex.homologyMap (a.mapShortComplex.map φ))
  let x := a.map (Functor.whiskerRight f H)
  let y := a.map (ShortComplex.homologyMap φ)
  let eF := a.map (diagramHomologyIso F n).hom
  let eG := a.map (diagramHomologyIso G n).hom
  let bF := (((asComplex F).sc n).mapHomologyIso a).hom
  let bG := (((asComplex G).sc n).mapHomologyIso a).hom
  let z := ShortComplex.homologyMap (a.mapShortComplex.map φ)
  have hxy : x ≫ eG = eF ≫ y := h
  have hzy : z ≫ bG = bF ≫ y := h'
  exact (isIso_comp_right_iff x eG).symm.trans
    (( (congrArg IsIso hxy).to_iff.trans (isIso_comp_left_iff eF y)).trans
      ((isIso_comp_left_iff bF y).symm.trans
        ((congrArg IsIso hzy).symm.to_iff.trans (isIso_comp_right_iff z bG))))

variable {C : Type*} [Category.{0} C]
local notation "Pr" => (Cᵒᵖ ⥤ ModH)
local notation "TPr" => (preTensor (C := C))
local notation "ev[" U "]" => (Functor.obj (evaluation Cᵒᵖ ModH) U)
local notation "Tot[" K "," P "]" => (HomologicalComplex.mapBifunctor K P TPr upZ)

private def evaluatedTensorIso (F : Cᵒᵖ ⥤ Cx) (P : Cx) (U : Cᵒᵖ) :
    ((ev[U]).mapHomologicalComplex upZ).obj (Tot[asComplex F,P]) ≅ (tensorRight P).obj (F.obj U) :=
  Functor.mapBifunctorTotalIso TPr (curriedTensor ModH) ev[U] (𝟭 ModH) ev[U]
    (fun _ _ => Iso.refl _) upZ upZ upZ (fun {_ _} f M => by simp only [Iso.refl_hom]; rfl)
    (fun X {_ _} f => by simp only [Iso.refl_hom, Functor.id_map]; rfl) (asComplex F) P

private theorem evaluatedTensorIso_ι (F : Cᵒᵖ ⥤ Cx) (P : Cx) (U : Cᵒᵖ) (p q n : ℤ)
    (h : p + q = n) :
    (HomologicalComplex.ιMapBifunctor (asComplex F) P TPr upZ p q n h).app U ≫
        (evaluatedTensorIso F P U).hom.f n =
      HomologicalComplex.ιTensorObj (F.obj U) P p q n h := by
  have he := Functor.ι_mapBifunctorTotalIso_hom TPr (curriedTensor ModH) ev[U] (𝟭 ModH) ev[U]
    (fun _ _ => Iso.refl _) upZ upZ (c := upZ) (fun {_ _} f M => by simp only [Iso.refl_hom]; rfl)
    (fun X {_ _} f => by simp only [Iso.refl_hom, Functor.id_map]; rfl) (asComplex F) P p q n h
  change (HomologicalComplex.ιMapBifunctor (asComplex F) P TPr upZ p q n h).app U ≫
    (evaluatedTensorIso F P U).hom.f n = 𝟙 _ ≫ HomologicalComplex.ιTensorObj (F.obj U) P p q n h at he
  rw [Category.id_comp] at he
  exact he

private theorem evaluatedTensorIso_natural (F : Cᵒᵖ ⥤ Cx) (P : Cx) {U V : Cᵒᵖ} (g : U ⟶ V) (n : ℤ) :
    ((Tot[asComplex F,P]).X n).map g ≫ (evaluatedTensorIso F P V).hom.f n =
      (evaluatedTensorIso F P U).hom.f n ≫ ((tensorRight P).map (F.map g)).f n := by
  let B := (((TPr).mapBifunctorHomologicalComplex upZ upZ).obj (asComplex F)).obj P
  let H := B.toGradedObject.isColimitCofanMapObj (ComplexShape.π upZ upZ upZ) n
  let HC := Cofan.isColimitMapCoconeEquiv ev[U] _ _ (isColimitOfPreserves ev[U] H)
  apply Cofan.IsColimit.hom_ext HC
  rintro ⟨⟨p, q⟩, h⟩
  change p + q = n at h
  let ι := HomologicalComplex.ιMapBifunctor (asComplex F) P TPr upZ p q n h
  change ι.app U ≫ ((Tot[asComplex F,P]).X n).map g ≫ (evaluatedTensorIso F P V).hom.f n =
    ι.app U ≫ (evaluatedTensorIso F P U).hom.f n ≫ ((tensorRight P).map (F.map g)).f n
  rw [← Category.assoc, ← ι.naturality, Category.assoc]
  have hV := evaluatedTensorIso_ι F P V p q n h
  have hU := evaluatedTensorIso_ι F P U p q n h
  change ι.app V ≫ _ = _ at hV
  change ι.app U ≫ _ = _ at hU
  rw [hV, ← Category.assoc, hU]
  change ((F.map g).f p ▷ P.X q) ≫ ιTensorObj (F.obj V) P p q n h =
    ιTensorObj (F.obj U) P p q n h ≫ (HomologicalComplex.mapBifunctorMap (F.map g) (𝟙 P)
      (curriedTensor ModH) upZ).f n
  have he := HomologicalComplex.ι_mapBifunctorMap (F.map g) (𝟙 P) (curriedTensor ModH) upZ p q n h
  change _ = ((F.map g).f p ▷ P.X q) ≫ _ ≫ ιTensorObj (F.obj V) P p q n h at he
  rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id] at he
  exact (congrArg (((F.map g).f p ▷ P.X q) ≫ ·)
    (Category.id_comp (ιTensorObj (F.obj V) P p q n h))).symm.trans he.symm

private def diagramTensorIso (F : Cᵒᵖ ⥤ Cx) (P : Cx) :
    Tot[asComplex F,P] ≅ asComplex (F ⋙ tensorRight P) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => NatIso.ofComponents (fun U => (HomologicalComplex.eval _ _ n).mapIso (evaluatedTensorIso F P U))
      (fun g => evaluatedTensorIso_natural F P g n))
    (fun i j _ => NatTrans.ext (funext fun U => (evaluatedTensorIso F P U).hom.comm i j))

private theorem diagramTensorIso_naturality {F G : Cᵒᵖ ⥤ Cx} (u : F ⟶ G) (P : Cx) :
    HomologicalComplex.mapBifunctorMap (asComplexMap u) (𝟙 P) TPr upZ ≫ (diagramTensorIso G P).hom =
      (diagramTensorIso F P).hom ≫ asComplexMap (Functor.whiskerRight u (tensorRight P)) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply NatTrans.ext
  funext U
  have h := Functor.mapBifunctorTotalIso_hom_naturality TPr (curriedTensor ModH) ev[U] (𝟭 ModH) ev[U]
    (fun _ _ => Iso.refl _) upZ upZ (c := upZ) (fun {_ _} f M => by simp only [Iso.refl_hom]; rfl)
    (fun X {_ _} f => by simp only [Iso.refl_hom, Functor.id_map]; rfl)
    (asComplex F) (asComplex G) P P (asComplexMap u) (𝟙 P)
  rw [CategoryTheory.Functor.map_id] at h
  exact HomologicalComplex.congr_hom h n

section Local

variable (J : GrothendieckTopology C) [HasSheafify J ModH]
local notation "Sh" => (Sheaf J ModH)
local notation "A" => (presheafToSheaf J ModH)
local notation "R" => (sheafToPresheaf J ModH)
local notation "TSh" => (sheafTensor J)
local notation "A₀" => (Functor.mapHomologicalComplex A upZ)

attribute [local instance 10000] Sheaf.instHasColimitsOfShape Sheaf.instHasColimitsOfSize

private instance sheafTensor_hasMapBifunctor (K : CochainComplex Sh ℤ) (P : Cx) :
    HomologicalComplex.HasMapBifunctor K P TSh upZ := by
  intro n
  exact HasColimitsOfShape.has_colimit _

private theorem tensorSheaf_kFlat (P : Cx) (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hfin : ∀ n, Module.Finite Habiro (P.X n)) (hproj : ∀ n, Module.Projective Habiro (P.X n)) :
    CochainComplex.KFlatBifunctor.KFlat TSh P := by
  apply CochainComplex.KFlatBifunctor.kFlat_of_isStrictlyLE_of_isStrictlyGE TSh P b a
  intro q
  have := hfin q
  have := hproj q
  let M := P.X q
  let G := (TSh).flip.obj M
  have : PreservesFiniteLimits G := tensorSheaf_finite_limits J M
  have : PreservesFiniteColimits G := tensorSheaf_finite_colimits J M
  apply CochainComplex.KFlatBifunctor.kFlat_single_of_exact TSh M q
  intro K hK n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  change IsZero ((((G.mapHomologicalComplex upZ).obj K)).homology n)
  exact (G.map_isZero ((hK n).isZero_homology)).of_iso ((K.sc n).mapHomologyIso G)

private def sheafifyTotalIso (K : CochainComplex Pr ℤ) (P : Cx) :
    (A₀).obj (Tot[K,P]) ≅ HomologicalComplex.mapBifunctor ((A₀).obj K) P TSh upZ :=
  Functor.mapBifunctorTotalIso TPr TSh A (𝟭 ModH) A (sheafifyTensorIso J) upZ upZ upZ
    (sheafifyTensorIso_naturality_left J) (sheafifyTensorIso_naturality_right J) K P

private theorem sheafifyTotalIso_naturality {K L : CochainComplex Pr ℤ} (u : K ⟶ L) (P : Cx) :
    (A₀).map (HomologicalComplex.mapBifunctorMap u (𝟙 P) TPr upZ) ≫ (sheafifyTotalIso J L P).hom =
      (sheafifyTotalIso J K P).hom ≫ HomologicalComplex.mapBifunctorMap ((A₀).map u) (𝟙 P) TSh upZ := by
  have h := Functor.mapBifunctorTotalIso_hom_naturality TPr TSh A (𝟭 ModH) A (sheafifyTensorIso J)
    upZ upZ (c := upZ) (sheafifyTensorIso_naturality_left J) (sheafifyTensorIso_naturality_right J)
    K L P P u (𝟙 P)
  rw [CategoryTheory.Functor.map_id] at h
  exact h

private theorem tensor_local {F G : Cᵒᵖ ⥤ Cx} (u : F ⟶ G) (hu : IsLocalQuasiIso J u)
    (P : Cx) (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hfin : ∀ n, Module.Finite Habiro (P.X n)) (hproj : ∀ n, Module.Projective Habiro (P.X n)) :
    IsLocalQuasiIso J (Functor.whiskerRight u (tensorRight P)) := by
  have hu' := (localIff J u).mp hu
  let K := asComplex F
  let L := asComplex G
  let v := HomologicalComplex.mapBifunctorMap (asComplexMap u) (𝟙 P) TPr upZ
  let w := HomologicalComplex.mapBifunctorMap ((A₀).map (asComplexMap u)) (𝟙 P) TSh upZ
  have hw : QuasiIso w := CochainComplex.KFlatBifunctor.quasiIso_of_kFlat TSh P
    (tensorSheaf_kFlat J P a b hfin hproj) _ hu'
  have hv : QuasiIso ((A₀).map v) := (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (sheafifyTotalIso J K P) (sheafifyTotalIso J L P)
      (sheafifyTotalIso_naturality J (asComplexMap u) P).symm)).mpr hw
  apply (localIff J _).mpr
  let u' := asComplexMap (Functor.whiskerRight u (tensorRight P))
  have hn : (A₀).map v ≫ (A₀).map (diagramTensorIso G P).hom =
      (A₀).map (diagramTensorIso F P).hom ≫ (A₀).map u' := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (A₀).map (diagramTensorIso_naturality u P)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk ((A₀).mapIso (diagramTensorIso F P)) ((A₀).mapIso (diagramTensorIso G P)) hn.symm)).mp hv

private theorem tensor_term {F : Cᵒᵖ ⥤ Cx} (T : HyperModel J F) (P : Cx) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] (hfin : ∀ n, Module.Finite Habiro (P.X n))
    (hproj : ∀ n, Module.Projective Habiro (P.X n)) (n : ℤ) :
    ∃ hs : Presheaf.IsSheaf J (termPresheaf (T.val ⋙ tensorRight P) n),
      Injective (⟨termPresheaf (T.val ⋙ tensorRight P) n, hs⟩ : Sh) := by
  classical
  let I := ↥(ComplexShape.π upZ upZ upZ ⁻¹' {n})
  let B := (((TPr).mapBifunctorHomologicalComplex upZ upZ).obj (asComplex T.val)).obj P
  have inst (q : ℤ) : (tensorRight (P.X q)).IsRightAdjoint := by
    have := hfin q
    have := hproj q
    exact tensorRight_isRightAdjoint _
  let Y (i : I) : Sh := (sheafCompose J (tensorRight (P.X i.val.2))).obj
    ⟨termPresheaf T.val i.val.1, T.isSheaf i.val.1⟩
  have hY (i : I) : Injective (Y i) := by
    have := hfin i.val.2
    have := hproj i.val.2
    let X : Sh := ⟨termPresheaf T.val i.val.1, T.isSheaf i.val.1⟩
    have h := tensorSheaf_injective J (P.X i.val.2) X (T.injective i.val.1)
    exact Injective.of_iso (asIso ((sheafificationAdjunction J ModH).counit.app (Y i))) h
  let s : Finset I := (Finset.Icc a b).image fun q => ⟨(n - q, q), by
    change n - q + q = n
    omega⟩
  have hs (i : I) (hi : i ∉ s) : IsZero (Y i) := by
    have hq : i.val.2 ∉ Finset.Icc a b := fun hq => hi (Finset.mem_image.2 ⟨i.val.2, hq, by
      have h := i.property
      change i.val.1 + i.val.2 = n at h
      apply Subtype.ext
      ext
      · change n - i.val.2 = i.val.1
        omega
      · rfl⟩)
    have hz : IsZero (P.X i.val.2) := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hq
      rcases hq with hq | hq
      · exact P.isZero_of_isStrictlyGE a _ hq
      · exact P.isZero_of_isStrictlyLE b _ hq
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact (((curriedTensor ModH).obj ((T.val.obj U).X i.val.1)).map_isZero hz).eq_of_src _ _
  have hI := injective_coproduct_finite_support Y s hs hY
  have hp := preservesColimit_discrete_of_finite_support R Y s hs
  let H := Cofan.isColimitMapCoconeEquiv R _ _ (isColimitOfPreserves R (coproductIsCoproduct Y))
  let hB := B.toGradedObject.isColimitCofanMapObj (ComplexShape.π upZ upZ upZ) n
  let e : (R).obj (∐ Y) ≅ termPresheaf (T.val ⋙ tensorRight P) n :=
    H.coconePointUniqueUpToIso hB ≪≫ (HomologicalComplex.eval _ _ n).mapIso (diagramTensorIso T.val P)
  have he := (Presheaf.isSheaf_of_iso_iff (J := J) e).mp (∐ Y).property
  exact ⟨he, Injective.of_iso ((fullyFaithfulSheafToPresheaf J ModH).preimageIso e) hI⟩

private theorem tensor_bounded {F : Cᵒᵖ ⥤ Cx} (T : HyperModel J F) (P : Cx) (a : ℤ)
    [P.IsStrictlyGE a] : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero (((T.val ⋙ tensorRight P).obj U).X n) := by
  obtain ⟨b, hb⟩ := T.bounded
  refine ⟨b + a, fun n hn U => ?_⟩
  apply (IsZero.iff_id_eq_zero _).mpr
  change 𝟙 ((HomologicalComplex.tensorObj (T.val.obj U) P).X n) = 0
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  rw [Category.comp_id, comp_zero]
  have hs : IsZero (((curriedTensor ModH).obj ((T.val.obj U).X p)).obj (P.X q)) := by
    by_cases hq : q < a
    · exact ((curriedTensor ModH).obj _).map_isZero (P.isZero_of_isStrictlyGE a q hq)
    · change p + q = n at hpq
      exact ((curriedTensor ModH).flip.obj _).map_isZero (hb p (by omega) U)
  exact hs.eq_of_src _ _

/-- Paper: Complete Proposition I.2.3.4.1 (proof), p. 67. Tensoring a bounded below model by a
bounded complex of finite projective modules preserves local quasi-isomorphisms and injective terms. -/
private theorem tensor_model {F : Cᵒᵖ ⥤ Cx} (T : HyperModel J F) (P : Cx) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] (hfin : ∀ n, Module.Finite Habiro (P.X n))
    (hproj : ∀ n, Module.Projective Habiro (P.X n)) :
    ∃ N : HyperModel J (F ⋙ tensorRight P), N.val = T.val ⋙ tensorRight P := by
  choose hs hI using fun n => tensor_term J T P a b hfin hproj n
  exact ⟨⟨T.val ⋙ tensorRight P, hs, hI, tensor_bounded J T P a,
    Functor.whiskerRight T.unit (tensorRight P), tensor_local J T.unit T.isLocal P a b hfin hproj⟩, rfl⟩

end Local

end Diagrams

section DerivedComparison
open StacksDraft.Perfect StacksDraft.TorAmplitude CochainComplex.DerivedExtensionScalars

local notation "Sgl[" M "]" => (Functor.obj (CochainComplex.singleFunctor ModH 0) M)
local notation "Q" => (DerivedCategory.Q (C := ModH))
local notation "W" => (HomologicalComplex.quasiIso ModH (ComplexShape.up ℤ))

private theorem exists_cochain_map (K L : Cx) [K.IsKProjective]
    (g : (Q).obj K ⟶ (Q).obj L) : ∃ p : K ⟶ L, (Q).map p = g := by
  let e := DerivedCategory.quotientCompQhIso ModH
  obtain ⟨p, hp⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient _ _).obj L)).surjective (e.hom.app K ≫ g ≫ e.inv.app L)
  obtain ⟨u, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective p
  refine ⟨u, ?_⟩
  have h := e.hom.naturality u
  change DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map u) ≫ e.hom.app L =
    e.hom.app K ≫ (Q).map u at h
  rw [hp, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at h
  exact (cancel_epi (e.hom.app K)).mp h.symm

private theorem perfect_resolution {k : Type} [Field k] (f : Habiro →+* k)
    (hp : letI := f.toAlgebra; IsPerfectModule (R := Habiro) k) :
    ∃ (P : Cx) (a b : ℤ) (p : P ⟶ Sgl[(ModuleCat.restrictScalars f).obj (ModuleCat.of k k)]),
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧ (∀ n, Module.Finite Habiro (P.X n)) ∧
      (∀ n, Module.Projective Habiro (P.X n)) ∧ P.KFlat ∧ QuasiIso p := by
  letI := f.toAlgebra
  obtain ⟨P, a, b, hGE, hLE, hf, hj, ⟨e⟩⟩ := hp
  have hpj (n : ℤ) : Projective (P.X n) := by
    have := hj n
    infer_instance
  have hK := CochainComplex.isKProjective_of_projective P b
  let M := (ModuleCat.restrictScalars f).obj (ModuleCat.of k k)
  let d : (Q).obj P ≅ (Q).obj (Sgl[M]) := e.symm ≪≫
    (DerivedCategory.singleFunctorIsoCompQ ModH 0).app M
  obtain ⟨p, he⟩ := exists_cochain_map P (Sgl[M]) d.hom
  refine ⟨P, a, b, p, hGE, hLE, hf, hj, kFlat_of_isStrictlyLE_projective P b hpj, ?_⟩
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, he]
  infer_instance

private def extensionTensorIso {k : Type} [Field k] (f : Habiro →+* k) :
    tensorModuleRight ((ModuleCat.restrictScalars f).obj (ModuleCat.of k k)) ≅
      (ModuleCat.extendScalars f) ⋙ ModuleCat.restrictScalars f := by
  letI : Module Habiro k := Module.compHom k f
  refine NatIso.ofComponents (fun N => (TensorProduct.comm Habiro N k).toModuleIso) ?_
  intro X Y g
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  rfl

private def restrictionTensorSingleIso {k : Type} [Field k] (f : Habiro →+* k) :
    tensorRight (Sgl[(ModuleCat.restrictScalars f).obj (ModuleCat.of k k)]) ⋙ Q ≅
      extensionOfScalarsComplexGeneral.{0,0,0} f ⋙ (ModuleCat.restrictScalars f).mapDerivedCategory := by
  let R := ModuleCat.restrictScalars f
  let E := ModuleCat.extendScalars f
  let M := R.obj (ModuleCat.of k k)
  let e : tensorRight (Sgl[M]) ≅ E.mapHomologicalComplex (.up ℤ) ⋙ R.mapHomologicalComplex (.up ℤ) :=
    (termwiseTensorSingleIso M).symm ≪≫
      NatIso.mapHomologicalComplex (extensionTensorIso f) (.up ℤ) ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (E ⋙ R)) (.up ℤ)).symm
  exact Functor.isoWhiskerRight e Q ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ R.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm

private theorem tensor_inverts (P : Cx) (hP : P.KFlat) : (W).IsInvertedBy (tensorRight P ⋙ Q) := by
  intro X Y g hg
  have : QuasiIso g := hg
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_tensorRight_map hP g)

private theorem tensorComparison {k : Type} [Field k] (f : Habiro →+* k) (P : Cx)
    (hP : P.KFlat) (p : P ⟶ Sgl[(ModuleCat.restrictScalars f).obj (ModuleCat.of k k)])
    (hp : QuasiIso p) :
    Nonempty (DerivedCategory.Q ⋙ (derivedExtensionScalarsGeneral.{0,0,0} f).functor ⋙
      (ModuleCat.restrictScalars f).mapDerivedCategory ≅ tensorRight P ⋙ Q) := by
  let E := derivedExtensionScalarsGeneral.{0,0,0} f
  let R := (ModuleCat.restrictScalars f).mapDerivedCategory
  let U := extensionOfScalarsComplexGeneral.{0,0,0} f
  let V := tensorRight P ⋙ Q
  let T := Localization.lift V (tensor_inverts P hP) Q
  let d : Q ⋙ T ≅ V := Localization.fac V (tensor_inverts P hP) Q
  let α : Q ⋙ (E.functor ⋙ R) ⟶ U ⋙ R :=
    (Functor.associator Q E.functor R).inv ≫ Functor.whiskerRight E.comparison R
  let β : Q ⋙ T ⟶ U ⋙ R := d.hom ≫
    Functor.whiskerRight ((tensoringRight Cx).map p) Q ≫ (restrictionTensorSingleIso f).hom
  let E₀ := ModuleCat.extendScalars f
  let : E₀.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj f).isLeftAdjoint
  let : E₀.Additive := CategoryTheory.preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  let Uh := E₀.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  let e : HomotopyCategory.quotient ModH (.up ℤ) ⋙ Uh ≅ U :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (E₀.mapHomotopyCategoryFactors (.up ℤ)) DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso _)
  have hα : ∀ K : Cx, K.KFlat → IsIso (α.app K) := fun K hK => by
    have := E.comparison_isIso_of_kFlat K hK
    dsimp [α]
    infer_instance
  have hβ : ∀ K : Cx, K.KFlat → IsIso (β.app K) := fun K hK => by
    have hh : QuasiIso ((tensorLeft K).map p) := quasiIso_tensorLeft_map K hK p
    have hi : IsIso ((Q).map ((tensorLeft K).map p)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hh
    dsimp only [β, NatTrans.comp_app, Functor.whiskerRight_app]
    change IsIso (d.hom.app K ≫ (Q).map ((tensorLeft K).map p) ≫ (restrictionTensorSingleIso f).hom.app K)
    infer_instance
  have hE : (E.functor ⋙ R).IsLeftDerivedFunctor α W :=
    CochainComplex.DerivedTensor.KFlatDerived.isLeftDerivedFunctor_postcomp_of_isIso_on_kFlat U Uh e
      E.functor E.comparison E.comparison_isIso_of_kFlat R
  have hT : T.IsLeftDerivedFunctor β W :=
    CochainComplex.DerivedTensor.KFlatDerived.isLeftDerivedFunctor_of_isIso_on_kFlat
      (U ⋙ R) (Uh ⋙ R) ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e R) T β hβ
  let i : E.functor ⋙ R ≅ T := Functor.leftDerivedUnique T (E.functor ⋙ R) α β W
  exact ⟨Functor.isoWhiskerLeft Q i ≪≫ d⟩


private def sheafComplex {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J ModH] (F : Cᵒᵖ ⥤ Cx) (hF : ∀ n, Presheaf.IsSheaf J (termPresheaf F n)) :
    CochainComplex (Sheaf J ModH) ℤ where
  X n := ⟨termPresheaf F n, hF n⟩
  d i j := ⟨(asComplex F).d i j⟩
  shape i j hij := Sheaf.hom_ext ((asComplex F).shape i j hij)
  d_comp_d' i j k _ _ := Sheaf.hom_ext ((asComplex F).d_comp_d i j k)

private theorem injectiveComplex {A : Type*} [Category* A] [Abelian A]
    (I : CochainComplex A ℤ) (hi : ∀ n, Injective (I.X n))
    (hb : ∃ m : ℤ, ∀ n < m, IsZero (I.X n)) : I.IsKInjective := by
  obtain ⟨m, hm⟩ := hb
  have : I.IsStrictlyGE m := (CochainComplex.isStrictlyGE_iff _ _).2 hm
  exact CochainComplex.isKInjective_of_injective I m

private def modelAdjunction {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] :=
  (sheafificationAdjunction J ModH).mapHomologicalComplexAdjunction (ComplexShape.up ℤ)

private theorem isIsoComplexCounit {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] (K : CochainComplex (Sheaf J ModH) ℤ) :
    IsIso ((modelAdjunction J).counit.app K) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
  change IsIso ((sheafificationAdjunction J ModH).counit.app (K.X n))
  infer_instance

private theorem modelBounded {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J ModH] {F : Cᵒᵖ ⥤ Cx} (N : HyperModel J F) :
    ∃ m : ℤ, ∀ n < m, IsZero ((sheafComplex N.val N.isSheaf).X n) := by
  obtain ⟨m, hm⟩ := N.bounded
  refine ⟨m, fun n hn => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact (hm n hn U).eq_of_src _ _


private theorem pointwise_local {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] {F G : Cᵒᵖ ⥤ Cx} (u : F ⟶ G) (hu : ∀ U, QuasiIso (u.app U)) :
    IsLocalQuasiIso J u := by
  intro n
  apply (J.W_iff _).mpr
  have hi : IsIso (Functor.whiskerRight u (HomologicalComplex.homologyFunctor ModH (.up ℤ) n)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr (fun U =>
      (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp (hu U) n))
  infer_instance

private def modelOfLocal {C : Type*} [Category* C] {J : GrothendieckTopology C} [HasSheafify J ModH]
    {F G : Cᵒᵖ ⥤ Cx} (u : F ⟶ G) (hu : IsLocalQuasiIso J u) (T : HyperModel J G) : HyperModel J F where
  val := T.val
  isSheaf := T.isSheaf
  injective := T.injective
  bounded := T.bounded
  unit := u ≫ T.unit
  isLocal := fun n => by
    rw [Functor.whiskerRight_comp]
    exact (J.W (A := ModH)).comp_mem _ _ (hu n) (T.isLocal n)

private theorem model_value_iso {C : Type*} [Category* C] {J : GrothendieckTopology C} [HasSheafify J ModH]
    {F : Cᵒᵖ ⥤ Cx} (M N : HyperModel J F) (U : Cᵒᵖ) :
    Nonempty ((Q).obj (M.val.obj U) ≅ (Q).obj (N.val.obj U)) := by
  let R := sheafToPresheaf J ModH
  let R0 := R.mapHomologicalComplex (ComplexShape.up ℤ)
  let L0 := (presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let A : L0 ⊣ R0 := modelAdjunction J
  let P := asComplex F
  let I := sheafComplex M.val M.isSheaf
  let K := sheafComplex N.val N.isSheaf
  let i := (A.homEquiv P I).symm (asComplexMap M.unit)
  let j := (A.homEquiv P K).symm (asComplexMap N.unit)
  have := isIsoComplexCounit J I
  have := isIsoComplexCounit J K
  have hi : QuasiIso i := by
    rw [show i = _ from A.homEquiv_counit P I _, quasiIso_iff_comp_right]
    exact (localIff J M.unit).mp M.isLocal
  have hj : QuasiIso j := by
    rw [show j = _ from A.homEquiv_counit P K _, quasiIso_iff_comp_right]
    exact (localIff J N.unit).mp N.isLocal
  have := injectiveComplex I M.injective (modelBounded M)
  have := injectiveComplex K N.injective (modelBounded N)
  obtain ⟨f, ⟨h⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso i j).1
  have hf : QuasiIso f := by
    have hf' : QuasiIso (i ≫ f) := by
      rw [← DerivedCategory.isIso_Q_map_iff_quasiIso (Sheaf J ModH),
        DerivedCategory.Q_map_eq_of_homotopy (Sheaf J ModH) h]
      infer_instance
    exact (quasiIso_iff_comp_left i f).1 hf'
  let E := R ⋙ (evaluation _ ModH).obj U
  obtain ⟨e, he⟩ := E.homotopyEquivalences_mapHomologicalComplex_map f
    ((CochainComplex.IsKInjective.quasiIso_iff f).mp hf)
  have hq := e.quasiIso_hom
  rw [he] at hq
  have hIso : IsIso ((Q).map ((E.mapHomologicalComplex (.up ℤ)).map f)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  exact ⟨@asIso _ _ _ _ ((Q).map ((E.mapHomologicalComplex (.up ℤ)).map f)) hIso⟩

/-- Paper: Complete Proposition I.2.3.4.1 (proof), p. 67. The derived fibre of the sections is
computed by the constant-coefficient model when the field point is perfect and the affine
augmentation becomes invertible on every chart. -/
public theorem perfect_sections {C : Type*} [Category.{0} C] {J : GrothendieckTopology C}
    [HasSheafify J ModH] [HasLimitsOfShape Cᵒᵖ Cx]
    (U : C) (hU : IsTerminal U)
    {k : Type} [Field k] (f : Habiro →+* k)
    (hp : letI := f.toAlgebra; IsPerfectModule (R := Habiro) k)
    {F : Cᵒᵖ ⥤ Cx} (T : HyperModel J F)
    (u : (Functor.const Cᵒᵖ).obj (tensorUnit ModH (.up ℤ)) ⟶ F)
    (hu : ∀ V, IsIso ((derivedExtensionScalarsGeneral.{0,0,0} f).functor.map ((Q).map (u.app V))))
    (N : HyperModel J ((Functor.const Cᵒᵖ).obj (Sgl[(ModuleCat.restrictScalars f).obj (ModuleCat.of k k)]))) :
    Nonempty ((ModuleCat.restrictScalars f).mapDerivedCategory.obj
      (derivedBaseChange f T.sections) ≅ N.sections) := by
  obtain ⟨P, a, b, p, hGE, hLE, hf, hj, hP, hpq⟩ := perfect_resolution f hp
  obtain ⟨e⟩ := tensorComparison f P hP p hpq
  obtain ⟨T', hT'⟩ := tensor_model J T P a b hf hj
  let L : (Functor.const Cᵒᵖ).obj P ⟶ F ⋙ tensorRight P :=
    (Functor.const Cᵒᵖ).map (HomologicalComplex.leftUnitor P).inv ≫
      (Functor.constComp Cᵒᵖ (tensorUnit ModH (.up ℤ)) (tensorRight P)).inv ≫
      Functor.whiskerRight u (tensorRight P)
  have hL : ∀ V, QuasiIso (L.app V) := by
    intro V
    have hi : IsIso (((Q) ⋙ (derivedExtensionScalarsGeneral.{0,0,0} f).functor ⋙
        (ModuleCat.restrictScalars f).mapDerivedCategory).map (u.app V)) := by
      have := hu V
      change IsIso ((ModuleCat.restrictScalars f).mapDerivedCategory.map
        ((derivedExtensionScalarsGeneral.{0,0,0} f).functor.map ((Q).map (u.app V))))
      infer_instance
    have hi' : IsIso ((tensorRight P ⋙ Q).map (u.app V)) := (NatIso.isIso_map_iff e _).mp hi
    have hqi : QuasiIso ((tensorRight P).map (u.app V)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hi'
    change QuasiIso ((HomologicalComplex.leftUnitor P).inv ≫ 𝟙 _ ≫ (tensorRight P).map (u.app V))
    infer_instance
  let N₁ := modelOfLocal L (pointwise_local J L hL) T'
  let v := (Functor.const Cᵒᵖ).map p
  let N₂ := modelOfLocal v (pointwise_local J v (fun _ => hpq)) N
  obtain ⟨z⟩ := model_value_iso N₁ N₂ (op U)
  have hz : (Q).obj ((tensorRight P).obj (T.val.obj (op U))) ≅ (Q).obj (N.val.obj (op U)) := by
    change (Q).obj (T'.val.obj (op U)) ≅ _ at z
    rwa [hT'] at z
  let eT := (limit.isLimit T.val).conePointUniqueUpToIso (limitOfDiagramInitial hU.op T.val)
  let eN := (limit.isLimit N.val).conePointUniqueUpToIso (limitOfDiagramInitial hU.op N.val)
  exact ⟨e.app (limit T.val) ≪≫ (Q).mapIso ((tensorRight P).mapIso eT) ≪≫ hz ≪≫ (Q).mapIso eN.symm⟩

end DerivedComparison

end Masullo.Complete.Globalisation.PerfectTensor
