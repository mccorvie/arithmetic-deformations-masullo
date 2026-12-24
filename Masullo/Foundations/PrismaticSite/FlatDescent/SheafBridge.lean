module

public import StacksFrontier.Algebra.Homology.Resolution.Defs.InjectiveResolution
public import Masullo.Foundations.PrismaticSite.Basic
public import Masullo.Foundations.PrismaticSite.BaseChange
public import Masullo.Foundations.PrismaticSite.QCrystalline
public import Masullo.Foundations.PrismaticSite.FlatDescent.Pushout
public import Masullo.Foundations.PrismaticSite.FlatDescent.CechAcyclicity
import Masullo.Foundations.PrismaticSite.FlatDescent.SheafBridge_Imports

/-!
# Flat sheaf condition and acyclicity on the relative prismatic site

Bhatt–Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Corollary 3.12, p. 33.

Bridges `FlatDescent.Pushout` and `FlatDescent.CechAcyclicity` to the relative prismatic site
`Site P X`, establishing `bs_3_12_sheaf_and_acyclic` and deriving
`IsIso (prismaticSheafification P)` and `IsIso (twistSheafification b)`.

For a pointed test over a prism `A`, composition determines the point on every prism
under `A`. The resulting slice equivalence identifies the fibre powers of a singleton
cover with the coproducts of its flat Čech conerve. These covers are cofinal, so the
Čech vanishing criterion (Stacks, Tag 03F9) applies to the underlying abelian sheaf.
Bounded-below resolution comparison then gives the specified map on evaluation.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.ChartSite

attribute [local instance] HasDerivedCategory.standard

universe u

section FlatBasis

/-- The projection from pointed tests is continuous. A common source of two arrows
downstairs carries the same induced point via either triangle. -/
private theorem continuous_forgetPoint {C : Type (u+1)} [Category.{u} C] (F : C ⥤ Type u)
    (J : GrothendieckTopology Cᵒᵖ) :
    (forgetPoint F).IsContinuous (onElements F J) J := by
  apply Functor.isContinuous_of_coverPreserving
  · constructor
    intro ℱ U S x hx V W T k l a b ha hb h
    let Z := op (AsSmall.up.{u,u+1,u+1}.obj
      (F.elementsMk T.unop (F.map k.unop (ULift.down V.unop).val)))
    let c : Z ⟶ V := Quiver.Hom.op (ULift.up (Functor.Elements.homMk k.unop rfl))
    let d : Z ⟶ W := Quiver.Hom.op (ULift.up (Functor.Elements.homMk l.unop
      (lift_relation F a b k l h).symm))
    exact hx c d ha hb (by
      apply Quiver.Hom.unop_inj
      apply ULift.ext
      apply Functor.Elements.hom_ext
      exact congrArg Quiver.Hom.unop h)
  · exact ⟨fun h => h⟩

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p) (X : PadicFormalTarget P)

private theorem deltaPre_isSheaf : Presheaf.IsSheaf (flatTopology P X) (deltaPre P X) := by
  have := continuous_forgetPoint (points P X) (testTopology P)
  exact (forgetPoint (points P X)).op_comp_isSheaf_of_isSheaf
    (onElements (points P X) (testTopology P)) (testTopology P) _ (testModules_isSheaf P)

/-- The singleton flat covers already form a basis. Stability uses only the
commuting square part of the completed pushout. -/
private def singletonFlatTopology : GrothendieckTopology (Under P)ᵒᵖ where
  sieves U := {S | ∃ (V : (Under P)ᵒᵖ) (a : V ⟶ U), S a ∧
    IsFaithfullyFlat a.unop.right.hom}
  top_mem' U := ⟨U, 𝟙 _, trivial, isFaithfullyFlat_id U.unop.right⟩
  pullback_stable' := by
    rintro U V S g ⟨W, a, ha, hf⟩
    obtain ⟨D, b, c, h, hc⟩ := bs_3_12_flat_refinement a.unop.right g.unop.right hf
    let T : Under P := Under.mk (V.unop.hom ≫ c)
    let k : V.unop ⟶ T := Under.homMk c rfl
    let l : W.unop ⟶ T := Under.homMk b (by
      change W.unop.hom ≫ b = V.unop.hom ≫ c
      rw [← Under.w a.unop, ← Under.w g.unop, Category.assoc, h, Category.assoc])
    have eq : k.op ≫ g = l.op ≫ a := by
      apply Quiver.Hom.unop_inj
      exact Under.UnderMorphism.ext h.symm
    refine ⟨op T, k.op, ?_, hc⟩
    exact show S (k.op ≫ g) from eq.symm ▸ S.downward_closed ha l.op
  transitive' := by
    rintro U S ⟨V, a, ha, hf⟩ T h
    obtain ⟨W, b, hb, hg⟩ := h ha
    exact ⟨W, b ≫ a, hb, isFaithfullyFlat_comp a.unop.right b.unop.right hf hg⟩

end FlatBasis

section PointedSlice

variable {C : Type (u+1)} [Category.{u} C] {P : C} (F : Under P ⥤ Type u)
  (U : (AsSmall.{u+1} F.Elements)ᵒᵖ)

/-- The arrow from the underlying test of a point to a test under it. -/
private def testArrow (A : Under P) (T : Under A.right) : A ⟶ (Under.map A.hom).obj T :=
  Under.homMk T.hom rfl

private theorem testArrow_comp (A : Under P) {T W : Under A.right} (k : T ⟶ W) :
    testArrow A T ≫ (Under.map A.hom).map k = testArrow A W :=
  Under.UnderMorphism.ext (Under.w k)

/-- Attach to every test under the underlying object of `U` its induced point. -/
private def pointedTest (T : Under (ULift.down U.unop).obj.right) : Over U :=
  let a := testArrow (ULift.down U.unop).obj T
  let V := op (AsSmall.up.{u,u+1,u+1}.obj
    (F.elementsMk _ (F.map a (ULift.down U.unop).val)))
  Over.mk (show V ⟶ U from Quiver.Hom.op (ULift.up (Functor.Elements.homMk a rfl)))

private theorem overPoint_ext {V W : Over U} {a b : V ⟶ W}
    (e : a.left.unop.down.hom.right = b.left.unop.down.hom.right) : a = b := by
  apply Over.OverMorphism.ext
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  apply Functor.Elements.hom_ext
  exact Under.UnderMorphism.ext e

private def pointedMap {T W : Under (ULift.down U.unop).obj.right} (k : T ⟶ W) :
    pointedTest F U W ⟶ pointedTest F U T := by
  let A := (ULift.down U.unop).obj
  let l := (Under.map A.hom).map k
  have e : F.map l (F.map (testArrow A T) (ULift.down U.unop).val) =
      F.map (testArrow A W) (ULift.down U.unop).val := by
    rw [← F.map_comp_apply, testArrow_comp]
  refine Over.homMk (Quiver.Hom.op (ULift.up (Functor.Elements.homMk l e))) ?_
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  apply Functor.Elements.hom_ext
  exact testArrow_comp A k

/-- The slice over a pointed test is the opposite of the category under its test ring.
The point and the original base map are both forced by composition. -/
private def pointedSlice : (Under (ULift.down U.unop).obj.right)ᵒᵖ ⥤ Over U where
  obj T := pointedTest F U T.unop
  map k := pointedMap F U k.unop
  map_id _ := overPoint_ext F U rfl
  map_comp _ _ := overPoint_ext F U rfl

private theorem pointedSlice_equivalence : (pointedSlice F U).IsEquivalence where
  faithful := by
    constructor
    intro T W a b e
    apply Quiver.Hom.unop_inj
    exact Under.UnderMorphism.ext (congrArg (fun m => m.left.unop.down.hom.right) e)
  full := by
    constructor
    intro T W a
    have e : W.unop.hom ≫ a.left.unop.down.hom.right = T.unop.hom :=
      congrArg (fun f => f.unop.down.hom.right) (Over.w a)
    exact ⟨(show W.unop ⟶ T.unop from Under.homMk a.left.unop.down.hom.right e).op,
      overPoint_ext F U rfl⟩
  essSurj := by
    constructor
    intro V
    let A := (ULift.down U.unop).obj
    let a := V.hom.unop.down.hom
    let T : Under A.right := Under.mk a.right
    let i : (Under.map A.hom).obj T ≅ (ULift.down V.left.unop).obj :=
      Under.isoMk (Iso.refl _) ((Category.comp_id _).trans (Under.w a))
    have e : testArrow A T ≫ i.hom = a :=
      Under.UnderMorphism.ext (Category.comp_id _)
    let j : (ULift.down (pointedTest F U T).left.unop) ≅ (ULift.down V.left.unop) :=
      Functor.Elements.isoMk i (by
        change F.map i.hom (F.map (testArrow A T) (ULift.down U.unop).val) = _
        rw [← F.map_comp_apply, e]
        exact V.hom.unop.down.map_val)
    refine ⟨op T, ⟨(Over.isoMk (AsSmall.up.mapIso j).op ?_ : V ≅ pointedTest F U T).symm⟩⟩
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Functor.Elements.hom_ext
    exact e

end PointedSlice

section LiftCover

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p) (X : PadicFormalTarget P)

/-- Every covering sieve contains a cover lifted from a flat prism map, with the induced
point and the composite base map. -/
private theorem exists_pointed_cover (U : Site P X) (S : Sieve U)
    (hS : S ∈ flatTopology P X U) :
    ∃ (B : BP.{u} p) (b : ((toUnder P X).obj (op U)).right ⟶ B),
      IsFaithfullyFlat b.hom ∧ S (pointedTest (points P X) U (Under.mk b)).hom := by
  have hle : testTopology P ≤ singletonFlatTopology P := by
    apply sInf_le
    exact fun _ _ h => h
  let H := forgetPoint (points P X)
  have ht : S.functorPushforward H ∈ testTopology P (H.obj U) := hS
  obtain ⟨V, a, ha, hf⟩ := hle _ ht
  refine ⟨V.unop.right, a.unop.right, hf, ?_⟩
  apply recover_sieve (points P X) S
  let A := (H.obj U).unop
  let T : Under A.right := Under.mk a.unop.right
  let k : V.unop ⟶ (Under.map A.hom).obj T :=
    Under.homMk (𝟙 _) ((Category.comp_id _).trans (Under.w a.unop).symm)
  have e : k.op ≫ a = (testArrow A T).op := by
    apply Quiver.Hom.unop_inj
    exact Under.UnderMorphism.ext (Category.comp_id _)
  have h := (S.functorPushforward H).downward_closed ha k.op
  rw [e] at h
  exact h

end LiftCover

section Evaluation

open Stacks.Cohomology Stacks.CechSite

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {R : Type u} [CommRing R]

/-- On forgetting scalars, injective module sheaves are acyclic for sections over every
object. Thus vanishing of higher cohomology of the underlying abelian sheaf suffices for
evaluation of any bounded-below injective resolution, even one starting in negative degrees. -/
private theorem evaluation_quasiIso_of_vanishing (M : Sheaf J (ModuleCat.{u} R))
    (U : Cᵒᵖ)
    (h : ∀ n : ℕ, 0 < n → IsZero (Sheaf.H'
      ((sheafCompose J (forget₂ (ModuleCat.{u} R) Ab.{u})).obj M) n U.unop))
    (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor _ 0).obj M)) :
    QuasiIso (((sheafToPresheaf J _ ⋙ (evaluation _ _).obj U).mapHomologicalComplex
      (.up ℤ)).map I.ι) := by
  let F := sheafCompose J (forget₂ (ModuleCat.{u} R) Ab.{u})
  let G := sheafToPresheaf J Ab.{u} ⋙ (evaluation _ _).obj U
  have : PreservesFiniteLimits F := ModuleSheaf.preservesFiniteLimits_sheafCompose_forget₂ J R
  have : PreservesFiniteColimits F := ModuleSheaf.preservesFiniteColimits_sheafCompose_forget₂ J R
  have : F.Additive :=
    preservesFiniteLimits_le_additiveFunctor _ _ _ (inferInstance : PreservesFiniteLimits F)
  have hF (T : Sheaf J (ModuleCat.{u} R)) (hT : Injective T) : G.rightAcyclic (F.obj T) := by
    apply (rightAcyclic_iff_isZero_rightDerived G _).mpr
    exact ModuleSheaf.isZero_rightDerived_sheafSections_of_injective.{u} R T U.unop
  have hM : G.rightAcyclic (F.obj M) := by
    apply (rightAcyclic_iff_isZero_rightDerived G _).mpr
    intro n hn
    exact (h n hn).of_iso
      (FreeYonedaUnivLE.rightDerivedSheafToPresheafEvaluationIsoSheafCohomology J _ n U.unop)
  let K : CochainComplex.Plus (Sheaf J (ModuleCat.{u} R)) := ⟨I.cocomplex, I.boundedBelow⟩
  let i : inDegreeZero M ⟶ K := ObjectProperty.homMk I.ι
  let k := F.mapCochainComplexPlus.map i
  have hk : QuasiIso k.hom := HomologicalComplex.quasiIso_map_of_preservesHomology I.ι F
  have ha : ∀ n, G.rightAcyclic (F.obj ((inDegreeZero M).obj.X n)) := by
    intro n
    by_cases hn : n = 0
    · subst n
      exact G.rightAcyclic.prop_of_iso
        (F.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)).symm hM
    exact hF _ (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n hn).injective
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (forget₂ (ModuleCat.{u} R) Ab.{u})).mp
  exact G.quasiIso_mapHomologicalComplex_of_rightAcyclic k.hom
    (F.mapCochainComplexPlus.obj (inDegreeZero M)).property
    (F.mapCochainComplexPlus.obj K).property ha (fun n => hF _ (I.injective n))

/-- A family with all finite nonempty fibre products and with vanishing
positive Čech cohomology for the given module presheaf. -/
private def cechVanishing (M : Cᵒᵖ ⥤ ModuleCat.{u} R) {U : C}
    (E : PreZeroHypercover.{u} U) : Prop :=
  ∃ _ : ∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a => Over.mk (E.f (i a))),
    ∀ n : ℕ, 0 < n → IsZero (cechCohomology E M n)

/-- Apply the cofinal covering criterion (Stacks, Tag 03F9) to the underlying abelian
sheaf, using the sheafification unit to identify the coefficients. -/
private theorem vanishing_of_cech (M : Cᵒᵖ ⥤ ModuleCat.{u} R) (hM : Presheaf.IsSheaf J M)
    (hc : ∀ (U : C) (S : Sieve U), S ∈ J U → ∃ E : PreZeroHypercover.{u} U,
      E.sieve₀ ∈ J U ∧ E.sieve₀ ≤ S ∧ cechVanishing M E)
    (U : C) (n : ℕ) (hn : 0 < n) :
    IsZero (Sheaf.H'
      ((sheafCompose J (forget₂ (ModuleCat.{u} R) Ab.{u})).obj
        ((presheafToSheaf J _).obj M)) n U) := by
  let Cov := fun V : C => { E : { E : PreZeroHypercover.{u} V // E.sieve₀ ∈ J V } |
    cechVanishing M E.val }
  have hp {V} (E : { E : PreZeroHypercover.{u} V // E.sieve₀ ∈ J V }) (hE : E ∈ Cov V) :
      ∀ (m : ℕ) (i : Fin (m + 1) → E.val.I₀), HasProduct (fun a => Over.mk (E.val.f (i a))) :=
    (show cechVanishing M E.val from hE).choose
  refine sheafCohomology_isZero_of_cechCohomology_isZero.{u,u,u} J Set.univ Cov hp
    (fun _ _ => ⟨trivial, fun _ => trivial, fun _ _ => trivial⟩) ?_ _ ?_ U trivial n hn
  · intro V _ S hS
    obtain ⟨E, h, hle, hz⟩ := hc V S hS
    exact ⟨⟨E, h⟩, hz, hle⟩
  · intro V E hE m hm
    let := hp E hE
    have hz := (show cechVanishing M E.val from hE).choose_spec m hm
    have : IsIso (toSheafify J M) := isIso_toSheafify J hM
    apply isZero_cechCohomology_comp_coefficients E.val (forget₂ (ModuleCat.{u} R) Ab.{u})
      ((sheafToPresheaf J _).obj ((presheafToSheaf J _).obj M))
    exact hz.of_iso ((HomologicalComplex.homologyFunctor _ _ m).mapIso
      ((Stacks.CechSite.cechComplexFunctor E.val).mapIso (asIso (toSheafify J M))).symm)

private theorem evaluation_of_cech (M : Cᵒᵖ ⥤ ModuleCat.{u} R) (hM : Presheaf.IsSheaf J M)
    (hc : ∀ (U : C) (S : Sieve U), S ∈ J U → ∃ E : PreZeroHypercover.{u} U,
      E.sieve₀ ∈ J U ∧ E.sieve₀ ≤ S ∧ cechVanishing M E)
    (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor _ 0).obj
      ((presheafToSheaf J _).obj M))) (U : Cᵒᵖ) :
    QuasiIso
      ((CochainComplex.singleFunctor _ 0).map
          (((sheafificationAdjunction J _).unit.app M).app U) ≫
        ((sheafToPresheaf J _ ⋙ (evaluation _ _).obj U).mapCochainComplexSingleFunctor 0).inv.app
          ((presheafToSheaf J _).obj M) ≫
        ((sheafToPresheaf J _ ⋙ (evaluation _ _).obj U).mapHomologicalComplex (.up ℤ)).map I.ι) := by
  have : IsIso ((sheafificationAdjunction J _).unit.app M) := isIso_toSheafify J hM
  have := evaluation_quasiIso_of_vanishing _ U (vanishing_of_cech M hM hc U.unop) I
  infer_instance

end Evaluation

section SingletonCech

open Stacks.CechSite AlgebraicTopology

variable {C : Type u} [SmallCategory C] {U V : C} (f : V ⟶ U)
  (D : CosimplicialObject (Over U)ᵒᵖ)
  (π : ∀ (n : SimplexCategory), Fin (n.len + 1) → ((D.obj n).unop ⟶ Over.mk f))
  (hπ : ∀ n, IsLimit (Fan.mk _ (π n)))
  [hp : ∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => Over.mk f)]

/-- Compare a specified fibre power with the product chosen in the slice. -/
private def powerIso (n : SimplexCategory) :
    (D.obj n).unop ≅ ∏ᶜ (fun _ : Fin (n.len + 1) => Over.mk f) :=
  (hπ n).conePointUniqueUpToIso (limit.isLimit _)

private theorem powerIso_proj (n : SimplexCategory) (i : Fin (n.len + 1)) :
    (powerIso f D π hπ n).hom ≫ Pi.π _ i = π n i :=
  IsLimit.conePointUniqueUpToIso_hom_comp (hπ n) (limit.isLimit _) ⟨i⟩

private def powerMap {m n : SimplexCategory} (a : m ⟶ n) :
    (∏ᶜ (fun _ : Fin (n.len + 1) => Over.mk f)) ⟶
      ∏ᶜ (fun _ : Fin (m.len + 1) => Over.mk f) :=
  Pi.lift fun i => Pi.π _ (a.toOrderHom i)

private theorem powerIso_naturality {m n : SimplexCategory} (a : m ⟶ n)
    (h : ∀ i, (D.map a).unop ≫ π m i = π n (a.toOrderHom i)) :
    (powerIso f D π hπ n).hom ≫ powerMap f a =
      (D.map a).unop ≫ (powerIso f D π hπ m).hom := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, powerMap, Pi.lift_comp_π, powerIso_proj, Category.assoc, powerIso_proj, h]

variable {A : Type*} [Category* A] [Preadditive A] [HasProducts.{u} A]
  (G : (Over U)ᵒᵖ ⥤ A)

/-- There is just one tuple of indices for each simplex of a singleton cover. -/
private def tupleIso (n : SimplexCategory) :
    (∏ᶜ (fun _ : Fin (n.len + 1) → PUnit.{u+1} =>
      G.obj (op (∏ᶜ (fun _ : Fin (n.len + 1) => Over.mk f))))) ≅ G.obj (D.obj n) :=
  productUniqueIso _ ≪≫ G.mapIso (powerIso f D π hπ n).op

/-- Reindexing the chosen fibre powers gives precisely the maps of the specified
cosimplicial diagram. In particular the alternating coface differentials agree. -/
private def singletonIso
    [∀ (n : ℕ) (i : Fin (n + 1) → (PreZeroHypercover.singleton.{u} f).I₀),
      HasProduct (fun a => Over.mk ((PreZeroHypercover.singleton.{u} f).f (i a)))]
    (h : ∀ {m n} (a : m ⟶ n) i, (D.map a).unop ≫ π m i = π n (a.toOrderHom i)) :
    sliceCechCosimplicialObject (PreZeroHypercover.singleton.{u} f) G ≅ D ⋙ G := by
  refine NatIso.ofComponents (fun n => tupleIso f D π hπ G n) ?_
  intro m n a
  let Z := fun k : SimplexCategory =>
    fun _ : Fin (k.len + 1) → PUnit.{u+1} =>
      G.obj (op (∏ᶜ (fun _ : Fin (k.len + 1) => Over.mk f)))
  have e := congrArg (fun k => G.map k.op) (powerIso_naturality f D π hπ a (h a))
  rw [op_comp, op_comp, Quiver.Hom.op_unop, G.map_comp, G.map_comp] at e
  simp only [tupleIso, Iso.trans_hom, Functor.mapIso_hom, productUniqueIso_hom]
  change Pi.lift (f := Z n) (fun _ => Pi.π (Z m) default ≫ G.map (powerMap f a).op) ≫
      Pi.π (Z n) default ≫ G.map (powerIso f D π hπ n).hom.op =
    (Pi.π (Z m) default ≫ G.map (powerIso f D π hπ m).hom.op) ≫ G.map (D.map a)
  rw [Pi.lift_comp_π_assoc, Category.assoc, Category.assoc, e]

end SingletonCech

section VanishingOnSingleton

open Stacks.CechSite AlgebraicTopology
open scoped Simplicial

variable {C : Type u} [SmallCategory C] {U : C} {R : Type u} [CommRing R]

private theorem singletonVanishing {V : C} (f : V ⟶ U)
    (D : CosimplicialObject (Over U)ᵒᵖ)
    (π : ∀ (n : SimplexCategory), Fin (n.len + 1) → ((D.obj n).unop ⟶ Over.mk f))
    (hπ : ∀ n, IsLimit (Fan.mk _ (π n)))
    (h : ∀ {m n} (a : m ⟶ n) i, (D.map a).unop ≫ π m i = π n (a.toOrderHom i))
    (M : Cᵒᵖ ⥤ ModuleCat.{u} R)
    (hex : ∀ n : ℕ, ((alternatingCofaceMapComplex _).obj
      (D ⋙ (Over.forget U).op ⋙ M)).ExactAt (n + 1)) :
    cechVanishing M (PreZeroHypercover.singleton f) := by
  have hp : ∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => Over.mk f) :=
    fun n => HasLimit.mk ⟨_, hπ ⦋n⦌⟩
  have he : ∀ (n : ℕ) (i : Fin (n + 1) → (PreZeroHypercover.singleton.{u} f).I₀),
      HasProduct (fun a => Over.mk ((PreZeroHypercover.singleton.{u} f).f (i a))) :=
    fun n _ => hp n
  refine ⟨he, ?_⟩
  rintro (_ | n) hn
  · exact (Nat.lt_irrefl _ hn).elim
  let e := singletonIso f D π hπ ((Over.forget U).op ⋙ M) h
  exact (hex n).isZero_homology.of_iso
    ((HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso
      (sliceCechComplexIsoOfCosimplicialIso (PreZeroHypercover.singleton.{u} f) e))

/-- Transport the coproducts in a conerve to the fibre products of a singleton cover.
Only products of the chosen object are required in the slice. -/
private theorem vanishing_of_conerve {B : Type*} [Category* B] (L : Bᵒᵖ ⥤ Over U)
    [L.IsEquivalence] (Y : B) (N : CosimplicialObject B) (j : Y ⟶ N.obj ⦋0⦌)
    (hc : ∀ n : ℕ, IsColimit (Cofan.mk (N.obj ⦋n⦌)
      (fun i : Fin (n + 1) => j ≫ N.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))))
    (M : Cᵒᵖ ⥤ ModuleCat.{u} R)
    (hex : ∀ n : ℕ, ((alternatingCofaceMapComplex _).obj
      (N ⋙ L.rightOp ⋙ (Over.forget U).op ⋙ M)).ExactAt (n + 1)) :
    cechVanishing M (PreZeroHypercover.singleton (L.obj (op Y)).hom) := by
  let ι := fun (n : SimplexCategory) (i : Fin (n.len + 1)) =>
    j ≫ N.map (SimplexCategory.const ⦋0⦌ n i)
  refine singletonVanishing _ (N ⋙ L.rightOp) (fun n i => L.map (ι n i).op) ?_ ?_ M hex
  · intro n
    exact isLimitFanMkObjOfIsLimit L (fun _ : Fin (n.len + 1) => op Y)
      (fun i => (ι n i).op) (Cofan.IsColimit.op (hc n.len))
  · intro m n a i
    change L.map (N.map a).op ≫ L.map (ι m i).op = L.map (ι n (a.toOrderHom i)).op
    rw [← L.map_comp, ← op_comp]
    simp only [ι, Category.assoc, ← N.map_comp, SimplexCategory.const_comp]

end VanishingOnSingleton

section FlatCechBasis

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p) (X : PadicFormalTarget P)

/-- On the pointed slice the cosimplicial module of a flat cover is definitionally the
one on the underlying prisms, with scalars restricted along the base map of `U`. -/
private theorem pointed_cech_vanishing (U : Site P X) {B : BP.{u} p}
    (b : ((toUnder P X).obj (op U)).right ⟶ B) (hb : IsFaithfullyFlat b.hom) :
    cechVanishing (deltaPre P X)
      (PreZeroHypercover.singleton (pointedTest (points P X) U (Under.mk b)).hom) := by
  obtain ⟨N⟩ := exists_flatCechConerve b hb
  have := pointedSlice_equivalence (points P X) U
  exact vanishing_of_conerve (pointedSlice (points P X) U) (Under.mk b) N.obj.right
    N.zero_iso.inv N.isCoproduct (deltaPre P X)
    (flatCechConerve_exact ((toUnder P X).obj (op U)).hom N).2.2

private theorem flat_cech_basis (U : Site P X) (S : Sieve U) (hS : S ∈ flatTopology P X U) :
    ∃ E : PreZeroHypercover.{u+1} U, E.sieve₀ ∈ flatTopology P X U ∧
      E.sieve₀ ≤ S ∧ cechVanishing (deltaPre P X) E := by
  obtain ⟨B, b, hb, ha⟩ := exists_pointed_cover P X U S hS
  let a := (pointedTest (points P X) U (Under.mk b)).hom
  let E := PreZeroHypercover.singleton.{u+1} a
  refine ⟨E, flat_cover P X _ a (E.sieve₀_f PUnit.unit) hb, ?_, pointed_cech_vanishing P X U b hb⟩
  apply (Sieve.generate_le_iff E.presieve₀ S).mpr
  rintro _ _ ⟨i⟩
  exact ha

end FlatCechBasis

/-- Paper: BS Corollary 3.12, p. 33. The structure presheaf `deltaPre P X` is a sheaf for
`flatTopology P X`, and every bounded-below injective resolution of `deltaO P X` computes
`deltaPre P X` on every pointed test object `U`. -/
theorem bs_3_12_sheaf_and_acyclic
    {p : ℕ} [Fact p.Prime] (P : BP.{u} p) (X : PadicFormalTarget P) :
    Presheaf.IsSheaf (flatTopology P X) (deltaPre P X) ∧
    ∀ (I : CochainComplex.InjectiveResolution
        ((CochainComplex.singleFunctor _ 0).obj (deltaO P X)))
      (U : (Site P X)ᵒᵖ),
      QuasiIso
        ((CochainComplex.singleFunctor _ 0).map
            (((sheafificationAdjunction (flatTopology P X) _).unit.app (deltaPre P X)).app U) ≫
          ((sheafToPresheaf (flatTopology P X) _ ⋙
              (evaluation _ _).obj U).mapCochainComplexSingleFunctor 0).inv.app (deltaO P X) ≫
          ((sheafToPresheaf (flatTopology P X) _ ⋙
              (evaluation _ _).obj U).mapHomologicalComplex (.up ℤ)).map I.ι) := by
  have h := deltaPre_isSheaf P X
  exact ⟨h, evaluation_of_cech (deltaPre P X) h (flat_cech_basis P X)⟩

section SheafComparisonHelper

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem acyclic_unit_local {C B : Type*} [Category* C] [Category* B]
    [Abelian C] [Abelian B] [EnoughInjectives C]
    (F : C ⥤ B) [F.Additive] (I : CochainComplex.Plus C)
    (h : ∀ n, F.rightAcyclic (I.obj.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app I) := by
  obtain ⟨n, hn⟩ := I.property
  have : I.obj.IsStrictlyGE n := hn
  obtain ⟨K, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective I n
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj K
  have hj : ∀ m, Injective (J.obj.X m) := fun m => (K.obj.X m).property
  have : QuasiIso i.hom := hi
  have hF : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map i.hom) :=
    F.quasiIso_mapHomologicalComplex_of_rightAcyclic i.hom I.property J.property h
      (fun m => F.rightAcyclic_of_injective (J.obj.X m))
  have : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ hi
  have : IsIso ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso B)
      (F.mapCochainComplexPlus.map i) hF
  have : IsIso (F.rightDerivedFunctorPlusUnit.app I ≫
      (DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus).map i) := by
    rw [← F.rightDerivedFunctorPlusUnit.naturality i]
    infer_instance
  have : IsIso ((DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus).map i) :=
    F.rightDerivedFunctorPlus.map_isIso (DerivedCategory.Plus.Q.map i)
  exact IsIso.of_isIso_comp_right _ ((DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus).map i)

private theorem sheafComparison_isIso_of_acyclic
    {C : Type 1} [SmallCategory C] (J : GrothendieckTopology C)
    (A : Type 1) [CommRing A] (M : Cᵒᵖ ⥤ ModuleCat.{1} A)
    (hacyc : ∀ (I : CochainComplex.InjectiveResolution
        ((CochainComplex.singleFunctor _ 0).obj ((presheafToSheaf J _).obj M))) (V : Cᵒᵖ),
      QuasiIso
        ((CochainComplex.singleFunctor _ 0).map
            (((sheafificationAdjunction J _).unit.app M).app V) ≫
          ((sheafToPresheaf J _ ⋙
              (evaluation _ _).obj V).mapCochainComplexSingleFunctor 0).inv.app
            ((presheafToSheaf J _).obj M) ≫
          ((sheafToPresheaf J _ ⋙
              (evaluation _ _).obj V).mapHomologicalComplex (.up ℤ)).map I.ι)) :
    IsIso (sheafComparison J A M) := by
  let L := presheafToSheaf J (ModuleCat.{1} A)
  let U := sheafToPresheaf J (ModuleCat.{1} A)
  let adj := sheafificationAdjunction J (ModuleCat.{1} A)
  obtain ⟨I, _, _⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0
    ((CochainComplex.singleFunctor _ 0).obj (L.obj M))
  let IPlus : CochainComplex.Plus (Sheaf J (ModuleCat.{1} A)) := ⟨I.cocomplex, I.boundedBelow⟩
  let K : CochainComplex.Plus (Cᵒᵖ ⥤ ModuleCat.{1} A) := U.mapCochainComplexPlus.obj IPlus
  let m : ((CochainComplex.singleFunctor _ 0).obj M) ⟶ K.obj :=
    (CochainComplex.singleFunctor _ 0).map (adj.unit.app M) ≫
      (U.mapCochainComplexSingleFunctor 0).inv.app (L.obj M) ≫
      (U.mapHomologicalComplex (.up ℤ)).map I.ι
  have hqi : QuasiIso m := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro V
    let E := (evaluation Cᵒᵖ (ModuleCat.{1} A)).obj V
    have hcomp :
        (E.mapHomologicalComplex (.up ℤ)).map m =
          (E.mapCochainComplexSingleFunctor 0).hom.app M ≫
          ((CochainComplex.singleFunctor _ 0).map ((adj.unit.app M).app V) ≫
            ((U ⋙ E).mapCochainComplexSingleFunctor 0).inv.app (L.obj M) ≫
            ((U ⋙ E).mapHomologicalComplex (.up ℤ)).map I.ι) := by
      apply HomologicalComplex.hom_ext
      intro k
      simp only [m, E, Functor.mapHomologicalComplex_map_f, HomologicalComplex.comp_f]
      cases k with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ n =>
          exact (E.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _
            (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n)))).eq_of_src _ _
      | negSucc n =>
        exact (E.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _
          (Int.negSucc_ne_zero n))).eq_of_src _ _
    rw [hcomp]
    have h2 := hacyc I V
    exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ inferInstance h2
  let u : inDegreeZero M ⟶ K := ObjectProperty.homMk m
  have hu : IsIso (DerivedCategory.Plus.Q.map u) := by
    have : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map u)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ m).mpr hqi
    exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι
  have hLu : IsIso ((L.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙
      (globalSections A J).rightDerivedFunctorPlus).map u) :=
    transfer_inverts (globalSections A J) L u hqi
  have hInjK : ∀ n : ℤ, Injective (K.obj.X n) := fun n =>
    adj.map_injective (I.cocomplex.X n) (I.injective n)
  have hLimUnitK : IsIso (lim.rightDerivedFunctorPlusUnit.app K) :=
    acyclic_unit_local lim K (fun n => by
      have := hInjK n
      exact lim.rightAcyclic_of_injective (K.obj.X n))
  have hConeK : IsIso ((sheafCone J A).mapCochainComplexPlus.app K) := by
    have hcomp : ∀ n : ℤ,
        IsIso (((CochainComplex.plus (ModuleCat.{1} A)).ι.map
          ((sheafCone J A).mapCochainComplexPlus.app K)).f n) := by
      intro n
      change IsIso (lim.map (toSheafify J (U.obj (I.cocomplex.X n))))
      have : IsIso (toSheafify J (U.obj (I.cocomplex.X n))) :=
        isIso_toSheafify J (I.cocomplex.X n).property
      infer_instance
    have : IsIso ((CochainComplex.plus (ModuleCat.{1} A)).ι.map
        ((sheafCone J A).mapCochainComplexPlus.app K)) :=
      HomologicalComplex.Hom.isIso_of_components _
    exact isIso_of_reflects_iso _ (CochainComplex.plus (ModuleCat.{1} A)).ι
  have hGlobUnitK : IsIso ((globalSections A J).rightDerivedFunctorPlusUnit.app
      (L.mapCochainComplexPlus.obj K)) :=
    acyclic_unit_local (globalSections A J) (L.mapCochainComplexPlus.obj K) (fun n => by
      have : Injective ((L.mapCochainComplexPlus.obj K).obj.X n) :=
        Injective.of_iso (asIso (adj.counit.app (I.cocomplex.X n))).symm (I.injective n)
      exact (globalSections A J).rightAcyclic_of_injective _)
  have hTrK : IsIso ((transfer lim (globalSections A J) L (sheafCone J A)).app K) := by
    have hunit := transfer_unit lim (globalSections A J) L (sheafCone J A) K
    rw [← isIso_comp_left_iff (lim.rightDerivedFunctorPlusUnit.app K), hunit]
    infer_instance
  have hTrM : IsIso ((transfer lim (globalSections A J) L (sheafCone J A)).app (inDegreeZero M)) := by
    have hnat := (transfer lim (globalSections A J) L (sheafCone J A)).naturality u
    have huLim : IsIso ((DerivedCategory.Plus.Q ⋙ lim.rightDerivedFunctorPlus).map u) :=
      lim.rightDerivedFunctorPlus.map_isIso (DerivedCategory.Plus.Q.map u)
    have hcompIso : IsIso ((DerivedCategory.Plus.Q ⋙ lim.rightDerivedFunctorPlus).map u ≫
        (transfer lim (globalSections A J) L (sheafCone J A)).app K) := inferInstance
    rw [hnat] at hcompIso
    exact IsIso.of_isIso_comp_right _
      ((L.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙
        (globalSections A J).rightDerivedFunctorPlus).map u)
  change IsIso ((transfer lim (globalSections A J) L (sheafCone J A)).app (inDegreeZero M) ≫
    (globalSections A J).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (singleMap L (𝟙 (L.obj M)))))
  have hsingle : IsIso (singleMap L (𝟙 (L.obj M))) := by
    have : IsIso ((CochainComplex.plus (Sheaf J (ModuleCat.{1} A))).ι.map
        (singleMap L (𝟙 (L.obj M)))) := by
      change IsIso ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app M ≫
        (CochainComplex.singleFunctor (Sheaf J (ModuleCat.{1} A)) 0).map (𝟙 (L.obj M)))
      infer_instance
    exact isIso_of_reflects_iso _ (CochainComplex.plus (Sheaf J (ModuleCat.{1} A))).ι
  infer_instance

end SheafComparisonHelper

/-- Paper: BS Corollary 3.12, p. 33. Sheafification from derived diagram limits on
pointed tests to prismatic sheaf cohomology is an isomorphism. -/
theorem prismaticSheafification_isIso_of_bs_3_12
    {p : ℕ} [Fact p.Prime] (P : BP.{0} p) :
    IsIso (prismaticSheafification P) := by
  have happ : ∀ X : (PadicFormalTarget P)ᵒᵖ, IsIso ((prismaticSheafification P).app X) := by
    intro X
    change IsIso ((lowerSections P.obj.carrier).map
      (sheafComparison (flatTopology P X.unop) _ (deltaPre P X.unop)))
    have := sheafComparison_isIso_of_acyclic (flatTopology P X.unop)
      (ULift.{1} P.obj.carrier) (deltaPre P X.unop) (bs_3_12_sheaf_and_acyclic P X.unop).2
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- Paper: BS Corollary 3.12, p. 33. The sheafification comparison on the twisted family
for any `q`-crystalline base `b` is an isomorphism. -/
theorem twistSheafification_isIso_of_bs_3_12
    {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p) :
    IsIso (twistSheafification b) := by
  have := prismaticSheafification_isIso_of_bs_3_12 b.P
  have happ : ∀ R, IsIso ((twistSheafification b).app R) := fun R => by
    change IsIso ((prismaticSheafification b.P).app ((twistFunctor b.P).rightOp.obj R))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

end Masullo.Foundations.PrismaticSite

end
end
