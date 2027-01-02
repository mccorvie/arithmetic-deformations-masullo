module

public import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
public import Masullo.PartI.Chapter3.Relative.RelativeSheafLimit
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Base
import Masullo.PartI.Chapter3.Relative.HabiroRelativeComplex_Imports

/-! Complete §I.3.5.4, pp. 105–106. The affine complex in (I.3.5.4.2) is already
`RelativeTotal.crystallineComplex F`, with derived image identified by
`crystallineComplex_comparison`. Its small étale realization is
`RelativeSheafLimit.crystallineSheaf F f`. We use both without changing the
order of totalization, derived completion and hypersheafification. -/

noncomputable section

namespace Masullo.ADII.Scholze.HabiroRelativeComplex

/-! ### Homotopy limits of towers of chain algebras

The comparison in `PrecisionLimit.Tower` uses the Taylor coefficient ring.
Here the coefficients are the completed polynomial base of (I.3.5.4.1).
We use the same bar construction, with augmented cell weights over any
commutative ring. The singleton comparison reduces the assertion to the
Milnor theorem for towers of complexes with surjective transitions. -/

section
namespace RelativeTower
open CategoryTheory Limits Opposite Higher Higher.Weighted Higher.IAlgebra
  Higher.IAlgebra.Precision Higher.IAlgebra.Precision.Bar
open Descent.AffineBar (Index)
variable {k : Type} [CommRing k]
local notation "Δ" => SimplexCategory
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "Cb" => ChainAlgebra (CommRingCat.of k)
local notation "wb" => RelativeAlgebra.weakEquivalences k
local notation "evb" => ChainAlgebra.evaluation (CommRingCat.of k)
local notation "Tot" => total (simplexChains k)
local notation "V" => diagramEquivalences (wb) ℕᵒᵖ

-- The singleton detects equivalences of the weighted totals over any base.
private structure RelativeTotalData where
  S : (Δ ⥤ (Cb)) ⥤ (Cb)
  η : 𝟭 (Cb) ⟶ Functor.const Δ ⋙ S
  weak_unit (A : (Cb)) : (wb) (η.app A)
  invariant : diagramEquivalences (wb) Δ ≤ (wb).inverseImage S
  detect {X Y : Δ ⥤ (Cb)} (f : X ⟶ Y) :
    (wb) (S.map f) ↔
      QuasiIso ((total (simplexChains k)).map (Functor.whiskerRight f (evb)))

section

-- Retain the component formula of the comparison at the singleton.
private def unitMap (E : WeightDiagram (CommRingCat.of k))
    (ops : E.toSimplexWeights.Operations) (hO : E.PreservesConstants ops) :
    𝟭 (ChainAlgebra (CommRingCat.of k)) ⟶ Functor.const Δ ⋙ E.toSimplexWeights.functor ops where
  app A := {
    app I := E.constantLevel A I
    natural u := E.constantLevel_rename A u
    unit := hO.unit A
    mul := hO.mul A }
  naturality A B f := by
    apply ChainAlgebra.Hom.ext
    funext I
    exact (constComparison (E.ε I)).naturality (f.app I)

private theorem of_operations (E : WeightDiagram (CommRingCat.of k))
    (ops : E.toSimplexWeights.Operations) (hO : E.PreservesConstants ops) :
    Nonempty (RelativeTotalData (k := k)) := by
  refine ⟨⟨_, unitMap E ops hO, ?_, ?_, ?_⟩⟩
  · intro A
    exact E.quasiIso_constantLevel A oneI ⟨0⟩
  · intro X Y f hf
    exact E.toSimplexWeights.invariant (Functor.whiskerRight f (evb)) hf
  · intro X Y f
    exact E.quasiIso_map_iff oneI ⟨0⟩ (Functor.whiskerRight f (evb))

private theorem of_products (E : WeightDiagram (CommRingCat.of k)) (P : E.Products)
    (hn : P.Compatible) (hu : P.Unital) (hc : P.Symmetric) (ha : P.Associative)
    (hK : ∀ I, (E.K I).IsStrictlyLE 0) (he : P.Augmented) :
    Nonempty (RelativeTotalData (k := k)) :=
  of_operations E _ (P.preservesConstants hn hu hc ha hK he)

end

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The augmented cell weights construct
the total functor and the singleton detection criterion simultaneously. -/
private theorem relativeTotal_exists : Nonempty (RelativeTotalData (k := k)) := by
  let B := CommRingCat.of k
  let o : Cell.Orders := fun I => by
    letI : Fintype I := FintypeCat.fintype
    exact LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let P := Cell.products B o
  refine of_products (Cell.diagram B o) P
    (P.compatible_iff.mpr ?_) (P.unital_iff.mpr ?_) (P.symmetric_iff.mpr ?_)
    (P.associative_iff.mpr ?_) (Cell.diagram_bounded B o) (P.augmented_iff.mpr ?_)
  · exact fun {_ _ _ _} => Cell.products_compatible_apply B o
  · exact Cell.products_unital_explicit B o
  · exact Cell.products_symmetric B o
  · exact Cell.products_associative B o
  · exact Cell.products_augmented B o

section
variable {ι : Type}
private theorem relative_piMap {X Y : ι → (Cb)} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, (wb) (f i)) : (wb) (Limits.Pi.map f) := by
  have := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := ModuleCat.{0} k) (I := ι)
  have : (wb).IsStableUnderProductsOfShape ι :=
    inferInstanceAs (((HomologicalComplex.quasiIso (ModuleCat.{0} k) (.up ℤ)).inverseImage
      (evb)).IsStableUnderProductsOfShape ι)
  exact MorphismProperty.limMap (W := wb) (Discrete.natTrans (F := Discrete.functor X) (G := Discrete.functor Y)
    (fun j => f j.as)) (fun j => hf j.as)

end

section

variable {D : Type 1} [Category.{0} D] (U : ℕ ⥤ D) {Y : D} (t : IsTerminal Y)
  (S : RelativeTotalData (k := k))

private def allChains (Y : D) :=
  barFunctor U (Cb) ⋙ (evaluation _ _).obj (op Y)

private def prefixes :=
  barFunctor U (Cb) ⋙ (Functor.whiskeringLeft _ _ _).obj U.op

private def restrictChains :
    allChains (k := k) U Y ⋙ Functor.const ℕᵒᵖ ⟶ prefixes (k := k) U where
  app F := (prefixCone U t F).π
  naturality F G f := by
    ext i : 2
    exact ((barMap U f).naturality (t.from (U.obj i.unop)).op).symm

private def constantChains (Y : D) :
    Functor.const Δ ⟶ Functor.const ℕᵒᵖ ⋙ allChains (k := k) U Y where
  app A :=
    { app a := Pi.lift (f := coeff ((Functor.const ℕᵒᵖ).obj A))
        (fun _ : Index U Y a => 𝟙 A)
      naturality := by
        intro a b θ
        apply Bar.hom_ext
        intro s
        erw [Category.assoc, Pi.lift_comp_π, Category.assoc, map_π,
          Pi.lift_comp_π_assoc, Category.id_comp] }
  naturality A B f := by
    ext a : 2
    apply Bar.hom_ext
    intro s
    erw [Category.assoc, Pi.lift_comp_π, Category.assoc, barMap_π,
      Pi.lift_comp_π_assoc, Category.id_comp, Category.comp_id]
    rfl

private theorem bar_weak {F G : ℕᵒᵖ ⥤ (Cb)} (f : F ⟶ G) (hf : V f) (Z : D) :
    diagramEquivalences (wb) Δ ((barMap U f).app (op Z)) := by
  intro a
  exact relative_piMap (X := coeff F) (Y := coeff G)
    (fun s : Index U Z a => f.app (op (s.chain.obj 0))) (fun s => hf _)

variable [U.Full] [U.Faithful]

private def expand :
    (Functor.whiskeringRight ℕᵒᵖ _ _).obj (Functor.const Δ) ⟶ prefixes (k := k) U where
  app F := augmentation U F
  naturality F G f := by
    refine NatTrans.ext (funext fun i => NatTrans.ext (funext fun a => ?_))
    apply Bar.hom_ext
    intro s
    erw [Category.assoc, augmentation_π, Category.assoc, barMap_π, augmentation_π_assoc]
    exact (f.naturality (U.preimage s.base).op).symm

private theorem constant_restrict (B : (Cb)) :
    (Functor.const ℕᵒᵖ).map ((constantChains (k := k) U Y).app B) ≫
      (restrictChains (k := k) U t).app ((Functor.const ℕᵒᵖ).obj B) =
      (expand (k := k) U).app ((Functor.const ℕᵒᵖ).obj B) := by
  refine NatTrans.ext (funext fun i => NatTrans.ext (funext fun a => ?_))
  apply Bar.hom_ext
  intro s
  erw [Category.assoc, pullback_π, Pi.lift_comp_π, augmentation_π]
  rfl

private theorem comparison_fac {A : (Cb)} {F : ℕᵒᵖ ⥤ (Cb)}
    (c : (Functor.const ℕᵒᵖ).obj A ⟶ F) (i : ℕᵒᵖ) :
    ((constantChains (k := k) U Y).app A ≫ (allChains (k := k) U Y).map c) ≫ (prefixCone U t F).π.app i =
      (Functor.const Δ).map (c.app i) ≫ (augmentation U F).app i := by
  have h := congr_app ((restrictChains (k := k) U t).naturality c) i
  have h' := congr_app (constant_restrict U t A) i
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  rw [NatTrans.comp_app] at h'
  refine (Category.assoc _ _ _).trans ((congrArg ((constantChains (k := k) U Y).app A ≫ ·) h).trans ?_)
  rw [← Category.assoc]
  refine (congrArg (· ≫ ((prefixes (k := k) U).map c).app i) h').trans ?_
  exact (congr_app ((expand (k := k) U).naturality c) i).symm

private def fullTotal (Y : D) := allChains (k := k) U Y ⋙ S.S

private def partialTotals := prefixes (k := k) U ⋙ (Functor.whiskeringRight _ _ _).obj S.S

private def toFull (Y : D) :
    𝟭 (Cb) ⟶ Functor.const ℕᵒᵖ ⋙ fullTotal U S Y :=
  S.η ≫ Functor.whiskerRight (constantChains (k := k) U Y) S.S

private def restrictTotals :
    fullTotal U S Y ⋙ Functor.const ℕᵒᵖ ⟶ partialTotals U S where
  app F := {
    app i := S.S.map ((prefixCone U t F).π.app i)
    naturality i j f := by
      exact (Category.id_comp _).trans
        ((congrArg S.S.map ((prefixCone U t F).w f).symm).trans (S.S.map_comp _ _)) }
  naturality F G f := by
    ext i : 2
    exact (S.S.map_comp _ _).symm.trans
      ((congrArg S.S.map (congr_app ((restrictChains (k := k) U t).naturality f) i)).trans
        (S.S.map_comp _ _))

private def toPartial : 𝟭 (ℕᵒᵖ ⥤ (Cb)) ⟶ partialTotals U S :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).map S.η ≫
    Functor.whiskerRight (expand (k := k) U) ((Functor.whiskeringRight _ _ _).obj S.S)

private theorem total_restrict (B : (Cb)) :
    (Functor.const ℕᵒᵖ).map ((toFull U S Y).app B) ≫
      (restrictTotals U t S).app ((Functor.const ℕᵒᵖ).obj B) =
      (toPartial U S).app ((Functor.const ℕᵒᵖ).obj B) := by
  refine NatTrans.ext (funext fun i => ?_)
  change (S.η.app B ≫ S.S.map _) ≫ S.S.map _ = S.η.app B ≫ S.S.map _
  erw [Category.assoc, ← S.S.map_comp]
  exact congrArg (fun f => S.η.app B ≫ S.S.map f) (congr_app (constant_restrict U t B) i)

private theorem weak_comp {A B C : (Cb)} {f : A ⟶ B} {g : B ⟶ C}
    (hf : (wb) f) (hg : (wb) g) : (wb) (f ≫ g) := by
  change QuasiIso ((evb).map _)
  rw [(evb).map_comp]
  exact quasiIso_comp _ _ (hφ := hf) (hφ' := hg)

private theorem partial_weak (F : ℕᵒᵖ ⥤ (Cb)) : V ((toPartial U S).app F) := by
  intro i
  exact weak_comp (S.weak_unit _) ((S.detect _).mpr (quasiIso_prefix U F i.unop (evb)))

-- Compare the tower of constant cosimplicial objects with the tower of
-- prefix replacements. The limit of the latter is the full replacement.
include t in
private theorem comparison_weak {A : (Cb)} {F : ℕᵒᵖ ⥤ (Cb)}
    (c : (Functor.const ℕᵒᵖ).obj A ⟶ F)
    (hc : IsLimit ((evb).mapCone (⟨A, c⟩ : Cone F)))
    (he : ∀ n, Epi ((evb).map (F.map (homOfLE (Nat.le_succ n)).op))) :
    (wb) ((toFull U S Y).app A ≫ (fullTotal U S Y).map c) := by
  change (wb) ((S.η.app A ≫ S.S.map ((constantChains (k := k) U Y).app A)) ≫
    S.S.map ((allChains (k := k) U Y).map c))
  erw [Category.assoc, ← S.S.map_comp]
  apply weak_comp (S.weak_unit _)
  apply (S.detect _).mpr
  let L := (Functor.whiskeringRight Δ _ _).obj (evb)
  let s := (Functor.const Δ ⋙ L).mapCone (⟨A, c⟩ : Cone F)
  let q := L.mapCone (prefixCone U t F)
  refine milnor ((Tot).mapCone s) ((Tot).mapCone q)
    (totalLimit s (fun _ => hc)) (totalLimit q (fun a => prefixLimit U t F (evb) a))
    (fun n => epi_total _ (fun _ => he n))
    (fun n => epi_total _ (fun a => prefixEpi U F (evb) a (homOfLE (Nat.le_succ n))))
    (Functor.whiskerRight (augmentation U F) (L ⋙ Tot)) (fun n => quasiIso_prefix U F n (evb))
    _ ?_
  intro n
  have h := congrArg (L ⋙ Tot).map (comparison_fac U t c (op n))
  exact ((L ⋙ Tot).map_comp _ _).symm.trans (h.trans ((L ⋙ Tot).map_comp _ _))

private theorem full_invariant (Y : D) :
    V ≤ (wb).inverseImage (fullTotal U S Y) :=
  fun _ _ f hf => S.invariant _ (bar_weak U f hf Y)

private theorem partial_invariant : V ≤ (V).inverseImage (partialTotals U S) :=
  fun _ _ f hf i => S.invariant _ (bar_weak U f hf (U.obj i.unop))

end

attribute [local instance] uliftCategory

-- The extra terminal object indexes the full product over all strings.
private def charts : ℕ ⥤ ULift.{1} (WithTerminal ℕ) :=
  WithTerminal.incl ⋙ ULift.equivalence.functor

private instance chartsFull : charts.Full := by unfold charts; infer_instance
private instance chartsFaithful : charts.Faithful := by unfold charts; infer_instance

private def topChart : IsTerminal (ULift.up.{1} (WithTerminal.star : WithTerminal ℕ)) :=
  IsTerminal.ofUnique _ (h := fun X => inferInstanceAs (Unique (X.down ⟶ WithTerminal.star)))

/-- The countable tower comparison holds in the localized category of
parameterized diagrams, with weak equivalences evaluated at each parameter. -/
private theorem tower_family {K : Type*} [Category* K] {A : K ⥤ (Cb)} {F : ℕᵒᵖ ⥤ K ⥤ (Cb)}
    (c : (Functor.const ℕᵒᵖ).obj A ⟶ F)
    (hc : ∀ i, IsLimit ((((evaluation K (Cb)).obj i) ⋙ (evb)).mapCone
      (⟨A, c⟩ : Cone F)))
    (he : ∀ i n, Epi ((evb).map ((F.map (homOfLE (Nat.le_succ n)).op).app i))) :
    IsHomotopyLimitCone (diagramEquivalences (wb) K) c := by
  obtain ⟨S⟩ := relativeTotal_exists (k := k)
  exact resolve_family (wb) (fullTotal charts S _) (partialTotals charts S)
    (toFull charts S _) (restrictTotals charts topChart S) (toPartial charts S)
    (full_invariant charts S _) (partial_invariant charts S) (total_restrict charts topChart S)
    c (fun _ => partial_weak charts S _)
    (fun i => comparison_weak charts topChart S _ (hc i) (he i))

end RelativeTower

end

section

open CategoryTheory Limits Pretriangulated CochainComplex HomologicalComplex Hab Higher
attribute [local instance] HasDerivedCategory.standard

/-! ### Ordinary reduction of chain algebras

The integer-graded analogue of `TaylorComparison.Reduction` serves two purposes.
For a regular complex, reduction preserves quasi-isomorphisms by the homology
sequence. For the completion unit, reduction detects invertibility of the
scalar on its mapping cone. -/

namespace Ordinary
variable {R : Type} [CommRing R] {M N : ModuleCat.{0} R}

variable (r : R)

private def sub (M : ModuleCat.{0} R) : Submodule R M :=
  LinearMap.range (r • LinearMap.id : M →ₗ[R] M)

private def reduce : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (M ⧸ sub r M)
  map {A B} f := ModuleCat.ofHom ((sub r A).mapQ (sub r B) f.hom (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_smul f.hom r x).symm⟩))
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private instance ordinaryReduceAdditive : (reduce r).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private def q : 𝟭 (ModuleCat.{0} R) ⟶ reduce r where
  app M := ModuleCat.ofHom (sub r M).mkQ
  naturality _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private theorem q_zero (x : M) : (q r).app M x = 0 ↔ ∃ z : M, x = r • z :=
  (Submodule.Quotient.mk_eq_zero (sub r M)).trans (exists_congr fun _ => eq_comm)

private theorem q_surj (M : ModuleCat.{0} R) : Function.Surjective ((q r).app M) :=
  Submodule.Quotient.mk_surjective (sub r M)

variable {r} {f : M ⟶ N}

private theorem mod_iso (hf : Reduction r f) : IsIso ((reduce r).map f) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have h (x : M) : (reduce r).map f ((q r).app M x) = (q r).app N (f x) := rfl
  constructor
  · apply (injective_iff_map_eq_zero ((reduce r).map f).hom).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := q_surj r M x
    obtain ⟨y, hy⟩ := (q_zero r (f a)).mp hx
    exact (q_zero r a).mpr (hf.kernel a y hy)
  · intro x
    obtain ⟨y, rfl⟩ := q_surj r N x
    obtain ⟨a, z, hz⟩ := hf.lift y
    refine ⟨(q r).app M a, (sub_eq_zero.mp ?_).symm⟩
    rw [h, ← map_sub]
    exact (q_zero r _).mpr ⟨z, hz⟩

private def modSequence (r : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ) :=
  ShortComplex.mk (r • 𝟙 K)
    (show K ⟶ ((reduce r).mapHomologicalComplex _).obj K from
      ((q r).mapHomologicalComplex _).app K) (by
      ext1 n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (q_zero r (r • x)).mpr ⟨x, rfl⟩)

private theorem mod_exact (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ n, IsSMulRegular (K.X n) r) : (modSequence r K).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  refine ModuleCat.shortComplex_shortExact _ ?_ (hK n) (q_surj r (K.X n))
  intro x
  exact (q_zero r (M := K.X n) x).trans (exists_congr fun _ => eq_comm)

private theorem regular_iso {M N : ModuleCat.{0} R} (e : M ≅ N)
    (hn : IsSMulRegular N r) : IsSMulRegular M r :=
  fun x y hxy => e.toLinearEquiv.injective (hn (by
    dsimp only
    rw [← map_smul, ← map_smul, show r • x = r • y from hxy]))

private theorem regular_prod {M N : ModuleCat.{0} R}
    (hm : IsSMulRegular M r) (hn : IsSMulRegular N r) :
    IsSMulRegular (ModuleCat.of R (M × N)) r :=
  fun _ _ he => Prod.ext (hm (congrArg Prod.fst he)) (hn (congrArg Prod.snd he))

/-- If reduction is an isomorphism degreewise and the terms are regular,
multiplication by r is invertible on the derived cone. -/
private theorem cone {C D : CochainComplex (ModuleCat.{0} R) ℤ} {g : C ⟶ D}
    (hg : ∀ n, Reduction r (g.f n)) :
    IsIso (r • 𝟙 (DerivedCategory.Q.obj
      (CochainComplex.mappingCone g))) := by
  let f := g
  let K := CochainComplex.mappingCone f
  let G := (reduce r).mapHomologicalComplex (.up ℤ)
  have h : IsIso (G.map f) := by
    have hm (n : ℤ) : IsIso ((G.map f).f n) := mod_iso (hg n)
    exact Hom.isIso_of_components _
  have hz : IsZero (DerivedCategory.Q.obj (G.obj K)) :=
    (Triangle.isZero₃_of_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished (G.map f))
      (DerivedCategory.Q.map_isIso (G.map f))).of_iso
        (DerivedCategory.Q.mapIso (CochainComplex.mappingCone.mapHomologicalComplexIso f (reduce r)))
  have hK (n : ℤ) : IsSMulRegular (K.X n) r := regular_iso
    (homotopyCofiber.XIsoBiprod f n (n+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _)
    (regular_prod ((hg _).left)
      ((hg _).right))
  have hi : IsIso (DerivedCategory.Q.map (r • 𝟙 K)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished
      (mod_exact K hK))).mp hz
  rwa [Functor.map_smul, DerivedCategory.Q.map_id] at hi

section Quotient

local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "red(" t ")" => Functor.mapHomologicalComplex (reduce t) (ComplexShape.up ℤ)
local notation "Cx" => (CochainComplex (ModuleCat R) ℤ : Type 1)
local notation "Cb" => ChainAlgebra (CommRingCat.of R)

variable (t : R)

private theorem mod_quasiIso {K L : Cx} (f : K ⟶ L)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (hL : ∀ n, IsSMulRegular (L.X n) t)
    (hf : QuasiIso f) : QuasiIso (red(t).map f) := by
  let φ : modSequence t K ⟶ modSequence t L :=
    { τ₁ := f
      τ₂ := f
      τ₃ := red(t).map f
      comm₁₂ := by
        change f ≫ (t • 𝟙 L) = (t • 𝟙 K) ≫ f
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
      comm₂₃ := ((q t).mapHomologicalComplex _).naturality f }
  exact HomologySequence.quasiIso_τ₃ φ (mod_exact K hK) (mod_exact L hL) hf hf

-- Lift the external product in both variables after projecting its values.
private def mulQ {P : ModuleCat.{0} R} (b : M →ₗ[R] N →ₗ[R] P) :
    (reduce t).obj M →ₗ[R] (reduce t).obj N →ₗ[R] (reduce t).obj P := by
  refine (b.compr₂ ((q t).app P).hom).liftQ₂ (sub t M) (sub t N) ?_ ?_
  · rintro _ ⟨x, rfl⟩
    apply LinearMap.ext
    intro y
    apply (q_zero t (b (t • x) y)).mpr
    exact ⟨b x y, DFunLike.congr_fun (map_smul b t x) y⟩
  · rintro _ ⟨y, rfl⟩
    apply LinearMap.ext
    intro x
    exact (q_zero t (b x (t • y))).mpr ⟨b x y, map_smul (b x) t y⟩

variable (A : ChainAlgebra (CommRingCat.of R))

private def external
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : ExternalProduct (CommRingCat.of R) where
  level I := red(t).obj (A.level I)
  rename u := red(t).map (A.rename u)
  rename_id I := (congrArg red(t).map (A.rename_id I)).trans (red(t).map_id _)
  rename_comp u v := (congrArg red(t).map (A.rename_comp u v)).trans (red(t).map_comp _ _)
  positive u hI := mod_quasiIso t _ (ha _) (ha _) (A.positive u hI)
  unit := (q t).app ((A.level (FintypeCat.of (Fin 0))).X 0) A.unit
  mul I J p l := mulQ t (A.mul I J p l)

private theorem q_heq {I : FintypeCat.{0}} {p l : ℤ} (h : p = l)
    {x : (A.level I).X p} {y : (A.level I).X l} (e : HEq x y) :
    HEq ((q t).app ((A.level I).X p) x) ((q t).app ((A.level I).X l) y) := by
  subst l
  exact heq_of_eq (congrArg _ (eq_of_heq e))

private theorem degree_q (K : Cx) {p l : ℤ} (h : p = l) (x : K.X p) :
    ((red(t).obj K).XIsoOfEq h).hom ((q t).app (K.X p) x) =
      (q t).app (K.X l) ((K.XIsoOfEq h).hom x) := by subst l; rfl

private theorem laws
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : (external t A ha).Laws where
  unit_closed := (congrArg ((q t).app ((A.level (FintypeCat.of (Fin 0))).X 1)) A.laws.unit_closed).trans (map_zero _)
  natural {I J K L} u v p l x y := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    exact congrArg ((q t).app ((A.level sumI(K,L)).X (p+l))) (A.laws.natural u v p l x y)
  left_unit I p x := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    exact q_heq t A (zero_add p) (A.laws.left_unit I p x)
  right_unit I p x := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    exact q_heq t A (add_zero p) (A.laws.right_unit I p x)
  assoc I J K p l r x y z := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    obtain ⟨z, rfl⟩ := q_surj t ((A.level K).X r) z
    exact q_heq t A (add_assoc p l r) (A.laws.assoc I J K p l r x y z)
  comm I J p l x y := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    have e := q_heq t A (add_comm p l) (A.laws.comm I J p l x y)
    rw [map_zsmul] at e
    exact e
  leibniz I J p l x y := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    have e := congrArg ((q t).app ((A.level sumI(I,J)).X (p+l+1))) (A.laws.leibniz I J p l x y)
    rw [map_add, map_zsmul, ← degree_q, ← degree_q] at e
    exact e

private def algebra
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : (Cb) := ⟨external t A ha, laws t A ha⟩

private def project
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : A ⟶ algebra t A ha where
  app I := ((q t).mapHomologicalComplex _).app (A.level I)
  natural u := ((q t).mapHomologicalComplex _).naturality (A.rename u)
  unit := rfl
  mul _ _ _ _ _ _ := rfl

private theorem project_epi
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : Epi (project t A ha) where
  left_cancellation _ _ e := by
    apply ChainAlgebra.Hom.ext
    funext I
    have : Epi ((project t A ha).app I) := HomologicalComplex.epi_of_epi_f _ fun n =>
      (ModuleCat.epi_iff_surjective _).mpr (q_surj t ((A.level I).X n))
    exact (cancel_epi ((project t A ha).app I)).mp (congrArg (fun f => f.app I) e)

private def factor {s : R} (h : s ∣ t) : reduce t ⟶ reduce s where
  app M := ModuleCat.ofHom (Submodule.factor (show sub t M ≤ sub s M by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := h
    exact ⟨z • x, (mul_smul s z x).symm.trans (congrArg (· • x) hz.symm)⟩))
  naturality M N f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := q_surj t M x
    rfl

variable {t A} {s : R} {D : ChainAlgebra (CommRingCat.of R)}

-- The same descent handles a map of algebras and a change of precision.
private def descend
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) (h : s ∣ t) (f : A ⟶ D)
    (hb : ∀ I n, IsSMulRegular ((D.level I).X n) s) :
    algebra t A ha ⟶ algebra s D hb where
  app I := red(t).map (f.app I) ≫ ((factor t h).mapHomologicalComplex _).app (D.level I)
  natural {I J} u := by
    let v := (factor t h).mapHomologicalComplex (.up ℤ)
    change red(t).map (A.rename u) ≫ red(t).map (f.app J) ≫ v.app _ =
      (red(t).map (f.app I) ≫ v.app _) ≫ red(s).map (D.rename u)
    rw [← Category.assoc, ← Functor.map_comp, f.natural, Functor.map_comp,
      Category.assoc, Category.assoc, v.naturality]
  unit := congrArg ((q s).app ((D.level (FintypeCat.of (Fin 0))).X 0)) f.unit
  mul I J p l x y := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    exact congrArg ((q s).app ((D.level sumI(I,J)).X (p+l))) (f.mul I J p l x y)

private theorem project_descend
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) (h : s ∣ t) (f : A ⟶ D)
    (hb : ∀ I n, IsSMulRegular ((D.level I).X n) s) :
    project t A ha ≫ descend ha h f hb = f ≫ project s D hb := by
  apply ChainAlgebra.Hom.ext
  funext I
  apply HomologicalComplex.hom_ext
  intro n
  exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

variable {J : Type*} [Category* J] (G : J ⥤ ChainAlgebra (CommRingCat.of R))
  (a : ℕ → R)

private def stage
    (hg : ∀ j r I n, IsSMulRegular (((G.obj j).level I).X n) (a r)) (r : ℕ) : J ⥤ (Cb) where
  obj j := algebra (a r) (G.obj j) (hg j r)
  map {i j} f := descend (hg i r) (dvd_refl (a r)) (G.map f) (hg j r)
  map_id j := by
    have := project_epi (a r) (G.obj j) (hg j r)
    apply (cancel_epi (project (a r) (G.obj j) (hg j r))).mp
    rw [project_descend, G.map_id, Category.id_comp, Category.comp_id]
  map_comp {i j k} f g := by
    have := project_epi (a r) (G.obj i) (hg i r)
    apply (cancel_epi (project (a r) (G.obj i) (hg i r))).mp
    rw [← Category.assoc, project_descend, project_descend, G.map_comp,
      Category.assoc, Category.assoc, project_descend]

private def tower
    (hd : ∀ {n m}, n ≤ m → a n ∣ a m)
    (hg : ∀ j r I n, IsSMulRegular (((G.obj j).level I).X n) (a r)) : ℕᵒᵖ ⥤ J ⥤ (Cb) where
  obj r := stage G a hg r.unop
  map {r s} u := {
    app j := descend (hg j r.unop) (hd (leOfHom u.unop)) (𝟙 _) (hg j s.unop)
    naturality i j f := by
      have := project_epi _ _ (hg i r.unop)
      apply (cancel_epi (project _ _ (hg i r.unop))).mp
      dsimp only [stage]
      rw [← Category.assoc, ← Category.assoc, project_descend, project_descend, Category.assoc,
        Category.assoc, project_descend, project_descend, Category.id_comp, Category.id_comp] }
  map_id r := by
    refine NatTrans.ext (funext fun j => ?_)
    have := project_epi _ _ (hg j r.unop)
    apply (cancel_epi (project _ _ (hg j r.unop))).mp
    dsimp only [NatTrans.id_app, stage]
    rw [project_descend, Category.id_comp, Category.comp_id]
  map_comp {r s w} u v := by
    refine NatTrans.ext (funext fun j => ?_)
    have := project_epi _ _ (hg j r.unop)
    apply (cancel_epi (project _ _ (hg j r.unop))).mp
    dsimp only [NatTrans.comp_app, stage]
    rw [← Category.assoc, project_descend, project_descend, Category.id_comp, Category.id_comp,
      project_descend, Category.id_comp]

private def projection
    (hd : ∀ {n m}, n ≤ m → a n ∣ a m)
    (hg : ∀ j r I n, IsSMulRegular (((G.obj j).level I).X n) (a r)) : (Functor.const ℕᵒᵖ).obj G ⟶ tower G a hd hg where
  app r := {
    app j := project _ _ (hg j r.unop)
    naturality i j f := (project_descend (hg i r.unop) (dvd_refl _) (G.map f) (hg j r.unop)).symm }
  naturality r s u := by
    refine NatTrans.ext (funext fun j => ?_)
    exact (project_descend (hg j r.unop) (hd (leOfHom u.unop)) (𝟙 _) (hg j s.unop)).symm

private theorem projection_quotient
    (hd : ∀ {n m}, n ≤ m → a n ∣ a m)
    (hg : ∀ j r I n, IsSMulRegular (((G.obj j).level I).X n) (a r))
    (r : ℕ) (j : J) (I : FintypeCat.{0}) (n : ℤ) :
    let p := ((((projection G a hd hg).app ⟨r⟩).app j).app I).f n
    Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, a r • y = x :=
  ⟨q_surj (a r) (((G.obj j).level I).X n), fun x =>
    (q_zero (a r) x).trans (exists_congr fun _ => eq_comm)⟩

end Quotient
end Ordinary

/-! ### Compatible families

The limit has pointwise operations. The Milnor comparison for the level
complexes proves positivity for each injection with nonempty source.
We assemble the cones over all parameters by the universal property. -/

namespace Compatible
open Opposite
variable {k : Type} [CommRing k] (T : ℕᵒᵖ ⥤ ChainAlgebra (CommRingCat.of k))
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "lev(" I ")" => ChainAlgebra.levelFunctor (CommRingCat.of k) I
local notation "Cx" => (CochainComplex (ModuleCat k) ℤ : Type 1)

private def tuples (I : FintypeCat.{0}) (n : ℤ) :
    Submodule k (∀ r, ((T.obj r).level I).X n) where
  carrier := { x | ∀ ⦃r s⦄ (f : r ⟶ s), ((T.map f).app I).f n (x r) = x s }
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy _ _ f := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx f) (hy f))
  smul_mem' c _ hx _ _ f := (map_smul _ _ _).trans (congrArg (c • ·) (hx f))

private def level (I : FintypeCat.{0}) : Cx where
  X n := ModuleCat.of k (tuples T I n)
  d p q := ModuleCat.ofHom (((LinearMap.piMap fun r => (((T.obj r).level I).d p q).hom).comp
    (tuples T I p).subtype).codRestrict (tuples T I q) (by
      intro x r s f
      exact (ConcreteCategory.congr_hom (((T.map f).app I).comm p q).symm (x.val r)).trans
        (congrArg (((T.obj s).level I).d p q) (x.property f))))
  shape p q h := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun r =>
    ConcreteCategory.congr_hom (((T.obj r).level I).shape p q h) (x.val r)))
  d_comp_d' p q l _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun r =>
    ConcreteCategory.congr_hom (((T.obj r).level I).d_comp_d p q l) (x.val r)))

private def cone (I : FintypeCat.{0}) : Cone (T ⋙ lev(I)) where
  pt := level T I
  π := {
    app r := {
      f n := ModuleCat.ofHom ((LinearMap.proj r).comp (tuples T I n).subtype)
      comm' _ _ _ := rfl }
    naturality _ _ f := HomologicalComplex.hom_ext _ _ fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun x => (x.property f).symm) }

private def isLimit (I : FintypeCat.{0}) : IsLimit (cone T I) :=
  HomologicalComplex.isLimitOfEval _ _ fun n =>
    isLimitOfReflects (forget (ModuleCat k)) (Classical.choice (by
      apply (Types.isLimit_iff _).mpr
      intro x hx
      exact ⟨⟨x, fun _ _ f => hx f⟩, fun _ => rfl, fun y hy => Subtype.ext (funext hy)⟩))

private def rename {I J : FintypeCat.{0}} (u : I ↪ J) : level T I ⟶ level T J where
  f n := ModuleCat.ofHom (((LinearMap.piMap fun r => (((T.obj r).rename u).f n).hom).comp
    (tuples T I n).subtype).codRestrict (tuples T J n) (by
      intro x r s f
      exact (ConcreteCategory.congr_hom (congrArg (fun g => g.f n) ((T.map f).natural u))
        (x.val r)).trans (congrArg (((T.obj s).rename u).f n) (x.property f))))
  comm' p q _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun r =>
    ConcreteCategory.congr_hom (((T.obj r).rename u).comm p q) (x.val r)))

private theorem positive
    (he : ∀ I n, Epi ((T.map (homOfLE (Nat.le_succ n)).op).app I))
    {I J : FintypeCat.{0}} (u : I ↪ J) (hI : Nonempty I) :
    QuasiIso (rename T u) := by
  let f : T ⋙ lev(I) ⟶ T ⋙ lev(J) :=
    { app r := (T.obj r).rename u
      naturality _ _ g := ((T.map g).natural u).symm }
  exact IAlgebra.Precision.milnor (cone T I) (cone T J) (isLimit T I) (isLimit T J)
    (he I) (he J) f (fun n => (T.obj (op n)).positive u hI) (rename T u) (fun _ => rfl)

private def external
    (he : ∀ I n, Epi ((T.map (homOfLE (Nat.le_succ n)).op).app I)) : ExternalProduct (CommRingCat.of k) where
  level := level T
  rename u := rename T u
  rename_id I := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun r =>
      ConcreteCategory.congr_hom (congrArg (fun g => g.f n) ((T.obj r).rename_id I)) (x.val r)))
  rename_comp u v := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun r =>
      ConcreteCategory.congr_hom (congrArg (fun g => g.f n) ((T.obj r).rename_comp u v)) (x.val r)))
  positive u hI := positive T he u hI
  unit := ⟨fun r => (T.obj r).unit, fun _ _ f => (T.map f).unit⟩
  mul I J p q := LinearMap.mk₂ k
    (fun x y => ⟨fun r => (T.obj r).mul I J p q (x.val r) (y.val r), by
      intro r s f
      exact ((T.map f).mul I J p q (x.val r) (y.val r)).trans
        (congrArg₂ (fun a b => (T.obj s).mul I J p q a b) (x.property f) (y.property f))⟩)
    (fun x y z => Subtype.ext (funext fun r => DFunLike.congr_fun
      (map_add ((T.obj r).mul I J p q) (x.val r) (y.val r)) (z.val r)))
    (fun c x y => Subtype.ext (funext fun r => DFunLike.congr_fun
      (map_smul ((T.obj r).mul I J p q) c (x.val r)) (y.val r)))
    (fun x y z => Subtype.ext (funext fun r =>
      map_add ((T.obj r).mul I J p q (x.val r)) (y.val r) (z.val r)))
    (fun c x y => Subtype.ext (funext fun r =>
      map_smul ((T.obj r).mul I J p q (x.val r)) c (y.val r)))

private theorem heq_level (I : FintypeCat.{0}) {p q : ℤ} (e : p = q)
    {x : (level T I).X p} {y : (level T I).X q}
    (h : ∀ i, HEq (x.val i) (y.val i)) : HEq x y := by
  subst q
  exact heq_of_eq (Subtype.ext (funext fun i => eq_of_heq (h i)))

private theorem degree_level (I : FintypeCat.{0}) {p q : ℤ} (e : p = q)
    (x : (level T I).X p) (i : ℕᵒᵖ) :
    (((level T I).XIsoOfEq e).hom x).val i =
      (((T.obj i).level I).XIsoOfEq e).hom (x.val i) := by subst q; rfl

private theorem laws
    (he : ∀ I n, Epi ((T.map (homOfLE (Nat.le_succ n)).op).app I)) : (external T he).Laws where
  unit_closed := Subtype.ext (funext fun i => (T.obj i).laws.unit_closed)
  natural {I J K L} u v p q x y := Subtype.ext (funext fun i =>
    (T.obj i).laws.natural (I := I) (J := J) (K := K) (L := L) u v p q (x.val i) (y.val i))
  left_unit I p x := heq_level T I (zero_add p)
    (fun i => (T.obj i).laws.left_unit I p (x.val i))
  right_unit I p x := heq_level T I (add_zero p)
    (fun i => (T.obj i).laws.right_unit I p (x.val i))
  assoc I J K p q r x y z := heq_level T sumI(I,sumI(J,K)) (add_assoc p q r)
    (fun i => (T.obj i).laws.assoc I J K p q r (x.val i) (y.val i) (z.val i))
  comm I J p q x y := heq_level T sumI(J,I) (add_comm p q)
    (fun i => (T.obj i).laws.comm I J p q (x.val i) (y.val i))
  leibniz I J p q x y := by
    refine Subtype.ext (funext fun i => ?_)
    exact ((T.obj i).laws.leibniz I J p q (x.val i) (y.val i)).trans
      (congrArg₂ (· + ·)
        (degree_level T sumI(I,J) (show p+1+q = p+q+1 by omega)
          ((external T he).mul I J (p+1) q (((external T he).level I).d p (p+1) x) y) i).symm
        (congrArg ((if Even p then (1:ℤ) else -1) • ·)
          (degree_level T sumI(I,J) (show p+(q+1) = p+q+1 by omega)
            ((external T he).mul I J p (q+1) x (((external T he).level J).d q (q+1) y)) i).symm))

private def algebraCone
    (he : ∀ I n, Epi ((T.map (homOfLE (Nat.le_succ n)).op).app I)) : Cone T where
  pt := ⟨external T he, laws T he⟩
  π := {
    app r := {
      app I := (cone T I).π.app r
      natural _ := rfl
      unit := rfl
      mul _ _ _ _ _ _ := rfl }
    naturality _ _ f := ChainAlgebra.Hom.ext (funext fun I => (cone T I).π.naturality f) }

private def liftTerm (s : Cone T) (I : FintypeCat.{0}) (n : ℤ) :
    (s.pt.level I).X n →ₗ[k] (level T I).X n where
  toFun x := ⟨fun i => ((s.π.app i).app I).f n x, fun _ _ f =>
    ConcreteCategory.congr_hom (congrArg (fun g => (g.app I).f n) (s.w f)) x⟩
  map_add' x y := Subtype.ext (funext fun i => map_add (((s.π.app i).app I).f n).hom x y)
  map_smul' c x := Subtype.ext (funext fun i => map_smul (((s.π.app i).app I).f n).hom c x)

private def lift
    (he : ∀ I n, Epi ((T.map (homOfLE (Nat.le_succ n)).op).app I))
    (s : Cone T) : s.pt ⟶ (algebraCone T he).pt where
  app I := {
    f n := ModuleCat.ofHom (liftTerm T s I n)
    comm' p q _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun i =>
      ConcreteCategory.congr_hom (((s.π.app i).app I).comm p q) x)) }
  natural u := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun i =>
      ConcreteCategory.congr_hom (congrArg (fun g => g.f n) ((s.π.app i).natural u)) x))
  unit := Subtype.ext (funext fun i => (s.π.app i).unit)
  mul I J p q x y := Subtype.ext (funext fun i => (s.π.app i).mul I J p q x y)

private def limitCone
    (he : ∀ I n, Epi ((T.map (homOfLE (Nat.le_succ n)).op).app I)) : LimitCone T where
  cone := algebraCone T he
  isLimit := {
    lift := lift T he
    fac _ _ := ChainAlgebra.Hom.ext (funext fun _ => rfl)
    uniq _ _ hm := ChainAlgebra.Hom.ext (funext fun I => HomologicalComplex.hom_ext _ _ fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun i =>
        ConcreteCategory.congr_hom (congrArg (fun g => (g.app I).f n) (hm i)) x))) }

private theorem transition_epi {J : Type*} [Category* J] {G : J ⥤ ChainAlgebra (CommRingCat.of k)}
    {D : ℕᵒᵖ ⥤ J ⥤ ChainAlgebra (CommRingCat.of k)}
    (q : (Functor.const ℕᵒᵖ).obj G ⟶ D)
    (hq : ∀ r j I n, Function.Surjective ((((q.app r).app j).app I).f n))
    (j : J) (I : FintypeCat.{0}) (n : ℕ) :
    Epi (((D.flip.obj j).map (homOfLE (Nat.le_succ n)).op).app I) := by
  let f := (homOfLE (Nat.le_succ n)).op
  have : Epi (((q.app (op n)).app j).app I) := HomologicalComplex.epi_of_epi_f _
    fun m => (ModuleCat.epi_iff_surjective _).mpr (hq _ j I m)
  have e : q.app (op (n+1)) ≫ D.map f = q.app (op n) :=
    (q.naturality f).symm.trans (Category.id_comp _)
  exact epi_of_epi_fac (congrArg (fun g => g.app I) (congr_app e j) :
    ((q.app (op (n+1))).app j).app I ≫ ((D.map f).app j).app I = ((q.app (op n)).app j).app I)

private theorem family {J : Type*} [Category* J] {G : J ⥤ ChainAlgebra (CommRingCat.of k)}
    {D : ℕᵒᵖ ⥤ J ⥤ ChainAlgebra (CommRingCat.of k)}
    (q : (Functor.const ℕᵒᵖ).obj G ⟶ D)
    (hq : ∀ r j I n, Function.Surjective ((((q.app r).app j).app I).f n)) :
    ∃ (s : Cone D) (u : G ⟶ s.pt), (Functor.const ℕᵒᵖ).map u ≫ s.π = q ∧
      ∀ j, Nonempty (IsLimit ((((evaluation J _).obj j) ⋙
        ChainAlgebra.evaluation (CommRingCat.of k)).mapCone s)) := by
  let c := fun j => limitCone (D.flip.obj j) (transition_epi q hq j)
  let hc := combinedIsLimit D c
  refine ⟨combineCones D c, hc.lift ⟨G, q⟩, NatTrans.ext (funext fun i => hc.fac _ i), ?_⟩
  exact fun j => ⟨isLimit (D.flip.obj j) oneI⟩

end Compatible

/-! ### Reduction of a completed module

Suppose that for every r and i there is a j at which the modulus is divisible
by aᵣ aᵢ. To divide a compatible family with zero r-coordinate by aᵣ, lift its
j-coordinate to the original module and divide there. Regularity makes the
result independent of the lift modulo aᵢ. -/

section Division
open Opposite

variable {k : Type} [CommRing k] {T : ℕᵒᵖ ⥤ ModuleCat.{0} k} {M : ModuleCat.{0} k}
  (s : Cone T) (u : M ⟶ s.pt) (a : ℕ → k)
local notation "π₀(" n ")" => s.π.app (op n)

private theorem coord_eq {i j : ℕ} (h : i ≤ j) {x y : s.pt} (e : π₀(j) x = π₀(j) y) :
    π₀(i) x = π₀(i) y := by
  rw [← s.w (homOfLE h).op]
  exact congrArg (T.map (homOfLE h).op) e

private theorem divide_eq (r : ℕ) (hr : IsSMulRegular M (a r))
    (hk : ∀ n (x : M), π₀(n) (u x) = 0 ↔ ∃ z, a n • z = x)
    {i j : ℕ} (hd : a r * a i ∣ a j) {x y : M}
    (e : π₀(j) (u (a r • x)) = π₀(j) (u (a r • y))) :
    π₀(i) (u x) = π₀(i) (u y) := by
  obtain ⟨z, hz⟩ := (hk j (a r • x - a r • y)).mp (by rw [map_sub, map_sub, e, sub_self])
  obtain ⟨b, hb⟩ := hd
  rw [hb, mul_smul, mul_smul, ← smul_sub] at hz
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub]
  exact (hk i _).mpr ⟨b • z, hr hz⟩

private theorem coord_ext (hs : IsLimit s) (x y : s.pt) (h : ∀ n, π₀(n) x = π₀(n) y) :
    x = y := by
  have ht := (Types.isLimit_iff _).mp ⟨isLimitOfPreserves (forget (ModuleCat k)) hs⟩
  obtain ⟨_, _, uniq⟩ := ht (fun n => s.π.app n y)
    (fun f => ConcreteCategory.congr_hom (s.w f) y)
  exact (uniq x (fun n => h n.unop)).trans (uniq y (fun _ => rfl)).symm

private theorem divide_in_limit (hs : IsLimit s)
    (hg : ∀ r i, ∃ j, i ≤ j ∧ r ≤ j ∧ a r * a i ∣ a j)
    (hp : ∀ n, Function.Surjective (u ≫ π₀(n)) ∧
      ∀ x, π₀(n) (u x) = 0 ↔ ∃ z, a n • z = x)
    (r : ℕ) (hr : IsSMulRegular M (a r))
    (w : s.pt) (hw : π₀(r) w = 0) : ∃ v, w = a r • v := by
  have ht := (Types.isLimit_iff _).mp ⟨isLimitOfPreserves (forget (ModuleCat k)) hs⟩
  choose N hN hR hd using hg r
  have lift (n : ℕ) (hn : r ≤ n) : ∃ z, π₀(n) (u (a r • z)) = π₀(n) w := by
    obtain ⟨v, hv⟩ := (hp n).1 (π₀(n) w)
    obtain ⟨z, hz⟩ := (hp r).2 v |>.mp ((coord_eq s hn (x := u v) (y := w) hv).trans hw)
    exact ⟨z, hz.symm ▸ hv⟩
  choose z hz using fun i => lift (N i) (hR i)
  have compat {i j : ℕ} (h : i ≤ j) : π₀(i) (u (z j)) = π₀(i) (u (z i)) := by
    obtain ⟨b, hb⟩ := lift (max (N i) (N j)) ((hR i).trans (le_max_left _ _))
    have aux (l : ℕ) (hl : N l ≤ max (N i) (N j)) :
        π₀(l) (u b) = π₀(l) (u (z l)) :=
      divide_eq s u a r hr (fun n => (hp n).2) (hd l) ((coord_eq s hl hb).trans (hz l).symm)
    exact (coord_eq s h (aux j (le_max_right _ _))).symm.trans (aux i (le_max_left _ _))
  obtain ⟨v, hv, _⟩ := ht (fun i => s.π.app i (u (z i.unop))) (by
    intro i j f
    exact (ConcreteCategory.congr_hom (s.w f) _).trans (compat (leOfHom f.unop)))
  refine ⟨v, coord_ext s hs w _ fun i => ?_⟩
  have ev : π₀(i) v = π₀(i) (u (z i)) := hv (op i)
  rw [map_smul, ev, ← map_smul, ← map_smul]
  exact (coord_eq s (hN i) (hz i)).symm

private theorem completion_reduction (hs : IsLimit s)
    (hg : ∀ r i, ∃ j, i ≤ j ∧ r ≤ j ∧ a r * a i ∣ a j)
    (hp : ∀ n, Function.Surjective (u ≫ π₀(n)) ∧
      ∀ x, π₀(n) (u x) = 0 ↔ ∃ z, a n • z = x)
    (r : ℕ) (hr : IsSMulRegular M (a r)) : Reduction (a r) u := by
  choose N hN _hR hd using hg r
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro x y e
    apply coord_ext s hs
    intro i
    obtain ⟨v, hv⟩ := (hp (N i)).1 (π₀(N i) x)
    obtain ⟨w, hw⟩ := (hp (N i)).1 (π₀(N i) y)
    have eq : π₀(N i) (u v) = π₀(N i) x := hv
    have eq' : π₀(N i) (u w) = π₀(N i) y := hw
    rw [← coord_eq s (hN i) eq, ← coord_eq s (hN i) eq']
    apply divide_eq s u a r hr (fun n => (hp n).2) (hd i)
    rw [map_smul, map_smul, map_smul, map_smul, eq, eq', ← map_smul, ← map_smul]
    exact congrArg (π₀(N i)) e
  · intro y
    obtain ⟨x, hx⟩ := (hp r).1 (π₀(r) y)
    let w := y - u x
    have hw : π₀(r) w = 0 := by
      dsimp only [w]
      rw [map_sub]
      exact sub_eq_zero.mpr hx.symm
    obtain ⟨v, hv⟩ := divide_in_limit s u a hs hg hp r hr w hw
    exact ⟨x, v, hv⟩
  · intro x y e
    obtain ⟨v, hv⟩ := (hp r).1 (π₀(r) y)
    suffices h : π₀(r) (u x) = 0 from ((hp r).2 x |>.mp h).imp (fun _ => Eq.symm)
    have ev : π₀(r) (u v) = π₀(r) y := hv
    rw [e, map_smul, ← ev, ← map_smul, ← map_smul]
    exact ((hp r).2 _).mpr ⟨v, rfl⟩

end Division

end

end Masullo.ADII.Scholze.HabiroRelativeComplex
end

public section
noncomputable section

namespace Masullo.ADII.Scholze.HabiroRelativeComplex

open CategoryTheory Limits Pretriangulated AlgebraicGeometry CochainComplex HomologicalComplex
open Hab Higher RelativeNerve RelativeTotal RelativeSheafBridge RelativeSheafLimit
open scoped Simplicial TensorProduct

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  RelativeTotal.cyclotomic_additive

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)

local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "B" => Masullo.System.limit (baseSystem d)
local notation "S" => Polynomial ℤ
local notation "H" => algebraMap S Habiro h
local notation "Q" => DerivedCategory.Q
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upZ" => ComplexShape.up ℤ
local notation "upN" => ComplexShape.up ℕ

section Algebras

local notation "CA" => ChainAlgebra (CommRingCat.of B)
local notation "U" => ModuleCat.restrictScalars (habiroBase d)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of B)
local notation "W" => IAlgebra.diagramEquivalences (RelativeAlgebra.weakEquivalences B) Sm

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. Use the common polynomial
block of (I.3.5.4.1) for the structural map on the existing filtered nerve. -/
@[expose] def overBase : Sm ⥤ SimplexCategory ⥤ CommAlgCat.{0} B :=
  overDiagram (nerveFunctor F) (nerveBase F) (fun E {_ _} g => simplex_nerveBase F E g)
    (fun {_ _} f => nerveMap_nerveBase F f)

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. Weighted multiplicative
totalization, still before the reductions in (I.3.5.4.2).
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized. -/
@[expose] def algebraTotal : Sm ⥤ CA := overBase F ⋙ RelativeAlgebra.functor B

local notation "Y(" E ")" => Functor.obj (RelativeAlgebra.modules B) (Functor.obj (overBase F) E)
local notation "X(" E ")" => Functor.obj (modules F) E

private theorem hrc347_mem (E : Sm) (n : ℕ) (x : (nerve F E).obj ⦋n⦌) :
    (show Y(E).obj ⦋n⦌ from x) ∈ term Y(E) n ↔ (show X(E).obj ⦋n⦌ from x) ∈ term X(E) n := by
  cases n with
  | zero => exact iff_of_true Submodule.mem_top Submodule.mem_top
  | succ n => rw [mem_term, mem_term]; rfl

private def hrc347_kernel (E : Sm) (n : ℕ) :
    (U).obj ((normalized Y(E)).X n) ≃ₗ[Habiro] term X(E) n where
  toFun x := ⟨x.val, (hrc347_mem F E n _).mp x.property⟩
  invFun x := ⟨x.val, (hrc347_mem F E n _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    apply Subtype.ext
    change nerveBase F E ⦋n⦌ (habiroBase d c) * _ =
      c • (show (nerve F E).obj ⦋n⦌ from x.val)
    rw [nerveBase_habiro, Algebra.smul_def]

private def hrc347_restrict (E : Sm) :
    ((U).mapHomologicalComplex upN).obj (normalized Y(E)) ≅ normalized X(E) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (hrc347_kernel F E n).toModuleIso) (by
    intro n m hnm
    obtain rfl : n + 1 = m := hnm
    rw [Functor.mapHomologicalComplex_obj_d, normalized_d, normalized_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (step X(E) n (hrc347_kernel F E n x)).val = (step Y(E) n x).val
    exact (step_val X(E) n (hrc347_kernel F E n x)).trans (step_val Y(E) n x).symm)

/-- Forgetting the completed polynomial scalars leaves the same joint kernels. -/
def normalizedRestriction :
    (overBase F ⋙ RelativeAlgebra.cochains B) ⋙ (U).mapHomologicalComplex upN ≅ cochains F :=
  NatIso.ofComponents (hrc347_restrict F) (by
    intro E E' f
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (normalization_map_val ((RelativeAlgebra.modules B).map ((overBase F).map f)) n x).trans
      (normalization_map_val ((modules F).map f) n (hrc347_kernel F E n x)).symm)

/-- The scalar restriction comparison is the identity on values in the filtered nerve. -/
theorem normalizedRestriction_apply (E : Sm) (n : ℕ) (x : term Y(E) n) :
    (((normalizedRestriction F).hom.app E).f n x).val = x.val := by rfl

/-- The singleton of the algebra total maps to the very normalized cochains
used in (I.3.5.4.2), by the weighted comparison followed by scalar restriction.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized. -/
@[expose] def toTotal : algebraTotal F ⋙ (Ev) ⋙ (U).mapHomologicalComplex upZ ⟶ complex F :=
  let N := overBase F ⋙ RelativeAlgebra.cochains B
  let e : (N ⋙ (emb).extendFunctor _) ⋙ (U).mapHomologicalComplex upZ ≅
      (N ⋙ (U).mapHomologicalComplex upN) ⋙ (emb).extendFunctor _ :=
    NatIso.ofComponents (fun E => (mapHomologicalComplexExtendIso (U) (N.obj E) (emb)).symm)
      (fun f => mapHomologicalComplexExtendIso_inv_naturality (U) _ (N.map f) (emb))
  Functor.whiskerRight (Functor.whiskerLeft (overBase F) (RelativeAlgebra.κ B))
    ((U).mapHomologicalComplex upZ) ≫ e.hom ≫
    Functor.whiskerRight (normalizedRestriction F).hom ((emb).extendFunctor _)

/-- The comparison uses all presentation maps.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized. -/
theorem toTotal_quasiIso (E : Sm) : QuasiIso ((toTotal F).app E) := by
  have := RelativeAlgebra.quasiIso_κ_app B ((overBase F).obj E)
  let N := overBase F ⋙ RelativeAlgebra.cochains B
  change QuasiIso (((U).mapHomologicalComplex upZ).map
      ((RelativeAlgebra.κ B).app ((overBase F).obj E)) ≫
    (mapHomologicalComplexExtendIso (U) (N.obj E) (emb)).inv ≫
    ((emb).extendFunctor _).map ((normalizedRestriction F).hom.app E))
  infer_instance

local notation "L" => (Ev) ⋙ Functor.mapHomologicalComplex (U) upZ ⋙ Q

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. A presentation of the algebra
completion of (I.3.5.4.2). Resolve the weighted total once, then divide by
each aᵣ. Regularity and exactness on each finite-set level make these derived
quotients. The quotient maps determine every transition. The identification
with the printed complex must carry the algebra unit to the completion unit.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized. -/
structure AlgebraCompletion where
  resolution : Sm ⥤ CA
  comparison : resolution ⟶ algebraTotal F
  weak : (W) comparison
  tower : ℕᵒᵖ ⥤ Sm ⥤ CA
  reduce : (Functor.const ℕᵒᵖ).obj resolution ⟶ tower
  quotient (r : ℕ) (E : Sm) (I : FintypeCat.{0}) (n : ℤ) :
    let t := habiroBase d (algebraMap S Habiro (Hab.a r))
    let p := (((reduce.app ⟨r⟩).app E).app I).f n
    IsSMulRegular (((resolution.obj E).level I).X n) t ∧
      Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, t • y = x
  algebra : Sm ⥤ CA
  unit : resolution ⟶ algebra
  cone : (Functor.const ℕᵒᵖ).obj algebra ⟶ tower
  projects : (Functor.const ℕᵒᵖ).map unit ≫ cone = reduce
  identifies : algebra ⋙ (L) ≅ crystalline F
  unit_eq : Functor.whiskerRight unit (L) ≫ identifies.hom =
    Functor.whiskerRight comparison (L) ≫ Functor.whiskerRight (toTotal F) Q ≫ cyclotomicUnit F

section Completion

-- The weighted total is already regular at every finite-set level, including
-- the empty set. It therefore serves as its own resolution in AlgebraCompletion.
local notation "α₀(" n ")" => algebraMap S Habiro (Hab.a n)
local notation "t₀(" n ")" => habiroBase d α₀(n)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "CH" => CochainComplex (ModuleCat Habiro : Type 1) ℤ

section Regular

private theorem stage_a_regular {E : Sm} (V : generators F E) (j : SimplexCategory) (r : ℕ) :
    IsSMulRegular ((stage F V).obj j) α₀(r) := by
  let P : S → Prop := fun x => IsSMulRegular ((stage F V).obj j) (algebraMap S Habiro x)
  have mul (x y : S) (hx : P x) (hy : P y) : P (x * y) := by
    dsimp only [P]
    rw [map_mul]
    exact IsSMulRegular.mul hx hy
  have one : P 1 := by
    dsimp only [P]
    rw [map_one]
    exact IsSMulRegular.one _
  rw [Hab.a_eq, d_eq_prod, map_mul, map_pow, map_neg]
  refine IsSMulRegular.mul (IsSMulRegular.pow r ?_) (Finset.prod_induction (fun i : ℕ => qInt (i+1)) P mul one ?_)
  · intro x y he
    apply RelativeNerve.stage_regular F V j
    exact neg_inj.mp ((neg_smul H x).symm.trans (he.trans (neg_smul H y)))
  intro i _
  cases i with
  | zero => exact (congrArg P qInt_one).mpr one
  | succ i => exact habiroEnvelope_regular (toric F V j) (m := i + 1 + 1) (c := qInt (i+1+1)) (by omega) (Or.inr rfl)

private theorem nerve_a_regular (E : Sm) (j : SimplexCategory) (r : ℕ) :
    IsSMulRegular ((nerve F E).obj j) α₀(r) := by
  intro x y he
  obtain ⟨V, x, rfl⟩ := exists_representative F j x
  obtain ⟨V', y, rfl⟩ := exists_representative F j y
  have hxy : (RelativeNerve.inclusion F V).app j (α₀(r) • x) =
      (RelativeNerve.inclusion F V').app j (α₀(r) • y) := by
    exact (map_smul ((RelativeNerve.inclusion F V).app j).hom α₀(r) x).trans
      (he.trans (map_smul ((RelativeNerve.inclusion F V').app j).hom α₀(r) y).symm)
  obtain ⟨Z, u, v, hz⟩ := (inclusion_eq_iff F V V' j _ _).mp hxy
  refine (inclusion_eq_iff F V V' j x y).mpr ⟨Z, u, v, stage_a_regular F Z j r ?_⟩
  exact (map_smul (((stages F E).map u).app j).hom α₀(r) x).symm.trans
    (hz.trans (map_smul (((stages F E).map v).app j).hom α₀(r) y))

private theorem total_a_regular (E : Sm) (r : ℕ) (I : FintypeCat.{0}) (n : ℤ) :
    IsSMulRegular ((((algebraTotal F).obj E).level I).X n) t₀(r) := by
  refine RelativeAlgebra.level_regular ((overBase F).obj E) _ ?_ I n
  intro j x y he
  apply nerve_a_regular F E j r
  change nerveBase F E j t₀(r) * (show (nerve F E).obj j from x) =
    nerveBase F E j t₀(r) * (show (nerve F E).obj j from y) at he
  rw [nerveBase_habiro] at he
  change α₀(r) • (show (nerve F E).obj j from x) =
    α₀(r) • (show (nerve F E).obj j from y)
  rw [Algebra.smul_def, Algebra.smul_def]
  exact he

end Regular

section Comparison
open CountableMilnorTower

private theorem complete_limit {T : ℕᵒᵖ ⥤ CH} (s : Cone T) (hs : IsLimit s)
    (he : ∀ n, Epi (T.map (homOfLE (Nat.le_succ n)).op))
    (hz : ∀ n : ℕ, α₀(n) • 𝟙 (T.obj ⟨n⟩) = 0) :
    IsCyclotomicallyComplete ((Q).obj s.pt) := by
  have h := quasiIso_augmentationMap_ofCone s hs
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h
  obtain ⟨δ, hd⟩ := map_quasiIso_and_milnor_triangle.2 T
  have hc : IsCyclotomicallyComplete ((Q).obj (countableMilnorFunctor.obj T)) := by
    refine IsCyclotomicallyComplete.of_derivedLimit («B» := T ⋙ Q) ⟨_, δ, hd⟩ ?_
    intro n X hx f
    have := hx n
    have hh := congrArg (Q).map (hz n)
    rw [Functor.map_smul, (Q).map_id, (Q).map_zero] at hh
    change (X ⟶ (Q).obj (T.obj ⟨n⟩)) at f
    rw [← cancel_epi (α₀(n) • 𝟙 X), comp_zero, Linear.smul_comp, Category.id_comp,
      ← Category.comp_id f, ← Linear.comp_smul, hh, comp_zero]
  intro X hx f
  let p : s.pt ⟶ countableMilnorFunctor.obj T := (TowerAugmentation.ofCone s).augmentationMap
  have : IsIso ((Q).map p) := hi
  apply (cancel_mono ((Q).map p)).mp
  rw [zero_comp]
  exact hc X hx _

private theorem identify_unit {A : Sm ⥤ CA} (u : algebraTotal F ⟶ A)
    (hc : ∀ E, IsCyclotomicallyComplete ((A ⋙ (L)).obj E))
    (hu : ∀ E n, IsIso ((derivedReduction α₀(n)).map ((L).map (u.app E)))) :
    ∃ e : A ⋙ (L) ≅ crystalline F, Functor.whiskerRight u (L) ≫ e.hom =
        Functor.whiskerRight (toTotal F) Q ≫ cyclotomicUnit F := by
  let f : algebraTotal F ⋙ (L) ⟶ total F := Functor.whiskerRight (toTotal F) Q
  have hf : IsIso f := by
    have ha : ∀ E, IsIso (f.app E) := fun E =>
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (toTotal_quasiIso F E)
    exact NatIso.isIso_of_isIso_app f
  let v := Functor.whiskerRight u (L)
  obtain ⟨e, he⟩ := (existsUnique_cyclotomicCompletionIso (F := total F)
    (inv f ≫ v) hc (by
      intro E n
      rw [NatTrans.comp_app, Functor.map_comp]
      exact IsIso.comp_isIso' (Functor.map_isIso _ _) (hu E n))).exists
  refine ⟨e.symm, ?_⟩
  change v ≫ e.inv = f ≫ Functor.whiskerLeft (total F) cyclotomicCompletionUnit
  rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, he, IsIso.hom_inv_id_assoc]

end Comparison

section Assembly

local notation "Rc" => Functor.mapHomologicalComplex (U) upZ

private theorem precision_dvd {i j : ℕ} (h : i ≤ j) : Hab.a i ∣ Hab.a j :=
  Ideal.span_singleton_le_span_singleton.mp (habiroSystem.anti h)

-- A later factor 1 - q^(j+1) can be chosen with r+1 dividing j+1.
private theorem precision_product (r i : ℕ) :
    ∃ j, i ≤ j ∧ r ≤ j ∧ Hab.a r * Hab.a i ∣ Hab.a j := by
  induction r with
  | zero => exact ⟨i, le_rfl, Nat.zero_le _, by rw [Hab.a, Finset.prod_range_zero, one_mul]⟩
  | succ r ih =>
    obtain ⟨n, hi, hr, hn⟩ := ih
    obtain ⟨j, hj⟩ : ∃ j, (r+1) * (n / (r+1) + 1) = j + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))
    have hnj : n ≤ j := by
      have hlt := Nat.lt_mul_div_succ n (Nat.succ_pos r)
      rw [hj] at hlt
      exact Nat.lt_succ_iff.mp hlt
    refine ⟨j+1, by omega, by omega, ?_⟩
    rw [Hab.a_succ, mul_right_comm, Hab.a_succ j]
    refine mul_dvd_mul (hn.trans (precision_dvd hnj)) ?_
    rw [← hj, pow_mul]
    exact one_sub_dvd_one_sub_pow _ _

private theorem unit_reduction
    {T : ℕᵒᵖ ⥤ Sm ⥤ CA} (s : Cone T) (u : algebraTotal F ⟶ s.pt)
    (hl : ∀ E, IsLimit ((((evaluation Sm CA).obj E) ⋙ (Ev)).mapCone s))
    (hq : ∀ (r : ℕ) (E : Sm) (n : ℤ),
      let p := ((u.app E ≫ (s.π.app ⟨r⟩).app E).app oneI).f n
      Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, t₀(r) • y = x)
    (E : Sm) (r : ℕ) (n : ℤ) : Reduction α₀(r) (((Rc).map ((Ev).map (u.app E))).f n) := by
  let V := (Rc) ⋙ HomologicalComplex.eval _ _ n
  refine completion_reduction _ _ (fun i => α₀(i)) (isLimitOfPreserves V (hl E))
    ?_ (fun i => hq i E n) r (total_a_regular F E r oneI n)
  intro l i
  obtain ⟨j, hi, hl, hd⟩ := precision_product l i
  refine ⟨j, hi, hl, ?_⟩
  rw [← map_mul]
  exact map_dvd (algebraMap S Habiro) hd

/-- Paper: Complete I.3.5.5.1, p. 107. Regular reduction of a strict
limit of factorial quotients before Taylor expansion. -/
theorem regular_limit_reduction {k : Type} [CommRing k]
    {T : ℕᵒᵖ ⥤ ModuleCat.{0} k} {M : ModuleCat.{0} k}
    (s : Cone T) (u : M ⟶ s.pt) (b : S →+* k) (hs : IsLimit s)
    (hp : ∀ n, Function.Surjective (u ≫ s.π.app (Opposite.op n)) ∧
      ∀ x, s.π.app (Opposite.op n) (u x) = 0 ↔ ∃ z, b (Hab.a n) • z = x)
    (r : ℕ) (hr : IsSMulRegular M (b (Hab.a r))) : Reduction (b (Hab.a r)) u := by
  refine completion_reduction s u (fun n => b (Hab.a n)) hs ?_ hp r hr
  intro l i
  obtain ⟨j, hi, hl, hd⟩ := precision_product l i
  exact ⟨j, hi, hl, by rw [← map_mul]; exact map_dvd b hd⟩

/-- Paper: Complete I.3.5.4.1, p. 106. On each simplex of the relative
construction, multiplication by every precision element of the base is regular. -/
theorem overBase_regular (E : Sm) (r : ℕ) (j : SimplexCategory) :
    IsSMulRegular (((overBase F).obj E).obj j) t₀(r) := by
  intro x y he
  apply nerve_a_regular F E j r
  change nerveBase F E j t₀(r) * (show (nerve F E).obj j from x) =
    nerveBase F E j t₀(r) * (show (nerve F E).obj j from y) at he
  rw [nerveBase_habiro] at he
  change α₀(r) • (show (nerve F E).obj j from x) =
    α₀(r) • (show (nerve F E).obj j from y)
  rw [Algebra.smul_def, Algebra.smul_def]
  exact he

/-- Paper: Complete I.3.5.4.1, p. 106. A strict inverse limit of the
indicated degreewise principal quotients is the cyclotomic completion,
with its specified unit. The statement applies before choosing any algebra model. -/
theorem strict_cyclotomic_limit {T : ℕᵒᵖ ⥤ CH} (s : Cone T) (hs : IsLimit s)
    {K : CH} (u : K ⟶ s.pt)
    (hreg : ∀ r n, IsSMulRegular (K.X n) α₀(r))
    (hq : ∀ (r : ℕ) (n : ℤ), let p := (u ≫ s.π.app (Opposite.op r)).f n
      Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, α₀(r) • y = x) :
    IsCyclotomicallyComplete ((Q).obj s.pt) ∧
      ∀ r, IsIso ((derivedReduction α₀(r)).map ((Q).map u)) := by
  constructor
  · refine complete_limit s hs ?_ ?_
    · intro n
      have : Epi (u ≫ s.π.app (Opposite.op n)) := HomologicalComplex.epi_of_epi_f _ fun i =>
        (ModuleCat.epi_iff_surjective _).mpr (hq n i).1
      have e : (u ≫ s.π.app (Opposite.op (n+1))) ≫ T.map (homOfLE (Nat.le_succ n)).op =
          u ≫ s.π.app (Opposite.op n) := by rw [Category.assoc, s.w]
      exact epi_of_epi_fac e
    · intro r
      apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let p := (u ≫ s.π.app (Opposite.op r)).f n
      obtain ⟨y, hy⟩ := (hq r n).1 x
      have hz : p (α₀(r) • y) = 0 := ((hq r n).2 _).mpr ⟨y, rfl⟩
      rw [map_smul] at hz
      exact (congrArg (fun z => α₀(r) • z) hy.symm).trans hz
  · intro r
    apply (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished u)
      (a_isRegular r).left).mpr
    apply Ordinary.cone
    intro n
    refine completion_reduction _ (u.f n) (fun i => α₀(i))
      (isLimitOfPreserves (HomologicalComplex.eval _ _ n) hs) ?_
      (fun i => hq i n) r (hreg r n)
    intro l i
    obtain ⟨j, hi, hl, hd⟩ := precision_product l i
    refine ⟨j, hi, hl, ?_⟩
    rw [← map_mul]
    exact map_dvd (algebraMap S Habiro) hd

-- A strict algebraic construction with the ordinary reduction property
-- suffices. All localized and derived fields then follow.
private theorem of_strict_quotients
    {T : ℕᵒᵖ ⥤ Sm ⥤ CA} (s : Cone T)
    (q : (Functor.const ℕᵒᵖ).obj (algebraTotal F) ⟶ T)
    (u : algebraTotal F ⟶ s.pt)
    (hu : (Functor.const ℕᵒᵖ).map u ≫ s.π = q)
    (hq : ∀ (r : ℕ) (E : Sm) (I : FintypeCat.{0}) (n : ℤ),
      let p := (((q.app ⟨r⟩).app E).app I).f n
      Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, t₀(r) • y = x)
    (hl : ∀ E, IsLimit ((((evaluation Sm CA).obj E) ⋙ (Ev)).mapCone s))
    (hr : ∀ E r n, Reduction α₀(r) (((Rc).map ((Ev).map (u.app E))).f n)) :
    ∃ M : AlgebraCompletion F, IAlgebra.IsHomotopyLimitCone (W) M.cone := by
  have hep (E : Sm) (n : ℕ) : Epi ((Ev).map ((T.map (homOfLE (Nat.le_succ n)).op).app E)) :=
    Compatible.transition_epi q (fun i X I m => (hq i.unop X I m).1) E oneI n
  have hc (E : Sm) : IsCyclotomicallyComplete ((s.pt ⋙ (L)).obj E) := by
    let c := (((evaluation Sm CA).obj E) ⋙ (Ev)).mapCone s
    refine complete_limit ((Rc).mapCone c) (isLimitOfPreserves (Rc) (hl E))
      (fun n => by
        have := hep E n
        exact (Rc).map_epi ((Ev).map ((T.map (homOfLE (Nat.le_succ n)).op).app E))) ?_
    intro r
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let p := (((q.app ⟨r⟩).app E).app oneI).f n
    obtain ⟨y, hy⟩ := (hq r E oneI n).1 x
    have hz : p (t₀(r) • y) = 0 := ((hq r E oneI n).2 _).mpr ⟨y, rfl⟩
    rw [map_smul] at hz
    exact (congrArg (fun z => t₀(r) • z) hy.symm).trans hz
  obtain ⟨e, he⟩ := identify_unit F u hc (fun E r => by
    apply (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished
      ((Rc).map ((Ev).map (u.app E)))) (a_isRegular r).left).mpr
    exact Ordinary.cone (hr E r))
  refine ⟨{ resolution := algebraTotal F, comparison := 𝟙 _, weak := ?_,
            tower := T, reduce := q, quotient := fun r E I n =>
              ⟨total_a_regular F E r I n, hq r E I n⟩
            algebra := s.pt, unit := u, cone := s.π, projects := hu
            identifies := e, unit_eq := ?_ },
    RelativeTower.tower_family s.π hl hep⟩
  · intro E
    exact inferInstanceAs (QuasiIso (𝟙 ((Ev).obj ((algebraTotal F).obj E))))
  · rw [show Functor.whiskerRight (𝟙 (algebraTotal F)) (L) = 𝟙 _ from
      (Functor.whiskerRight_id (G := algebraTotal F) (L)), Category.id_comp]
    exact he

end Assembly

/-- Paper: Complete Proposition I.3.5.4.1, p. 106, clause 1. The functorial
algebra over lim A₀[q]/(aᵣ) is the homotopy limit of the derived reductions
of Tot, coherently on the whole category of smooth R-algebras.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized. -/
theorem c1 :
    ∃ M : AlgebraCompletion F, IAlgebra.IsHomotopyLimitCone (W) M.cone := by
  let t := fun r => t₀(r)
  have hd : ∀ {n m}, n ≤ m → t n ∣ t m := fun h =>
    map_dvd (habiroBase d) (map_dvd (algebraMap S Habiro) (precision_dvd h))
  let q := Ordinary.projection (algebraTotal F) t hd (total_a_regular F)
  have hq := Ordinary.projection_quotient (algebraTotal F) t hd (total_a_regular F)
  obtain ⟨s, u, hu, hl⟩ := Compatible.family q (fun i E I n => (hq i.unop E I n).1)
  refine of_strict_quotients F s q u hu hq (fun E => (hl E).some)
    (unit_reduction F s u (fun E => (hl E).some) ?_)
  intro r E n
  have e : u.app E ≫ (s.π.app ⟨r⟩).app E = (q.app ⟨r⟩).app E :=
    congr_app (congr_app hu ⟨r⟩) E
  rw [e]
  exact hq r E oneI n

end Completion

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The structural map of
algebras is the image of R → E in the same functor.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized. -/
@[expose] def action (M : AlgebraCompletion F) :
    (Functor.const Sm).obj (M.algebra.obj (baseObject R)) ⟶ M.algebra where
  app E := M.algebra.map (fromBase E)
  naturality E E' f := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp, ← M.algebra.map_comp, fromBase_comp]

/-- Paper: Complete Proposition I.3.5.4.1, p. 106, clause 2. The map out of
C_ℋ(R/A₀) acts naturally by algebra maps. Each projection recovers the
corresponding base map at that precision, and the underlying map is
the one on the derived completion induced by R → E.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized. -/
theorem c2 :
    ∃ M : AlgebraCompletion F, IAlgebra.IsHomotopyLimitCone (W) M.cone ∧
      ∀ E : Sm, (action F M).app E = M.algebra.map (fromBase E) ∧
        (∀ r : ℕ, (action F M).app E ≫ (M.cone.app ⟨r⟩).app E =
          (M.cone.app ⟨r⟩).app (baseObject R) ≫ (M.tower.obj ⟨r⟩).map (fromBase E)) ∧
        (L).map ((action F M).app E) ≫ M.identifies.hom.app E =
          M.identifies.hom.app (baseObject R) ≫ (crystalline F).map (fromBase E) := by
  obtain ⟨M, hM⟩ := c1 F
  exact ⟨M, hM, fun E => ⟨rfl, fun r => (M.cone.app ⟨r⟩).naturality (fromBase E),
    M.identifies.hom.naturality (fromBase E)⟩⟩

end Algebras

section Fibre

open CochainComplex.DerivedTensor
local notation "CH" => CochainComplex (ModuleCat Habiro : Type 1) ℤ
local notation "DH" => DerivedCategory (ModuleCat Habiro : Type 1)
local notation "h₁" => algebraMap S Habiro (h ^ 1)
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "res" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars (ground R)) upN
local notation "red" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars (constAug R)) upN
local notation "extH" => ComplexShape.Embedding.extendFunctor emb (ModuleCat Habiro)

/-- The two-term resolution used in both specializations is the one at
the integral point q = 1. Its parameter is regular, and the scalars on
relative forms factor through that very quotient. -/
theorem fibre_coefficients (R : Type) [CommRing R] :
    IsRegular H ∧ ∃ e : (Habiro ⧸ Ideal.span {H}) ≃+* ℤ,
      ∀ x : Habiro, constAug R (ground R x) =
        algebraMap ℤ R (e (Ideal.Quotient.mk _ x)) := by
  refine ⟨isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h,
    habiroQuotientHEquivInt, ?_⟩
  intro x
  let n := habiroQuotientHEquivInt (Ideal.Quotient.mk _ x)
  have he : x - (n : Habiro) ∈ Ideal.span {H} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_intCast, sub_eq_zero]
    apply habiroQuotientHEquivInt.injective
    rw [map_intCast, Int.cast_id]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp he
  have hz := congrArg (fun a => constAug R (ground R a)) hy
  rw [map_sub, map_sub, map_intCast, map_intCast, map_mul, map_mul,
    ground_of, ← IsScalarTower.algebraMap_apply, constAug_h, zero_mul, sub_eq_zero] at hz
  exact hz.trans (map_intCast (algebraMap ℤ R) n).symm

private theorem hrc347_complete (K : CH) :
    IsDerivedCompleteAt ((Q).obj ((taylorConeStage 1).obj K)) H := by
  change IsDerivedCompleteAt ((Q).obj (mappingCone (h₁ • 𝟙 K))) H
  rw [pow_one]
  let T := (Q).mapTriangle.obj (mappingCone.triangle (H • 𝟙 K))
  have hd : Triangle.mk (H • 𝟙 ((Q).obj K)) T.mor₂ T.mor₃ ∈ distTriang DH := by
    rw [show H • 𝟙 ((Q).obj K) = (Q).map (H • 𝟙 K) by rw [Functor.map_smul, (Q).map_id]]
    exact DerivedCategory.mappingCone_triangle_distinguished _
  have hv := comp_distTriang_mor_zero₁₂ _ hd
  have hw := comp_distTriang_mor_zero₃₁ _ hd
  change (H • 𝟙 ((Q).obj K)) ≫ T.mor₂ = 0 at hv
  change T.mor₃ ≫ (H • 𝟙 ((Q).obj K))⟦(1 : ℤ)⟧' = 0 at hw
  erw [Linear.smul_comp, Category.id_comp] at hv
  erw [Functor.map_smul, (CategoryTheory.shiftFunctor DH (1 : ℤ)).map_id,
    Linear.comp_smul, Category.comp_id] at hw
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hd (H • 𝟙 T.obj₃) (by
    change (H • 𝟙 T.obj₃) ≫ T.mor₃ = 0
    rw [Linear.smul_comp, Category.id_comp, hw])
  change H • 𝟙 T.obj₃ = g ≫ T.mor₂ at hg
  change IsDerivedCompleteAt T.obj₃ H
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨2, CategoryTheory.End.ext ?_⟩
  rw [smul_id_pow, pow_two, mul_smul, hg, ← Linear.comp_smul, hv, comp_zero]
  rfl

private theorem hrc347_mod {K L : CH} (u : K ⟶ L)
    (hu : IsIso ((derivedReduction H).map ((Q).map u))) :
    QuasiIso ((taylorConeStage 1).map u) := by
  let T := canonicalDerivedTensorProduct Habiro
  let M := (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {H}))
  let G := T.tensor.flip.obj M
  let := T.commShift_left M
  have := T.exact_left M
  have hut : IsIso (G.map ((Q).map u)) := hu
  have hc : (h₁ • 𝟙 K) ≫ u = u ≫ (h₁ • 𝟙 L) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let t := (Q).mapTriangle.map (mappingCone.triangleMap _ _ _ _ hc)
  have hi : IsIso ((derivedReduction H).map ((Q).map ((taylorConeStage 1).map u))) :=
    isIso₃_of_isIso₁₂ (G.mapTriangle.map t)
      (G.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _))
      (G.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _)) hut hut
  let g := (Q).map ((taylorConeStage 1).map u)
  obtain ⟨b, hb⟩ := (bijective_precomp_of_taylor_reduction hi
    (hrc347_complete K)).surjective (𝟙 _)
  change g ≫ b = 𝟙 _ at hb
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  refine ⟨b, hb, (bijective_precomp_of_taylor_reduction hi (hrc347_complete L)).injective ?_⟩
  change g ≫ b ≫ g = g ≫ 𝟙 _
  rw [← Category.assoc, hb, Category.id_comp, Category.comp_id]

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. Reduction of the
completion unit on the two-term resolution of ℤ by multiplication by h. -/
@[expose] def toCompletedFibre :
    complex F ⋙ taylorConeStage 1 ⟶ crystallineComplex F ⋙ taylorConeStage 1 :=
  Functor.whiskerRight (Functor.whiskerLeft (complex F) cyclotomicCompletionComplexUnit)
    (taylorConeStage 1)

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. Expansion at one, used only
to compute the special fibre of the original normalized nerve. -/
@[expose] def toExpandedFibre :
    complex F ⋙ taylorConeStage 1 ⟶ relativeInt F ⋙ taylorConeStage 1 :=
  Functor.whiskerRight
    (Functor.whiskerRight (strictUnit F ≫ (restrictionIso F).inv) (extH)) (taylorConeStage 1)

private theorem hrc347_parameter (K : CochainComplex (ModuleCat.{0} (A)) ℕ) :
    ((res) ⋙ (extH)).map (algebraMap S (A) h • 𝟙 K) =
      h₁ • 𝟙 (((res) ⋙ (extH)).obj K) := by
  rw [pow_one]
  have e : (res).map (algebraMap S (A) h • 𝟙 K) = H • 𝟙 ((res).obj K) := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have e : ground R H = algebraMap S (A) h := by
      rw [ground_of, ← IsScalarTower.algebraMap_apply]
    exact congrArg (fun a : (A) => a • (show K.X n from x)) e.symm
  rw [Functor.comp_map, e]
  change extendMap (H • 𝟙 _) (emb) = _
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases hj : ∃ n, (emb).f n = j
  · obtain ⟨n, rfl⟩ := hj
    rw [extendMap_f _ _ rfl, smul_f_apply, smul_f_apply, id_f, id_f, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
    rfl
  · exact ((res).obj K).isZero_extend_X _ _ (fun n hn => hj ⟨n, hn⟩) |>.eq_of_src _ _

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The multiplication sequence
with the actual quotient of normalized cochains as its last term. -/
@[expose] def fibreSequence (E : Sm) : ShortComplex CH :=
  ShortComplex.mk (h₁ • 𝟙 (((res) ⋙ (extH)).obj ((relativeComplex F).obj E)))
    (((res) ⋙ (extH)).map ((reduceCochains F).app E)) (by
      rw [← hrc347_parameter, ← Functor.map_comp]
      have e : (algebraMap S (A) h • 𝟙 ((relativeComplex F).obj E)) ≫
          (reduceCochains F).app E = 0 := NatTrans.congr_app (h_reduceCochains F) E
      rw [e, Functor.map_zero])

private theorem hrc347_exact (E : Sm) : (fibreSequence F E).ShortExact := by
  let T := ShortComplex.mk (algebraMap S (A) h • 𝟙 (relativeComplex F))
    (reduceCochains F) (h_reduceCochains F)
  have ht : T.ShortExact := relativeReduction_shortExact F
  have he := Projectivity.extend_shortExact
    ((ht.map_of_exact ((CategoryTheory.evaluation _ _).obj E)).map_of_exact (res))
  refine ShortComplex.shortExact_of_iso ?_ he
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (Category.id_comp (fibreSequence F E).f).trans
      ((hrc347_parameter ((relativeComplex F).obj E)).symm.trans (Category.comp_id _).symm)
  · exact (Category.id_comp (fibreSequence F E).g).trans (Category.comp_id _).symm

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The map out of the cone is
induced by coefficient reduction and the ordered differential form map. -/
@[expose] def toForms :
    relativeInt F ⋙ taylorConeStage 1 ⟶ relDeRham R ⋙ (red) ⋙ (res) ⋙ (extH) where
  app E := mappingCone.descShortComplex (fibreSequence F E) ≫
    ((red) ⋙ (res) ⋙ (extH)).map ((SpecialComparison.specialToForms F).app E)
  naturality E E' f := by
    let u := (relativeInt F).map f
    let v := ((res) ⋙ (extH)).map
      (((specialModules F ⋙ normalization R) ⋙ (red)).map f)
    let g : fibreSequence F E ⟶ fibreSequence F E' := {
      τ₁ := u
      τ₂ := u
      τ₃ := v
      comm₁₂ := by
        change u ≫ (h₁ • 𝟙 _) = (h₁ • 𝟙 _) ≫ u
        erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        have he := congrArg (((res) ⋙ (extH)).map) ((reduceCochains F).naturality f)
        rw [Functor.map_comp, Functor.map_comp] at he
        exact he }
    have e := mappingCone.descShortComplex_naturality g
    have t := congrArg (((red) ⋙ (res) ⋙ (extH)).map)
      ((SpecialComparison.specialToForms F).naturality f)
    rw [Functor.map_comp, Functor.map_comp] at t
    erw [← Category.assoc, e, Category.assoc, t, Category.assoc]
    rfl

/-- Paper: Complete Proposition I.3.5.4.1, p. 106, clause 3, (I.3.5.4.3).
On all smooth algebras the natural zigzag
C_ℋ ⊗ᴸ ℤ ← Tot ⊗ᴸ ℤ → (expanded Tot) ⊗ᴸ ℤ → Ω^•_{E/R}
consists of quasi-isomorphisms. Here the first three complexes use the
free resolution [ℋ → ℋ] of ℤ with differential q − 1. -/
theorem c3 (E : Sm) :
    QuasiIso ((toCompletedFibre F).app E) ∧ QuasiIso ((toExpandedFibre F).app E) ∧
      QuasiIso ((toForms F).app E) := by
  refine ⟨hrc347_mod _ (cyclotomicCompletionComplexUnit_mod_h ((complex F).obj E)),
    hrc347_mod _ ?_, ?_⟩
  · let G := (extH) ⋙ Q ⋙ derivedReduction H
    have hu : IsIso (G.map ((strictUnit F).app E)) := modelUnit_mod_h F E
    change IsIso (G.map ((strictUnit F).app E ≫ (restrictionIso F).inv.app E))
    rw [G.map_comp]
    infer_instance
  · have hp := mappingCone.quasiIso_descShortComplex (hrc347_exact F E)
    have hq := SpecialComparison.specialToForms_quasiIso F E
    change QuasiIso (mappingCone.descShortComplex (fibreSequence F E) ≫
      ((red) ⋙ (res) ⋙ (extH)).map ((SpecialComparison.specialToForms F).app E))
    refine quasiIso_comp _ _ (hφ := hp) (hφ' := ?_)
    have hr : QuasiIso ((red).map ((SpecialComparison.specialToForms F).app E)) :=
      quasiIso_map_of_preservesHomology _ (ModuleCat.restrictScalars (constAug R))
    have hs : QuasiIso ((res).map ((red).map ((SpecialComparison.specialToForms F).app E))) :=
      quasiIso_map_of_preservesHomology _ (ModuleCat.restrictScalars (ground R))
    exact (quasiIso_extendMap_iff _ emb).mpr hs

section Operators

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The common scalings on
the underlying cosimplicial modules, natural on all substitutions. -/
@[expose] def scales (i : Fin d) : modules F ⟶ modules F where
  app E := {
    app a := ModuleCat.ofHom (nerveShift F E a i).toLinearMap
    naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext (fun x => (simplex_shift F E g i x).symm)) }
  naturality _ _ f := NatTrans.ext (funext fun a =>
    ModuleCat.hom_ext (LinearMap.ext (fun x => (nerveMap_shift F f a i x).symm)))

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The common Jackson
derivatives on the same diagram, before normalization. -/
@[expose] def partials (i : Fin d) : modules F ⟶ modules F where
  app E := {
    app a := ModuleCat.ofHom (nervePartial F E a i)
    naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext (fun x => (simplex_partial F E g i x).symm)) }
  naturality _ _ f := NatTrans.ext (funext fun a =>
    ModuleCat.hom_ext (LinearMap.ext (fun x => (nerveMap_partial F f a i x).symm)))

/-- Apply normalization, extension by zero, localization and the first
completion to a natural cochain operation. -/
@[expose] def onCompletion : CategoryTheory.End (cochains F) →+* CategoryTheory.End (crystalline F) :=
  (push (total F) cyclotomicCompletionFunctor).comp
    (push (cochains F) ((emb).extendFunctor _ ⋙ Q))

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. Functorial action on
the derived limit of an operator of the cosimplicial modules. -/
@[expose] def induce (u : modules F ⟶ modules F) : CategoryTheory.End (crystalline F) :=
  onCompletion F ⟨Functor.whiskerRight u (normalization Habiro)⟩

private theorem hrc347_ext {p q : CategoryTheory.End (cochains F)}
    (he : ∀ E n (x : term ((modules F).obj E) n),
      (((p.asHom.app E).f n) x).val = (((q.asHom.app E).f n) x).val) : p = q := by
  apply CategoryTheory.End.ext
  apply NatTrans.ext
  funext E
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (he E n x))

private theorem hrc347_commute (u v : modules F ⟶ modules F)
    (he : ∀ E a (x : ((modules F).obj E).obj a),
      (u.app E).app a ((v.app E).app a x) = (v.app E).app a ((u.app E).app a x)) :
    Commute (induce F u) (induce F v) := by
  apply Commute.map _ (onCompletion F)
  apply hrc347_ext
  intro E n x
  let N := normalization Habiro
  change (((N.map (u.app E)).f n) (((N.map (v.app E)).f n) x)).val =
    (((N.map (v.app E)).f n) (((N.map (u.app E)).f n) x)).val
  dsimp only [N]
  erw [normalization_map_val, normalization_map_val, normalization_map_val, normalization_map_val]
  exact he E ⦋n⦌ x.val

/-- Paper: Complete Proposition I.3.5.4.1, p. 106, clause 4. Scaling tᵢ
acts on C_ℋ, commutes with all other scalings, and is semilinear over
the completed base. Its map on Tot commutes with the completion unit. -/
theorem c4 (i : Fin d) :
    let σ := induce F (scales F i)
    (∀ j, Commute σ (induce F (scales F j))) ∧
    (∀ r : B, σ * crystallineScalars F r = crystallineScalars F (completedShift i r) * σ) ∧
    Functor.whiskerRight (Functor.whiskerRight (scales F i) (normalization Habiro))
      ((emb).extendFunctor _ ⋙ Q) ≫ cyclotomicUnit F = cyclotomicUnit F ≫ σ.asHom := by
  intro σ
  refine ⟨fun j => hrc347_commute F _ _ (fun E a => nerveShift_commute F E a i j), ?_, ?_⟩
  · intro r
    let s : CategoryTheory.End (cochains F) :=
      ⟨Functor.whiskerRight (scales F i) (normalization Habiro)⟩
    change onCompletion F s * onCompletion F (cochainScalars F r) =
      onCompletion F (cochainScalars F (completedShift i r)) * onCompletion F s
    rw [← map_mul, ← map_mul]
    apply congrArg (onCompletion F)
    apply hrc347_ext
    intro E n x
    let u := (normalization Habiro).map ((scales F i).app E)
    change (u.f n (((cochainScalars F r).asHom.app E).f n x)).val =
      (((cochainScalars F (completedShift i r)).asHom.app E).f n (u.f n x)).val
    dsimp only [u]
    erw [normalization_map_val, cochainScalars_val, cochainScalars_val, normalization_map_val]
    exact (map_mul (nerveShift F E ⦋n⦌ i) _ _).trans
      (congrArg (· * nerveShift F E ⦋n⦌ i x.val) (nerveBase_shift F E ⦋n⦌ i r))
  · apply NatTrans.ext
    funext E
    exact cyclotomicCompletionUnit.naturality
      (((emb).extendFunctor _ ⋙ Q).map ((normalization Habiro).map ((scales F i).app E)))

/-- Paper: Complete Proposition I.3.5.4.1, p. 106, clause 5. Jackson
differentiation acts through the same derived completion, satisfies
the twisted Leibniz rule over the completed polynomial block, and
commutes with the other derivatives and the other directions' scalings. -/
theorem c5 (i : Fin d) :
    let D := induce F (partials F i)
    (∀ j, Commute D (induce F (partials F j))) ∧
    (∀ j, i ≠ j → Commute D (induce F (scales F j))) ∧
    (∀ r : B, D * crystallineScalars F r = crystallineScalars F (completedPartial i r) +
      crystallineScalars F (completedShift i r) * D) ∧
    Functor.whiskerRight (Functor.whiskerRight (partials F i) (normalization Habiro))
      ((emb).extendFunctor _ ⋙ Q) ≫ cyclotomicUnit F = cyclotomicUnit F ≫ D.asHom := by
  intro D
  refine ⟨fun j => hrc347_commute F _ _ (fun E a => nervePartial_commute F E a i j),
    fun j h => hrc347_commute F _ _ (fun E a => nervePartial_shift F E a i j h), ?_, ?_⟩
  · intro r
    let u : CategoryTheory.End (cochains F) :=
      ⟨Functor.whiskerRight (partials F i) (normalization Habiro)⟩
    change onCompletion F u * onCompletion F (cochainScalars F r) =
      onCompletion F (cochainScalars F (completedPartial i r)) +
        onCompletion F (cochainScalars F (completedShift i r)) * onCompletion F u
    rw [← map_mul, ← map_mul, ← map_add]
    apply congrArg (onCompletion F)
    apply hrc347_ext
    intro E n x
    let v := (normalization Habiro).map ((partials F i).app E)
    change (v.f n (((cochainScalars F r).asHom.app E).f n x)).val =
      (((cochainScalars F (completedPartial i r)).asHom.app E).f n x).val +
        (((cochainScalars F (completedShift i r)).asHom.app E).f n (v.f n x)).val
    dsimp only [v]
    erw [normalization_map_val, cochainScalars_val, cochainScalars_val,
      cochainScalars_val, normalization_map_val]
    exact nerveBase_leibniz F E ⦋n⦌ i r x.val
  · apply NatTrans.ext
    funext E
    exact cyclotomicCompletionUnit.naturality
      (((emb).extendFunctor _ ⋙ Q).map ((normalization Habiro).map ((partials F i).app E)))

end Operators

section ChartCone
open HomComplex
variable {J : Type*} [Category* J] (P : J ⥤ CH)

local notation "Fl" => presheafComplex (J := J) (V := (ModuleCat Habiro : Type 1)) upZ
local notation "ev(" x ")" => Functor.obj (CategoryTheory.evaluation J (ModuleCat Habiro)) x
local notation "mulP" => h₁ • 𝟙 (Functor.obj (Fl) P)

private def hrc347_eval (x : J) :
    ((taylorConeStage 1).obj (P.obj x)) ≅
      ((ev(x)).mapHomologicalComplex upZ).obj (mappingCone (mulP)) :=
  (mappingCone.mapHomologicalComplexIso (mulP) (ev(x))).symm

private theorem hrc347_natural {x y : J} (g : x ⟶ y) (i : ℤ) :
    ((taylorConeStage 1).map (P.map g)).f i ≫ (hrc347_eval P y).hom.f i =
    (hrc347_eval P x).hom.f i ≫ ((mappingCone (mulP)).X i).map g := by
  let a := (mappingCone.inl (mulP)).v (i+1) i (by omega)
  let b := (mappingCone.inr (mulP)).f i
  have he (z : J) : (hrc347_eval P z).hom.f i =
      (mappingCone.fst (h₁ • 𝟙 (P.obj z))).val.v i (i+1) rfl ≫ a.app z +
        (mappingCone.snd (h₁ • 𝟙 (P.obj z))).v i i (add_zero i) ≫ b.app z := by rfl
  rw [he, he]
  dsimp only [taylorConeStage]
  apply mappingCone.ext_from (h₁ • 𝟙 (P.obj x)) (i+1) i rfl
  · erw [mappingCone.map, mappingCone.inl_v_desc_f_assoc, Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v, Category.assoc, Preadditive.comp_add, mappingCone.inl_v_fst_v_assoc,
      mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero,
      ← Category.assoc _ (_ + _) _, Preadditive.comp_add, mappingCone.inl_v_fst_v_assoc,
      mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero]
    exact a.naturality g
  · erw [mappingCone.map, mappingCone.inr_f_desc_f_assoc, comp_f, Category.assoc,
      Preadditive.comp_add, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
      zero_comp, zero_add, ← Category.assoc _ (_ + _) _, Preadditive.comp_add,
      mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc, zero_comp, zero_add]
    exact b.naturality g

private theorem hrc347_flip :
    ∃ e : (Fl).obj (P ⋙ taylorConeStage 1) ≅ mappingCone (mulP),
      (Fl).map (Functor.whiskerLeft P (coneUnit 1)) ≫ e.hom = mappingCone.inr (mulP) := by
  let e : (Fl).obj (P ⋙ taylorConeStage 1) ≅ mappingCone (mulP) :=
    Hom.isoOfComponents (fun i => NatIso.ofComponents
      (fun x => Hom.isoApp (hrc347_eval P x) i) (fun g => hrc347_natural P g i))
      (fun i j _ => by
        apply NatTrans.ext
        funext x
        exact (hrc347_eval P x).hom.comm i j)
  refine ⟨e, ?_⟩
  ext i : 1
  apply NatTrans.ext
  funext x
  have h := mappingCone.map_inr (mulP) (ev(x))
  rw [← Iso.eq_comp_inv] at h
  exact congr_hom h.symm i

end ChartCone

section Scheme

open GlobalFibre

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]

local notation "Sh" => Sheaf X.smallEtaleTopology (ModuleCat Habiro : Type 1)
local notation "BP" => ObjectProperty.FullSubcategory (boundedPresheaves R Habiro)
local notation "Γ" => Functor.rightDerivedFunctorPlus (sectionsFunctor X Habiro) ⋙
  DerivedCategory.Plus.ι
local notation "RG" => etaleComplex f Habiro ⋙ DerivedCategory.Plus.Q ⋙ (Γ)

private theorem hrc347_scalar (C : BP) (r : Habiro) :
    (RG).map (X := C) (Y := C) (ObjectProperty.homMk (r • 𝟙 C.obj)) =
      r • 𝟙 ((RG).obj C) := by
  let P := (chartsPlus f Habiro).obj C
  let G := sectionsFunctor X Habiro
  let L := (sheafify X Habiro).mapCochainComplexPlus.obj P
  let T := DerivedCategory.Plus.Q ⋙ (Γ)
  let σ : ∀ K : CochainComplex.Plus Sh, K ⟶ K := fun K =>
    ObjectProperty.homMk (((scalarOnSheaves X r).mapHomologicalComplex upZ).app K.obj)
  have hσ : (sheafify X Habiro).mapCochainComplexPlus.map (plusScalar X P r) = σ L := by
    apply ObjectProperty.hom_ext
    ext n : 1
    let adj := chartAdj X Habiro
    change (sheafify X Habiro).map (Functor.whiskerLeft (P.obj.X n) (scalarNat r)) =
      (scalarOnSheaves X r).app ((sheafify X Habiro).obj (P.obj.X n))
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    refine (adj.unit.naturality (Functor.whiskerLeft (P.obj.X n) (scalarNat r))).symm.trans ?_
    apply NatTrans.ext
    funext V
    exact ((scalarNat r).naturality ((adj.unit.app (P.obj.X n)).app V)).symm
  change T.map ((sheafify X Habiro).mapCochainComplexPlus.map (plusScalar X P r)) =
    r • 𝟙 (T.obj L)
  rw [hσ]
  obtain ⟨n, hn⟩ := L.property
  obtain ⟨I, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective L n
  let I' := (InjectiveObject.ι _).mapCochainComplexPlus.obj I
  have : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso Sh) _ hi
  have hT : IsIso (T.map i) := (Γ).map_isIso _
  let η := Functor.whiskerRight G.rightDerivedFunctorPlusUnit DerivedCategory.Plus.ι
  have hu : IsIso (η.app I') := by
    have : IsIso (G.rightDerivedFunctorPlusUnit.app I') := inferInstance
    exact DerivedCategory.Plus.ι.map_isIso (G.rightDerivedFunctorPlusUnit.app I')
  have hI : T.map (σ I') = r • 𝟙 (T.obj I') := by
    apply (cancel_epi (η.app I')).mp
    refine (η.naturality (σ I')).symm.trans ?_
    let K := (G.mapHomologicalComplex upZ).obj I'.obj
    change (Q).map (r • 𝟙 K) ≫ _ = _
    erw [Functor.map_smul, (Q).map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  have hc : σ L ≫ i = i ≫ σ I' := by
    apply ObjectProperty.hom_ext
    exact (((scalarOnSheaves X r).mapHomologicalComplex upZ).naturality i.hom).symm
  have hm : Mono (T.map i) := @IsIso.mono_of_iso _ _ _ _ _ hT
  apply (cancel_mono (T.map i)).mp
  rw [← T.map_comp, hc, T.map_comp, hI, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

private theorem hrc347_triangle {C : Type*} [Category* C] [Abelian C]
    {K N : CochainComplex.Plus C} (b : K ⟶ K) (p : K ⟶ N)
    (e : N.obj ≅ mappingCone b.hom) (he : p.hom ≫ e.hom = mappingCone.inr b.hom) :
    ∃ δ, Triangle.mk (DerivedCategory.Plus.Q.map b) (DerivedCategory.Plus.Q.map p) δ ∈
      distTriang (DerivedCategory.Plus C) := by
  let T := (Q).mapTriangle.obj (mappingCone.triangle b.hom)
  let I := DerivedCategory.Plus.ι (C := C)
  let d : I.obj (DerivedCategory.Plus.Q.obj N) ⟶
      (I.obj (DerivedCategory.Plus.Q.obj K))⟦(1 : ℤ)⟧ := (Q).map e.hom ≫ T.mor₃
  let δ := I.preimage (d ≫ (I.commShiftIso 1).inv.app (DerivedCategory.Plus.Q.obj K))
  refine ⟨δ, ?_⟩
  change I.mapTriangle.obj (Triangle.mk (DerivedCategory.Plus.Q.map b)
    (DerivedCategory.Plus.Q.map p) δ) ∈ distTriang (DerivedCategory C)
  refine isomorphic_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished b.hom)
    _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) ((Q).mapIso e) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (Q).map p.hom ≫ (Q).map e.hom = 𝟙 _ ≫ (Q).map _
    rw [← Functor.map_comp, he, Category.id_comp]
    rfl
  · change (I.map δ ≫ (I.commShiftIso 1).hom.app _) ≫ (𝟙 _)⟦(1 : ℤ)⟧' = d
    erw [Functor.map_preimage, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The four diagrams used in specialization are uniformly bounded below. -/
theorem fibre_bounds :
    boundedPresheaves R Habiro (crystallineComplex F) ∧
    boundedPresheaves R Habiro (complex F ⋙ taylorConeStage 1) ∧
    boundedPresheaves R Habiro (relativeInt F ⋙ taylorConeStage 1) ∧
    boundedPresheaves R Habiro (relDeRham R ⋙ (red) ⋙ (res) ⋙ (extH)) := by
  have hp (E : Sm) : ((complex F).obj E).IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((cochains F).obj E).extend (emb)) 0
    infer_instance
  refine ⟨⟨(0 : ℤ) - 1, fun E => cyclotomicCompletionComplex_isStrictlyGE ((complex F).obj E) 0⟩, ⟨-1, ?_⟩,
    ⟨-1, ?_⟩, ⟨0, ?_⟩⟩
  · intro E
    exact isStrictlyGE_mappingCone (h₁ • 𝟙 ((complex F).obj E)) 0 0 (-1)
  · intro E
    have := relativeInt_isStrictlyGE F E
    exact isStrictlyGE_mappingCone (h₁ • 𝟙 ((relativeInt F).obj E)) 0 0 (-1)
  · intro E
    change CochainComplex.IsStrictlyGE
      ((((red) ⋙ (res)).obj ((relDeRham R).obj E)).extend (emb)) 0
    infer_instance

/-- Paper: Complete Proposition I.3.5.4.1, p. 106, clause 6, (I.3.5.4.4).
On the small étale site of any smooth R-scheme the reduction map gives
the cofibre of h on derived sections. The three maps of clause 3 induce
isomorphisms from that fibre to derived sections of relative forms.
All sections use bounded below hypercohomology on the affine étale basis.
On forms ℋ acts by q ↦ 1 via the Taylor map and constant coefficient.
The last map uses the canonical comparison with `relDeRhamCoh` in every degree. -/
theorem c6 :
    let C : BP := ⟨crystallineComplex F, (fibre_bounds F).1⟩
    let Z : BP := ⟨crystallineComplex F ⋙ taylorConeStage 1, crystallineSheafModH_bound F 1⟩
    let T : BP := ⟨complex F ⋙ taylorConeStage 1, (fibre_bounds F).2.1⟩
    let N : BP := ⟨relativeInt F ⋙ taylorConeStage 1, (fibre_bounds F).2.2.1⟩
    let Ω : BP := ⟨relDeRham R ⋙ (red) ⋙ (res) ⋙ (extH), (fibre_bounds F).2.2.2⟩
    let p : C ⟶ Z := ObjectProperty.homMk (Functor.whiskerLeft (crystallineComplex F) (coneUnit 1))
    ((etaleComplex f Habiro).obj C).obj = crystallineSheaf F f ∧
    (∃ δ, Triangle.mk (H • 𝟙 ((RG).obj C)) ((RG).map p) δ ∈ distTriang DH) ∧
    IsIso ((RG).map (X := T) (Y := Z) (ObjectProperty.homMk (toCompletedFibre F))) ∧
    IsIso ((RG).map (X := T) (Y := N) (ObjectProperty.homMk (toExpandedFibre F))) ∧
    IsIso ((RG).map (X := N) (Y := Ω) (ObjectProperty.homMk (toForms F))) ∧
    ∀ j : ℤ,
      let u := (constAug R).comp (ground R)
      let D := DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) j
      let e : (ModuleCat.restrictScalars u).obj (relDeRhamCoh f j) ≅ D.obj ((RG).obj Ω) :=
        relCohRestrictIso f (relDeRham R) j u (by
          have : Algebra.Smooth ℤ R := zframe_smooth F
          exact RingHom.flat_algebraMap_iff.mpr inferInstance) flat_habiro
      IsIso (D.map ((RG).map (X := N) (Y := Ω) (ObjectProperty.homMk (toForms F))) ≫ e.inv) := by
  intro C Z T N Ω p
  let b : C ⟶ C := ObjectProperty.homMk (h₁ • 𝟙 (crystallineComplex F))
  have hi {V V' : BP} (u : V ⟶ V') (hu : ∀ E, QuasiIso (u.hom.app E)) :
      IsIso ((RG).map u) := by
    have : IsIso (DerivedCategory.Plus.Q.map ((etaleComplex f Habiro).map u)) :=
      Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso Sh) _
        (etaleComplex_quasiIso f u hu)
    exact (Γ).map_isIso _
  have hf : IsIso ((RG).map (X := N) (Y := Ω) (ObjectProperty.homMk (toForms F))) :=
    hi _ (fun E => (c3 F E).2.2)
  refine ⟨rfl, ?_, hi _ (fun E => (c3 F E).1), hi _ (fun E => (c3 F E).2.1), hf, ?_⟩
  case refine_2 =>
    intro j u D e
    infer_instance
  let P := relChartRings f ⋙ crystallineComplex F
  let V := (presheafComplex upZ).obj P
  let G := sheafify X Habiro
  let U := G.mapHomologicalComplex upZ
  obtain ⟨e, he⟩ := hrc347_flip P
  let v := U.mapIso e ≪≫ mappingCone.mapHomologicalComplexIso (h₁ • 𝟙 V) G
  have hv : ((etaleComplex f Habiro).map p).hom ≫ v.hom =
      mappingCone.inr ((etaleComplex f Habiro).map b).hom := by
    change U.map ((presheafComplex upZ).map (Functor.whiskerLeft P (coneUnit 1))) ≫
      U.map e.hom ≫ _ = _
    erw [← Category.assoc, ← U.map_comp, he]
    exact mappingCone.map_inr _ _
  obtain ⟨δ, hd⟩ := hrc347_triangle ((etaleComplex f Habiro).map b)
    ((etaleComplex f Habiro).map p) v hv
  have hs : (RG).map b = H • 𝟙 ((RG).obj C) := by
    exact (hrc347_scalar f C (h₁)).trans (by rw [pow_one])
  rw [← hs]
  exact ⟨_, (Γ).map_distinguished _ hd⟩

end Scheme

end Fibre

section Witness

/-- The derived completion cannot vanish on a nonzero smooth algebra.
Its Taylor expansion detects the constant class in the expanded nerve.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized. -/
theorem crystalline_nonzero (E : Sm) [Nontrivial E.obj] :
    ¬ IsZero ((crystalline F).obj E) := by
  let Y := (expandedNerve F).obj E
  have hy : Nontrivial (Y.obj ⦋0⦌) := taylorTerm_nontrivial F E ⦋0⦌
  let u := (RelativeAlgebra.κ Habiro).app Y
  have hu : QuasiIso u := RelativeAlgebra.quasiIso_κ_app Habiro Y
  have := taylor_additive
  intro hz
  have ht : IsZero ((taylor F).obj E) := taylorCompletionFunctor.map_isZero hz
  have hm : IsZero ((model F).obj E) :=
    ht.of_iso ((relativeIso F ≪≫ underlyingIso F).app E).symm
  have h₀ := (DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) 0).map_isZero hm
  have hk := h₀.of_iso ((DerivedCategory.homologyFunctorFactors _ 0).app
    (((strict F).obj E).extend (emb))).symm
  have hi : IsIso (homologyMap u 0) := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hu.quasiIsoAt 0)
  exact habiroAlgebra_homology_zero_ne Y hy (hk.of_iso (@asIso _ _ _ _ (homologyMap u 0) hi))

/-- The two directions on the polynomial plane act on the common block
even when the same element occurs as a moving label. In either direction
the derivative sends the base variable to one and the dilation moves it. -/
theorem operators_witness :
    let R₀ := MvPolynomial (Fin 2) ℤ
    let F₀ := ZFrame.polynomial 2
    let E := baseObject R₀
    let g := 𝟙 (Spec (CommRingCat.of R₀))
    Nontrivial (relDeRhamCoh g 0) ∧ ¬ IsZero ((crystalline F₀).obj E) ∧
    ∀ i : Fin 2,
      let t := nervePolynomial F₀ E ⦋0⦌ (MvPolynomial.X i)
      let y := nerveY F₀ E ⦋0⦌ 0 (MvPolynomial.X i)
      t ≠ y ∧ nervePartial F₀ E ⦋0⦌ i t = 1 ∧ nervePartial F₀ E ⦋0⦌ i y = 0 ∧
      nerveShift F₀ E ⦋0⦌ i t ≠ t ∧ nerveShift F₀ E ⦋0⦌ i y = y := by
  intro R₀ F₀ E g
  have : Nontrivial E.obj := inferInstanceAs (Nontrivial R₀)
  refine ⟨relativeSheafLimit_witness.2.2.1, crystalline_nonzero F₀ E, ?_⟩
  intro i t y
  have hty : t ≠ y := (nerveY_ne_nerveBase F₀ E ⦋0⦌ 0 (MvPolynomial.X i)
    ((baseSystem 2).of (MvPolynomial.X i))).symm
  have ht : nervePartial F₀ E ⦋0⦌ i t = 1 := by
    have hx : jacksonPolynomial i (MvPolynomial.X i) = 1 := by
      simpa only [pow_one, Nat.sub_self, pow_zero, qInt_eq_sum, Finset.sum_range_one,
        map_one, mul_one] using jacksonPolynomial_X_pow i 1
    unfold t
    rw [nervePartial_polynomial, hx, map_one]
  refine ⟨hty, ht, nervePartial_Y F₀ E _ _ _ _, ?_, nerveShift_Y F₀ E _ _ _ _⟩
  have : Nontrivial ((RelativeNerve.nerve F₀ E).obj ⦋0⦌) := ⟨t, y, hty⟩
  have ht0 : t ≠ 0 := by
    intro he
    rw [he, map_zero] at ht
    exact zero_ne_one ht
  have hc : nervePolynomial F₀ E ⦋0⦌ (MvPolynomial.C h) =
      algebraMap Habiro ((RelativeNerve.nerve F₀ E).obj ⦋0⦌) H := by
    let := generators_filtered F₀ E
    obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F₀ E)
    rw [nervePolynomial, RingHom.comp_apply, nerveBase_of F₀ V,
      basePolynomial, MvPolynomial.rename_C, coefficient_C]
    exact ((RelativeNerve.inclusion F₀ V).app ⦋0⦌).hom.commutes _
  rw [nerveShift_apply, ht, mul_one, nerveFactor, map_mul, hc, ← Algebra.smul_def]
  intro e
  exact ht0 (RelativeNerve.nerve_regular F₀ E ⦋0⦌ ((add_left_cancel (e.trans (add_zero t).symm)).trans
    (smul_zero H).symm))

/-- The algebra model on the polynomial plane has nonzero underlying object.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized. -/
theorem algebra_witness :
    let R₀ := MvPolynomial (Fin 2) ℤ
    let F₀ := ZFrame.polynomial 2
    let U := ChainAlgebra.evaluation (CommRingCat.of (baseSystem 2).limit) ⋙
      (ModuleCat.restrictScalars (habiroBase 2)).mapHomologicalComplex upZ ⋙ Q
    ∃ M : AlgebraCompletion F₀,
      IAlgebra.IsHomotopyLimitCone (IAlgebra.diagramEquivalences
        (RelativeAlgebra.weakEquivalences (baseSystem 2).limit)
        (smoothAlgebras R₀).FullSubcategory) M.cone ∧
      ¬ IsZero (U.obj (M.algebra.obj (baseObject R₀))) := by
  intro R₀ F₀ U
  obtain ⟨M, hM⟩ := c1 F₀
  exact ⟨M, hM, fun hz =>
    operators_witness.2.1 (hz.of_iso (M.identifies.app (baseObject R₀)).symm)⟩

end Witness

end Masullo.ADII.Scholze.HabiroRelativeComplex
