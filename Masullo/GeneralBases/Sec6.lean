module

public import Masullo.GeneralBases.Sec6c
public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Masullo.GeneralBases.Sec5
import Masullo.GeneralBases.Sec6_Imports

/-! # Global crystalline comparison over a divided power base

The tower is specified on a basis, including the action on coefficient-valued
exact exterior monomials under changes of open, precision, and crystal. Its
limit is taken in complexes of abelian sheaves on the closed scheme. -/

public section
noncomputable section
namespace Masullo.GlobalCris

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct Pointwise
universe u

variable {H : Situation.{u}}

local notation "upN" => ComplexShape.up ℕ

attribute [local instance] HasDerivedCategory.standard

/-- Regard a nonnegative complex as a bounded-below derived object. -/
def toDerivedPlus (C : Type*) [Category* C] [Abelian C] :
    CochainComplex C ℕ ⥤ DerivedCategory.Plus C :=
  (CochainComplex.plus C).lift (ComplexShape.embeddingUpNat.extendFunctor C)
    (fun K ↦ ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE (K.extend ComplexShape.embeddingUpNat) 0)⟩) ⋙ DerivedCategory.Plus.Q

/-- Forgetting the lower bound recovers the extension by zero. -/
theorem toDerivedPlus_obj {D : Type*} [Category* D] [Abelian D]
    (K : CochainComplex D ℕ) :
    DerivedCategory.Plus.ι.obj ((toDerivedPlus D).obj K) =
      DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat) := by rfl

/-- Paper: GB §6.2, p. 33. The underlying abelian coefficient sheaf, lifted
one universe to admit limits over the affine basis of the crystalline site. -/
theorem lifted_isSheaf (F : Crystal H) :
    Presheaf.IsSheaf (zariski H)
      (((coefficients H).obj F).presheaf ⋙ AddCommGrpCat.uliftFunctor.{u+1}) := by
  exact Presheaf.isSheaf_comp_of_isSheaf _ _ _ (coefficients_isCrystal F).1.1

/-- Paper: GB §6.2, p. 33. Underlying abelian sheaves of crystalline modules. -/
def abelianCoefficients (H : Situation.{u}) :
    Crystal H ⥤ Sheaf (zariski H) AddCommGrpCat.{u+1} where
  obj F := ⟨_, lifted_isSheaf F⟩
  map v := ⟨Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map ((coefficients H).map v)) _⟩

/-- The crystalline Zariski topology admits abelian sheafification in the
universe of diagrams on the site. -/
theorem hasSheafify (H : Situation.{u}) :
    HasSheafify (zariski H) AddCommGrpCat.{u+1} := by
  infer_instance

attribute [local instance] hasSheafify

/-- Abelian sheaves on the crystalline site have enough injectives. -/
theorem enoughInjectives (H : Situation.{u}) :
    EnoughInjectives (Sheaf (zariski H) AddCommGrpCat.{u+1}) := by
  have : IsGrothendieckAbelian.{u+1} (Sheaf (zariski H) AddCommGrpCat.{u+1}) := {}
  infer_instance

/-- Abelian sheaves on the Zariski site have enough injectives. -/
theorem zarEnoughInjectives (X : Scheme.{u}) : EnoughInjectives (TopCat.Sheaf AddCommGrpCat.{u} X.carrier) := by
  have : IsGrothendieckAbelian.{u} (TopCat.Sheaf AddCommGrpCat.{u} X.carrier) := {}
  infer_instance

attribute [local instance] enoughInjectives zarEnoughInjectives
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

/-- Paper: GB Theorem 6.2.1, p. 32. Derived global sections of the crystalline
coefficient sheaf in degree zero. -/
def crystallineSections (H : Situation.{u}) :=
  abelianCoefficients H ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
    (sheafToPresheaf (zariski H) AddCommGrpCat.{u+1} ⋙ lim).rightDerivedFunctorPlus

/-- Paper: GB Theorem 6.2.1, p. 32. Zariski hypercohomology of a nonnegative
complex on X in the common universe of abelian groups. -/
def zariskiSections (X : Scheme.{u}) :=
  toDerivedPlus (TopCat.Sheaf AddCommGrpCat.{u} X.carrier) ⋙ (sectionsOn X ⊤).rightDerivedFunctorPlus ⋙
    AddCommGrpCat.uliftFunctor.{u+1,u}.rightDerivedFunctorPlus

section

private def selfChart [Smooth H.f] (c : Chart H) : EmbeddedChart (selfEmbedding H) := by
  let hsm : Algebra.Smooth c.A c.base.R := H.f.smooth_appLE c.V.2 c.U.2 c.over
  let P : CrystalPresentation c.base := {
    P := c.base.R, π := AlgHom.id _ _, surjective := Function.surjective_id }
  refine {
    toChart := c, P := P, ambient := c.U.2.fromSpec,
    ambientOpen := IsAffineOpen.isOpenImmersion_fromSpec _,
    overBase := (IsAffineOpen.SpecMap_appLE_fromSpec H.f c.V.2 c.U.2 c.over).symm,
    finiteType := inferInstance, square := ?_ }
  have hfst : Spec.map (CommRingCat.ofHom P.π.toRingHom) = 𝟙 _ :=
    Spec.map_id (CommRingCat.of c.base.R)
  have : IsIso (Spec.map (CommRingCat.ofHom P.π.toRingHom)) := by rw [hfst]; infer_instance
  have : IsIso (selfEmbedding H).j := inferInstanceAs (IsIso (𝟙 H.X))
  exact IsPullback.of_horiz_isIso ⟨by rw [hfst]; exact (Category.id_comp c.U.2.fromSpec).trans (Category.comp_id _).symm⟩

open TopologicalSpace

private local instance chartPreorder (H : Situation.{u}) : Preorder (Chart H) where
  le a b := a.U.1 ≤ b.U.1 ∧ a.V.1 ≤ b.V.1
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.trans g.2⟩

private def smoothBasis (H : Situation.{u}) : Chart H ⥤ H.X.Opens where
  obj c := c.U.1
  map f := homOfLE (leOfHom f).1

private theorem chartAround (x : H.X) (U : H.X.Opens) (V : H.S.scheme.Opens)
    (hx : x ∈ U) (hf : H.f x ∈ V) :
    ∃ c : Chart H, x ∈ c.U.1 ∧ c.U.1 ≤ U ∧ c.V.1 ≤ V := by
  obtain ⟨W, hW, hw, he⟩ := exists_isAffineOpen_mem_and_subset hf
  obtain ⟨T, hT, ht, hd⟩ := exists_isAffineOpen_mem_and_subset
    (U := U ⊓ H.f ⁻¹ᵁ W) (x := x) ⟨hx, hw⟩
  exact ⟨⟨⟨W, hW⟩, ⟨T, hT⟩, hd.trans inf_le_right⟩, ht, hd.trans inf_le_left, he⟩

private local instance smoothDense (H : Situation.{u}) :
    (smoothBasis H).IsCoverDense (Opens.grothendieckTopology H.X.carrier) where
  is_cover U x hx := by
    obtain ⟨c, hc, h, _⟩ := chartAround (H := H) x U ⊤ hx trivial
    exact ⟨_, homOfLE h, ⟨⟨c, 𝟙 _, homOfLE h, Category.id_comp _⟩⟩, hc⟩

private local instance smoothFull (H : Situation.{u}) :
    (smoothBasis H).IsLocallyFull (Opens.grothendieckTopology H.X.carrier) where
  functorPushforward_imageSieve_mem {a b} f x hx := by
    obtain ⟨c, hc, h, hv⟩ := chartAround (H := H) x a.U.1 (a.V.1 ⊓ b.V.1)
      hx ⟨a.over hx, b.over (leOfHom f hx)⟩
    let g : c ⟶ a := homOfLE ⟨h, hv.trans inf_le_left⟩
    let i : c ⟶ b := homOfLE ⟨h.trans (leOfHom f), hv.trans inf_le_right⟩
    exact ⟨_, (smoothBasis H).map g, ⟨c, g, 𝟙 _, ⟨i, rfl⟩, (Category.id_comp _).symm⟩, hc⟩

private theorem smooth_ext {V : Type*} [Category* V] {P Q : TopCat.Sheaf V H.X.carrier}
    {f g : P ⟶ Q} (h : ∀ c : Chart H, f.hom.app (op c.U.1) = g.hom.app (op c.U.1)) : f = g := by
  apply Sheaf.hom_ext
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := smoothBasis H) (ℱ' := Q)).symm.injective
  exact NatTrans.ext (funext fun c ↦ h c.unop)

/-- Glue a degreewise comparison and the commutation squares for the differentials
on the basis of affine pairs. -/
private theorem glueComparison {V : Type*} [Category* V] [HasZeroMorphisms V]
    (P Q : CochainComplex (TopCat.Sheaf V H.X.carrier) ℕ)
    (e : ∀ (c : Chart H) (k : ℕ), (P.X k).obj.obj (op c.U.1) ≅ (Q.X k).obj.obj (op c.U.1))
    (hn : ∀ {a b : Chart H} (f : a ⟶ b) (k : ℕ),
      (P.X k).obj.map ((smoothBasis H).map f).op ≫ (e a k).hom =
        (e b k).hom ≫ (Q.X k).obj.map ((smoothBasis H).map f).op)
    (hd : ∀ (c : Chart H) i j, (e c i).hom ≫ (Q.d i j).hom.app (op c.U.1) =
      (P.d i j).hom.app (op c.U.1) ≫ (e c j).hom) :
    ∃ t : P ≅ Q, ∀ c : Chart H, ∀ k, (t.hom.f k).hom.app (op c.U.1) = (e c k).hom := by
  let r (k : ℕ) : (smoothBasis H).op ⋙ (P.X k).obj ≅ (smoothBasis H).op ⋙ (Q.X k).obj :=
    NatIso.ofComponents (fun a ↦ e a.unop k) (fun f ↦ hn f.unop k)
  let v (k : ℕ) : P.X k ≅ Q.X k :=
    Functor.IsCoverDense.sheafIso (G := smoothBasis H) (r k)
  have h (c : Chart H) (k : ℕ) : (v k).hom.hom.app (op c.U.1) = (e c k).hom :=
    NatTrans.congr_app (Functor.IsCoverDense.sheafHom_restrict_eq (G := smoothBasis H)
      (ℱ' := Q.X k) (r k).hom) (op c)
  refine ⟨HomologicalComplex.Hom.isoOfComponents v ?_, h⟩
  intro i j _
  apply smooth_ext (H := H)
  intro c
  change (v i).hom.hom.app _ ≫ (Q.d i j).hom.app _ =
    (P.d i j).hom.app _ ≫ (v j).hom.hom.app _
  rw [h, h]
  exact hd c i j

private def constTowerIso {V : Type*} [Category* V] (T : ℕᵒᵖ ⥤ V)
    (h : ∀ n : ℕ, IsIso (T.map (homOfLE (Nat.zero_le n)).op)) :
    T ≅ (Functor.const _).obj (T.obj (op 0)) :=
  NatIso.ofComponents (fun i ↦ asIso (T.map (homOfLE (Nat.zero_le i.unop)).op)) (by
    intro i j f
    dsimp only [asIso_hom, Functor.const_obj_map]
    exact (T.map_comp f (homOfLE (Nat.zero_le j.unop)).op).symm.trans
      (Category.comp_id (T.map (homOfLE (Nat.zero_le i.unop)).op)).symm)

private def stableLimit {V : Type*} [Category* V] [HasLimitsOfShape ℕᵒᵖ V]
    (T : ℕᵒᵖ ⥤ V) (h : ∀ n : ℕ, IsIso (T.map (homOfLE (Nat.zero_le n)).op)) :
    limit T ≅ T.obj (op 0) :=
  lim.mapIso (constTowerIso T h) ≪≫
    (limit.isLimit _).conePointUniqueUpToIso (isLimitConstCone ℕᵒᵖ (T.obj (op 0)))

variable [Smooth H.f] {M : H.X.Modules} {conn : ZariskiConnection M}
  {F : Crystal H} (e : Association F M conn) (D : TensorTower (selfEmbedding H))
  (K : TwistedDeRham conn)

private def atZero (e : Association F M conn) (D : TensorTower (selfEmbedding H))
    (K : TwistedDeRham conn) (c : Chart H) :=
  D.chartIso F (selfChart c) 0 ≪≫ (e.localIso (selfChart c) K).choose

private theorem atZero_read (c : Chart H) (k : ℕ) (m) (z : Fin k → ((selfChart c).P.fiber 0).B) :
    let a := selfChart c
    let x := (D.chartIso F a 0).inv.f k (localForm F a 0 k m z)
    (atZero e D K c).hom.f k x = (K.sections c k).symm
      (c.monomial M (e.value a m) ((a.P.fiber 0).augmentation ∘ z)) := by
  intro a x
  have h := (e.localIso a K).choose_spec k m z
  have hh := (K.sections c k).toEquiv.eq_symm_apply.mpr h
  let v := HomologicalComplex.Hom.isoApp (D.chartIso F a 0) k
  exact (congrArg ((e.localIso a K).choose.hom.f k)
    (ConcreteCategory.congr_hom v.inv_hom_id (localForm F a 0 k m z))).trans hh

private theorem atZero_natural {a b : Chart H} (f : a ⟶ b) (k : ℕ) :
    let P := ((D.diagram.obj F).obj (op 0)).X k
    P.obj.map ((smoothBasis H).map f).op ≫ (atZero e D K a).hom.f k =
      (atZero e D K b).hom.f k ≫ (K.complex.X k).obj.map ((smoothBasis H).map f).op := by
  intro P
  let x := selfChart a
  let y := selfChart b
  have hu : a.U.1 ≤ b.U.1 := (leOfHom f).1
  have hy : x.ambient.opensRange ≤ y.ambient.opensRange := by
    have : IsOpenImmersion a.U.2.fromSpec := a.U.2.isOpenImmersion_fromSpec
    have : IsOpenImmersion b.U.2.fromSpec := b.U.2.isOpenImmersion_fromSpec
    change a.U.2.fromSpec.opensRange ≤ b.U.2.fromSpec.opensRange
    rw [a.U.2.opensRange_fromSpec, b.U.2.opensRange_fromSpec]
    exact hu
  obtain ⟨g, hg⟩ := (existsUnique_levelRestriction x y (leOfHom f).2 hy 0 0 le_rfl).exists
  let v := HomologicalComplex.Hom.isoApp (D.chartIso F y 0) k
  apply (cancel_epi v.inv).mp
  apply AddCommGrpCat.hom_ext
  apply localComplex_addHom_ext
  intro m z
  let n := ((coefficients H).obj F).map g.op m
  let w := (D.chartIso F y 0).inv.f k (localForm F y 0 k m z)
  let w' := (D.chartIso F x 0).inv.f k (localForm F x 0 k n (g.ring ∘ z))
  have h : P.obj.map (homOfLE hu).op w = w' := by
    have ht := D.laws.restrict_form F x y (le_refl 0) g hg k m z
    let i := HomologicalComplex.Hom.isoApp (D.chartIso F x 0) k
    have hid := congrArg (fun q ↦ ((HomologicalComplex.Hom.f q k).hom.app (op y.U.1)) w)
      ((D.diagram.obj F).map_id (op 0))
    have hv : i.hom (P.obj.map (homOfLE hu).op w) = localForm F x 0 k n (g.ring ∘ z) :=
      (congrArg i.hom (congrArg (P.obj.map (homOfLE hu).op) hid.symm)).trans ht
    exact (ConcreteCategory.congr_hom i.hom_inv_id _).symm.trans (congrArg i.inv hv)
  change (atZero e D K a).hom.f k (P.obj.map (homOfLE hu).op w) =
    (K.complex.X k).obj.map (homOfLE hu).op ((atZero e D K b).hom.f k w)
  rw [h]
  refine (atZero_read e D K a k n (g.ring ∘ z)).trans ?_
  refine Eq.trans ?_ (congrArg ((K.complex.X k).obj.map (homOfLE hu).op)
    (atZero_read e D K b k m z)).symm
  apply (K.sections a k).injective
  rw [AddEquiv.apply_symm_apply]
  exact (congrArg₂ (a.monomial M (k := k)) (e.laws.restrict g m)
    (funext fun i ↦ g.aug_comm (z i))).trans
      (K.laws.restrict (a := a) (b := b) hu (leOfHom f).2 k (e.value y m)
        ((y.P.fiber 0).augmentation ∘ z)).symm

private theorem atZero_iso :
    ∃ t : (D.diagram.obj F).obj (op 0) ≅ K.complex,
      ∀ c : Chart H, ∀ k, (t.hom.f k).hom.app (op c.U.1) = (atZero e D K c).hom.f k :=
  glueComparison (H := H) _ _ (fun c k ↦ HomologicalComplex.Hom.isoApp (atZero e D K c) k)
    (fun f k ↦ atZero_natural e D K f k) (fun c i j ↦ (atZero e D K c).hom.comm i j)

end

section

universe v
open HomologicalComplex Pretriangulated
variable {R : Type*} [CommRing R] {V : Type*} [Category* V] [Abelian V]

private def ScalarLaws {B : Type*} [Category* B] [Preadditive B] {X : B} (a : R → (X ⟶ X)) : Prop :=
  a 1 = 𝟙 X ∧ (∀ r s, a (r + s) = a r + a s) ∧ (∀ r s, a (r * s) = a s ≫ a r)

private def FiniteAction {X : V} (Z : V ⥤ AddCommGrpCat.{v}) (a : R → (X ⟶ X)) : Prop :=
  ∃ _act : Module R (Z.obj X), (∀ r, ∀ m : Z.obj X, Z.map (a r) m = r • m) ∧
    Module.Finite R (Z.obj X)

private theorem finiteAction_of_iso [IsNoetherianRing R] {X Y : V}
    (Z : V ⥤ AddCommGrpCat.{v}) {a : R → (X ⟶ X)} {b : R → (Y ⟶ Y)}
    (e : X ≅ Y) (he : ∀ r, a r ≫ e.hom = e.hom ≫ b r) (h : FiniteAction Z a) :
    FiniteAction Z b := by
  obtain ⟨act, ha, hf⟩ := h
  let q := (Z.mapIso e).symm.addCommGroupIsoToAddEquiv
  let := q.module R
  refine ⟨q.module R, fun r m ↦ ?_, Module.Finite.equiv (q.linearEquiv R).symm⟩
  apply q.injective
  have hv : b r ≫ e.inv = e.inv ≫ a r := by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, he, e.inv_hom_id,
      Category.comp_id, e.inv_hom_id_assoc]
  have hw := (Z.map_comp _ _).symm.trans ((congrArg Z.map hv).trans (Z.map_comp _ _))
  exact (ConcreteCategory.congr_hom hw m).trans
    ((ha r (q m)).trans ((q.linearEquiv R).map_smul r m).symm)

private theorem finite_middle [IsNoetherianRing R] {X Y T : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T] [Module R X] [Module R Y] [Module R T]
    [Module.Finite R X] [Module.Finite R T] (f : X →ₗ[R] Y) (g : Y →ₗ[R] T)
    (h : Function.Exact f g) : Module.Finite R Y := by
  apply Module.Finite.of_exact (f := f) (g := g.rangeRestrict) _ (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
  intro y
  exact (show g.rangeRestrict y = 0 ↔ g y = 0 from Subtype.ext_iff).trans (h y)

private theorem finiteAction_exact [IsNoetherianRing R] (Z : V ⥤ AddCommGrpCat.{v}) [Z.Additive]
    (S : ShortComplex V) (h : (S.map Z).Exact)
    {a : R → (S.X₁ ⟶ S.X₁)} {b : R → (S.X₂ ⟶ S.X₂)} {c : R → (S.X₃ ⟶ S.X₃)}
    (hb : ScalarLaws b) (hf : ∀ r, a r ≫ S.f = S.f ≫ b r) (hg : ∀ r, b r ≫ S.g = S.g ≫ c r)
    (ha : FiniteAction Z a) (hc : FiniteAction Z c) : FiniteAction Z b := by
  obtain ⟨act₁, h₁, fin₁⟩ := ha
  obtain ⟨act₃, h₃, fin₃⟩ := hc
  let : SMul R (Z.obj S.X₂) := ⟨fun r y ↦ Z.map (b r) y⟩
  let act : Module R (Z.obj S.X₂) := Module.ofMinimalAxioms
    (fun r x y ↦ map_add (Z.map (b r)).hom x y)
    (fun r s x ↦ ConcreteCategory.congr_hom
      ((congrArg Z.map (hb.2.1 r s)).trans Z.map_add) x)
    (fun r s x ↦ ConcreteCategory.congr_hom
      ((congrArg Z.map (hb.2.2 r s)).trans (Z.map_comp _ _)) x)
    (fun x ↦ ConcreteCategory.congr_hom ((congrArg Z.map hb.1).trans (Z.map_id _)) x)
  let F : Z.obj S.X₁ →ₗ[R] Z.obj S.X₂ :=
    { (Z.map S.f).hom with
      map_smul' := fun r m ↦ by
        rw [← h₁]
        exact ConcreteCategory.congr_hom ((Z.map_comp _ _).symm.trans
          ((congrArg Z.map (hf r)).trans (Z.map_comp _ _))) m }
  let G : Z.obj S.X₂ →ₗ[R] Z.obj S.X₃ :=
    { (Z.map S.g).hom with
      map_smul' := fun r m ↦ by
        rw [RingHom.id_apply, ← h₃]
        exact ConcreteCategory.congr_hom ((Z.map_comp _ _).symm.trans
          ((congrArg Z.map (hg r)).trans (Z.map_comp _ _))) m }
  exact ⟨act, fun _ _ ↦ rfl, finite_middle F G ((S.map Z).ab_exact_iff_function_exact.mp h)⟩

private theorem cokernel_action {X Y : V} (f : X ⟶ Y) (a : R → (X ⟶ X)) (b : R → (Y ⟶ Y))
    (hb : ScalarLaws b) (hf : ∀ r, a r ≫ f = f ≫ b r) :
    ∃ c : R → (cokernel f ⟶ cokernel f), ScalarLaws c ∧
      ∀ r, b r ≫ cokernel.π f = cokernel.π f ≫ c r := by
  let c := fun r ↦ cokernel.map f f (a r) (b r) (hf r)
  have h (r) : cokernel.π f ≫ c r = b r ≫ cokernel.π f := cokernel.π_desc _ _ _
  refine ⟨c, ⟨?_, ?_, ?_⟩, fun r ↦ (h r).symm⟩
  · rw [← cancel_epi (cokernel.π f), h, hb.1, Category.id_comp, Category.comp_id]
  · intro r s
    rw [← cancel_epi (cokernel.π f), h, hb.2.1, Preadditive.add_comp, Preadditive.comp_add, h, h]
  · intro r s
    rw [← cancel_epi (cokernel.π f), h, hb.2.2, ← Category.assoc (cokernel.π f), h,
      Category.assoc, Category.assoc, h]
end

section

private local instance derivedPlusAdditive {V : Type*} [Category* V] [Abelian V] : (toDerivedPlus V).Additive where
  map_add := by
    intro X Y f g
    apply DerivedCategory.Plus.ι.map_injective
    change DerivedCategory.Q.map ((ComplexShape.embeddingUpNat.extendFunctor V).map (f + g)) = _
    rw [Functor.map_add, Functor.map_add, Functor.map_add]
    rfl

section

open HomologicalComplex Pretriangulated

variable {V A : Type*} [Category* V] [Abelian V] [Category* A] [Abelian A]

local notation "emb" => ComplexShape.embeddingUpNat

private theorem extend_shortExact (S : ShortComplex (CochainComplex V ℕ)) (h : S.ShortExact) :
    (S.map ((emb).extendFunctor V)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  cases i with
  | ofNat n =>
    let e := (emb).extendFunctorCompEvalIso V (i := n) (i' := (n : ℤ)) rfl
    exact (ShortComplex.shortExact_iff_of_iso (ShortComplex.isoMk
      (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
      (e.hom.naturality S.f).symm (e.hom.naturality S.g).symm)).2
        ((shortExact_iff_degreewise_shortExact S).1 h n)
  | negSucc n =>
    have hz (K : CochainComplex V ℕ) : IsZero ((K.extend emb).X (.negSucc n)) :=
      K.isZero_extend_X emb _ (fun j ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hz S.X₂))
      ⟨fun _ _ _ ↦ (hz S.X₁).eq_of_tgt _ _⟩ ⟨fun _ _ _ ↦ (hz S.X₃).eq_of_src _ _⟩

private theorem hyper_sequence (F : DerivedCategory.Plus V ⥤ A) [F.IsHomological]
    (S : ShortComplex (CochainComplex V ℕ)) (h : S.ShortExact) :
    (S.map (toDerivedPlus V ⋙ F)).Exact := by
  let T := toDerivedPlus V
  let j := DerivedCategory.Plus.ι (C := V)
  let δ : j.obj (T.obj S.X₃) ⟶ (j.obj (T.obj S.X₁))⟦(1 : ℤ)⟧ :=
    DerivedCategory.triangleOfSESδ (extend_shortExact S h)
  let e := (j.commShiftIso (1 : ℤ)).app (T.obj S.X₁)
  let b : T.obj S.X₃ ⟶ (T.obj S.X₁)⟦(1 : ℤ)⟧ := j.preimage (δ ≫ e.inv)
  let t := Triangle.mk (T.map S.f) (T.map S.g) b
  have ht : t ∈ distTriang (DerivedCategory.Plus V) := by
    apply (j.map_distinguished_iff t).1
    refine isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished
      (extend_shortExact S h)) _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · change (j.map (j.preimage (δ ≫ e.inv)) ≫ e.hom) ≫
        (shiftFunctor _ (1 : ℤ)).map (𝟙 (j.obj (T.obj S.X₁))) = 𝟙 _ ≫ δ
      rw [CategoryTheory.Functor.map_id]
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      have he : j.map b = δ ≫ e.inv := j.map_preimage _
      exact (congrArg (· ≫ e.hom) he).trans ((Category.assoc _ _ _).trans
        ((congrArg (δ ≫ ·) e.inv_hom_id).trans (Category.comp_id _)))
  exact F.map_distinguished_exact t ht

private theorem hyper_exact (F : DerivedCategory.Plus V ⥤ A) [F.IsHomological]
    (S : ShortComplex (CochainComplex V ℕ)) (h : S.ShortExact)
    (h₁ : IsZero (F.obj ((toDerivedPlus V).obj S.X₁)))
    (h₃ : IsZero (F.obj ((toDerivedPlus V).obj S.X₃))) :
    IsZero (F.obj ((toDerivedPlus V).obj S.X₂)) := by
  exact (hyper_sequence F S h).isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- Peel off the last nonzero term of a bounded complex and use the long
exact sequence at the middle term, inductively down to the zero complex. -/
private theorem hyper_bounded (F : DerivedCategory.Plus V ⥤ A) [F.IsHomological]
    (b : ℕ) (K : CochainComplex V ℕ)
    (hz : ∀ n, b ≤ n → IsZero (K.X n))
    (ht : ∀ n, n < b → IsZero (F.obj ((toDerivedPlus V).obj ((single V upN n).obj (K.X n))))) :
    IsZero (F.obj ((toDerivedPlus V).obj K)) := by
  induction b generalizing K with
  | zero =>
    have h : IsZero K := by
      rw [IsZero.iff_id_eq_zero]
      exact HomologicalComplex.hom_ext _ _ (fun i ↦ (hz i (Nat.zero_le _)).eq_of_src _ _)
    apply F.map_isZero
    rw [IsZero.iff_id_eq_zero, ← (toDerivedPlus V).map_id, h.eq_of_src (𝟙 K) 0]
    apply DerivedCategory.Plus.ι.map_injective
    change DerivedCategory.Q.map (((emb).extendFunctor V).map (0 : K ⟶ K)) = _
    simp only [Functor.map_zero]
    rfl
  | succ b ih =>
    let f := mkHomFromSingle (K := K) (j := b) (𝟙 (K.X b))
      (fun j hj ↦ (hz j (le_of_eq hj)).eq_of_tgt _ _)
    have hfb : IsIso (f.f b) := by
      dsimp only [f]
      rw [mkHomFromSingle_f]
      infer_instance
    have hmono : Mono f := by
      apply mono_of_mono_f
      intro n
      by_cases he : n = b
      · subst n
        infer_instance
      exact ⟨fun _ _ _ ↦ (isZero_single_obj_X upN b (K.X b) n he).eq_of_tgt _ _⟩
    let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (S.exact_of_g_is_cokernel (cokernelIsCokernel f)) hmono (by dsimp [S]; infer_instance)
    have hs := (shortExact_iff_degreewise_shortExact S).1 hS
    have hπ (n) (h : n ≠ b) : IsIso (S.g.f n) :=
      (hs n).isIso_g_iff.2 (isZero_single_obj_X upN b _ n h)
    apply hyper_exact F S hS (ht b (Nat.lt_succ_self b))
    apply ih
    · intro n hn
      rcases hn.eq_or_lt with rfl | hn
      · exact (hs _).isIso_f_iff.1 hfb
      have := hπ n hn.ne'
      exact (hz n hn).of_iso (asIso (S.g.f n)).symm
    · intro n hn
      have := hπ n hn.ne
      exact (ht n (Nat.lt_succ_of_lt hn)).of_iso
        (F.mapIso ((toDerivedPlus V).mapIso ((single V upN n).mapIso (asIso (S.g.f n)).symm)))

end

section
universe v
open HomologicalComplex
variable {R : Type*} [CommRing R] {V : Type*} [Category* V] [Abelian V]
private theorem finiteAction_zero {X : V} (Z : V ⥤ AddCommGrpCat.{v}) (a : R → (X ⟶ X))
    (h : IsZero (Z.obj X)) : FiniteAction Z a := by
  have := AddCommGrpCat.subsingleton_of_isZero h
  let : SMul R (Z.obj X) := ⟨fun _ _ ↦ 0⟩
  let act : Module R (Z.obj X) := Module.ofMinimalAxioms (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ Subsingleton.elim _ _)
  exact ⟨act, fun _ _ ↦ Subsingleton.elim _ _, inferInstance⟩

/-- A scalar action on a bounded complex induces a finite module if its
restrictions to all the single terms do. -/
private theorem hyper_finite [IsNoetherianRing R]
    (F : DerivedCategory.Plus V ⥤ AddCommGrpCat.{v}) [F.IsHomological]
    (b : ℕ) (K : CochainComplex V ℕ) (a : R → (K ⟶ K)) (ha : ScalarLaws a)
    (hz : ∀ n, b ≤ n → IsZero (K.X n))
    (ht : ∀ n, n < b → FiniteAction (toDerivedPlus V ⋙ F)
      (fun r ↦ (single V upN n).map ((a r).f n))) : FiniteAction (toDerivedPlus V ⋙ F) a := by
  induction b generalizing K with
  | zero =>
    have h : IsZero K := by
      rw [IsZero.iff_id_eq_zero]
      exact HomologicalComplex.hom_ext _ _ (fun i ↦ (hz i (Nat.zero_le _)).eq_of_src _ _)
    exact finiteAction_zero _ _ ((toDerivedPlus V ⋙ F).map_isZero h)
  | succ b ih =>
    let f := mkHomFromSingle (K := K) (j := b) (𝟙 (K.X b))
      (fun j hj ↦ (hz j (le_of_eq hj)).eq_of_tgt _ _)
    have hfb : IsIso (f.f b) := by
      dsimp only [f]
      rw [mkHomFromSingle_f]
      infer_instance
    have hmono : Mono f := by
      apply mono_of_mono_f
      intro n
      by_cases he : n = b
      · subst n
        infer_instance
      exact ⟨fun _ _ _ ↦ (isZero_single_obj_X upN b (K.X b) n he).eq_of_tgt _ _⟩
    let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (S.exact_of_g_is_cokernel (cokernelIsCokernel f)) hmono (by dsimp [S]; infer_instance)
    have hs := (shortExact_iff_degreewise_shortExact S).1 hS
    have hπ (n) (h : n ≠ b) : IsIso (S.g.f n) :=
      (hs n).isIso_g_iff.2 (isZero_single_obj_X upN b _ n h)
    let a₁ := fun r ↦ (single V upN b).map ((a r).f b)
    have hf (r) : a₁ r ≫ f = f ≫ a r := by
      apply from_single_hom_ext
      simp only [a₁, f, comp_f, single_map_f_self, mkHomFromSingle_f, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    obtain ⟨c, hc, hg⟩ := cokernel_action f a₁ a ha hf
    refine finiteAction_exact _ S (hyper_sequence F S hS) ha hf hg (ht b (Nat.lt_succ_self b)) ?_
    apply ih S.X₃ c hc
    · intro n hn
      rcases hn.eq_or_lt with rfl | hn
      · exact (hs _).isIso_f_iff.1 hfb
      have := hπ n hn.ne'
      exact (hz n hn).of_iso (asIso (S.g.f n)).symm
    · intro n hn
      have := hπ n hn.ne
      refine finiteAction_of_iso _ ((single V upN n).mapIso (asIso (S.g.f n))) ?_
        (ht n (Nat.lt_succ_of_lt hn))
      intro r
      have e : (a r).f n ≫ S.g.f n = S.g.f n ≫ (c r).f n := congrArg (fun z ↦ z.f n) (hg r)
      exact ((single V upN n).map_comp _ _).symm.trans
        ((congrArg (single V upN n).map e).trans ((single V upN n).map_comp _ _))

end

end

section

private theorem stableLimit_hom {V : Type*} [Category* V] [HasLimitsOfShape ℕᵒᵖ V]
    (T : ℕᵒᵖ ⥤ V) (h : ∀ n : ℕ, IsIso (T.map (homOfLE (Nat.zero_le n)).op)) :
    (stableLimit T h).hom = limit.π T (op 0) := by
  let e := constTowerIso T h
  let t := (limit.isLimit _).conePointUniqueUpToIso (isLimitConstCone ℕᵒᵖ (T.obj (op 0)))
  have ht : t.hom = limit.π ((Functor.const _).obj (T.obj (op 0))) (op 0) :=
    (Category.comp_id t.hom).symm.trans (IsLimit.conePointUniqueUpToIso_hom_comp
      (limit.isLimit _) (isLimitConstCone ℕᵒᵖ (T.obj (op 0))) (op 0))
  change limMap e.hom ≫ t.hom = _
  rw [ht, limMap_π]
  exact limit.w T (homOfLE (Nat.zero_le 0)).op

private def baseScalar (T : Object H) (a : Γ(H.S.scheme, ⊤)) : (rings H).obj (op T) :=
  algebraMap T.chart.A T.D.B (H.S.scheme.presheaf.map (homOfLE le_top).op a)

private theorem scalarEnd (F : Crystal H) (a : Γ(H.S.scheme, ⊤)) :
    ∃ v : F ⟶ F, ∀ (T : Object H) (m : ((coefficients H).obj F).obj (op T)),
      ((coefficients H).map v).app (op T) m = baseScalar T a • m := by
  have : (coefficients H).Full := coefficients_full H
  let L := (coefficients H).obj F
  have hs {T U : Object H} (f : T ⟶ U) :
      (rings H).map f.op (baseScalar U a) = baseScalar T a :=
    (f.base_comm _).trans (congrArg (algebraMap T.chart.A T.D.B)
      (ConcreteCategory.congr_hom (H.S.scheme.presheaf.map_comp
        (homOfLE (show U.chart.V.1 ≤ ⊤ from le_top)).op (homOfLE f.baseLE).op) a).symm)
  let v : L ⟶ L := {
    app := fun T ↦ ModuleCat.ofHom {
      toFun := fun x ↦ baseScalar T.unop a • x
      map_add' := smul_add _
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, ← mul_smul, ← mul_smul]
        exact congrArg (fun s : (rings H).obj T ↦ s • x)
          (mul_comm (show T.unop.D.B from baseScalar T.unop a) r) }
    naturality := fun {U T} f ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      exact ((L.map_smul f (baseScalar U.unop a) m).trans
        (congrArg (fun s : (rings H).obj T ↦ s • (show L.obj T from L.map f m)) (hs f.unop))).symm }
  obtain ⟨g, hg⟩ := (coefficients H).map_surjective v
  exact ⟨g, fun T m ↦ by rw [hg]; rfl⟩

private def ActsOnForms {M : H.X.Modules} {conn : ZariskiConnection M} (K : TwistedDeRham conn)
    (r : Γ(H.S.scheme, ⊤)) (w : K.complex ⟶ K.complex) : Prop :=
  ∀ (c : Chart H) (k : ℕ) (m : c.sections M) (z : Fin k → c.base.R),
    let b := algebraMap c.A c.base.R (H.S.scheme.presheaf.map (homOfLE le_top).op r)
    (w.f k).hom.app (op c.U.1) ((K.sections c k).symm (c.monomial M m z)) =
      (K.sections c k).symm (c.monomial M (b • m) z)

private theorem atZero_scalar [Smooth H.f] {M : H.X.Modules} {conn : ZariskiConnection M}
    {F : Crystal H} (e : Association F M conn) (D : TensorTower (selfEmbedding H))
    (K : TwistedDeRham conn) (t : (D.diagram.obj F).obj (op 0) ≅ K.complex)
    (ht : ∀ c : Chart H, ∀ k, (t.hom.f k).hom.app (op c.U.1) = (atZero e D K c).hom.f k)
    (r : Γ(H.S.scheme, ⊤)) (v : F ⟶ F)
    (hv : ∀ (T : Object H) (m : ((coefficients H).obj F).obj (op T)),
      ((coefficients H).map v).app (op T) m = baseScalar T r • m) :
    ActsOnForms K r (t.inv ≫ (D.diagram.map v).app (op 0) ≫ t.hom) := by
  intro c k m z b
  let d := selfChart c
  let T := d.P.fiber 0
  obtain ⟨m', hm⟩ := (e.value d).surjective m
  choose z' hz using fun i ↦ T.surjective (z i)
  let w := HomologicalComplex.Hom.isoApp (D.chartIso F d 0) k
  let x (n) := w.inv (localForm F d 0 k n z')
  let j := (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op c.U.1)).mapIso
    (HomologicalComplex.Hom.isoApp t k)
  have read (n) : j.hom (x n) =
      (K.sections c k).symm (c.monomial M (e.value d n) z) :=
    (ConcreteCategory.congr_hom (ht c k) (x n)).trans ((atZero_read e D K c k n z').trans
      (congrArg (fun u ↦ (K.sections c k).symm (c.monomial M (e.value d n) u)) (funext hz)))
  let n := ((coefficients H).map v).app (op (d.level 0)) m'
  have he : e.value d n = b • m := by
    dsimp only [n]
    rw [hv]
    exact (e.laws.scalar d _ m').trans (congrArg₂ (fun a : c.base.R ↦ fun y : c.sections M ↦ a • y)
      (T.augmentation.commutes _) hm)
  let f := (((D.diagram.map v).app (op 0)).f k).hom.app (op c.U.1)
  have hf : f (x m') = x n :=
    (ConcreteCategory.congr_hom w.hom_inv_id (f (x m'))).symm.trans
      (congrArg w.inv (D.laws.map_form v d 0 k m' z'))
  change j.hom (f (j.inv _)) = _
  have h := read m'
  rw [hm] at h
  have h' := read n
  rw [he] at h'
  exact (congrArg j.hom ((congrArg f ((congrArg j.inv h.symm).trans
    (ConcreteCategory.congr_hom j.hom_inv_id (x m')))).trans hf)).trans h'

section
private local instance addLift (H : Situation.{u}) :
    (sheafCompose (Opens.grothendieckTopology H.X.carrier) AddCommGrpCat.uliftFunctor.{u+1,u}).Additive where
  map_add := by intros; rfl

private local instance addForget (H : Situation.{u}) :
    (sheafCompose (Opens.grothendieckTopology H.X.carrier)
      (forget₂ (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) AddCommGrpCat)).Additive where
  map_add := by intros; rfl

private local instance liftFull (H : Situation.{u}) : (liftAbelianComplex H).Full := by
  unfold liftAbelianComplex
  infer_instance
private local instance liftFaithful (H : Situation.{u}) : (liftAbelianComplex H).Faithful := by
  unfold liftAbelianComplex
  infer_instance
private local instance liftAdd (H : Situation.{u}) : (liftAbelianComplex H).Additive := by
  unfold liftAbelianComplex
  infer_instance
private local instance forgetAdd (H : Situation.{u}) : (forgetLinearComplex H).Additive := by
  unfold forgetLinearComplex
  infer_instance

variable {R : Type*} [CommRing R] {X : TopCat.{u}}
local notation "J" => Opens.grothendieckTopology X

private def scalarComplex (C : CochainComplex (Sheaf J (ModuleCat.{u+1} R)) ℕ) (r : R) : C ⟶ C where
  f k := ⟨{ app := fun U ↦ ModuleCat.ofHom (LinearMap.lsmul R ((C.X k).obj.obj U) r)
            naturality := by
              intro U V f
              ext m
              exact (map_smul ((C.X k).obj.map f).hom r m).symm }⟩
  comm' i j _ := by
    ext U m
    exact map_smul ((C.d i j).hom.app U).hom r m

private theorem scalarComplex_laws (C : CochainComplex (Sheaf J (ModuleCat.{u+1} R)) ℕ) :
    ScalarLaws (scalarComplex C) := by
  refine ⟨?_, fun r s ↦ ?_, fun r s ↦ ?_⟩
  · ext k U m
    exact one_smul R m
  · ext k U m
    exact add_smul r s m
  · ext k U m
    exact mul_smul r s m

private theorem transport_laws {V W B : Type*} [Category* V] [Category* W] [Category* B]
    [Preadditive V] [Preadditive W] [Preadditive B] (P : V ⥤ B) (Q : W ⥤ B)
    [P.Additive] [Q.Additive] [Q.Full] [Q.Faithful] {C : V} {K : W}
    (e : P.obj C ≅ Q.obj K) (a : R → (C ⟶ C)) (ha : ScalarLaws a) :
    ScalarLaws (fun r ↦ Q.preimage (e.inv ≫ P.map (a r) ≫ e.hom)) := by
  refine ⟨?_, fun r s ↦ ?_, fun r s ↦ ?_⟩
  · apply Q.map_injective
    rw [Functor.map_preimage, ha.1, CategoryTheory.Functor.map_id, Category.id_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]
  · apply Q.map_injective
    rw [Functor.map_preimage, ha.2.1, Functor.map_add, Functor.map_add,
      Functor.map_preimage, Functor.map_preimage, Preadditive.add_comp, Preadditive.comp_add]
  · apply Q.map_injective
    rw [Functor.map_preimage, ha.2.2, Functor.map_comp, Functor.map_comp, Functor.map_preimage,
      Functor.map_preimage, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

private theorem scalar_exists [IsAffine H.S.scheme] {M : H.X.Modules} {conn : ZariskiConnection M}
    (K : TwistedDeRham conn) :
    ∃ a : Γ(H.S.scheme, ⊤) → (K.complex ⟶ K.complex), ScalarLaws a ∧ ∀ r, ActsOnForms K r (a r) := by
  obtain ⟨C, e, he⟩ := linearDeRham_exists K
  let P := forgetLinearComplex H
  let Q := liftAbelianComplex H
  let a := fun r ↦ Q.preimage (e.inv ≫ P.map (scalarComplex C r) ≫ e.hom)
  refine ⟨a, transport_laws P Q e (scalarComplex C) (scalarComplex_laws C), ?_⟩
  intro r c k m t
  have ha : Q.map (a r) ≫ e.inv = e.inv ≫ P.map (scalarComplex C r) := by
    dsimp only [a]
    rw [Functor.map_preimage, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let F := sheafToPresheaf (Opens.grothendieckTopology H.X.carrier) AddCommGrpCat.{u+1} ⋙
    (evaluation _ _).obj (op c.U.1)
  let j := F.mapIso (HomologicalComplex.Hom.isoApp e.symm k)
  apply ULift.up_injective
  apply (ConcreteCategory.bijective_of_isIso j.hom).injective
  have h := congrArg (fun z ↦ F.map (z.f k)) ha
  exact (ConcreteCategory.congr_hom h (ULift.up ((K.sections c k).symm
    (c.monomial M m t)))).trans (he c k r m t).symm

end
section

open HomologicalComplex
local notation "emb" => ComplexShape.embeddingUpNat
variable (V : Type*) [Category* V] [Abelian V]

private def singlePlusIso (k : ℕ) :
    single V upN k ⋙ toDerivedPlus V ≅ DerivedCategory.Plus.singleFunctor V (k : ℤ) := by
  let j := DerivedCategory.Plus.ι (C := V)
  let e (X : V) := extendSingleIso emb X k (k : ℤ) rfl
  have he {X Y : V} (f : X ⟶ Y) :
      extendMap ((single V upN k).map f) emb ≫ (e Y).hom =
        (e X).hom ≫ (single V (ComplexShape.up ℤ) (k : ℤ)).map f := by
    apply to_single_hom_ext
    rw [comp_f, comp_f, extendMap_f _ emb (i := k) (i' := (k : ℤ)) rfl]
    simp only [e, extendSingleIso_hom_f, single_map_f_self, Category.assoc,
      Iso.inv_hom_id_assoc]
  let a (X : V) : (toDerivedPlus V).obj ((single V upN k).obj X) ≅
      (DerivedCategory.Plus.singleFunctor V (k : ℤ)).obj X :=
    j.preimageIso (DerivedCategory.Q.mapIso (e X))
  refine NatIso.ofComponents a ?_
  intro X Y f
  apply j.map_injective
  have hj (A : V) : j.map (a A).hom =
      DerivedCategory.Q.map (e A).hom := j.map_preimage (X := (toDerivedPlus V).obj ((single V upN k).obj A))
        (Y := (DerivedCategory.Plus.singleFunctor V (k : ℤ)).obj A) _
  rw [Functor.map_comp, Functor.map_comp, hj, hj]
  exact (DerivedCategory.Q.map_comp (extendMap ((single V upN k).map f) emb) (e Y).hom).symm.trans
    ((congrArg DerivedCategory.Q.map (he f)).trans (DerivedCategory.Q.map_comp _ _))

variable {V} {A : Type*} [Category* A] [Abelian A] [EnoughInjectives V]

private def shiftedSingleIso (P : V ⥤ A) [P.Additive] (k : ℕ) (i : ℤ) :
    single V upN k ⋙ toDerivedPlus V ⋙ P.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor A i ≅ P.rightDerivedPlus (-(k : ℤ) + i) := by
  let s := DerivedCategory.Plus.singleFunctor V 0
  let R := P.rightDerivedFunctorPlus
  let G := R ⋙ DerivedCategory.Plus.homologyFunctor A i
  let e : single V upN k ⋙ toDerivedPlus V ≅ s ⋙ shiftFunctor _ (-(k : ℤ)) :=
    singlePlusIso V k ≪≫ ((DerivedCategory.Plus.singleFunctors V).shiftIso
      (-(k : ℤ)) k 0 (neg_add_cancel _)).symm
  let d : shiftFunctor _ (-(k : ℤ)) ⋙ G ≅ R ⋙ DerivedCategory.Plus.homologyFunctor A (-(k : ℤ) + i) :=
    Functor.isoWhiskerRight (R.commShiftIso (-(k : ℤ))) (DerivedCategory.Plus.homologyFunctor A i) ≪≫
      Functor.isoWhiskerLeft R ((DerivedCategory.Plus.homologyFunctor A 0).shiftIso
        (-(k : ℤ)) i _ rfl)
  exact (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e G ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft s d

private theorem sections_injective (X : Scheme.{u}) :
    (sectionsOn X ⊤).PreservesInjectiveObjects := by
  let J := Opens.grothendieckTopology X.carrier
  have : (constantSheaf J AddCommGrpCat.{u}).PreservesMonomorphisms := by
    unfold constantSheaf
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (constantSheafAdj J AddCommGrpCat.{u} (isTerminalTop (α := X.Opens)))

private def zSingleIso (X : Scheme.{u}) (k : ℕ) (i : ℤ) :
    single _ upN k ⋙ zariskiSections X ⋙ DerivedCategory.Plus.homologyFunctor _ i ≅
      (sectionsOn X ⊤ ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}).rightDerivedPlus (-(k : ℤ) + i) := by
  have := sections_injective X
  let e := (Stacks.DerivedIndexing.rightDerivedPlusCompIso (sectionsOn X ⊤)
    AddCommGrpCat.uliftFunctor.{u+1,u}).symm
  exact Functor.isoWhiskerLeft (single _ upN k ⋙ toDerivedPlus _)
    (Functor.isoWhiskerRight e (DerivedCategory.Plus.homologyFunctor _ i)) ≪≫
    shiftedSingleIso _ k i

end

section
open HomologicalComplex

private def termIso (X : Scheme.{u}) (k : ℕ) (i : ℤ) (n : ℕ) (h : -(k : ℤ) + i = n) :
    single _ upN k ⋙ zariskiSections X ⋙ DerivedCategory.Plus.homologyFunctor _ i ≅
      (sectionsOn X ⊤).rightDerived n ⋙ AddCommGrpCat.uliftFunctor.{u+1,u} := by
  let P := sectionsOn X ⊤
  let G := AddCommGrpCat.uliftFunctor.{u+1,u}
  refine zSingleIso X k i ≪≫ ?_
  rw [h]
  exact (Stacks.DerivedIndexing.rightDerivedIso (P ⋙ G) n).symm ≪≫
    (Stacks.Cohomology.ModuleComparison.rightDerivedCompIso P G (P ⋙ G) (Iso.refl _) n).symm

private theorem negative_term (X : Scheme.{u}) (k : ℕ) (i : ℤ) (h : -(k : ℤ) + i < 0)
    (T : TopCat.Sheaf AddCommGrpCat.{u} X.carrier) :
    IsZero ((single _ upN k ⋙ zariskiSections X ⋙ DerivedCategory.Plus.homologyFunctor _ i).obj T) := by
  let P := sectionsOn X ⊤ ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}
  have hZ := (P.isZero_and_preservesFiniteLimits_and_isIso_iff_preservesFiniteLimits
    P.rightDerivedFunctorPlus P.rightDerivedFunctorPlusUnith).1 _ h
  exact ((Functor.isZero_iff _).1 hZ T).of_iso ((zSingleIso X k i).app T)

end

section

open HomologicalComplex

private theorem finite_single [Smooth H.f] [IsProper H.f] [IsAffine H.S.scheme]
    [IsNoetherianRing Γ(H.S.scheme, ⊤)] {M : H.X.Modules} (hM : M.IsQuasicoherent)
    (hc : ∀ U : H.X.affineOpens, Module.Finite Γ(H.X, U.1) (M.val.obj (op U.1)))
    {conn : ZariskiConnection M} (K : TwistedDeRham conn) (i : ℤ) (k : ℕ)
    (a : Γ(H.S.scheme, ⊤) → (K.complex ⟶ K.complex)) (ha : ∀ r, ActsOnForms K r (a r)) :
    FiniteAction (zariskiSections H.X ⋙ DerivedCategory.Plus.homologyFunctor _ i)
      (fun r ↦ (single _ upN k).map ((a r).f k)) := by
  by_cases hi : -(k : ℤ) + i < 0
  · exact finiteAction_zero _ _ (negative_term H.X k i hi (K.complex.X k))
  let n := (-(k : ℤ) + i).toNat
  let Z := (sectionsOn H.X ⊤).rightDerived n
  let P := K.complex.X k
  let T := single _ upN k ⋙ zariskiSections H.X ⋙ DerivedCategory.Plus.homologyFunctor _ i
  change FiniteAction T (fun r ↦ (a r).f k)
  obtain ⟨act, hact, hf⟩ := (K.term_cohomology hM hc k n).1
  let e := termIso H.X k i n (by dsimp [n]; omega)
  let q : T.obj P ≃+ Z.obj P := (e.app P).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift
  let := q.module Γ(H.S.scheme, ⊤)
  refine ⟨q.module _, fun r m ↦ ?_, Module.Finite.equiv (q.linearEquiv Γ(H.S.scheme, ⊤)).symm⟩
  apply q.injective
  have h : q (T.map ((a r).f k) m) = Z.map ((a r).f k) (q m) :=
    congrArg ULift.down (ConcreteCategory.congr_hom (e.hom.naturality ((a r).f k)) m)
  exact h.trans ((hact r _ (fun c ↦ ha r c k) (q m)).trans
    ((q.linearEquiv Γ(H.S.scheme, ⊤)).map_smul r m).symm)

end

/-- Paper: GB Corollary 6.2.4, p. 32. The ordinary hypercohomology input to
finiteness. The base action is characterized by the scalar chain maps on
the affine chart monomials. This statement involves only Zariski sheaves. -/
private theorem proper_forms_finite [Smooth H.f] [IsProper H.f] [IsAffine H.S.scheme]
    [IsNoetherianRing Γ(H.S.scheme, ⊤)] (M : H.X.Modules) (hM : M.IsQuasicoherent)
    (hc : ∀ U : H.X.affineOpens, Module.Finite Γ(H.X, U.1) (M.val.obj (op U.1)))
    (conn : ZariskiConnection M) (hi : Integrable conn) (K : TwistedDeRham conn) (i : ℤ) :
    let Z := zariskiSections H.X ⋙ DerivedCategory.Plus.homologyFunctor _ i
    ∃ act : Module Γ(H.S.scheme, ⊤) (Z.obj K.complex),
      (∀ r w, ActsOnForms K r w → ∀ m : Z.obj K.complex, Z.map w m = r • m) ∧
        Module.Finite Γ(H.S.scheme, ⊤) (Z.obj K.complex) := by
  intro Z
  obtain ⟨b, hb⟩ := K.bounded
  obtain ⟨a, ha, hw⟩ := scalar_exists K
  let F := (sectionsOn H.X ⊤).rightDerivedFunctorPlus ⋙
    AddCommGrpCat.uliftFunctor.{u+1,u}.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor _ i
  obtain ⟨act, hact, hf⟩ := hyper_finite F b K.complex a ha hb
    (fun k _ ↦ finite_single hM hc K i k a hw)
  refine ⟨act, fun r w h m ↦ ?_, hf⟩
  have he : w = a r := HomologicalComplex.hom_ext _ _ fun k ↦
    K.termScalar_unique (k := k) (r := r) (fun c ↦ h c k) (fun c ↦ hw r c k)
  rw [he]
  exact hact r m

/-- Paper: GB Corollary 6.2.4, p. 32. The geometric bounds for an individual
coefficient sheaf of relative k-forms. Above the relative dimension it is
zero. In every other degree its sheaf cohomology vanishes above d. Placing
the sheaf in degree k shifts the latter bound to k+d. -/
private theorem proper_form_bounds [Smooth H.f] [IsProper H.f] [IsAffine H.S.scheme]
    [IsNoetherianRing Γ(H.S.scheme, ⊤)] (M : H.X.Modules) (hM : M.IsQuasicoherent)
    (hc : ∀ U : H.X.affineOpens, Module.Finite Γ(H.X, U.1) (M.val.obj (op U.1)))
    (conn : ZariskiConnection M) (hi : Integrable conn) (K : TwistedDeRham conn) (d : ℕ)
    (hd : ∀ s : H.S.scheme, topologicalKrullDim (H.f.fiber s) ≤ d) (k : ℕ) :
    (d < k → IsZero (K.complex.X k)) ∧
    (k ≤ d → ∀ i : ℕ, k + d < i →
      IsZero ((DerivedCategory.Plus.homologyFunctor _ (i : ℤ)).obj
        ((zariskiSections H.X).obj ((HomologicalComplex.single _ upN k).obj (K.complex.X k))))) := by
  refine ⟨fun hk ↦ K.isZero_of_fiber_dim hd hk, fun _ i hi ↦ ?_⟩
  have hz := (K.term_cohomology hM hc k (i-k)).2 d hd (by omega)
  exact (AddCommGrpCat.uliftFunctor.{u+1,u}.map_isZero hz).of_iso
    ((termIso H.X k i (i-k) (by omega)).app _)

/-- Paper: GB Corollary 6.2.4, p. 32. The ordinary hypercohomology input to
vanishing. The relative forms and the cohomology of each coherent term are
both supported in degrees at most the fibre dimension. -/
private theorem proper_forms_vanishing [Smooth H.f] [IsProper H.f] [IsAffine H.S.scheme]
    [IsNoetherianRing Γ(H.S.scheme, ⊤)] (M : H.X.Modules) (hM : M.IsQuasicoherent)
    (hc : ∀ U : H.X.affineOpens, Module.Finite Γ(H.X, U.1) (M.val.obj (op U.1)))
    (conn : ZariskiConnection M) (hi : Integrable conn) (K : TwistedDeRham conn) (d : ℕ)
    (hd : ∀ s : H.S.scheme, topologicalKrullDim (H.f.fiber s) ≤ d)
    (i : ℕ) (h : 2 * d < i) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ (i : ℤ)).obj
      ((zariskiSections H.X).obj K.complex)) := by
  let Z := (sectionsOn H.X ⊤).rightDerivedFunctorPlus ⋙
    AddCommGrpCat.uliftFunctor.{u+1,u}.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor _ (i : ℤ)
  have ht := proper_form_bounds M hM hc conn hi K d hd
  exact hyper_bounded Z (d + 1) K.complex (fun k hk ↦ (ht k).1 hk)
    (fun k hk ↦ (ht k).2 (by omega) i (by omega))

end

section DerivedLimits

open TopologicalSpace

/-- Paper: GB Lemma 6.2.6, p. 35. For a left exact functor commuting with
tower limits and admitting an exact left adjoint, the two composites of total
right derived functors agree on the bounded-below derived category of towers.
The ordinary diagram category is formed before deriving. -/
theorem derivedLimit_commutes {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [IsGrothendieckAbelian.{u} C] [IsGrothendieckAbelian.{u} D]
    [HasCountableProducts C] [HasCountableProducts D]
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape ℕᵒᵖ D]
    [EnoughInjectives C] [EnoughInjectives D]
    [EnoughInjectives (ℕᵒᵖ ⥤ C)] [EnoughInjectives (ℕᵒᵖ ⥤ D)]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesLimitsOfShape ℕᵒᵖ G]
    (L : D ⥤ C) (adj : L ⊣ G) [PreservesFiniteLimits L] [PreservesFiniteColimits L] :
    Nonempty (((Functor.whiskeringRight ℕᵒᵖ C D).obj G).rightDerivedFunctorPlus ⋙
      (lim (J := ℕᵒᵖ) (C := D)).rightDerivedFunctorPlus ≅
      (lim (J := ℕᵒᵖ) (C := C)).rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) := by
  let W := (Functor.whiskeringRight ℕᵒᵖ C D).obj G
  let limC := lim (J := ℕᵒᵖ) (C := C)
  let limD := lim (J := ℕᵒᵖ) (C := D)
  have : W.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (adj.whiskerRight ℕᵒᵖ)
  have : limC.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (constLimAdj (J := ℕᵒᵖ) (C := C))
  let e := preservesLimitNatIso (J := ℕᵒᵖ) G
  let eR : (W ⋙ limD).rightDerivedFunctorPlus ≅ (limC ⋙ G).rightDerivedFunctorPlus :=
    { hom := e.inv.rightDerivedFunctorPlus
      inv := e.hom.rightDerivedFunctorPlus
      hom_inv_id := by
        rw [← NatTrans.rightDerivedFunctorPlus_comp, e.inv_hom_id, NatTrans.rightDerivedFunctorPlus_id]
      inv_hom_id := by
        rw [← NatTrans.rightDerivedFunctorPlus_comp, e.hom_inv_id, NatTrans.rightDerivedFunctorPlus_id] }
  exact ⟨(Stacks.DerivedIndexing.rightDerivedPlusCompIso W limD).symm ≪≫
    eR ≪≫ Stacks.DerivedIndexing.rightDerivedPlusCompIso limC G⟩

section

private def towerTerms : (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ Discrete ℕ ⥤ AddCommGrpCat.{u} where
  obj F := Discrete.functor fun n ↦ F.obj (op n)
  map f := Discrete.natTrans fun n ↦ f.app (op n.as)

private instance towerTermsAdditive : towerTerms.{u}.Additive where
  map_add := rfl

private def towerProduct : (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u} :=
  towerTerms ⋙ lim

private instance towerProductAdditive : towerProduct.{u}.Additive where
  map_add := by
    intro F G f g
    apply limit.hom_ext
    intro n
    dsimp only [towerProduct, Functor.comp_map]
    refine Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ _).symm
    simp only [lim_map, limMap_π, Preadditive.comp_add, Functor.map_add, NatTrans.app_add]

private def towerLimitToProduct :
    (lim (J := ℕᵒᵖ) (C := AddCommGrpCat.{u})) ⟶ towerProduct.{u} where
  app F := Pi.lift fun n : ℕ ↦ limit.π F (op n)
  naturality F G f := Pi.hom_ext _ _ fun n ↦ by
    change (lim.map f ≫ Pi.lift (fun i : ℕ ↦ limit.π G (op i))) ≫ Pi.π _ n =
      (Pi.lift (fun i : ℕ ↦ limit.π F (op i)) ≫ Limits.Pi.map (fun i : ℕ ↦ f.app (op i))) ≫ Pi.π _ n
    simp only [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Pi.map_π, lim_map, limMap_π]

private def towerProductDifference : towerProduct.{u} ⟶ towerProduct where
  app F := F.towerDifference
  naturality _ _ f := (Functor.towerDifference_naturality f).symm

private def towerExactSequence (K : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
    ShortComplex (CochainComplex AddCommGrpCat.{u} ℕ) :=
  ShortComplex.mk ((towerLimitToProduct.{u}.mapHomologicalComplex upN).app K)
    ((towerProductDifference.mapHomologicalComplex upN).app K) (by
      apply HomologicalComplex.hom_ext
      intro j
      exact (K.X j).lift_π_app_towerDifference (limit.cone _))

private theorem towerExactSequence_shortExact (K : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (h : ∀ j, Epi (K.X j).towerDifference) : (towerExactSequence K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  have hk := Functor.isLimitKernelForkOfIsLimit (limit.isLimit (K.X j))
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hk)
    (mono_of_isLimit_fork hk) (h j)

private theorem towerProduct_quasiIso {K L : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) [QuasiIso f] : QuasiIso ((towerProduct.mapHomologicalComplex upN).map f) := by
  let T := towerTerms.{u}
  have hT : QuasiIso ((T.mapHomologicalComplex upN).map f) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).2
    intro n
    exact HomologicalComplex.quasiIso_map_of_preservesHomology f ((evaluation _ _).obj (op n.as))
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    ((T.mapHomologicalComplex upN).map f) lim

private theorem towerLimit_quasiIso {K L : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) [QuasiIso f] (hK : ∀ j, Epi (K.X j).towerDifference)
    (hL : ∀ j, Epi (L.X j).towerDifference) :
    QuasiIso ((lim.mapHomologicalComplex upN).map f) := by
  let φ : towerExactSequence K ⟶ towerExactSequence L :=
    { τ₁ := (lim.mapHomologicalComplex upN).map f
      τ₂ := (towerProduct.mapHomologicalComplex upN).map f
      τ₃ := (towerProduct.mapHomologicalComplex upN).map f
      comm₁₂ := (towerLimitToProduct.{u}.mapHomologicalComplex upN).naturality f
      comm₂₃ := (towerProductDifference.mapHomologicalComplex upN).naturality f }
  let O := HomologicalComplex.opFunctor AddCommGrpCat.{u} upN
  have hp := towerProduct_quasiIso f
  apply (HomologicalComplex.quasiIso_opFunctor_map_iff _).1
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ (O.mapShortComplex.map (ShortComplex.opMap φ))
    ((towerExactSequence_shortExact L hL).op.map_of_exact O)
    ((towerExactSequence_shortExact K hK).op.map_of_exact O)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)

end

section

private theorem towerDifference_epi {T : ℕᵒᵖ ⥤ AddCommGrpCat.{u}}
    (h : Function.Surjective (fun x : ∀ n : ℕ, T.obj (op n) ↦
      fun n ↦ x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1)))) :
    Epi T.towerDifference := by
  let M := fun n : ℕ ↦ T.obj (op n)
  let e := Concrete.productEquiv M
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro y
  obtain ⟨x, hx⟩ := h (e y)
  refine ⟨e.symm x, e.injective ?_⟩
  funext n
  rw [Concrete.productEquiv_apply_apply, ← congrFun hx n]
  have hd := ConcreteCategory.congr_hom (T.towerDifference_π n) (e.symm x)
  change Pi.π M n (T.towerDifference (e.symm x)) =
    x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1))
  change Pi.π M n (T.towerDifference (e.symm x)) =
    Pi.π M n (e.symm x) - T.map (homOfLE (Nat.le_succ n)).op
      (Pi.π M (n+1) (e.symm x)) at hd
  have hπ (i : ℕ) : Pi.π M i (e.symm x) = x i := Concrete.productEquiv_symm_apply_π M x i
  rw [hπ n, hπ (n+1)] at hd
  exact hd

private theorem towerInjectiveTransition {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] (I : ℕᵒᵖ ⥤ A) [Injective I] (n : ℕ) :
    IsSplitEpi (I.map (homOfLE (Nat.le_succ n)).op) := by
  let f : op (n+1) ⟶ op n := (homOfLE (Nat.le_succ n)).op
  let M := I.obj (op n)
  let E := fun a : ℕᵒᵖ ↦ (evaluationLeftAdjoint A a).obj M
  let i : E (op n) ⟶ E (op (n+1)) :=
    { app a := Sigma.map' (fun g : op n ⟶ a ↦ f ≫ g) (fun _ ↦ 𝟙 M)
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint, Category.assoc] }
  have (a : ℕᵒᵖ) : Mono (i.app a) :=
    MonoCoprod.mono_map'_of_injective (fun _ ↦ M) (fun g : op n ⟶ a ↦ f ≫ g)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have : Mono i := NatTrans.mono_of_mono_app _
  let j : E (op n) ⟶ I :=
    { app a := Sigma.desc fun g ↦ I.map g
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint] }
  let r := Injective.factorThru j i
  let t := Sigma.ι (fun _ : op (n+1) ⟶ op (n+1) ↦ M) (𝟙 _)
  refine ⟨⟨t ≫ r.app _, (Category.assoc _ _ _).trans
    ((t ≫= (r.naturality f).symm).trans ?_)⟩⟩
  let rn : (∐ fun _ : op (n+1) ⟶ op n ↦ M) ⟶ M := r.app (op n)
  have h := Sigma.ι (fun _ : op n ⟶ op n ↦ M) (𝟙 _) ≫=
    congr_app (Injective.comp_factorThru j i) (op n)
  change Sigma.ι _ (𝟙 (op n)) ≫ Sigma.map' (fun g : op n ⟶ op n ↦ f ≫ g) (fun _ ↦ 𝟙 M) ≫ rn =
    Sigma.ι _ (𝟙 (op n)) ≫ Sigma.desc (fun g : op n ⟶ op n ↦ I.map g) at h
  simp only [Sigma.ι_comp_map'_assoc, Category.comp_id, Category.id_comp, Sigma.ι_comp_desc] at h
  change Sigma.ι _ (𝟙 (op (n+1))) ≫ Sigma.desc (fun g : op (n+1) ⟶ op (n+1) ↦
    Sigma.ι _ (g ≫ f)) ≫ rn = _
  rw [Sigma.ι_comp_desc_assoc, Category.id_comp]
  exact h.trans (I.map_id _)

private theorem evaluationTower_preservesInjectives {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] [AB4OfSize.{0} A] (n : ℕᵒᵖ) :
    ((evaluation ℕᵒᵖ A).obj n).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint A n).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (j : ℕᵒᵖ) : Mono (((evaluationLeftAdjoint A n).map f).app j) := by
      let D := Discrete (n ⟶ j)
      let g := (Functor.const D).map f
      have : Mono g := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := A)).map g))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight A n)

private def evaluationTowerResolution {A : Type*} [Category* A] [Abelian A]
    [HasLimitsOfShape (Discrete ℕ) A] [HasCoproducts.{0} A] [AB4OfSize.{0} A]
    {T : ℕᵒᵖ ⥤ A} (I : InjectiveResolution T) (n : ℕᵒᵖ) :
    InjectiveResolution (T.obj n) := by
  let E := (evaluation ℕᵒᵖ A).obj n
  have := evaluationTower_preservesInjectives (A := A) n
  refine
    { cocomplex := (E.mapHomologicalComplex upN).obj I.cocomplex
      ι := ((HomologicalComplex.singleMapHomologicalComplex E upN 0).app T).inv ≫
        (E.mapHomologicalComplex upN).map I.ι
      injective := fun j ↦ E.injective_obj_of_injective (I.injective j)
      quasiIso := ?_ }
  have : QuasiIso ((E.mapHomologicalComplex upN).map I.ι) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology I.ι E
  infer_instance

private theorem mapResolution_quasiIsoAt_zero {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] {X : A} (I : InjectiveResolution X)
    (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T] :
    QuasiIsoAt ((T.mapHomologicalComplex upN).map I.ι) 0 := by
  rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
  · exact (ShortComplex.exact_and_mono_f_iff_f_is_kernel _).mpr
      ⟨KernelFork.mapIsLimit _ I.isLimitKernelFork T⟩
  · exact T.map_zero _ _
  · exact T.map_zero _ _
  · change T.map (I.cocomplex.d 0 0) = 0
    rw [HomologicalComplex.shape _ _ _ (by simp), T.map_zero]

end

section

private theorem mapResolution_quasiIso {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] {X : A} (I : InjectiveResolution X)
    (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T]
    (h : ∀ j, 0 < j → IsZero (((T.mapHomologicalComplex upN).obj I.cocomplex).homology j)) :
    QuasiIso ((T.mapHomologicalComplex upN).map I.ι) := by
  constructor
  intro j
  rcases j with _ | j
  · exact mapResolution_quasiIsoAt_zero I T
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    have hz := T.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 X (j+1) (Nat.succ_ne_zero _))
    have hs := ShortComplex.isZero_homology_of_isZero_X₂
      (((T.mapHomologicalComplex upN).obj ((CochainComplex.single₀ _).obj X)).sc (j+1)) hz
    exact isIso_of_source_target_iso_zero _ hs.isoZero (h (j+1) (Nat.succ_pos _)).isoZero

private theorem sectionsOfTowerResolution {A : Type*} [Category* A] [Abelian A]
    [HasLimitsOfShape ℕᵒᵖ A] [HasLimitsOfShape (Discrete ℕ) A]
    [HasCoproducts.{0} A] [AB4OfSize.{0} A]
    (G : ℕᵒᵖ ⥤ A) (I : InjectiveResolution G) (T : A ⥤ AddCommGrpCat.{u})
    [T.Additive] [PreservesFiniteLimits T] [PreservesLimitsOfShape ℕᵒᵖ T]
    (hlim : Epi (G ⋙ T).towerDifference)
    (hH : ∀ n (J : InjectiveResolution (G.obj n)) j, 0 < j →
      IsZero (((T.mapHomologicalComplex upN).obj J.cocomplex).homology j))
    (k : ℕ) (hk : 0 < k) :
    IsZero (((T.mapHomologicalComplex upN).obj ((lim.mapHomologicalComplex upN).obj
      I.cocomplex)).homology k) := by
  let W := (Functor.whiskeringRight ℕᵒᵖ A AddCommGrpCat.{u}).obj T
  let K := (W.mapHomologicalComplex upN).obj ((CochainComplex.single₀ _).obj G)
  let L := (W.mapHomologicalComplex upN).obj I.cocomplex
  let f : K ⟶ L := (W.mapHomologicalComplex upN).map I.ι
  have : QuasiIso f := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).2
    intro n
    let E := (evaluation ℕᵒᵖ A).obj n
    let e := (HomologicalComplex.singleMapHomologicalComplex E upN 0).app G
    let J := evaluationTowerResolution I n
    have hq := mapResolution_quasiIso J T (hH n J)
    let U := T.mapHomologicalComplex upN
    have hq' : QuasiIso (U.map e.hom ≫ U.map J.ι) := quasiIso_comp _ _
    rw [← U.map_comp] at hq'
    have he : e.hom ≫ J.ι = (E.mapHomologicalComplex upN).map I.ι :=
      e.hom_inv_id_assoc _
    rw [he] at hq'
    exact hq'
  have hK (j : ℕ) : Epi (K.X j).towerDifference := by
    rcases j with _ | j
    · exact hlim
    · have hz := W.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 G (j+1) (Nat.succ_ne_zero _))
      exact (towerProduct.map_isZero hz).epi _
  have hL (j : ℕ) : Epi (L.X j).towerDifference := by
    have := I.injective j
    have (n : ℕ) : IsSplitEpi ((L.X j).map (homOfLE (Nat.le_succ n)).op) := by
      have := towerInjectiveTransition (I.cocomplex.X j) n
      exact inferInstanceAs (IsSplitEpi (T.map ((I.cocomplex.X j).map (homOfLE (Nat.le_succ n)).op)))
    have := (L.X j).isSplitEpi_towerDifference
      (fun n ↦ section_ ((L.X j).map (homOfLE (Nat.le_succ n)).op)) (fun _ ↦ IsSplitEpi.id _)
    infer_instance
  have hf := towerLimit_quasiIso f hK hL
  have hz := (lim (J := ℕᵒᵖ) (C := AddCommGrpCat.{u})).map_isZero (show IsZero (K.X k) from W.map_isZero
      (HomologicalComplex.isZero_single_obj_X upN 0 G k (Nat.ne_of_gt hk)))
  have hs : IsZero (((lim.mapHomologicalComplex upN).obj K).homology k) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ hz
  let e := preservesLimitNatIso (J := ℕᵒᵖ) T
  let e' := (NatIso.mapHomologicalComplex e upN).app I.cocomplex
  exact (hs.of_iso (asIso (HomologicalComplex.homologyMap
    ((lim.mapHomologicalComplex upN).map f) k)).symm).of_iso
      ((HomologicalComplex.homologyFunctor _ _ k).mapIso e')

end

/-- Paper: GB Lemma 6.2.7, p. 36. A tower of abelian sheaves is acyclic for
inverse limit if its sections on a basis have vanishing first derived limit
and its levels have no positive cohomology on the basis. The difference map
on the product computes the first derived limit of a countable tower. -/
theorem tower_acyclic (X : TopCat.{u}) (G : ℕᵒᵖ ⥤ TopCat.Sheaf AddCommGrpCat.{u} X)
    (B : Set (TopologicalSpace.Opens X)) (hB : TopologicalSpace.Opens.IsBasis B)
    [EnoughInjectives (ℕᵒᵖ ⥤ TopCat.Sheaf AddCommGrpCat.{u} X)]
    (hlim : ∀ U ∈ B, Function.Surjective
      (fun x : ∀ n : ℕ, (G.obj (op n)).obj.obj (op U) ↦ fun n ↦
        x n - (G.map (homOfLE (Nat.le_succ n)).op).hom.app (op U) (x (n+1))))
    (hH : ∀ U ∈ B, ∀ n : ℕ, ∀ I : InjectiveResolution (G.obj (op n)), ∀ j : ℕ, 0 < j →
      IsZero ((((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)).mapHomologicalComplex upN).obj
        I.cocomplex).homology j)) (k : ℕ) (hk : 0 < k) :
    IsZero (((lim (J := ℕᵒᵖ) (C := TopCat.Sheaf AddCommGrpCat.{u} X)).rightDerived k).obj G) := by
  let A := TopCat.Sheaf AddCommGrpCat.{u} X
  let S := TopCat.Sheaf.forget AddCommGrpCat.{u} X
  have : IsGrothendieckAbelian.{u} A := {}
  let I := InjectiveResolution.of G
  let K := ((lim (J := ℕᵒᵖ) (C := A)).mapHomologicalComplex upN).obj I.cocomplex
  let P := ((S.mapHomologicalComplex upN).obj K).homology k
  have hP (V : Opens X) (hV : V ∈ B) : IsZero (P.obj (op V)) := by
    let E := (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op V)
    let T := S ⋙ E
    have hz := sectionsOfTowerResolution G I T (towerDifference_epi (hlim V hV))
      (fun n J j hj ↦ hH V hV n.unop J j hj) k hk
    exact hz.of_iso (ShortComplex.mapHomologyIso (((S.mapHomologicalComplex upN).obj K).sc k) E).symm
  refine (I.isoRightDerivedObj lim k).isZero_iff.2 ?_
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2
  intro x
  let T := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have : (S ⋙ T).PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels _
  have : PreservesFiniteLimits T := by
    dsimp only [T, TopCat.Presheaf.stalkFunctor]
    infer_instance
  have : PreservesFiniteColimits T := by
    dsimp only [T, TopCat.Presheaf.stalkFunctor]
    infer_instance
  have : T.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels _
  have hz : IsZero (TopCat.Presheaf.stalk P x) := by
    apply AddCommGrpCat.isZero_iff_subsingleton.mpr
    suffices ∀ z : ↥(TopCat.Presheaf.stalk P x), z = 0 from ⟨fun a b ↦ (this a).trans (this b).symm⟩
    intro z
    obtain ⟨U, _, hU, s, hs⟩ := TopCat.Presheaf.exists_mem_germ_eq_of_isBasis hB P x z
    rw [← hs, (AddCommGrpCat.isZero_iff_subsingleton.mp (hP U hU)).elim s 0, map_zero]
  exact hz.of_iso ((ShortComplex.mapHomologyIso (K.sc k) (S ⋙ T)).symm ≪≫
    ShortComplex.mapHomologyIso (((S.mapHomologicalComplex upN).obj K).sc k) T)


section

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem derivedUnit_of_acyclic {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (G : C ⥤ D) [G.Additive]
    (K : CochainComplex.Plus C) (h : ∀ i, G.rightAcyclic (K.obj.X i)) :
    IsIso (G.rightDerivedFunctorPlusUnit.app K) := by
  let β := G.mapCochainComplexPlusDerivedUnit
  have hβ : G.rightDerivedFunctorPlus.IsRightDerivedFunctor β (CochainComplex.Plus.quasiIso C) :=
    (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus G).isRightDerivedFunctor_of_isIso
      β fun I ↦ by
        let J := (CochainComplex.Plus.localizerMorphism C).functor.obj I
        have : IsIso (G.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj J)) :=
          inferInstanceAs (IsIso (G.rightDerivedFunctorPlusUnith.app
            ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj
              ((HomotopyCategory.Plus.quotient (InjectiveObject C)).obj I))))
        change IsIso (β.app J)
        simp only [β, Functor.mapCochainComplexPlusDerivedUnit_app]
        infer_instance
  let e := Functor.rightDerivedUnique _ _ β G.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso C)
  have hK : IsIso (G.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient _).obj K)) :=
    Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic G _ h
  have : IsIso (β.app K) := by
    simp only [β, Functor.mapCochainComplexPlusDerivedUnit_app]
    infer_instance
  have he : β.app K ≫ e.hom.app (DerivedCategory.Plus.Q.obj K) = G.rightDerivedFunctorPlusUnit.app K :=
    Functor.rightDerivedNatTrans_app _ _ β G.rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso C) (𝟙 _) K |>.trans (Category.id_comp _)
  rw [← he]
  infer_instance

private theorem termwiseLimitUnit (X : Scheme.{u})
    [EnoughInjectives (ℕᵒᵖ ⥤ TopCat.Sheaf AddCommGrpCat.{u} X.carrier)]
    (K : CochainComplex.Plus (ℕᵒᵖ ⥤ TopCat.Sheaf AddCommGrpCat.{u} X.carrier))
    (hlim : ∀ i (U : X.affineOpens), Function.Surjective
      (fun x : ∀ n : ℕ, ((K.obj.X i).obj (op n)).obj.obj (op U.1) ↦ fun n ↦
        x n - ((K.obj.X i).map (homOfLE (Nat.le_succ n)).op).hom.app (op U.1) (x (n+1))))
    (hH : ∀ i (U : X.affineOpens) (n : ℕ) (I : InjectiveResolution ((K.obj.X i).obj (op n)))
      (j : ℕ), 0 < j →
      IsZero ((((sectionsOn X U.1).mapHomologicalComplex upN).obj I.cocomplex).homology j)) :
    IsIso ((lim (J := ℕᵒᵖ) (C := TopCat.Sheaf AddCommGrpCat.{u} X.carrier)).rightDerivedFunctorPlusUnit.app K) := by
  let A := TopCat.Sheaf AddCommGrpCat.{u} X.carrier
  let P := lim (J := ℕᵒᵖ) (C := A)
  have acyclic (i : ℤ) : P.rightAcyclic (K.obj.X i) :=
    (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat P _).2
      (tower_acyclic X.carrier (K.obj.X i) X.affineOpens X.isBasis_affineOpens
        (fun U hU ↦ hlim i ⟨U, hU⟩) (fun U hU ↦ hH i ⟨U, hU⟩))
  exact derivedUnit_of_acyclic P K acyclic

end

section

private theorem affineSections_surjective {X : Scheme.{u}} (U : X.affineOpens)
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (v : M ⟶ N) [Epi v] :
    Function.Surjective (fun x : M.val.obj (op U.1) ↦ v.val.app (op U.1) x) := by
  let R := Γ(X, U.1)
  let g : Spec R ⟶ X := U.2.fromSpec
  have : IsOpenImmersion g := IsAffineOpen.isOpenImmersion_fromSpec U.2
  let F := Scheme.Modules.restrictFunctor g
  have : F.PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.restrictAdjunction g)
  let P := moduleSpecΓFunctor (R := R)
  let q := F.map v
  have : Epi q := Functor.map_epi F v
  let e := Scheme.Modules.fromTildeΓNatTrans (R := R)
  have : IsIso (e.app (F.obj M)) :=
    (isQuasicoherent_iff_isIso_fromTildeΓ (F.obj M)).1
      (inferInstanceAs ((M.restrict g).IsQuasicoherent))
  have : IsIso (e.app (F.obj N)) :=
    (isQuasicoherent_iff_isIso_fromTildeΓ (F.obj N)).1
      (inferInstanceAs ((N.restrict g).IsQuasicoherent))
  have h : Epi ((P ⋙ tilde.functor R).map q ≫ e.app (F.obj N)) := by
    rw [e.naturality q]
    exact epi_comp _ _
  have : Epi (P.map q) :=
    (tilde.functor R).epi_of_epi_map ((epi_comp_iff_of_isIso _ _).mp h)
  have hg : g ''ᵁ (⊤ : (Spec R).Opens) = U.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact U.2.opensRange_fromSpec
  have hs := (ModuleCat.epi_iff_surjective (P.map q)).mp inferInstance
  change Function.Surjective
    (fun x : M.val.obj (op (g ''ᵁ (⊤ : (Spec R).Opens))) ↦ v.val.app _ x) at hs
  exact Eq.mp (congrArg (fun V : X.Opens ↦
    Function.Surjective (fun x : M.val.obj (op V) ↦ v.val.app (op V) x)) hg) hs

private theorem towerSubtraction_surjective {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    (f : ∀ n, A (n+1) → A n) (hf : ∀ n, Function.Surjective (f n)) :
    Function.Surjective (fun x : ∀ n, A n ↦ fun n ↦ x n - f n (x (n+1))) := by
  classical
  intro y
  let x : ∀ n, A n := Nat.rec 0 (fun n z ↦ (hf n (z - y n)).choose)
  refine ⟨x, funext fun n ↦ ?_⟩
  have hx : f n (x (n+1)) = x n - y n := (hf n (x n - y n)).choose_spec
  exact (congrArg (x n - ·) hx).trans (sub_sub_cancel _ _)

end

/-- Paper: GB Lemma 6.2.7, p. 36. A bounded-below complex of towers whose
terms are quasi-coherent sheaves with surjective transitions computes its
derived limit by the ordinary termwise limit. The comparison is the unit of
the total right derived functor. -/
theorem termwise_limit (X : Scheme.{u})
    [EnoughInjectives (ℕᵒᵖ ⥤ TopCat.Sheaf AddCommGrpCat.{u} X.carrier)]
    (K : CochainComplex.Plus (ℕᵒᵖ ⥤ TopCat.Sheaf AddCommGrpCat.{u} X.carrier))
    (hqc : ∀ i, ∃ M : ℕᵒᵖ ⥤ X.Modules, (∀ n, (M.obj n).IsQuasicoherent) ∧
      Nonempty (M ⋙ SheafOfModules.toSheaf _ ≅ K.obj.X i))
    (hs : ∀ i (n : ℕ), Epi ((K.obj.X i).map (homOfLE (Nat.le_succ n)).op)) :
    IsIso ((lim (J := ℕᵒᵖ) (C := TopCat.Sheaf AddCommGrpCat.{u} X.carrier)).rightDerivedFunctorPlusUnit.app K) :=
  by
  refine termwiseLimitUnit X K ?_ ?_
  · intro i U
    obtain ⟨M, hM, ⟨e⟩⟩ := hqc i
    let F := SheafOfModules.toSheaf X.ringCatSheaf
    let E := sectionsOn X U.1
    apply towerSubtraction_surjective
    intro n
    let t := (homOfLE (Nat.le_succ n)).op
    let v := M.map t
    have he : Epi ((M ⋙ F).map t) := by
      rw [← epi_comp_iff_of_isIso _ (e.hom.app (op n)), e.hom.naturality t]
      exact epi_comp _ _
    have : Epi v := F.epi_of_epi_map he
    have : (M.obj (op (n+1))).IsQuasicoherent := hM _
    have : (M.obj (op n)).IsQuasicoherent := hM _
    have hv : Epi (E.map ((M ⋙ F).map t)) := (AddCommGrpCat.epi_iff_surjective _).2
      (affineSections_surjective U v)
    have he' : Epi (E.map ((M ⋙ F).map t) ≫ E.map (e.hom.app (op n))) :=
      epi_comp _ _
    have hcomm := congrArg E.map (e.hom.naturality t)
    rw [E.map_comp, E.map_comp] at hcomm
    rw [hcomm] at he'
    have hepi : Epi (E.map ((K.obj.X i).map t)) := epi_of_epi (E.map (e.hom.app (op (n+1)))) _
    exact (AddCommGrpCat.epi_iff_surjective _).mp hepi
  · intro i U n I j hj
    obtain ⟨M, hM, ⟨e⟩⟩ := hqc i
    have : (M.obj (op n)).IsQuasicoherent := hM _
    let E := sectionsOn X U.1
    let R := X.ringCatSheaf
    have hAb := Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X (M.obj (op n)) U.1 U.2 j hj
    have hMod := (Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
      R U.1 j (M.obj (op n))).2 hAb
    have hz : IsZero ((E.rightDerived j).obj ((SheafOfModules.toSheaf R).obj (M.obj (op n)))) :=
      ((forget₂ (ModuleCat.{u} (R.obj.obj (op U.1))) AddCommGrpCat.{u}).map_isZero hMod).of_iso
        ((Stacks.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso R U.1 j).app
          (M.obj (op n))).symm
    exact hz.of_iso ((I.isoRightDerivedObj E j).symm ≪≫
      ((E.rightDerived j).mapIso (e.app (op n))).symm)


/-- Paper: GB Lemma 6.2.7, p. 36. Applied degreewise on the affine basis, the
lemma identifies the termwise limit with the derived limit of a bounded-below
complex of towers of abelian sheaves. On each affine open the tower of sections
must have vanishing first derived limit, and each level must have vanishing
positive cohomology. These conditions apply to sheaves on varying thickenings. -/
theorem termwise_limit_of_affine (X : Scheme.{u})
    [EnoughInjectives (ℕᵒᵖ ⥤ TopCat.Sheaf AddCommGrpCat.{u} X.carrier)]
    (K : CochainComplex.Plus (ℕᵒᵖ ⥤ TopCat.Sheaf AddCommGrpCat.{u} X.carrier))
    (hlim : ∀ i (U : X.affineOpens), Function.Surjective
      (fun x : ∀ n : ℕ, ((K.obj.X i).obj (op n)).obj.obj (op U.1) ↦ fun n ↦
        x n - ((K.obj.X i).map (homOfLE (Nat.le_succ n)).op).hom.app (op U.1) (x (n + 1))))
    (hH : ∀ i (U : X.affineOpens) (n : ℕ) (I : InjectiveResolution ((K.obj.X i).obj (op n)))
      (j : ℕ), 0 < j →
      IsZero ((((sectionsOn X U.1).mapHomologicalComplex upN).obj I.cocomplex).homology j)) :
    IsIso ((lim (J := ℕᵒᵖ) (C := TopCat.Sheaf AddCommGrpCat.{u} X.carrier)).rightDerivedFunctorPlusUnit.app K) :=
  termwiseLimitUnit X K hlim hH

end DerivedLimits

section

open HomologicalComplex Pretriangulated

variable {V A : Type*} [Category* V] [Abelian V] [Category* A] [Abelian A]

local notation "emb" => ComplexShape.embeddingUpNat

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- The higher forms are killed by the underived functor and acyclic
for it. Both assertions are degreewise, including the zero terms. -/
private def KilledTerms [EnoughInjectives V] (G : V ⥤ A) [G.Additive]
    (K : CochainComplex V ℕ) : Prop :=
  ∀ i, G.rightAcyclic ((K.extend emb).X i) ∧ IsZero (G.obj ((K.extend emb).X i))

private theorem killed_terms_zero [EnoughInjectives V] (G : V ⥤ A) [G.Additive]
    (K : CochainComplex V ℕ) (h : KilledTerms G K) :
    IsZero (G.rightDerivedFunctorPlus.obj ((toDerivedPlus V).obj K)) := by
  let B : CochainComplex.Plus V := ⟨K.extend emb, ⟨0, inferInstanceAs
    (CochainComplex.IsStrictlyGE (K.extend emb) 0)⟩⟩
  have := derivedUnit_of_acyclic G B (fun i ↦ (h i).1)
  have hz : IsZero (G.mapCochainComplexPlus.obj B) := by
    rw [IsZero.iff_id_eq_zero]
    apply (CochainComplex.plus A).ι.map_injective
    exact HomologicalComplex.hom_ext _ _ (fun i ↦ (h i).2.eq_of_src _ _)
  exact (DerivedCategory.Plus.Q.map_isZero hz).of_iso
    (asIso (G.rightDerivedFunctorPlusUnit.app B)).symm

/-- The projection away from a complex of acyclic terms with zero
ordinary image becomes invertible after deriving. -/
private theorem derived_projection [EnoughInjectives V] (G : V ⥤ A) [G.Additive]
    (S : ShortComplex (CochainComplex V ℕ)) (h : S.ShortExact) (hz : KilledTerms G S.X₁) :
    IsIso ((toDerivedPlus V ⋙ G.rightDerivedFunctorPlus).map S.g) := by
  let T := toDerivedPlus V
  let j := DerivedCategory.Plus.ι (C := V)
  let δ : j.obj (T.obj S.X₃) ⟶ (j.obj (T.obj S.X₁))⟦(1 : ℤ)⟧ :=
    DerivedCategory.triangleOfSESδ (extend_shortExact S h)
  let e := (j.commShiftIso (1 : ℤ)).app (T.obj S.X₁)
  let b : T.obj S.X₃ ⟶ (T.obj S.X₁)⟦(1 : ℤ)⟧ := j.preimage (δ ≫ e.inv)
  let t := Triangle.mk (T.map S.f) (T.map S.g) b
  have ht : t ∈ distTriang (DerivedCategory.Plus V) := by
    apply (j.map_distinguished_iff t).1
    refine isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished
      (extend_shortExact S h)) _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · change (j.map (j.preimage (δ ≫ e.inv)) ≫ e.hom) ≫
        (shiftFunctor _ (1 : ℤ)).map (𝟙 (j.obj (T.obj S.X₁))) = 𝟙 _ ≫ δ
      rw [CategoryTheory.Functor.map_id]
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      have he : j.map b = δ ≫ e.inv := j.map_preimage _
      exact (congrArg (· ≫ e.hom) he).trans ((Category.assoc _ _ _).trans
        ((congrArg (δ ≫ ·) e.inv_hom_id).trans (Category.comp_id _)))
  let P := G.rightDerivedFunctorPlus
  exact (Triangle.isZero₁_iff_isIso₂ _ (P.map_distinguished _ ht)).1 (killed_terms_zero G S.X₁ hz)

end

section
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Generators of the crystalline de Rham complex on a basis object. -/
private def basisForm (F : Crystal H) (T : Object H)
    [Algebra.FiniteType T.chart.A T.chart.base.R] (k : ℕ)
    (m : ((coefficients H).obj F).obj (op T)) (b : Fin k → T.D.B) :
    ((fixedCrystal F T.chart).deRhamComplex T.D).X k :=
  m ⊗ₜ[T.D.B] T.D.wedge (fun i ↦ T.D.d (b i))

/-- A realization of the crystalline de Rham complex. The section
identifications commute with the covariant differential and with restriction
of exact exterior monomials, including changes of the base chart. -/
private structure FormsRead {W : Type*} [Category* W] [Abelian W] [HasSheafify (zariski H) W]
    (U : W ⥤ AddCommGrpCat.{u+1}) (F : Crystal H)
    (K : CochainComplex (Sheaf (zariski H) W) ℕ) where
  read (T : Object H) [Algebra.FiniteType T.chart.A T.chart.base.R] (k : ℕ) :
    ((fixedCrystal F T.chart).deRhamComplex T.D).X k ≃+ U.obj ((K.X k).obj.obj (op T))
  differential (T : Object H) [Algebra.FiniteType T.chart.A T.chart.base.R] (k : ℕ) (x) :
    read T (k+1) (((fixedCrystal F T.chart).deRhamComplex T.D).d k (k+1) x) =
      U.map ((K.d k (k+1)).hom.app (op T)) (read T k x)
  restrict {T T' : Object H} [Algebra.FiniteType T.chart.A T.chart.base.R]
      [Algebra.FiniteType T'.chart.A T'.chart.base.R] (f : T ⟶ T') (k : ℕ) (m) (b) :
    U.map ((K.X k).obj.map f.op) (read T' k (basisForm F T' k m b)) =
      read T k (basisForm F T k (((coefficients H).obj F).map f.op m) (f.ring ∘ b))

/-- The chosen generators are natural in the crystal. -/
private def ReadsNaturally (K : Crystal H ⥤ CochainComplex (Sheaf (zariski H) AddCommGrpCat.{u+1}) ℕ) : Prop :=
  ∃ e : ∀ F, FormsRead (𝟭 _) F (K.obj F),
    ∀ {F G} (v : F ⟶ G) (T : Object H) [Algebra.FiniteType T.chart.A T.chart.base.R] (k : ℕ) (m) (b),
      ((K.map v).f k).hom.app (op T) ((e F).read T k (basisForm F T k m b)) =
        (e G).read T k (basisForm G T k (((coefficients H).map v).app (op T) m) b)

/-- A projection with acyclic kernel in positive form degrees. -/
private def FormsProjection {V W : Type*} [Category* V] [Category* W] [Abelian V] [Abelian W]
    [EnoughInjectives V] (G : V ⥤ W) [G.Additive] {K L : CochainComplex V ℕ} (p : K ⟶ L) : Prop :=
  ∃ (B : CochainComplex V ℕ) (i : B ⟶ K) (h : i ≫ p = 0),
    (ShortComplex.mk i p h).ShortExact ∧ KilledTerms G B

private theorem FormsProjection.invert {V W : Type*} [Category* V] [Category* W] [Abelian V] [Abelian W]
    [EnoughInjectives V] {G : V ⥤ W} [G.Additive] {K L : CochainComplex V ℕ} {p : K ⟶ L}
    (h : FormsProjection G p) : IsIso ((toDerivedPlus V ⋙ G.rightDerivedFunctorPlus).map p) := by
  obtain ⟨B, i, h, hs, hz⟩ := h
  exact derived_projection G (ShortComplex.mk i p h) hs hz

end

section
open HomologicalComplex Stacks.DerivedIndexing
variable (V : Type*) [Category* V] [Abelian V]
local notation "emb" => ComplexShape.embeddingUpNat

/-- Put a tower of complexes in the diagram category before deriving its limit. -/
private def towerDegrees : (ℕᵒᵖ ⥤ CochainComplex V ℕ) ⥤ CochainComplex (ℕᵒᵖ ⥤ V) ℕ where
  obj D := {
    X i := D ⋙ eval _ upN i
    d i j := { app n := (D.obj n).d i j
               naturality := fun _ _ f ↦ (D.map f).comm i j }
    shape i j h := NatTrans.ext (funext fun n ↦ (D.obj n).shape i j h)
    d_comp_d' i j k _ _ := NatTrans.ext (funext fun n ↦ (D.obj n).d_comp_d i j k) }
  map f := {
    f i := Functor.whiskerRight f (eval _ upN i)
    comm' i j _ := NatTrans.ext (funext fun n ↦ (f.app n).comm i j) }
  map_id _ := HomologicalComplex.hom_ext _ _ (fun _ ↦ NatTrans.ext (funext fun _ ↦ rfl))
  map_comp _ _ := HomologicalComplex.hom_ext _ _ (fun _ ↦ NatTrans.ext (funext fun _ ↦ rfl))

private def extendTower : (ℕᵒᵖ ⥤ CochainComplex V ℕ) ⥤ CochainComplex.Plus (ℕᵒᵖ ⥤ V) :=
  towerDegrees V ⋙ (CochainComplex.plus _).lift ((emb).extendFunctor _)
    (fun K ↦ ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE (K.extend emb) 0)⟩)

variable [HasLimitsOfShape ℕᵒᵖ V]

private def towerLimitIso : (lim : (ℕᵒᵖ ⥤ CochainComplex V ℕ) ⥤ _) ≅
    towerDegrees V ⋙ lim.mapHomologicalComplex upN := by
  let e (D : ℕᵒᵖ ⥤ CochainComplex V ℕ) (i : ℕ) := preservesLimitIso (eval V upN i) D
  refine NatIso.ofComponents (fun D ↦ Hom.isoOfComponents (e D) ?_) ?_
  · intro i j _
    apply limit.hom_ext
    intro n
    erw [Category.assoc, limit.map_π, preservesLimitIso_hom_π_assoc (eval V upN i) D, Category.assoc,
      preservesLimitIso_hom_π (eval V upN j) D]
    exact (limit.π D n).comm i j
  · intro D D' f
    apply HomologicalComplex.hom_ext
    intro i
    exact (preservesLimitNatIso (J := ℕᵒᵖ) (eval V upN i)).hom.naturality f

private def towerOrdinaryIso : extendTower V ⋙ lim.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
    (lim : (ℕᵒᵖ ⥤ CochainComplex V ℕ) ⥤ _) ⋙ toDerivedPlus V := by
  let e := Functor.isoWhiskerLeft (towerDegrees V) (mapExtendNatIsoSymm lim emb) ≪≫
    Functor.isoWhiskerRight (towerLimitIso V).symm ((emb).extendFunctor V)
  let i : extendTower V ⋙ lim.mapCochainComplexPlus ≅
      lim ⋙ (CochainComplex.plus V).lift ((emb).extendFunctor _)
        (fun K ↦ ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE (K.extend emb) 0)⟩) :=
    NatIso.ofComponents (fun D ↦ (CochainComplex.plus V).ι.preimageIso (e.app D))
      (fun f ↦ (CochainComplex.plus V).ι.map_injective (by
        erw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
        exact e.hom.naturality f))
  exact Functor.isoWhiskerRight i DerivedCategory.Plus.Q

end

section
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem towerEnough (X : Scheme.{u}) :
    EnoughInjectives (ℕᵒᵖ ⥤ TopCat.Sheaf AddCommGrpCat.{u} X.carrier) := by
  have : IsGrothendieckAbelian.{u} (TopCat.Sheaf AddCommGrpCat.{u} X.carrier) := {}
  let V := TopCat.Sheaf AddCommGrpCat.{u} X.carrier
  have : AB5OfSize.{u, u} (ℕᵒᵖ ⥤ V) := ⟨fun _ _ _ ↦ inferInstance⟩
  have : HasSeparator (ℕᵒᵖ ⥤ V) := Presheaf.hasSeparator ℕ V
  have : IsGrothendieckAbelian.{u} (ℕᵒᵖ ⥤ V) := {}
  exact IsGrothendieckAbelian.enoughInjectives.{u}

attribute [local instance] towerEnough

section
variable {V : Type*} [Category* V] [Abelian V]
open HomologicalComplex

private theorem projection_kernel {K : CochainComplex V ℕ} {M : V}
    (p : K ⟶ (CochainComplex.single₀ V).obj M) (hp : IsIso (p.f 0)) :
    let B := kernel p
    (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact ∧
      ∀ i : ℤ, let X := (B.extend ComplexShape.embeddingUpNat).X i
        (i ≤ 0 → IsZero X) ∧ (0 < i → Nonempty (X ≅ K.X i.toNat)) := by
  intro B
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have : Epi p := by
    apply epi_of_epi_f
    rintro (_ | n)
    · infer_instance
    · exact ⟨fun _ _ _ ↦ (isZero_single_obj_X upN 0 M (n+1) (Nat.succ_ne_zero n)).eq_of_src _ _⟩
  have hs : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel p)) (inferInstanceAs (Mono (kernel.ι p)))
      (inferInstanceAs (Epi p))
  refine ⟨hs, fun i ↦ ?_⟩
  cases i with
  | negSucc n =>
    exact ⟨fun _ ↦ B.isZero_extend_X ComplexShape.embeddingUpNat _ (fun a ↦ by
      simp only [ComplexShape.embeddingUpNat_f]
      omega), fun h ↦ by omega⟩
  | ofNat n =>
    let e := (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso V
      (i := n) (i' := (n : ℤ)) rfl).app B
    have hn := (shortExact_iff_degreewise_shortExact S).1 hs n
    cases n with
    | zero => exact ⟨fun _ ↦ (hn.isIso_g_iff.mp hp).of_iso e, fun h ↦ by change (0 : ℤ) < 0 at h; omega⟩
    | succ n =>
      have hi : IsIso ((kernel.ι p).f (n+1)) :=
        hn.isIso_f_iff.mpr (isZero_single_obj_X upN 0 M (n+1) (Nat.succ_ne_zero n))
      exact ⟨fun h ↦ by change ((n + 1 : ℕ) : ℤ) ≤ 0 at h; omega, fun _ ↦ ⟨e ≪≫ asIso ((kernel.ι p).f (n+1))⟩⟩

end

section
open BasisComplex
attribute [local instance] BasisComplex.finiteType
variable [LocallyOfFiniteType H.f]

private theorem reads_abelian : ReadsNaturally (BasisComplex.abelian H) := by
  refine ⟨fun F ↦ { read := fun _ _ _ ↦ AddEquiv.ulift.symm
                    differential := fun _ _ _ _ ↦ rfl
                    restrict := fun {_ _} _ _ f k m z ↦
                      congrArg ULift.up (restrict_form F f k m z) }, ?_⟩
  intro F G v T _ k m z
  exact congrArg ULift.up (changeCoeff_form v T k m z)

private def emptyWedge (F : Crystal H) (T : Object H) :
    ((coefficients H).obj F).obj (op T) ≃+ (value F T).X 0 :=
  (degree_zero F T).choose.symm

private theorem emptyWedge_apply (F : Crystal H) (T : Object H) m (z : Fin 0 → T.D.B) :
    emptyWedge F T m = form F T 0 m z :=
  (degree_zero F T).choose.symm_apply_eq.mpr ((degree_zero F T).choose_spec m z).symm

private def degreeZeroIso (F : Crystal H) :
    (abelianCoefficients H).obj F ≅ ((BasisComplex.abelian H).obj F).X 0 := by
  let e (T : (Object H)ᵒᵖ) : ((abelianCoefficients H).obj F).obj.obj T ≃+
      (((BasisComplex.abelian H).obj F).X 0).obj.obj T :=
    AddEquiv.ulift.trans ((emptyWedge F T.unop).trans AddEquiv.ulift.symm)
  refine (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun T ↦ (e T).toAddCommGrpIso) ?_)
  intro T W g
  ext x
  let z : Fin 0 → T.unop.D.B := Fin.elim0
  change ULift.up (emptyWedge F W.unop (((coefficients H).obj F).map g x.down)) =
    ULift.up ((restrict F g.unop).f 0 (emptyWedge F T.unop x.down))
  erw [emptyWedge_apply F T.unop _ z, restrict_form, emptyWedge_apply F W.unop _ (g.unop.ring ∘ z)]
  rfl

private theorem degreeZeroIso_natural {F G : Crystal H} (v : F ⟶ G) :
    (abelianCoefficients H).map v ≫ (degreeZeroIso G).hom =
      (degreeZeroIso F).hom ≫ ((BasisComplex.abelian H).map v).f 0 := by
  ext T x
  let z : Fin 0 → T.unop.D.B := Fin.elim0
  change ULift.up (emptyWedge G T.unop (((coefficients H).map v).app T x.down)) =
    ULift.up ((changeCoeff v T.unop).f 0 (emptyWedge F T.unop x.down))
  erw [emptyWedge_apply F T.unop _ z, changeCoeff_form, emptyWedge_apply G T.unop _ z]

private def formsProjectionNat (H : Situation.{u}) [LocallyOfFiniteType H.f] :
    BasisComplex.abelian H ⟶ abelianCoefficients H ⋙ CochainComplex.single₀ _ where
  app F := (CochainComplex.toSingle₀Equiv _ _).symm (degreeZeroIso F).inv
  naturality F G v := by
    apply (CochainComplex.toSingle₀Equiv _ _).injective
    simp only [CochainComplex.toSingle₀Equiv_apply]
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      CochainComplex.toSingle₀Equiv_symm_apply_f_zero, CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
    apply (cancel_epi (degreeZeroIso F).hom).mp
    rw [← Category.assoc, ← degreeZeroIso_natural, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Iso.hom_inv_id_assoc]
    rfl

/-- Paper: GB (6.2.3), p. 33, and Corollary 5.2.2, p. 30. Apply the
two first-order projections directly on the global crystalline site. -/
private theorem global_positive_forms (F : Crystal H) (k : ℕ) (hk : 0 < k) (j : ℕ) :
    let P := sheafToPresheaf (zariski H) AddCommGrpCat.{u+1} ⋙ lim
    IsZero ((P.rightDerived j).obj (((BasisComplex.abelian H).obj F).X k)) := by
  intro P
  have := FirstOrder.cocontinuous H
  obtain ⟨r, hl, hr⟩ := FirstOrder.abelian_faces F k hk
  let I := injectiveResolution (((BasisComplex.abelian H).obj F).X k)
  apply (I.isoRightDerivedObj P j).isZero_iff.2
  refine FirstOrder.derived_vanishing_of_faces (FirstOrder.jet H)
    (FirstOrder.projection H .left) (FirstOrder.projection H .right) r hl hr P ?_ I j
  intro M N q a b ha hb
  change lim.map a.hom = lim.map b.hom
  rw [ha, hb]
  apply limit.hom_ext
  intro X
  rw [limit.map_π, limit.map_π]
  change limit.π M.obj X ≫ M.obj.map (FirstOrder.face X.unop .left).op ≫ _ =
    limit.π M.obj X ≫ M.obj.map (FirstOrder.face X.unop .right).op ≫ _
  erw [limit.w_assoc, limit.w_assoc]

end

section
private theorem positive_kernel_killed {V W : Type*} [Category* V] [Category* W]
    [Abelian V] [Abelian W] [EnoughInjectives V] (P : V ⥤ W) [P.Additive]
    [PreservesFiniteLimits P] (K : CochainComplex V ℕ)
    (hK : ∀ k : ℕ, 0 < k → ∀ j : ℕ, IsZero ((P.rightDerived j).obj (K.X k)))
    (B : CochainComplex V ℕ)
    (h : ∀ i : ℤ, let X := (B.extend ComplexShape.embeddingUpNat).X i
      (i ≤ 0 → IsZero X) ∧ (0 < i → Nonempty (X ≅ K.X i.toNat))) :
    KilledTerms P B := by
  intro n
  let Y := (B.extend ComplexShape.embeddingUpNat).X n
  have hz (j : ℕ) : IsZero ((P.rightDerived j).obj Y) := by
    rcases le_or_gt n 0 with hn | hn
    · have hY : IsZero Y := (h n).1 hn
      have := hY.injective
      cases j with
      | zero => exact (P.map_isZero hY).of_iso (P.rightDerivedZeroIsoSelf.app Y)
      | succ j => exact P.isZero_rightDerived_obj_injective_succ j Y
    · obtain ⟨e⟩ := (h n).2 hn
      exact (hK n.toNat (by omega) j).of_iso ((P.rightDerived j).mapIso e)
  exact ⟨(Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat P Y).2 (fun j _ ↦ hz j),
    (hz 0).of_iso (P.rightDerivedZeroIsoSelf.app Y).symm⟩

end

/-- Paper: GB (6.2.3), p. 33. Construct the functorial complex of crystalline
forms and its projection. The positive part has acyclic terms with vanishing
sections, the vanishing required from Corollary 5.2.2 on the affine basis. -/
private theorem global_forms_projection (E : Embedding H) :
    let V := Sheaf (zariski H) AddCommGrpCat.{u+1}
    ∃ (K : Crystal H ⥤ CochainComplex V ℕ)
      (p : K ⟶ abelianCoefficients H ⋙ CochainComplex.single₀ V),
      ReadsNaturally K ∧ ∀ F, FormsProjection (sheafToPresheaf (zariski H) _ ⋙ lim) (p.app F) := by
  have : LocallyOfFiniteType H.f := by rw [← E.over]; infer_instance
  refine ⟨BasisComplex.abelian H, formsProjectionNat H, reads_abelian, fun F ↦ ?_⟩
  let p := (formsProjectionNat H).app F
  have hp : IsIso (p.f 0) := by
    change IsIso (((CochainComplex.toSingle₀Equiv _ _).symm (degreeZeroIso F).inv).f 0)
    rw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
    infer_instance
  obtain ⟨hs, hb⟩ := projection_kernel p hp
  exact ⟨kernel p, kernel.ι p, kernel.condition p, hs,
    positive_kernel_killed _ ((BasisComplex.abelian H).obj F) (global_positive_forms F) _ hb⟩

section
variable {E : Embedding H}

private theorem tensor_step (c : EmbeddedChart E) (n : ℕ) :
    ∃ f : c.level n ⟶ c.level (n + 1), Function.Surjective f.ring ∧
      Spec.map (CommRingCat.ofHom f.ring) ≫ c.toAmbient (n + 1) = c.toAmbient n := by
  let f : c.level n ⟶ c.level (n+1) := c.toChart.fixed.map (c.P.exists_fiberArrow n).choose.op
  have he : f.ring = c.P.ringStep n := (c.P.exists_fiberArrow n).choose_spec
  refine ⟨f, ?_, ?_⟩
  · rw [he]
    exact Ideal.Quotient.factor_surjective (c.P.filtration.anti (Nat.le_succ (n+1)))
  · have h : f.ring.comp (c.P.parameterMap (n+1)) = c.P.parameterMap n := by
      rw [he]
      exact RingHom.ext fun _ ↦ rfl
    unfold EmbeddedChart.toAmbient
    erw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
    rfl

private theorem surjective_of_generators {A B : AddCommGrpCat.{u}} (f : A ⟶ B)
    (F : Crystal H) (c : EmbeddedChart E) (n k : ℕ)
    (e : B ≅ (localComplex F c n).X k)
    (h : ∀ m z, ∃ x, e.hom (f x) = localForm F c n k m z) : Function.Surjective f := by
  let q := QuotientAddGroup.mk' f.hom.range
  have he : q.comp e.inv.hom = 0 := by
    apply localComplex_addHom_ext F c n k
    intro m z
    obtain ⟨x, hx⟩ := h m z
    rw [← hx, AddMonoidHom.comp_apply]
    apply (QuotientAddGroup.eq_zero_iff _).2
    exact ⟨x, (ConcreteCategory.congr_hom e.hom_inv_id (f x)).symm⟩
  intro y
  have hy : q y = 0 := by
    have hy := DFunLike.congr_fun he (e.hom y)
    rw [AddMonoidHom.comp_apply] at hy
    exact (congrArg q (ConcreteCategory.congr_hom e.hom_inv_id y)).symm.trans hy
  exact (QuotientAddGroup.eq_zero_iff _).1 hy

private theorem tensor_transition (D : TensorTower E) (F : Crystal H)
    (c : EmbeddedChart E) (n k : ℕ) :
    Function.Surjective ((((D.diagram.obj F).map (homOfLE (Nat.le_succ n)).op).f k).hom.app (op c.U.1)) := by
  obtain ⟨f, hf, hover⟩ := tensor_step c n
  apply surjective_of_generators _ F c n k ((HomologicalComplex.eval _ upN k).mapIso (D.chartIso F c n))
  intro m z
  obtain ⟨x, rfl⟩ := coefficients_surjective F f hf m
  choose t ht using fun i ↦ hf (z i)
  have he : f.ring ∘ t = z := funext ht
  refine ⟨(D.chartIso F c (n+1)).inv.f k (localForm F c (n+1) k x t), ?_⟩
  have h := D.laws.restrict_form F c c (Nat.le_succ n) f hover k x t
  dsimp only at h
  have hi : (homOfLE f.openLE).op = 𝟙 (op c.U.1) := rfl
  erw [hi, CategoryTheory.Functor.map_id, he] at h
  exact h

private theorem embedded_basis (E : Embedding H) :
    TopologicalSpace.Opens.IsBasis (Set.range fun c : EmbeddedChart E ↦ c.U.1) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨V, hv, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (show H.f x ∈ (⊤ : H.S.scheme.Opens) from trivial)
  obtain ⟨c, hc, hu, _⟩ := framed_chart_within E ⟨V, hv⟩ U x hx hy
  exact ⟨_, ⟨c, rfl⟩, hc, hu⟩

/-- Paper: GB Lemma 6.2.7, p. 36. On the basis of embedded affine charts
tensor transitions are surjective and principal pairs have surjective
difference maps. Thus the levelwise sections compute the derived limit. -/
private theorem tensor_basis_acyclic (D : TensorTower E) (F : Crystal H) (k : ℕ) :
    lim.rightAcyclic (((towerDegrees _).obj (D.diagram.obj F)).X k) := by
  apply (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat lim _).2
  apply tower_acyclic H.X.carrier _ _ (embedded_basis E)
  · rintro _ ⟨c, rfl⟩
    apply towerSubtraction_surjective
    exact fun n ↦ tensor_transition D F c n k
  · intro U hu n I
    refine AffineTests.acyclic (X := H.X) ?_ ?_ _ ?_ I U hu
    · rintro _ ⟨c, rfl⟩
      exact c.U.2
    · rintro _ ⟨c, rfl⟩
      exact (D.principal_cover F n k c).1
    · rintro _ ⟨c, rfl⟩
      exact (D.principal_cover F n k c).2

private theorem tensor_extend_acyclic (D : TensorTower E) (F : Crystal H) (i : ℤ) :
    lim.rightAcyclic (((extendTower _).obj (D.diagram.obj F)).obj.X i) := by
  let K := (towerDegrees _).obj (D.diagram.obj F)
  let e := ComplexShape.embeddingUpNat
  apply (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat lim _).2
  intro j hj
  cases i with
  | ofNat k =>
    have h := (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat lim _).1
      (tensor_basis_acyclic D F k) j hj
    exact h.of_iso ((lim.rightDerived j).mapIso ((e.extendFunctorCompEvalIso _
      (i := k) (i' := (k : ℤ)) rfl).app K))
  | negSucc n =>
    have hz := K.isZero_extend_X e (.negSucc n) (fun a ↦ by
      simp only [e, ComplexShape.embeddingUpNat_f]
      omega)
    have := hz.injective
    cases j with
    | zero => omega
    | succ j => exact lim.isZero_rightDerived_obj_injective_succ j ((K.extend e).X (.negSucc n))

end

private theorem completion_iso {E : Embedding H} (D : TensorTower E) :
    let V := TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier
    Nonempty (D.diagram ⋙ extendTower V ⋙ DerivedCategory.Plus.Q ⋙ lim.rightDerivedFunctorPlus ≅
      completedDeRham D ⋙ toDerivedPlus V) := by
  intro V
  let L := lim (J := ℕᵒᵖ) (C := V)
  let α := Functor.whiskerLeft (D.diagram ⋙ extendTower V) L.rightDerivedFunctorPlusUnit
  have : IsIso α := (NatTrans.isIso_iff_isIso_app α).2 fun F ↦
    derivedUnit_of_acyclic L ((extendTower V).obj (D.diagram.obj F)) (tensor_extend_acyclic D F)
  exact ⟨(asIso α).symm ≪≫ Functor.isoWhiskerLeft D.diagram (towerOrdinaryIso V)⟩

end

section DirectImage

open TopologicalSpace
local notation "JX" => Opens.grothendieckTopology H.X.carrier
attribute [local instance] ModuleCat.hasLimitsOfShape

/-- Paper: GB Definition 6.1.1, p. 30. The functor underlying u sends an
affine crystalline object to its closed open in X. -/
@[expose] def closedOpen (H : Situation.{u}) : Object H ⥤ H.X.Opens where
  obj T := T.chart.U.1
  map f := homOfLE f.openLE

/-- Exact sheafification for module-valued presheaves on the crystalline basis. -/
theorem hasModuleSheafify (H : Situation.{u}) :
    HasSheafify (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) := by
  let A := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
  have : ∀ T : Object H, PreservesColimitsOfShape ((zariski H).Cover T)ᵒᵖ (forget A) := by
    intro T
    exact comp_preservesColimitsOfShape
      (forget₂ A AddCommGrpCat.{u+1}) (forget AddCommGrpCat.{u+1})
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

/-- Zariski sheafification of modules in the universe of crystalline sections. -/
theorem hasZariskiModuleSheafify (H : Situation.{u}) :
    HasSheafify (Opens.grothendieckTopology H.X.carrier)
      (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) := by
  let A := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
  let J := Opens.grothendieckTopology H.X.carrier
  have : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{u+1}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u+1, u+1, u, u} _
  have : ∀ U : H.X.Opens, PreservesColimitsOfShape (J.Cover U)ᵒᵖ (forget A) := by
    intro U
    exact comp_preservesColimitsOfShape
      (forget₂ A AddCommGrpCat.{u+1}) (forget AddCommGrpCat.{u+1})
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

attribute [local instance] hasModuleSheafify hasZariskiModuleSheafify

/-- Paper: GB Definition 6.1.1, p. 30. The inverse image of a Zariski sheaf
of modules over the constant base ring, via restriction to the closed opens
and sheafification on the crystalline site. -/
def inverseImage (H : Situation.{u}) :=
  sheafToPresheaf (Opens.grothendieckTopology H.X.carrier) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ⋙
    (Functor.whiskeringLeft _ _ _).obj (closedOpen H).op ⋙ presheafToSheaf (zariski H) _

section

private theorem localizedThickeningCompatible {A B : DividedPowerRing.{u}} (i : A →+* B)
    (hi : DividedPowerRing.IsCompatible A B i) (b : B) :
    let L := Localization.Away b
    let δ := B.dividedPowers.mapOfIsLocalization (.powers b) L
    DividedPowerRing.IsCompatible A (DividedPowerRing.of L _ δ) ((algebraMap B L).comp i) := by
  let L := Localization.Away b
  let l := algebraMap B L
  let δ := B.dividedPowers.mapOfIsLocalization (.powers b) L
  obtain ⟨γ, hA, hB⟩ := hi
  let ε := γ.mapOfIsLocalization (.powers b) L
  have hε := γ.isDPMorphism_mapOfIsLocalization (.powers b) L
  have hd : δ.IsDPMorphism ε (RingHom.id L) :=
    (B.dividedPowers.isDPMorphism_mapOfIsLocalization_iff (.powers b) L ε _).2 (hε.comp _ hB)
  have he : (B.ideal + A.ideal.map i).map l = B.ideal.map l + A.ideal.map (l.comp i) := by
    rw [Ideal.add_eq_sup, Ideal.add_eq_sup, Ideal.map_sup, Ideal.map_map]
  change ∃ ε' : DividedPowers (B.ideal.map l + A.ideal.map (l.comp i)),
    A.dividedPowers.IsDPMorphism ε' (l.comp i) ∧ δ.IsDPMorphism ε' (RingHom.id L)
  rw [← he]
  exact ⟨ε, hε.comp _ hA, hd⟩

private theorem localizedThickening (T : Object H) (b : T.D.B) :
    ∃ (W : Object H) (f : W ⟶ T),
      W.chart.U.1 = H.X.basicOpen (T.D.augmentation b) ∧
      IsRestriction f ∧ Set.range (PrimeSpectrum.comap f.ring) = PrimeSpectrum.basicOpen b := by
  let c : Chart H :=
    ⟨T.chart.V, ⟨_, T.chart.U.2.basicOpen (T.D.augmentation b)⟩,
      (H.X.basicOpen_le (T.D.augmentation b)).trans T.chart.over⟩
  let hU : c.U.1 ≤ T.chart.U.1 := H.X.basicOpen_le _
  let w : T.chart.base.R →+* c.base.R := (H.X.presheaf.map (homOfLE hU).op).hom
  let L := Localization.Away b
  let l := algebraMap T.D.B L
  let i := algebraMap T.chart.A T.D.B
  let δ := T.D.B.dividedPowers.mapOfIsLocalization (.powers b) L
  let B := DividedPowerRing.of L _ δ
  let : Algebra c.A B := (l.comp i).toAlgebra
  let π := T.D.augmentation.toRingHom
  let : Algebra T.chart.base.R c.base.R := w.toAlgebra
  have hw : IsLocalization.Away (T.D.augmentation b) c.base.R :=
    T.chart.U.2.isLocalization_basicOpen (T.D.augmentation b)
  have hpow : (Submonoid.powers b).map π = .powers (T.D.augmentation b) :=
    Submonoid.map_powers π b
  have : IsLocalization ((Submonoid.powers b).map π) c.base.R := hpow.symm ▸ hw
  let α : L →+* c.base.R := IsLocalization.map _ π (Submonoid.powers b).le_comap_map
  have hα : α.comp l = w.comp π :=
    IsLocalization.map_comp (M := .powers b) (T := (Submonoid.powers b).map π)
      (Submonoid.powers b).le_comap_map
  have hπ : π.comp i = algebraMap T.chart.A T.chart.base.R := RingHom.ext T.D.augmentation.commutes
  have hbase : w.comp (algebraMap T.chart.A T.chart.base.R) = algebraMap c.A c.base.R :=
    congrArg CommRingCat.Hom.hom (H.f.appLE_map T.chart.over (homOfLE hU).op)
  have hc : α.comp (l.comp i) = algebraMap c.A c.base.R := by
    rw [← RingHom.comp_assoc, hα, RingHom.comp_assoc, hπ, hbase]
  have hpd := T.D.B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) L
  have hbound : ∃ m n : ℕ+, ((m : ℕ) : L) • δ.pdFiltration n = ⊥ := by
    obtain ⟨m, n, hn⟩ := T.D.bounded
    refine ⟨m, n, ?_⟩
    rw [← hpd.map_pdFiltration_eq rfl n, ← map_natCast l, ← Ideal.map_pointwise_smul,
      hn, Ideal.map_bot]
  let D : Cris c.base :=
    { B := B
      alg := (l.comp i).toAlgebra
      compatible := localizedThickeningCompatible i T.D.compatible b
      augmentation := { __ := α, commutes' := RingHom.congr_fun hc }
      surjective := IsLocalization.map_surjective_of_surjective (.powers b) L c.base.R
        (g := π) T.D.surjective
      ker_eq := (IsLocalization.ker_map (S := L) c.base.R π hpow).trans
        (congrArg (Ideal.map l) T.D.ker_eq)
      bounded := hbound }
  let W : Object H := ⟨c, D⟩
  let f : W ⟶ T :=
    ⟨le_rfl, hU, l, hpd, fun a ↦ by
      change l (i a) = l (i (H.S.scheme.presheaf.map ((𝟙 T.chart.V.1).op) a))
      rw [op_id, H.S.scheme.presheaf.map_id]
      rfl,
      RingHom.congr_fun hα⟩
  exact ⟨W, f, rfl, ⟨Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of T.D.B) b, rfl⟩, PrimeSpectrum.localization_away_comap_range L b⟩

private theorem closedOpen_cocontinuous (H : Situation.{u}) :
    (closedOpen H).IsCocontinuous (zariski H) (Opens.grothendieckTopology H.X.carrier) := by
  constructor
  intro T S hS
  rw [Opens.mem_grothendieckTopology] at hS
  rw [zariski, GrothendieckTopology.mem_sInf]
  intro J hJ
  apply hJ T
  intro p
  let π := T.D.augmentation.toRingHom
  have hπ : Function.Surjective (PrimeSpectrum.comap π) := by
    apply (PrimeSpectrum.isHomeomorph_comap π ?_ ?_).surjective
    · intro x
      obtain ⟨y, hy⟩ := T.D.surjective x
      exact ⟨1, Nat.zero_lt_one, y, hy.trans (pow_one x).symm⟩
    · change RingHom.ker T.D.augmentation.toRingHom ≤ nilradical T.D.B
      rw [T.D.ker_eq]
      obtain ⟨n, hn⟩ := T.factorial_bound
      intro x hx
      refine mem_nilradical.mpr ⟨n, ?_⟩
      rw [← T.D.B.dividedPowers.factorial_mul_dpow_eq_pow hx, ← Ideal.mem_bot, ← hn]
      exact Submodule.smul_mem_pointwise_smul _ _ _
        (T.D.B.dividedPowers.dpow_mem_pdFiltration_of_le le_rfl hx)
  obtain ⟨q, rfl⟩ := hπ p
  let x := T.chart.U.2.fromSpec q
  have hx : x ∈ (closedOpen H).obj T := by
    change x ∈ (T.chart.U.1 : Set H.X)
    rw [← T.chart.U.2.range_fromSpec]
    exact Set.mem_range_self q
  obtain ⟨V, a, ha, hxa⟩ := hS x hx
  obtain ⟨v, hv, hxv⟩ := T.chart.U.2.exists_basicOpen_le ⟨x, hxa⟩ hx
  obtain ⟨b, hb⟩ := T.D.surjective v
  obtain ⟨W, f, hW, hf, hr⟩ := localizedThickening T b
  have hWV : W.chart.U.1 ≤ V := (hW.trans (congrArg (H.X.basicOpen (U := T.chart.U.1)) hb)).le.trans hv
  refine ⟨W, f, ?_, hf, ?_⟩
  · exact S.downward_closed ha (homOfLE hWV)
  · rw [hr]
    have hq := SetLike.ext_iff.mp (T.chart.U.2.fromSpec_preimage_basicOpen v) q
    change q ∈ PrimeSpectrum.basicOpen (T.D.augmentation b)
    rw [hb]
    exact hq.mp hxv

end

section

private def sheafifiedRestrictionAdjunction {C D A : Type*}
    [Category* C] [Category* D] [Category* A] (G : C ⥤ D)
    (J : GrothendieckTopology C) (J₀ : GrothendieckTopology D)
    [HasWeakSheafify J A] [G.IsCocontinuous J J₀]
    [∀ P : Cᵒᵖ ⥤ A, G.op.HasPointwiseRightKanExtension P] :
    (sheafToPresheaf J₀ A ⋙ (Functor.whiskeringLeft _ _ _).obj G.op ⋙ presheafToSheaf J A) ⊣
      G.sheafPushforwardCocontinuous A J J₀ :=
  ((G.op.ranAdjunction A).comp (sheafificationAdjunction J A)).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf J₀ A) (Functor.FullyFaithful.id _) (Iso.refl _)
    (G.sheafPushforwardCocontinuousCompSheafToPresheafIso A J J₀).symm

end

/-- Paper: GB Definition 6.1.1, p. 30. The right adjoint is the crystalline
to Zariski direct image on module sheaves. -/
theorem inverseImage_leftAdjoint (H : Situation.{u}) : (inverseImage H).IsLeftAdjoint := by
  have := closedOpen_cocontinuous H
  exact (sheafifiedRestrictionAdjunction (A := ModuleCat.{u+1} Γ(H.S.scheme, ⊤))
    (closedOpen H) (zariski H) (Opens.grothendieckTopology H.X.carrier)).isLeftAdjoint

attribute [local instance] inverseImage_leftAdjoint

/-- The abelian category of crystalline sheaves of base modules has enough injectives. -/
theorem enoughModuleInjectives (H : Situation.{u}) :
    EnoughInjectives (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) := by
  let A := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
  have : AB5 A := ⟨fun J _ _ ↦
    HasExactColimitsOfShape.domain_of_functor J (forget₂ A AddCommGrpCat.{u+1})⟩
  have : IsGrothendieckAbelian.{u+1} A := {}
  have : IsGrothendieckAbelian.{u+1} (Sheaf (zariski H) A) := {}
  infer_instance

/-- Zariski sheaves of modules over the base ring have enough injectives. -/
theorem enoughZariskiModuleInjectives (H : Situation.{u}) :
    EnoughInjectives (Sheaf (Opens.grothendieckTopology H.X.carrier) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) := by
  let A := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
  have : AB5 A := ⟨fun J _ _ ↦
    HasExactColimitsOfShape.domain_of_functor J (forget₂ A AddCommGrpCat.{u+1})⟩
  have : IsGrothendieckAbelian.{u+1} A := {}
  let e : H.X.Opens ≌ AsSmall.{u+1} H.X.Opens := AsSmall.equiv
  let J₀ := Opens.grothendieckTopology H.X.carrier
  let J := e.inverse.inducedTopology J₀
  have : e.symm.inverse.IsDenseSubsite J₀ J := by
    change e.functor.IsDenseSubsite J₀ (e.inverse.inducedTopology J₀)
    infer_instance
  have : HasSheafify J A := e.symm.hasSheafify J J₀ A
  have : IsGrothendieckAbelian.{u+1} (Sheaf J A) := {}
  exact EnoughInjectives.of_equivalence (e.sheafCongr J₀ J A).functor

attribute [local instance] enoughModuleInjectives enoughZariskiModuleInjectives

section

open TopologicalSpace

variable {X : TopCat.{u}} {V : Type*} [Category* V] [Abelian V]
local notation "J" => Opens.grothendieckTopology X

private theorem localW {P Q : (Opens X)ᵒᵖ ⥤ V} (f : P ⟶ Q)
    (h : ∀ U : Opens X, ∀ x ∈ U, ∃ W : Opens X, x ∈ W ∧ W ≤ U ∧ IsIso (f.app (op W))) :
    (J).W f := by
  let B : ObjectProperty (Opens X) := fun W ↦ IsIso (f.app (op W))
  have : B.ι.IsCoverDense J := by
    constructor
    intro U x hx
    obtain ⟨W, hxW, hW, hi⟩ := h U x hx
    exact ⟨W, homOfLE hW, ⟨⟨⟨W, hi⟩, 𝟙 _, homOfLE hW, Category.id_comp _⟩⟩, hxW⟩
  let r := Functor.whiskerLeft B.ι.op f
  have : IsIso r := (NatTrans.isIso_iff_isIso_app r).2 (fun W ↦ W.unop.property)
  intro Z hZ
  let T : Sheaf J V := ⟨Z, hZ⟩
  let e (A : (Opens X)ᵒᵖ ⥤ V) :=
    Functor.IsCoverDense.restrictHomEquivHom (G := B.ι) (ℱ := A) (ℱ' := T)
  constructor
  · intro i j hij
    exact (e Q).symm.injective ((cancel_epi r).1 (congrArg (e P).symm hij))
  · intro i
    refine ⟨e Q (inv r ≫ (e P).symm i), (e P).symm.injective ?_⟩
    change r ≫ (e Q).symm (e Q _) = _
    rw [Equiv.symm_apply_apply, IsIso.hom_inv_id_assoc]

variable [HasSheafify (Opens.grothendieckTopology X) V]

private def LocallyQuasiIso {P Q : CochainComplex (Sheaf J V) ℕ} (f : P ⟶ Q) : Prop :=
  ∀ U : Opens X, ∀ x ∈ U, ∃ W : Opens X, x ∈ W ∧ W ≤ U ∧
    QuasiIso (((sheafToPresheaf J V ⋙ (evaluation _ _).obj (op W)).mapHomologicalComplex upN).map f)

private theorem localQuasiIso {P Q : CochainComplex (Sheaf J V) ℕ} (f : P ⟶ Q)
    (h : LocallyQuasiIso f) : QuasiIso f := by
  let F := sheafToPresheaf J V
  let G := presheafToSheaf J V
  let e : F ⋙ G ≅ 𝟭 _ := asIso (sheafificationAdjunction J V).counit
  let u := NatIso.mapHomologicalComplex e upN ≪≫ Functor.mapHomologicalComplexIdIso _ upN
  let g := (F.mapHomologicalComplex upN).map f
  have hi (i : ℕ) : (J).W (HomologicalComplex.homologyMap g i) := by
    apply localW
    intro U x hx
    obtain ⟨W, hxW, hW, he⟩ := h U x hx
    refine ⟨W, hxW, hW, ?_⟩
    let E := (evaluation _ V).obj (op W)
    let s := (HomologicalComplex.shortComplexFunctor _ upN i).map g
    exact ((MorphismProperty.isomorphisms V).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso
        (ShortComplex.homologyFunctorIso E)).app (Arrow.mk s))).1
          ((ShortComplex.quasiIso_iff _).1 ((quasiIsoAt_iff _ i).1 (he.quasiIsoAt i)))
  have hg : QuasiIso ((G.mapHomologicalComplex upN).map g) := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff]
    let s := (HomologicalComplex.shortComplexFunctor _ upN i).map g
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso
        (ShortComplex.homologyFunctorIso G)).app (Arrow.mk s))).2
          ((GrothendieckTopology.W_iff _ _).1 (hi i))
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (u.app P) (u.app Q)
    (u.hom.naturality f).symm)).1 hg

end

section

open Stacks.DerivedIndexing HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns

variable {A V : Type*} [Category* A] [Abelian A] [Category* V] [Abelian V]

private theorem derived_map_iso {G K : CochainComplex V ℕ} (f : G ⟶ K) [QuasiIso f] :
    IsIso ((toDerivedPlus V).map f) := by
  have h : IsIso (DerivedCategory.Plus.ι.map ((toDerivedPlus V).map f)) := by
    change IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat))
    have := (HomologicalComplex.quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).2 inferInstance
    infer_instance
  exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι

end

section
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- For coefficients in A-modules, the section identification also
transports the base scalar action on exact exterior monomials. -/
private def ReadsLinearly (F : Crystal H)
    (K : CochainComplex (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ) : Prop :=
  ∃ e : FormsRead (forget₂ _ AddCommGrpCat.{u+1}) F K,
    ∀ (T : Object H) [Algebra.FiniteType T.chart.A T.chart.base.R] (k : ℕ) (a : Γ(H.S.scheme, ⊤)) m b,
      let r : (rings H).obj (op T) := algebraMap T.chart.A T.D.B
        (H.S.scheme.presheaf.map (homOfLE le_top).op a)
      e.read T k (basisForm F T k (r • m) b) =
        a • (show (K.X k).obj.obj (op T) from e.read T k (basisForm F T k m b))

private def OnFrames (E : Embedding H)
    {K L : CochainComplex (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ} (f : K ⟶ L) : Prop :=
  ∀ c : EmbeddedChart E, c.V.1 = ⊤ → Nonempty c.P.Frame →
    QuasiIso (((sheafToPresheaf JX _ ⋙ (evaluation _ _).obj (op c.U.1)).mapHomologicalComplex upN).map f)

private theorem OnFrames.quasiIso [IsAffine H.S.scheme] {E : Embedding H}
    {K L : CochainComplex (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ} {f : K ⟶ L}
    (h : OnFrames E f) : QuasiIso f := by
  apply localQuasiIso
  intro U x hx
  obtain ⟨c, hx', hu, hc, hf⟩ := framed_chart_within E ⟨⊤, isAffineOpen_top _⟩ U x hx trivial
  exact ⟨c.U.1, hx', hu, h c hc hf⟩

section
open BasisComplex
attribute [local instance] BasisComplex.finiteType
variable [LocallyOfFiniteType H.f]

private theorem reads_linear (F : Crystal H) : ReadsLinearly F (linear F) := by
  refine ⟨{ read := fun T _ k ↦ linearRead F T k
            differential := fun T _ k x ↦ linearRead_d F T k x
            restrict := fun {_ _} _ _ f k m b ↦ linearRead_restrict F f k m b }, ?_⟩
  intro T _ k a m b
  exact linearRead_scalar F T k a m b

private def linearDegreeZeroIso {E : Embedding H} {D : TensorTower E} {F : Crystal H}
    (L : LinearRealization D F) : L.sheaf ≅ (linear F).X 0 := by
  let a := L.laws.coefficient.choose
  have ha := L.laws.coefficient.choose_spec
  let e (T : (Object H)ᵒᵖ) :
      L.sheaf.obj.obj T ≃ₗ[Γ(H.S.scheme, ⊤)] ((linear F).X 0).obj.obj T :=
    { toAddEquiv := (a T.unop).trans ((emptyWedge F T.unop).trans (linearRead F T.unop 0))
      map_smul' := fun r m ↦ by
        let z : Fin 0 → T.unop.D.B := Fin.elim0
        change linearRead F T.unop 0 (emptyWedge F T.unop (a T.unop (r • m))) =
          r • linearRead F T.unop 0 (emptyWedge F T.unop (a T.unop m))
        rw [emptyWedge_apply F T.unop _ z, emptyWedge_apply F T.unop _ z, ha.2]
        exact linearRead_scalar F T.unop 0 r _ _ }
  refine (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun T ↦ (e T).toModuleIso) ?_)
  intro T U f
  apply ModuleCat.hom_ext
  ext m
  let z : Fin 0 → T.unop.D.B := Fin.elim0
  change linearRead F U.unop 0 (emptyWedge F U.unop (a U.unop (L.sheaf.obj.map f m))) =
    ((linear F).X 0).obj.map f (linearRead F T.unop 0 (emptyWedge F T.unop (a T.unop m)))
  have he := ha.1 U.unop T.unop f.unop m
  rw [Quiver.Hom.op_unop] at he
  erw [he, emptyWedge_apply F T.unop _ z, emptyWedge_apply F U.unop _ (f.unop.ring ∘ z)]
  exact (linearRead_restrict F f.unop 0 _ _).symm

private theorem direct_face_eq
    (M N : Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))
    (q : (FirstOrder.jet H).op ⋙ M.obj ⟶ N.obj) (a b : M ⟶ N)
    (ha : a.hom = Functor.whiskerRight (NatTrans.op (FirstOrder.projection H .left)) M.obj ≫ q)
    (hb : b.hom = Functor.whiskerRight (NatTrans.op (FirstOrder.projection H .right)) M.obj ≫ q) :
    (inverseImage H).rightAdjoint.map a = (inverseImage H).rightAdjoint.map b := by
  let adj := Adjunction.ofIsLeftAdjoint (inverseImage H)
  apply (adj.homEquiv ((inverseImage H).rightAdjoint.obj M) N).symm.injective
  rw [← Category.id_comp ((inverseImage H).rightAdjoint.map a), ← Category.id_comp ((inverseImage H).rightAdjoint.map b),
    adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_right_symm]
  let G := (closedOpen H).op ⋙ ((inverseImage H).rightAdjoint.obj M).obj
  let e := sheafificationAdjunction (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))
  apply (e.homEquiv G N).injective
  erw [e.homEquiv_naturality_right, e.homEquiv_naturality_right]
  let t := e.homEquiv G M ((adj.homEquiv _ _).symm (𝟙 ((inverseImage H).rightAdjoint.obj M)))
  change t ≫ a.hom = t ≫ b.hom
  rw [ha, hb, ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ q)
  apply NatTrans.ext
  funext X
  have hi : (closedOpen H).map (FirstOrder.face X.unop .left) =
      (closedOpen H).map (FirstOrder.face X.unop .right) := Subsingleton.elim _ _
  have hg : G.map (FirstOrder.face X.unop .left).op = G.map (FirstOrder.face X.unop .right).op :=
    congrArg (fun f : (closedOpen H).obj (FirstOrder.obj X.unop) ⟶ (closedOpen H).obj X.unop ↦
      ((inverseImage H).rightAdjoint.obj M).obj.map f.op) hi
  exact (t.naturality (FirstOrder.face X.unop .left).op).symm.trans
    ((congrArg (· ≫ t.app (op (FirstOrder.obj X.unop))) hg).trans
      (t.naturality (FirstOrder.face X.unop .right).op))

/-- Paper: GB Proposition 6.3.3, p. 41. The same two faces are equal
after direct image because they fix the closed open. -/
private theorem linear_positive_forms (F : Crystal H) (k : ℕ) (hk : 0 < k) (j : ℕ) :
    let P := (inverseImage H).rightAdjoint
    IsZero ((P.rightDerived j).obj ((linear F).X k)) := by
  intro P
  have := FirstOrder.cocontinuous H
  obtain ⟨r, hl, hr⟩ := FirstOrder.linear_faces F k hk
  let I := injectiveResolution ((linear F).X k)
  apply (I.isoRightDerivedObj P j).isZero_iff.2
  exact FirstOrder.derived_vanishing_of_faces (FirstOrder.jet H)
    (FirstOrder.projection H .left) (FirstOrder.projection H .right) r hl hr P direct_face_eq I j

end

/-- Paper: GB Proposition 6.3.3, p. 41. The projection to degree zero
has kernel killed by derived direct image. -/
private theorem linear_forms_projection [IsAffine H.S.scheme] {E : Embedding H}
    (D : TensorTower E) (F : Crystal H) (L : LinearRealization D F) :
    ∃ (K : CochainComplex (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ)
      (p : K ⟶ (CochainComplex.single₀ _).obj L.sheaf),
      ReadsLinearly F K ∧ FormsProjection (inverseImage H).rightAdjoint p := by
  have : LocallyOfFiniteType H.f := by rw [← E.over]; infer_instance
  let e := linearDegreeZeroIso L
  let p := (CochainComplex.toSingle₀Equiv _ _).symm e.inv
  have hp : IsIso (p.f 0) := by
    dsimp only [p]
    rw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
    infer_instance
  obtain ⟨hs, hb⟩ := projection_kernel p hp
  exact ⟨BasisComplex.linear F, p, reads_linear F, kernel p, kernel.ι p, kernel.condition p, hs,
    positive_kernel_killed _ (BasisComplex.linear F) (linear_positive_forms F) _ hb⟩


section
open TopologicalSpace
attribute [local instance] sheafCompose_preservesZero
section
variable {W : Type*} [Category* W] [Abelian W] [HasSheafify (zariski H) W] [HasSheafify (Opens.grothendieckTopology H.X.carrier) W]
  {U : W ⥤ AddCommGrpCat.{u+1}} [U.Additive] [GrothendieckTopology.HasSheafCompose (Opens.grothendieckTopology H.X.carrier) U]
  {E : Embedding H} {F : Crystal H} {D : TensorTower E}
  {C : ℕᵒᵖ ⥤ CochainComplex (Sheaf (Opens.grothendieckTopology H.X.carrier) W) ℕ}
  {K : CochainComplex (Sheaf (zariski H) W) ℕ}
variable (t : C ⋙ (sheafCompose (Opens.grothendieckTopology H.X.carrier) U).mapHomologicalComplex upN ≅ D.diagram.obj F ⋙ liftAbelianComplex H)


private def towerRead (a : EmbeddedChart E) (n k : ℕ) :
    (localComplex F a n).X k ≃+ U.obj (((C.obj (op n)).X k).obj.obj (op a.U.1)) :=
  let i := (sheafToPresheaf (Opens.grothendieckTopology H.X.carrier) AddCommGrpCat.{u+1} ⋙ (evaluation _ _).obj (op a.U.1)).mapIso
    (HomologicalComplex.Hom.isoApp (t.app (op n)) k)
  let j := (HomologicalComplex.eval _ upN k).mapIso (D.chartIso F a n)
  (j.symm.addCommGroupIsoToAddEquiv.trans AddEquiv.ulift.symm).trans i.symm.addCommGroupIsoToAddEquiv

private theorem towerRead_d (a : EmbeddedChart E) (n k : ℕ) (x : (localComplex F a n).X k) :
    towerRead t a n (k+1) ((localComplex F a n).d k (k+1) x) =
      U.map (((C.obj (op n)).d k (k+1)).hom.app (op a.U.1)) (towerRead t a n k x) := by
  let j := (D.chartIso F a n).inv
  let f := t.inv.app (op n)
  have hj := ConcreteCategory.congr_hom (j.comm k (k+1)) x
  have hf := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (sheafToPresheaf _ _).map (f.comm k (k+1))) (op a.U.1)) (ULift.up (j.f k x))
  exact (congrArg (fun y ↦ (f.f (k+1)).hom.app (op a.U.1) (ULift.up y)) hj.symm).trans hf.symm

private theorem towerRead_restrict (a b : EmbeddedChart E) {r s : ℕ} (h : r ≤ s)
    (f : a.level r ⟶ b.level s)
    (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient s = a.toAmbient r)
    (k : ℕ) (m) (z) :
    U.map (((C.obj (op r)).X k).obj.map (homOfLE f.openLE).op)
      (U.map (((C.map (homOfLE h).op).f k).hom.app (op b.U.1))
        (towerRead t b s k (localForm F b s k m z))) =
      towerRead t a r k (localForm F a r k (((coefficients H).obj F).map f.op m) (f.ring ∘ z)) := by
  let x := (D.chartIso F b s).inv.f k (localForm F b s k m z)
  let g := (homOfLE h).op
  let l := (homOfLE f.openLE).op
  let j := (D.diagram.obj F).map g
  let u := ((t.inv.app (op r)).f k).hom
  have ht := NatTrans.congr_app (congrArg (fun v ↦ (v.f k).hom) (t.inv.naturality g)) (op b.U.1)
  have hx := ConcreteCategory.congr_hom ht (ULift.up x)
  have hu := ConcreteCategory.congr_hom (u.naturality l) (ULift.up ((j.f k).hom.app (op b.U.1) x))
  let q := ((HomologicalComplex.eval _ upN k).mapIso (D.chartIso F a r)).addCommGroupIsoToAddEquiv
  have he := q.eq_symm_apply.mpr (D.laws.restrict_form F a b h f hf k m z)
  exact (congrArg (U.map (((C.obj (op r)).X k).obj.map l)) hx.symm).trans
    (hu.symm.trans (congrArg (fun y ↦ u.app (op a.U.1) (ULift.up y)) he))

private theorem towerRead_ext [U.Faithful] (a : EmbeddedChart E) (n k : ℕ) {B : W}
    {f g : ((C.obj (op n)).X k).obj.obj (op a.U.1) ⟶ B}
    (h : ∀ m z, U.map f (towerRead t a n k (localForm F a n k m z)) =
      U.map g (towerRead t a n k (localForm F a n k m z))) : f = g := by
  let w := towerRead t a n k
  have he := localComplex_addHom_ext F a n k ((U.map f).hom.comp w.toAddMonoidHom)
    ((U.map g).hom.comp w.toAddMonoidHom) h
  apply U.map_injective
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨y, rfl⟩ := w.surjective x
  exact DFunLike.congr_fun he y

variable (P : Sheaf (zariski H) W ⥤ ℕᵒᵖ ⥤ Sheaf (Opens.grothendieckTopology H.X.carrier) W) [P.Additive]
private def valueIso (b : ∀ a : EmbeddedChart E, P ⋙ (Functor.whiskeringRight _ _ _).obj
    (sheafToPresheaf (Opens.grothendieckTopology H.X.carrier) W ⋙ (evaluation _ _).obj (op a.U.1)) ≅
    sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (Envelope.tower a))
    (a : EmbeddedChart E) (n k : ℕ) :
    ((P.obj (K.X k)).obj (op n)).obj.obj (op a.U.1) ≅ (K.X k).obj.obj (op (a.level n)) :=
  ((b a).app (K.X k)).app (op n)

private local instance levelFinite (a : EmbeddedChart E) (n : ℕ) :
    Algebra.FiniteType (a.level n).chart.A (a.level n).chart.base.R := a.finiteType

private theorem towerComparison [U.Faithful] (e : FormsRead U F K)
    (b : ∀ a : EmbeddedChart E, P ⋙ (Functor.whiskeringRight _ _ _).obj
    (sheafToPresheaf (Opens.grothendieckTopology H.X.carrier) W ⋙ (evaluation _ _).obj (op a.U.1)) ≅
    sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (Envelope.tower a))
    (hb : ∀ (Y : Sheaf (zariski H) W) (a d : EmbeddedChart E) (hv : a.V.1 ≤ d.V.1)
        (hu : a.U.1 ≤ d.U.1) (n : ℕ),
        ((P.obj Y).obj (op n)).obj.map (homOfLE hu).op ≫ ((b a).hom.app Y).app (op n) =
          ((b d).hom.app Y).app (op n) ≫ Y.obj.map
            (envelope_restriction a d hv hu (le_refl n)).choose.op)
    (v : ∀ (a : EmbeddedChart E) (n k : ℕ),
      (((C.obj (op n)).X k).obj.obj (op a.U.1)) ≅ ((K.X k).obj.obj (op (a.level n))))
    (hv : ∀ (a : EmbeddedChart E) n k x,
      U.map (v a n k).hom (towerRead t a n k x) = e.read (a.level n) k x) :
    ∃ i : (towerDegrees (Sheaf (Opens.grothendieckTopology H.X.carrier) W)).obj C ≅ (P.mapHomologicalComplex upN).obj K,
      ∀ (a : EmbeddedChart E) n k x,
        U.map (((i.hom.f k).app (op n)).hom.app (op a.U.1) ≫ ((b a).hom.app (K.X k)).app (op n))
          (towerRead t a n k x) = e.read (a.level n) k x := by
  let w (a : EmbeddedChart E) (n : ℕᵒᵖ) k :=
    v a n.unop k ≪≫ (valueIso (K := K) P b a n.unop k).symm
  have hw (a : EmbeddedChart E) (n : ℕᵒᵖ) k :
      (w a n k).hom ≫ ((b a).hom.app (K.X k)).app n = (v a n.unop k).hom :=
    (Category.assoc _ _ _).trans ((congrArg ((v a n.unop k).hom ≫ ·)
      (valueIso (K := K) P b a n.unop k).inv_hom_id).trans (Category.comp_id _))
  have hr (a d : EmbeddedChart E) {r s : ℕ} (h : r ≤ s) (f : a.level r ⟶ d.level s)
      (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ d.toAmbient s = a.toAmbient r) (k : ℕ) :
      ((C.map (homOfLE h).op).f k).hom.app (op d.U.1) ≫
        ((C.obj (op r)).X k).obj.map (homOfLE f.openLE).op ≫ (v a r k).hom =
      (v d s k).hom ≫ (K.X k).obj.map f.op := by
    apply towerRead_ext t d s k
    intro m z
    erw [U.map_comp, U.map_comp, U.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, towerRead_restrict t a d h f hf, hv, hv]
    exact (e.restrict f k m z).symm
  obtain ⟨i, hi⟩ := Envelope.glue E ((towerDegrees _).obj C) ((P.mapHomologicalComplex upN).obj K) w
    (by
      intro a d hv hu n k
      apply (cancel_mono (((b a).hom.app (K.X k)).app n)).mp
      erw [Category.assoc, hw, Category.assoc, hb (K.X k) a d hv hu n.unop, ← Category.assoc, hw]
      have h := hr a d le_rfl (envelope_restriction a d hv hu (le_refl n.unop)).choose
        (envelope_restriction a d hv hu (le_refl n.unop)).choose_spec.1 k
      have hi : (homOfLE (le_refl n.unop)).op = 𝟙 n := rfl
      erw [hi, C.map_id, HomologicalComplex.id_f, Category.id_comp] at h
      exact h)
    (by
      intro a n m g k
      apply (cancel_mono (((b a).hom.app (K.X k)).app m)).mp
      erw [Category.assoc, hw, Category.assoc, ((b a).hom.app (K.X k)).naturality g,
        ← Category.assoc, hw]
      have h := hr a a (leOfHom g.unop) (envelope_restriction a a le_rfl le_rfl (leOfHom g.unop)).choose
        (envelope_restriction a a le_rfl le_rfl (leOfHom g.unop)).choose_spec.1 k
      have hi : (homOfLE (le_refl a.U.1)).op = 𝟙 (op a.U.1) := rfl
      erw [hi, CategoryTheory.Functor.map_id, Category.id_comp] at h
      exact h)
    (by
      intro a n k
      apply (cancel_mono (((b a).hom.app (K.X (k+1))).app n)).mp
      have h := NatTrans.congr_app ((b a).hom.naturality (K.d k (k+1))) n
      simp only [NatTrans.comp_app] at h
      erw [Category.assoc, h, ← Category.assoc, hw, Category.assoc, hw]
      apply towerRead_ext t a n.unop k
      intro m z
      erw [U.map_comp, U.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hv]
      exact (e.differential (a.level n.unop) k _).symm.trans
        ((hv _ _ _ _).symm.trans (congrArg (U.map (v a n.unop (k+1)).hom)
          (towerRead_d t a n.unop k _))))
  refine ⟨i, fun a n k x ↦ ?_⟩
  erw [hi, hw]
  exact hv a n k x

end
end
section
attribute [local instance] BasisComplex.finiteType ModuleCat.hasLimitsOfShape
variable {A : Type u} [CommRing A] {E : Embedding H}

private theorem step_surjective (a : EmbeddedChart E) (n : ℕ) :
    Function.Surjective (((Envelope.tower a).map (homOfLE (Nat.le_succ n)).op).unop.ring) := by
  obtain ⟨f, hf, he⟩ := tensor_step a n
  have eq : ((Envelope.tower a).map (homOfLE (Nat.le_succ n)).op).unop = f :=
    (envelope_restriction a a le_rfl le_rfl (Nat.le_succ n)).unique
      (envelope_restriction a a le_rfl le_rfl (Nat.le_succ n)).choose_spec.1 he
  rw [eq]
  exact hf

private theorem step_epi (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ)
    (hT : ∀ n : ℕ, Function.Surjective ((T.map (homOfLE (Nat.le_succ n)).op).unop.ring)) (n : ℕ) :
    Epi (T.map (homOfLE (Nat.le_succ n)).op) := by
  let f := (T.map (homOfLE (Nat.le_succ n)).op).unop
  have : Mono f := by
    constructor
    intro Z b c h
    apply Hom.ext
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hT n x
    exact congrArg (fun g ↦ g.ring y) h
  exact inferInstanceAs (Epi f.op)

variable [LocallyOfFiniteType H.f]
private theorem form_surjective (F : Crystal H) (k : ℕ) {T Y : Object H}
    (f : Y ⟶ T) (hf : Function.Surjective f.ring) :
    Function.Surjective ((BasisComplex.restrict F f).f k) := by
  let g := (BasisComplex.restrict F f).f k
  let q := QuotientAddGroup.mk' g.hom.range
  have hq : q = 0 := by
    apply BasisComplex.addHom_ext F Y k
    intro m z
    obtain ⟨x, rfl⟩ := coefficients_surjective F f hf m
    choose t ht using fun i ↦ hf (z i)
    have he : f.ring ∘ t = z := funext ht
    apply (QuotientAddGroup.eq_zero_iff _).2
    exact ⟨BasisComplex.form F T k x t, (BasisComplex.restrict_form F f k x t).trans (by rw [he])⟩
  intro y
  exact (QuotientAddGroup.eq_zero_iff _).1 (DFunLike.congr_fun hq y)

variable [HasSheafify (zariski H) (ModuleCat.{u+1} A)]

private theorem precision_term (F : Crystal H) (k : ℕ) (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ)
    (hT : ∀ n : ℕ, Function.Surjective ((T.map (homOfLE (Nat.le_succ n)).op).unop.ring))
    (S : Sheaf (zariski H) (ModuleCat.{u+1} A))
    (e : ∀ T, (BasisComplex.value F T).X k ≃+ S.obj.obj (op T))
    (he : ∀ {W T : Object H} (f : W ⟶ T) x,
      S.obj.map f.op (e T x) = e W ((BasisComplex.restrict F f).f k x))
    (I : InjectiveResolution S) :
    let B := sheafToPresheaf (zariski H) (ModuleCat.{u+1} A) ⋙
      (Functor.whiskeringLeft _ _ _).obj T
    QuasiIso (((B ⋙ lim).mapHomologicalComplex upN).map I.ι) := by
  let R := DividedPowerRing.of A ⊥ (dividedPowersBot _)
  apply precision_resolution (A := R) T (step_epi T hT) S I
  · intro n y
    obtain ⟨z, rfl⟩ := (e _).surjective y
    obtain ⟨w, rfl⟩ := form_surjective F k _ (hT n) z
    exact ⟨e _ w, he _ _⟩
  · intro X
    obtain ⟨M, hM, hloc⟩ := BasisComplex.principal_sections F k
    exact principal_resolution_sections ((BasisComplex.diagram H).obj F ⋙ HomologicalComplex.eval _ upN k)
      hM hloc S e he I X.unop

private theorem precision_complex (F : Crystal H) (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ)
    (hT : ∀ n : ℕ, Function.Surjective ((T.map (homOfLE (Nat.le_succ n)).op).unop.ring))
    {K I : CochainComplex (Sheaf (zariski H) (ModuleCat.{u+1} A)) ℕ}
    (j : K ⟶ I) (hj : QuasiIso j) (hI : ∀ k, Injective (I.X k))
    (e : ∀ k T, (BasisComplex.value F T).X k ≃+ (K.X k).obj.obj (op T))
    (he : ∀ k {W T : Object H} (f : W ⟶ T) x,
      (K.X k).obj.map f.op (e k T x) = e k W ((BasisComplex.restrict F f).f k x)) :
    let B := sheafToPresheaf (zariski H) (ModuleCat.{u+1} A) ⋙
      (Functor.whiskeringLeft _ _ _).obj T
    QuasiIso (((B ⋙ lim).mapHomologicalComplex upN).map j) := by
  intro B
  let Q := B ⋙ lim
  have : AB5 (ModuleCat.{u+1} A) := ⟨fun J _ _ ↦
    HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{u+1} A) AddCommGrpCat.{u+1})⟩
  have : IsGrothendieckAbelian.{u+1} (ModuleCat.{u+1} A) := {}
  have : IsGrothendieckAbelian.{u+1} (Sheaf (zariski H) (ModuleCat.{u+1} A)) := {}
  apply Functor.RightAcyclicCriterion.map_quasiIso_nat Q Q.rightAcyclic
  · exact fun X ↦ ⟨Injective.under X, Q.rightAcyclic_of_injective _, Injective.ι X, inferInstance⟩
  · intro L hL
    exact (Q.rightAcyclic_and_shortExact_map_of_shortExact L hL).2.1
  · intro k
    apply (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat Q _).2
    intro n hn
    let J := injectiveResolution (K.X k)
    let f := (Q.mapHomologicalComplex upN).map J.ι
    have : QuasiIso f := precision_term F k T hT (K.X k) (e k) (he k) J
    apply (J.isoRightDerivedObj Q n).isZero_iff.2
    apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    apply (exactAt_iff_of_quasiIsoAt f n).1
    exact HomologicalComplex.ExactAt.of_isZero
      (Q.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 (K.X k) n (Nat.ne_of_gt hn)))
  · exact fun k ↦ Q.rightAcyclic_of_injective _

end

section
local notation "emb" => ComplexShape.embeddingUpNat
private theorem resolveForms {A : Type*} [Category* A] [Abelian A] [EnoughInjectives A] (K : CochainComplex A ℕ) :
    ∃ (I : CochainComplex A ℕ) (j : K ⟶ I), QuasiIso j ∧
      ∀ i, Injective ((I.extend emb).X i) := by
  obtain ⟨L, u, hu, hL, h⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    (K.extend emb) 0
  let I := L.restriction emb
  let e : I.extend emb ≅ L := asIso (L.ιStupidTrunc emb)
  let j : K ⟶ I := ((emb).extendFunctor A).preimage (u ≫ e.inv)
  refine ⟨I, j, (HomologicalComplex.quasiIso_extendMap_iff j emb).1 ?_, fun i ↦
    Injective.of_iso (HomologicalComplex.Hom.isoApp e i).symm (hL i)⟩
  change QuasiIso (((emb).extendFunctor A).map j)
  dsimp only [j]
  rw [Functor.map_preimage]
  infer_instance

attribute [local instance] BasisComplex.finiteType sheafCompose_preservesZero

/-- Work with modules, including abelian groups via the equivalence with
modules over the integers. The equivalence also identifies the underlying groups. -/
private def FormCoefficients (W : Type (u+2)) [Category.{u+1} W]
    (U : W ⥤ AddCommGrpCat.{u+1}) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (V : W ⥤ ModuleCat.{u+1} A),
    V.IsEquivalence ∧ Nonempty (U ≅ V ⋙ forget₂ _ AddCommGrpCat.{u+1})

private theorem FormCoefficients.modules (A : Type u) [CommRing A] :
    FormCoefficients (ModuleCat.{u+1} A) (forget₂ _ AddCommGrpCat.{u+1}) :=
  ⟨A, inferInstance, 𝟭 _, inferInstance, ⟨Iso.refl _⟩⟩

private theorem FormCoefficients.groups : FormCoefficients AddCommGrpCat.{u+1} (𝟭 _) := by
  let T := forget₂ (ModuleCat.{u+1} ℤ) AddCommGrpCat.{u+1}
  let r : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  exact ⟨ULift.{u} ℤ, inferInstance, T.inv ⋙ ModuleCat.restrictScalars r.toRingHom,
    inferInstance, ⟨T.asEquivalence.counitIso.symm⟩⟩

private theorem valuesEquivalence {A B : Type*} [Category* A] [Category* B]
    (V : A ⥤ B) [V.IsEquivalence] [(zariski H).HasSheafCompose V] [(zariski H).HasSheafCompose V.inv] :
    (sheafCompose (zariski H) V).IsEquivalence := by
  have : (sheafCompose (zariski H) V).EssSurj := by
    constructor
    intro G
    refine ⟨(sheafCompose (zariski H) V.inv).obj G, ⟨(sheafToPresheaf _ _).preimageIso ?_⟩⟩
    exact Functor.isoWhiskerLeft G.obj V.asEquivalence.counitIso
  exact {}

variable {W : Type (u+2)} [Category.{u+1} W] [Abelian W] [HasLimitsOfSize.{u+1,u+1} W]
  [HasLimitsOfShape ℕᵒᵖ W] [HasSheafify (zariski H) W] [HasSheafify (Opens.grothendieckTopology H.X.carrier) W]
  [(closedOpen H).IsCocontinuous (zariski H) (Opens.grothendieckTopology H.X.carrier)]
  [∀ Y : (Object H)ᵒᵖ ⥤ W, (closedOpen H).op.HasPointwiseRightKanExtension Y]
  {E : Embedding H}

private local instance sliceLimits (W : Type (u+2)) [Category.{u+1} W] [HasLimitsOfSize.{u+1,u+1} W] :
    HasLimitsOfSize.{u,u+1} W := hasLimitsOfSizeOfUnivLE.{u+1,u+1} W

/-- The finite envelopes as objects over the fixed closed open. -/
private def overEnvelope (a : EmbeddedChart E) :
    ℕᵒᵖ ⥤ StructuredArrow (op a.U.1) (closedOpen H).op where
  obj n := StructuredArrow.mk (Y := (Envelope.tower a).obj n) (𝟙 _)
  map f := StructuredArrow.homMk ((Envelope.tower a).map f) (Subsingleton.elim _ _)
  map_id n := StructuredArrow.hom_ext _ _ ((Envelope.tower a).map_id n)
  map_comp f g := StructuredArrow.hom_ext _ _ ((Envelope.tower a).map_comp f g)

/-- Restrict a compatible family of sections on all thickenings over the
open to the tower of truncated envelopes. -/
private def sliceRestriction (a : EmbeddedChart E) (W : Type (u+2)) [Category.{u+1} W]
    [HasLimitsOfSize.{u+1,u+1} W] [HasLimitsOfShape ℕᵒᵖ W] :
    let D := StructuredArrow.proj (op a.U.1) (closedOpen H).op
    (sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj D) ⋙ lim ⟶
      (sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (Envelope.tower a)) ⋙ lim :=
  { app Y := limit.pre (StructuredArrow.proj (op a.U.1) (closedOpen H).op ⋙ Y.obj) (overEnvelope a)
    naturality := fun {_ _} f ↦ limit.map_pre (Functor.whiskerLeft _ f.hom) (overEnvelope a) }

/-- Paper: GB Lemma 6.3.2, p. 39. For each form degree the affine
sections are acyclic and the precision transitions are surjective.
Consequently evaluating a resolution on this one tower and taking its
ordinary limit computes the complex of tower sections. -/
private theorem resolution_on_tower [LocallyOfFiniteType H.f] (U : W ⥤ AddCommGrpCat.{u+1}) (hU : FormCoefficients W U)
    (F : Crystal H) {K I : CochainComplex (Sheaf (zariski H) W) ℕ}
    (e : FormsRead U F K) (j : K ⟶ I) (hj : QuasiIso j)
    (hI : ∀ i, Injective ((I.extend emb).X i)) (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ)
    (hT : ∀ n : ℕ, Function.Surjective ((T.map (homOfLE (Nat.le_succ n)).op).unop.ring)) :
    let B := sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj T
    QuasiIso (((B ⋙ lim).mapHomologicalComplex upN).map j) := by
  intro B
  obtain ⟨A, hA, V, hV, ⟨v⟩⟩ := hU
  let M := ModuleCat.{u+1} A
  have : HasLimits M := ModuleCat.hasLimits
  have : HasSheafify (zariski H) M := by
    have : ∀ T : Object H, PreservesColimitsOfShape ((zariski H).Cover T)ᵒᵖ (forget M) :=
      fun _ ↦ comp_preservesColimitsOfShape (forget₂ M AddCommGrpCat.{u+1}) (forget AddCommGrpCat.{u+1})
    exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
  let S := sheafCompose (zariski H) V
  have : S.IsEquivalence := valuesEquivalence V
  have : V.Additive := by infer_instance
  have : S.Additive := by
    constructor
    intro X Y f g
    ext T x
    exact ConcreteCategory.congr_hom (V.map_add (f := f.hom.app T) (g := g.hom.app T)) x
  let B' := sheafToPresheaf (zariski H) M ⋙ (Functor.whiskeringLeft _ _ _).obj T
  let t : (B ⋙ lim) ⋙ V ≅ S ⋙ B' ⋙ lim := Functor.isoWhiskerLeft B (preservesLimitNatIso V)
  let i := NatIso.mapHomologicalComplex t upN
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ V).1
  apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (i.app K) (i.app I)
    (i.hom.naturality j).symm)).2
  let w (k : ℕ) (T : Object H) : (BasisComplex.value F T).X k ≃+
      (S.obj (K.X k)).obj.obj (op T) :=
    (e.read T k).trans (v.app _).addCommGroupIsoToAddEquiv
  have inj (k : ℕ) : Injective (I.X k) :=
    Injective.of_iso (I.extendXIso emb (i := k) (i' := (k : ℤ)) rfl) (hI _)
  refine precision_complex F T hT ((S.mapHomologicalComplex upN).map j)
    (HomologicalComplex.quasiIso_map_of_preservesHomology j S)
    (fun k ↦ S.injective_obj_of_injective (inj k)) w ?_
  intro k Y T f x
  let g := ((forget₂ M AddCommGrpCat.{u+1}).map ((S.obj (K.X k)).obj.map f.op)).hom
  have eq : g.comp (w k T).toAddMonoidHom =
      (w k Y).toAddMonoidHom.comp ((BasisComplex.restrict F f).f k).hom := by
    apply BasisComplex.addHom_ext F T k
    intro m z
    have h := ConcreteCategory.congr_hom (v.hom.naturality ((K.X k).obj.map f.op))
      (e.read T k (basisForm F T k m z))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, e.restrict] at h
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    change _ = w k Y ((BasisComplex.restrict F f).f k (BasisComplex.form F T k m z))
    rw [BasisComplex.restrict_form]
    exact h.symm
  exact DFunLike.congr_fun eq x

private theorem affine_precision_edge (U : W ⥤ AddCommGrpCat.{u+1}) (hU : FormCoefficients W U)
    (F : Crystal H) {K I : CochainComplex (Sheaf (zariski H) W) ℕ}
    (e : FormsRead U F K) (j : K ⟶ I) (hj : QuasiIso j)
    (hI : ∀ i, Injective ((I.extend emb).X i)) (a : EmbeddedChart E) :
    let B := sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (Envelope.tower a)
    QuasiIso (((B ⋙ lim).mapHomologicalComplex upN).map j) := by
  have : LocallyOfFiniteType H.f := by rw [← E.over]; infer_instance
  exact resolution_on_tower U hU F e j hj hI (Envelope.tower a) (step_surjective a)

end

section

variable {B D W : Type*} [Category* B] [Category.{u} D] [Category* W]
  [HasCoproducts.{u} W] [Abelian W] [Quiver.IsThin D] (G : B ⥤ D) (U : D)

private theorem extension_leg (P : StructuredArrow U G ⥤ W) {X Y : B}
    (f : U ⟶ G.obj X) (g : X ⟶ Y) (q : U ⟶ G.obj Y)
    (k : StructuredArrow.mk f ⟶ StructuredArrow.mk q) (h : k.right = g) :
    P.map (StructuredArrow.homMk' (StructuredArrow.mk f) g) ≫
      Sigma.ι (fun d : U ⟶ G.obj Y ↦ P.obj (StructuredArrow.mk d)) (f ≫ G.map g) =
    P.map k ≫ Sigma.ι (fun d : U ⟶ G.obj Y ↦ P.obj (StructuredArrow.mk d)) q := by
  obtain rfl := Subsingleton.elim (f ≫ G.map g) q
  rw [StructuredArrow.hom_ext (StructuredArrow.homMk' (StructuredArrow.mk f) g) k h.symm]

private def sumExtension (P : StructuredArrow U G ⥤ W) : B ⥤ W where
  obj X := ∐ fun f : U ⟶ G.obj X ↦ P.obj (StructuredArrow.mk f)
  map g := Sigma.map' (fun f ↦ f ≫ G.map g)
    (fun f ↦ P.map (StructuredArrow.homMk' (StructuredArrow.mk f) g))
  map_id X := by
    apply Sigma.hom_ext
    intro f
    rw [Sigma.ι_comp_map', Category.comp_id]
    rw [extension_leg G U P f (𝟙 X) f (𝟙 _) rfl, P.map_id, Category.id_comp]
  map_comp g h := by
    apply Sigma.hom_ext
    intro f
    rw [Sigma.ι_comp_map', Sigma.ι_comp_map'_assoc, Sigma.ι_comp_map', ← Category.assoc,
      ← P.map_comp]
    exact extension_leg G U P f (g ≫ h) _ _ rfl

/-- Restricting an injective diagram to a structured arrow category
preserves injectivity. Its left adjoint is a pointwise coproduct. -/
private theorem slice_injective (Y : B ⥤ W) [Injective Y] :
    Injective (StructuredArrow.proj U G ⋙ Y) := by
  constructor
  intro P Q g f hf
  let a : sumExtension G U P ⟶ Y :=
    { app X := Sigma.desc (fun h ↦ g.app (StructuredArrow.mk h))
      naturality X Z k := by
        apply Sigma.hom_ext
        intro p
        dsimp only [sumExtension]
        rw [Sigma.ι_comp_map'_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
        exact g.naturality (StructuredArrow.homMk' (StructuredArrow.mk p) k) }
  let i : sumExtension G U P ⟶ sumExtension G U Q :=
    { app X := Limits.Sigma.map (fun h ↦ f.app (StructuredArrow.mk h))
      naturality X Z k := by
        apply Sigma.hom_ext
        intro p
        dsimp only [sumExtension]
        rw [Sigma.ι_comp_map'_assoc, Sigma.ι_map, Sigma.ι_map_assoc, Sigma.ι_comp_map',
          ← Category.assoc, f.naturality, Category.assoc] }
  have : ∀ X, Mono (i.app X) := by
    intro X
    change Mono (Limits.Sigma.map (fun h : U ⟶ G.obj X ↦ f.app (StructuredArrow.mk h)))
    have : Subsingleton (U ⟶ G.obj X) := inferInstance
    have : Finite (U ⟶ G.obj X) := inferInstance
    have : ∀ h : U ⟶ G.obj X, Mono (f.app (StructuredArrow.mk h)) := fun h ↦ inferInstance
    have : HasBiproductsOfShape (U ⟶ G.obj X) W :=
      ⟨fun _ ↦ HasBiproduct.of_hasCoproduct _⟩
    exact Limits.Sigma.map_mono _
  have : Mono i := NatTrans.mono_of_mono_app i
  obtain ⟨r, hr⟩ := Injective.factors a i
  refine ⟨{ app X := Sigma.ι (fun h : U ⟶ G.obj X.right ↦ Q.obj (StructuredArrow.mk h)) X.hom ≫ r.app _
            naturality := ?_ }, ?_⟩
  · intro X Z k
    erw [Category.assoc]
    change _ = _ ≫ r.app X.right ≫ Y.map k.right
    erw [← r.naturality]
    dsimp only [sumExtension]
    erw [Sigma.ι_comp_map'_assoc, ← Category.assoc _ (Sigma.ι _ _) (r.app Z.right), ← Category.assoc, extension_leg G U Q X.hom k.right Z.hom k rfl, Category.assoc]
  · ext X
    have h := NatTrans.congr_app hr X.right
    replace h := congrArg (Sigma.ι (fun d : U ⟶ G.obj X.right ↦ P.obj (StructuredArrow.mk d)) X.hom ≫ ·) h
    erw [NatTrans.comp_app] at h
    dsimp only [a, i, sumExtension] at h
    erw [Sigma.ι_map_assoc, Sigma.ι_comp_desc] at h
    exact h

end

section
open scoped Simplicial
local notation "Idx" => SimplexCategory × ℕᵒᵖ
variable {E : Embedding H}
private local instance openPairThin (X Y : TopCat.{u}) : Quiver.IsThin (Opens X × Opens Y) :=
  fun _ _ ↦ ⟨fun _ _ ↦ Prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

private def pairOpen (H : Situation.{u}) : Object H ⥤ H.X.Opens × H.S.scheme.Opens where
  obj T := (T.chart.U.1, T.chart.V.1)
  map f := Prod.mkHom (homOfLE f.openLE) (homOfLE f.baseLE)

private def overPair (a : EmbeddedChart E) {X : Object H} (u : X.chart.U.1 ≤ a.U.1)
    (v : X.chart.V.1 ≤ a.V.1) : StructuredArrow (op (a.U.1, a.V.1)) (pairOpen H).op :=
  StructuredArrow.mk (Y := op X) (Prod.mkHom (homOfLE u) (homOfLE v)).op

private def baseCover (a : EmbeddedChart E) (X : Object H) (h : X.chart.U.1 ≤ a.U.1) :
    (zariski H).Cover X := by
  let S : Sieve X := {
    arrows := fun {T} _ ↦ T.chart.V.1 ≤ a.V.1
    downward_closed := fun hv f ↦ f.baseLE.trans hv }
  refine ⟨S, (GrothendieckTopology.mem_sInf _ _).2 ?_⟩
  intro J hJ
  apply hJ
  intro p
  obtain ⟨x, hx, g⟩ := Object.restrict_pair (𝟙 X) p
  obtain ⟨Y, f, hf, _, hv, hp, _⟩ := g _ _ (h hx) (a.over (h hx))
  exact ⟨Y, f, hv, hf, hp⟩

private def forgetBase (a : EmbeddedChart E) :
    StructuredArrow (op (a.U.1, a.V.1)) (pairOpen H).op ⥤
      StructuredArrow (op a.U.1) (closedOpen H).op where
  obj X := StructuredArrow.mk (Y := X.right) X.hom.unop.1.op
  map f := StructuredArrow.homMk f.right (Subsingleton.elim _ _)

variable {W : Type (u+2)} [Category.{u+1} W] [HasLimitsOfSize.{u,u+1} W]

/-- A family on thickenings whose base lies in V extends uniquely to all
objects over U, by gluing on the cover of restrictions lying over V. -/
private theorem forgetBase_iso (a : EmbeddedChart E) (Y : Sheaf (zariski H) W) :
    let Q := StructuredArrow.proj (op a.U.1) (closedOpen H).op ⋙ Y.obj
    IsIso (limit.pre Q (forgetBase a)) := by
  intro Q
  let D := forgetBase a ⋙ Q
  let p (X : Object H) (u : X.chart.U.1 ≤ a.U.1) (v : X.chart.V.1 ≤ a.V.1) :
      limit D ⟶ Y.obj.obj (op X) := limit.π D (overPair a u v)
  have res {X T : Object H} (f : T ⟶ X) (u : X.chart.U.1 ≤ a.U.1) (v : X.chart.V.1 ≤ a.V.1) :
      p X u v ≫ Y.obj.map f.op = p T (f.openLE.trans u) (f.baseLE.trans v) :=
    limit.w D (StructuredArrow.homMk (f := overPair a u v)
      (f' := overPair a (f.openLE.trans u) (f.baseLE.trans v)) f.op (Subsingleton.elim _ _))
  have extend (X : Object H) (u : X.chart.U.1 ≤ a.U.1) :
      ∃ l : limit D ⟶ Y.obj.obj (op X), ∀ {T : Object H} (f : T ⟶ X) (v : T.chart.V.1 ≤ a.V.1),
        l ≫ Y.obj.map f.op = p T (f.openLE.trans u) v := by
    let S := baseCover a X u
    let t (i : S.Arrow) := p i.Y (i.f.openLE.trans u) i.hf
    have hc : ∀ ⦃i j : S.Arrow⦄ (r : i.Relation j), t i ≫ Y.obj.map r.g₁.op =
        t j ≫ Y.obj.map r.g₂.op := fun i j r ↦
      (res r.g₁ _ i.hf).trans (res r.g₂ _ j.hf).symm
    exact ⟨Y.property.amalgamate S t hc, fun {T} f v ↦ Y.property.amalgamate_map S t hc ⟨T, f, v⟩⟩
  let m : (Functor.const _).obj (limit D) ⟶ Q := {
    app X := (extend X.right.unop (leOfHom X.hom.unop)).choose
    naturality := by
      intro X T f
      dsimp only [Functor.const_obj_map]
      erw [Category.id_comp]
      let u : T.right.unop.chart.U.1 ≤ a.U.1 := leOfHom T.hom.unop
      let v : X.right.unop.chart.U.1 ≤ a.U.1 := leOfHom X.hom.unop
      apply Y.property.hom_ext (baseCover a T.right.unop u)
      intro i
      change _ ≫ _ = (_ ≫ Y.obj.map f.right.unop.op) ≫ _
      erw [Category.assoc, ← Y.obj.map_comp]
      exact ((extend T.right.unop u).choose_spec i.f i.hf).trans
        ((extend X.right.unop v).choose_spec (i.f ≫ f.right.unop) i.hf).symm }
  refine ⟨limit.lift Q ⟨_, m⟩, ?_, ?_⟩
  · apply limit.hom_ext
    intro X
    erw [Category.assoc, limit.lift_π, Category.id_comp]
    let u : X.right.unop.chart.U.1 ≤ a.U.1 := leOfHom X.hom.unop
    apply Y.property.hom_ext (baseCover a X.right.unop u)
    intro i
    erw [Category.assoc, (extend X.right.unop u).choose_spec i.f i.hf, limit.pre_π]
    let R := (forgetBase a).obj (overPair a (i.f.openLE.trans u) i.hf)
    exact (limit.w Q (StructuredArrow.homMk (f := X) (f' := R) i.f.op (Subsingleton.elim _ _))).symm
  · apply limit.hom_ext
    intro X
    erw [Category.assoc, limit.pre_π, limit.lift_π, Category.id_comp]
    have h := (extend X.right.unop (leOfHom X.hom.unop.1)).choose_spec
      (𝟙 _) (leOfHom X.hom.unop.2)
    rw [op_id, Y.obj.map_id, Category.comp_id] at h
    exact h

end

section
open scoped Simplicial
attribute [local instance] openPairThin sliceLimits
local notation "Idx" => SimplexCategory × ℕᵒᵖ
variable {E : Embedding H}
private local instance largeModuleLimits (A : Type u) [CommRing A] :
    HasLimits (ModuleCat.{u+1} A) := ModuleCat.hasLimits

private def pairNerve (c : EmbeddedChart E) :
    Idx ⥤ StructuredArrow (op (c.U.1,c.V.1)) (pairOpen H).op where
  obj i := StructuredArrow.mk (Y := (fixedNerve c).obj i) (𝟙 _)
  map g := StructuredArrow.homMk ((fixedNerve c).map g) (Subsingleton.elim _ _)
  map_id i := StructuredArrow.hom_ext _ _ ((fixedNerve c).map_id i)
  map_comp g h := StructuredArrow.hom_ext _ _ ((fixedNerve c).map_comp g h)

variable {A : Type u} [CommRing A] [HasSheafify (zariski H) (ModuleCat.{u+1} A)]
attribute [local instance] ModuleCat.hasLimitsOfShape
private theorem envelope_row (c : EmbeddedChart E) (Y : Sheaf (zariski H) (ModuleCat.{u+1} A))
    [Injective Y] :
    let Q := StructuredArrow.proj (op c.U.1) (closedOpen H).op ⋙ Y.obj
    ∃ s : (CochainComplex.single₀ _).obj (limit Q) ⟶
        (AffineCris.cechAlexander _).obj (fixedNerve c ⋙ Y.obj),
      QuasiIso s ∧ ∀ n, s.f 0 ≫ limit.π ((Functor.curry.obj (fixedNerve c ⋙ Y.obj)).obj ⦋0⦌) n =
        limit.π Q ((forgetBase c).obj ((pairNerve c).obj (⦋0⦌, n))) := by
  intro Q
  let R := sheafToPresheaf (zariski H) (ModuleCat.{u+1} A)
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (sheafificationAdjunction _ _)
  have : Injective Y.obj := R.injective_obj_of_injective inferInstance
  let Q' := StructuredArrow.proj (op (c.U.1, c.V.1)) (pairOpen H).op ⋙ Y.obj
  have hiQ : Injective Q' := slice_injective _ _ Y.obj
  let B := DividedPowerRing.of A ⊥ (dividedPowersBot _)
  have : Injective (show _ ⥤ ModuleCat.{u+1} B from Q') := hiQ
  obtain ⟨s, hs, he⟩ := fixed_cech_injective (A := B)
    c (pairNerve c) (fun X ↦ X.right.unop)
    (fun X ↦ leOfHom X.hom.unop.2) (fun X ↦ leOfHom X.hom.unop.1)
    (fun _ _ ↦ ⟨fun f ↦ f.right.unop, fun f ↦ StructuredArrow.homMk f.op (Subsingleton.elim _ _),
      fun _ ↦ StructuredArrow.hom_ext _ _ rfl, fun _ ↦ rfl⟩) (by intros; rfl) Q'
  have : HasLimits (ModuleCat.{u+1} A) := ModuleCat.hasLimits
  have : IsIso (limit.pre Q (forgetBase c)) := forgetBase_iso (W := ModuleCat.{u+1} A) c Y
  let t := (CochainComplex.single₀ _).map (limit.pre Q (forgetBase c))
  refine ⟨t ≫ s, quasiIso_comp t s (hφ' := hs), fun n ↦ ?_⟩
  erw [HomologicalComplex.comp_f, Category.assoc, he, CochainComplex.single₀_map_f_zero, limit.pre_π]

end

section
open scoped Simplicial
open HomologicalComplex₂ AlgebraicTopology
local notation "Idx" => SimplexCategory × ℕᵒᵖ
attribute [local instance] ModuleCat.hasLimitsOfShape AffineCris.cochainSigns
variable {E : Embedding H} {a : EmbeddedChart E}
variable {W : Type (u+2)} [Category.{u+1} W] [Abelian W] [HasLimitsOfShape ℕᵒᵖ W]
  [HasSheafify (zariski H) W]

private def fixedTower (a : EmbeddedChart E) (q : SimplexCategory) :=
  Prod.sectR q ℕᵒᵖ ⋙ fixedNerve a

@[reducible] private def towerOn (W : Type (u+2)) [Category.{u+1} W] (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ) :=
  sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj T

private def collapse (W : Type (u+2)) [Category.{u+1} W] [HasLimitsOfShape ℕᵒᵖ W]
    (d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a)
    (q : SimplexCategory) :
    towerOn W (fixedTower a q) ⋙ lim ⟶ towerOn W (Envelope.tower a) ⋙ lim where
  app Y := lim.map (Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) (Functor.whiskerRight d Y.obj))
  naturality {Y Y'} f := by
    apply limit.hom_ext
    intro n
    erw [Category.assoc, limit.map_π, limit.map_π_assoc, Category.assoc, limit.map_π, limit.map_π_assoc]
    exact _ ≫= (f.hom.naturality (d.app (q,n))).symm

private def atConstant (W : Type*) [Category* W] [Abelian W] :=
  Functor.const SimplexCategory ⋙ alternatingCofaceMapComplex W

private local instance constantZero (W : Type*) [Category* W] [Abelian W] :
    (atConstant W).PreservesZeroMorphisms := by
  constructor
  intro X Y
  apply HomologicalComplex.hom_ext
  intro n
  rfl

private def collapseCech
    (d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a)
    (Y : Sheaf (zariski H) W) :
    (AffineCris.cechAlexander _).obj (fixedNerve a ⋙ Y.obj) ⟶
      (atConstant W).obj (limit (Envelope.tower a ⋙ Y.obj)) := by
  let t : Functor.curry.obj (fixedNerve a ⋙ Y.obj) ⋙ lim ⟶
      (Functor.const SimplexCategory).obj (limit (Envelope.tower a ⋙ Y.obj)) := {
    app q := (collapse W d q).app Y
    naturality := by
      intro q r f
      apply limit.hom_ext
      intro n
      erw [Category.comp_id, Category.assoc, limit.map_π, limit.map_π_assoc, limit.map_π]
      have h := d.naturality (Prod.mkHom f (𝟙 n))
      change _ ≫ d.app (r,n) = d.app (q,n) ≫ (Envelope.tower a).map (𝟙 n) at h
      erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
      exact _ ≫= ((Y.obj.map_comp _ _).symm.trans (congrArg Y.obj.map h)) }
  exact (alternatingCofaceMapComplex W).map t

private def collapseDouble
    (d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a)
    (I : CochainComplex (Sheaf (zariski H) W) ℕ) :
    ((sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (fixedNerve a) ⋙
      AffineCris.cechAlexander W).mapHomologicalComplex upN).obj I ⟶
    ((towerOn W (Envelope.tower a) ⋙ lim ⋙ atConstant W).mapHomologicalComplex upN).obj I where
  f p := collapseCech d (I.X p)
  comm' p r _ := by
    apply HomologicalComplex.hom_ext
    intro q
    exact ((collapse W d ⦋q⦌).naturality (I.d p r)).symm

end

section
open HomologicalComplex₂
open scoped Simplicial
attribute [local instance] sliceLimits largeModuleLimits constantZero
attribute [local instance] ModuleCat.hasLimitsOfShape AffineCris.cochainSigns
variable {A : Type u} [CommRing A] [HasSheafify (zariski H) (ModuleCat.{u+1} A)]
  {E : Embedding H}

private theorem constant_aug (L : CochainComplex (ModuleCat.{u+1} A) ℕ) :
    ∃ g : ((CochainComplex.single₀ _).mapHomologicalComplex upN).obj L ⟶
      ((atConstant _).mapHomologicalComplex upN).obj L,
      (∀ p, QuasiIso (g.f p)) ∧ ∀ p, (g.f p).f 0 = 𝟙 (L.X p) := by
  choose t ht hu using fun p ↦ CechComparison.constant_row (L.X p)
  refine ⟨{ f := t, comm' := ?_ }, ht, hu⟩
  intro p r _
  apply HomologicalComplex.from_single_hom_ext
  change (t p).f 0 ≫ (L.d p r) = ((CochainComplex.single₀ _).map (L.d p r)).f 0 ≫ (t r).f 0
  erw [CochainComplex.single₀_map_f_zero, hu, hu, Category.id_comp]

/-- Paper: GB Lemma 6.3.2, pp. 39–40. Compare the Čech complex with
the constant cosimplicial complex by pulling back along the diagonal.
The equality of the augmentations identifies the resulting map on the
resolution with restriction of compatible families. -/
private theorem row_edge_modules (a : EmbeddedChart E)
    (d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a)
    (I : CochainComplex (Sheaf (zariski H) (ModuleCat.{u+1} A)) ℕ)
    (hI : ∀ p, Injective (I.X p))
    (hd : ∀ q : ℕ, QuasiIso ((NatTrans.mapHomologicalComplex
      (collapse (ModuleCat.{u+1} A) d ⦋q⦌) upN).app I)) :
    QuasiIso ((NatTrans.mapHomologicalComplex (sliceRestriction a (ModuleCat.{u+1} A)) upN).app I) := by
  let M := ModuleCat.{u+1} A
  let Q := StructuredArrow.proj (op a.U.1) (closedOpen H).op
  let L := sheafToPresheaf (zariski H) M ⋙ (Functor.whiskeringLeft _ _ _).obj Q
  let R := (L ⋙ lim).mapHomologicalComplex upN
  let S := (towerOn M (Envelope.tower a) ⋙ lim).mapHomologicalComplex upN
  let v := (NatTrans.mapHomologicalComplex (sliceRestriction a M) upN).app I
  let b := collapseDouble d I
  let U := (CochainComplex.single₀ M).mapHomologicalComplex upN
  choose s hs he using fun p ↦ envelope_row a (I.X p)
  obtain ⟨g, ht, hu⟩ := constant_aug (S.obj I)
  let B := ((sheafToPresheaf (zariski H) M ⋙ (Functor.whiskeringLeft _ _ _).obj (fixedNerve a) ⋙
    AffineCris.cechAlexander M).mapHomologicalComplex upN).obj I
  let f : U.obj (R.obj I) ⟶ B := {
    f := s
    comm' := by
      intro p r _
      apply HomologicalComplex.from_single_hom_ext
      change (s p).f 0 ≫ _ = ((CochainComplex.single₀ M).map _).f 0 ≫ (s r).f 0
      rw [CochainComplex.single₀_map_f_zero]
      apply limit.hom_ext
      intro n
      erw [Category.assoc, limit.map_π, ← Category.assoc, he p n, Category.assoc, he r n, limit.map_π]
      rfl }
  apply CechComparison.quasiIso_of_augmented_rows (R.obj I) v f g b hs ht hd
  intro p
  change (s p).f 0 ≫ (collapse M d ⦋0⦌).app (I.X p) = v.f p ≫ (g.f p).f 0
  erw [hu, Category.comp_id]
  apply limit.hom_ext
  intro n
  erw [Category.assoc, limit.map_π, ← Category.assoc, he p n, limit.pre_π]
  exact limit.w (Q ⋙ (I.X p).obj)
    (StructuredArrow.homMk (f := (forgetBase a).obj ((pairNerve a).obj (⦋0⦌, n)))
      (f' := (overEnvelope a).obj n) (d.app (⦋0⦌, n)) (Subsingleton.elim _ _))

end

section
open scoped Simplicial
attribute [local instance] BasisComplex.finiteType
variable [LocallyOfFiniteType H.f]
variable {W : Type (u+2)} [Category.{u+1} W] [Abelian W] [HasLimitsOfShape ℕᵒᵖ W]
  [HasSheafify (zariski H) W]
  {U : W ⥤ AddCommGrpCat.{u+1}} {F : Crystal H}
  {K : CochainComplex (Sheaf (zariski H) W) ℕ}

private theorem read_all (e : FormsRead U F K) (k : ℕ) {X Y : Object H} (f : X ⟶ Y) x :
    U.map ((K.X k).obj.map f.op) (e.read Y k x) =
      e.read X k ((BasisComplex.restrict F f).f k x) := by
  have h : (U.map ((K.X k).obj.map f.op)).hom.comp (e.read Y k).toAddMonoidHom =
      (e.read X k).toAddMonoidHom.comp ((BasisComplex.restrict F f).f k).hom := by
    apply BasisComplex.addHom_ext F Y k
    intro m z
    erw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    change _ = e.read X k ((BasisComplex.restrict F f).f k (BasisComplex.form F Y k m z))
    rw [BasisComplex.restrict_form]
    exact e.restrict f k m z
  exact DFunLike.congr_fun h x

private def read_model (e : FormsRead U F K) (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ) (k : ℕ) :
    (T ⋙ (BasisComplex.diagram H).obj F ⋙ HomologicalComplex.eval _ upN k) ⋙
      AddCommGrpCat.uliftFunctor.{u+1,u} ≅ (towerOn W T).obj (K.X k) ⋙ U :=
  NatIso.ofComponents (fun n ↦ (AddEquiv.ulift.trans (e.read (T.obj n).unop k)).toAddCommGrpIso)
    (by
      intro n m f
      apply AddCommGrpCat.ext
      intro x
      exact (read_all e k (T.map f).unop x.down).symm)

variable [U.Additive] [PreservesLimitsOfShape ℕᵒᵖ U]

private def read_modelComplex (e : FormsRead U F K) (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ) :
    (((Functor.whiskeringRight ℕᵒᵖ _ _).obj AddCommGrpCat.uliftFunctor.{u+1,u}).mapHomologicalComplex upN).obj
      ((towerDegrees _).obj (T ⋙ (BasisComplex.diagram H).obj F)) ≅
    (((Functor.whiskeringRight ℕᵒᵖ _ _).obj U).mapHomologicalComplex upN).obj
      (((towerOn W T).mapHomologicalComplex upN).obj K) := by
  refine HomologicalComplex.Hom.isoOfComponents (read_model e T) ?_
  intro k l h
  obtain rfl : k + 1 = l := h
  apply NatTrans.ext
  funext n
  apply AddCommGrpCat.ext
  intro x
  exact (e.differential (T.obj n).unop k x.down).symm

private theorem map_limit_compare {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasLimitsOfShape ℕᵒᵖ A] [HasLimitsOfShape ℕᵒᵖ B]
    (G : A ⥤ B) [G.Additive] [PreservesLimitsOfShape ℕᵒᵖ G]
    {K I : CochainComplex (ℕᵒᵖ ⥤ A) ℕ} (f : K ⟶ I) :
    QuasiIso ((G.mapHomologicalComplex upN).map ((lim.mapHomologicalComplex upN).map f)) ↔
      QuasiIso ((lim.mapHomologicalComplex upN).map
        ((((Functor.whiskeringRight ℕᵒᵖ _ _).obj G).mapHomologicalComplex upN).map f)) := by
  let t := NatIso.mapHomologicalComplex (preservesLimitNatIso (J := ℕᵒᵖ) G) upN
  exact quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (t.app K) (t.app I) (t.hom.naturality f).symm)

variable {E : Embedding H} {a : EmbeddedChart E}

private theorem read_collapse (e : FormsRead U F K)
    (d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a)
    (q : SimplexCategory) [U.ReflectsIsomorphisms] [U.PreservesHomology]
    (h : QuasiIso (lim.map (Functor.whiskerRight (Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) d)
      ((BasisComplex.diagram H).obj F)))) :
    QuasiIso ((NatTrans.mapHomologicalComplex (collapse W d q) upN).app K) := by
  let f := Functor.whiskerRight (Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) d) ((BasisComplex.diagram H).obj F)
  let J := towerDegrees AddCommGrpCat.{u}
  let L := AddCommGrpCat.uliftFunctor.{u+1,u}
  let t := towerLimitIso AddCommGrpCat.{u}
  let g := (NatTrans.mapHomologicalComplex (show towerOn W (fixedTower a q) ⟶
      towerOn W (Envelope.tower a) from {
        app Y := Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) (Functor.whiskerRight d Y.obj)
        naturality := fun {_ _} r ↦ NatTrans.ext (funext fun n ↦ (r.hom.naturality (d.app (q,n))).symm) })
      upN).app K
  have h₁ : QuasiIso ((lim.mapHomologicalComplex upN).map (J.map f)) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (t.app _) (t.app _) (t.hom.naturality f).symm)).1 h
  have h₂ := (map_limit_compare L (J.map f)).1
    (HomologicalComplex.quasiIso_map_of_preservesHomology _ L)
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ U).1
  apply (map_limit_compare U g).2
  let P := (lim (C := AddCommGrpCat.{u+1}) (J := ℕᵒᵖ)).mapHomologicalComplex upN
  have hc : (read_modelComplex e (fixedTower a q)).hom ≫
      (((Functor.whiskeringRight ℕᵒᵖ _ _).obj U).mapHomologicalComplex upN).map g =
      (((Functor.whiskeringRight ℕᵒᵖ _ _).obj L).mapHomologicalComplex upN).map (J.map f) ≫
        (read_modelComplex e (Envelope.tower a)).hom := by
    apply HomologicalComplex.hom_ext
    intro k
    apply NatTrans.ext
    funext n
    apply AddCommGrpCat.ext
    intro x
    exact read_all e k (d.app (q,n)).unop x.down
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (P.mapIso (read_modelComplex e (fixedTower a q))) (P.mapIso (read_modelComplex e (Envelope.tower a)))
    (by erw [← P.map_comp, ← P.map_comp, hc]; rfl))).1 h₂

end

section
open scoped Simplicial
attribute [local instance] sliceLimits
attribute [local instance] ModuleCat.hasLimitsOfShape
variable {W : Type (u+2)} [Category.{u+1} W] [Abelian W] [HasLimitsOfSize.{u+1,u+1} W]
  [HasLimitsOfShape ℕᵒᵖ W] [HasSheafify (zariski H) W]
  {E : Embedding H}

/-- The change of coefficient category commutes with both projections
of limits by their defining evaluation formulas. -/
private theorem restriction_modules {A : Type u} [CommRing A] (V : W ⥤ ModuleCat.{u+1} A)
    [V.IsEquivalence] [V.Additive] [HasSheafify (zariski H) (ModuleCat.{u+1} A)]
    (a : EmbeddedChart E)
    (d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a)
    (I : CochainComplex (Sheaf (zariski H) W) ℕ)
    (hI : ∀ p, Injective (I.X p))
    (hd : ∀ q : ℕ, QuasiIso ((NatTrans.mapHomologicalComplex (collapse W d ⦋q⦌) upN).app I)) :
    QuasiIso ((NatTrans.mapHomologicalComplex (sliceRestriction a W) upN).app I) := by
  let M := ModuleCat.{u+1} A
  have : HasLimits M := ModuleCat.hasLimits
  let S := sheafCompose (zariski H) V
  have : S.IsEquivalence := valuesEquivalence V
  have : S.PreservesZeroMorphisms := sheafCompose_preservesZero _ V
  let B := towerOn W (Envelope.tower a)
  let Z := (S.mapHomologicalComplex upN).obj I
  let e := (NatIso.mapHomologicalComplex (Functor.isoWhiskerLeft B (preservesLimitNatIso V)) upN).app I
  have cols (q : ℕ) : QuasiIso ((NatTrans.mapHomologicalComplex (collapse M d ⦋q⦌) upN).app Z) := by
    let D := towerOn W (fixedTower a ⦋q⦌)
    let i := (NatIso.mapHomologicalComplex (Functor.isoWhiskerLeft D (preservesLimitNatIso V)) upN).app I
    let t := (NatTrans.mapHomologicalComplex (collapse W d ⦋q⦌) upN).app I
    have : QuasiIso ((V.mapHomologicalComplex upN).map t) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology t V
    apply (quasiIso_iff_of_arrow_mk_iso ((V.mapHomologicalComplex upN).map t) _
      (Arrow.isoMk i e ?_)).1 inferInstance
    apply HomologicalComplex.hom_ext
    intro p
    apply limit.hom_ext
    intro n
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, limit.map_π,
      preservesLimitIso_hom_π_assoc, Category.assoc, preservesLimitIso_hom_π,
      ← V.map_comp, ← V.map_comp, limit.map_π]
    rfl
  have hh := row_edge_modules a d Z (fun p ↦ S.injective_obj_of_injective (hI p)) cols
  let D := sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj
    (StructuredArrow.proj (op a.U.1) (closedOpen H).op)
  let i := (NatIso.mapHomologicalComplex (Functor.isoWhiskerLeft D (preservesLimitNatIso V)) upN).app I
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ V).1
  apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk i e ?_)).2 hh
  apply HomologicalComplex.hom_ext
  intro p
  apply limit.hom_ext
  intro n
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, limit.pre_π,
    preservesLimitIso_hom_π, Category.assoc, preservesLimitIso_hom_π, ← V.map_comp, limit.pre_π]
  rfl

end

section
open scoped Simplicial
variable {E : Embedding H}

private theorem over_comp {X Y Z : Object H} (f : X ⟶ Y) (g : Y ⟶ Z)
    {u : Spec (CommRingCat.of X.D.B) ⟶ E.Y} {v : Spec (CommRingCat.of Y.D.B) ⟶ E.Y}
    {w : Spec (CommRingCat.of Z.D.B) ⟶ E.Y}
    (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ v = u)
    (hg : Spec.map (CommRingCat.ofHom g.ring) ≫ w = v) :
    Spec.map (CommRingCat.ofHom (f ≫ g).ring) ≫ w = u :=
  (congrArg (· ≫ w) (Spec.map_comp (CommRingCat.ofHom g.ring) (CommRingCat.ofHom f.ring))).trans
    ((Category.assoc _ _ _).trans ((congrArg (Spec.map _ ≫ ·) hg).trans hf))

private theorem tower_over (a : EmbeddedChart E) {r s : ℕᵒᵖ} (g : r ⟶ s) :
    Spec.map (CommRingCat.ofHom ((Envelope.tower a).map g).unop.ring) ≫ a.toAmbient r.unop =
      a.toAmbient s.unop :=
  (envelope_restriction a a le_rfl le_rfl (leOfHom g.unop)).choose_spec.1

/-- Pull back along the diagonal, simultaneously in the simplex and the precision. -/
private def diagonalMap (a : EmbeddedChart E) :
    fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a where
  app i := (envelope_diagonal a i i.2.unop le_rfl).choose.op
  naturality {i j} g := by
    apply Quiver.Hom.unop_inj
    apply (envelope_diagonal a i j.2.unop (leOfHom g.2.unop)).unique
    · intro t
      exact over_comp (E := E) _ _ ((envelope_diagonal a j _ le_rfl).choose_spec.1 _) (fixedNerve_slot a g t)
    · intro t
      exact over_comp (E := E) _ _ (tower_over a g.2) ((envelope_diagonal a i _ le_rfl).choose_spec.1 t)

/-- Pull back along slot zero in the tensor presentation. -/
private def firstSlot (a : EmbeddedChart E) (q : SimplexCategory) :
    Envelope.tower a ⟶ fixedTower a q where
  app n := (envelope_slot a (q,n) 0 n.unop le_rfl).choose.op
  naturality {i j} g := by
    apply Quiver.Hom.unop_inj
    apply (envelope_slot a (q,j) 0 i.unop (leOfHom g.unop)).unique
    · exact over_comp (E := E) _ _ ((envelope_slot a (q,j) 0 _ le_rfl).choose_spec.1) (tower_over a g)
    · exact over_comp (E := E) _ _ (fixedNerve_slot a (Prod.mkHom (𝟙 q) g) 0)
        ((envelope_slot a (q,i) 0 _ le_rfl).choose_spec.1)

private theorem slot_diagonal_id (a : EmbeddedChart E) (q : SimplexCategory) :
    firstSlot a q ≫ Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) (diagonalMap a) = 𝟙 (Envelope.tower a) := by
  apply NatTrans.ext
  funext n
  apply Quiver.Hom.unop_inj
  apply (envelope_restriction a a le_rfl le_rfl (le_refl n.unop)).unique
  · exact over_comp (E := E) _ _ ((envelope_diagonal a (q,n) _ le_rfl).choose_spec.1 0)
      ((envelope_slot a (q,n) 0 _ le_rfl).choose_spec.1)
  · exact (congrArg (· ≫ a.toAmbient n.unop) (Spec.map_id _)).trans (Category.id_comp _)

/-- Paper: GB §4.3 and §6.3, p. 40. Adjoining the extra factors of a
framed smooth presentation induces a quasi-isomorphism of completed de Rham
complexes with crystal coefficients. The map uses the first slot. -/
private theorem completed_slot_pullback [LocallyOfFiniteType H.f]
    (F : Crystal H) (a : EmbeddedChart E) (ha : Nonempty a.P.Frame) (q : ℕ) :
    QuasiIso (lim.map (Functor.whiskerRight (firstSlot a ⦋q⦌) ((BasisComplex.diagram H).obj F))) := by
  exact SlotPullback.quasiIso F a ha ⦋q⦌ (firstSlot a ⦋q⦌) _ (slot_diagonal_id a ⦋q⦌)

/-- The diagonal retracts the slot pullback. It is natural in the simplex,
so it compares the entire Čech complex with the constant one. -/
private theorem completed_diagonal_forms [LocallyOfFiniteType H.f]
    (F : Crystal H) (a : EmbeddedChart E) (ha : Nonempty a.P.Frame) :
    ∃ d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a,
      ∀ q : ℕ, QuasiIso (lim.map (Functor.whiskerRight
        (Functor.whiskerLeft (Prod.sectR ⦋q⦌ ℕᵒᵖ) d) ((BasisComplex.diagram H).obj F))) := by
  refine ⟨diagonalMap a, fun q ↦ ?_⟩
  let L := (Functor.whiskeringRight ℕᵒᵖ _ _).obj ((BasisComplex.diagram H).obj F) ⋙ lim
  have : QuasiIso (L.map (firstSlot a ⦋q⦌)) := completed_slot_pullback F a ha q
  let d : fixedTower a ⦋q⦌ ⟶ Envelope.tower a :=
    Functor.whiskerLeft (Prod.sectR ⦋q⦌ ℕᵒᵖ) (diagonalMap a)
  have : QuasiIso (L.map (firstSlot a ⦋q⦌) ≫ L.map d) := by
    have hd : firstSlot a ⦋q⦌ ≫ d = 𝟙 _ := slot_diagonal_id a ⦋q⦌
    rw [← L.map_comp, hd, L.map_id]
    infer_instance
  exact quasiIso_of_comp_left (L.map (firstSlot a ⦋q⦌)) (L.map d)

end

section
local notation "emb" => ComplexShape.embeddingUpNat
variable {W : Type (u+2)} [Category.{u+1} W] [Abelian W] [HasLimitsOfSize.{u+1,u+1} W]
  [HasLimitsOfShape ℕᵒᵖ W] [HasSheafify (zariski H) W] [HasSheafify (Opens.grothendieckTopology H.X.carrier) W]
  [(closedOpen H).IsCocontinuous (zariski H) (Opens.grothendieckTopology H.X.carrier)]
  [∀ Y : (Object H)ᵒᵖ ⥤ W, (closedOpen H).op.HasPointwiseRightKanExtension Y]
  {E : Embedding H}

open scoped Simplicial
attribute [local instance] sliceLimits

private theorem forms_column [LocallyOfFiniteType H.f] (U : W ⥤ AddCommGrpCat.{u+1})
    (hU : FormCoefficients W U) (F : Crystal H) {K : CochainComplex (Sheaf (zariski H) W) ℕ}
    (e : FormsRead U F K) (a : EmbeddedChart E) (ha : Nonempty a.P.Frame) :
    ∃ d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a,
      ∀ q : ℕ, QuasiIso ((NatTrans.mapHomologicalComplex (collapse W d ⦋q⦌) upN).app K) := by
  obtain ⟨A, hA, V, hV, ⟨v⟩⟩ := hU
  have : V.Additive := by infer_instance
  have : U.Additive := Functor.additive_of_iso v.symm
  have : U.ReflectsIsomorphisms := reflectsIsomorphisms_of_iso v.symm
  have : PreservesFiniteLimits U := preservesFiniteLimits_of_natIso v.symm
  have : PreservesFiniteColimits U := preservesFiniteColimits_of_natIso v.symm
  have : PreservesLimitsOfShape ℕᵒᵖ U := preservesLimitsOfShape_of_natIso v.symm
  obtain ⟨d, hd⟩ := completed_diagonal_forms F a ha
  exact ⟨d, fun q ↦ read_collapse e d ⦋q⦌ (hd q)⟩

/-- Paper: GB Lemma 6.3.2 and (6.3.6), pp. 39–41. For a single framed
chart, the projection from sections of an injective resolution over the
whole crystalline slice to its completed envelope is a quasi-isomorphism. -/
private theorem affine_slice_restriction (U : W ⥤ AddCommGrpCat.{u+1}) (hU : FormCoefficients W U)
    (F : Crystal H) {K I : CochainComplex (Sheaf (zariski H) W) ℕ}
    (e : FormsRead U F K) (j : K ⟶ I) (hj : QuasiIso j)
    (hI : ∀ i, Injective ((I.extend emb).X i))
    (a : EmbeddedChart E) (ha : Nonempty a.P.Frame) :
    QuasiIso ((NatTrans.mapHomologicalComplex (sliceRestriction a W) upN).app I) := by
  have : LocallyOfFiniteType H.f := by rw [← E.over]; infer_instance
  obtain ⟨d, hd⟩ := forms_column U hU F e a ha
  have cols (q : ℕ) : QuasiIso ((NatTrans.mapHomologicalComplex (collapse W d ⦋q⦌) upN).app I) := by
    let C := (collapse W d ⦋q⦌).mapHomologicalComplex upN
    let p := ((towerOn W (fixedTower a ⦋q⦌) ⋙ lim).mapHomologicalComplex upN).map j
    let r := ((towerOn W (Envelope.tower a) ⋙ lim).mapHomologicalComplex upN).map j
    have : QuasiIso (C.app K) := hd q
    have : QuasiIso p := resolution_on_tower U hU F e j hj hI (fixedTower a ⦋q⦌)
      (fixedNerve_surjective a ⦋q⦌)
    have : QuasiIso r := affine_precision_edge U hU F e j hj hI a
    have : QuasiIso (p ≫ C.app I) := by rw [show p ≫ C.app I = C.app K ≫ r from C.naturality j]; infer_instance
    exact quasiIso_of_comp_left p (C.app I)
  obtain ⟨A, hA, V, hV, _⟩ := hU
  let M := ModuleCat.{u+1} A
  have : HasLimits M := ModuleCat.hasLimits
  have : HasSheafify (zariski H) M := by
    have : ∀ T : Object H, PreservesColimitsOfShape ((zariski H).Cover T)ᵒᵖ (forget M) :=
      fun _ ↦ comp_preservesColimitsOfShape (forget₂ M AddCommGrpCat.{u+1}) (forget AddCommGrpCat.{u+1})
    exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
  exact restriction_modules V a d I (fun k ↦
    Injective.of_iso (I.extendXIso emb (i := k) (i' := (k : ℤ)) rfl) (hI _)) cols

/-- Paper: GB Lemma 6.3.2 and (6.3.6), pp. 39–41. On a single framed
chart, restriction from the right Kan extension of an injective replacement
to the limit of evaluations is a quasi-isomorphism. The map is specified
by its components at every precision. -/
private theorem affine_restriction_edge (U : W ⥤ AddCommGrpCat.{u+1}) (hU : FormCoefficients W U)
    (F : Crystal H) {K I : CochainComplex (Sheaf (zariski H) W) ℕ}
    (e : FormsRead U F K) (j : K ⟶ I) (hj : QuasiIso j)
    (hI : ∀ i, Injective ((I.extend emb).X i))
    (a : EmbeddedChart E) (ha : Nonempty a.P.Frame)
    [((closedOpen H).sheafPushforwardCocontinuous W (zariski H) JX).PreservesZeroMorphisms] :
    let Z := sheafToPresheaf JX W ⋙ (evaluation _ _).obj (op a.U.1)
    let B := sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (Envelope.tower a)
    ∀ r : ((closedOpen H).sheafPushforwardCocontinuous W (zariski H) JX) ⋙ Z ⟶ B ⋙ lim,
      (∀ Y n, r.app Y ≫ limit.π (B.obj Y) n = ((closedOpen H).op.ranCounit.app Y.obj).app
        (op (a.level n.unop))) →
      QuasiIso ((NatTrans.mapHomologicalComplex r upN).app I) := by
  intro Z B r hr
  let G := (closedOpen H).op
  let D := StructuredArrow.proj (op a.U.1) G
  let Q := sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj D
  let R := (closedOpen H).sheafPushforwardCocontinuous W (zariski H) JX ⋙ Z
  let t : R ≅ Q ⋙ lim := NatIso.ofComponents (fun Y ↦ G.ranObjObjIsoLimit Y.obj (op a.U.1)) (by
    intro Y Y' f
    apply limit.hom_ext
    intro X
    erw [Category.assoc, G.ranObjObjIsoLimit_hom_π, Category.assoc, limit.map_π,
      G.ranObjObjIsoLimit_hom_π_assoc]
    change (G.ran.map f.hom).app _ ≫ _ ≫ _ = _ ≫ _ ≫ f.hom.app X.right
    rw [← Category.assoc, ← NatTrans.naturality, Category.assoc]
    exact _ ≫= NatTrans.congr_app (G.ranCounit.naturality f.hom) X.right)
  have h : r = t.hom ≫ sliceRestriction a W := by
    ext Y
    apply limit.hom_ext
    intro n
    erw [hr, NatTrans.comp_app, Category.assoc, limit.pre_π]
    have w := G.ranObjObjIsoLimit_hom_π Y.obj (op a.U.1) ((overEnvelope a).obj n)
    have hw : ((overEnvelope a).obj n).hom = 𝟙 (op a.U.1) := rfl
    erw [hw, (G.ran.obj Y.obj).map_id, Category.id_comp] at w
    exact w.symm
  rw [h]
  have := affine_slice_restriction U hU F e j hj hI a ha
  exact quasiIso_comp ((NatIso.mapHomologicalComplex t upN).app I).hom
    ((NatTrans.mapHomologicalComplex (sliceRestriction a W) upN).app I)

private def envelopeCone {A V : Type*} [Category* A] [Category* V] [HasLimitsOfShape ℕᵒᵖ V]
    {R : A ⥤ V} {P : A ⥤ ℕᵒᵖ ⥤ V} (ρ : R ⋙ Functor.const ℕᵒᵖ ⟶ P) :
    R ⟶ P ⋙ lim where
  app Y := limit.lift _ ⟨R.obj Y, ρ.app Y⟩
  naturality {Y Y'} v := by
    apply limit.hom_ext
    intro n
    erw [Category.assoc, limit.lift_π, Category.assoc, limit.map_π, limit.lift_π_assoc]
    exact NatTrans.congr_app (ρ.naturality v) n

private theorem envelope_edges (U : W ⥤ AddCommGrpCat.{u+1}) (hU : FormCoefficients W U)
    (F : Crystal H) {K I : CochainComplex (Sheaf (zariski H) W) ℕ}
    (e : FormsRead U F K) (j : K ⟶ I) (hj : QuasiIso j) (hI : ∀ i, Injective ((I.extend emb).X i))
    [((closedOpen H).sheafPushforwardCocontinuous W (zariski H) JX).PreservesZeroMorphisms]
    {P : Sheaf (zariski H) W ⥤ ℕᵒᵖ ⥤ Sheaf JX W} [P.Additive]
    (ρ : ((closedOpen H).sheafPushforwardCocontinuous W (zariski H) JX) ⋙ Functor.const ℕᵒᵖ ⟶ P)
    (a : EmbeddedChart E) (ha : Nonempty a.P.Frame) :
    let Z := sheafToPresheaf JX W ⋙ (evaluation _ _).obj (op a.U.1)
    let B := sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (Envelope.tower a)
    ∀ b : P ⋙ (Functor.whiskeringRight _ _ _).obj Z ≅ B,
      (∀ Y n, ((ρ.app Y).app n).hom.app (op a.U.1) ≫ (b.hom.app Y).app n =
        ((closedOpen H).op.ranCounit.app Y.obj).app (op (a.level n.unop))) →
      QuasiIso ((Z.mapHomologicalComplex upN).map
        ((NatTrans.mapHomologicalComplex (envelopeCone ρ) upN).app I)) ∧
      QuasiIso ((Z.mapHomologicalComplex upN).map (((P ⋙ lim).mapHomologicalComplex upN).map j)) := by
  intro Z B b hb
  let c : (P ⋙ lim) ⋙ Z ≅ B ⋙ lim :=
    Functor.isoWhiskerLeft P (preservesLimitNatIso Z) ≪≫ Functor.isoWhiskerRight b lim
  let r : ((closedOpen H).sheafPushforwardCocontinuous W (zariski H) JX) ⋙ Z ⟶ B ⋙ lim := Functor.whiskerRight (envelopeCone ρ) Z ≫ c.hom
  have hr (Y : Sheaf (zariski H) W) (n : ℕᵒᵖ) :
      r.app Y ≫ limit.π (B.obj Y) n = ((closedOpen H).op.ranCounit.app Y.obj).app
        (op (a.level n.unop)) := by
    change (Z.map (limit.lift _ ⟨_, ρ.app Y⟩) ≫
      (preservesLimitIso Z (P.obj Y)).hom ≫ lim.map (b.hom.app Y)) ≫ _ = _
    erw [Category.assoc, Category.assoc, limit.map_π, preservesLimitIso_hom_π_assoc,
      ← Category.assoc, ← Z.map_comp, limit.lift_π]
    exact hb Y n
  let i := NatIso.mapHomologicalComplex c upN
  constructor
  · let g := (Z.mapHomologicalComplex upN).map
      ((NatTrans.mapHomologicalComplex (envelopeCone ρ) upN).app I)
    have : QuasiIso (g ≫ (i.app I).hom) := affine_restriction_edge U hU F e j hj hI a ha r hr
    exact quasiIso_of_comp_right g (i.app I).hom
  · exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (i.app K) (i.app I)
      (i.hom.naturality j).symm)).2 (affine_precision_edge U hU F e j hj hI a)

end
section
attribute [local instance] sheafCompose_preservesZero levelFinite

private theorem linearReaders {E : Embedding H} (D : TensorTower E) (F : Crystal H)
    (L : LinearRealization D F)
    {K : CochainComplex (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ}
    (hK : ReadsLinearly F K) :
    ∃ (e : FormsRead (forget₂ _ AddCommGrpCat.{u+1}) F K)
      (t : L.levels ⋙ forgetLinearComplex H ≅ D.diagram.obj F ⋙ liftAbelianComplex H)
      (v : ∀ (a : EmbeddedChart E) n k,
        ((L.levels.obj (op n)).X k).obj.obj (op a.U.1) ≅ (K.X k).obj.obj (op (a.level n))),
      ∀ a n k x, (v a n k).hom (towerRead (U := forget₂ _ AddCommGrpCat.{u+1}) (D := D) (F := F) (C := L.levels) t a n k x) =
        e.read (a.level n) k x := by
  obtain ⟨e, he⟩ := hK
  obtain ⟨t, ht⟩ := L.laws.tensor
  let w := towerRead (U := forget₂ (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) AddCommGrpCat.{u+1})
    (D := D) (C := L.levels) (F := F) t
  let v (a : EmbeddedChart E) (n k : ℕ) :
      ((L.levels.obj (op n)).X k).obj.obj (op a.U.1) ≃+ (K.X k).obj.obj (op (a.level n)) :=
    (w a n k).symm.trans (e.read (a.level n) k)
  have h (a : EmbeddedChart E) n k x :
      v a n k (w a n k x) = e.read (a.level n) k x :=
    congrArg (e.read (a.level n) k) ((w a n k).symm_apply_apply x)
  have hv (a : EmbeddedChart E) (n k : ℕ) (r : Γ(H.S.scheme, ⊤)) (x) :
      v a n k (r • x) = r • (v a n k x) := by
    let s := DistribSMul.toAddMonoidHom (((L.levels.obj (op n)).X k).obj.obj (op a.U.1)) r
    let s' := DistribSMul.toAddMonoidHom ((K.X k).obj.obj (op (a.level n))) r
    have hh : (v a n k).toAddMonoidHom.comp (s.comp (w a n k).toAddMonoidHom) =
        s'.comp ((v a n k).toAddMonoidHom.comp (w a n k).toAddMonoidHom) := by
      apply localComplex_addHom_ext
      intro m z
      let b : (rings H).obj (op (a.level n)) := algebraMap a.A (a.P.fiber n).B
        (H.S.scheme.presheaf.map (homOfLE le_top).op r)
      have hu : w a n k (localForm F a n k (b • m) z) =
          r • (show ((L.levels.obj (op n)).X k).obj.obj (op a.U.1) from
            w a n k (localForm F a n k m z)) := ht a n k r m z
      exact (congrArg (v a n k) hu.symm).trans ((h _ _ _ _).trans
        ((he (a.level n) k r m z).trans (congrArg s' (h a n k _).symm)))
    obtain ⟨y, rfl⟩ := (w a n k).surjective x
    exact DFunLike.congr_fun hh y
  exact ⟨e, t, fun a n k ↦ LinearEquiv.toModuleIso (R := Γ(H.S.scheme, ⊤))
    { toAddEquiv := v a n k, map_smul' := hv a n k }, h⟩

end

/-- Paper: GB Proposition 6.3.3, pp. 41–42. Restriction to the envelope
on a resolution of the crystalline forms, and evaluation on the tower.
Both maps must compare sections on every framed chart over the base. -/
private theorem linear_forms_restriction [IsAffine H.S.scheme] {E : Embedding H}
    (D : TensorTower E) (F : Crystal H) (L : LinearRealization D F)
    (K : CochainComplex (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ)
    (hK : ReadsLinearly F K) :
    let P := (inverseImage H).rightAdjoint
    ∃ (I : CochainComplex (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ)
      (j : K ⟶ I) (Z : CochainComplex (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ)
      (a : (P.mapHomologicalComplex upN).obj I ⟶ Z) (b : limit L.levels ⟶ Z),
      QuasiIso j ∧ (∀ n, P.rightAcyclic ((I.extend ComplexShape.embeddingUpNat).X n)) ∧
        OnFrames E a ∧ OnFrames E b := by
  intro R
  let W := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
  have : HasLimits W := ModuleCat.hasLimits
  let G := closedOpen H
  have : G.IsCocontinuous (zariski H) JX := closedOpen_cocontinuous H
  have : ∀ Y : (Object H)ᵒᵖ ⥤ W, G.op.HasPointwiseRightKanExtension Y := fun _ _ ↦ inferInstance
  let R' := G.sheafPushforwardCocontinuous W (zariski H) JX
  let adj := sheafifiedRestrictionAdjunction (A := W) G (zariski H) JX
  have : R'.IsRightAdjoint := adj.isRightAdjoint
  let i : R ≅ R' := (Adjunction.ofIsLeftAdjoint (inverseImage H)).rightAdjointUniq adj
  let q (Y : Sheaf (zariski H) W) (X : Object H) := (G.op.ranCounit.app Y.obj).app (op X)
  obtain ⟨P, hP, ρ, b, hr, hb⟩ := Envelope.evaluate W E R' q
    (fun Y _ _ f ↦ (G.op.ranCounit.app Y.obj).naturality f.op)
    (fun v X ↦ NatTrans.congr_app (G.op.ranCounit.naturality v.hom) (op X))
  obtain ⟨e, t, v, hv⟩ := linearReaders D F L hK
  obtain ⟨w, _⟩ := towerComparison (D := D) (C := L.levels) (U := forget₂ W AddCommGrpCat.{u+1})
    t P e b hb v hv
  let Q := P ⋙ lim
  let s : limit L.levels ≅ (Q.mapHomologicalComplex upN).obj K :=
    (towerLimitIso _).app L.levels ≪≫ (lim.mapHomologicalComplex upN).mapIso w
  obtain ⟨I, j, hj, hI⟩ := resolveForms K
  let a := (NatTrans.mapHomologicalComplex (envelopeCone ρ) upN).app I
  let d := (Q.mapHomologicalComplex upN).map j
  let l := (NatIso.mapHomologicalComplex i upN).app I
  refine ⟨I, j, _, l.hom ≫ a, s.hom ≫ d, hj, fun n ↦ R.rightAcyclic_of_injective _, ?_, ?_⟩
  · intro c _ hc
    have h := (envelope_edges _ (.modules _) F e j hj hI ρ c hc (b c) (fun Y n ↦ hr Y n c)).1
    rw [CategoryTheory.Functor.map_comp]
    exact quasiIso_comp _ _
  · intro c _ hc
    have h := (envelope_edges _ (.modules _) F e j hj hI ρ c hc (b c) (fun Y n ↦ hr Y n c)).2
    rw [CategoryTheory.Functor.map_comp]
    exact quasiIso_comp _ _

private theorem derive_acyclic_complex {V W : Type*} [Category* V] [Category* W]
    [Abelian V] [Abelian W] [EnoughInjectives V] (P : V ⥤ W) [P.Additive]
    (I : CochainComplex V ℕ) (h : ∀ n, P.rightAcyclic ((I.extend ComplexShape.embeddingUpNat).X n)) :
    Nonempty (P.rightDerivedFunctorPlus.obj ((toDerivedPlus V).obj I) ≅
      (toDerivedPlus W).obj ((P.mapHomologicalComplex upN).obj I)) := by
  let B : CochainComplex.Plus V := ⟨I.extend ComplexShape.embeddingUpNat, ⟨0, inferInstanceAs
    (CochainComplex.IsStrictlyGE (I.extend ComplexShape.embeddingUpNat) 0)⟩⟩
  have := derivedUnit_of_acyclic P B h
  refine ⟨(asIso (P.rightDerivedFunctorPlusUnit.app B)).symm ≪≫
    DerivedCategory.Plus.ι.preimageIso ?_⟩
  exact DerivedCategory.Q.mapIso (Stacks.DerivedIndexing.mapExtendIsoSymm P ComplexShape.embeddingUpNat I)

/-- Paper: GB Proposition 6.3.3, p. 41. In the ordinary bounded-below derived
category of Zariski sheaves of A-modules, the derived direct image of the
crystal is its completed tensor complex.
Deviation: E-007 — the printed isomorphism lives in the derived infinity-category D(X, A);
only its image in the ordinary bounded-below derived category DerivedCategory.Plus is stated,
and Y-independence is stated in existence form as localmain_indep. -/
theorem localmain [IsAffine H.S.scheme] {E : Embedding H} (D : TensorTower E) (F : Crystal H)
    (L : LinearRealization D F) :
    Nonempty (((inverseImage H).rightAdjoint.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj L.sheaf)) ≅
      (toDerivedPlus (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))).obj (limit L.levels)) := by
  obtain ⟨K, p, hK, hp⟩ := linear_forms_projection D F L
  obtain ⟨I, j, Z, a, b, hj, hI, ha, hb⟩ := linear_forms_restriction D F L K hK
  let P := (inverseImage H).rightAdjoint
  let R := P.rightDerivedFunctorPlus
  have := hp.invert
  have := derived_map_iso j
  have := ha.quasiIso
  have := hb.quasiIso
  have := derived_map_iso a
  have := derived_map_iso b
  obtain ⟨e⟩ := derive_acyclic_complex P I hI
  exact ⟨R.mapIso ((singlePlusIso _ 0).app L.sheaf).symm ≪≫
    (asIso ((toDerivedPlus _ ⋙ R).map p)).symm ≪≫ R.mapIso (asIso ((toDerivedPlus _).map j)) ≪≫ e ≪≫
    asIso ((toDerivedPlus _).map a) ≪≫ (asIso ((toDerivedPlus _).map b)).symm⟩

end

section

private def linearCoefficientIso {E E' : Embedding H} {D : TensorTower E} {D' : TensorTower E'}
    {F : Crystal H} (L : LinearRealization D F) (L' : LinearRealization D' F) : L.sheaf ≅ L'.sheaf := by
  classical
  let a := L.laws.coefficient.choose
  let b := L'.laws.coefficient.choose
  have ha := L.laws.coefficient.choose_spec
  have hb := L'.laws.coefficient.choose_spec
  let e (T : (Object H)ᵒᵖ) :
      L.sheaf.obj.obj T ≃ₗ[Γ(H.S.scheme, ⊤)] L'.sheaf.obj.obj T :=
    { toAddEquiv := (a T.unop).trans (b T.unop).symm
      map_smul' := fun r m ↦ by
        apply (b T.unop).injective
        change b T.unop ((b T.unop).symm (a T.unop (r • m))) =
          b T.unop (r • (b T.unop).symm (a T.unop m))
        rw [AddEquiv.apply_symm_apply, ha.2, hb.2, AddEquiv.apply_symm_apply] }
  refine (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun T ↦ (e T).toModuleIso) ?_)
  intro T U f
  apply ModuleCat.hom_ext
  ext m
  apply (b U.unop).injective
  change b U.unop ((b U.unop).symm (a U.unop (L.sheaf.obj.map f m))) =
    b U.unop (L'.sheaf.obj.map f ((b T.unop).symm (a T.unop m)))
  rw [AddEquiv.apply_symm_apply]
  have ha' := ha.1 U.unop T.unop f.unop m
  have hb' := hb.1 U.unop T.unop f.unop ((b T.unop).symm (a T.unop m))
  rw [Quiver.Hom.op_unop] at ha' hb'
  exact ha'.trans ((congrArg (((coefficients H).obj F).map f)
    ((b T.unop).apply_symm_apply (a T.unop m))).symm.trans hb'.symm)

end

/-- Paper: GB Proposition 6.3.3, p. 41. Over an affine base, any two smooth
ambient embeddings of X give isomorphic completed tensor complexes for the
same crystal in the ordinary bounded-below derived category of A-module sheaves.
Deviation: E-007 — this states the existence of the isomorphism. -/
theorem localmain_indep [IsAffine H.S.scheme] {E E' : Embedding H}
    (D : TensorTower E) (D' : TensorTower E') (F : Crystal H)
    (L : LinearRealization D F) (L' : LinearRealization D' F) :
    Nonempty ((toDerivedPlus (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))).obj (limit L.levels) ≅
      (toDerivedPlus _).obj (limit L'.levels)) := by
  obtain ⟨e⟩ := localmain D F L
  obtain ⟨e'⟩ := localmain D' F L'
  let G := DerivedCategory.Plus.singleFunctor _ 0 ⋙
    (inverseImage H).rightAdjoint.rightDerivedFunctorPlus
  exact ⟨e.symm ≪≫ G.mapIso (linearCoefficientIso L L') ≪≫ e'⟩

-- TODO(later): GB Proposition 6.3.3, pp. 41–42, needs a derived infinity-category
-- of hypersheaves with the higher restriction compatibilities of the comparison.

section

private def inverseImageGlobalSectionsIso (H₀ : Situation.{u}) :
    let A := ModuleCat.{u+1} Γ(H₀.S.scheme, ⊤)
    let J := zariski H₀
    let J₀ := Opens.grothendieckTopology H₀.X.carrier
    (inverseImage H₀).rightAdjoint ⋙ (sheafToPresheaf J₀ A ⋙ (evaluation _ _).obj (op ⊤)) ≅
      sheafToPresheaf J A ⋙ lim := by
  let A := ModuleCat.{u+1} Γ(H₀.S.scheme, ⊤)
  let J := zariski H₀
  let J₀ := Opens.grothendieckTopology H₀.X.carrier
  let G := closedOpen H₀
  have : G.IsCocontinuous J J₀ := closedOpen_cocontinuous H₀
  have : ∀ P : (Object H₀)ᵒᵖ ⥤ A, G.op.HasPointwiseRightKanExtension P :=
    fun _ _ ↦ inferInstance
  let h := sheafifiedRestrictionAdjunction (A := A) G J J₀
  let h₀ := sheafificationAdjunction J₀ A
  let h₁ := sheafificationAdjunction J A
  let e := ((h₀.comp h).ofNatIsoRight
    (G.sheafPushforwardCocontinuousCompSheafToPresheafIso A J J₀)).leftAdjointUniq
    ((G.op.ranAdjunction A).comp h₁)
  let ec : constantSheaf J₀ A ⋙ inverseImage H₀ ≅ constantSheaf J A :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.constCompWhiskeringLeftIso (Object H₀)ᵒᵖ (C := A) G.op) _
  let adj := Adjunction.ofIsLeftAdjoint (inverseImage H₀)
  let globalZar := constantSheafAdj J₀ A (isTerminalTop (α := H₀.X.Opens))
  let globalCris := (constLimAdj (J := (Object H₀)ᵒᵖ) (C := A)).comp h₁
  exact ((globalZar.comp adj).ofNatIsoLeft ec).rightAdjointUniq globalCris

end

/-- Paper: GB Remark 6.2.2, p. 32. For affine S the global comparison of
Theorem 6.2.1 also identifies the two derived objects over its ring of global
sections, with scalars induced by the crystal and the finite-level tensors. -/
theorem affine_global_comparison [IsAffine H.S.scheme] {E : Embedding H} (D : TensorTower E)
    (F : Crystal H) (L : LinearRealization D F) :
    let A := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
    let onCris := sheafToPresheaf (zariski H) A ⋙ lim
    let onZar := sheafToPresheaf JX A ⋙ (evaluation _ _).obj (op ⊤)
    Nonempty (onCris.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj L.sheaf) ≅
      onZar.rightDerivedFunctorPlus.obj ((toDerivedPlus _).obj (limit L.levels))) := by
  dsimp only
  let A := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
  let P := (inverseImage H).rightAdjoint
  let Q := sheafToPresheaf JX A ⋙ (evaluation _ _).obj (op ⊤)
  let S := sheafToPresheaf (zariski H) A ⋙ lim
  have : PreservesFiniteLimits (inverseImage H) := by
    dsimp only [inverseImage]
    infer_instance
  have : P.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (Adjunction.ofIsLeftAdjoint (inverseImage H))
  let e : P ⋙ Q ≅ S := inverseImageGlobalSectionsIso H
  let eR : (P ⋙ Q).rightDerivedFunctorPlus ≅ S.rightDerivedFunctorPlus :=
    { hom := e.hom.rightDerivedFunctorPlus
      inv := e.inv.rightDerivedFunctorPlus
      hom_inv_id := by
        rw [← NatTrans.rightDerivedFunctorPlus_comp, e.hom_inv_id, NatTrans.rightDerivedFunctorPlus_id]
      inv_hom_id := by
        rw [← NatTrans.rightDerivedFunctorPlus_comp, e.inv_hom_id, NatTrans.rightDerivedFunctorPlus_id] }
  obtain ⟨h⟩ := localmain D F L
  exact ⟨(eR.symm ≪≫ Stacks.DerivedIndexing.rightDerivedPlusCompIso P Q).app _ ≪≫
    Q.rightDerivedFunctorPlus.mapIso h⟩

section

attribute [local instance] chartPreorder

private theorem linearChartIso
    {P Q : CochainComplex (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ}
    (t : (forgetLinearComplex H).obj P ≅ (forgetLinearComplex H).obj Q)
    (h : ∀ (c : Chart H) (k : ℕ) (r : Γ(H.S.scheme, ⊤))
        (m : (P.X k).obj.obj (op c.U.1)),
      (t.hom.f k).hom.app (op c.U.1) (r • m) =
        r • (show (Q.X k).obj.obj (op c.U.1) from (t.hom.f k).hom.app (op c.U.1) m)) :
    Nonempty (P ≅ Q) := by
  let v (c : Chart H) (k : ℕ) : (P.X k).obj.obj (op c.U.1) ≅ (Q.X k).obj.obj (op c.U.1) :=
    let i := ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op c.U.1)).mapIso
      (HomologicalComplex.Hom.isoApp t k))
    LinearEquiv.toModuleIso (R := Γ(H.S.scheme, ⊤)) {
      toFun := i.hom
      invFun := i.inv
      left_inv := fun m ↦ ConcreteCategory.congr_hom i.hom_inv_id m
      right_inv := fun m ↦ ConcreteCategory.congr_hom i.inv_hom_id m
      map_add' := fun x y ↦ i.hom.hom.map_add x y
      map_smul' := h c k }
  refine ⟨(glueComparison (H := H) P Q v ?_ ?_).choose⟩
  · intro a b f k
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun m ↦ ConcreteCategory.congr_hom
      ((t.hom.f k).hom.naturality ((smoothBasis H).map f).op) m
  · intro c i j
    apply ModuleCat.hom_ext
    have he := NatTrans.congr_app (congrArg (sheafToPresheaf _ _).map (t.hom.comm i j)) (op c.U.1)
    exact LinearMap.ext fun m ↦ ConcreteCategory.congr_hom he m

private theorem linearStable [Smooth H.f] {F : Crystal H} {D : TensorTower (selfEmbedding H)}
    (L : LinearRealization D F) : Nonempty (limit L.levels ≅ L.levels.obj (op 0)) := by
  obtain ⟨i, _⟩ := L.laws.tensor
  refine ⟨stableLimit _ (fun r ↦ ?_)⟩
  let f := (homOfLE (Nat.zero_le r)).op
  have : IsIso ((D.diagram.obj F).map f) := D.self_reduction F r
  have : (forgetLinearComplex H).ReflectsIsomorphisms := by
    unfold forgetLinearComplex
    infer_instance
  have : IsIso ((L.levels ⋙ forgetLinearComplex H).map f ≫ i.hom.app (op 0)) := by
    rw [i.hom.naturality]
    dsimp only [Functor.comp_map]
    infer_instance
  have hf : IsIso ((L.levels ⋙ forgetLinearComplex H).map f) :=
    IsIso.of_isIso_comp_right _ (i.hom.app (op 0))
  have : IsIso ((forgetLinearComplex H).map (L.levels.map f)) := hf
  exact isIso_of_reflects_iso (L.levels.map f) (forgetLinearComplex H)

private theorem linearOfForms {R : Type*} [CommRing R] {P Q : Type*}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    {E : Embedding H} (F : Crystal H) (c : EmbeddedChart E) (k : ℕ)
    (v : (localComplex F c 0).X k ≃+ P) (t : P →+ Q) (r : R)
    (h : ∀ m z, t (r • v (localForm F c 0 k m z)) = r • t (v (localForm F c 0 k m z))) :
    ∀ m, t (r • m) = r • t m := by
  have he : (t.comp (DistribSMul.toAddMonoidHom P r)).comp v.toAddMonoidHom =
      ((DistribSMul.toAddMonoidHom Q r).comp t).comp v.toAddMonoidHom :=
    localComplex_addHom_ext F c 0 k _ _ h
  intro m
  obtain ⟨x, rfl⟩ := v.surjective m
  exact DFunLike.congr_fun he x

private def linearReader {P : Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))}
    {Q : TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier}
    (i : (sheafCompose JX (forget₂ (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) AddCommGrpCat)).obj P ≅
      (sheafCompose JX AddCommGrpCat.uliftFunctor.{u+1,u}).obj Q)
    (U : H.X.Opens) : Q.obj.obj (op U) ≃+ P.obj.obj (op U) :=
  let a := ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)).mapIso i)
  AddEquiv.ulift.symm.trans a.symm.addCommGroupIsoToAddEquiv

private theorem linearAtZero [Smooth H.f] {M : H.X.Modules} {conn : ZariskiConnection M}
    {F : Crystal H} (e : Association F M conn) (D : TensorTower (selfEmbedding H))
    (L : LinearRealization D F) (K : TwistedDeRham conn)
    (C : CochainComplex (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ)
    (hC : IsLinearDeRham K C) :
    Nonempty (L.levels.obj (op 0) ≅ C) := by
  obtain ⟨i, hi⟩ := L.laws.tensor
  obtain ⟨j, hj⟩ := hC
  obtain ⟨t, ht⟩ := atZero_iso e D K
  let P := L.levels.obj (op 0)
  let Q := (D.diagram.obj F).obj (op 0)
  let u : (forgetLinearComplex H).obj P ≅ (liftAbelianComplex H).obj Q := i.app (op 0)
  let b := u ≪≫ (liftAbelianComplex H).mapIso t ≪≫ j.symm
  apply linearChartIso b
  intro c k r
  let d := selfChart c
  let v := linearReader (H := H) (P := P.X k) (Q := Q.X k)
    (HomologicalComplex.Hom.isoApp u k) c.U.1
  let w := linearReader (H := H) (P := C.X k) (Q := K.complex.X k)
    (HomologicalComplex.Hom.isoApp j k) c.U.1
  let x := (HomologicalComplex.Hom.isoApp (D.chartIso F d 0) k).symm.addCommGroupIsoToAddEquiv
  let g : (P.X k).obj.obj (op c.U.1) →+ (C.X k).obj.obj (op c.U.1) :=
    ((b.hom.f k).hom.app (op c.U.1)).hom
  have hg (m) (z : Fin k → (d.P.fiber 0).B) :
      g (v (x (localForm F d 0 k m z))) = w ((K.sections c k).symm
        (c.monomial M (e.value d m) ((d.P.fiber 0).augmentation ∘ z))) := by
    let y : (Q.X k).obj.obj (op c.U.1) := x (localForm F d 0 k m z)
    change w ((t.hom.f k).hom.app (op c.U.1) (v.symm (v y))) = _
    exact congrArg w (((congrArg ((t.hom.f k).hom.app (op c.U.1)) (v.symm_apply_apply y)).trans
      (ConcreteCategory.congr_hom (ht c k) y)).trans (atZero_read e D K c k m z))
  apply linearOfForms F d k (x.trans v) g r
  intro m z
  let a := H.S.scheme.presheaf.map (homOfLE (show c.V.1 ≤ ⊤ from le_top)).op r
  let s : (rings H).obj (op (d.level 0)) := algebraMap d.A (d.P.fiber 0).B a
  have hs : e.value d (s • m) = algebraMap c.A c.base.R a • (show c.sections M from e.value d m) :=
    (e.laws.scalar d _ m).trans (congrArg (fun q : c.base.R ↦ q • (show c.sections M from e.value d m))
      ((d.P.fiber 0).augmentation.commutes a))
  refine (congrArg g (hi d 0 k r m z).symm).trans ((hg (s • m) z).trans ?_)
  rw [hs]
  exact (hj c k r (e.value d m) ((d.P.fiber 0).augmentation ∘ z)).trans
    (congrArg (fun y : (C.X k).obj.obj (op c.U.1) ↦ r • y) (hg m z).symm)

end

/-- Paper: GB Corollary 6.2.4 and Proposition 6.3.3, pp. 32, 41. For smooth
X over an affine base the ordinary twisted de Rham complex computes the
derived direct image as a sheaf of base modules. This comparison restricts to
opens by applying derived restriction to a single isomorphism on X. -/
theorem globalaffbase_directImage [IsAffine H.S.scheme] [Smooth H.f] (M : H.X.Modules)
    (hM : M.IsQuasicoherent) (conn : ZariskiConnection M) (hqn : QuasiNilpotent M conn) (hi : Integrable conn)
    (F : Crystal H) (e : Association F M conn) (D : TensorTower (selfEmbedding H)) (L : LinearRealization D F)
    (K : TwistedDeRham conn) (C : CochainComplex (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ)
    (hC : IsLinearDeRham K C) :
    Nonempty ((inverseImage H).rightAdjoint.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj L.sheaf) ≅ (toDerivedPlus _).obj C) := by
  obtain ⟨α⟩ := localmain D F L
  obtain ⟨u⟩ := linearStable L
  obtain ⟨v⟩ := linearAtZero e D L K C hC
  exact ⟨α ≪≫ (toDerivedPlus _).mapIso (u ≪≫ v)⟩

section

open Stacks.DerivedIndexing HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns

variable {A V : Type*} [Category* A] [Abelian A] [Category* V] [Abelian V]

private theorem derived_resolution [EnoughInjectives A] (P : A ⥤ V) [P.Additive] (M : A) :
    Nonempty (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj M) ≅
      (toDerivedPlus V).obj ((P.mapHomologicalComplex upN).obj (injectiveResolution M).cocomplex)) := by
  let e := P.rightDerivedFunctorPlus.mapIso (singleIsoResPlusQh.app M) ≪≫
    (resDerivedIso P).symm.app M
  refine ⟨e ≪≫ DerivedCategory.Plus.ι.preimageIso ?_⟩
  exact (DerivedCategory.quotientCompQhIso V).app _ ≪≫ DerivedCategory.Q.mapIso (mapExtendIso P ComplexShape.embeddingUpNat
    (injectiveResolution M).cocomplex).symm

open scoped Simplicial
local notation "Idx" => SimplexCategory × ℕᵒᵖ

variable [HasCountableCoproducts V] [HasLimitsOfShape ℕᵒᵖ V]

/-- Take the two augmentations to the total complex only after checking
each of them one degree at a time. -/
private theorem derived_edges (G : CochainComplex V ℕ) (D : Idx ⥤ V)
    (K : CochainComplex (Idx ⥤ V) ℕ)
    (r : ((Functor.const Idx).mapHomologicalComplex upN).obj G ⟶ K)
    (a : D ⟶ K.X 0) (ha : a ≫ K.d 0 1 = 0)
    (s : ∀ p, (CochainComplex.single₀ V).obj (G.X p) ⟶ (AffineCris.cechAlexander V).obj (K.X p))
    (hs : ∀ p, (s p).f 0 = limit.lift ((Functor.curry.obj (K.X p)).obj ⦋0⦌)
      ⟨G.X p, Functor.whiskerLeft (Prod.sectR ⦋0⦌ ℕᵒᵖ) (r.f p)⟩)
    (hqs : ∀ p, QuasiIso (s p))
    (t : ∀ q, (CochainComplex.single₀ V).obj (((AffineCris.cechAlexander V).obj D).X q) ⟶
        (flip (((AffineCris.cechAlexander V).mapHomologicalComplex upN).obj K)).X q)
    (ht : ∀ q, (t q).f 0 = ((AffineCris.cechAlexander V).map a).f q)
    (hqt : ∀ q, QuasiIso (t q)) :
    Nonempty ((toDerivedPlus V).obj G ≅
      (toDerivedPlus V).obj ((AffineCris.cechAlexander V).obj D)) := by
  let B : HomologicalComplex₂ V upN upN := ((AffineCris.cechAlexander V).mapHomologicalComplex upN).obj K
  let Z := (CochainComplex.single₀ V).mapHomologicalComplex upN
  let f : Z.obj G ⟶ B :=
    { f := s
      comm' := fun p q _ ↦ by
        apply HomologicalComplex.from_single_hom_ext
        change (s p).f 0 ≫ lim.map _ = ((CochainComplex.single₀ V).map _).f 0 ≫ (s q).f 0
        rw [CochainComplex.single₀_map_f_zero, hs, hs]
        apply limit.hom_ext
        intro n
        erw [Category.assoc, limit.map_π, limit.lift_π_assoc, Category.assoc, limit.lift_π]
        exact NatTrans.congr_app (r.comm p q) (⦋0⦌, n) }
  let g : Z.obj ((AffineCris.cechAlexander V).obj D) ⟶ B.flip :=
    { f := t
      comm' := fun p q _ ↦ by
        apply HomologicalComplex.from_single_hom_ext
        change (t p).f 0 ≫ (B.X 0).d p q = ((CochainComplex.single₀ V).map _).f 0 ≫ (t q).f 0
        rw [CochainComplex.single₀_map_f_zero, ht, ht]
        exact ((AffineCris.cechAlexander V).map a).comm p q }
  obtain ⟨i, hi⟩ := AffineCris.exists_sectionEdge G K r
  obtain ⟨j, hj⟩ := AffineCris.exists_coefficientEdge D K a ha
  have hqi : QuasiIso i := AffineCris.quasiIso_of_rowEdge G f hqs i
    (fun p ↦ (hi p).trans (congrArg (· ≫ _) (hs p).symm))
  have hqj : QuasiIso j := AffineCris.quasiIso_of_columnEdge _ (B := B) g hqt j
    (fun q ↦ (hj q).trans (congrArg (· ≫ _) (ht q).symm))
  have hi₀ := derived_map_iso i
  have hj₀ := derived_map_iso j
  exact ⟨asIso ((toDerivedPlus V).map i) ≪≫ (asIso ((toDerivedPlus V).map j)).symm⟩

end

section

open scoped Simplicial
open HomologicalComplex₂
local notation "Idx" => SimplexCategory × ℕᵒᵖ

/-- A resolution of a diagonal coefficient diagram, with Čech augmentations
in each resolution degree and coefficient augmentations in each Čech degree.
Exactness is tested on sections on arbitrarily small neighbourhoods. -/
private def ResolvesDiagonal {X : TopCat.{u}} {W : Type*} [Category* W] [Abelian W]
    [HasSheafify (Opens.grothendieckTopology X) W] [HasLimitsOfShape ℕᵒᵖ W]
    (G : CochainComplex (TopCat.Sheaf W X) ℕ) (D : Idx ⥤ TopCat.Sheaf W X) : Prop :=
  let V := TopCat.Sheaf W X
  ∃ (K : CochainComplex (Idx ⥤ V) ℕ)
    (r : ((Functor.const Idx).mapHomologicalComplex upN).obj G ⟶ K)
    (a : D ⟶ K.X 0),
    a ≫ K.d 0 1 = 0 ∧
    (∀ p, ∃ s : (CochainComplex.single₀ V).obj (G.X p) ⟶ (AffineCris.cechAlexander V).obj (K.X p),
      s.f 0 = limit.lift ((Functor.curry.obj (K.X p)).obj ⦋0⦌)
        ⟨G.X p, Functor.whiskerLeft (Prod.sectR ⦋0⦌ ℕᵒᵖ) (r.f p)⟩ ∧ LocallyQuasiIso s) ∧
    ∀ q, ∃ t : (CochainComplex.single₀ V).obj (((AffineCris.cechAlexander V).obj D).X q) ⟶
        (flip (((AffineCris.cechAlexander V).mapHomologicalComplex upN).obj K)).X q,
      t.f 0 = ((AffineCris.cechAlexander V).map a).f q ∧ LocallyQuasiIso t

private theorem ResolvesDiagonal.compare {X : TopCat.{u}} {W : Type*} [Category* W] [Abelian W]
    [HasSheafify (Opens.grothendieckTopology X) W] [HasLimitsOfShape ℕᵒᵖ W]
    [HasCountableCoproducts (TopCat.Sheaf W X)]
    {G : CochainComplex (TopCat.Sheaf W X) ℕ} {D : Idx ⥤ TopCat.Sheaf W X}
    (h : ResolvesDiagonal G D) :
    Nonempty ((toDerivedPlus _).obj G ≅
      (toDerivedPlus _).obj ((AffineCris.cechAlexander _).obj D)) := by
  obtain ⟨K, r, a, ha, hs, ht⟩ := h
  choose s hs hqs using hs
  choose t ht hqt using ht
  exact derived_edges G D K r a ha s hs (fun p ↦ localQuasiIso _ (hqs p))
    t ht (fun q ↦ localQuasiIso _ (hqt q))

section
variable {V : Type*} [Category* V] [Abelian V] [HasLimitsOfShape ℕᵒᵖ V]
open AlgebraicTopology

private def cechAug {D : Idx ⥤ V} {A : V} (r : (Functor.const Idx).obj A ⟶ D) :
    (CochainComplex.single₀ V).obj A ⟶ (AffineCris.cechAlexander V).obj D := by
  let l := fun q ↦ limit.lift ((Functor.curry.obj D).obj q)
    ⟨A, Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) r⟩
  refine (CochainComplex.fromSingle₀Equiv _ _).symm ⟨l ⦋0⦌, ?_⟩
  have eq (j : Fin 2) :
      l ⦋0⦌ ≫ lim.map ((Functor.curry.obj D).map (SimplexCategory.δ j)) = l ⦋1⦌ := by
    apply limit.hom_ext
    intro n
    dsimp only [l]
    erw [Category.assoc, limit.map_π, limit.lift_π_assoc, limit.lift_π]
    exact (r.naturality (Prod.mkHom (SimplexCategory.δ j) (𝟙 n))).symm.trans (Category.id_comp _)
  have hd : ((AffineCris.cechAlexander V).obj D).d 0 1 =
      lim.map ((Functor.curry.obj D).map (SimplexCategory.δ (0 : Fin 2))) -
      lim.map ((Functor.curry.obj D).map (SimplexCategory.δ (1 : Fin 2))) := by
    let C := ((Functor.whiskeringRight _ _ _).obj (lim : (ℕᵒᵖ ⥤ V) ⥤ V)).obj
      (Functor.curry.obj D)
    refine (CochainComplex.of_d (fun n ↦ C.obj ⦋n⦌) (AlternatingCofaceMapComplex.objD C) 0).trans ?_
    change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • CosimplicialObject.δ C i) = _
    simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
      neg_one_zsmul, sub_eq_add_neg]
    rfl
  erw [hd, Preadditive.comp_sub, eq, eq, sub_self]

private theorem cechAug_zero {D : Idx ⥤ V} {A : V} (r : (Functor.const Idx).obj A ⟶ D) :
    (cechAug r).f 0 = limit.lift ((Functor.curry.obj D).obj ⦋0⦌)
      ⟨A, Functor.whiskerLeft (Prod.sectR ⦋0⦌ ℕᵒᵖ) r⟩ :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

end

section
variable {A V : Type*} [Category* A] [Abelian A] [Category* V] [Abelian V]
variable {S : A} (I : InjectiveResolution S) (T : A ⥤ V) [T.PreservesZeroMorphisms]

private def resolutionAug {B : V} (e : B ≅ T.obj S) :
    (CochainComplex.single₀ V).obj B ⟶ (T.mapHomologicalComplex upN).obj I.cocomplex :=
  (CochainComplex.single₀ V).map e.hom ≫
    (HomologicalComplex.singleMapHomologicalComplex T upN 0).inv.app S ≫
    (T.mapHomologicalComplex upN).map I.ι

private theorem resolutionAug_zero {B : V} (e : B ≅ T.obj S) :
    (resolutionAug I T e).f 0 = e.hom ≫ T.map (I.ι.f 0) := by
  simp only [resolutionAug, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  have h : T.map (𝟙 S) = 𝟙 _ := T.map_id _
  change e.hom ≫ (𝟙 _ ≫ T.map (𝟙 S)) ≫ T.map (I.ι.f 0) = _
  rw [h, Category.id_comp, Category.id_comp]
end

section
variable {A W : Type*} [Category* A] [Category* W] [Abelian A] [Abelian W]
    {X : TopCat.{u}} [HasSheafify (Opens.grothendieckTopology X) W]
    {S : A} (I : InjectiveResolution S)

local notation "V" => TopCat.Sheaf W X
private def acyclicOnBasis (T : A ⥤ V) [T.PreservesZeroMorphisms] : Prop :=
  ∀ U : Opens X, ∀ x ∈ U, ∃ Z : Opens X, x ∈ Z ∧ Z ≤ U ∧
    QuasiIso (((T ⋙ (sheafToPresheaf (Opens.grothendieckTopology X) W ⋙
      (evaluation _ _).obj (op Z))).mapHomologicalComplex upN).map I.ι)

private theorem locally_resolution (T : A ⥤ V) [T.PreservesZeroMorphisms] {B : V}
    (e : B ≅ T.obj S) (h : acyclicOnBasis I T) : LocallyQuasiIso (resolutionAug I T e) := by
  intro U x hx
  obtain ⟨Z, hz, hzu, hh⟩ := h U x hx
  refine ⟨Z, hz, hzu, ?_⟩
  let R := ((sheafToPresheaf (Opens.grothendieckTopology X) W ⋙ (evaluation _ _).obj (op Z))).mapHomologicalComplex upN
  unfold resolutionAug
  rw [Functor.map_comp, Functor.map_comp]
  have : QuasiIso (R.map ((T.mapHomologicalComplex upN).map I.ι)) :=
    hh
  apply quasiIso_comp

variable [HasLimitsOfShape ℕᵒᵖ W]

private theorem assembleDiagonal (U : A ⥤ V) [U.PreservesZeroMorphisms]
    (P : A ⥤ Idx ⥤ V) [P.PreservesZeroMorphisms]
    (ρ : U ⋙ (Functor.const Idx) ⟶ P) (D : Idx ⥤ V) (e : D ≅ P.obj S)
    (rows : ∀ Y : A, Injective Y → LocallyQuasiIso (cechAug (ρ.app Y)))
    (cols : ∀ q : ℕ, acyclicOnBasis I (P ⋙ AffineCris.cechAlexander V ⋙ HomologicalComplex.eval _ upN q)) :
    ResolvesDiagonal ((U.mapHomologicalComplex upN).obj I.cocomplex) D := by
  let K := (P.mapHomologicalComplex upN).obj I.cocomplex
  let r := (ρ.mapHomologicalComplex upN).app I.cocomplex
  let a := e.hom ≫ P.map (I.ι.f 0)
  refine ⟨K, r, a, ?_, ?_, ?_⟩
  · change (e.hom ≫ P.map (I.ι.f 0)) ≫ P.map _ = _
    rw [Category.assoc, ← Functor.map_comp, I.ι_f_zero_comp_complex_d, Functor.map_zero, comp_zero]
  · intro p
    exact ⟨cechAug (ρ.app (I.cocomplex.X p)), cechAug_zero _, rows _ (I.injective p)⟩
  · intro q
    let E := AffineCris.cechAlexander V ⋙ HomologicalComplex.eval _ upN q
    let T := P ⋙ E
    refine ⟨resolutionAug I T (E.mapIso e), ?_, locally_resolution I T _ (cols q)⟩
    rw [resolutionAug_zero]
    exact (E.map_comp e.hom (P.map (I.ι.f 0))).symm
end



open AlgebraicTopology
section
variable {V W : Type*} [Category* V] [Category* W] [Abelian V] [Abelian W]
  [HasLimitsOfShape ℕᵒᵖ V] [HasLimitsOfShape ℕᵒᵖ W]
  (Z : V ⥤ W) [Z.Additive] [PreservesLimitsOfShape ℕᵒᵖ Z]

private def cofaces :
    alternatingCofaceMapComplex V ⋙ Z.mapHomologicalComplex upN ≅
      (Functor.whiskeringRight _ _ _).obj Z ⋙ alternatingCofaceMapComplex W :=
  NatIso.ofComponents (fun X ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    rintro i j rfl
    change 𝟙 _ ≫ _ = Z.map _ ≫ 𝟙 _
    erw [Category.id_comp, Category.comp_id]
    let Y := X ⋙ Z
    change (AlternatingCofaceMapComplex.obj Y).d i (i+1) =
      Z.map ((AlternatingCofaceMapComplex.obj X).d i (i+1))
    simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
      AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
    rfl)) (by
      intro X Y f
      ext n
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

private def afterLim : Functor.curry (C := SimplexCategory) (D := ℕᵒᵖ) (E := V) ⋙
    (Functor.whiskeringRight _ _ _).obj lim ⋙ (Functor.whiskeringRight _ _ _).obj Z ≅
    (Functor.whiskeringRight Idx _ _).obj Z ⋙ Functor.curry ⋙
      (Functor.whiskeringRight _ _ _).obj lim :=
  NatIso.ofComponents (fun D ↦ Functor.isoWhiskerLeft (Functor.curry.obj D)
    (preservesLimitNatIso Z)) (by
      intro X Y f
      ext q
      exact (preservesLimitNatIso Z).hom.naturality ((Functor.curry.map f).app q))

private def cechPost :
    AffineCris.cechAlexander V ⋙ Z.mapHomologicalComplex upN ≅
      (Functor.whiskeringRight Idx _ _).obj Z ⋙ AffineCris.cechAlexander W :=
  (Functor.isoWhiskerLeft (Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj lim)
    (cofaces Z)) ≪≫ Functor.isoWhiskerRight (afterLim Z) (alternatingCofaceMapComplex W)

private theorem cechPost_π {D : Idx ⥤ V} {L : Idx ⥤ W} (e : D ⋙ Z ≅ L)
    (q : ℕ) (n : ℕᵒᵖ) :
    ((cechPost Z).hom.app D ≫ (AffineCris.cechAlexander W).map e.hom).f q ≫
      limit.π ((Functor.curry.obj L).obj ⦋q⦌) n =
      Z.map (limit.π ((Functor.curry.obj D).obj ⦋q⦌) n) ≫ e.hom.app (⦋q⦌, n) := by
  let T := (Functor.curry.obj D).obj ⦋q⦌
  let a := (Functor.curry.map e.hom).app ⦋q⦌
  change ((𝟙 _ ≫ (preservesLimitIso Z T).hom) ≫ lim.map a) ≫ _ = _
  erw [Category.id_comp, Category.assoc, limit.map_π, preservesLimitIso_hom_π_assoc]
  rfl

variable {A : Type*} [Category* A]
  {P : A ⥤ Idx ⥤ V} {B : A ⥤ Idx ⥤ W}

private def cechRead
    (e : P ⋙ (Functor.whiskeringRight _ _ _).obj Z ≅ B) :
    P ⋙ AffineCris.cechAlexander V ⋙ Z.mapHomologicalComplex upN ≅
    B ⋙ AffineCris.cechAlexander W :=
  Functor.isoWhiskerLeft P (cechPost Z) ≪≫ Functor.isoWhiskerRight e (AffineCris.cechAlexander W)

private theorem cechRead_π
    (e : P ⋙ (Functor.whiskeringRight _ _ _).obj Z ≅ B) (Y : A)
    (q : ℕ) (n : ℕᵒᵖ) :
    ((cechRead Z e).hom.app Y).f q ≫ limit.π ((Functor.curry.obj (B.obj Y)).obj ⦋q⦌) n =
      Z.map (limit.π ((Functor.curry.obj (P.obj Y)).obj ⦋q⦌) n) ≫ (e.hom.app Y).app (⦋q⦌, n) :=
  cechPost_π Z (D := P.obj Y) (e.app Y) q n

private theorem cechRead_cone
    (e : P ⋙ (Functor.whiskeringRight _ _ _).obj Z ≅ B) (Y : A) {X : V}
    (t : (Functor.const Idx).obj X ⟶ P.obj Y)
    {L : W} (r : L ≅ Z.obj X) :
    ∃ a : (CochainComplex.single₀ W).obj L ≅
        (Z.mapHomologicalComplex upN).obj ((CochainComplex.single₀ V).obj X),
      ∀ n, (a.hom ≫ (Z.mapHomologicalComplex upN).map (cechAug t) ≫
          ((cechRead Z e).app Y).hom).f 0 ≫
            limit.π ((Functor.curry.obj (B.obj Y)).obj ⦋0⦌) n =
          r.hom ≫ Z.map (t.app (⦋0⦌, n)) ≫ (e.hom.app Y).app (⦋0⦌, n) := by
  let a := (CochainComplex.single₀ W).mapIso r ≪≫
    ((HomologicalComplex.singleMapHomologicalComplex Z upN 0).app X).symm
  have ha : a.hom.f 0 = r.hom := by
    simp only [a, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, HomologicalComplex.comp_f,
      Functor.mapIso_hom, CochainComplex.single₀_map_f_zero,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
    change r.hom ≫ 𝟙 _ ≫ Z.map (𝟙 X) = _
    rw [Z.map_id, Category.id_comp, Category.comp_id]
  refine ⟨a, fun n ↦ ?_⟩
  simp only [HomologicalComplex.comp_f, ha, Iso.app_hom]
  erw [Category.assoc, Category.assoc ((Z.mapHomologicalComplex upN).map (cechAug t) |>.f 0), cechRead_π Z e Y 0 n]
  change r.hom ≫ Z.map ((cechAug t).f 0) ≫ _ = _
  erw [← Category.assoc (Z.map _), ← Z.map_comp, cechAug_zero, limit.lift_π]
  rfl
end

section
variable {E : Embedding H} [IsSeparated E.g]

private def chartSlice (c : EmbeddedChart E) :
    Idx ⥤ StructuredArrow (op c.U.1) (closedOpen H).op where
  obj i := StructuredArrow.mk (Y := (chartNerve c).obj i) (𝟙 _)
  map g := StructuredArrow.homMk ((chartNerve c).map g) (Subsingleton.elim _ _)
  map_id i := StructuredArrow.hom_ext _ _ ((chartNerve c).map_id i)
  map_comp g h := StructuredArrow.hom_ext _ _ ((chartNerve c).map_comp g h)

private theorem chart_rows (c : EmbeddedChart E) (hc : c.V.1 = ⊤)
    (Y : Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) [Injective Y] :
    let Q := StructuredArrow.proj (op c.U.1) (closedOpen H).op ⋙ Y.obj
    ∃ s : (CochainComplex.single₀ _).obj (limit Q) ⟶
        (AffineCris.cechAlexander _).obj (chartNerve c ⋙ Y.obj),
      QuasiIso s ∧ ∀ n, s.f 0 ≫ limit.π ((Functor.curry.obj (chartNerve c ⋙ Y.obj)).obj ⦋0⦌) n =
        limit.π Q ((chartSlice c).obj (⦋0⦌, n)) := by
  intro Q
  let R := sheafToPresheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (sheafificationAdjunction _ _)
  have : Injective Y.obj := R.injective_obj_of_injective inferInstance
  have hiQ : Injective Q := slice_injective _ _ Y.obj
  have : Injective (show _ ⥤ ModuleCat.{u+1} (H.S.dividedPowers.toDividedPowerRing (op ⊤)) from Q) := hiQ
  exact diagonal_cech_injective (A := H.S.dividedPowers.toDividedPowerRing (op ⊤))
    c (chartSlice c) (fun X ↦ X.right.unop)
    (fun _ ↦ hc.symm ▸ le_top) (fun X ↦ leOfHom X.hom.unop)
    (fun _ _ ↦ ⟨fun f ↦ f.right.unop, fun f ↦ StructuredArrow.homMk f.op (Subsingleton.elim _ _),
      fun _ ↦ StructuredArrow.hom_ext _ _ rfl, fun _ ↦ rfl⟩) (by intros; rfl) Q

private theorem chart_cols (c : EmbeddedChart E) (q : ℕ)
    (F : Crystal H) (S : Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))
    (e : ∀ T, S.obj.obj (op T) ≃+ ((coefficients H).obj F).obj (op T))
    (he : ∀ T T' (f : T ⟶ T') m, e T (S.obj.map f.op m) = ((coefficients H).obj F).map f.op (e T' m))
    (I : InjectiveResolution S) :
    let N := Prod.sectR ⦋q⦌ ℕᵒᵖ ⋙ chartNerve c
    let P := sheafToPresheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ⋙
      (Functor.whiskeringLeft _ _ _).obj N ⋙ lim
    QuasiIso ((P.mapHomologicalComplex upN).map I.ι) := by
  intro N P
  have : HasSheafify (zariski H) (ModuleCat.{u+1} (H.S.dividedPowers.toDividedPowerRing (op ⊤))) := hasModuleSheafify H
  refine precision_resolution (A := H.S.dividedPowers.toDividedPowerRing (op ⊤)) N ?_ S I ?_
    (fun X ↦ crystal_resolution_sections F S e he I X.unop)
  · intro n
    let f := (N.map (homOfLE (Nat.le_succ n)).op).unop
    have hs : Function.Surjective f.ring := diagonal_surjective c ⦋q⦌ n
    have : Mono f := by
      constructor
      intro W a b h
      apply Hom.ext
      apply RingHom.ext
      intro x
      obtain ⟨z, rfl⟩ := hs x
      exact congrArg (fun k : W ⟶ _ ↦ k.ring z) h
    exact inferInstanceAs (Epi f.op)
  · intro n
    exact crystal_sections_surjective F S e he (N.map (homOfLE (Nat.le_succ n)).op).unop
      (diagonal_surjective c ⦋q⦌ n)

/-- Transport a quasi-isomorphism across a natural identification of
section functors, including its action on the differential. -/
private theorem transport_resolution {A W : Type*} [Category* A] [Category* W]
    [Abelian A] [Abelian W] {P Q : A ⥤ W} [P.PreservesZeroMorphisms] [Q.PreservesZeroMorphisms]
    {K L : CochainComplex A ℕ} (f : K ⟶ L) (e : P ≅ Q)
    (h : QuasiIso ((Q.mapHomologicalComplex upN).map f)) :
    QuasiIso ((P.mapHomologicalComplex upN).map f) := by
  let i := NatIso.mapHomologicalComplex e upN
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (i.app K) (i.app L)
    (i.hom.naturality f).symm)).2 h

private theorem chart_column_transport (c : EmbeddedChart E) (q : ℕ)
    (F : Crystal H) (S : Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))
    (e : ∀ T, S.obj.obj (op T) ≃+ ((coefficients H).obj F).obj (op T))
    (he : ∀ T T' (f : T ⟶ T') m, e T (S.obj.map f.op m) = ((coefficients H).obj F).map f.op (e T' m))
    (I : InjectiveResolution S) :
    let W := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
    let R := sheafToPresheaf (zariski H) W
    let B := R ⋙ (Functor.whiskeringLeft _ _ _).obj (chartNerve c)
    let T := B ⋙ AffineCris.cechAlexander W
    ∀ (P : Sheaf (zariski H) W ⥤ CochainComplex W ℕ) [P.PreservesZeroMorphisms],
      (P ≅ T) → QuasiIso (((P ⋙ HomologicalComplex.eval _ upN q).mapHomologicalComplex upN).map I.ι) := by
  intro W R B T P _ b
  let N := Prod.sectR ⦋q⦌ ℕᵒᵖ ⋙ chartNerve c
  let U := R ⋙ (Functor.whiskeringLeft _ _ _).obj N ⋙ lim
  let a : T ⋙ HomologicalComplex.eval _ upN q ≅ U := Iso.refl _
  exact transport_resolution I.ι ((Functor.isoWhiskerRight b _) ≪≫ a) (chart_cols c q F S e he I)

/-- Paper: GB §6.3, pp. 39–40. Chart description of the two augmentations
before testing exactness. On the basis over the whole affine base, evaluation
of the Čech complex is the complex of the chart nerve, naturally in the input
sheaf. The map out of the direct image has the indicated limit projections. -/
private theorem diagonal_evaluation [IsAffine H.S.scheme]
    (F : Crystal H) (C : DiagonalTower E F) (S : Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))
    (e : ∀ T, S.obj.obj (op T) ≃+ ((coefficients H).obj F).obj (op T))
    (he : ∀ T T' (f : T ⟶ T') m, e T (S.obj.map f.op m) = ((coefficients H).obj F).map f.op (e T' m))
    (hs : ∀ T (a : Γ(H.S.scheme, ⊤)) m, e T (a • m) = (show (rings H).obj (op T) from
      algebraMap T.chart.A T.D.B (H.S.scheme.presheaf.map (homOfLE le_top).op a)) • e T m) :
    let W := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
    let V := Sheaf JX W
    let R := (inverseImage H).rightAdjoint
    ∃ (P : Sheaf (zariski H) W ⥤ Idx ⥤ V) (_ : P.PreservesZeroMorphisms)
      (ρ : R ⋙ Functor.const Idx ⟶ P), Nonempty (C.diagram ≅ P.obj S) ∧
    ∀ (c : EmbeddedChart E), c.V.1 = ⊤ →
      let Z := sheafToPresheaf JX W ⋙ (evaluation _ _).obj (op c.U.1)
      let B := sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (chartNerve c)
      ∃ b : P ⋙ AffineCris.cechAlexander V ⋙ Z.mapHomologicalComplex upN ≅
          B ⋙ AffineCris.cechAlexander W,
      ∀ Y : Sheaf (zariski H) W,
        let Q := StructuredArrow.proj (op c.U.1) (closedOpen H).op ⋙ Y.obj
        ∃ a : (CochainComplex.single₀ W).obj (limit Q) ≅
          (Z.mapHomologicalComplex upN).obj ((CochainComplex.single₀ V).obj (R.obj Y)),
          ∀ n, (a.hom ≫ (Z.mapHomologicalComplex upN).map (cechAug (ρ.app Y)) ≫ (b.app Y).hom).f 0 ≫
            limit.π ((Functor.curry.obj (chartNerve c ⋙ Y.obj)).obj ⦋0⦌) n =
            limit.π Q ((chartSlice c).obj (⦋0⦌, n)) := by
  intro W V R
  let G := closedOpen H
  have : G.IsCocontinuous (zariski H) JX := closedOpen_cocontinuous H
  have : ∀ Y : (Object H)ᵒᵖ ⥤ W, G.op.HasPointwiseRightKanExtension Y := fun _ _ ↦ inferInstance
  let R' := G.sheafPushforwardCocontinuous W (zariski H) JX
  let i : R ≅ R' := (Adjunction.ofIsLeftAdjoint (inverseImage H)).rightAdjointUniq
    (sheafifiedRestrictionAdjunction G (zariski H) JX)
  let t (Y : Sheaf (zariski H) W) (X : Object H) := (G.op.ranCounit.app Y.obj).app (op X)
  obtain ⟨P, hP, r, hS, hr⟩ := DiagonalEvaluation.descend F C S e he hs R' t
    (fun Y _ _ f ↦ (G.op.ranCounit.app Y.obj).naturality f.op)
    (fun v X ↦ NatTrans.congr_app (G.op.ranCounit.naturality v.hom) (op X))
  let ρ : R ⋙ Functor.const Idx ⟶ P := Functor.whiskerRight i.hom _ ≫ r
  refine ⟨P, hP, ρ, hS, fun c hc ↦ ?_⟩
  intro Z B
  obtain ⟨b, hb⟩ := hr c hc
  refine ⟨cechRead Z b, fun Y ↦ ?_⟩
  intro Q
  let u : limit Q ≅ Z.obj (R'.obj Y) := (G.op.ranObjObjIsoLimit Y.obj (op c.U.1)).symm
  let v := u ≪≫ (Z.mapIso (i.app Y)).symm
  obtain ⟨a, ha⟩ := cechRead_cone Z b Y (ρ.app Y) v
  refine ⟨a, fun n ↦ (ha n).trans ?_⟩
  let j : Idx := (⦋0⦌, n)
  have h : (ρ.app Y).app j = (i.app Y).hom ≫ (r.app Y).app j := rfl
  rw [h, Z.map_comp, Category.assoc]
  erw [hb Y j]
  change (u.hom ≫ (Z.mapIso (i.app Y)).inv) ≫ (Z.mapIso (i.app Y)).hom ≫ _ = _
  erw [Category.assoc, Iso.inv_hom_id_assoc (Z.mapIso (i.app Y))]
  have w := G.op.ranObjObjIsoLimit_inv_π Y.obj (op c.U.1) ((chartSlice c).obj j)
  have hw : ((chartSlice c).obj j).hom = 𝟙 (op c.U.1) := rfl
  erw [hw, (G.op.ran.obj Y.obj).map_id, Category.id_comp] at w
  exact w

end

/-- Paper: GB Lemma 6.3.2(i), p. 39, and Remark 6.3.5, p. 42.
Evaluate a resolution of the coefficient sheaf at the diagonal thickenings.
On affine charts one needs Čech exactness for each injective term, and
exactness after the precision limit for each fixed tensor power. -/
private theorem diagonal_augmentations [IsAffine H.S.scheme] {E : Embedding H} [IsSeparated E.g]
    (F : Crystal H) (C : DiagonalTower E F) (S : Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))
    (e : ∀ T, S.obj.obj (op T) ≃+ ((coefficients H).obj F).obj (op T))
    (he : ∀ T T' (f : T ⟶ T') m, e T (S.obj.map f.op m) = ((coefficients H).obj F).map f.op (e T' m))
    (hs : ∀ T (a : Γ(H.S.scheme, ⊤)) m, e T (a • m) = (show (rings H).obj (op T) from
      algebraMap T.chart.A T.D.B (H.S.scheme.presheaf.map (homOfLE le_top).op a)) • e T m) :
    ResolvesDiagonal (((inverseImage H).rightAdjoint.mapHomologicalComplex upN).obj
      (injectiveResolution S).cocomplex) C.diagram := by
  obtain ⟨P, hP, ρ, ⟨i⟩, h⟩ := diagonal_evaluation F C S e he hs
  refine assembleDiagonal (injectiveResolution S) _ P ρ _ i ?_ ?_
  · intro Y hY U x hx
    obtain ⟨c, hx', hu, hc, _⟩ := framed_chart_within E ⟨⊤, isAffineOpen_top _⟩ U x hx trivial
    refine ⟨c.U.1, hx', hu, ?_⟩
    obtain ⟨b, hb⟩ := h c hc
    obtain ⟨a, ha⟩ := hb Y
    obtain ⟨s, hq, hπ⟩ := chart_rows c hc Y
    let Z := sheafToPresheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ⋙ (evaluation _ _).obj (op c.U.1)
    let f := (Z.mapHomologicalComplex upN).map (cechAug (ρ.app Y))
    have eq : a.hom ≫ f ≫ (b.app Y).hom = s := by
      apply HomologicalComplex.from_single_hom_ext
      apply limit.hom_ext
      exact fun n ↦ (ha n).trans (hπ n).symm
    exact (quasiIso_iff_of_arrow_mk_iso s f (Arrow.isoMk a (b.app Y).symm
      (by erw [← eq, Category.assoc, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]; rfl))).1 hq
  · intro q U x hx
    obtain ⟨c, hx', hu, hc, _⟩ := framed_chart_within E ⟨⊤, isAffineOpen_top _⟩ U x hx trivial
    obtain ⟨b, _⟩ := h c hc
    refine ⟨c.U.1, hx', hu, ?_⟩
    exact chart_column_transport c q F S e he (injectiveResolution S) _ b

end

/-- Paper: GB Remark 6.3.5, p. 42. For separated ambient Y, the completed
coefficient PD de Rham complex and the Čech–Alexander complex of the completed
diagonal coefficient sheaves are isomorphic in the derived category on X. The
alternating cofaces are taken after the ordinary precision limit in each degree. -/
theorem completed_diagonal_comparison [IsAffine H.S.scheme] {E : Embedding H} [IsSeparated E.g]
    (D : TensorTower E) (F : Crystal H) (L : LinearRealization D F) (C : DiagonalTower E F) :
    Nonempty ((toDerivedPlus (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))).obj (limit L.levels) ≅
      (toDerivedPlus _).obj ((AffineCris.cechAlexander _).obj C.diagram)) := by
  obtain ⟨e, he, hs⟩ := L.laws.coefficient
  obtain ⟨α⟩ := localmain D F L
  obtain ⟨β⟩ := derived_resolution (inverseImage H).rightAdjoint L.sheaf
  obtain ⟨γ⟩ := (diagonal_augmentations F C L.sheaf e he hs).compare
  exact ⟨α.symm ≪≫ β ≪≫ γ⟩

end DirectImage


section
open TopologicalSpace
local notation "JX" => Opens.grothendieckTopology H.X.carrier
attribute [local instance] towerEnough
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section
open Stacks.DerivedIndexing
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [EnoughInjectives A]
local notation "emb" => ComplexShape.embeddingUpNat

private def plusNat (V : Type*) [Category* V] [Abelian V] :
    CochainComplex V ℕ ⥤ CochainComplex.Plus V :=
  (CochainComplex.plus V).lift ((emb).extendFunctor V)
    (fun K ↦ ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE (K.extend emb) 0)⟩)

private def plusNatMap (P : A ⥤ B) [P.Additive] :
    P.mapHomologicalComplex upN ⋙ plusNat B ≅ plusNat A ⋙ P.mapCochainComplexPlus :=
  let i := mapExtendNatIso P emb
  NatIso.ofComponents (fun K ↦ (CochainComplex.plus B).ι.preimageIso (i.app K)) (fun f ↦
    (CochainComplex.plus B).ι.map_injective (by
      erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_preimage]
      exact i.hom.naturality f))

private def natUnit (P : A ⥤ B) [P.Additive] :
    P.mapHomologicalComplex upN ⋙ toDerivedPlus B ⟶ toDerivedPlus A ⋙ P.rightDerivedFunctorPlus :=
  Functor.whiskerRight (plusNatMap P).hom DerivedCategory.Plus.Q ≫
    Functor.whiskerLeft (plusNat A) P.rightDerivedFunctorPlusUnit

private theorem natUnit_acyclic (P : A ⥤ B) [P.Additive] (K : CochainComplex A ℕ)
    (h : ∀ i, P.rightAcyclic ((K.extend emb).X i)) :
    IsIso ((natUnit P).app K) := by
  have : IsIso (P.rightDerivedFunctorPlusUnit.app ((plusNat A).obj K)) :=
    derivedUnit_of_acyclic P _ h
  change IsIso (DerivedCategory.Plus.Q.map ((plusNatMap P).hom.app K) ≫
    P.rightDerivedFunctorPlusUnit.app ((plusNat A).obj K))
  infer_instance

private theorem natUnit_comm {P Q : A ⥤ B} [P.Additive] [Q.Additive]
    (r : P ⟶ Q) (I : CochainComplex A ℕ) :
    (natUnit P).app I ≫ r.rightDerivedFunctorPlus.app ((toDerivedPlus A).obj I) =
    (toDerivedPlus B).map ((NatTrans.mapHomologicalComplex r upN).app I) ≫ (natUnit Q).app I := by
  have h : ((plusNatMap P).app I).hom ≫ r.mapCochainComplexPlus.app ((plusNat A).obj I) =
      (plusNat B).map ((NatTrans.mapHomologicalComplex r upN).app I) ≫ ((plusNatMap Q).app I).hom := by
    apply (CochainComplex.plus B).ι.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    dsimp only [plusNatMap, Functor.preimageIso_hom]
    erw [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_preimage]
    exact (mapExtendIso_hom_natTrans r emb I).symm
  dsimp only [natUnit, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  erw [Category.assoc, r.rightDerivedFunctorPlus_fac_app, ← Category.assoc,
    ← DerivedCategory.Plus.Q.map_comp, h, DerivedCategory.Plus.Q.map_comp, Category.assoc]
  rfl

private theorem isIso_naturality {X Y : Type*} [Category* X] [Category* Y] {P Q : X ⥤ Y}
    (r : P ⟶ Q) {K I : X} (j : K ⟶ I) [IsIso (P.map j)] [IsIso (Q.map j)] [IsIso (r.app I)] :
    IsIso (r.app K) := by
  have h : IsIso (r.app K ≫ Q.map j) := by rw [← r.naturality]; infer_instance
  exact IsIso.of_isIso_comp_right (r.app K) (Q.map j)

/-- Derive a natural comparison by testing the two edges on individual
injective replacements. No choice of a functorial resolution is needed. -/
private theorem deriveComparison {P Q : A ⥤ B} [P.Additive] [Q.Additive]
    (r : P ⟶ Q) (K : C ⥤ CochainComplex A ℕ)
    (h : ∀ x, ∃ (I : CochainComplex A ℕ) (j : K.obj x ⟶ I),
      QuasiIso j ∧ (∀ i, Injective ((I.extend emb).X i)) ∧
      QuasiIso ((NatTrans.mapHomologicalComplex r upN).app I) ∧
      QuasiIso ((Q.mapHomologicalComplex upN).map j)) :
    Nonempty (K ⋙ toDerivedPlus A ⋙ P.rightDerivedFunctorPlus ≅
      K ⋙ Q.mapHomologicalComplex upN ⋙ toDerivedPlus B) := by
  let a := Functor.whiskerLeft (K ⋙ toDerivedPlus A) r.rightDerivedFunctorPlus
  let b := Functor.whiskerLeft K (natUnit Q)
  have hi (x : C) : IsIso (a.app x) ∧ IsIso (b.app x) := by
    obtain ⟨I, j, hj, hI, ha, hb⟩ := h x
    have := derived_map_iso j
    have := derived_map_iso ((Q.mapHomologicalComplex upN).map j)
    have := derived_map_iso ((NatTrans.mapHomologicalComplex r upN).app I)
    have := natUnit_acyclic P I (fun _ ↦ P.rightAcyclic_of_injective _)
    have := natUnit_acyclic Q I (fun _ ↦ Q.rightAcyclic_of_injective _)
    have : IsIso ((natUnit P).app I ≫ r.rightDerivedFunctorPlus.app ((toDerivedPlus A).obj I)) := by
      rw [natUnit_comm]
      infer_instance
    have := IsIso.of_isIso_comp_left ((natUnit P).app I)
      (r.rightDerivedFunctorPlus.app ((toDerivedPlus A).obj I))
    refine ⟨isIso_naturality r.rightDerivedFunctorPlus ((toDerivedPlus A).map j), ?_⟩
    have : IsIso ((Q.mapHomologicalComplex upN ⋙ toDerivedPlus B).map j) :=
      derived_map_iso ((Q.mapHomologicalComplex upN).map j)
    have : IsIso ((toDerivedPlus A ⋙ Q.rightDerivedFunctorPlus).map j) :=
      inferInstanceAs (IsIso (Q.rightDerivedFunctorPlus.map ((toDerivedPlus A).map j)))
    exact isIso_naturality (natUnit Q) j
  have : IsIso a := (NatTrans.isIso_iff_isIso_app a).2 fun x ↦ (hi x).1
  have : IsIso b := (NatTrans.isIso_iff_isIso_app b).2 fun x ↦ (hi x).2
  exact ⟨asIso a ≪≫ (asIso b).symm⟩

end

section
open Stacks.Sheaves.UniverseLift Stacks.DerivedIndexing
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] sheafCompose_preservesZero

private theorem bigSheafify (X : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u+1} :=
  Stacks.Topology.hasSheafify_opens.{u+1} X

attribute [local instance] bigSheafify

private theorem bigGrothendieck (X : TopCat.{u}) :
    IsGrothendieckAbelian.{u+1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u+1}) :=
  Stacks.Topology.isGrothendieckAbelian_sheafOpens.{u+1} X

attribute [local instance] bigGrothendieck

private theorem bigInjectives (X : TopCat.{u}) :
    EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u+1}) := by
  infer_instance

attribute [local instance] bigInjectives

private def derivedNatIso {V W : Type*} [Category* V] [Category* W]
    [Abelian V] [Abelian W] [EnoughInjectives V] {P Q : V ⥤ W} [P.Additive] [Q.Additive]
    (e : P ≅ Q) : P.rightDerivedFunctorPlus ≅ Q.rightDerivedFunctorPlus :=
  { hom := e.hom.rightDerivedFunctorPlus
    inv := e.inv.rightDerivedFunctorPlus
    hom_inv_id := by
      rw [← NatTrans.rightDerivedFunctorPlus_comp, e.hom_inv_id, NatTrans.rightDerivedFunctorPlus_id]
    inv_hom_id := by
      rw [← NatTrans.rightDerivedFunctorPlus_comp, e.inv_hom_id, NatTrans.rightDerivedFunctorPlus_id] }

private theorem lift_limits (X : TopCat.{u}) (J : Type*) [Category* J]
    [HasLimitsOfShape J AddCommGrpCat.{u}] [HasLimitsOfShape J AddCommGrpCat.{u+1}] :
    PreservesLimitsOfShape J (sheafCompose (Opens.grothendieckTopology X)
      AddCommGrpCat.uliftFunctor.{u+1,u}) := by
  let G := Opens.grothendieckTopology X
  let L := AddCommGrpCat.uliftFunctor.{u+1,u}
  have : PreservesLimitsOfShape J (sheafCompose G L ⋙ sheafToPresheaf G AddCommGrpCat.{u+1}) :=
    inferInstanceAs (PreservesLimitsOfShape J (sheafToPresheaf G AddCommGrpCat.{u} ⋙
      (Functor.whiskeringRight _ _ _).obj L))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf G _)

/-- The lift of the ordinary inverse limit computes the same Zariski
hypercohomology in the universe of crystalline sections. -/
private theorem lift_sections (H : Situation.{u}) :
    let Z := sheafToPresheaf (Opens.grothendieckTopology H.X.carrier) AddCommGrpCat.{u+1} ⋙
      (evaluation _ _).obj (op ⊤)
    Nonempty (liftAbelianComplex H ⋙ toDerivedPlus _ ⋙ Z.rightDerivedFunctorPlus ≅
      zariskiSections H.X) := by
  intro Z
  let J := Opens.grothendieckTopology H.X.carrier
  let L := sheafCompose J AddCommGrpCat.uliftFunctor.{u+1,u}
  have : J.WEqualsLocallyBijective AddCommGrpCat.{u+1} :=
    Stacks.SheafOfModules.coefficientLocallyBijective.{u,u,u+1} J
  have : HasSeparator (Sheaf J AddCommGrpCat.{u}) := by infer_instance
  have : L.PreservesInjectiveObjects :=
    preservesInjectiveObjects_uliftSheafFunctor_of_hasSeparator.{u+1,u+1,u} J
  have : PreservesFiniteLimits L := ⟨fun J _ _ ↦ lift_limits H.X.carrier J⟩
  have : PreservesFiniteColimits L :=
    have : PreservesColimitsOfSize.{u,u} L :=
      sheafCompose_uliftFunctor_preservesColimits.{u,u,u,u+1} (J := J)
    PreservesColimitsOfSize.preservesFiniteColimits L
  have : IsIso (natUnit L) := (NatTrans.isIso_iff_isIso_app _).2 fun K ↦
    natUnit_acyclic L K (fun _ ↦ Stacks.Cohomology.ModuleComparison.rightAcyclic_of_exact L _)
  have := sections_injective H.X
  let e : L ⋙ Z ≅ sectionsOn H.X ⊤ ⋙ AddCommGrpCat.uliftFunctor.{u+1,u} := Iso.refl _
  exact ⟨Functor.isoWhiskerRight (asIso (natUnit L)) Z.rightDerivedFunctorPlus ≪≫
    Functor.isoWhiskerLeft (toDerivedPlus _) ((rightDerivedPlusCompIso L Z).symm ≪≫
      derivedNatIso e ≪≫ rightDerivedPlusCompIso (sectionsOn H.X ⊤) _)⟩

attribute [local instance] levelFinite

private def liftedStages {E : Embedding H} (D : TensorTower E) :=
  D.diagram ⋙ (Functor.whiskeringRight ℕᵒᵖ _ _).obj (liftAbelianComplex H)

private def idRead {E : Embedding H} (D : TensorTower E) (F : Crystal H) :
    (liftedStages D).obj F ⋙ (sheafCompose JX (𝟭 AddCommGrpCat.{u+1})).mapHomologicalComplex upN ≅
      D.diagram.obj F ⋙ liftAbelianComplex H := Iso.refl _

private theorem idRead_map {E : Embedding H} (D : TensorTower E) {F G : Crystal H} (v : F ⟶ G)
    (a : EmbeddedChart E) (n k : ℕ) (m) (z) :
    ((((liftedStages D).map v).app (op n)).f k).hom.app (op a.U.1)
      (towerRead (D := D) (F := F) (idRead D F) a n k (localForm F a n k m z)) =
    towerRead (D := D) (F := G) (idRead D G) a n k
      (localForm G a n k (((coefficients H).map v).app (op (a.level n)) m) z) := by
  let q := ((HomologicalComplex.eval _ upN k).mapIso (D.chartIso G a n)).addCommGroupIsoToAddEquiv
  exact congrArg ULift.up (q.eq_symm_apply.mpr (D.laws.map_form v a n k m z))

/-- The identification before passage to the precision limit is functorial
in the crystal. The tensor generators determine the naturality square. -/
private theorem abelianTower {E : Embedding H} (D : TensorTower E)
    (K : Crystal H ⥤ CochainComplex (Sheaf (zariski H) AddCommGrpCat.{u+1}) ℕ)
    (hK : ReadsNaturally K)
    (P : Sheaf (zariski H) AddCommGrpCat.{u+1} ⥤ ℕᵒᵖ ⥤ Sheaf JX AddCommGrpCat.{u+1})
    [P.Additive]
    (b : ∀ a : EmbeddedChart E, P ⋙ (Functor.whiskeringRight _ _ _).obj
      (sheafToPresheaf JX AddCommGrpCat.{u+1} ⋙ (evaluation _ _).obj (op a.U.1)) ≅
      sheafToPresheaf (zariski H) AddCommGrpCat.{u+1} ⋙ (Functor.whiskeringLeft _ _ _).obj (Envelope.tower a))
    (hb : ∀ (Y : Sheaf (zariski H) AddCommGrpCat.{u+1}) (a d : EmbeddedChart E)
        (hv : a.V.1 ≤ d.V.1) (hu : a.U.1 ≤ d.U.1) (n : ℕ),
        ((P.obj Y).obj (op n)).obj.map (homOfLE hu).op ≫ ((b a).hom.app Y).app (op n) =
          ((b d).hom.app Y).app (op n) ≫ Y.obj.map
            (envelope_restriction a d hv hu (le_refl n)).choose.op) :
    Nonempty (liftedStages D ⋙ towerDegrees _ ≅ K ⋙ P.mapHomologicalComplex upN) := by
  obtain ⟨e, he⟩ := hK
  let w (F : Crystal H) := towerRead (D := D) (F := F) (idRead D F)
  let v (F : Crystal H) (a : EmbeddedChart E) (n k : ℕ) :
      ((((liftedStages D).obj F).obj (op n)).X k).obj.obj (op a.U.1) ≅
        ((K.obj F).X k).obj.obj (op (a.level n)) :=
    ((w F a n k).symm.trans ((e F).read (a.level n) k)).toAddCommGrpIso
  choose i hi using fun F ↦ towerComparison (D := D) (F := F) (idRead D F) P (e F) b hb
    (v F) (fun a n k x ↦ congrArg ((e F).read (a.level n) k) ((w F a n k).symm_apply_apply x))
  refine ⟨NatIso.ofComponents i ?_⟩
  intro F G f
  apply HomologicalComplex.hom_ext
  intro k
  apply NatTrans.ext
  funext n
  apply Envelope.ext E
  intro a
  apply (cancel_mono (((b a).hom.app ((K.obj G).X k)).app n)).mp
  have h := NatTrans.congr_app ((b a).hom.naturality ((K.map f).f k)) n
  simp only [NatTrans.comp_app] at h
  change (((((liftedStages D).map f).app n).f k).hom.app _ ≫
      (((i G).hom.f k).app n).hom.app _) ≫ _ =
    ((((i F).hom.f k).app n).hom.app _ ≫ ((P.map ((K.map f).f k)).app n).hom.app _) ≫ _
  erw [Category.assoc, Category.assoc, h, ← Category.assoc ((((i F).hom.f k).app n).hom.app (op a.U.1))]
  apply towerRead_ext (D := D) (F := F) (idRead D F) a n.unop k
  intro m z
  exact (congrArg (fun x ↦ ((((i G).hom.f k).app n).hom.app (op a.U.1) ≫
    ((b a).hom.app ((K.obj G).X k)).app n) x) (idRead_map D f a n.unop k m z)).trans
      ((hi G a n.unop k _).trans ((he f (a.level n.unop) k m z).symm.trans
        (congrArg (((K.map f).f k).hom.app (op (a.level n.unop))) (hi F a n.unop k _).symm)))

private theorem abelianCompleted {E : Embedding H} (D : TensorTower E)
    (K : Crystal H ⥤ CochainComplex (Sheaf (zariski H) AddCommGrpCat.{u+1}) ℕ)
    (P : Sheaf (zariski H) AddCommGrpCat.{u+1} ⥤ ℕᵒᵖ ⥤ Sheaf JX AddCommGrpCat.{u+1})
    [P.Additive] (t : liftedStages D ⋙ towerDegrees _ ≅ K ⋙ P.mapHomologicalComplex upN) :
    Nonempty (completedDeRham D ⋙ liftAbelianComplex H ≅ K ⋙ (P ⋙ lim).mapHomologicalComplex upN) := by
  have := lift_limits H.X.carrier ℕᵒᵖ
  have : PreservesLimitsOfShape ℕᵒᵖ (liftAbelianComplex H) := by
    unfold liftAbelianComplex
    infer_instance
  exact ⟨Functor.isoWhiskerLeft D.diagram (preservesLimitNatIso (J := ℕᵒᵖ) (liftAbelianComplex H)) ≪≫
    Functor.isoWhiskerLeft (liftedStages D) (towerLimitIso _) ≪≫
    Functor.isoWhiskerRight t (lim.mapHomologicalComplex upN)⟩

section
variable [(closedOpen H).IsCocontinuous (zariski H) (Opens.grothendieckTopology H.X.carrier)]
  [∀ Y : (Object H)ᵒᵖ ⥤ AddCommGrpCat.{u+1}, (closedOpen H).op.HasPointwiseRightKanExtension Y]

private def ranSections :
    let A := AddCommGrpCat.{u+1}
    (closedOpen H).sheafPushforwardCocontinuous A (zariski H) JX ⋙
      (sheafToPresheaf JX A ⋙ (evaluation _ _).obj (op ⊤)) ≅
      sheafToPresheaf (zariski H) A ⋙ lim := by
  let A := AddCommGrpCat.{u+1}
  let G := closedOpen H
  let h := sheafifiedRestrictionAdjunction (A := A) G (zariski H) JX
  let h₀ := sheafificationAdjunction JX A
  let h₁ := sheafificationAdjunction (zariski H) A
  let e := ((h₀.comp h).ofNatIsoRight
    (G.sheafPushforwardCocontinuousCompSheafToPresheafIso A (zariski H) JX)).leftAdjointUniq
    ((G.op.ranAdjunction A).comp h₁)
  let ec : constantSheaf JX A ⋙ (sheafToPresheaf JX A ⋙
      (Functor.whiskeringLeft _ _ _).obj G.op ⋙ presheafToSheaf (zariski H) A) ≅
      constantSheaf (zariski H) A :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.constCompWhiskeringLeftIso (Object H)ᵒᵖ (C := A) G.op) _
  let globalZar := constantSheafAdj JX A (isTerminalTop (α := H.X.Opens))
  let globalCris := (constLimAdj (J := (Object H)ᵒᵖ) (C := A)).comp h₁
  exact ((globalZar.comp h).ofNatIsoLeft ec).rightAdjointUniq globalCris

end

private theorem abelianRestriction {E : Embedding H} (D : TensorTower E)
    (K : Crystal H ⥤ CochainComplex (Sheaf (zariski H) AddCommGrpCat.{u+1}) ℕ)
    (hK : ReadsNaturally K) :
    Nonempty (K ⋙ toDerivedPlus _ ⋙ (sheafToPresheaf (zariski H) _ ⋙ lim).rightDerivedFunctorPlus ≅
      completedDeRham D ⋙ zariskiSections H.X) := by
  let W := AddCommGrpCat.{u+1}
  let G := closedOpen H
  have : G.IsCocontinuous (zariski H) JX := closedOpen_cocontinuous H
  have : ∀ Y : (Object H)ᵒᵖ ⥤ W, G.op.HasPointwiseRightKanExtension Y := fun _ _ ↦ inferInstance
  let R := G.sheafPushforwardCocontinuous W (zariski H) JX
  let Z := sheafToPresheaf JX W ⋙ (evaluation _ _).obj (op ⊤)
  let adj := sheafifiedRestrictionAdjunction (A := W) G (zariski H) JX
  have : R.IsRightAdjoint := adj.isRightAdjoint
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  let q (Y : Sheaf (zariski H) W) (X : Object H) := (G.op.ranCounit.app Y.obj).app (op X)
  obtain ⟨P, hP, ρ, b, hr, hb⟩ := Envelope.evaluate W E R q
    (fun Y _ _ f ↦ (G.op.ranCounit.app Y.obj).naturality f.op)
    (fun v X ↦ NatTrans.congr_app (G.op.ranCounit.naturality v.hom) (op X))
  obtain ⟨w⟩ := abelianTower D K hK P b hb
  obtain ⟨s⟩ := abelianCompleted D K P w
  obtain ⟨l⟩ := lift_sections H
  let α := derivedNatIso (ranSections (H := H)).symm ≪≫ rightDerivedPlusCompIso R Z
  suffices h : Nonempty (K ⋙ toDerivedPlus _ ⋙ R.rightDerivedFunctorPlus ≅
      K ⋙ (P ⋙ lim).mapHomologicalComplex upN ⋙ toDerivedPlus _) by
    obtain ⟨d⟩ := h
    exact ⟨Functor.isoWhiskerLeft (K ⋙ toDerivedPlus _) α ≪≫
      Functor.isoWhiskerRight (d ≪≫ Functor.isoWhiskerRight s.symm (toDerivedPlus _))
        Z.rightDerivedFunctorPlus ≪≫ Functor.isoWhiskerLeft (completedDeRham D) l⟩
  apply deriveComparison (envelopeCone ρ) K
  intro F
  obtain ⟨I, j, hj, hI⟩ := resolveForms (K.obj F)
  refine ⟨I, j, hj, hI, ?_, ?_⟩
  · apply localQuasiIso
    intro U x hx
    obtain ⟨V, hv, hy, _⟩ := exists_isAffineOpen_mem_and_subset
      (show H.f x ∈ (⊤ : H.S.scheme.Opens) from trivial)
    obtain ⟨a, ha, hu, _, hf⟩ := framed_chart_within E ⟨V, hv⟩ U x hx hy
    exact ⟨_, ha, hu, (envelope_edges _ .groups F (hK.choose F) j hj hI ρ a hf (b a)
      (fun Y n ↦ hr Y n a)).1⟩
  · apply localQuasiIso
    intro U x hx
    obtain ⟨V, hv, hy, _⟩ := exists_isAffineOpen_mem_and_subset
      (show H.f x ∈ (⊤ : H.S.scheme.Opens) from trivial)
    obtain ⟨a, ha, hu, _, hf⟩ := framed_chart_within E ⟨V, hv⟩ U x hx hy
    exact ⟨_, ha, hu, (envelope_edges _ .groups F (hK.choose F) j hj hI ρ a hf (b a)
      (fun Y n ↦ hr Y n a)).2⟩

end

/-- Paper: GB (6.2.7), p. 35, and §6.3, pp. 37–41. Restriction of the
crystalline de Rham complex to the completed envelope gives an isomorphism
after taking the *derived* limit of its restrictions, naturally in crystals. -/
private theorem global_forms_restriction {E : Embedding H} (D : TensorTower E)
    (K : Crystal H ⥤ CochainComplex (Sheaf (zariski H) AddCommGrpCat.{u+1}) ℕ)
    (hK : ReadsNaturally K) :
    Nonempty (K ⋙ toDerivedPlus _ ⋙ (sheafToPresheaf (zariski H) _ ⋙ lim).rightDerivedFunctorPlus ≅
      D.diagram ⋙ extendTower _ ⋙ DerivedCategory.Plus.Q ⋙ lim.rightDerivedFunctorPlus ⋙
        (sectionsOn H.X ⊤).rightDerivedFunctorPlus ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}.rightDerivedFunctorPlus) := by
  obtain ⟨e⟩ := abelianRestriction D K hK
  obtain ⟨i⟩ := completion_iso D
  exact ⟨e ≪≫ Functor.isoWhiskerRight i.symm
    ((sectionsOn H.X ⊤).rightDerivedFunctorPlus ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}.rightDerivedFunctorPlus)⟩

/-- Paper: GB Theorem 6.2.1, p. 32. Naturally in quasi-coherent crystals,
crystalline derived sections identify with Zariski derived sections of the
ordinary inverse limit of the finite-level coefficient PD de Rham complexes.
Forward proof: Masullo.GeneralBases.Sec6 (GB §6.3, pp. 37–41). -/
theorem hartshornethm (E : Embedding H) (D : TensorTower E) :
    Nonempty (crystallineSections H ≅ completedDeRham D ⋙ zariskiSections H.X) := by
  obtain ⟨K, p, hK, hp⟩ := global_forms_projection E
  let V := Sheaf (zariski H) AddCommGrpCat.{u+1}
  let G := (sheafToPresheaf (zariski H) AddCommGrpCat.{u+1} ⋙ lim).rightDerivedFunctorPlus
  let π := Functor.whiskerRight p (toDerivedPlus V ⋙ G)
  have : IsIso π := (NatTrans.isIso_iff_isIso_app π).2 fun F ↦ (hp F).invert
  let e := Functor.isoWhiskerLeft (abelianCoefficients H) (Functor.isoWhiskerRight (singlePlusIso V 0) G)
  obtain ⟨a⟩ := global_forms_restriction D K hK
  obtain ⟨b⟩ := completion_iso D
  exact ⟨e.symm ≪≫ (asIso π).symm ≪≫ a ≪≫ Functor.isoWhiskerRight b
    ((sectionsOn H.X ⊤).rightDerivedFunctorPlus ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}.rightDerivedFunctorPlus)⟩

end

/-- Paper: GB Corollary 6.2.4, p. 32. On smooth X, crystalline sections
with the associated crystal identify with the hypercohomology of the ordinary
relative de Rham complex with differential induced by the given connection. -/
theorem globalaffbase [Smooth H.f] (M : H.X.Modules) (hM : M.IsQuasicoherent)
    (conn : ZariskiConnection M) (hqn : QuasiNilpotent M conn)
    (hi : Integrable conn)
    (F : Crystal H) (e : Association F M conn) :
    ∀ K : TwistedDeRham conn, Nonempty ((crystallineSections H).obj F ≅ (zariskiSections H.X).obj K.complex) := by
  intro K
  obtain ⟨D⟩ := tensorTower_exists (selfEmbedding H)
  obtain ⟨α⟩ := hartshornethm _ D
  obtain ⟨t, _⟩ := atZero_iso e D K
  exact ⟨α.app F ≪≫ (zariskiSections H.X).mapIso
    (stableLimit (D.diagram.obj F) (D.self_reduction F) ≪≫ t)⟩

private theorem map_scalar_comparison [Smooth H.f] {M : H.X.Modules} {conn : ZariskiConnection M}
    {F : Crystal H} (e : Association F M conn) (K : TwistedDeRham conn) :
    ∃ u : (crystallineSections H).obj F ≅ (zariskiSections H.X).obj K.complex,
    ∀ r : Γ(H.S.scheme, ⊤), ∃ (v : F ⟶ F) (w : K.complex ⟶ K.complex),
      (∀ (T : Object H) (m : ((coefficients H).obj F).obj (op T)),
        ((coefficients H).map v).app (op T) m = baseScalar T r • m) ∧
      ActsOnForms K r w ∧ (crystallineSections H).map v ≫ u.hom =
        u.hom ≫ (zariskiSections H.X).map w := by
  obtain ⟨D⟩ := tensorTower_exists (selfEmbedding H)
  obtain ⟨α⟩ := hartshornethm _ D
  obtain ⟨t, ht⟩ := atZero_iso e D K
  let s := stableLimit (D.diagram.obj F) (D.self_reduction F)
  let A := zariskiSections H.X
  refine ⟨α.app F ≪≫ A.mapIso (s ≪≫ t), fun r ↦ ?_⟩
  obtain ⟨v, hv⟩ := scalarEnd F r
  let w := t.inv ≫ (D.diagram.map v).app (op 0) ≫ t.hom
  refine ⟨v, w, hv, atZero_scalar e D K t ht r v hv, ?_⟩
  have hs : (completedDeRham D).map v ≫ (s ≪≫ t).hom = (s ≪≫ t).hom ≫ w := by
    dsimp only [Iso.trans_hom, w, s]
    rw [stableLimit_hom, Category.assoc (limit.π _ _) t.hom, t.hom_inv_id_assoc]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ t.hom) (limMap_π (D.diagram.map v) (op 0))).trans (Category.assoc _ _ _))
  change _ ≫ (α.hom.app F ≫ A.map (s ≪≫ t).hom) = (α.hom.app F ≫ A.map (s ≪≫ t).hom) ≫ A.map w
  rw [← Category.assoc, α.hom.naturality, Category.assoc, Category.assoc]
  exact congrArg (α.hom.app F ≫ ·) ((A.map_comp _ _).symm.trans
    ((congrArg A.map hs).trans (A.map_comp _ _)))

/-- Paper: GB Corollary 6.2.4, p. 32. Over an affine noetherian base,
smooth proper crystalline cohomology with coherent coefficients is finite
over the base ring. Its scalar action is induced by multiplication on the
coefficient sheaf. Coherence is expressed by finite modules on affine opens
of this locally noetherian scheme. -/
theorem globalaffbase_finite [Smooth H.f] [IsProper H.f] [IsAffine H.S.scheme]
    [IsNoetherianRing Γ(H.S.scheme, ⊤)] (M : H.X.Modules) (hM : M.IsQuasicoherent)
    (hc : ∀ U : H.X.affineOpens, Module.Finite Γ(H.X, U.1) (M.val.obj (op U.1)))
    (conn : ZariskiConnection M) (hqn : QuasiNilpotent M conn)
    (hi : Integrable conn)
    (F : Crystal H) (e : Association F M conn) (i : ℤ) :
    let G := crystallineSections H ⋙ DerivedCategory.Plus.homologyFunctor _ i
    ∃ act : Module Γ(H.S.scheme, ⊤) (G.obj F),
      (∀ a : Γ(H.S.scheme, ⊤), ∃ v : F ⟶ F,
        (∀ (T : Object H) (m : ((coefficients H).obj F).obj (op T)),
          ((coefficients H).map v).app (op T) m =
            (show (rings H).obj (op T) from algebraMap T.chart.A T.D.B
              (H.S.scheme.presheaf.map (homOfLE le_top).op a)) • m) ∧
        ∀ m : G.obj F, G.map v m = a • m) ∧ Module.Finite Γ(H.S.scheme, ⊤) (G.obj F) := by
  intro G
  obtain ⟨K⟩ := twistedDeRham_exists M hM conn hi
  obtain ⟨u, hu⟩ := map_scalar_comparison e K
  let I := DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u+1} i
  let Z := zariskiSections H.X ⋙ I
  obtain ⟨act, ha, hf⟩ := proper_forms_finite M hM hc conn hi K i
  let : Module Γ(H.S.scheme, ⊤) (Z.obj K.complex) := act
  let q : G.obj F ≃+ Z.obj K.complex := (I.mapIso u).addCommGroupIsoToAddEquiv
  let : Module Γ(H.S.scheme, ⊤) (G.obj F) := q.module _
  have : Module.Finite Γ(H.S.scheme, ⊤) (Z.obj K.complex) := hf
  refine ⟨q.module _, fun a ↦ ?_, Module.Finite.equiv (q.linearEquiv Γ(H.S.scheme, ⊤)).symm⟩
  obtain ⟨v, w, hv, hw, h⟩ := hu a
  refine ⟨v, hv, fun m ↦ ?_⟩
  apply q.injective
  have he : G.map v ≫ (I.mapIso u).hom = (I.mapIso u).hom ≫ Z.map w :=
    (I.map_comp _ _).symm.trans ((congrArg I.map h).trans (I.map_comp _ _))
  exact (ConcreteCategory.congr_hom he m).trans ((ha a w hw (q m)).trans
    ((q.linearEquiv Γ(H.S.scheme, ⊤)).map_smul a m).symm)

/-- Paper: GB Corollary 6.2.4, p. 32. In the same smooth proper coherent
case cohomology vanishes above twice any uniform bound on the fibre dimensions. -/
theorem globalaffbase_vanishing [Smooth H.f] [IsProper H.f] [IsAffine H.S.scheme]
    [IsNoetherianRing Γ(H.S.scheme, ⊤)] (M : H.X.Modules) (hM : M.IsQuasicoherent)
    (hc : ∀ U : H.X.affineOpens, Module.Finite Γ(H.X, U.1) (M.val.obj (op U.1)))
    (conn : ZariskiConnection M) (hqn : QuasiNilpotent M conn)
    (hi : Integrable conn)
    (F : Crystal H) (e : Association F M conn) (d : ℕ)
    (hd : ∀ s : H.S.scheme, topologicalKrullDim (H.f.fiber s) ≤ d)
    (i : ℕ) (h : 2 * d < i) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ (i : ℤ)).obj
      ((crystallineSections H).obj F)) := by
  obtain ⟨K⟩ := twistedDeRham_exists M hM conn hi
  obtain ⟨u⟩ := globalaffbase M hM conn hqn hi F e K
  exact (proper_forms_vanishing M hM hc conn hi K d hd i h).of_iso
    ((DerivedCategory.Plus.homologyFunctor _ (i : ℤ)).mapIso u)

/-- Paper: GB Remark 6.3.6, p. 43. On a smooth lift, the factorial PD ideals
of the principal ideal generated by the uniformizer p lie between pⁿ and n!p.
The inclusions hold in each section ring carrying these principal divided
powers and imply cofinality with the powers of p. -/
theorem uniformizer_filtrations {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime)
    (δ : DividedPowers (Ideal.span ({(p : R)} : Set R))) :
    let I := Ideal.span ({(p : R)} : Set R)
    (∀ n : ℕ+, I ^ (n : ℕ) ≤ (pdSystem δ).level n ∧
      (pdSystem δ).level n ≤ (((n : ℕ).factorial : R) • I)) ∧
    ∀ k : ℕ, ∃ n : ℕ+, (pdSystem δ).level n ≤ I ^ k := by
  let I := Ideal.span ({(p : R)} : Set R)
  have hlevel (n : ℕ) : (pdSystem δ).level n = (n.factorial : R) • δ.pdFiltration n := rfl
  have h (n : ℕ+) : I ^ (n : ℕ) ≤ (pdSystem δ).level n ∧
      (pdSystem δ).level n ≤ (((n : ℕ).factorial : R) • I) := by
    refine ⟨?_, ?_⟩
    · have hpI : (p : R) ∈ I := Ideal.subset_span (Set.mem_singleton _)
      rw [show I ^ (n : ℕ) = Ideal.span ({(p : R) ^ (n : ℕ)} : Set R) from
        Ideal.span_singleton_pow _ _, Ideal.span_singleton_le_iff_mem, hlevel,
        ← δ.factorial_mul_dpow_eq_pow hpI]
      exact Submodule.smul_mem_pointwise_smul _ _ _
        (δ.dpow_mem_pdFiltration_of_le le_rfl hpI)
    · rw [hlevel]
      exact smul_mono_right _ (δ.pdFiltration_le_self n.ne_zero)
  refine ⟨h, fun k ↦ ?_⟩
  let n : ℕ+ := ⟨p * (k + 1), Nat.mul_pos hp.pos (Nat.succ_pos k)⟩
  have hd : p ^ k ∣ (n : ℕ).factorial :=
    Nat.pow_dvd_factorial_of_mul_le hp.pos (Nat.mul_le_mul_left p (Nat.le_succ k))
  have hs : Ideal.span ({((n : ℕ).factorial : R)} : Set R) ≤ I ^ k := by
    rw [show I ^ k = Ideal.span ({(p : R) ^ k} : Set R) from Ideal.span_singleton_pow _ _,
      Ideal.span_singleton_le_span_singleton]
    simpa only [map_pow, Nat.coe_castRingHom] using map_dvd (Nat.castRingHom R) hd
  refine ⟨n, (h n).2.trans ?_⟩
  rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, ← Ideal.mul_top (I ^ k)]
  exact mul_le_mul' hs le_top

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

/-- Paper: GB Remark 6.3.6, p. 43. The complete DVR has mixed characteristic
with the rational prime p as uniformizer. Its PD ideal and the ideal of the
whole special fibre in the smooth proper lift are both generated by p. -/
structure SmoothProperLift (H : Situation.{u}) extends Embedding H where
  p : ℕ
  prime : p.Prime
  affine : IsAffine H.S.scheme
  [domain : IsDomain Γ(H.S.scheme, ⊤)]
  [charZero : CharZero Γ(H.S.scheme, ⊤)]
  [dvr : IsDiscreteValuationRing Γ(H.S.scheme, ⊤)]
  uniformizer : IsLocalRing.maximalIdeal Γ(H.S.scheme, ⊤) =
    Ideal.span ({(p : Γ(H.S.scheme, ⊤))} : Set _)
  complete : IsAdicComplete (IsLocalRing.maximalIdeal Γ(H.S.scheme, ⊤)) Γ(H.S.scheme, ⊤)
  baseIdeal (V : H.S.scheme.affineOpens) : sectionIdeal H.S.scheme.sheaf H.S.ideal (op V.1) =
    Ideal.span ({(p : Γ(H.S.scheme, V.1))} : Set _)
  proper : IsProper g
  specialFibre (V : Y.affineOpens) : j.ker.ideal V = Ideal.span ({(p : Γ(Y, V.1))} : Set _)

section

variable {V : Type*} [Category* V] [HasLimitsOfShape ℕᵒᵖ V] {X : V}
  {A B : ℕᵒᵖ ⥤ V}

private theorem reduction_naturality (a : (Functor.const ℕᵒᵖ).obj X ⟶ A)
    {i j : ℕᵒᵖ} (f : i ⟶ j) : a.app i ≫ A.map f = a.app j :=
  (a.naturality f).symm.trans (Category.id_comp _)

/-- A map out of a finite quotient defines a map out of the limit. It is independent
of the chosen precision when its composite with the reduction is fixed. -/
private theorem fromQuotient_eq (a : (Functor.const ℕᵒᵖ).obj X ⟶ A)
    (ha : ∀ n, Epi (a.app n)) {Y : V} (i j : ℕᵒᵖ)
    (f : A.obj i ⟶ Y) (g : A.obj j ⟶ Y) (h : a.app i ≫ f = a.app j ≫ g) :
    limit.π A i ≫ f = limit.π A j ≫ g := by
  let k := op (max i.unop j.unop)
  let u : k ⟶ i := (homOfLE (le_max_left _ _)).op
  let v : k ⟶ j := (homOfLE (le_max_right _ _)).op
  have e : A.map u ≫ f = A.map v ≫ g := by
    apply (cancel_epi (a.app k)).mp
    rw [← Category.assoc, ← Category.assoc, reduction_naturality, reduction_naturality, h]
  rw [← limit.w A u, ← limit.w A v, Category.assoc, Category.assoc, e]

private theorem cofinalProjection (a : (Functor.const ℕᵒᵖ).obj X ⟶ A)
    (b : (Functor.const ℕᵒᵖ).obj X ⟶ B) (ha : ∀ n, Epi (a.app n))
    (hab : ∀ j, ∃ i, ∃ f : A.obj i ⟶ B.obj j, a.app i ≫ f = b.app j) :
    ∃ t : limit A ⟶ limit B, ∀ j i (f : A.obj i ⟶ B.obj j),
      a.app i ≫ f = b.app j → t ≫ limit.π B j = limit.π A i ≫ f := by
  choose i f hf using hab
  let c : Cone B := {
    pt := limit A
    π := {
      app := fun j ↦ limit.π A (i j) ≫ f j
      naturality := fun {j k} g ↦ by
        refine (Category.id_comp (limit.π A (i k) ≫ f k)).trans ?_
        rw [Category.assoc]
        apply fromQuotient_eq a ha
        rw [← Category.assoc, hf, hf, reduction_naturality] } }
  refine ⟨limit.lift B c, fun j k g hg ↦ (limit.lift_π c j).trans ?_⟩
  exact fromQuotient_eq a ha (i j) k (f j) g ((hf j).trans hg.symm)

private theorem cofinalLimitIso (a : (Functor.const ℕᵒᵖ).obj X ⟶ A)
    (b : (Functor.const ℕᵒᵖ).obj X ⟶ B) (ha : ∀ n, Epi (a.app n)) (hb : ∀ n, Epi (b.app n))
    (hab : ∀ j, ∃ i, ∃ f : A.obj i ⟶ B.obj j, a.app i ≫ f = b.app j)
    (hba : ∀ i, ∃ j, ∃ g : B.obj j ⟶ A.obj i, b.app j ≫ g = a.app i) :
    Nonempty (limit A ≅ limit B) := by
  obtain ⟨u, hu⟩ := cofinalProjection a b ha hab
  obtain ⟨v, hv⟩ := cofinalProjection b a hb hba
  refine ⟨⟨u, v, ?_, ?_⟩⟩
  · apply limit.hom_ext
    intro i
    obtain ⟨j, g, hg⟩ := hba i
    obtain ⟨k, f, hf⟩ := hab j
    rw [Category.assoc, hv i j g hg, ← Category.assoc, hu j k f hf, Category.assoc, Category.id_comp]
    exact (fromQuotient_eq a ha k i (f ≫ g) (𝟙 _) (by
      rw [← Category.assoc, hf, hg, Category.comp_id])).trans (Category.comp_id _)
  · apply limit.hom_ext
    intro j
    obtain ⟨i, f, hf⟩ := hab j
    obtain ⟨k, g, hg⟩ := hba i
    rw [Category.assoc, hu j i f hf, ← Category.assoc, hv i k g hg, Category.assoc, Category.id_comp]
    exact (fromQuotient_eq b hb k j (g ≫ f) (𝟙 _) (by
      rw [← Category.assoc, hg, hf, Category.comp_id])).trans (Category.comp_id _)

end

section

private theorem adicLimitIso {C : Type*} [Category* C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℕ)] {K : CochainComplex C ℕ} {p : ℕ}
    (hp : 0 < p) (P : AdicFormTower p K) (T : ℕᵒᵖ ⥤ CochainComplex C ℕ)
    (a : (Functor.const _).obj K ⟶ T) (ha : ∀ r, Epi (a.app r))
    (hlo : ∀ r : ℕ, (p^(r+1) • 𝟙 K) ≫ a.app (op r) = 0)
    (hhi : ∀ r : ℕ, kernel.ι (a.app (op r)) ≫ cokernel.π ((r+1).factorial • 𝟙 K) = 0) :
    Nonempty (limit T ≅ limit P.levels) := by
  have epi (i : ℕᵒᵖ) : Epi (P.reduce.app i) := by
    obtain ⟨e, he⟩ := P.quotient i.unop
    rw [← he]
    infer_instance
  apply cofinalLimitIso a P.reduce ha epi
  · intro j
    let r := p * (j.unop+1)
    have hd : p^(j.unop+1) ∣ (r+1).factorial :=
      Nat.pow_dvd_factorial_of_mul_le hp (Nat.le_succ _)
    have hz : ((r+1).factorial • 𝟙 K) ≫ P.reduce.app j = 0 := by
      obtain ⟨e, he⟩ := P.quotient j.unop
      obtain ⟨k, hk⟩ := hd
      rw [← he, hk, mul_comm, mul_smul, Preadditive.nsmul_comp, ← Category.assoc,
        cokernel.condition, zero_comp, nsmul_zero]
    have h : kernel.ι (a.app (op r)) ≫ P.reduce.app j = 0 := by
      rw [← cokernel.π_desc _ _ hz, ← Category.assoc, hhi, zero_comp]
    exact ⟨op r, Abelian.epiDesc _ _ h, Abelian.comp_epiDesc _ _ h⟩
  · intro i
    obtain ⟨e, he⟩ := P.quotient i.unop
    refine ⟨i, e.inv ≫ cokernel.desc _ _ (hlo i.unop), ?_⟩
    rw [← he, Category.assoc, e.hom_inv_id_assoc, cokernel.π_desc]

section
open TopologicalSpace
variable {Y : Scheme.{u}}
private theorem liftBasis (Y : Scheme.{u}) :
    Opens.IsBasis (Set.range (fun U : Y.affineOpens ↦ U.1)) := by
  rw [Subtype.range_coe]
  exact Y.isBasis_affineOpens

private theorem glueMap {P Q : TopCat.Sheaf AddCommGrpCat.{u} Y.carrier}
    (f : ∀ U : Y.affineOpens, P.obj.obj (op U.1) ⟶ Q.obj.obj (op U.1))
    (h : ∀ (U V : Y.affineOpens) (e : U.1 ≤ V.1),
      P.obj.map (homOfLE e).op ≫ f U = f V ≫ Q.obj.map (homOfLE e).op) :
    ∃ g : P ⟶ Q, ∀ U : Y.affineOpens, g.hom.app (op U.1) = f U := by
  let D := inducedFunctor (fun V : Y.affineOpens ↦ V.1)
  let α : D.op ⋙ P.obj ⟶ D.op ⋙ Q.obj := {
    app U := f U.unop
    naturality U V g := h V.unop U.unop (leOfHom (D.map g.unop)) }
  exact ⟨⟨TopCat.Sheaf.restrictHomEquivHom P.obj Q (liftBasis Y) α⟩,
    fun U ↦ TopCat.Sheaf.extend_hom_app P.obj Q (liftBasis Y) α U⟩

private theorem localFactor {P Q Z : TopCat.Sheaf AddCommGrpCat.{u} Y.carrier}
    (f : P ⟶ Q) (g : P ⟶ Z) (n : ℕ)
    (hs : ∀ U : Y.affineOpens, Function.Surjective (f.hom.app (op U.1)))
    (hk : ∀ (U : Y.affineOpens) (x : P.obj.obj (op U.1)), f.hom.app (op U.1) x = 0 →
      ∃ y : P.obj.obj (op U.1), x = n • y) (hg : n • g = 0) :
    Epi f ∧ ∃ l : Q ⟶ Z, f ≫ l = g := by
  have he : Epi f := by
    constructor
    intro T a b h
    apply Sheaf.hom_ext
    apply TopCat.Sheaf.hom_ext _ _ (liftBasis Y)
    intro U
    have : Epi (f.hom.app (op U.1)) := (AddCommGrpCat.epi_iff_surjective _).2 (hs U)
    exact (cancel_epi (f.hom.app (op U.1))).1 (congrArg (fun z ↦ z.hom.app (op U.1)) h)
  have hz : kernel.ι f ≫ g = 0 := by
    apply Sheaf.hom_ext
    apply TopCat.Sheaf.hom_ext _ _ (liftBasis Y)
    intro U
    let T := sectionsOn Y U.1
    have h := congrArg T.map (kernel.condition f)
    rw [Functor.map_comp, Functor.map_zero] at h
    ext m
    obtain ⟨y, hy⟩ := hk U (T.map (kernel.ι f) m) (ConcreteCategory.congr_hom h m)
    have hg' := congrArg T.map hg
    rw [Functor.map_nsmul, Functor.map_zero] at hg'
    change T.map g (T.map (kernel.ι f) m) = 0
    rw [hy]
    refine (map_nsmul (T.map g).hom n (show T.obj P from y)).trans ?_
    exact ConcreteCategory.congr_hom hg' y
  exact ⟨he, Abelian.epiDesc f g hz, Abelian.comp_epiDesc _ _ _⟩

variable {V W : Type*} [Category* V] [Category* W] [Abelian V] [Abelian W]
    {L : V ⥤ W} {R : W ⥤ V}

private theorem adjoint_factor (adj : L ⊣ R) [R.Full] [R.Faithful] {P : V} {Q T : W}
    (f : L.obj P ⟶ Q) (g : L.obj P ⟶ T) (h : Epi (adj.homEquiv P Q f) ∧
      ∃ l, adj.homEquiv P Q f ≫ l = adj.homEquiv P T g) :
    Epi f ∧ ∃ l, f ≫ l = g := by
  obtain ⟨he, l, hl⟩ := h
  constructor
  · constructor
    intro X a b h
    have hm : R.map a = R.map b := by
      rw [← cancel_epi (adj.homEquiv P Q f), ← adj.homEquiv_naturality_right,
        ← adj.homEquiv_naturality_right, h]
    exact R.map_injective hm
  · refine ⟨R.preimage l, (adj.homEquiv P T).injective ?_⟩
    rw [adj.homEquiv_naturality_right, R.map_preimage, hl]

end

section
open HomologicalComplex

/-- A system of reductions on affine opens descends along a closed immersion.
The kernel calculation can be made before adjunction because the pushforward
is fully faithful. -/
private theorem glueReductions {X Y : Scheme.{u}} (j : X ⟶ Y) [IsClosedImmersion j]
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} Y.carrier) ℕ)
    (D : ℕᵒᵖ ⥤ CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X.carrier) ℕ)
    (f : ∀ (r k : ℕ) (U : Y.affineOpens),
      (K.X k).obj.obj (op U.1) ⟶ ((D.obj (op r)).X k).obj.obj (op (j ⁻¹ᵁ U.1)))
    (hr : ∀ r k (U V : Y.affineOpens) (e : U.1 ≤ V.1),
      (K.X k).obj.map (homOfLE e).op ≫ f r k U =
        f r k V ≫ ((D.obj (op r)).X k).obj.map (homOfLE (j.preimage_mono e)).op)
    (ht : ∀ (r s : ℕ) (h : r ≤ s) k (U : Y.affineOpens),
      f s k U ≫ ((D.map (homOfLE h).op).f k).hom.app (op (j ⁻¹ᵁ U.1)) = f r k U)
    (hd : ∀ r k (U : Y.affineOpens), f r k U ≫ ((D.obj (op r)).d k (k+1)).hom.app
        (op (j ⁻¹ᵁ U.1)) = (K.d k (k+1)).hom.app (op U.1) ≫ f r (k+1) U)
    (hs : ∀ r k U, Function.Surjective (f r k U))
    (hk : ∀ r k (U : Y.affineOpens) (x : (K.X k).obj.obj (op U.1)),
      f r k U x = 0 → ∃ y : (K.X k).obj.obj (op U.1), x = (r+1).factorial • y) :
    let W := ((TopCat.Sheaf.pullback AddCommGrpCat.{u} j.base).mapHomologicalComplex upN).obj K
    ∃ a : (Functor.const ℕᵒᵖ).obj W ⟶ D, (∀ r, Epi (a.app r)) ∧
      ∀ r : ℕ, kernel.ι (a.app (op r)) ≫ cokernel.π ((r+1).factorial • 𝟙 W) = 0 := by
  intro W
  let L := TopCat.Sheaf.pullback AddCommGrpCat.{u} j.base
  let R := TopCat.Sheaf.pushforward AddCommGrpCat.{u} j.base
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} j.base
  have ff : R.FullyFaithful := ClosedImmersionSheaves.sheafPushforwardFullyFaithful
    (C := AddCommGrpCat.{u}) (IsClosedImmersion.isClosedEmbedding j).isInducing
  have : R.Full := ff.full
  have : R.Faithful := ff.faithful
  choose g hg using fun r k ↦ glueMap (Y := Y) (P := K.X k)
    (Q := R.obj ((D.obj (op r)).X k)) (f r k) (hr r k)
  let a (r : ℕ) : W ⟶ D.obj (op r) := {
    f k := (adj.homEquiv _ _).symm (g r k)
    comm' := by
      intro k l h
      obtain rfl : k + 1 = l := h
      change _ ≫ _ = L.map _ ≫ _
      rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm]
      apply congrArg
      apply Sheaf.hom_ext
      apply TopCat.Sheaf.hom_ext _ _ (liftBasis Y)
      intro U
      change (g r k).hom.app _ ≫ _ = _ ≫ (g r (k+1)).hom.app _
      rw [hg, hg]
      exact hd r k U }
  let b : (Functor.const ℕᵒᵖ).obj W ⟶ D := {
    app r := a r.unop
    naturality := by
      intro s r z
      change 𝟙 W ≫ a r.unop = a s.unop ≫ D.map z
      rw [Category.id_comp]
      apply HomologicalComplex.hom_ext
      intro k
      rw [comp_f]
      change (adj.homEquiv _ _).symm (g _ _) = (adj.homEquiv _ _).symm (g _ _) ≫ _
      rw [← adj.homEquiv_naturality_right_symm]
      apply congrArg
      apply Sheaf.hom_ext
      apply TopCat.Sheaf.hom_ext _ _ (liftBasis Y)
      intro U
      change (g r.unop k).hom.app _ = (g s.unop k).hom.app _ ≫ _
      rw [hg, hg]
      exact (ht _ _ (leOfHom z.unop) k U).symm }
  have fac (r k : ℕ) :
      let π := cokernel.π ((r+1).factorial • 𝟙 W)
      Epi ((a r).f k) ∧ ∃ l, (a r).f k ≫ l = π.f k := by
    intro π
    apply adjoint_factor (L := L) (R := R) adj
    change Epi ((adj.homEquiv _ _) ((adj.homEquiv _ _).symm (g r k))) ∧
      ∃ l, (adj.homEquiv _ _) ((adj.homEquiv _ _).symm (g r k)) ≫ l = _
    rw [Equiv.apply_symm_apply]
    apply localFactor (Y := Y) _ _ (r+1).factorial
    · intro U
      rw [hg]
      exact hs r k U
    · intro U x
      rw [hg]
      exact hk r k U x
    · have hπ : (r+1).factorial • π = 0 := by
        have h := cokernel.condition ((r+1).factorial • 𝟙 W)
        rwa [Preadditive.nsmul_comp, Category.id_comp] at h
      have hh : (r+1).factorial • π.f k = 0 := by
        rw [← nsmul_f_apply, hπ, zero_f]
      change _ • (adj.unit.app _ ≫ R.map (π.f k)) = _
      rw [← Preadditive.comp_nsmul, ← R.map_nsmul, hh, R.map_zero, comp_zero]
  refine ⟨b, fun r ↦ epi_of_epi_f _ (fun k ↦ (fac r.unop k).1), fun r ↦ ?_⟩
  apply HomologicalComplex.hom_ext
  intro k
  obtain ⟨l, hl⟩ := (fac r k).2
  rw [comp_f, ← hl, ← Category.assoc, zero_f]
  have h : (kernel.ι (b.app (op r))).f k ≫ (a r).f k = 0 :=
    (congrArg (fun g ↦ g.f k) (kernel.condition (b.app (op r)))).trans (zero_f _ _ _)
  rw [h, zero_comp]
end


section
private def upstairs (E : SmoothProperLift H) (W : E.Y.affineOpens) :
    Chart E.toEmbedding.ambientSituation :=
  ⟨⟨⊤, @isAffineOpen_top H.S.scheme E.affine⟩, W, by rw [TopologicalSpace.Opens.map_top]; exact le_top⟩

private def downstairs (E : SmoothProperLift H) (W : E.Y.affineOpens) :
    EmbeddedChart E.toEmbedding := by
  let V := (upstairs E W).V
  let U := E.j ⁻¹ᵁ W.1
  have hU : IsAffineOpen U := W.2.preimage E.j
  have hWV : W.1 ≤ E.g ⁻¹ᵁ V.1 := (upstairs E W).over
  have e : U ≤ (E.j ≫ E.g) ⁻¹ᵁ V.1 := E.j.preimage_mono hWV
  have hover : U ≤ H.f ⁻¹ᵁ V.1 := E.over ▸ e
  let c : Chart H := ⟨V, ⟨U, hU⟩, hover⟩
  let φ := E.g.appLE V.1 W.1 hWV
  let : Algebra c.A Γ(E.Y, W.1) := φ.hom.toAlgebra
  have hs : Algebra.Smooth c.A Γ(E.Y, W.1) := E.g.smooth_appLE V.2 W.2 hWV
  have hc : φ ≫ E.j.app W.1 = H.f.appLE V.1 U hover := by
    calc
      _ = (E.j ≫ E.g).appLE V.1 U e :=
        (congrArg (φ ≫ ·) (E.j.app_eq_appLE (U := W.1))).trans
          (Scheme.Hom.appLE_comp_appLE E.j E.g V.1 W.1 U hWV le_rfl)
      _ = _ := by
        generalize he : E.j ≫ E.g = f at e ⊢
        have hf := he.symm.trans E.over
        cases hf
        rfl
  let π : Γ(E.Y, W.1) →ₐ[c.A] c.base.R := {
    __ := (E.j.app W.1).hom
    commutes' := ConcreteCategory.congr_hom hc }
  let P : CrystalPresentation c.base := {
    P := Γ(E.Y, W.1)
    algebra := φ.hom.toAlgebra
    smooth := hs
    π := π
    surjective := E.j.app_surjective W.1 W.2 }
  have := IsAffineOpen.isOpenImmersion_fromSpec W.2
  have := IsAffineOpen.isOpenImmersion_fromSpec hU
  have hsq : IsPullback (Spec.map (E.j.app W.1)) hU.fromSpec W.2.fromSpec E.j :=
    IsOpenImmersion.isPullback _ _ _ _
      (by
        rw [E.j.app_eq_appLE]
        exact (IsAffineOpen.SpecMap_appLE_fromSpec E.j W.2 hU le_rfl).symm)
      (by rw [W.2.opensRange_fromSpec, hU.opensRange_fromSpec])
  exact {
    toChart := c
    P := P
    ambient := W.2.fromSpec
    overBase := (IsAffineOpen.SpecMap_appLE_fromSpec E.g V.2 W.2 hWV).symm
    square := hsq
    finiteType := Algebra.FiniteType.of_surjective π (E.j.app_surjective W.1 W.2) }

private def unitValue (T : Object H) :
    ((coefficients H).obj (structureCrystal H)).obj (op T) ≃ₗ[(rings H).obj (op T)]
      (rings H).obj (op T) :=
  ((PresheafOfModules.evaluation (rings H) (op T)).mapIso (eqToIso (coefficients_structureCrystal H))).toLinearEquiv

private theorem unitValue_map {T T' : Object H} (f : T ⟶ T')
    (m : ((coefficients H).obj (structureCrystal H)).obj (op T')) :
    unitValue T (((coefficients H).obj (structureCrystal H)).map f.op m) =
      f.ring (unitValue T' m) :=
  PresheafOfModules.naturality_apply (eqToHom (coefficients_structureCrystal H)) f.op m

private def unitAtChart (c : Chart H) [Algebra.FiniteType c.A c.base.R] (T : Cris c.base) :
    (fixedCrystal (structureCrystal H) c).value T ≃ₗ[T.B] T.B := unitValue (Object.mk c T)

/-- The two first-order restrictions of the unit coincide. The Leibniz
rule then computes the crystalline connection on every scalar multiple. -/
private theorem unitConnection (c : Chart H) [Algebra.FiniteType c.A c.base.R] (T : Cris c.base)
    (m : (fixedCrystal (structureCrystal H) c).value T) :
    let v := unitAtChart c T
    let F := fixedCrystal (structureCrystal H) c
    F.connection T m = v.symm 1 ⊗ₜ[T.B] T.d (v m) := by
  intro v F
  let one := v.symm 1
  have key : F.connection T one = 0 := by
    obtain ⟨p, _, h⟩ := T.firstOrder_sections
    obtain ⟨l, hl, _⟩ := h .left
    obtain ⟨r, hr, _⟩ := h .right
    obtain ⟨ι, hi, _, hc⟩ := (F.existsUnique_connection T).exists.choose_spec l r hl hr
    apply hi
    rw [map_zero]
    apply (hc one).trans
    apply sub_eq_zero.mpr
    apply (unitValue (Object.mk c T.firstOrder)).injective
    have lval := unitValue_map (c.fixed.map l.op) one
    have rval := unitValue_map (c.fixed.map r.op) one
    have eqOne : l.hom (v (v.symm 1)) = r.hom (v (v.symm 1)) := by
      rw [v.apply_symm_apply]
      exact l.hom.map_one.trans r.hom.map_one.symm
    exact lval.trans (eqOne.trans rval.symm)
  have hm : v m • one = m := by
    apply v.injective
    rw [v.map_smul, v.apply_symm_apply, smul_eq_mul, mul_one]
  calc
    _ = F.connection T (v m • one) := congrArg _ hm.symm
    _ = one ⊗ₜ[T.B] T.d (v m) := by rw [(F.connection T).leibniz, key, smul_zero, zero_add]

private def liftForm {E : Embedding H} (c : EmbeddedChart E) (r k : ℕ)
    (m : c.P.P) (t : Fin k → c.P.P) : (localComplex (structureCrystal H) c r).X k :=
  localForm (structureCrystal H) c r k
    ((unitValue (c.level r)).symm (c.P.parameterMap r m)) (c.P.parameterMap r ∘ t)

private theorem liftForm_d {E : Embedding H} (c : EmbeddedChart E) (r k : ℕ)
    (m : c.P.P) (t : Fin k → c.P.P) :
    (localComplex (structureCrystal H) c r).d k (k+1) (liftForm c r k m t) =
      liftForm c r (k+1) 1 (Fin.cons m t) := by
  let T := c.P.fiber r
  let F := structureCrystal H
  let L := fixedCrystal F c.toChart
  let v := unitAtChart c.toChart T
  let p := c.P.parameterMap r
  let ω := fun i ↦ T.d (p (t i))
  have d : (localComplex F c r).d k (k+1) =
      (forget₂ (ModuleCat c.A) AddCommGrpCat).map
        (T.covariantDifferential (L.connection T) k) :=
    congrArg (forget₂ (ModuleCat c.A) AddCommGrpCat).map (CochainComplex.of_d _ _ k)
  change (localComplex F c r).d k (k+1) _ = _
  rw [d]
  refine ((T.existsUnique_covariantDifferential (L.connection T) k).exists.choose_spec
    (v.symm (p m)) (p ∘ t)).trans ?_
  have hc : L.connection T (v.symm (p m)) = v.symm 1 ⊗ₜ[T.B] T.d (p m) :=
    (unitConnection c.toChart T _).trans
      (congrArg (fun x ↦ v.symm 1 ⊗ₜ[T.B] T.d x) (v.apply_symm_apply _))
  rw [hc, LinearMap.lTensor_tmul, (T.exists_wedgeLeft ω).choose_spec]
  have eq : Fin.cons (T.d (p m)) ω =
      (fun i ↦ T.d (p ((Fin.cons m t : Fin (k+1) → c.P.P) i))) := by
    funext i
    exact Fin.cases (by simp only [Fin.cons_zero]) (fun j ↦ by simp only [Fin.cons_succ, ω]) i
  rw [eq]
  unfold liftForm
  rw [(c.P.parameterMap r).map_one]
  rfl

private def sourceForm (E : SmoothProperLift H) {conn : ZariskiConnection (H := E.toEmbedding.ambientSituation)
    (SheafOfModules.unit E.Y.ringCatSheaf)} (K : TwistedDeRham conn) (W : E.Y.affineOpens) (k : ℕ)
    (m : Γ(E.Y, W.1)) (t : Fin k → Γ(E.Y, W.1)) :=
  (K.sections (upstairs E W) k).symm ((upstairs E W).monomial _ m t)

private def unitForms {E : Embedding H} (c : EmbeddedChart E) (r k : ℕ) :
    (localComplex (structureCrystal H) c r).X k ≃+ (c.P.fiber r).forms k :=
  let T := c.P.fiber r
  (TensorProduct.congr (unitAtChart c.toChart T) (LinearEquiv.refl T.B (T.forms k))).toAddEquiv.trans
    (TensorProduct.lid T.B (T.forms k)).toAddEquiv

private theorem unitForms_apply {E : Embedding H} (c : EmbeddedChart E) (r k : ℕ)
    (m : c.P.P) (t : Fin k → c.P.P) :
    unitForms c r k (liftForm c r k m t) =
      c.P.parameterMap r m • (c.P.fiber r).wedge
        (fun i ↦ (c.P.fiber r).d (c.P.parameterMap r (t i))) := by
  let T := c.P.fiber r
  let v := unitAtChart c.toChart T
  let p := c.P.parameterMap r
  let w := T.wedge fun i ↦ T.d (p (t i))
  refine (congrArg (TensorProduct.lid T.B (T.forms k))
    (TensorProduct.congr_tmul v (LinearEquiv.refl T.B (T.forms k)) (v.symm (p m)) w)).trans ?_
  rw [v.apply_symm_apply]
  exact TensorProduct.lid_tmul _ _

variable (E : SmoothProperLift H) {conn : @ZariskiConnection E.toEmbedding.ambientSituation
    (SheafOfModules.unit E.Y.ringCatSheaf)} (K : TwistedDeRham conn) (D : TensorTower E.toEmbedding)

private theorem sectionReduction (r k : ℕ) (U : E.Y.affineOpens) :
    let c := downstairs E U
    let F := structureCrystal H
    ∃ f : (K.complex.X k).obj.obj (op U.1) ⟶
        (((D.diagram.obj F).obj (op r)).X k).obj.obj (op (E.j ⁻¹ᵁ U.1)),
      (∀ m t, f (sourceForm E K U k m t) = (D.chartIso F c r).inv.f k (liftForm c r k m t)) ∧
      Function.Surjective f ∧ (∀ x, f x = 0 → ∃ y, x = (r+1).factorial • y) := by
  intro c F
  let b := upstairs E U
  have hA : c.toChart.A.ideal = Ideal.span ({(E.p : c.toChart.A)} : Set c.toChart.A) :=
    E.baseIdeal b.V
  have hP : RingHom.ker c.P.π.toRingHom = Ideal.span ({(E.p : c.P.P)} : Set c.P.P) :=
    (E.j.ker_apply U).symm.trans (E.specialFibre U)
  obtain ⟨g, hg, hs, hk⟩ := affine_reduction c.P E.p hA hP r k
  let l := TensorProduct.lid b.base.R (⋀[b.base.R]^k (KaehlerDifferential b.A b.base.R))
  let q : (K.complex.X k).obj.obj (op U.1) ≃+ (⋀[c.P.P]^k (KaehlerDifferential c.toChart.A c.P.P)) :=
    (K.sections b k).trans l.toAddEquiv
  let t := (HomologicalComplex.Hom.isoApp (D.chartIso F c r) k).addCommGroupIsoToAddEquiv
  let e := (unitForms c r k).symm.trans t.symm
  let f := e.toAddMonoidHom.comp (g.comp q.toAddMonoidHom)
  refine ⟨AddCommGrpCat.ofHom f, ?_, e.surjective.comp (hs.comp q.surjective), ?_⟩
  · intro m z
    have eq : q (sourceForm E K U k m z) =
        (show b.base.R from m) • exteriorPower.ιMulti b.base.R k (fun i ↦ KaehlerDifferential.D b.A b.base.R (z i)) :=
      (congrArg l ((K.sections b k).apply_symm_apply _)).trans (TensorProduct.lid_tmul _ _)
    apply congrArg t.symm
    apply (unitForms c r k).injective
    refine ((unitForms c r k).apply_symm_apply (g _)).trans ?_
    refine (congrArg g eq).trans ?_
    exact (hg m z).trans (unitForms_apply c r k m z).symm
  · intro x hx
    have hz : g (q x) = 0 := e.injective (hx.trans (map_zero e).symm)
    obtain ⟨y, hy⟩ := hk _ hz
    refine ⟨q.symm y, q.injective ?_⟩
    rw [map_nsmul, q.apply_symm_apply, hy]

private theorem source_restrict {U V : E.Y.affineOpens} (h : U.1 ≤ V.1) (k : ℕ)
    (m : Γ(E.Y, V.1)) (t : Fin k → Γ(E.Y, V.1)) :
    (K.complex.X k).obj.map (homOfLE h).op (sourceForm E K V k m t) =
      sourceForm E K U k (E.Y.presheaf.map (homOfLE h).op m)
        (fun i ↦ E.Y.presheaf.map (homOfLE h).op (t i)) :=
  ((K.sections (upstairs E U) k).symm_apply_eq.mpr
    (K.laws.restrict (a := upstairs E U) (b := upstairs E V) h le_rfl k m t).symm).symm

private theorem source_d (hd : ∀ (c : Chart E.toEmbedding.ambientSituation) (t : c.base.R),
    conn.nabla c t = (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R t)
    (U : E.Y.affineOpens) (k : ℕ) (m : Γ(E.Y, U.1)) (t : Fin k → Γ(E.Y, U.1)) :
    (K.complex.d k (k+1)).hom.app (op U.1) (sourceForm E K U k m t) =
      sourceForm E K U (k+1) 1 (Fin.cons m t) := by
  let c := upstairs E U
  obtain ⟨w, hw, he⟩ := K.laws.differential c k t
  exact ((K.sections c (k+1)).symm_apply_eq.mpr
    ((he m).trans ((congrArg w (hd c m)).trans (hw _ m))).symm).symm

private theorem reduce_restrict_aux {a b : EmbeddedChart E.toEmbedding}
    {r s : ℕ} (h : r ≤ s) (f : a.level r ⟶ b.level s)
    (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient s = a.toAmbient r)
    (p : b.P.P →+* a.P.P) (hp : Spec.map (CommRingCat.ofHom p) ≫ b.ambient = a.ambient)
    (k : ℕ) (m : b.P.P) (t : Fin k → b.P.P) :
    let F := structureCrystal H
    let L := D.diagram.obj F
    let x := (D.chartIso F b s).inv.f k (liftForm b s k m t)
    ((L.obj (op r)).X k).obj.map (homOfLE f.openLE).op
        (((L.map (homOfLE h).op).f k).hom.app (op b.U.1) x) =
      (D.chartIso F a r).inv.f k (liftForm a r k (p m) (p ∘ t)) := by
  intro F L x
  have he : f.ring.comp (b.P.parameterMap s) = (a.P.parameterMap r).comp p := by
    change _ ≫ (Spec.map (CommRingCat.ofHom (b.P.parameterMap s)) ≫ b.ambient) =
      Spec.map (CommRingCat.ofHom (a.P.parameterMap r)) ≫ a.ambient at hf
    erw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hp, ← Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, cancel_mono] at hf
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hf)
  let v := (unitValue (b.level s)).symm (b.P.parameterMap s m)
  have hv : ((coefficients H).obj F).map f.op v =
      (unitValue (a.level r)).symm (a.P.parameterMap r (p m)) := by
    apply (unitValue (a.level r)).injective
    exact (unitValue_map f v).trans ((congrArg f.ring ((unitValue (b.level s)).apply_symm_apply _)).trans
      ((RingHom.congr_fun he m).trans ((unitValue (a.level r)).apply_symm_apply _).symm))
  have ht : f.ring ∘ (b.P.parameterMap s ∘ t) = a.P.parameterMap r ∘ (p ∘ t) :=
    funext fun i ↦ RingHom.congr_fun he (t i)
  let e := HomologicalComplex.Hom.isoApp (D.chartIso F a r) k
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  refine (D.laws.restrict_form F a b h f hf k v (b.P.parameterMap s ∘ t)).trans ?_
  erw [hv, ht]
  exact (ConcreteCategory.congr_hom e.inv_hom_id _).symm

private theorem reduce_restrict {U V : E.Y.affineOpens} (h : U.1 ≤ V.1)
    {r s : ℕ} (hrs : r ≤ s) (k : ℕ) (m : Γ(E.Y, V.1)) (t : Fin k → Γ(E.Y, V.1)) :
    let F := structureCrystal H
    let L := D.diagram.obj F
    let x := (D.chartIso F (downstairs E V) s).inv.f k (liftForm (downstairs E V) s k m t)
    let p := E.Y.presheaf.map (homOfLE h).op
    ((L.obj (op r)).X k).obj.map (homOfLE (E.j.preimage_mono h)).op
        (((L.map (homOfLE hrs).op).f k).hom.app (op (E.j ⁻¹ᵁ V.1)) x) =
      (D.chartIso F (downstairs E U) r).inv.f k (liftForm (downstairs E U) r k (p m) (fun i ↦ p (t i))) := by
  have hU : (downstairs E U).ambient.opensRange = U.1 := U.2.opensRange_fromSpec
  have hV : (downstairs E V).ambient.opensRange = V.1 := V.2.opensRange_fromSpec
  obtain ⟨f, hf, _⟩ := existsUnique_levelRestriction (downstairs E U) (downstairs E V)
    le_rfl (by rw [hU, hV]; exact h) r s hrs
  exact reduce_restrict_aux E D hrs f hf (E.Y.presheaf.map (homOfLE h).op).hom
    (V.2.map_fromSpec U.2 (homOfLE h).op) k m t


private theorem map_diff {P Q : CochainComplex AddCommGrpCat.{u} ℕ} (f : P ⟶ Q)
    {k : ℕ} {x : P.X k} {y : P.X (k+1)} (h : P.d k (k+1) x = y) :
    Q.d k (k+1) (f.f k x) = f.f (k+1) y :=
  (ConcreteCategory.congr_hom (f.comm k (k+1)) x).trans (congrArg (f.f (k+1)) h)

private theorem reduce_d (c : EmbeddedChart E.toEmbedding) (r k : ℕ)
    (m : c.P.P) (t : Fin k → c.P.P) :
    let F := structureCrystal H
    let L := D.diagram.obj F
    (((L.obj (op r)).d k (k+1)).hom.app (op c.U.1))
      ((D.chartIso F c r).inv.f k (liftForm c r k m t)) =
      (D.chartIso F c r).inv.f (k+1) (liftForm c r (k+1) 1 (Fin.cons m t)) := by
  intro F L
  exact map_diff (D.chartIso F c r).inv (liftForm_d c r k m t)

end

/-- Paper: GB Remark 6.3.6, p. 43. At precision n the forms of the PD envelope
are quotients of the restricted forms on the lift. The kernel is killed
by passage to the quotient modulo n!, as suggested by the upper inclusion
in `uniformizer_filtrations`. -/
private theorem lift_form_reductions (E : SmoothProperLift H)
    (conn : ZariskiConnection (H := E.toEmbedding.ambientSituation) (SheafOfModules.unit E.Y.ringCatSheaf))
    (hd : ∀ (c : Chart E.toEmbedding.ambientSituation) (t : c.base.R),
      conn.nabla c t = (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R t)
    (K : TwistedDeRham conn) :
    let W := ((TopCat.Sheaf.pullback AddCommGrpCat.{u} E.j.base).mapHomologicalComplex upN).obj K.complex
    ∃ (D : TensorTower E.toEmbedding)
      (a : (Functor.const ℕᵒᵖ).obj W ⟶ D.diagram.obj (structureCrystal H)),
      (∀ r, Epi (a.app r)) ∧
      ∀ r : ℕ, kernel.ι (a.app (op r)) ≫ cokernel.π ((r+1).factorial • 𝟙 W) = 0 := by
  intro W
  obtain ⟨D⟩ := tensorTower_exists E.toEmbedding
  choose f hf hs hk using sectionReduction E K D
  let F := structureCrystal H
  let L := D.diagram.obj F
  refine ⟨D, glueReductions E.j K.complex L f ?_ ?_ ?_ hs hk⟩
  · intro r k U V h
    apply K.section_ext (upstairs E V) k
    intro m t
    have he := reduce_restrict E D h (le_refl r) k m t
    dsimp only at he
    have e : (homOfLE (le_refl r)).op = 𝟙 (op r) := rfl
    rw [e, CategoryTheory.Functor.map_id, HomologicalComplex.id_f] at he
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    erw [source_restrict E K h, hf, hf]
    exact he.symm
  · intro r s h k U
    apply K.section_ext (upstairs E U) k
    intro m t
    have he := reduce_restrict E D (U := U) (V := U) le_rfl h k m t
    dsimp only at he
    have e : (homOfLE (E.j.preimage_mono (le_refl U.1))).op = 𝟙 (op (E.j ⁻¹ᵁ U.1)) := rfl
    have e' : (homOfLE (le_refl U.1)).op = 𝟙 (op U.1) := rfl
    rw [e, CategoryTheory.Functor.map_id, e', CategoryTheory.Functor.map_id] at he
    erw [ConcreteCategory.comp_apply]
    erw [hf, hf]
    exact he
  · intro r k U
    apply K.section_ext (upstairs E U) k
    intro m t
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    erw [hf, source_d E K hd, hf]
    exact reduce_d E D (downstairs E U) r k m t

end

/-- Paper: GB Remark 6.3.6, p. 43. For a smooth proper lift of the special
fibre over a complete mixed-characteristic DVR with uniformizer p, crystalline
sections of the structure sheaf compute de Rham hypercohomology of the formal
completion. On its underlying space X the latter complex is the ordinary
limit of the restricted relative de Rham complexes modulo p^(r+1).
Taking degree-i cohomology gives (6.3.8). -/
theorem crisdR (E : SmoothProperLift H)
    (conn : ZariskiConnection (H := E.toEmbedding.ambientSituation) (SheafOfModules.unit E.Y.ringCatSheaf))
    (hd : ∀ (c : Chart E.toEmbedding.ambientSituation) (t : c.base.R),
      conn.nabla c t = (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R t)
    (K : TwistedDeRham conn) :
    let res := TopCat.Sheaf.pullback AddCommGrpCat.{u} E.j.base
    ∀ P : AdicFormTower E.p ((res.mapHomologicalComplex upN).obj K.complex),
      Nonempty ((crystallineSections H).obj (structureCrystal H) ≅
        (zariskiSections H.X).obj (limit P.levels)) := by
  intro res P
  obtain ⟨D, a, ha, hhi⟩ := lift_form_reductions E conn hd K
  have hp (V : E.Y.affineOpens) : (E.p : Γ(H.X, E.j ⁻¹ᵁ V.1)) = 0 := by
    have h : (E.p : Γ(E.Y, V.1)) ∈ E.j.ker.ideal V := by
      rw [E.specialFibre]
      exact Ideal.subset_span (Set.mem_singleton _)
    have h' := RingHom.mem_ker.mp (E.j.ideal_ker_le V h)
    rwa [map_natCast] at h'
  let W := (res.mapHomologicalComplex upN).obj K.complex
  have hlo (r : ℕ) : (E.p^(r+1) • 𝟙 W) ≫ a.app (op r) = 0 := by
    have h := D.precision_annihilator (structureCrystal H) E.p hp r
    have h' := congrArg (a.app (op r) ≫ ·) h
    rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero] at h'
    rw [Preadditive.nsmul_comp, Category.id_comp]
    exact h'
  obtain ⟨α⟩ := hartshornethm _ D
  obtain ⟨β⟩ := adicLimitIso E.prime.pos P _ a ha hlo hhi
  exact ⟨α.app (structureCrystal H) ≪≫ (zariskiSections H.X).mapIso β⟩

section

private theorem fiberOneIdeal {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R] (P : CrystalPresentation S) :
    (P.fiber 0).B.ideal = ⊥ := by
  let I := P.envelope.object.ideal
  have h : P.filtration.level 1 = I := by
    change ((1 : ℕ).factorial : P.envelope.object) • P.envelope.object.dividedPowers.pdFiltration 1 = I
    rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]
  change I.map (Ideal.Quotient.mk (P.filtration.level 1)) = ⊥
  rw [Ideal.map_eq_bot_iff_le_ker, h]
  exact fun _ hmem ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hmem

private def regularValue [Smooth H.f] (c : EmbeddedChart (selfEmbedding H)) :
    ((coefficients H).obj (structureCrystal H)).obj (op (c.level 0)) ≃+ Γ(H.X, c.U.1) :=
  (unitValue (c.level 0)).toAddEquiv.trans
    (AlgEquiv.ofBijective (c.P.fiber 0).augmentation
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ((c.P.fiber 0).ker_eq.trans (fiberOneIdeal c.P)),
        (c.P.fiber 0).surjective⟩).toAddEquiv

private theorem regularFormMap {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
    (P : CrystalPresentation S) :
    ∃ g : (P.fiber 0).Omega →+ KaehlerDifferential A S.R,
      (∀ b, g ((P.fiber 0).d b) = KaehlerDifferential.D A S.R ((P.fiber 0).augmentation b)) ∧
      ∀ b x, g (b • x) = (P.fiber 0).augmentation b • g x := by
  let T := P.fiber 0
  let Ω := KaehlerDifferential A S.R
  let : Module T.B Ω := Module.compHom Ω T.augmentation.toRingHom
  let d : DividedPowerDerivation A T.B (algebraMap A T.B) Ω := {
    toFun := fun b ↦ KaehlerDifferential.D A S.R (T.augmentation b)
    map_add' := fun x y ↦ by rw [map_add, map_add]
    map_smul' := fun n x ↦ by rw [map_zsmul, map_zsmul]; rfl
    map_one_eq_zero' := by
      change KaehlerDifferential.D A S.R (T.augmentation 1) = 0
      rw [map_one, Derivation.map_one_eq_zero]
    leibniz' := fun x y ↦ by
      change KaehlerDifferential.D A S.R (T.augmentation (x*y)) = _
      rw [map_mul, Derivation.leibniz]; rfl
    map_ringHom' := fun a ↦ by
      change KaehlerDifferential.D A S.R (T.augmentation (algebraMap A T.B a)) = 0
      rw [T.augmentation.commutes, Derivation.map_algebraMap]
    map_dpow' := fun n hn x hx ↦ by
      have hx0 : x = 0 := Ideal.mem_bot.mp (fiberOneIdeal P ▸ hx)
      rw [hx0, T.B.dividedPowers.dpow_eval_zero hn.ne']
      change KaehlerDifferential.D A S.R (T.augmentation 0) = _ • KaehlerDifferential.D A S.R (T.augmentation 0)
      rw [map_zero, map_zero, smul_zero] }
  obtain ⟨g, hg, _⟩ := T.d_universal d
  exact ⟨g.toAddMonoidHom, hg, fun b x ↦ g.map_smul b x⟩
end
section

/-- Augmentation at precision one identifies the structure crystal and its
connection with the structure sheaf and the ordinary differential. -/
private theorem regularAssociation [Smooth H.f]
    (conn : ZariskiConnection (H := H) (SheafOfModules.unit H.X.ringCatSheaf))
    (hd : ∀ (c : Chart H) (m : c.base.R), conn.nabla c m = (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R m) :
    Nonempty (Association (structureCrystal H) (SheafOfModules.unit H.X.ringCatSheaf) conn) := by
  let F := structureCrystal H
  let M := SheafOfModules.unit H.X.ringCatSheaf
  refine ⟨{ value := regularValue, laws := ⟨?_, ?_, ?_⟩ }⟩
  · intro c b m
    let T := c.P.fiber 0
    let v := unitAtChart c.toChart T
    let n : (fixedCrystal F c.toChart).value T := m
    exact (congrArg T.augmentation (v.map_smul b n)).trans (map_mul T.augmentation b (v n))
  · intro c c' f m
    exact (congrArg (c.P.fiber 0).augmentation (unitValue_map f m)).trans (f.aug_comm _)
  · intro c
    let T := c.P.fiber 0
    let v := unitAtChart c.toChart T
    let M' := (fixedCrystal F c.toChart).value T
    obtain ⟨g, hgd, hgs⟩ := regularFormMap c.P
    let incl : KaehlerDifferential c.A c.base.R →+ c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R :=
      (TensorProduct.mk c.base.R (c.sections M) _ (1 : c.base.R)).toAddMonoidHom
    let e := incl.comp (g.comp ((TensorProduct.lid T.B T.Omega).toLinearMap.comp
      (v.toLinearMap.rTensor T.Omega)).toAddMonoidHom)
    have hgen (m : M') (b : T.B) : e (m ⊗ₜ[T.B] T.d b) =
        (show c.sections M from regularValue c m) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R (T.augmentation b) := by
      change incl (g ((TensorProduct.lid T.B T.Omega) ((v.toLinearMap.rTensor T.Omega) (m ⊗ₜ[T.B] T.d b)))) = _
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hgs, hgd]
      change (1 : c.base.R) ⊗ₜ[c.base.R] (T.augmentation (v m) • _) = (T.augmentation (v m)) ⊗ₜ[c.base.R] _
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    refine ⟨e, hgen, fun m ↦ ?_⟩
    refine Eq.trans ?_ (hd c.toChart (regularValue c m)).symm
    rw [unitConnection c.toChart T m, hgen]
    have hone : regularValue c (v.symm 1) = (1 : c.base.R) := by
      change T.augmentation (v (v.symm 1)) = 1
      rw [v.apply_symm_apply, map_one]
    exact congrArg (fun t : c.base.R ↦ t ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R (T.augmentation (v m))) hone
end
section

/-- A nonzero ordinary differential detects the first differential of the
finite crystalline complex through augmentation and the first exterior power. -/
private theorem regularDifferential_ne_zero {E : Embedding H} (c : EmbeddedChart E)
    (t : c.base.R) (ht : KaehlerDifferential.D c.A c.base.R t ≠ 0) :
    (localComplex (structureCrystal H) c 0).d 0 1 ≠ 0 := by
  let T := c.P.fiber 0
  let F := fixedCrystal (structureCrystal H) c.toChart
  let v := unitAtChart c.toChart T
  obtain ⟨b, hb⟩ := T.surjective t
  obtain ⟨g, hg, _⟩ := regularFormMap c.P
  have hdb : T.d b ≠ 0 := by
    intro h
    exact ht ((congrArg (KaehlerDifferential.D c.A c.base.R) hb).symm.trans
      ((hg b).symm.trans ((congrArg g h).trans g.map_zero)))
  let ω : Fin 0 → T.Omega := fun i ↦ T.d (Fin.elim0 i)
  let w : Fin 1 → T.Omega := Fin.cons (α := fun _ ↦ T.Omega) (T.d b) ω
  have hw : T.wedge w ≠ 0 := by
    let f := PiTensorProduct.lift (exteriorPower.ιMulti T.B 1 (M := T.Omega)).toMultilinearMap
    have hrel : T.alternatingRelations 1 ≤ LinearMap.ker f := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, j, h, _⟩, _⟩
      exact (h (Subsingleton.elim i j)).elim
    let a := (T.alternatingRelations 1).liftQ f hrel
    have ha : a (T.wedge w) = exteriorPower.ιMulti T.B 1 w :=
      ((T.alternatingRelations 1).liftQ_apply f _).trans (PiTensorProduct.lift.tprod w)
    intro h
    apply hdb
    have hval : exteriorPower.oneEquiv T.B T.Omega (exteriorPower.ιMulti T.B 1 w) = T.d b :=
      exteriorPower.oneEquiv_ιMulti w
    exact hval.symm.trans ((congrArg (exteriorPower.oneEquiv T.B T.Omega)
      (ha.symm.trans ((congrArg a h).trans a.map_zero))).trans (map_zero _))
  let m := v.symm b
  let one := v.symm 1
  let x := m ⊗ₜ[T.B] T.wedge ω
  have hd : (F.deRhamComplex T).d 0 1 = T.covariantDifferential (F.connection T) 0 :=
    CochainComplex.of_d (T.formsWith (F.value T)) (T.covariantDifferential (F.connection T)) 0
  have he : (F.deRhamComplex T).d 0 1 x = one ⊗ₜ[T.B] T.wedge w := by
    rw [hd]
    change (T.existsUnique_covariantDifferential (F.connection T) 0).exists.choose x = _
    rw [(T.existsUnique_covariantDifferential (F.connection T) 0).exists.choose_spec m Fin.elim0,
      unitConnection c.toChart T m, show (unitAtChart c.toChart T) m = b from v.apply_symm_apply b,
      LinearMap.lTensor_tmul, (T.exists_wedgeLeft ω).choose_spec]
  intro h
  have hz : one ⊗ₜ[T.B] T.wedge w = 0 :=
    he.symm.trans (ConcreteCategory.congr_hom h x)
  let f := (TensorProduct.lid T.B (T.forms 1)).toLinearMap.comp (v.toLinearMap.rTensor (T.forms 1))
  have hh := (congrArg f hz).trans f.map_zero
  change (TensorProduct.lid T.B (T.forms 1)) ((v.toLinearMap.rTensor (T.forms 1))
    (one ⊗ₜ[T.B] T.wedge w)) = 0 at hh
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, show v.toLinearMap one = 1 from v.apply_symm_apply 1,
    one_smul] at hh
  exact hw hh
end

section

private theorem pdFromZero {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (γ : DividedPowers I) (δ : DividedPowers J)
    (f : A →+* B) (h : I = ⊥) : γ.IsDPMorphism δ f := by
  refine DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm) ?_ ?_
  · exact fun x hx ↦ (Set.notMem_empty x hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

private def intBase : Situation.{0} where
  S := Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of ℤ))
  X := Spec (CommRingCat.of ℤ)
  f := 𝟙 _
  extends_pd V U h := by
    let X := Spec (CommRingCat.of ℤ)
    let A := (Crystalline.trivialDividedPowerScheme X).dividedPowers.toDividedPowerRing (op V.1)
    let f := ((𝟙 X : X ⟶ X).appLE V.1 U.1 h).hom
    have hA : A.ideal = ⊥ :=
      SheafOfModules.Submodule.bot_obj _ _
    have he : A.ideal.map f = ⊥ := (congrArg (Ideal.map f) hA).trans Ideal.map_bot
    let δ : DividedPowers (A.ideal.map f) := he.symm ▸ dividedPowersBot _
    change A.dividedPowers.Extends f
    exact ⟨δ, pdFromZero _ _ f hA⟩

private def originEmbedding : Embedding intBase where
  Y := Spec (CommRingCat.of (Polynomial ℤ))
  j := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)))
  g := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))
  over := by
    let f := CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))
    let g := CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ))
    have h : f ≫ g = 𝟙 (CommRingCat.of ℤ) := CommRingCat.hom_ext (RingHom.ext fun _ ↦ Polynomial.eval_C)
    exact (Spec.map_comp f g).symm.trans ((congrArg Spec.map h).trans (Spec.map_id _))
  smooth := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr
      ⟨inferInstanceAs (Algebra.FormallySmooth ℤ (Polynomial ℤ)),
        inferInstanceAs (Algebra.FinitePresentation ℤ (Polynomial ℤ))⟩
  closed := by
    apply IsClosedImmersion.spec_of_surjective
    exact fun x ↦ ⟨Polynomial.C x, Polynomial.eval_C⟩

private def integralLine : Situation.{0} := originEmbedding.ambientSituation

private instance integralLineSmooth : Smooth integralLine.f := originEmbedding.smooth
private instance integralLineAffine : IsAffine integralLine.S.scheme :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of ℤ)))

private def lineChart : EmbeddedChart (selfEmbedding integralLine) :=
  selfChart ⟨⟨⊤, isAffineOpen_top (Spec (CommRingCat.of ℤ))⟩,
    ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (Polynomial ℤ)))⟩, le_top⟩

private def linePolynomial : Polynomial lineChart.A ≃ₐ[lineChart.A] lineChart.base.R := by
  let i := CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))
  let e := (Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv
  let q := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℤ))).commRingCatIsoToRingEquiv
  let v := (Polynomial.mapEquiv e).trans q.symm
  refine AlgEquiv.ofCommutes v (fun a ↦ q.injective ?_)
  change q (q.symm (Polynomial.map e.toRingHom (Polynomial.C a))) = q (algebraMap lineChart.A lineChart.base.R a)
  exact (q.apply_symm_apply _).trans ((Polynomial.map_C e.toRingHom).trans
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality i) a).symm)

private def lineCoordinates : Fin 1 → lineChart.base.R :=
  fun i ↦ ((MvPolynomial.uniqueAlgEquiv lineChart.A (Fin 1)).trans linePolynomial) (MvPolynomial.X i)

private theorem lineEtale :
    letI := (MvPolynomial.aeval (R := lineChart.A) lineCoordinates).toRingHom.toAlgebra
    Algebra.Etale (MvPolynomial (Fin 1) lineChart.A) lineChart.base.R := by
  let e := (MvPolynomial.uniqueAlgEquiv lineChart.A (Fin 1)).trans linePolynomial
  let t : Fin 1 → lineChart.base.R := fun i ↦ e (MvPolynomial.X i)
  have hf : e.toAlgHom = MvPolynomial.aeval t := by
    apply MvPolynomial.algHom_ext
    exact fun i ↦ (MvPolynomial.aeval_X t i).symm

  let := (MvPolynomial.aeval (R := lineChart.A) t).toRingHom.toAlgebra
  let iso : MvPolynomial (Fin 1) lineChart.A ≃ₐ[MvPolynomial (Fin 1) lineChart.A] lineChart.base.R :=
    AlgEquiv.ofCommutes e.toRingEquiv (AlgHom.congr_fun hf)
  exact (Algebra.Etale.of_equiv iso : @Algebra.Etale _ _ _ _ (MvPolynomial.aeval (R := lineChart.A) t).toRingHom.toAlgebra)

private def lineFrame : lineChart.P.Frame := ⟨1, lineCoordinates, lineEtale⟩

private theorem lineDifferential : KaehlerDifferential.D lineChart.A lineChart.base.R (lineCoordinates 0) ≠ 0 := by
  let c := lineChart
  let A := c.A
  let R := c.base.R
  let t : Fin 1 → R := lineCoordinates
  let : Algebra (MvPolynomial (Fin 1) A) R := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin 1) A) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (MvPolynomial.aeval_C t a).symm
  have : Algebra.Etale (MvPolynomial (Fin 1) A) R := lineEtale
  let B := ((KaehlerDifferential.mvPolynomialBasis A (Fin 1)).baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A (MvPolynomial (Fin 1) A) R)
  have hb : B 0 = KaehlerDifferential.D A R (t 0) := by
    dsimp only [B]
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.mapBaseChange_tmul,
      one_smul, KaehlerDifferential.map_D]
    exact congrArg (KaehlerDifferential.D A R) (MvPolynomial.aeval_X t 0)
  have : Nontrivial R := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℤ))).hom.hom.domain_nontrivial
  exact hb ▸ B.ne_zero 0
end

/-- Joint witness for GB §§6.1–6.2. On the integral affine line the structure
crystal restricts to a chart with nonzero de Rham differential. The actual
finite tensor tower, the quasi-nilpotent integrable connection, and the
identification of its associated crystal exist for this same example. -/
theorem integral_line_witness :
    ∃ (H : Situation.{0}) (s : H.S.scheme ≅ Spec (CommRingCat.of ℤ))
      (x : H.X ≅ Spec (CommRingCat.of (Polynomial ℤ))),
      H.S.ideal = ⊥ ∧ H.f ≫ s.hom = x.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) ∧
      ∃ h : Smooth H.f, letI := h
      let E := selfEmbedding H
      let M := SheafOfModules.unit H.X.ringCatSheaf
      ∃ (F : Crystal H) (conn : ZariskiConnection M)
        (c : EmbeddedChart E)
        (q : c.P.Frame), q.dim = 1 ∧ c.U.1 = ⊤ ∧
        Nonempty (((coefficients H).obj F) ≅ PresheafOfModules.unit (rings H)) ∧
        QuasiNilpotent M conn ∧ Integrable conn ∧ (∃ K : TwistedDeRham conn, ∃ C, IsLinearDeRham K C) ∧
        Nonempty (Association F M conn) ∧
        Nonempty (GlobalMIC E) ∧ Nonempty (DiagonalTower E F) ∧ (localComplex F c 0).d 0 1 ≠ 0 ∧
        ∃ D : TensorTower E, Nonempty (LinearRealization D F) := by
  let H := integralLine
  let E := selfEmbedding H
  let F := structureCrystal H
  let M := SheafOfModules.unit H.X.ringCatSheaf
  have hM : M.IsQuasicoherent :=
    (isQuasicoherent_iff_isIso_fromTildeΓ
      (SheafOfModules.unit (Spec (CommRingCat.of (Polynomial ℤ))).ringCatSheaf)).mpr inferInstance
  have : IsSeparated E.g := inferInstanceAs
    (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))))
  obtain ⟨conn, hi, hqn, hd⟩ := regularConnection_exists H
  obtain ⟨K⟩ := twistedDeRham_exists (H := H) M hM conn hi
  obtain ⟨D⟩ := tensorTower_exists E
  obtain ⟨equiv, _⟩ := globalmic E
  refine ⟨H, Iso.refl _, Iso.refl _, rfl, ?_, integralLineSmooth, F, conn, lineChart, lineFrame,
    rfl, rfl, ⟨eqToIso (coefficients_structureCrystal H)⟩, hqn, hi, ⟨K, linearDeRham_exists K⟩,
    regularAssociation conn hd, ⟨equiv.functor.obj F⟩, diagonalTower_exists E F,
    regularDifferential_ne_zero lineChart (lineCoordinates 0) lineDifferential,
    D, linearRealization_exists D F⟩
  exact (Category.comp_id _).trans (Category.id_comp _).symm

section

open TopologicalSpace

private def identityThickening {A : DividedPowerRing.{0}} (T : CrisBase A) : Cris T where
  B := .of T.R ⊥ (dividedPowersBot T.R)
  alg := T.alg
  compatible := by
    obtain ⟨δ, hδ⟩ := T.extends_pd
    generalize hI : A.ideal.map (algebraMap A T.R) = J at δ hδ
    have heq : (⊥ : Ideal T.R) + A.ideal.map (algebraMap A T.R) = J := by
      rw [Ideal.add_eq_sup, bot_sup_eq, hI]
    clear hI
    subst J
    exact ⟨δ, hδ, pdFromZero _ _ (RingHom.id T.R) rfl⟩
  augmentation := AlgHom.id _ _
  surjective := Function.surjective_id
  ker_eq := (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  bounded := ⟨1, 1, by
    dsimp only
    rw [PNat.one_coe, DividedPowers.pdFiltration_one]
    exact Submodule.smul_bot' _⟩

private theorem intBase_id_app (V U : intBase.X.Opens) (h : U ≤ V) :
    intBase.f.appLE V U h = intBase.X.presheaf.map (homOfLE h).op := by
  change (𝟙 intBase.X : intBase.X ⟶ intBase.X).app V ≫
    intBase.X.presheaf.map (homOfLE h).op = _
  rw [Scheme.Hom.id_app]
  exact Category.id_comp _

private instance intBase_affine : IsAffine intBase.S.scheme :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of ℤ)))

private instance intBase_affineX : IsAffine intBase.X :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of ℤ)))

private def intTopChart : Chart intBase where
  V := ⟨⊤, isAffineOpen_top _⟩
  U := ⟨⊤, isAffineOpen_top _⟩
  over := le_top

private def intTerminal : Object intBase := ⟨intTopChart, identityThickening intTopChart.base⟩

private theorem intTerminal_algebraMap :
    algebraMap intTerminal.chart.A intTerminal.D.B = RingHom.id _ := by
  have h := (intBase_id_app ⊤ ⊤ le_top).trans (intBase.X.presheaf.map_id (op ⊤))
  exact congrArg CommRingCat.Hom.hom h

private def toIntTerminal (T : Object intBase) : T ⟶ intTerminal := by
  let r : intTerminal.D.B →+* T.D.B :=
    (algebraMap T.chart.A T.D.B).comp
      (intBase.X.presheaf.map (homOfLE (show T.chart.V.1 ≤ ⊤ from le_top)).op).hom
  refine ⟨le_top, le_top, r, pdFromZero _ _ r rfl, ?_, ?_⟩
  · intro a
    rw [intTerminal_algebraMap]
    rfl
  · intro b
    change T.D.augmentation (algebraMap T.chart.A T.D.B
        (intBase.X.presheaf.map (homOfLE le_top).op b)) =
      (intBase.X.presheaf.map (homOfLE le_top).op) b
    have h : intBase.X.presheaf.map (homOfLE (show T.chart.V.1 ≤ ⊤ from le_top)).op ≫
        intBase.f.appLE T.chart.V.1 T.chart.U.1 T.chart.over =
      intBase.X.presheaf.map (homOfLE (show T.chart.U.1 ≤ ⊤ from le_top)).op := by
      calc
        _ = intBase.X.presheaf.map (homOfLE (show T.chart.V.1 ≤ ⊤ from le_top)).op ≫
            intBase.X.presheaf.map (homOfLE (show T.chart.U.1 ≤ T.chart.V.1 from T.chart.over)).op :=
          congrArg (_ ≫ ·) (intBase_id_app T.chart.V.1 T.chart.U.1 T.chart.over)
        _ = _ := (intBase.X.presheaf.map_comp _ _).symm
    exact (T.D.augmentation.commutes
      (intBase.X.presheaf.map (homOfLE le_top).op b)).trans (ConcreteCategory.congr_hom h b)

private def intTerminal_isTerminal : IsTerminal intTerminal := by
  refine IsTerminal.ofUniqueHom toIntTerminal ?_
  intro T a
  apply Hom.ext
  ext b
  have h := a.base_comm b
  rw [intTerminal_algebraMap] at h
  exact h

private instance intBase_smooth : Smooth intBase.f :=
  inferInstanceAs (Smooth (𝟙 intBase.X))

private theorem unitCoefficients_nonzero (F : Crystal intBase)
    {conn : ZariskiConnection (SheafOfModules.unit intBase.X.ringCatSheaf)}
    (e : Association F (SheafOfModules.unit intBase.X.ringCatSheaf) conn) :
    ¬ IsZero (((coefficients intBase).obj F).obj (op intTerminal)) := by
  intro h
  let x : intBase.X := Classical.choice (inferInstanceAs (Nonempty (PrimeSpectrum ℤ)))
  obtain ⟨c, hxc, _⟩ := framed_charts_cover (selfEmbedding intBase) x
  let f := toIntTerminal (c.level 0)
  have hcart : CartesianAt ((coefficients intBase).obj F) f := (coefficients_isCrystal F).2 f
  let m := ((ModuleCat.extendRestrictScalarsAdj f.ring).homEquiv _ _).symm
    (((coefficients intBase).obj F).map f.op)
  have : IsIso m := hcart
  have hz := ((ModuleCat.extendScalars f.ring).map_isZero h).of_iso (asIso m).symm
  have := ModuleCat.isZero_iff_subsingleton.mp hz
  have hx : x ∈ Set.range c.U.2.fromSpec := c.U.2.range_fromSpec.symm ▸ hxc
  obtain ⟨q, _⟩ := hx
  have := q.nontrivial
  apply one_ne_zero (α := Γ(intBase.X, c.U.1))
  exact (e.value c).symm.injective (Subsingleton.elim _ _)

private theorem fieldSpectrumDimension (K : Type*) [Field K] :
    topologicalKrullDim (PrimeSpectrum K) = 0 := by
  have h (Z : IrreducibleCloseds (PrimeSpectrum K)) : Z.carrier = Set.univ := by
    obtain ⟨x, hx⟩ := Z.isIrreducible'.nonempty
    exact Set.eq_univ_of_forall fun y ↦ (Subsingleton.elim x y) ▸ hx
  have : Subsingleton (IrreducibleCloseds (PrimeSpectrum K)) :=
    ⟨fun U V ↦ IrreducibleCloseds.ext ((h U).trans (h V).symm)⟩
  have hsingleton : ({default} : Set (PrimeSpectrum K)) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim x default)
  have : Nonempty (IrreducibleCloseds (PrimeSpectrum K)) :=
    ⟨⟨Set.univ, hsingleton ▸ isIrreducible_singleton, isClosed_univ⟩⟩
  exact Order.krullDim_eq_zero

private theorem pointFiberDim (t : intBase.X) : topologicalKrullDim (intBase.f.fiber t) = 0 := by
  let f := intBase.f.fiberToSpecResidueField t
  have : IsIso f := inferInstanceAs (IsIso (pullback.snd (𝟙 intBase.X) (intBase.X.fromSpecResidueField t)))
  let e := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso f))
  exact e.isHomeomorph.topologicalKrullDim_eq.trans
    (fieldSpectrumDimension (intBase.X.residueField t))

private theorem intCrisH0_nonzero (F : Crystal intBase)
    {conn : ZariskiConnection (SheafOfModules.unit intBase.X.ringCatSheaf)}
    (assoc : Association F (SheafOfModules.unit intBase.X.ringCatSheaf) conn) :
    ¬ IsZero ((DerivedCategory.Plus.homologyFunctor _ 0).obj
      ((crystallineSections intBase).obj F)) := by
  let P := sheafToPresheaf (zariski intBase) AddCommGrpCat.{1} ⋙ lim
  let A := (abelianCoefficients intBase).obj F
  let e := (P.rightDerivedZeroIsoSelf.app A).symm ≪≫
    (Stacks.DerivedIndexing.rightDerivedIso P 0).app A
  intro h
  have hz : IsZero (limit A.obj) := h.of_iso e
  let iso := IsLimit.conePointUniqueUpToIso
    (limitOfDiagramInitial (initialOpOfTerminal intTerminal_isTerminal) A.obj) (limit.isLimit A.obj)
  have hs := AddCommGrpCat.isZero_iff_subsingleton.mp (hz.of_iso iso)
  apply unitCoefficients_nonzero F assoc
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y ↦
    ULift.up_injective (@Subsingleton.elim _ hs (ULift.up x) (ULift.up y))⟩

end

/-- Joint witness for the smooth proper clause of GB Corollary 6.2.4.
The identity on the integral base has fibre dimension zero, and its regular
crystal has nonzero degree-zero cohomology. -/
theorem integral_point_witness :
    ∃ (H : Situation.{0}) (s : H.S.scheme ≅ Spec (CommRingCat.of ℤ)),
      H.S.ideal = ⊥ ∧ IsIso H.f ∧ IsProper H.f ∧ IsAffine H.S.scheme ∧
      IsNoetherianRing Γ(H.S.scheme, ⊤) ∧
      (∀ t : H.S.scheme, topologicalKrullDim (H.f.fiber t) = 0) ∧
      ∃ h : Smooth H.f, letI := h
      let M := SheafOfModules.unit H.X.ringCatSheaf
      M.IsQuasicoherent ∧ (∀ U : H.X.affineOpens, Module.Finite Γ(H.X, U.1) (M.val.obj (op U.1))) ∧
      ∃ (F : Crystal H) (conn : ZariskiConnection M), QuasiNilpotent M conn ∧ Integrable conn ∧ Nonempty (TwistedDeRham conn) ∧
        Nonempty (Association F M conn) ∧
        ¬ IsZero ((DerivedCategory.Plus.homologyFunctor _ 0).obj ((crystallineSections H).obj F)) := by
  let R := CommRingCat.of ℤ
  let M := SheafOfModules.unit intBase.X.ringCatSheaf
  have hM : M.IsQuasicoherent :=
    (isQuasicoherent_iff_isIso_fromTildeΓ
      (SheafOfModules.unit (Spec R).ringCatSheaf)).mpr inferInstance
  obtain ⟨conn, hi, hqn, _⟩ := regularConnection_exists intBase
  obtain ⟨F, ⟨assoc⟩⟩ := associatedCrystal_exists M hM conn hqn hi
  refine ⟨intBase, Iso.refl _, rfl, ?_, ?_, intBase_affine, ?_, pointFiberDim,
    intBase_smooth, hM, ?_, F, conn, hqn, hi, twistedDeRham_exists M hM conn hi,
    ⟨assoc⟩, intCrisH0_nonzero F assoc⟩
  · exact inferInstanceAs (IsIso (𝟙 (Spec R)))
  · exact inferInstanceAs (IsProper (𝟙 (Spec R)))
  · exact isNoetherianRing_of_ringEquiv ℤ (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  · intro U
    exact inferInstanceAs (Module.Finite Γ(intBase.X, U.1) Γ(intBase.X, U.1))

section

private theorem intTop_algebraMap :
    algebraMap intTopChart.A intTopChart.base.R = RingHom.id _ :=
  congrArg CommRingCat.Hom.hom
    ((intBase_id_app ⊤ ⊤ le_top).trans (intBase.X.presheaf.map_id (op ⊤)))

private def originPresentation : CrystalPresentation intTopChart.base where
  P := Polynomial intTopChart.A
  smooth := ⟨inferInstanceAs (Algebra.FormallySmooth intTopChart.A (Polynomial intTopChart.A)),
    inferInstanceAs (Algebra.FinitePresentation intTopChart.A (Polynomial intTopChart.A))⟩
  π := Polynomial.aeval (0 : intTopChart.base.R)
  surjective := fun x ↦ ⟨Polynomial.C (show intTopChart.A from x),
    (Polynomial.aeval_C _ _).trans (RingHom.congr_fun intTop_algebraMap _)⟩

private instance intTop_finiteType : Algebra.FiniteType intTopChart.A intTopChart.base.R :=
  Algebra.FiniteType.of_surjective originPresentation.π originPresentation.surjective

private def originChart : EmbeddedChart originEmbedding := by
  let e : intTopChart.A ≃+* ℤ := (Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv
  let a := Spec.map (CommRingCat.ofHom (Polynomial.mapEquiv e.symm).toRingHom)
  have hiso : IsIso (CommRingCat.ofHom (Polynomial.mapEquiv e.symm).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (Polynomial.mapEquiv e.symm).bijective
  have : IsIso a := inferInstanceAs (IsIso (Spec.map _))
  have hopen : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom (Polynomial.mapEquiv e.symm).toRingHom)))
  have hs : intTopChart.U.2.fromSpec = Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv :=
    IsAffineOpen.fromSpec_top.trans (Scheme.isoSpec_Spec_inv _)
  let q := CommRingCat.ofHom (Polynomial.mapEquiv e.symm).toRingHom
  let t := (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv
  let π₀ := CommRingCat.ofHom (Polynomial.aeval (R := intTopChart.A) (0 : intTopChart.base.R)).toRingHom
  let π : CommRingCat.of (Polynomial intTopChart.A) ⟶ Γ(Spec (CommRingCat.of ℤ), ⊤) := π₀
  let ε := CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ))
  let i := CommRingCat.ofHom (Polynomial.C (R := ℤ))
  let i' := CommRingCat.ofHom (Polynomial.C (R := intTopChart.A))
  have hc : i ≫ q = t ≫ i' := CommRingCat.hom_ext (RingHom.ext fun _ ↦ Polynomial.map_C _)
  have heval : q ≫ π = ε ≫ t := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro n
      change Polynomial.aeval (0 : intTopChart.base.R) (Polynomial.map e.symm.toRingHom (Polynomial.C n)) =
        e.symm ((Polynomial.C n).eval 0)
      rw [Polynomial.map_C, Polynomial.aeval_C, intTop_algebraMap, Polynomial.eval_C]
      rfl
    · change Polynomial.aeval (0 : intTopChart.base.R) (Polynomial.map e.symm.toRingHom Polynomial.X) =
        e.symm (Polynomial.X.eval (0 : ℤ))
      rw [Polynomial.map_X, Polynomial.aeval_X, Polynomial.eval_X, map_zero]
      rfl
  have hbase : a ≫ Spec.map i = Spec.map i' ≫ Spec.map t :=
    (Spec.map_comp i q).symm.trans ((congrArg Spec.map hc).trans (Spec.map_comp t i'))
  have : IsIso t := inferInstanceAs (IsIso (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv)
  have : IsIso q := hiso
  have hsquare : IsPullback (Spec.map π) (Spec.map t) (Spec.map q) (Spec.map ε) :=
    IsPullback.of_vert_isIso ⟨(Spec.map_comp q π).symm.trans
      ((congrArg Spec.map heval).trans (Spec.map_comp ε t))⟩
  refine {
    toChart := intTopChart
    P := originPresentation
    ambient := a
    ambientOpen := hopen
    overBase := ?_
    square := ?_ }
  · exact hbase.trans (congrArg (Spec.map i' ≫ ·) hs.symm)
  · exact hs.symm ▸ hsquare

private def originFrame : originPresentation.Frame := by
  let R := intTopChart.A
  let e := MvPolynomial.uniqueAlgEquiv R (Fin 1)
  let f := MvPolynomial.aeval (R := R) (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial R))
  have he : e.toAlgHom = f := by
    apply MvPolynomial.algHom_ext
    intro i
    show e (MvPolynomial.X i) = f (MvPolynomial.X i)
    rw [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.aeval_X, MvPolynomial.eval₂_X]
  refine ⟨1, fun _ ↦ Polynomial.X, ?_⟩
  let := f.toRingHom.toAlgebra
  let iso : MvPolynomial (Fin 1) R ≃ₐ[MvPolynomial (Fin 1) R] Polynomial R :=
    AlgEquiv.ofCommutes e.toRingEquiv (AlgHom.congr_fun he)
  exact (Algebra.Etale.of_equiv iso : @Algebra.Etale _ _ _ _ f.toRingHom.toAlgebra)

private theorem originParameter_first :
    originPresentation.parameterMap 0 Polynomial.X = 0 := by
  let T := originPresentation
  have hx : Polynomial.X ∈ RingHom.ker T.π.toRingHom := Polynomial.aeval_X _
  have hm := T.envelope.carries (Ideal.mem_map_of_mem T.envelope.map hx)
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change T.envelope.map Polynomial.X ∈ ((1 : ℕ).factorial : T.envelope.object) • T.envelope.object.dividedPowers.pdFiltration 1
  rwa [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]

/-- Evaluation of the parameter at two in the square-zero PD ideal of
the integers modulo four detects its class at precision two. -/
private theorem originParameter_second :
    originPresentation.parameterMap 1 Polynomial.X ≠ 0 := by
  classical
  let T := originPresentation
  let A := intTopChart.A
  let I := RingHom.ker T.π.toRingHom
  let J : Ideal (ZMod 4) := Ideal.span {2}
  have hJ : J ^ 2 = 0 := by
    rw [Ideal.span_singleton_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, Ideal.span_singleton_zero]
    rfl
  let B := DividedPowerRing.of (ZMod 4) J (DividedPowers.OfSquareZero.dividedPowers hJ)
  let e := (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom.hom
  let z : A →+* ZMod 4 := (Int.castRingHom (ZMod 4)).comp e
  let v := Polynomial.eval₂RingHom z 2
  have hi : I ≤ Ideal.span {Polynomial.X} := by
    change ∀ ⦃p : Polynomial A⦄, _ → p ∈ Ideal.span {Polynomial.X}
    intro p hp
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_aeval_zero,
      Polynomial.coe_aeval_eq_eval]
    change Polynomial.aeval (0 : intTopChart.base.R) p = 0 at hp
    rw [Polynomial.aeval_def, intTop_algebraMap] at hp
    exact hp
  have hc : I.map v ≤ B.ideal := by
    refine (Ideal.map_mono hi).trans ?_
    change (Ideal.span {Polynomial.X}).map v ≤ J
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {Polynomial.eval₂ z 2 Polynomial.X} ≤ J
    rw [Polynomial.eval₂_X]
  have hA : A.ideal = ⊥ := SheafOfModules.Submodule.bot_obj _ _
  let b := v.comp (algebraMap A T.P)
  have hsum : B.ideal + A.ideal.map b = B.ideal := by rw [hA, Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  let V : CompatibleTarget A (algebraMap A T.P) I := {
    object := B
    map := v
    carries := hc
    compat := by
      change ∃ ε : DividedPowers (B.ideal + A.ideal.map b), A.dividedPowers.IsDPMorphism ε b ∧ B.dividedPowers.IsDPMorphism ε (RingHom.id B)
      rw [hsum]
      exact ⟨B.dividedPowers, pdFromZero _ _ _ hA, (DividedPowers.DPMorphism.id _).isDPMorphism⟩ }
  have hb : (2 : B) • B.dividedPowers.pdFiltration 2 = ⊥ := by
    apply le_bot_iff.mp
    refine (smul_mono_right (2 : B) (B.dividedPowers.pdFiltration_le_self (by decide : 2 ≠ 0))).trans ?_
    change (2 : ZMod 4) • J ≤ ⊥
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, ← pow_two J, hJ]
    exact le_rfl
  obtain ⟨g, hg, _⟩ := truncatedCompatibleEnvelope_existsUnique A _ I 2 2 V hb
  intro hx
  have he := RingHom.congr_fun hg.1 Polynomial.X
  change g (T.parameterMap 1 Polynomial.X) = v Polynomial.X at he
  exact (by decide : (2 : ZMod 4) ≠ 0) ((Polynomial.eval₂_X z 2).symm.trans
    (he.symm.trans ((congrArg g hx).trans g.map_zero)))

end

/-- Joint witness for the embedded case of GB (6.2.1). The origin in the
integral line has a parameter which vanishes at precision one and survives
at precision two on the same embedded chart. -/
theorem origin_witness :
    ∃ (H : Situation.{0}) (s : H.S.scheme ≅ Spec (CommRingCat.of ℤ)) (E : Embedding H)
      (y : E.Y ≅ Spec (CommRingCat.of (Polynomial ℤ))),
      H.S.ideal = ⊥ ∧ IsIso H.f ∧ E.g ≫ s.hom = y.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) ∧
      E.j ≫ y.hom = (H.f ≫ s.hom) ≫ Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ))) ∧
      ∃ (c : EmbeddedChart E) (q : c.P.Frame) (j : Fin q.dim),
        c.U.1 = ⊤ ∧ q.dim = 1 ∧ c.P.parameterMap 0 (q.coord j) = 0 ∧
        c.P.parameterMap 1 (q.coord j) ≠ 0 ∧
        ∃ D : TensorTower E, Nonempty (LinearRealization D (structureCrystal H)) := by
  obtain ⟨D⟩ := tensorTower_exists originEmbedding
  refine ⟨intBase, Iso.refl _, originEmbedding, Iso.refl _, rfl, inferInstanceAs (IsIso (𝟙 intBase.X)),
    ?_, ?_, originChart, originFrame, (0 : Fin 1), rfl, rfl, originParameter_first,
    originParameter_second, D, linearRealization_exists D _⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · let j := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)))
    exact (Category.comp_id j).trans (((Category.id_comp j).symm).trans
      (congrArg (· ≫ j) (Category.comp_id (𝟙 (Spec (CommRingCat.of ℤ)))).symm))

section

open Crystalline.DividedPowerScheme

private instance threePrime : Fact (Nat.Prime 3) := ⟨by decide⟩

private def threeRing : DividedPowerRing.{0} :=
  .of (PadicInt 3) (Ideal.span {(3 : PadicInt 3)}) (PadicInt.dividedPowers 3)

private theorem mapSpanNat {R S : Type*} [CommRing R] [CommRing S] (r : R →+* S) (n : ℕ) :
    (Ideal.span {(n : R)}).map r = Ideal.span {(n : S)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

private theorem threeBaseIdeal (V : (specDividedPowerScheme threeRing).scheme.affineOpens) :
    sectionIdeal _ (specDividedPowerScheme threeRing).ideal (op V.1) =
      Ideal.span {(3 : Γ((specDividedPowerScheme threeRing).scheme, V.1))} := by
  have h := specDividedPowerIdeal_affine threeRing V
  exact h.symm.trans (mapSpanNat (specSectionHom threeRing V.1) 3)

private theorem extendsOfKilled {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A}
    (δ : DividedPowers I) (f : A →+* B) (h : I ≤ RingHom.ker f) : δ.Extends f := by
  have he := (Ideal.map_eq_bot_iff_le_ker f).mpr h
  let ε : DividedPowers (I.map f) := he.symm ▸ dividedPowersBot B
  refine ⟨ε, ?_⟩
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨le_rfl, fun n hn x hx ↦ ?_⟩
  rw [RingHom.mem_ker.mp (h hx), ε.dpow_eval_zero hn,
    RingHom.mem_ker.mp (h (δ.dpow_mem hn hx))]

private def threePoint : Situation.{0} where
  S := specDividedPowerScheme threeRing
  X := Spec (CommRingCat.of (ZMod 3))
  f := Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := 3)))
  extends_pd V U h := by
    apply extendsOfKilled
    rw [threeBaseIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_ofNat]
    let b := DividedPowerRing.of (ZMod 3) ⊥ (dividedPowersBot (ZMod 3))
    exact (map_ofNat (specSectionHom b U.1) 3).symm.trans
      ((congrArg (specSectionHom b U.1) (ZMod.natCast_self 3)).trans (map_zero _))

private theorem specKernelTop {R S : CommRingCat.{0}} (f : R ⟶ S) :
    RingHom.ker (Spec.map f).appTop.hom =
      (RingHom.ker f.hom).map (Scheme.ΓSpecIso R).inv.hom := by
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  let e' := (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv
  have h : e'.toRingHom.comp (Spec.map f).appTop.hom = f.hom.comp e.toRingHom :=
    congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality f)
  rw [← RingHom.ker_equiv_comp _ e', h, ← RingHom.comap_ker]
  exact Ideal.comap_symm e.symm

private def threeLift : SmoothProperLift threePoint := by
  let R := CommRingCat.of (PadicInt 3)
  let X := Spec R
  let e := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have : IsDomain Γ(X, ⊤) := e.symm.injective.isDomain _
  have : CharZero Γ(X, ⊤) := ⟨fun m n he ↦ Nat.cast_injective (R := PadicInt 3)
    ((map_natCast e.symm m).symm.trans ((congrArg e.symm he).trans (map_natCast e.symm n)))⟩
  have : IsDiscreteValuationRing Γ(X, ⊤) := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have h : (IsLocalRing.maximalIdeal (PadicInt 3)).map e = IsLocalRing.maximalIdeal Γ(X, ⊤) :=
    IsLocalRing.map_ringEquiv_maximalIdeal e
  have h3 : (IsLocalRing.maximalIdeal (PadicInt 3)).map e = Ideal.span {(3 : Γ(X, ⊤))} := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact mapSpanNat e.toRingHom 3
  have hcomp : IsAdicComplete (IsLocalRing.maximalIdeal Γ(X, ⊤)) Γ(X, ⊤) :=
    h ▸ (IsAdicComplete.congr_ringEquiv (IsLocalRing.maximalIdeal (PadicInt 3)) e).mpr
      (inferInstance : IsAdicComplete (IsLocalRing.maximalIdeal (PadicInt 3)) (PadicInt 3))
  let j : Spec (CommRingCat.of (ZMod 3)) ⟶ X := Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := 3)))
  refine {
    Y := X
    j := j
    g := 𝟙 X
    over := Category.comp_id _
    closed := IsClosedImmersion.spec_of_surjective _ (ZMod.ringHom_surjective _)
    smooth := inferInstanceAs (Smooth (𝟙 X))
    p := 3
    prime := Nat.prime_three
    affine := inferInstanceAs (IsAffine X)
    domain := ‹IsDomain Γ(X, ⊤)›
    charZero := ‹CharZero Γ(X, ⊤)›
    dvr := ‹IsDiscreteValuationRing Γ(X, ⊤)›
    uniformizer := h.symm.trans h3
    complete := hcomp
    baseIdeal := threeBaseIdeal
    proper := inferInstanceAs (IsProper (𝟙 X))
    specialFibre := ?_ }
  intro V
  change j.ker.ideal V = _
  rw [Scheme.ker_of_isAffine, Scheme.IdealSheafData.ofIdealTop_ideal, specKernelTop]
  change ((RingHom.ker (PadicInt.toZMod (p := 3))).map e).map _ = _
  rw [PadicInt.ker_toZMod, h3, Ideal.map_span, Set.image_singleton, map_ofNat]
  rfl

private theorem regularLimit_nonzero {H : Situation.{0}} (T : Object H) [Nontrivial T.D.B] :
    ¬ IsZero (limit ((PresheafOfModules.unit (rings H)).presheaf ⋙ AddCommGrpCat.uliftFunctor.{1})) := by
  let P := (PresheafOfModules.unit (rings H)).presheaf ⋙ AddCommGrpCat.uliftFunctor.{1}
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget AddCommGrpCat.{1}) (limit.isLimit P))
  let unit : (P ⋙ forget _).sections := ⟨fun T ↦ ULift.up (1 : (rings H).obj T), fun f ↦
    congrArg ULift.up (PresheafOfModules.unit_map_one (rings H) f)⟩
  let zero : (P ⋙ forget _).sections := ⟨fun _ ↦ 0, fun f ↦ map_zero (P.map f).hom⟩
  intro hz
  have hs := AddCommGrpCat.isZero_iff_subsingleton.mp hz
  have he : unit = zero := e.symm.injective (@Subsingleton.elim _ hs _ _)
  exact one_ne_zero (α := T.D.B) (congrArg (fun v ↦ ((v : (P ⋙ forget _).sections).val (op T)).down) he)

private theorem threePointH0 (h : IsZero ((DerivedCategory.Plus.homologyFunctor _ 0).obj
    ((crystallineSections threePoint).obj (structureCrystal threePoint)))) : False := by
  let H := threePoint
  let F := structureCrystal H
  let P := sheafToPresheaf (zariski H) AddCommGrpCat.{1} ⋙ lim
  let A := (abelianCoefficients H).obj F
  let e := (P.rightDerivedZeroIsoSelf.app A).symm ≪≫ (Stacks.DerivedIndexing.rightDerivedIso P 0).app A
  have hz : IsZero (limit A.obj) := h.of_iso e
  change IsZero (limit (((coefficients H).obj (structureCrystal H)).presheaf ⋙ AddCommGrpCat.uliftFunctor.{1})) at hz
  rw [coefficients_structureCrystal] at hz
  let c : Chart H := ⟨⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (PadicInt 3)))⟩,
    ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (ZMod 3)))⟩, le_top⟩
  let T : Object H := ⟨c, identityThickening c.base⟩
  let r := (Scheme.ΓSpecIso (CommRingCat.of (ZMod 3))).hom.hom
  have : Nontrivial T.D.B := r.domain_nontrivial
  exact regularLimit_nonzero T hz

end

/-- Joint witness for GB Remark 6.3.6. The residue point in the base of
3-adic integers has a smooth proper identity lift. The completed ordinary
de Rham complex on its special fibre has nonzero degree-zero cohomology. -/
theorem threeAdic_point_witness :
    ∃ (H : Situation.{0}) (E : SmoothProperLift H), E.p = 3 ∧ IsIso E.g ∧
      Nonempty (H.X ≅ Spec (CommRingCat.of (ZMod 3))) ∧
      ∃ (conn : ZariskiConnection (H := E.toEmbedding.ambientSituation) (SheafOfModules.unit E.Y.ringCatSheaf)),
        (∀ (c : Chart E.toEmbedding.ambientSituation) (t : c.base.R),
          conn.nabla c t = (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R t) ∧
        ∃ K : TwistedDeRham conn,
        let res := TopCat.Sheaf.pullback AddCommGrpCat.{0} E.j.base
        ∃ P : AdicFormTower E.p ((res.mapHomologicalComplex upN).obj K.complex),
          ¬ IsZero ((DerivedCategory.Plus.homologyFunctor _ 0).obj ((zariskiSections H.X).obj (limit P.levels))) := by
  let E := threeLift
  let M := SheafOfModules.unit E.Y.ringCatSheaf
  let J := E.toEmbedding.ambientSituation
  have : Smooth J.f := E.toEmbedding.smooth
  have hM : M.IsQuasicoherent :=
    (isQuasicoherent_iff_isIso_fromTildeΓ
      (SheafOfModules.unit (Spec (CommRingCat.of (PadicInt 3))).ringCatSheaf)).mpr inferInstance
  obtain ⟨conn, hi, _, hd⟩ := regularConnection_exists J
  obtain ⟨K⟩ := twistedDeRham_exists (H := J) M hM conn hi
  let res := TopCat.Sheaf.pullback AddCommGrpCat.{0} E.j.base
  obtain ⟨P⟩ := adicFormTower_exists E.p ((res.mapHomologicalComplex upN).obj K.complex)
  obtain ⟨e⟩ := crisdR E conn hd K P
  refine ⟨threePoint, E, rfl, inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of (PadicInt 3))))),
    ⟨Iso.refl _⟩, conn, hd, K, P, fun hz ↦ ?_⟩
  exact threePointH0 (hz.of_iso ((DerivedCategory.Plus.homologyFunctor _ 0).mapIso e))


/-- Crystalline sections on a crystal use the underlying abelian presheaf
lifted one universe, placed in degree zero. -/
theorem crystallineSections_obj (H : Situation.{u}) (F : Crystal H) :
    (crystallineSections H).obj F =
      (sheafToPresheaf (zariski H) AddCommGrpCat.{u+1} ⋙ lim).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj ⟨_, lifted_isSheaf F⟩) := by rfl

end Masullo.GlobalCris
