module

public import Masullo.Foundations.ChartSite.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
public import TauCeti.RingTheory.Prismatic.Category
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Masullo.Foundations.PrismaticSite.Basic_Imports

/-!
# The ordinary relative prismatic site

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §§3–4.
The formal geometry is expressed levelwise, with precision `p^(n+1)`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite

attribute [local instance] HasDerivedCategory.standard

universe u

section CompleteFlatness

open TensorProduct

/-- Complete flatness of a module (BMS2 Def. 4.1 / BS §1.2): higher `Tor_n^A(M, A/I)` vanish and
`A/I ⊗_A M` is flat over `A/I`. Defined natively over Mathlib `Tor` to avoid cross-package
collisions with `StacksCore`. -/
@[expose] def IsCompletelyFlatModule (A : Type u) [CommRing A] (I : Ideal A)
    (M : ModuleCat.{u} A) : Prop :=
  (∀ n : ℕ, 0 < n →
      IsZero (((Tor (ModuleCat.{u} A) n).obj M).obj (ModuleCat.of A (A ⧸ I)))) ∧
    Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] M)

/-- Complete faithful flatness of a module (BS Def. 3.2(3)). -/
@[expose] def IsCompletelyFaithfullyFlatModule (A : Type u) [CommRing A] (I : Ideal A)
    (M : ModuleCat.{u} A) : Prop :=
  IsCompletelyFlatModule A I M ∧ Module.FaithfullyFlat (A ⧸ I) ((A ⧸ I) ⊗[A] M)

/-- A map of prisms `(A, I) → (B, J)` is faithfully flat (BS Def. 3.2(3)) when `B` is
`(p, I)`-completely faithfully flat over `A`. -/
@[expose] def IsFaithfullyFlat {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
    (f : Prism.Hom P Q) : Prop :=
  IsCompletelyFaithfullyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal)
    ((ModuleCat.restrictScalars f.toRingHom).obj (ModuleCat.of B B))

theorem isCompletelyFlatModule_of_flat {A : Type u} [CommRing A] {I : Ideal A}
    (M : ModuleCat.{u} A) [Module.Flat A M] : IsCompletelyFlatModule A I M := by
  refine ⟨fun n hn => ?_, inferInstance⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact isZero_Tor_succ_of_flat M (ModuleCat.of A (A ⧸ I)) k

theorem isCompletelyFaithfullyFlatModule_of_faithfullyFlat {A : Type u} [CommRing A] {I : Ideal A}
    (M : ModuleCat.{u} A) [Module.FaithfullyFlat A M] :
    IsCompletelyFaithfullyFlatModule A I M :=
  ⟨isCompletelyFlatModule_of_flat M, inferInstance⟩

end CompleteFlatness

/-- Paper: BS Definition 3.2, p. 28. Bounded p-power torsion in the prism quotient. -/
@[expose] def bounded (p : ℕ) [Fact p.Prime] : ObjectProperty (PrismCat.{u} p) :=
  fun P => P.prism.IsBounded

/-- Paper: BS Definition 4.1, p. 36. Both bases and tests are bounded prisms. -/
@[expose] def BP (p : ℕ) [Fact p.Prime] := (bounded.{u} p).FullSubcategory

variable {p : ℕ} [Fact p.Prime]

instance instCategoryBP : Category.{u} (BP.{u} p) :=
  inferInstanceAs (Category (bounded.{u} p).FullSubcategory)

variable (P : BP.{u} p)

local notation "A" => P.obj.carrier
local notation "R₀" => (A ⧸ P.obj.prism.ideal)

/-- The base scheme at precision `p^(n+1)`. -/
@[expose] def baseLevel (n : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (R₀ ⧸ (Ideal.span {(p : R₀)}) ^ (n + 1)))

/-- The closed immersion from one precision to the next. -/
@[expose] def baseStep (n : ℕ) : baseLevel P n ⟶ baseLevel P (n + 1) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
    (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))))

/-- The map from a reduction to the unreduced base. -/
@[expose] def baseMap (n : ℕ) : baseLevel P n ⟶ Spec (CommRingCat.of R₀) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))

theorem baseStep_comp (n : ℕ) : baseStep P n ≫ baseMap P (n + 1) = baseMap P n := by
  unfold baseStep baseMap
  erw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.factor_comp_mk]

/-- Paper: BS Definition 4.1, p. 36. A p-adic formal scheme over the residue base,
presented by its reductions. The Cartesian square includes compatibility of the
structure maps and determines the transition isomorphism over the smaller base. -/
structure PadicFormalTarget where
  level : ℕ → Scheme.{u}
  proj : ∀ n, level n ⟶ baseLevel P n
  step : ∀ n, level n ⟶ level (n + 1)
  cartesian : ∀ n, IsPullback (step n) (proj n) (proj (n + 1)) (baseStep P n)

namespace PadicFormalTarget

/-- The canonical base change isomorphism at each transition. -/
def transitionIso (X : PadicFormalTarget P) (n : ℕ) :
    X.level n ≅ pullback (X.proj (n + 1)) (baseStep P n) :=
  (X.cartesian n).isoPullback

theorem transitionIso_def (X : PadicFormalTarget P) (n : ℕ) :
    transitionIso P X n = (X.cartesian n).isoPullback := by rfl

/-- Completion of an arbitrary scheme over `Spec(A/I)` by ordinary base change. -/
@[expose] def ofScheme {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of R₀)) :
    PadicFormalTarget P where
  level n := pullback g (baseMap P n)
  proj n := pullback.snd _ _
  step n := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ baseStep P n)
    (by rw [Category.assoc, baseStep_comp, pullback.condition])
  cartesian n := by
    apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback g _)
    rw [pullback.lift_fst, baseStep_comp]
    exact IsPullback.of_hasPullback _ _

/-- The formal spectrum of a separated p-adically complete residue algebra.
Its levels are the base changes of its ordinary spectrum. -/
@[expose] def ofSpf (T : Type u) [CommRing T] [Algebra R₀ T]
    (_complete : IsAdicComplete (Ideal.span {(p : T)}) T) : PadicFormalTarget P :=
  ofScheme P (Spec.map (CommRingCat.ofHom (algebraMap R₀ T)))

variable {P}

/-- A morphism over the residue base, compatible at every precision. -/
@[ext] structure Hom (X Y : PadicFormalTarget P) where
  app : ∀ n, X.level n ⟶ Y.level n
  over : ∀ n, app n ≫ Y.proj n = X.proj n
  naturality : ∀ n, X.step n ≫ app (n + 1) = app n ≫ Y.step n

instance instCategoryTarget : Category.{u} (PadicFormalTarget P) where
  Hom := Hom
  id X := ⟨fun _ => 𝟙 _, fun _ => Category.id_comp _, fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩
  comp f g := ⟨fun n => f.app n ≫ g.app n,
    fun n => by rw [Category.assoc, g.over, f.over],
    fun n => by rw [← Category.assoc, f.naturality, Category.assoc, g.naturality, Category.assoc]⟩
  id_comp f := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := Hom.ext (funext fun _ => Category.assoc _ _ _)

end PadicFormalTarget

open PadicFormalTarget

variable (X : PadicFormalTarget P)

/-- A single complete affine presentation, including the maps over the base. -/
@[expose] def AffinePadic : Prop :=
  ∃ (T : CommAlgCat.{u} R₀) (h : IsAdicComplete (Ideal.span {(p : T)}) T),
    Nonempty (X ≅ ofSpf P T h)

/-- Paper: BS §1.2, p. 11, and §4, p. 36. Smooth reductions and local affine
presentations with discrete derived special fibre. Complete flatness tests the
higher Tor groups over the residue base, even when p is a zero divisor. -/
@[expose] def SmoothPadic : Prop :=
  (∀ n, Smooth (X.proj n)) ∧
  ∀ x : X.level 0, ∃ (T : CommAlgCat.{u} R₀) (h : IsAdicComplete (Ideal.span {(p : T)}) T)
      (i : ofSpf P T h ⟶ X),
    IsDerivedComplete (Ideal.span {(p : R₀)}) T ∧
    IsCompletelyFlatModule R₀ (Ideal.span {(p : R₀)}) (ModuleCat.of R₀ T) ∧
    (∀ n, IsOpenImmersion (i.app n)) ∧ x ∈ Set.range (i.app 0)

/-! ### Compatible points of bounded tests -/

section Tests

/-- Paper: BS Definition 4.1, p. 36. The ideal defining the nth test scheme. -/
@[expose] def testIdeal (n : ℕ) : Ideal A :=
  P.obj.prism.ideal ⊔ Ideal.span {(p : A)} ^ (n + 1)

/-- The ordinary spectrum of the quotient by `(I,p^(n+1))`. -/
@[expose] def testLevel (n : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (A ⧸ testIdeal P n))

/-- Reduction in the precision variable of a test. -/
@[expose] def testStep (n : ℕ) : testLevel P n ⟶ testLevel P (n + 1) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
    (show testIdeal P (n + 1) ≤ testIdeal P n from
      sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ _)) _)))

/-- Reduction by the joint ideal kills the indicated power on the residue base. -/
theorem killsPower (n : ℕ) :
    Ideal.span {(p : R₀)} ^ (n + 1) ≤ RingHom.ker
      (Ideal.Quotient.factor (show P.obj.prism.ideal ≤ testIdeal P n from le_sup_left)) := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
    map_pow, map_natCast]
  have h : (p : A) ^ (n + 1) ∈ testIdeal P n :=
    (show Ideal.span {(p : A)} ^ (n + 1) ≤ testIdeal P n from le_sup_right)
      (by rw [Ideal.span_singleton_pow]; exact Ideal.subset_span (Set.mem_singleton _))
  simpa only [map_pow, map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr h

/-- The map from the single quotient test to the iterated quotient base. -/
@[expose] def testProjection (n : ℕ) : testLevel P n ⟶ baseLevel P n :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift _
    (Ideal.Quotient.factor (show P.obj.prism.ideal ≤ testIdeal P n from le_sup_left))
    (fun _ hx => killsPower P n hx)))

/-- The two ways of reducing the base ring agree at successive precisions. -/
theorem testProjection_step (n : ℕ) :
    testStep P n ≫ testProjection P (n + 1) = testProjection P n ≫ baseStep P n := by
  unfold testStep testProjection baseStep
  erw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (Ideal.Quotient.ringHom_ext (Ideal.Quotient.ringHom_ext rfl))

variable {P} {Q R : BP.{u} p}

/-- Reduction of a prism map, contravariantly on spectra. -/
@[expose] def testMap (f : P ⟶ Q) (n : ℕ) : testLevel Q n ⟶ testLevel P n :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap (testIdeal Q n) f.hom.toRingHom
    (I := testIdeal P n) (Ideal.map_le_iff_le_comap.mp (by
      unfold testIdeal
      rw [Ideal.map_sup, f.hom.map_ideal_eq, Ideal.map_pow, Ideal.map_span,
        Set.image_singleton, map_natCast]))))

/-- An identity map of prisms acts trivially on the test schemes. -/
theorem testMap_id (P : BP.{u} p) (n : ℕ) : testMap (𝟙 P) n = 𝟙 _ := by
  unfold testMap
  erw [← Spec.map_id, ← CommRingCat.ofHom_id]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (Ideal.Quotient.ringHom_ext (by
    apply RingHom.ext
    intro x
    exact congrArg (Ideal.Quotient.mk _) (Prism.Hom.id_apply P.obj.prism x)))

/-- Composition of prism maps acts contravariantly on the test schemes. -/
theorem testMap_comp (f : P ⟶ Q) (g : Q ⟶ R) (n : ℕ) :
    testMap (f ≫ g) n = testMap g n ≫ testMap f n := by
  unfold testMap
  erw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (Ideal.Quotient.ringHom_ext (by
    apply RingHom.ext
    intro x
    exact congrArg (Ideal.Quotient.mk _) (Prism.Hom.comp_apply g.hom f.hom x)))

/-- Maps of prisms commute with the transition closed immersions. -/
theorem testMap_step (f : P ⟶ Q) (n : ℕ) :
    testStep Q n ≫ testMap f (n + 1) = testMap f n ≫ testStep P n := by
  unfold testStep testMap
  erw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (Ideal.Quotient.ringHom_ext rfl)

end Tests

/-- Paper: BS Definition 4.1, p. 36. Compatible maps from all reductions of
`Spf(B/J)` to `X`, over each corresponding reduction of the residue base. -/
@[ext] structure testPoint (T : Under P) where
  app : ∀ n, testLevel T.right n ⟶ X.level n
  over : ∀ n, app n ≫ X.proj n = testMap T.hom n ≫ testProjection P n
  naturality : ∀ n, testStep T.right n ≫ app (n + 1) = app n ≫ X.step n

/-- Paper: BS Remark 4.3, p. 37. A map of test rings acts on points by
precomposition with the induced map on spectra. -/
@[expose] def points : Under P ⥤ Type u where
  obj := testPoint P X
  map {T U} g := TypeCat.ofHom fun x =>
    ⟨fun n => testMap g.right n ≫ x.app n,
      fun n => by rw [Category.assoc, x.over, ← Category.assoc, ← testMap_comp, Under.w],
      fun n => by rw [← Category.assoc, testMap_step, Category.assoc, x.naturality,
        Category.assoc]⟩
  map_id T := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    apply testPoint.ext
    funext n
    exact (congrArg (· ≫ x.app n) (testMap_id T.right n)).trans (Category.id_comp _)
  map_comp {T U V} f g := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    apply testPoint.ext
    funext n
    exact (congrArg (· ≫ x.app n) (testMap_comp f.right g.right n)).trans (Category.assoc _ _ _)

/-- Paper: BS Definition 4.1, p. 36. The opposite of the category of pointed
tests, with homs raised to the universe of objects. -/
@[expose] def Site := (AsSmall.{u+1} (points P X).Elements)ᵒᵖ

instance instSmallCategorySite : SmallCategory (Site P X) :=
  inferInstanceAs (SmallCategory (AsSmall.{u+1} (points P X).Elements)ᵒᵖ)

/-- Forget the point, in the direction of ring maps. -/
@[expose] def toUnder : (Site P X)ᵒᵖ ⥤ Under P :=
  (opOpEquivalence (AsSmall.{u+1} (points P X).Elements)).functor ⋙
    AsSmall.down ⋙ Functor.Elements.π (points P X)

/-- Paper: BS Definition 4.1, p. 36, with Definition 3.2(3), p. 29.
The topology on unpointed tests generated by completely faithfully flat
singleton covers, tested at `(p,J)` in the source ring. -/
@[expose] def testTopology : GrothendieckTopology (Under P)ᵒᵖ :=
  sInf {J | ∀ (U : (Under P)ᵒᵖ) (S : Sieve U),
    (∃ (V : (Under P)ᵒᵖ) (f : V ⟶ U), S f ∧
      IsFaithfullyFlat f.unop.right.hom) → S ∈ J U}

/-! ### Topology on the category of elements -/

section Inherited

variable {C : Type (u+1)} [Category.{u} C] (F : C ⥤ Type u)

/-- Forget the element of the presheaf. -/
@[expose] def forgetPoint : (AsSmall.{u+1} F.Elements)ᵒᵖ ⥤ Cᵒᵖ :=
  (AsSmall.down ⋙ Functor.Elements.π F).op

/-- Two ways of pulling the point to a common test agree over a commutative triangle. -/
theorem lift_relation {U V W : (AsSmall.{u+1} F.Elements)ᵒᵖ}
    (a : V ⟶ U) (b : W ⟶ U) {T : Cᵒᵖ} (k : T ⟶ (forgetPoint F).obj V)
    (l : T ⟶ (forgetPoint F).obj W)
    (h : k ≫ (forgetPoint F).map a = l ≫ (forgetPoint F).map b) :
    F.map k.unop (ULift.down V.unop).val = F.map l.unop (ULift.down W.unop).val := by
  have e : a.unop.down.hom ≫ k.unop = b.unop.down.hom ≫ l.unop :=
    congrArg Quiver.Hom.unop h
  have q := congrArg (fun t => F.map t (ULift.down U.unop).val) e
  exact (congrArg (fun x => F.map k.unop x) a.unop.down.map_val.symm).trans
    ((F.map_comp_apply _ _ _).symm.trans (q.trans ((F.map_comp_apply _ _ _).trans
      (congrArg (fun x => F.map l.unop x) b.unop.down.map_val))))

theorem pushforward_pullback {U V : (AsSmall.{u+1} F.Elements)ᵒᵖ}
    (S : Sieve U) (a : V ⟶ U) :
    (S.pullback a).functorPushforward (forgetPoint F) =
      (S.functorPushforward (forgetPoint F)).pullback ((forgetPoint F).map a) := by
  refine le_antisymm (Sieve.functorPushforward_pullback_le _ _ _) ?_
  rintro T k ⟨W, b, l, hb, h⟩
  let Z := op (AsSmall.up.{u,u+1,u+1}.obj
    (F.elementsMk T.unop (F.map k.unop (ULift.down V.unop).val)))
  let c : Z ⟶ V := Quiver.Hom.op (ULift.up (Functor.Elements.homMk k.unop rfl))
  let d : Z ⟶ W := Quiver.Hom.op (ULift.up (Functor.Elements.homMk l.unop
    (lift_relation F a b k l h).symm))
  have e : c ≫ a = d ≫ b := by
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Functor.Elements.hom_ext
    exact congrArg Quiver.Hom.unop h
  refine ⟨Z, c, 𝟙 _, ?_, (Category.id_comp k).symm⟩
  exact show S (c ≫ a) from e.symm ▸ S.downward_closed hb d

/-- Topology on elements inherited from a topology on the base. The proof
uses unique transport of points, without requiring pullbacks in the base. -/
@[expose] def onElements (J : GrothendieckTopology Cᵒᵖ) :
    GrothendieckTopology (AsSmall.{u+1} F.Elements)ᵒᵖ where
  sieves U := {S | S.functorPushforward (forgetPoint F) ∈ J ((forgetPoint F).obj U)}
  top_mem' U := J.covering_of_eq_top (Sieve.functorPushforward_top _ _)
  pullback_stable' _ _ S a h := by
    change (S.pullback a).functorPushforward _ ∈ J _
    rw [pushforward_pullback]
    exact J.pullback_stable _ h
  transitive' _ S h R hr := by
    refine J.transitive (S := S.functorPushforward (forgetPoint F)) h _ ?_
    rintro T k ⟨V, a, l, ha, rfl⟩
    rw [Sieve.pullback_comp, ← pushforward_pullback]
    exact J.pullback_stable l (hr ha)

/-- A sieve on a pointed object is recovered from the sieve it generates downstairs. -/
theorem recover_sieve {U : (AsSmall.{u+1} F.Elements)ᵒᵖ} (S : Sieve U) :
    (S.functorPushforward (forgetPoint F)).functorPullback (forgetPoint F) ≤ S := by
  rintro V a ⟨W, b, k, hb, e⟩
  have h := lift_relation F a b (𝟙 _) k ((Category.id_comp _).trans e)
  change F.map (𝟙 _) _ = _ at h
  erw [F.map_id_apply] at h
  let d : V ⟶ W := Quiver.Hom.op (ULift.up (Functor.Elements.homMk k.unop h.symm))
  have eq : a = d ≫ b := by
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Functor.Elements.hom_ext
    exact congrArg Quiver.Hom.unop e
  exact eq.symm ▸ S.downward_closed hb d

/-- Test coverage on the base after restriction along every pointed test. -/
@[expose] def atAllPoints (J : GrothendieckTopology (AsSmall.{u+1} F.Elements)ᵒᵖ) :
    GrothendieckTopology Cᵒᵖ where
  sieves U := {S | ∀ (D : (AsSmall.{u+1} F.Elements)ᵒᵖ) (g : (forgetPoint F).obj D ⟶ U),
    (S.pullback g).functorPullback (forgetPoint F) ∈ J D}
  top_mem' _ _ _ := J.top_mem _
  pullback_stable' U V S a h D g := by
    rw [← Sieve.pullback_comp]
    exact h D (g ≫ a)
  transitive' U S h R hr D g := by
    refine J.transitive (h D g) _ ?_
    intro V f hf
    rw [← Sieve.functorPullback_pullback, ← Sieve.pullback_comp]
    have e := hr (f := (forgetPoint F).map f ≫ g) hf V (𝟙 _)
    rwa [Sieve.pullback_id] at e

end Inherited

/-- Paper: BS Remark 4.3, p. 37. Inherit the topology generated by faithfully
flat prism maps from the site of unpointed tests. -/
@[expose] def flatTopology : GrothendieckTopology (Site P X) :=
  onElements (points P X) (testTopology P)

/-- Every sieve containing a faithfully flat arrow is covering. -/
theorem flat_cover {U V : Site P X} (S : Sieve U) (f : V ⟶ U) (hf : S f)
    (h : IsFaithfullyFlat (((toUnder P X).map f.op).right.hom)) :
    S ∈ flatTopology P X U := by
  apply (GrothendieckTopology.mem_sInf _ _).mpr
  intro J hJ
  exact hJ _ _ ⟨_, (forgetPoint (points P X)).map f,
    ⟨V, f, 𝟙 _, hf, (Category.id_comp _).symm⟩, h⟩

/-- Universal property of the topology generated by faithfully flat covers of
tests. A generator may be pulled back along any map from a pointed test. -/
theorem flatTopology_le_iff (J : GrothendieckTopology (Site P X)) :
    flatTopology P X ≤ J ↔
      ∀ {U V : (Under P)ᵒᵖ} (R : Sieve U) (a : V ⟶ U), R a →
        IsFaithfullyFlat a.unop.right.hom →
        ∀ (D : Site P X) (g : (forgetPoint (points P X)).obj D ⟶ U),
          (R.pullback g).functorPullback (forgetPoint (points P X)) ∈ J D := by
  constructor
  · intro le U V R a ha hflat D g
    apply le D
    have h : R ∈ testTopology P U := by
      apply (GrothendieckTopology.mem_sInf _ _).mpr
      exact fun K hK => hK _ _ ⟨V, a, ha, hflat⟩
    apply (testTopology P).superset_covering _ ((testTopology P).pullback_stable g h)
    intro T k hk
    let E := op (AsSmall.up.{u,u+1,u+1}.obj ((points P X).elementsMk T.unop
      ((points P X).map k.unop (ULift.down D.unop).val)))
    let f : E ⟶ D := Quiver.Hom.op (ULift.up (Functor.Elements.homMk k.unop rfl))
    exact ⟨E, f, 𝟙 _, hk, (Category.id_comp k).symm⟩
  · intro h U S hs
    have le : testTopology P ≤ atAllPoints (points P X) J := by
      apply sInf_le
      rintro T R ⟨V, a, ha, hflat⟩
      exact h R a ha hflat
    have H := le _ hs U (𝟙 _)
    rw [Sieve.pullback_id] at H
    exact J.superset_covering (recover_sieve (points P X) S) H

section ChangeTarget

variable {C : Type (u+1)} [Category.{u} C] {F G : C ⥤ Type u} (η : F ⟶ G)

/-- The map of categories of elements, in geometric variance. -/
@[expose] def onPoints : (AsSmall.{u+1} F.Elements)ᵒᵖ ⥤ (AsSmall.{u+1} G.Elements)ᵒᵖ :=
  (AsSmall.down ⋙ η.mapElements ⋙ AsSmall.up).op

/-- Lift a relation between two arrows after changing the point, up to isomorphism. -/
theorem lift_pair {U V W : (AsSmall.{u+1} F.Elements)ᵒᵖ}
    (a : V ⟶ U) (b : W ⟶ U) {T : (AsSmall.{u+1} G.Elements)ᵒᵖ}
    (k : T ⟶ (onPoints η).obj V) (l : T ⟶ (onPoints η).obj W)
    (h : k ≫ (onPoints η).map a = l ≫ (onPoints η).map b) :
    ∃ (Z : (AsSmall.{u+1} F.Elements)ᵒᵖ) (e : (onPoints η).obj Z ≅ T)
      (c : Z ⟶ V) (d : Z ⟶ W), c ≫ a = d ≫ b ∧
        (onPoints η).map c = e.hom ≫ k ∧ (onPoints η).map d = e.hom ≫ l := by
  let Z := op (AsSmall.up.{u,u+1,u+1}.obj
    (F.elementsMk _ (F.map k.unop.down.hom (ULift.down V.unop).val)))
  have e₀ : η.app _ (F.map k.unop.down.hom (ULift.down V.unop).val) =
      (ULift.down T.unop).val :=
    (η.naturality_apply _ _).trans k.unop.down.map_val
  let i : (ULift.down T.unop) ≅ η.mapElements.obj (ULift.down Z.unop) :=
    Functor.Elements.isoMk (Iso.refl _) (by
      exact (G.map_id_apply _ _).trans e₀.symm)
  let e : (onPoints η).obj Z ≅ T := (AsSmall.up.mapIso i).op
  have q := lift_relation F a b ((forgetPoint G).map k) ((forgetPoint G).map l)
    (congrArg ((forgetPoint G).map ·) h)
  let c : Z ⟶ V := Quiver.Hom.op (ULift.up (Functor.Elements.homMk k.unop.down.hom rfl))
  let d : Z ⟶ W := Quiver.Hom.op (ULift.up (Functor.Elements.homMk l.unop.down.hom q.symm))
  refine ⟨Z, e, c, d, ?_, ?_, ?_⟩
  · apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Functor.Elements.hom_ext
    exact congrArg (fun t => ((forgetPoint G).map t).unop) h
  · apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Functor.Elements.hom_ext
    exact (Category.comp_id k.unop.down.hom).symm
  · apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Functor.Elements.hom_ext
    exact (Category.comp_id l.unop.down.hom).symm

variable (J : GrothendieckTopology Cᵒᵖ)

instance instContinuousOnPoints : (onPoints η).IsContinuous (onElements F J) (onElements G J) := by
  apply Functor.isContinuous_of_coverPreserving
  · constructor
    intro ℱ U S x hx V W T k l a b ha hb h
    obtain ⟨Z, e, c, d, eq, hc, hd⟩ := lift_pair η a b k l h
    apply (ℱ.obj.mapIso e.op).toEquiv.injective
    have q := hx c d ha hb eq
    change ℱ.obj.map ((onPoints η).map c).op _ = ℱ.obj.map ((onPoints η).map d).op _ at q
    rw [hc, hd, op_comp, op_comp, Functor.map_comp, Functor.map_comp] at q
    exact q
  · constructor
    intro U S h
    change (S.functorPushforward (onPoints η)).functorPushforward (forgetPoint G) ∈ J _
    rw [← Sieve.functorPushforward_comp]
    exact h

instance instCocontinuousOnPoints :
    (onPoints η).IsCocontinuous (onElements F J) (onElements G J) where
  cover_lift {U S} h := by
    change (S.functorPullback (onPoints η)).functorPushforward (forgetPoint F) ∈ J _
    apply J.superset_covering _ (show S.functorPushforward (forgetPoint G) ∈ J _ from h)
    rintro T k ⟨V, a, l, ha, rfl⟩
    obtain ⟨Z, e, c, _, _, hc, _⟩ := lift_pair η (𝟙 U) (𝟙 U) a a rfl
    refine ⟨Z, c, l ≫ (forgetPoint G).map e.inv, ?_, ?_⟩
    · exact show S ((onPoints η).map c) from hc.symm ▸ S.downward_closed ha e.hom
    · change _ = _ ≫ (forgetPoint G).map ((onPoints η).map c)
      erw [hc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]

end ChangeTarget

/-! ### Structure sheaf and cohomology -/

section Coefficients

/-- Paper: BS Definition 4.1, p. 36. Use the structure map of the test as
the algebra structure on the entire prism ring. -/
@[expose] def underAlgebras : Under P ⥤ CommAlgCat.{u} A where
  obj T :=
    letI := T.hom.hom.toRingHom.toAlgebra
    CommAlgCat.of A T.right.obj.carrier
  map {T U} g :=
    letI := T.hom.hom.toRingHom.toAlgebra
    letI := U.hom.hom.toRingHom.toAlgebra
    CommAlgCat.ofHom
      { g.right.hom.toRingHom with
        commutes' := fun a => (Prism.Hom.comp_apply g.right.hom T.hom.hom a).symm.trans
          (congrArg (fun f : P ⟶ U.right => f.hom.toRingHom a) (Under.w g)) }
  map_id T := by
    apply ConcreteCategory.hom_ext
    exact Prism.Hom.id_apply T.right.obj.prism
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    exact Prism.Hom.comp_apply g.right.hom f.right.hom

/-- Paper: BS Definition 4.1, p. 36. The A-algebra presheaf of prism rings. -/
@[expose] def deltaRings : (Site P X)ᵒᵖ ⥤ CommAlgCat.{u} A :=
  toUnder P X ⋙ underAlgebras P

/-- The module coefficients on unpointed tests. -/
@[expose] def testModules : Under P ⥤ ModuleCat.{u+1} (ULift.{u+1} A) :=
  underAlgebras P ⋙ forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙
    forget₂ (AlgCat.{u} A) (ModuleCat.{u} A) ⋙
    ModuleCat.uliftFunctor.{u+1,u} A ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := A)).toRingHom

/-- The underlying module presheaf, raising the module universe and transporting
scalars along the ring equivalence from the lifted base. -/
@[expose] def deltaPre : (Site P X)ᵒᵖ ⥤ ModuleCat.{u+1} (ULift.{u+1} A) :=
  toUnder P X ⋙ testModules P

/-- Paper: BS Definition 4.1, p. 36. The additive structure sheaf.
Sheafification avoids assuming descent of the ring values here. -/
@[expose] def deltaO : Sheaf (flatTopology P X) (ModuleCat.{u+1} (ULift.{u+1} A)) :=
  (presheafToSheaf (flatTopology P X) _).obj (deltaPre P X)

/-- Derived sections of the degree-zero structure sheaf over the lifted base. -/
@[expose] def RGammaDeltaUp : DerivedCategory (ModuleCat.{u+1} (ULift.{u+1} A)) :=
  (DerivedCategory.Plus.ι (C := ModuleCat.{u+1} (ULift.{u+1} A))).obj
    ((derivedGlobalSections (ULift.{u+1} A) (flatTopology P X)).obj
      (DerivedCategory.Plus.Q.obj (inDegreeZero (deltaO P X))))

theorem RGammaDeltaUp_def : RGammaDeltaUp P X =
    (DerivedCategory.Plus.ι (C := ModuleCat.{u+1} (ULift.{u+1} A))).obj
      ((derivedGlobalSections (ULift.{u+1} A) (flatTopology P X)).obj
        (DerivedCategory.Plus.Q.obj (inDegreeZero (deltaO P X)))) := by rfl

/-- Paper: BS Theorem 1.8, p. 4. The underlying object of relative prismatic
cohomology in D(A), with the module universe retained. -/
@[expose] def RGammaDelta : DerivedCategory (ModuleCat.{u+1} A) :=
  (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv (R := A)).symm.toRingHom).mapDerivedCategory.obj (RGammaDeltaUp P X)

theorem RGammaDelta_def : RGammaDelta P X =
    (ModuleCat.restrictScalars.{u+1}
      (ULift.ringEquiv (R := A)).symm.toRingHom).mapDerivedCategory.obj (RGammaDeltaUp P X) :=
  by rfl

end Coefficients

section Functoriality

variable {P} {X Y Z : PadicFormalTarget P}

/-- Paper: BS Remark 4.3, p. 37. Postcompose a compatible point with a map
of towers. Smoothness is unnecessary for this map of presheaves. -/
@[expose] def pointMap (f : X ⟶ Y) : points P X ⟶ points P Y where
  app T := TypeCat.ofHom fun x =>
    ⟨fun n => x.app n ≫ f.app n,
      fun n => by rw [Category.assoc, f.over, x.over],
      fun n => by rw [← Category.assoc, x.naturality, Category.assoc, f.naturality,
        Category.assoc]⟩
  naturality T U g := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    exact testPoint.ext (funext fun n => Category.assoc (testMap g.right n) (x.app n) (f.app n))

/-- The functor from the prismatic site of X to that of Y. -/
@[expose] def siteMap (f : X ⟶ Y) : Site P X ⥤ Site P Y := onPoints (pointMap f)

instance instContinuousSiteMap (f : X ⟶ Y) :
    (siteMap f).IsContinuous (flatTopology P X) (flatTopology P Y) :=
  instContinuousOnPoints (pointMap f) (testTopology P)

instance instCocontinuousSiteMap (f : X ⟶ Y) :
    (siteMap f).IsCocontinuous (flatTopology P X) (flatTopology P Y) :=
  instCocontinuousOnPoints (pointMap f) (testTopology P)

theorem pointMap_id (X : PadicFormalTarget P) : pointMap (𝟙 X) = 𝟙 _ := by
  apply NatTrans.ext
  funext T
  apply TypeCat.Hom.ext
  apply TypeCat.Fun.ext
  funext x
  exact testPoint.ext (funext fun n => Category.comp_id (x.app n))

theorem pointMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pointMap (f ≫ g) = pointMap f ≫ pointMap g := by
  apply NatTrans.ext
  funext T
  apply TypeCat.Hom.ext
  apply TypeCat.Fun.ext
  funext x
  exact testPoint.ext (funext fun n => (Category.assoc (x.app n) (f.app n) (g.app n)).symm)

theorem siteMap_id (X : PadicFormalTarget P) : siteMap (𝟙 X) = 𝟭 _ := by
  unfold siteMap
  rw [pointMap_id]
  rfl

theorem siteMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    siteMap (f ≫ g) = siteMap f ⋙ siteMap g := by
  unfold siteMap
  rw [pointMap_comp]
  rfl

/-- Postcomposition leaves the entire algebra of each test unchanged. -/
theorem deltaRings_pullback (f : X ⟶ Y) : (siteMap f).op ⋙ deltaRings P Y = deltaRings P X :=
  by rfl

/-- The lifted module coefficients are unchanged by postcomposition of points. -/
theorem deltaPre_pullback (f : X ⟶ Y) : (siteMap f).op ⋙ deltaPre P Y = deltaPre P X :=
  by rfl

end Functoriality

/-! ### Restriction of derived sections -/

section Transfer

open DerivedCategory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ E) (G : D ⥤ E) (L : C ⥤ D) [F.Additive] [G.Additive] [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] (t : F ⟶ L ⋙ G)

theorem transfer_inverts : (CochainComplex.Plus.quasiIso C).IsInvertedBy
    (L.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus) := by
  intro K M f hf
  have : QuasiIso f.hom := hf
  have : IsIso (Plus.Q.map (L.mapCochainComplexPlus.map f)) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso D) _
      (inferInstance : QuasiIso ((L.mapHomologicalComplex (.up ℤ)).map f.hom))
  exact G.rightDerivedFunctorPlus.map_isIso _

/-- Restriction of compatible families followed by the derived unit. -/
@[expose] def beforeTransfer :
    F.mapCochainComplexPlus ⋙ Plus.Q ⟶
      L.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus :=
  Functor.whiskerRight t.mapCochainComplexPlus Plus.Q ≫
    Functor.whiskerLeft L.mapCochainComplexPlus G.rightDerivedFunctorPlusUnit

/-- Derive restriction along an exact functor by the universal property of RF. -/
@[expose] def transfer :
    Plus.Q ⋙ F.rightDerivedFunctorPlus ⟶
      L.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus :=
  let H := L.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus
  let e := Localization.fac H (transfer_inverts G L) Plus.Q
  Functor.whiskerLeft Plus.Q
    (F.rightDerivedFunctorPlus.rightDerivedDesc F.rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso C) (Localization.lift H (transfer_inverts G L) Plus.Q)
      (beforeTransfer F G L t ≫ e.inv)) ≫ e.hom

theorem transfer_unit (K : CochainComplex.Plus C) :
    F.rightDerivedFunctorPlusUnit.app K ≫ (transfer F G L t).app K =
      Plus.Q.map (t.mapCochainComplexPlus.app K) ≫
        G.rightDerivedFunctorPlusUnit.app (L.mapCochainComplexPlus.obj K) := by
  let H := L.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus
  let e := Localization.fac H (transfer_inverts G L) Plus.Q
  have q := F.rightDerivedFunctorPlus.rightDerived_fac F.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso C) _ (beforeTransfer F G L t ≫ e.inv)
  suffices F.rightDerivedFunctorPlusUnit ≫ transfer F G L t = beforeTransfer F G L t from
    congrArg (fun a => a.app K) this
  unfold transfer
  dsimp only
  rw [← Category.assoc, q, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Transport a coefficient morphism to the complexes concentrated in degree zero. -/
@[expose] def singleMap {M : C} {N : D} (v : L.obj M ⟶ N) :
    L.mapCochainComplexPlus.obj (inDegreeZero M) ⟶ inDegreeZero N :=
  ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app M ≫
    (CochainComplex.singleFunctor D 0).map v)

/-- The induced map on bounded below derived functors in degree-zero coefficients. -/
@[expose] def transferZero {M : C} {N : D} (v : L.obj M ⟶ N) :
    F.rightDerivedFunctorPlus.obj (Plus.Q.obj (inDegreeZero M)) ⟶
      G.rightDerivedFunctorPlus.obj (Plus.Q.obj (inDegreeZero N)) :=
  (transfer F G L t).app (inDegreeZero M) ≫
    G.rightDerivedFunctorPlus.map (Plus.Q.map (singleMap L v))

/-- The derived unit determines a transfer because it is invertible on injective models. -/
theorem transfer_ext {s t' : Plus.Q ⋙ F.rightDerivedFunctorPlus ⟶
    L.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus}
    (h : ∀ K, F.rightDerivedFunctorPlusUnit.app K ≫ s.app K =
      F.rightDerivedFunctorPlusUnit.app K ≫ t'.app K) : s = t' := by
  apply NatTrans.ext
  funext K
  obtain ⟨n, hn⟩ := K.property
  have : K.obj.IsStrictlyGE n := hn
  obtain ⟨I, -, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  have := transfer_inverts G L i hi
  rw [← cancel_mono ((L.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus).map i),
    ← s.naturality, ← t'.naturality, (cancel_epi
      (F.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj I))).mp
      (h _)]

theorem transferZero_id (M : C) : transferZero F F (𝟭 C) (𝟙 F) (𝟙 M) = 𝟙 _ := by
  have h : transfer F F (𝟭 C) (𝟙 F) = 𝟙 (Plus.Q ⋙ F.rightDerivedFunctorPlus) := by
    apply transfer_ext
    intro K
    rw [transfer_unit]
    change Plus.Q.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl
  have e : singleMap (𝟭 C) (𝟙 M) = 𝟙 (inDegreeZero M) := by
    apply ObjectProperty.hom_ext
    change (HomologicalComplex.singleMapHomologicalComplex (𝟭 C) (.up ℤ) 0).hom.app M ≫
      (CochainComplex.singleFunctor C 0).map (𝟙 M) = _
    erw [HomologicalComplex.singleMapHomologicalComplex_id_hom_app,
      CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  unfold transferZero
  erw [h, e, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

variable {B : Type*} [Category* B] [Abelian B] [EnoughInjectives B]
  (H : B ⥤ E) (U : D ⥤ B) [H.Additive] [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] (s : G ⟶ U ⋙ H)

theorem singleMap_comp {M : C} {N : D} {O : B} (v : L.obj M ⟶ N) (w : U.obj N ⟶ O) :
    singleMap (L ⋙ U) (M := M) (U.map v ≫ w) =
      U.mapCochainComplexPlus.map (singleMap L v) ≫ singleMap U w := by
  apply ObjectProperty.hom_ext
  let σ := HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0
  change (HomologicalComplex.singleMapHomologicalComplex (L ⋙ U) (.up ℤ) 0).hom.app M ≫
    (HomologicalComplex.single B (.up ℤ) 0).map (U.map v ≫ w) =
    (U.mapHomologicalComplex (.up ℤ)).map
      ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app M ≫
        (HomologicalComplex.single D (.up ℤ) 0).map v) ≫
      σ.hom.app N ≫ (HomologicalComplex.single B (.up ℤ) 0).map w
  have h := σ.hom.naturality v
  dsimp only [Functor.comp_map] at h
  rw [HomologicalComplex.singleMapHomologicalComplex_comp_hom_app,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc _ (σ.hom.app N), h, Category.assoc]
  exact Category.id_comp _

theorem transfer_comp :
    transfer F H (L ⋙ U) (t ≫ Functor.whiskerLeft L s) =
    transfer F G L t ≫ Functor.whiskerLeft L.mapCochainComplexPlus (transfer G H U s) := by
  apply transfer_ext
  intro K
  rw [transfer_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
    ← Category.assoc, transfer_unit, Category.assoc, transfer_unit, ← Category.assoc,
    ← Functor.map_comp]
  rfl

private theorem transfer_paste {K : Type*} [Category* K]
    {a b c c' d e : K} (f : a ⟶ b) (g : b ⟶ c) (i : c ⟶ d) (j : d ⟶ e)
    (g' : b ⟶ c') (i' : c' ⟶ d) (h : g' ≫ i' = g ≫ i) :
    (f ≫ g) ≫ i ≫ j = (f ≫ g') ≫ i' ≫ j := by
  rw [Category.assoc, Category.assoc, ← Category.assoc g, ← h, Category.assoc]

theorem transferZero_comp {M : C} {N : D} {O : B} (v : L.obj M ⟶ N) (w : U.obj N ⟶ O) :
    transferZero F H (L ⋙ U) (t ≫ Functor.whiskerLeft L s) (M := M) (U.map v ≫ w) =
    transferZero F G L t v ≫ transferZero G H U s w := by
  have h := (transfer G H U s).naturality (singleMap L v)
  dsimp only [Functor.comp_map] at h
  unfold transferZero
  rw [transfer_comp F G L t H U s, singleMap_comp L U v w, NatTrans.comp_app,
    Functor.whiskerLeft_app, Plus.Q.map_comp, H.rightDerivedFunctorPlus.map_comp]
  exact transfer_paste _ _ _ _ _ _ h

end Transfer

section Sections

variable {C : Type (u+1)} [Category.{u} C] {F G H : C ⥤ Type u}
  (J : GrothendieckTopology Cᵒᵖ) (R : Type (u+1)) [CommRing R] (η : F ⟶ G) (θ : G ⟶ H)

/-- Precompose sheaves along the map of elements induced by η. -/
@[expose] def restrictPoints :
    Sheaf (onElements G J) (ModuleCat.{u+1} R) ⥤ Sheaf (onElements F J) (ModuleCat.{u+1} R) :=
  (onPoints η).sheafPushforwardContinuous _ _ _

instance instAdditiveRestrictPoints : (restrictPoints J R η).Additive where
  map_add := by intros; rfl

instance instLeftExactRestrictPoints : PreservesFiniteLimits (restrictPoints J R η) := by
  let U := sheafToPresheaf (onElements F J) (ModuleCat.{u+1} R)
  have : ReflectsFiniteLimits U := reflectsFiniteLimits_of_reflectsIsomorphisms U
  have : PreservesFiniteLimits (restrictPoints J R η ⋙ U) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf (onElements G J) _ ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} R)).obj (onPoints η).op))
  exact preservesFiniteLimits_of_reflects_of_preserves _ U

instance instRightExactRestrictPoints : PreservesFiniteColimits (restrictPoints J R η) := by
  have : (restrictPoints J R η).IsLeftAdjoint :=
    ((onPoints η).sheafAdjunctionCocontinuous _ _ _).isLeftAdjoint
  infer_instance

/-- Restrict a compatible family to the pointed tests in the source. -/
@[expose] def restrictSections :
    globalSections R (onElements G J) ⟶
      restrictPoints J R η ⋙ globalSections R (onElements F J) where
  app M := limit.pre M.obj (onPoints η).op
  naturality M N f := by
    change lim.map f.hom ≫ limit.pre N.obj (onPoints η).op =
      limit.pre M.obj (onPoints η).op ≫ limMap (Functor.whiskerLeft _ f.hom)
    refine limit.hom_ext fun j => ?_
    rw [Category.assoc, Category.assoc, limit.pre_π, limMap_π, limit.pre_π_assoc,
      lim_map, limMap_π, Functor.whiskerLeft_app]

variable (D : C ⥤ ModuleCat.{u+1} R)

/-- The sheaf associated to coefficients depending only on the underlying test. -/
@[expose] def onTests (F : C ⥤ Type u) : Sheaf (onElements F J) (ModuleCat.{u+1} R) :=
  (presheafToSheaf (onElements F J) _).obj ((forgetPoint F).leftOp ⋙ D)

/-- Restriction commutes with sheafification for this change of target. -/
@[expose] def restrictCoefficients :
    (restrictPoints J R η).obj (onTests J R D G) ≅ onTests J R D F :=
  ((onPoints η).pushforwardContinuousSheafificationCompatibility _ _ _).symm.app
    ((forgetPoint G).leftOp ⋙ D)

/-- The induced pullback on derived sections of the sheafified coefficients. -/
@[expose] def pullSections :
    (derivedGlobalSections R (onElements G J)).obj
        (DerivedCategory.Plus.Q.obj (inDegreeZero (onTests J R D G))) ⟶
      (derivedGlobalSections R (onElements F J)).obj
        (DerivedCategory.Plus.Q.obj (inDegreeZero (onTests J R D F))) :=
  transferZero _ _ (restrictPoints J R η) (restrictSections J R η)
    (restrictCoefficients J R η D).hom

theorem restrictCoefficients_unit :
    toSheafify (onElements F J) ((forgetPoint F).leftOp ⋙ D) ≫
      (restrictCoefficients J R η D).inv.hom =
    Functor.whiskerLeft (onPoints η).op
      (toSheafify (onElements G J) ((forgetPoint G).leftOp ⋙ D)) :=
  (onPoints η).toSheafify_pullbackSheafificationCompatibility _ _ _ _

theorem restrictCoefficients_comp :
    (restrictCoefficients J R (η ≫ θ) D).hom =
      (restrictPoints J R η).map (restrictCoefficients J R θ D).hom ≫
        (restrictCoefficients J R η D).hom := by
  let b := (restrictPoints J R η).mapIso (restrictCoefficients J R θ D) ≪≫
    restrictCoefficients J R η D
  suffices (restrictCoefficients J R (η ≫ θ) D).symm = b.symm from
    congrArg Iso.inv this
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply sheafify_hom_ext _ _ _
    ((restrictPoints J R η).obj ((restrictPoints J R θ).obj (onTests J R D H))).property
  change _ ≫ (restrictCoefficients J R (η ≫ θ) D).inv.hom =
    _ ≫ (restrictCoefficients J R η D).inv.hom ≫
      Functor.whiskerLeft (onPoints η).op (restrictCoefficients J R θ D).inv.hom
  refine (restrictCoefficients_unit J R (η ≫ θ) D).trans (Eq.symm ?_)
  erw [← Category.assoc, restrictCoefficients_unit J R η D]
  exact (Functor.whiskerLeft_comp _ _ _).symm.trans
    (congrArg (Functor.whiskerLeft (onPoints η).op) (restrictCoefficients_unit J R θ D))

theorem pullSections_comp :
    pullSections J R (η ≫ θ) D = pullSections J R θ D ≫ pullSections J R η D := by
  have e : restrictSections J R (η ≫ θ) =
      restrictSections J R θ ≫ Functor.whiskerLeft (restrictPoints J R θ)
        (restrictSections J R η) :=
    NatTrans.ext (funext fun M => (limit.pre_pre M.obj (onPoints θ).op (onPoints η).op).symm)
  unfold pullSections
  rw [e, restrictCoefficients_comp]
  exact transferZero_comp _ _ _ _ _ _ _ _ _

theorem pullSections_id (F : C ⥤ Type u) : pullSections J R (𝟙 F) D = 𝟙 _ := by
  have e : restrictSections J R (𝟙 F) = 𝟙 (globalSections R (onElements F J)) := by
    apply NatTrans.ext
    funext M
    change limit.pre M.obj (𝟭 _) = 𝟙 (limit M.obj)
    exact (limit.pre_id _).trans (lim.map_id M.obj)
  have h : (restrictCoefficients J R (𝟙 F) D).symm = Iso.refl (onTests J R D F) := by
    apply Iso.ext
    apply ObjectProperty.hom_ext
    apply sheafify_hom_ext _ _ _ (onTests J R D F).property
    exact (restrictCoefficients_unit J R (𝟙 F) D).trans (Category.comp_id _).symm
  have hh := congrArg Iso.inv h
  unfold pullSections
  change (restrictCoefficients J R (𝟙 F) D).hom = 𝟙 _ at hh
  rw [e, hh]
  exact transferZero_id _ _

end Sections

section DeltaPullback

variable {X Y Z : PadicFormalTarget P}

/-- The pullback isomorphism of the sheafified structure modules. -/
@[expose] def deltaOPullback (f : X ⟶ Y) :
    (restrictPoints (testTopology P) (ULift.{u+1} A) (pointMap f)).obj (deltaO P Y) ≅
      deltaO P X :=
  restrictCoefficients (testTopology P) _ (pointMap f) (testModules P)

/-- Paper: BS Remark 4.3, p. 37. Pullback on derived sections by restriction
to the pointed tests over X and the structure sheaf isomorphism. -/
@[expose] def deltaPullback (f : X ⟶ Y) : RGammaDelta P Y ⟶ RGammaDelta P X :=
  (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv (R := A)).symm.toRingHom).mapDerivedCategory.map
    (DerivedCategory.Plus.ι.map (pullSections (testTopology P) _ (pointMap f) (testModules P)))

/-- Pullback along the identity is the identity on derived sections. -/
theorem deltaPullback_id (X : PadicFormalTarget P) : deltaPullback P (𝟙 X) = 𝟙 _ := by
  unfold deltaPullback
  rw [pointMap_id, pullSections_id]
  exact (DerivedCategory.Plus.ι ⋙ (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv.{u,u+1} (R := A)).symm.toRingHom).mapDerivedCategory).map_id _

/-- Pullback reverses composition on derived sections. -/
theorem deltaPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    deltaPullback P (f ≫ g) = deltaPullback P g ≫ deltaPullback P f := by
  unfold deltaPullback
  rw [pointMap_comp, pullSections_comp]
  exact (DerivedCategory.Plus.ι ⋙ (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv.{u,u+1} (R := A)).symm.toRingHom).mapDerivedCategory).map_comp _ _

/-- Relative prismatic cohomology, contravariant in the formal target. -/
@[expose] def deltaFunctor : (PadicFormalTarget P)ᵒᵖ ⥤ DerivedCategory (ModuleCat.{u+1} A) where
  obj X := RGammaDelta P X.unop
  map f := deltaPullback P f.unop
  map_id X := deltaPullback_id P X.unop
  map_comp f g := deltaPullback_comp P g.unop f.unop

theorem deltaFunctor_obj (U : (PadicFormalTarget P)ᵒᵖ) :
    (deltaFunctor P).obj U = RGammaDelta P U.unop := by rfl

theorem deltaFunctor_map {U V : (PadicFormalTarget P)ᵒᵖ} (f : U ⟶ V) :
    (deltaFunctor P).map f = deltaPullback P f.unop := by rfl

end DeltaPullback

/-! ### Scalar restriction on derived sections -/

section Scalars

open Stacks.Cohomology

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  (R : Type u) [CommRing R] (σ : R →+* R)

local instance instEnoughAbPrism : EnoughInjectives (Sheaf J AddCommGrpCat.{u}) :=
  letI := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u} J AddCommGrpCat.{u}
  inferInstance

private theorem instGammaAddPrism : (Sheaf.Γ J AddCommGrpCat.{u}).Additive :=
  GlobalSections.additive_Γ.{u} J

attribute [local instance] instGammaAddPrism

private theorem abAcyclic (I : Sheaf J (ModuleCat.{u} R)) [Injective I] :
    (Sheaf.Γ J AddCommGrpCat.{u}).rightAcyclic
      ((sheafCompose J (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj I) := by
  -- Use the torsion-free resolving class of abelian sheaves (Stacks, Tag 03FD).
  refine GlobalSections.rightAcyclic_Γ_of_ext_eq_zero.{_,_,u} J _ fun n e =>
    ModuleSheafCohomology.ext_eq_zero_of_adjunction _ _
      (Sheaf.adjunction J (ModuleCat.extendScalarsFromIntAdj.{u} R))
      (fun M => ∀ V, Module.IsTorsionFree ℤ (M.obj.obj V))
      (fun f _ h => ModuleSheafCohomology.isTorsionFree_of_mono J f h)
      (ModuleSheafCohomology.exists_isTorsionFree_epi J) ?_ I n _
      (ModuleSheafCohomology.isTorsionFree_sheafify J _
        (fun _ => (Module.Flat.isTorsionFree : Module.IsTorsionFree ℤ (ULift.{u} ℤ)))) e
  intro S hS hfree
  have := hS.mono_f
  let L := ModuleCat.extendScalarsFromInt.{u} R
  have hmono (V : Cᵒᵖ) : Mono ((Functor.whiskerRight S.f.hom L).app V) := by
    let E := sheafToPresheaf J AddCommGrpCat.{u} ⋙ (evaluation _ _).obj V
    obtain ⟨he, hm⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp
      inferInstance S hS
    have : Module.IsTorsionFree ℤ (S.map E).X₃ := hfree V
    have : Mono (S.map E).f := hm
    exact ModuleCat.mono_extendScalarsFromInt_map R (S.map E) he
  have := NatTrans.mono_of_mono_app (Functor.whiskerRight S.f.hom L)
  exact Functor.map_mono (presheafToSheaf J _) (Functor.whiskerRight S.f.hom L)

private theorem forgetColimits :
    PreservesFiniteColimits (sheafCompose J (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})) := by
  let U := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let adj := (ModuleCat.restrictCoextendScalarsAdj.{u} (Int.castRingHom R)).comp
    (Adjunction.ofIsLeftAdjoint (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}))
  let e : Sheaf.composeAndSheafify J U ≅ sheafCompose J U :=
    Functor.isoWhiskerLeft (sheafCompose J U)
      (asIso (sheafificationAdjunction J AddCommGrpCat.{u}).counit)
  have := ((Sheaf.adjunction J adj).ofNatIsoLeft e).isLeftAdjoint
  infer_instance

/-- Restriction of scalars carries injective sheaves to sheaves acyclic for sections. -/
theorem twistAcyclic (I : Sheaf J (ModuleCat.{u} R)) (h : Injective I) :
    (globalSections R J).rightAcyclic
      ((sheafCompose J (ModuleCat.restrictScalars.{u} σ)).obj I) := by
  let V := sheafCompose J (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  let G := Sheaf.Γ J AddCommGrpCat.{u}
  have : V.IsRightAdjoint :=
    (Sheaf.adjunction J (ModuleCat.extendScalarsFromIntAdj.{u} R)).isRightAdjoint
  have : PreservesFiniteColimits V := forgetColimits J R
  refine (globalSections R J).le_rightAcyclic (fun M => G.rightAcyclic (V.obj M))
    (fun M => ⟨Injective.under M, abAcyclic J R _, Injective.ι M, inferInstance⟩)
    ?_ _ (abAcyclic J R I)
  intro L hL h₁ h₂
  obtain ⟨h₃, hm⟩ := (G.rightAcyclic_and_shortExact_map_of_shortExact (L.map V)
    (hL.map_of_exact V)).2.1 h₁ h₂
  let U := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let e : V ⋙ G ≅ globalSections R J ⋙ U :=
    Functor.isoWhiskerLeft V (Sheaf.ΓNatIsoLim J _) ≪≫
      Functor.isoWhiskerLeft (sheafToPresheaf J _) (preservesLimitNatIso U).symm
  exact ⟨h₃, ShortExact.reflects_shortExact_of_faithful U
    (ShortComplex.shortExact_of_iso (L.mapNatIso e) hm)⟩

local instance instTwistAdditivePrism :
    (sheafCompose J (ModuleCat.restrictScalars.{u} σ)).Additive where
  map_add := by intros; rfl

local instance instTwistLimitsPrism :
    PreservesFiniteLimits (sheafCompose J (ModuleCat.restrictScalars.{u} σ)) := by
  have := (Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj.{u} σ)).isRightAdjoint
  infer_instance

local instance instTwistColimitsPrism :
    PreservesFiniteColimits (sheafCompose J (ModuleCat.restrictScalars.{u} σ)) := by
  let U := ModuleCat.restrictScalars.{u} σ
  let e : Sheaf.composeAndSheafify J U ≅ sheafCompose J U :=
    Functor.isoWhiskerLeft (sheafCompose J U)
      (asIso (sheafificationAdjunction J (ModuleCat.{u} R)).counit)
  have := ((Sheaf.adjunction J (ModuleCat.restrictCoextendScalarsAdj.{u} σ)).ofNatIsoLeft e).isLeftAdjoint
  infer_instance

/-- Restrict scalars on the sheaf or on derived sections. The comparison
uses acyclicity after forgetting the action, so no flatness of σ is needed. -/
@[expose] def twistSections :
    (sheafCompose J (ModuleCat.restrictScalars.{u} σ)).mapDerivedCategoryPlus ⋙
      derivedGlobalSections R J ≅
    derivedGlobalSections R J ⋙ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus :=
  BoundedBelowComplexes.derivedBaseChangePlusIso _ (ModuleCat.restrictScalars.{u} σ)
    (globalSections R J) (globalSections R J)
    (Functor.isoWhiskerLeft (sheafToPresheaf J _)
      (preservesLimitNatIso (ModuleCat.restrictScalars σ)).symm) (twistAcyclic J R σ)

/-- Apply an exact functor to a degree-zero complex on the target of a map. -/
@[expose] def singleTwist {D : Type*} [Category* D] [Abelian D]
    (L : D ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    {M : D} (v : M ⟶ L.obj M) :
    DerivedCategory.Plus.Q.obj (inDegreeZero M) ⟶
      L.mapDerivedCategoryPlus.obj (DerivedCategory.Plus.Q.obj (inDegreeZero M)) :=
  ObjectProperty.homMk
    (DerivedCategory.Q.map ((CochainComplex.singleFunctor D 0).map v ≫
      (HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).inv.app M) ≫
      L.mapDerivedCategoryFactors.inv.app (inDegreeZero M).obj)

/-- The action on derived sections induced by a σ-semilinear map of sheaves. -/
@[expose] def twistedAction (M : Sheaf J (ModuleCat.{u} R))
    (v : M ⟶ (sheafCompose J (ModuleCat.restrictScalars.{u} σ)).obj M) :
    let K := DerivedCategory.Plus.ι.obj
      ((derivedGlobalSections R J).obj (DerivedCategory.Plus.Q.obj (inDegreeZero M)))
    K ⟶ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategory.obj K :=
  DerivedCategory.Plus.ι.map
    ((derivedGlobalSections R J).map
        (singleTwist (sheafCompose J (ModuleCat.restrictScalars σ)) v) ≫
      (twistSections J R σ).hom.app _)

end Scalars

/-! ### Semilinear Frobenius -/

section Frobenius

/-- The component of Frobenius at a test. Linearity into the twisted module
is precisely commutation of the structure map with Frobenius. -/
@[expose] def testFrob (T : Under P) :
    (testModules P).obj T ⟶
      (ModuleCat.restrictScalars.{u+1} (DeltaRing.frobenius p A).ulift.{u+1,u+1}).obj
        ((testModules P).obj T) :=
  ModuleCat.ofHom (X := (testModules P).obj T)
    (Y := (ModuleCat.restrictScalars.{u+1} (DeltaRing.frobenius p A).ulift.{u+1,u+1}).obj
        ((testModules P).obj T))
    { toFun := fun x => ULift.up (DeltaRing.frobenius p T.right.obj.carrier (ULift.down x))
      map_add' := fun x y => congrArg ULift.up (map_add (DeltaRing.frobenius p T.right.obj.carrier) _ _)
      map_smul' := fun a x => by
        apply ULift.ext
        change DeltaRing.frobenius p T.right.obj.carrier
          (T.hom.hom.toRingHom a.down * (ULift.down x : T.right.obj.carrier)) =
            T.hom.hom.toRingHom (DeltaRing.frobenius p A a.down) *
              DeltaRing.frobenius p T.right.obj.carrier (ULift.down x)
        rw [map_mul]
        exact congrArg (· * _) (T.hom.hom.map_frobenius a.down).symm }

/-- Frobenius is a natural semilinear transformation on the full prism rings.
There is no requirement that it preserve the test ideals. -/
@[expose] def deltaPreFrob : deltaPre P X ⟶
    deltaPre P X ⋙ ModuleCat.restrictScalars.{u+1} (DeltaRing.frobenius p A).ulift.{u+1,u+1} where
  app U := testFrob P ((toUnder P X).obj U)
  naturality U V f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg ULift.up
      (((toUnder P X).map f).right.hom.map_frobenius (ULift.down x)).symm

/-- The structure sheaf Frobenius, extended uniquely through sheafification. -/
@[expose] def deltaOFrob : deltaO P X ⟶
    (sheafCompose (flatTopology P X)
      (ModuleCat.restrictScalars.{u+1} (DeltaRing.frobenius p A).ulift.{u+1,u+1})).obj
      (deltaO P X) :=
  ObjectProperty.homMk (sheafifyLift (flatTopology P X)
    (deltaPreFrob P X ≫ Functor.whiskerRight (toSheafify (flatTopology P X) (deltaPre P X))
      (ModuleCat.restrictScalars.{u+1} (DeltaRing.frobenius p A).ulift.{u+1,u+1}))
    ((sheafCompose (flatTopology P X)
      (ModuleCat.restrictScalars.{u+1} (DeltaRing.frobenius p A).ulift.{u+1,u+1})).obj
      (deltaO P X)).property)

/-- Transport the Frobenius twist through the scalar equivalence. -/
@[expose] def twistLiftIso :
    (ModuleCat.restrictScalars.{u+1} (DeltaRing.frobenius p A).ulift.{u+1,u+1}).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := A)).symm.toRingHom).mapDerivedCategory ≅
    (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := A)).symm.toRingHom).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{u+1} (DeltaRing.frobenius p A)).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫ (Functor.mapDerivedCategoryCompIso
    (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := A)).symm.toRingHom)
    (ModuleCat.restrictScalars.{u+1} (DeltaRing.frobenius p A))).symm

/-- Paper: BS Theorem 1.8, p. 4. The φ_A-semilinear endomorphism of the
underlying derived module induced by prism Frobenius. -/
def deltaFrob : RGammaDelta P X ⟶
    (ModuleCat.restrictScalars.{u+1} (DeltaRing.frobenius p A)).mapDerivedCategory.obj
      (RGammaDelta P X) :=
  (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv (R := A)).symm.toRingHom).mapDerivedCategory.map
      (twistedAction (flatTopology P X) _ (DeltaRing.frobenius p A).ulift
        (deltaO P X) (deltaOFrob P X)) ≫ (twistLiftIso P).hom.app (RGammaDeltaUp P X)

theorem deltaFrob_def : deltaFrob P X =
  (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv (R := A)).symm.toRingHom).mapDerivedCategory.map
      (twistedAction (flatTopology P X) _ (DeltaRing.frobenius p A).ulift
        (deltaO P X) (deltaOFrob P X)) ≫ (twistLiftIso P).hom.app (RGammaDeltaUp P X) := by rfl

end Frobenius

section Completeness

open scoped Pointwise

/-- Classical p-adic completeness of a bounded prism quotient. The surjection
from a finite free module onto the ideal replaces the chosen generator in
`boundedPrism_residue_complete` of the oriented case in Part II. -/
theorem residue_complete {T : Type u} [CommRing T] [DeltaRing p T]
    (Q : Prism p T) (hb : Q.IsBounded) :
    IsAdicComplete (Ideal.span {(p : T ⧸ Q.ideal)}) (T ⧸ Q.ideal) := by
  let K₀ := Ideal.span {(p : T)}
  let R := T ⧸ Q.ideal
  have hT : IsDerivedComplete K₀ T := Q.isDerivedComplete.of_le le_sup_left
  have hR : IsDerivedComplete K₀ R := by
    have := Q.invertible
    obtain ⟨n, S, ⟨e⟩⟩ := Module.Finite.exists_fin_quot_equiv T Q.ideal
    let g := e.toLinearMap.comp S.mkQ
    have hg : Function.Surjective g := e.surjective.comp S.mkQ_surjective
    have H : IsDerivedComplete K₀ (Fin n → T) := IsDerivedComplete.pi (fun _ => hT)
    have hc := H.quotient_range hT (Q.ideal.subtype.comp g)
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hg),
      Submodule.range_subtype] at hc
    exact hc
  obtain ⟨c, hc⟩ := Q.isBounded_iff.mp hb
  let K : Submodule T R := ⨅ n : ℕ, (p : T) ^ n • (⊤ : Submodule T R)
  have hK : K ≤ (p : T) • K := by
    intro a ha
    have div (n : ℕ) : ∃ b : R, (p : R) ^ (n+1) * b = a := by
      obtain ⟨b, _, he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
        ((Submodule.mem_iInf _).mp ha (n+1))
      exact ⟨b, by simpa only [Algebra.smul_def, map_pow, map_natCast] using he⟩
    obtain ⟨b, hb'⟩ := div c
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨(p : R) ^ c * b, (Submodule.mem_iInf _).mpr fun n => ?_, ?_⟩
    · obtain ⟨z, hz⟩ := div (c+n)
      have h : (p : R) ^ c * (b - (p : R) ^ n * z) = 0 := by
        apply hc _ ⟨c+1, ?_⟩
        rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_right_comm c 1 n, hz, hb', sub_self]
      rw [mul_sub, sub_eq_zero, ← mul_assoc, mul_comm _ ((p : R) ^ n), mul_assoc] at h
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨(p : R) ^ c * z, Submodule.mem_top, by rw [Algebra.smul_def, map_pow, map_natCast, h]⟩
    · rw [Algebra.smul_def, map_natCast, ← mul_assoc, ← pow_succ', hb']
  have hzero := hR.eq_bot_of_le_pointwise_smul (Ideal.mem_span_singleton_self _) hK
  have hdc : TauCeti.IsDerivedComplete (Ideal.span {(p : R)}) R := by
    apply TauCeti.isDerivedComplete_span_singleton_iff.mpr
    have h := TauCeti.isDerivedComplete_span_singleton_iff.mp hR
    convert h using 1
    ext x n
    simp only [TauCeti.telescope_apply, Algebra.smul_def, map_natCast]
  refine (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff
    (Submodule.fg_span_singleton _)).mpr ⟨hdc, ⟨fun x hx =>
      (Submodule.eq_bot_iff K).mp hzero x ?_⟩⟩
  refine (Submodule.mem_iInf _).mpr fun n => ?_
  have h : (p : R) ^ n ∣ x := by
    simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] using hx n
  obtain ⟨a, ha⟩ := h
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨a, Submodule.mem_top, by rw [Algebra.smul_def, map_pow, map_natCast, ha]⟩

end Completeness

/-! ### The residue base as a smooth affine target -/

/-- Paper: BS Remark 4.3, p. 37. The formal spectrum of the residue base. -/
@[expose] def baseTarget : PadicFormalTarget P :=
  ofSpf P R₀ (residue_complete P.obj.prism P.property)

instance instIsoBaseTargetProj (n : ℕ) : IsIso ((baseTarget P).proj n) := by
  refine (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap R₀ R₀)))
    (baseMap P n)).isIso_snd_of_isIso ?_
  change IsIso (Spec.map (𝟙 (CommRingCat.of R₀)))
  rw [Spec.map_id]
  infer_instance

/-- Every unpointed test has its canonical point on the residue base. -/
@[expose] def basePoint (T : Under P) : testPoint P (baseTarget P) T where
  app n := (testMap T.hom n ≫ testProjection P n) ≫ inv ((baseTarget P).proj n)
  over n := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  naturality n := by
    apply (cancel_mono ((baseTarget P).proj (n+1))).mp
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      ← Category.assoc, testMap_step, Category.assoc, testProjection_step,
      Category.assoc, ((baseTarget P).cartesian n).w,
      ← Category.assoc _ ((baseTarget P).proj n), Category.assoc _ (inv _),
      IsIso.inv_hom_id, Category.comp_id, Category.assoc]

/-- A point over the base is uniquely determined by its underlying test. -/
theorem basePoint_unique (T : Under P) (x : testPoint P (baseTarget P) T) :
    x = basePoint P T := by
  apply testPoint.ext
  funext n
  exact (cancel_mono ((baseTarget P).proj n)).mp ((x.over n).trans ((basePoint P T).over n).symm)

/-- The base is a smooth formal target, including the derived condition. -/
theorem baseTarget_smooth : SmoothPadic P (baseTarget P) := by
  refine ⟨fun _ => inferInstance, fun x => ?_⟩
  have h := residue_complete P.obj.prism P.property
  refine ⟨CommAlgCat.of R₀ R₀, h, 𝟙 (baseTarget P), IsDerivedComplete.of_isAdicComplete,
    isCompletelyFlatModule_of_flat (ModuleCat.of R₀ R₀), ?_, ⟨x, rfl⟩⟩
  exact fun n => IsOpenImmersion.of_isIso (𝟙 ((baseTarget P).level n))

/-- The base itself supplies a complete affine presentation. -/
theorem baseTarget_affine : AffinePadic P (baseTarget P) :=
  ⟨CommAlgCat.of R₀ R₀, residue_complete P.obj.prism P.property, ⟨Iso.refl _⟩⟩

/-- Joint witness. On the q-de Rham prism at 2 the smooth affine residue base
has a pointed test with nonzero residue and a Frobenius moving the section q.
In particular the semilinear map on presheaves is not forced to be the identity. -/
theorem nontrivial_example :
    ∃ (Q : BP.{0} 2) (Y : PadicFormalTarget Q),
      SmoothPadic Q Y ∧ AffinePadic Q Y ∧ Nontrivial (Q.obj.carrier ⧸ Q.obj.prism.ideal) ∧
      ∃ (U : (Site Q Y)ᵒᵖ) (x : (deltaPre Q Y).obj U),
        (deltaPreFrob Q Y).app U x ≠ x := by
  let := DeltaRing.qDeRham 2
  let Q : BP.{0} 2 := ⟨PrismCat.of (Prism.qDeRham 2), Prism.isBounded_qDeRham⟩
  refine ⟨Q, baseTarget Q, baseTarget_smooth Q, baseTarget_affine Q, ?_, ?_⟩
  · have : Nontrivial Q.obj.carrier := inferInstanceAs (Nontrivial (PowerSeries (PadicInt 2)))
    obtain ⟨m, hm⟩ := Ideal.exists_maximal Q.obj.carrier
    exact Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top hm.ne_top
      (Q.obj.prism.ideal_le_jacobson.trans (Ring.jacobson_le_of_isMaximal m)))
  · let T := Under.mk (𝟙 Q)
    let U : (Site Q (baseTarget Q))ᵒᵖ :=
      op (op (AsSmall.up.obj ((points Q (baseTarget Q)).elementsMk T (basePoint Q T))))
    let q : PowerSeries (PadicInt 2) := 1 + PowerSeries.X
    refine ⟨U, ULift.up q, ?_⟩
    intro h
    have hq : DeltaRing.frobenius 2 _ q = q := congrArg ULift.down h
    have hn : q ≠ 0 := by
      intro he
      have e := congrArg (PowerSeries.constantCoeff (R := PadicInt 2)) he
      simp only [q, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, map_zero] at e
      exact one_ne_zero e
    have he : q ^ 2 = q := (DeltaRing.frobenius_one_add_X_qDeRham (p := 2)).symm.trans hq
    rw [pow_two] at he
    have he' : q = 1 := mul_left_cancel₀ hn (he.trans (mul_one _).symm)
    exact PowerSeries.X_ne_zero (add_left_cancel (he'.trans (add_zero _).symm))

end Masullo.Foundations.PrismaticSite
