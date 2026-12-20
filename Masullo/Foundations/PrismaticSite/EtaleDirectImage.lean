module

public import Masullo.Foundations.PrismaticSite.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Sites.Adjunction
public import StacksFrontier.Algebra.Homology.HomotopyCategory.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
import Masullo.Foundations.PrismaticSite.EtaleDirectImage_Imports

/-!
# Étale localization of the relative prismatic complex

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Constructions 4.4 and 4.9.
We retain all reductions of an étale chart. The hom universe is raised to match
the object universe, as for the prismatic site in `Basic`.

`deltaEtPreEval` computes the derived *presheaf* on every chart. The comparison
`deltaEtComparison` maps from that value to the derived sections after
sheafification. Its inverse `deltaEtRestriction` uses `HasEtaleDescent`, for
which `descent_of_resolution` gives a termwise criterion. The statement for
arbitrary coefficients would fail for the singleton topology of `Basic` by
`exists_sliceFamilies_not_sheaf`, even on injectives by
`exists_injective_sliceFamilies_not_sheaf`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.Foundations.ChartSite

attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)

/-- Paper: BS Construction 4.4, p. 37. A formal étale chart of X. The transition
squares over X are Cartesian by cancellation of the squares over the base. -/
structure FormalEt where
  obj : PadicFormalTarget P
  hom : obj ⟶ X
  etale : ∀ n, Etale (hom.app n)

namespace FormalEt

/-- The whole formal scheme is an étale chart. -/
@[expose] def whole : FormalEt X :=
  ⟨X, 𝟙 X, fun n => inferInstanceAs (Etale (𝟙 (X.level n)))⟩

variable {X}

private theorem cartesian_of_over {Y Z : PadicFormalTarget P} (f : Y ⟶ Z) (n : ℕ) :
    IsPullback (Y.step n) (f.app n) (f.app (n+1)) (Z.step n) := by
  apply IsPullback.of_bot _ (f.naturality n) (Z.cartesian n)
  rw [f.over, f.over]
  exact Y.cartesian n

/-- Paper: BS Construction 4.4, p. 37. Reduction along X recovers the preceding level. -/
theorem cartesian (V : FormalEt X) (n : ℕ) :
    IsPullback (V.obj.step n) (V.hom.app n) (V.hom.app (n+1)) (X.step n) :=
  cartesian_of_over V.hom n

/-- Compatible maps of towers over X. -/
@[ext] structure Hom (V W : FormalEt X) : Type (u+1) where
  left : V.obj ⟶ W.obj
  w : left ≫ W.hom = V.hom

instance instSmallCategoryFormalEt : SmallCategory (FormalEt X) where
  Hom := Hom
  id V := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨f.left ≫ g.left, by rw [Category.assoc, g.w, f.w]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

variable {U V W : FormalEt X}

/-- All arrows between charts are étale at every precision. -/
theorem etale_map (f : V ⟶ U) (n : ℕ) : Etale (f.left.app n) := by
  have : Etale (U.hom.app n) := U.etale n
  have : Etale (f.left.app n ≫ U.hom.app n) := by
    change Etale ((f.left ≫ U.hom).app n)
    rw [f.w]
    exact V.etale n
  exact Etale.of_comp _ (U.hom.app n)

section BaseChange

variable (f : V ⟶ U) (g : W ⟶ U)

private def pbStep (n : ℕ) :
    pullback (f.left.app n) (g.left.app n) ⟶
      pullback (f.left.app (n+1)) (g.left.app (n+1)) :=
  pullback.lift (pullback.fst _ _ ≫ V.obj.step n) (pullback.snd _ _ ≫ W.obj.step n)
    (by rw [Category.assoc, f.left.naturality, ← Category.assoc, pullback.condition,
      Category.assoc, ← g.left.naturality, Category.assoc])

private theorem pbStep_cartesian (n : ℕ) :
    IsPullback (pbStep f g n) (pullback.snd _ _) (pullback.snd _ _) (W.obj.step n) := by
  apply IsPullback.of_right _ (show pbStep f g n ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ W.obj.step n from pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback _ _)
  rw [pbStep, pullback.lift_fst, g.left.naturality]
  exact (IsPullback.of_hasPullback _ _).paste_horiz (cartesian_of_over f.left n)

private def pbTarget : PadicFormalTarget P where
  level n := pullback (f.left.app n) (g.left.app n)
  proj n := pullback.snd _ _ ≫ W.obj.proj n
  step := pbStep f g
  cartesian n := (pbStep_cartesian f g n).paste_vert (W.obj.cartesian n)

private def pbSnd : pbTarget f g ⟶ W.obj where
  app _ := pullback.snd _ _
  over _ := rfl
  naturality n := (pbStep_cartesian f g n).w

private def pbFst : pbTarget f g ⟶ V.obj where
  app n := pullback.fst _ _
  over n := by
    change pullback.fst _ _ ≫ V.obj.proj n = pullback.snd _ _ ≫ W.obj.proj n
    rw [← f.left.over, ← Category.assoc, pullback.condition, Category.assoc, g.left.over]
  naturality _ := pullback.lift_fst _ _ _

private theorem pbComm : pbFst f g ≫ f.left = pbSnd f g ≫ g.left :=
  PadicFormalTarget.Hom.ext (funext fun _ => pullback.condition)

/-- Base change of a chart arrow, constructed by scheme fibre products. -/
private def baseChange : FormalEt X where
  obj := pbTarget f g
  hom := pbSnd f g ≫ W.hom
  etale n := by
    have := etale_map f n
    have := W.etale n
    exact inferInstanceAs (Etale (pullback.snd (f.left.app n) (g.left.app n) ≫ W.hom.app n))

private def fst : baseChange f g ⟶ V :=
  ⟨pbFst f g, by
    change pbFst f g ≫ V.hom = pbSnd f g ≫ W.hom
    rw [← f.w, ← Category.assoc, pbComm, Category.assoc, g.w]⟩

private def snd : baseChange f g ⟶ W := ⟨pbSnd f g, rfl⟩

private theorem lift_point (n : ℕ) (x : V.obj.level n) (y : W.obj.level n)
    (e : f.left.app n x = g.left.app n y) :
    ∃ (T : FormalEt X) (a : T ⟶ V) (b : T ⟶ W), a ≫ f = b ≫ g ∧
      ∃ z, b.left.app n z = y := by
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback x y e
  exact ⟨baseChange f g, fst f g, snd f g, Hom.ext (pbComm f g), z, hz⟩

end BaseChange

end FormalEt

/-- Paper: BS Construction 4.4, p. 37. Forget only the map to X. -/
@[expose] def forgetEt : FormalEt X ⥤ PadicFormalTarget P where
  obj V := V.obj
  map f := f.left

/-- Paper: BS Construction 4.4, p. 37. The small formal étale site. Covering
sieves are jointly surjective on points of the reduction modulo p. -/
@[expose] def JEt : GrothendieckTopology (FormalEt X) where
  sieves V := {S | ∀ x : V.obj.level 0, ∃ (U : FormalEt X) (f : U ⟶ V),
    S f ∧ ∃ y, f.left.app 0 y = x}
  top_mem' V x := ⟨V, 𝟙 _, trivial, x, rfl⟩
  pullback_stable' _ _ S g h y := by
    obtain ⟨V, f, hf, x, e⟩ := h (g.left.app 0 y)
    obtain ⟨T, a, b, comm, hz⟩ := FormalEt.lift_point f g 0 x y e
    exact ⟨T, b, show S (b ≫ g) from comm ▸ S.downward_closed hf a, hz⟩
  transitive' _ S h R hr x := by
    obtain ⟨V, f, hf, y, rfl⟩ := h x
    obtain ⟨W, g, hg, z, rfl⟩ := hr hf y
    exact ⟨W, g ≫ f, hg, z, rfl⟩

theorem mem_JEt_iff (V : FormalEt X) (S : Sieve V) :
    S ∈ JEt X V ↔ ∀ x : V.obj.level 0, ∃ (U : FormalEt X) (f : U ⟶ V),
      S f ∧ ∃ y, f.left.app 0 y = x := by rfl

section Restriction

variable {C : Type (u+1)} [Category.{u} C] {F G : C ⥤ Type u} (η : F ⟶ G)

private theorem lift_initial (T : (AsSmall.{u+1} G.Elements)ᵒᵖ)
    (x : StructuredArrow T (onPoints η)) :
    ∃ W : StructuredArrow T (onPoints η),
      (∀ {y}, (y ⟶ x) → Nonempty (W ⟶ y)) ∧ ∀ {y} (q q' : W ⟶ y), q = q' := by
  let Z := op (AsSmall.up.{u,u+1,u+1}.obj
    (F.elementsMk _ (F.map x.hom.unop.down.hom (ULift.down x.right.unop).val)))
  have e₀ : η.app _ (F.map x.hom.unop.down.hom (ULift.down x.right.unop).val) =
      (ULift.down T.unop).val :=
    (η.naturality_apply _ _).trans x.hom.unop.down.map_val
  let i : (ULift.down T.unop) ≅ η.mapElements.obj (ULift.down Z.unop) :=
    Functor.Elements.isoMk (Iso.refl _) ((G.map_id_apply _ _).trans e₀.symm)
  let e : (onPoints η).obj Z ≅ T := (AsSmall.up.mapIso i).op
  refine ⟨StructuredArrow.mk e.inv, ?_, ?_⟩
  · intro y a
    have rel := lift_relation F (𝟙 x.right) a.right ((forgetPoint G).map x.hom)
      ((forgetPoint G).map y.hom) (by
        exact (Category.comp_id ((forgetPoint G).map x.hom)).trans
          ((congrArg ((forgetPoint G).map ·) (StructuredArrow.w a).symm).trans
            ((forgetPoint G).map_comp _ _)))
    let d : Z ⟶ y.right := Quiver.Hom.op
      (ULift.up (Functor.Elements.homMk y.hom.unop.down.hom rel.symm))
    refine ⟨StructuredArrow.homMk d ?_⟩
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Functor.Elements.hom_ext
    exact Category.comp_id y.hom.unop.down.hom
  · intro y q q'
    apply StructuredArrow.hom_ext
    have h : (onPoints η).map q.right = (onPoints η).map q'.right :=
      (cancel_epi e.inv).mp ((StructuredArrow.w q).trans (StructuredArrow.w q').symm)
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Functor.Elements.hom_ext
    exact congrArg (fun k => ((forgetPoint G).map k).unop) h

/-- Restricting to the site of lifted points preserves injectives. Each
component of the comma category starts at the pullback of the specified lift.
The left adjoint therefore preserves monomorphisms by the exactness of sums. -/
theorem injective_restrictPoints (J : GrothendieckTopology Cᵒᵖ) (R : Type (u+1)) [CommRing R]
    (I : Sheaf (onElements G J) (ModuleCat.{u+1} R)) (hi : Injective I) :
    Injective ((restrictPoints J R η).obj I) := by
  have := Stacks.Sites.AbelianPullback.preservesMonomorphisms_sheafPullback_of_weaklyInitial
    (onPoints η) (ModuleCat.{u+1} R) (onElements F J) (onElements G J) (lift_initial η)
  exact ((onPoints η).sheafAdjunctionContinuous _ _ _).map_injective I hi

end Restriction

section Families

variable {B C D E : Type u} [SmallCategory B] [SmallCategory C] [SmallCategory D]
  [SmallCategory E] {R : Type u} [CommRing R] {a : C ⥤ B} {b : D ⥤ B} {c : E ⥤ B}

/-- Restrict a compatible family along a commuting triangle of index categories. -/
@[expose] def familyMap (M : B ⥤ ModuleCat.{u} R) (f : C ⥤ D) (hf : f ⋙ b = a) :
    limit (b ⋙ M) ⟶ limit (a ⋙ M) :=
  limit.pre (b ⋙ M) f ≫ eqToHom (congrArg (fun j => limit (j ⋙ M)) hf)

theorem familyMap_id (M : B ⥤ ModuleCat.{u} R) (f : C ⥤ C) (hf : f ⋙ a = a)
    (hi : f = 𝟭 C) : familyMap M f hf = 𝟙 _ := by
  subst f
  exact (Category.comp_id _).trans ((limit.pre_id _).trans (lim.map_id _))

theorem familyMap_comp (M : B ⥤ ModuleCat.{u} R) (f : C ⥤ D) (g : D ⥤ E)
    (h : C ⥤ E) (hf : f ⋙ b = a) (hg : g ⋙ c = b) (hh : h ⋙ c = a)
    (hc : h = f ⋙ g) :
    familyMap M h hh = familyMap M g hg ≫ familyMap M f hf := by
  subst h a b
  simp only [familyMap, eqToHom_refl, Category.comp_id]
  exact (limit.pre_pre (c ⋙ M) g f).symm

theorem familyMap_naturality {M N : B ⥤ ModuleCat.{u} R} (v : M ⟶ N)
    (f : C ⥤ D) (hf : f ⋙ b = a) :
    familyMap M f hf ≫ lim.map (Functor.whiskerLeft a v) =
      lim.map (Functor.whiskerLeft b v) ≫ familyMap N f hf := by
  subst a
  simp only [familyMap, eqToHom_refl, Category.comp_id]
  refine limit.hom_ext fun i => ?_
  erw [Category.assoc, Category.assoc, lim_map, lim_map, limMap_π, limit.pre_π,
    limit.pre_π_assoc, limMap_π]
  rfl

end Families

section DirectImage

variable (R : Type (u+1)) [CommRing R]

theorem triangle {V W : FormalEt X} (f : V ⟶ W) :
    (siteMap f.left).op ⋙ (siteMap W.hom).op = (siteMap V.hom).op := by
  rw [← f.w, siteMap_comp]
  rfl

/-- Paper: BS Construction 4.4, p. 37. The presheaf of compatible families on
the pointed tests over each chart, with restriction by postcomposition of points. -/
@[expose] def sliceFamilies (M : Sheaf (flatTopology P X) (ModuleCat.{u+1} R)) :
    (FormalEt X)ᵒᵖ ⥤ ModuleCat.{u+1} R where
  obj V := limit ((siteMap V.unop.hom).op ⋙ M.obj)
  map f := familyMap M.obj _ (triangle X f.unop)
  map_id V := familyMap_id M.obj _ (triangle X (𝟙 V).unop)
    (congrArg Functor.op (siteMap_id V.unop.obj))
  map_comp f g := familyMap_comp M.obj _ _ _ (triangle X g.unop) (triangle X f.unop)
    (triangle X (f ≫ g).unop) (congrArg Functor.op (siteMap_comp g.unop.left f.unop.left))

/-- Paper: BS Construction 4.4, p. 37. Assemble the slice section functors
before passing to étale sheaves. -/
@[expose] def sliceSections :
    Sheaf (flatTopology P X) (ModuleCat.{u+1} R) ⥤ (FormalEt X)ᵒᵖ ⥤ ModuleCat.{u+1} R where
  obj := sliceFamilies X R
  map v :=
    { app := fun V => lim.map (Functor.whiskerLeft (siteMap V.unop.hom).op v.hom)
      naturality := fun _ _ f => familyMap_naturality v.hom _ (triangle X f.unop) }
  map_id M := by
    apply NatTrans.ext
    funext V
    exact lim.map_id ((siteMap V.unop.hom).op ⋙ M.obj)
  map_comp f g := by
    apply NatTrans.ext
    funext V
    exact lim.map_comp (Functor.whiskerLeft (siteMap V.unop.hom).op f.hom)
      (Functor.whiskerLeft (siteMap V.unop.hom).op g.hom)

instance instSliceSectionsAdditive : (sliceSections X R).Additive where
  map_add {M N} f g := by
    apply NatTrans.ext
    funext V
    exact lim.map_add (f := Functor.whiskerLeft (siteMap V.unop.hom).op f.hom)
      (g := Functor.whiskerLeft (siteMap V.unop.hom).op g.hom)

/-- Paper: BS Construction 4.4, p. 37. The underived evaluation identity at
the presheaf level uses exactly the inherited topology of the chart. -/
theorem sliceSections_eval (V : FormalEt X) :
    sliceSections X R ⋙ (evaluation _ _).obj (op V) =
      restrictPoints (testTopology P) R (pointMap V.hom) ⋙
        globalSections R (flatTopology P V.obj) := by rfl

end DirectImage

section DerivedFamilies

open DerivedCategory
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable (R : Type (u+1)) [CommRing R]

/-- Bounded below base change, with the square oriented toward evaluation. -/
@[expose] def evalComparison {C D B E : Type*} [Category* C] [Category* D] [Category* B]
    [Category* E] [Abelian C] [Abelian D] [Abelian B] [Abelian E]
    [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives B]
    (F : C ⥤ B) [F.Additive] (G : D ⥤ E) [G.Additive] (L : C ⥤ D) (U : B ⥤ E)
    [ha : L.Additive] [hl : PreservesFiniteLimits L] [hc : PreservesFiniteColimits L]
    [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (e : F ⋙ U = L ⋙ G) (h : ∀ I, Injective I → G.rightAcyclic (L.obj I)) :
    F.rightDerivedFunctorPlus ⋙ U.mapDerivedCategoryPlus ≅
      L.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus :=
  (Stacks.Cohomology.BoundedBelowComplexes.derivedBaseChangePlusIso L U F G
    (eqToIso e.symm) h).symm

theorem slice_acyclic (V : FormalEt X) :
    ∀ I, Injective I →
      (globalSections R (onElements (points P V.obj) (testTopology P))).rightAcyclic
        ((restrictPoints (testTopology P) R (pointMap V.hom)).obj I) := by
  intro I hi
  have := injective_restrictPoints (pointMap V.hom) (testTopology P) R I hi
  exact Functor.rightAcyclic_of_injective _ _

/-- Derived base change for the square of slice sections and evaluation.
The lower horizontal functor (evaluation of presheaves) is exact. -/
@[expose] def sliceBaseChange (V : FormalEt X) :
    (sliceSections X R).rightDerivedFunctorPlus ⋙
      ((evaluation _ _).obj (op V)).mapDerivedCategoryPlus ≅
    (restrictPoints (testTopology P) R (pointMap V.hom)).mapDerivedCategoryPlus ⋙
      derivedGlobalSections R (flatTopology P V.obj) := by
  let α := restrictPoints (testTopology P) R (pointMap V.hom)
  exact evalComparison (ha := instAdditiveRestrictPoints (testTopology P) R (pointMap V.hom))
    (hl := instLeftExactRestrictPoints (testTopology P) R (pointMap V.hom))
    (hc := instRightExactRestrictPoints (testTopology P) R (pointMap V.hom))
    (sliceSections X R) (globalSections R (flatTopology P V.obj))
    α ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} R)).obj (op V)) (sliceSections_eval X R V)
    (slice_acyclic X R V)

/-- Apply the derived action of an exact functor to a coefficient isomorphism. -/
@[expose] def singleTransport {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    {M : C} {N : D} (e : L.obj M ≅ N) :
    L.mapDerivedCategoryPlus.obj (Plus.Q.obj (inDegreeZero M)) ≅
      Plus.Q.obj (inDegreeZero N) :=
  ObjectProperty.isoMk _ (L.mapDerivedCategoryFactors.app (inDegreeZero M).obj ≪≫
    Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).app M ≪≫
      (CochainComplex.singleFunctor D 0).mapIso e))

end DerivedFamilies

variable (P) (X : PadicFormalTarget P)

local notation "A" => P.obj.carrier

/-- Paper: BS Construction 4.4, p. 37. Derive the diagram of section modules
as a single complex of presheaves, retaining all restriction maps. -/
@[expose] def deltaEtPre : DerivedCategory ((FormalEt X)ᵒᵖ ⥤ (ModuleCat.{u+1} (ULift.{u+1} A))) :=
  DerivedCategory.Plus.ι.obj ((sliceSections X (ULift.{u+1} A)).rightDerivedFunctorPlus.obj
    (DerivedCategory.Plus.Q.obj (inDegreeZero (deltaO P X))))

/-- Paper: BS Construction 4.4, p. 37. The derived presheaf computes the
prismatic cohomology of **every** chart, before étale sheafification. -/
@[expose] def deltaEtPreEval (V : FormalEt X) :
    ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} (ULift.{u+1} A))).obj (op V)).mapDerivedCategory.obj
      (deltaEtPre P X) ≅ RGammaDeltaUp P ((forgetEt X).obj V) :=
  DerivedCategory.Plus.ι.mapIso
    ((sliceBaseChange X (ULift.{u+1} A) V).app (DerivedCategory.Plus.Q.obj (inDegreeZero (deltaO P X))) ≪≫
      (derivedGlobalSections (ULift.{u+1} A) (flatTopology P V.obj)).mapIso
        (singleTransport (restrictPoints (testTopology P) (ULift.{u+1} A) (pointMap V.hom))
          (deltaOPullback P V.hom)))

/-- Paper: BS Construction 4.9, p. 39. The additive complex on the small
formal étale site, obtained by exact sheafification of the derived diagram. -/
@[expose] def deltaEt : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u+1} (ULift.{u+1} A))) :=
  (presheafToSheaf (JEt X) (ModuleCat.{u+1} (ULift.{u+1} A))).mapDerivedCategory.obj (deltaEtPre P X)

/-- Derived sections on a formal étale chart. First derive inclusion of sheaves
into presheaves using K-injectives, then evaluate and undo the scalar lift. -/
@[expose] def etSections {P : BP.{u} p} {X : PadicFormalTarget P} (V : FormalEt X) :
    DerivedCategory (Sheaf (JEt X) (ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier))) ⥤
      DerivedCategory (ModuleCat.{u+1} P.obj.carrier) :=
  (sheafToPresheaf (JEt X) (ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier))).rightDerivedFunctor ⋙
    ((evaluation _ _).obj (op V)).mapDerivedCategory ⋙
    (ModuleCat.restrictScalars.{u+1}
      (ULift.ringEquiv (R := P.obj.carrier)).symm.toRingHom).mapDerivedCategory

section Coefficients

/-- The original coefficient ring is small, but modules and the site both
remain in the larger universe. -/
instance instHasSheafifyEtaleOriginal :
    HasSheafify (JEt X) (ModuleCat.{u+1} A) :=
  Stacks.ConstantSheaf.hasSheafify_moduleCat_of_univLE.{u+1,u+1,u,u+1} (JEt X) A

/-- Transport the coefficients back to A along the inverse ring equivalence. -/
@[expose] def etChangeScalars :
    Sheaf (JEt X) (ModuleCat.{u+1} (ULift.{u+1} A)) ⥤ Sheaf (JEt X) (ModuleCat.{u+1} A) :=
  sheafCompose (JEt X)
    (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv (R := A)).symm.toRingHom)

instance instEtChangeScalarsAdditive : (etChangeScalars P X).Additive where
  map_add := by intros; rfl

instance instEtChangeScalarsLimits : PreservesFiniteLimits (etChangeScalars P X) := by
  have : (etChangeScalars P X).IsRightAdjoint :=
    (Sheaf.adjunction (JEt X) (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u,u+1,u+1}
      (ULift.ringEquiv.{u,u+1} (R := A)).symm).symm.toAdjunction).isRightAdjoint
  infer_instance

instance instEtChangeScalarsColimits : PreservesFiniteColimits (etChangeScalars P X) := by
  let e := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u,u+1,u+1}
    (ULift.ringEquiv.{u,u+1} (R := A)).symm
  let t : Sheaf.composeAndSheafify (JEt X) e.functor ≅ etChangeScalars P X :=
    Functor.isoWhiskerLeft (etChangeScalars P X)
      (asIso (sheafificationAdjunction (JEt X) (ModuleCat.{u+1} A)).counit)
  have := ((Sheaf.adjunction (JEt X) e.toAdjunction).ofNatIsoLeft t).isLeftAdjoint
  infer_instance

/-- Paper: BS Construction 4.9, p. 39. The same derived sheaf with scalars A. -/
@[expose] def deltaEtA : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u+1} A)) :=
  (etChangeScalars P X).mapDerivedCategory.obj (deltaEt P X)

end Coefficients

section DerivedReflection

open DerivedCategory

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
  {L : B ⥤ D} {U : D ⥤ B} [L.Additive] [U.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [TauCeti.HasKInjectiveResolutions D] (a : L ⊣ U)

/-- An exact left adjoint is left adjoint on derived categories to the
K-injective right derived functor. -/
@[expose] def derivedReflection : L.mapDerivedCategory ⊣ U.rightDerivedFunctor := by
  let α := L.mapDerivedCategoryFactorsh
  have : L.mapDerivedCategory.IsLeftDerivedFunctor α.hom (HomotopyCategory.quasiIso B (.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ α
  have : (L.mapDerivedCategory ⋙ U.rightDerivedFunctor).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom U.rightDerivedFunctor)
      (HomotopyCategory.quasiIso B (.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α U.rightDerivedFunctor)
  exact (a.mapHomotopyCategory (.up ℤ)).derived (HomotopyCategory.quasiIso B (.up ℤ))
    (HomotopyCategory.quasiIso D (.up ℤ)) α.hom U.rightDerivedFunctorUnith

private theorem counit_on_injectives [U.Full] [U.Faithful]
    (K : HomotopyCategory D (.up ℤ)) [CochainComplex.IsKInjective K.as] :
    IsIso ((derivedReflection a).counit.app (Qh.obj K)) := by
  let ε := (a.mapHomotopyCategory (.up ℤ)).counit
  have : IsIso (ε.app K) := by
    dsimp only [ε]
    rw [Adjunction.mapHomotopyCategory_counit_app]
    have h : ∀ n, IsIso (((NatTrans.mapHomologicalComplex a.counit (.up ℤ)).app K.as).f n) :=
      fun n => inferInstanceAs (IsIso (a.counit.app (K.as.X n)))
    have := HomologicalComplex.Hom.isIso_of_components
      ((NatTrans.mapHomologicalComplex a.counit (.up ℤ)).app K.as)
    infer_instance
  have fac : L.mapDerivedCategory.map (U.rightDerivedFunctorUnith.app K) ≫
      (derivedReflection a).counit.app (Qh.obj K) =
      L.mapDerivedCategoryFactorsh.hom.app _ ≫ Qh.map (ε.app K) :=
    (a.mapHomotopyCategory (.up ℤ)).derivedε_fac_app (HomotopyCategory.quasiIso D (.up ℤ))
      L.mapDerivedCategoryFactorsh.hom U.rightDerivedFunctorUnith K
  have : IsIso (L.mapDerivedCategory.map (U.rightDerivedFunctorUnith.app K) ≫
      (derivedReflection a).counit.app (Qh.obj K)) := by
    rw [fac]
    infer_instance
  exact IsIso.of_isIso_comp_left (L.mapDerivedCategory.map (U.rightDerivedFunctorUnith.app K)) _

/-- The adjunction of exact sheafification with derived inclusion is still
a reflection. It suffices to check the counit on K-injective representatives. -/
theorem derivedReflection_counit [U.Full] [U.Faithful] (Y : DerivedCategory D) :
    IsIso ((derivedReflection a).counit.app Y) := by
  let K := (TauCeti.kInjectiveReplacement D).obj Y
  let e : Qh.obj K ≅ Y := asIso ((TauCeti.kInjectiveReplacementAdjunction D).counit.app Y)
  have := counit_on_injectives a K
  let T := U.rightDerivedFunctor ⋙ L.mapDerivedCategory
  have : IsIso (T.map e.hom ≫ (derivedReflection a).counit.app Y) := by
    rw [(derivedReflection a).counit.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left (T.map e.hom) _

end DerivedReflection

section Descent

open DerivedCategory Pretriangulated

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
  {L : B ⥤ D} {U : D ⥤ B} [L.Additive] [U.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [TauCeti.HasKInjectiveResolutions D] (a : L ⊣ U) [U.Full] [U.Faithful]

/-- A derived presheaf satisfies descent if it is right orthogonal to all
complexes killed by sheafification. This test only uses exact sheafification. -/
@[expose] def IsLocalComplex (L : B ⥤ D) [L.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] (K : DerivedCategory B) : Prop :=
  ∀ (T : DerivedCategory B), IsZero (L.mapDerivedCategory.obj T) → ∀ g : T ⟶ K, g = 0

include a in
omit [U.Full] [U.Faithful] in
/-- Derived inclusion takes sheaf complexes to local complexes. -/
theorem local_of_derived_inclusion (Y : DerivedCategory D) :
    IsLocalComplex L (U.rightDerivedFunctor.obj Y) := by
  intro T hT g
  exact (derivedReflection a |>.homEquiv T Y).symm.injective (hT.eq_of_src _ _)

/-- A local complex is recovered by taking derived sections of its sheafification.
The fibre of the unit is killed by sheafification. Orthogonality splits the unit
and the adjunction gives the other inverse identity. -/
theorem isIso_unit_of_local (K : DerivedCategory B) (hK : IsLocalComplex L K) :
    IsIso ((derivedReflection a).unit.app K) := by
  let b := derivedReflection a
  let F := L.mapDerivedCategory
  let η := b.unit.app K
  have : IsIso (b.counit.app (F.obj K)) := derivedReflection_counit a _
  have : IsIso (F.map η ≫ b.counit.app (F.obj K)) := by
    rw [show F.map η ≫ b.counit.app (F.obj K) = 𝟙 _ from b.left_triangle_components K]
    infer_instance
  have hi : IsIso (F.map η) := IsIso.of_isIso_comp_right _ (b.counit.app (F.obj K))
  obtain ⟨T, f, i, ht⟩ := distinguished_cocone_triangle₁ η
  have hz : IsZero (F.obj T) :=
    Triangle.isZero₁_of_isIso₂ _ (F.map_distinguished _ ht) hi
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ ht (𝟙 K)
    ((Category.comp_id f).trans (hK T hz f))
  have h : η ≫ g = 𝟙 K := hg.symm
  refine ⟨g, h, ?_⟩
  have h' : F.map g ≫ F.map η = 𝟙 _ := by
    erw [← cancel_epi (F.map η), ← Category.assoc, ← F.map_comp, h, F.map_id,
      Category.id_comp, Category.comp_id]
  apply (b.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  exact congrArg (· ≫ b.counit.app _) ((F.map_comp g η).trans (h'.trans (F.map_id _).symm))

end Descent

section Evaluation

/-- Evaluate a complex of presheaves and return to the original scalars. -/
@[expose] def chartValue (V : FormalEt X) :
    DerivedCategory ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u+1} (ULift.{u+1} A)) ⥤
      DerivedCategory (ModuleCat.{u+1} A) :=
  ((evaluation _ _).obj (op V)).mapDerivedCategory ⋙
    (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv (R := A)).symm.toRingHom).mapDerivedCategory

/-- The original-ring form of the unconditional slice computation. -/
@[expose] def chartValueIso (V : FormalEt X) :
    (chartValue P X V).obj (deltaEtPre P X) ≅ RGammaDelta P ((forgetEt X).obj V) :=
  (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv (R := A)).symm.toRingHom).mapDerivedCategory.mapIso
    (deltaEtPreEval P X V)

/-- Derived sheafification unit of the whole diagram. -/
@[expose] def deltaEtUnit : deltaEtPre P X ⟶
    (sheafToPresheaf (JEt X) (ModuleCat.{u+1} (ULift.{u+1} A))).rightDerivedFunctor.obj
      (deltaEt P X) :=
  (derivedReflection (sheafificationAdjunction (JEt X)
    (ModuleCat.{u+1} (ULift.{u+1} A)))).unit.app (deltaEtPre P X)

/-- The comparison supplied unconditionally by sheafification goes from
the slice cohomology to the derived sections of the sheafified complex. -/
@[expose] def deltaEtComparison (V : FormalEt X) :
    RGammaDelta P ((forgetEt X).obj V) ⟶ (etSections V).obj (deltaEt P X) :=
  (chartValueIso P X V).inv ≫ (chartValue P X V).map (deltaEtUnit P X)

/-- Descent test for the section diagram, expressed without comparison maps. -/
@[expose] def HasEtaleDescent : Prop :=
  IsLocalComplex (presheafToSheaf (JEt X) (ModuleCat.{u+1} (ULift.{u+1} A))) (deltaEtPre P X)

/-- After sheafification the target of the unit always satisfies descent. -/
theorem local_deltaEt :
    IsLocalComplex (presheafToSheaf (JEt X) (ModuleCat.{u+1} (ULift.{u+1} A)))
      ((sheafToPresheaf (JEt X) (ModuleCat.{u+1} (ULift.{u+1} A))).rightDerivedFunctor.obj
        (deltaEt P X)) :=
  local_of_derived_inclusion (sheafificationAdjunction (JEt X) _) _

theorem isIso_deltaEtUnit (h : HasEtaleDescent P X) : IsIso (deltaEtUnit P X) :=
  isIso_unit_of_local (sheafificationAdjunction (JEt X) _) _ h

-- TODO(paper-gap): pass from singleton flat covers to étale covering families
-- for the derived structure modules. The empty chart is treated below.
/-- Paper: BS Construction 4.4, p. 37. Restrict derived sections to the pointed
tests over V using descent of the diagram and the slice computation.
Deviation: the proof of descent is an explicit argument here. -/
@[expose] def deltaEtRestriction (V : FormalEt X) (h : HasEtaleDescent P X) :
    (etSections V).obj (deltaEt P X) ⟶ RGammaDelta P ((forgetEt X).obj V) :=
  have := isIso_deltaEtUnit P X h
  (chartValue P X V).map (inv (deltaEtUnit P X)) ≫ (chartValueIso P X V).hom

/-- Paper: BS Construction 4.4, p. 37. Given étale descent, restriction computes
the full derived sections of each chart, in particular of each Zariski open.
Deviation: general descent for the structure modules remains to be proved in this development. -/
theorem deltaEt_eval (V : FormalEt X) (h : HasEtaleDescent P X) :
    IsIso (deltaEtRestriction P X V h) := by
  have := isIso_deltaEtUnit P X h
  exact inferInstanceAs (IsIso ((chartValue P X V).map (inv (deltaEtUnit P X)) ≫
    (chartValueIso P X V).hom))

/-- The restriction really inverts the canonical sheafification comparison. -/
theorem deltaEtComparison_restriction (V : FormalEt X) (h : HasEtaleDescent P X) :
    deltaEtComparison P X V ≫ deltaEtRestriction P X V h = 𝟙 _ := by
  have := isIso_deltaEtUnit P X h
  unfold deltaEtComparison deltaEtRestriction
  erw [Category.assoc, ← Category.assoc ((chartValue P X V).map _), ← Functor.map_comp,
    IsIso.hom_inv_id, (chartValue P X V).map_id, Category.id_comp, Iso.inv_hom_id]

end Evaluation

section EmptyChart

/-- The empty étale chart, including the empty covering family on it. -/
@[expose] def FormalEt.empty : FormalEt X :=
  let Y := PadicFormalTarget.ofScheme P (Scheme.emptyTo _)
  have hempty (n : ℕ) : IsEmpty (Y.level n) :=
    Function.isEmpty (pullback.fst (Scheme.emptyTo _) (baseMap P n))
  let f : Y ⟶ X :=
    { app := fun _ => isInitialOfIsEmpty.to _
      over := fun _ => isInitialOfIsEmpty.hom_ext _ _
      naturality := fun _ => isInitialOfIsEmpty.hom_ext _ _ }
  ⟨Y, f, fun n => by
    have := hempty n
    infer_instance⟩

theorem FormalEt.empty_level (n : ℕ) :
    IsEmpty ((FormalEt.empty P X).obj.level n) :=
  Function.isEmpty (pullback.fst (Scheme.emptyTo _) (baseMap P n))

theorem empty_cover :
    (⊥ : Sieve (FormalEt.empty P X)) ∈ JEt X (FormalEt.empty P X) := by
  rw [mem_JEt_iff]
  intro x
  exact (FormalEt.empty_level P X 0).false x |>.elim

/-- A point with empty special fibre forces the entire prism to vanish.
Indeed (p,J) is the unit ideal and the prism is derived complete. -/
theorem subsingleton_of_empty_test (Q : BP.{u} p) (h : IsEmpty (testLevel Q 0)) :
    Subsingleton Q.obj.carrier := by
  have he : testIdeal Q 0 = ⊤ :=
    Ideal.Quotient.subsingleton_iff.mp (PrimeSpectrum.isEmpty_iff_subsingleton.mp h)
  have hc := Q.obj.prism.isDerivedComplete
  have he' : Ideal.span {(p : Q.obj.carrier)} ⊔ Q.obj.prism.ideal = ⊤ := by
    rw [sup_comm]
    simpa only [testIdeal, Nat.zero_add, pow_one] using he
  rw [he'] at hc
  exact TauCeti.isDerivedComplete_top_iff.mp hc

theorem deltaO_zero_of_empty (h : IsEmpty (X.level 0)) : IsZero (deltaO P X) := by
  have hz : IsZero (deltaPre P X) := by
    apply Functor.isZero
    intro T
    let t := (toUnder P X).obj T
    let x : testPoint P X t := (ULift.down T.unop.unop).val
    have ht : IsEmpty (testLevel t.right 0) := Function.isEmpty (x.app 0)
    have := subsingleton_of_empty_test t.right ht
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (inferInstanceAs (Subsingleton (ULift.{u+1} t.right.obj.carrier)))
  exact (presheafToSheaf (flatTopology P X) _).map_isZero hz

private theorem degreeZero_zero {C : Type*} [Category* C] [Abelian C] (M : C) (h : IsZero M) :
    IsZero (inDegreeZero M) := by
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  exact (IsZero.iff_id_eq_zero _).mp ((CochainComplex.singleFunctor C 0).map_isZero h)

private theorem derived_zero {B D : Type*} [Category* B] [Category* D]
    [Abelian B] [Abelian D] [EnoughInjectives B] (F : B ⥤ D) [F.Additive]
    (M : B) (h : IsZero M) :
    IsZero (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (inDegreeZero M)))) := by
  apply DerivedCategory.Plus.ι.map_isZero
  apply F.rightDerivedFunctorPlus.map_isZero
  apply DerivedCategory.Plus.Q.map_isZero
  exact degreeZero_zero M h

/-- The empty formal scheme satisfies étale descent over any bounded prism.
This includes the covering family with no members. -/
theorem descent_of_empty (h : IsEmpty (X.level 0)) : HasEtaleDescent P X := by
  have hz : IsZero (deltaEtPre P X) :=
    derived_zero (sliceSections X (ULift.{u+1} A)) _ (deltaO_zero_of_empty P X h)
  exact fun _ _ g => hz.eq_of_tgt g 0

/-- The unconditional evaluation theorem over the empty formal scheme. -/
theorem deltaEt_eval_empty (h : IsEmpty (X.level 0)) (V : FormalEt X) :
    IsIso (deltaEtRestriction P X V (descent_of_empty P X h)) :=
  deltaEt_eval P X V _

end EmptyChart

section SingletonCovers

open TauCeti

/-- The zero ring is a bounded prism. Its spectrum is needed even when the
base and the formal target are nonempty. -/
private theorem zero_prism (p : ℕ) [Fact p.Prime] :
    ∃ Q : BP.{u} p, Subsingleton Q.obj.carrier := by
  let instDeltaEmptyEt : DeltaRing p PUnit.{u+1} :=
    ⟨fun _ => 0, rfl, rfl, fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  let Q : Prism p PUnit.{u+1} :=
    { ideal := ⊤
      invertible := Module.Invertible.congr Submodule.topEquiv.symm
      isDerivedComplete := by rw [sup_top_eq]; exact isDerivedComplete_top_iff.mpr inferInstance
      natCast_mem_sup := by rw [top_sup_eq]; exact Submodule.mem_top }
  have hb : Q.IsBounded := by
    have : Subsingleton (PUnit.{u+1} ⧸ Q.ideal) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Q.isBounded_iff.mpr ⟨0, fun _ _ => Subsingleton.elim _ _⟩
  exact ⟨⟨PrismCat.of Q, hb⟩, inferInstanceAs (Subsingleton PUnit.{u+1})⟩

private theorem zero_test :
    ∃ T : Under P, Nonempty (IsTerminal T) ∧ ∀ n, IsEmpty (testLevel T.right n) := by
  obtain ⟨Q, hQ⟩ := zero_prism.{u} p
  let f (B : BP.{u} p) : B ⟶ Q :=
    ObjectProperty.homMk (show Prism.Hom B.obj.prism Q.obj.prism from
      { toRingHom :=
          { toFun := fun _ => 0
            map_zero' := rfl
            map_one' := Subsingleton.elim _ _
            map_add' := fun _ _ => Subsingleton.elim _ _
            map_mul' := fun _ _ => Subsingleton.elim _ _ }
        isDeltaMap := ⟨fun _ => Subsingleton.elim _ _⟩
        map_ideal_le := by
          intro x _
          rw [Subsingleton.elim x 0]
          exact Q.obj.prism.ideal.zero_mem })
  have uniq {B : BP.{u} p} (a b : B ⟶ Q) : a = b := by
    apply ObjectProperty.hom_ext
    apply Prism.Hom.ext
    exact RingHom.ext fun _ => Subsingleton.elim _ _
  refine ⟨Under.mk (f P), ⟨IsTerminal.ofUniqueHom
    (fun U => Under.homMk (f U.right) (uniq _ _)) ?_⟩, ?_⟩
  · intro U a
    exact Under.UnderMorphism.ext (uniq _ _)
  · intro n
    have : testIdeal Q n = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr ((Subsingleton.elim (0 : Q.obj.carrier) 1) ▸
        (testIdeal Q n).zero_mem)
    exact PrimeSpectrum.isEmpty_iff_subsingleton.mpr (Ideal.Quotient.subsingleton_iff.mpr this)

/-- Every test admits a unique arrow from the pointed zero prism. -/
theorem exists_initial_test : ∃ Z : Site P X, Nonempty (IsInitial Z) := by
  obtain ⟨T, ⟨ht⟩, hem⟩ := zero_test P
  let x : testPoint P X T :=
    { app := fun _ => isInitialOfIsEmpty.to _
      over := fun _ => isInitialOfIsEmpty.hom_ext _ _
      naturality := fun _ => isInitialOfIsEmpty.hom_ext _ _ }
  let Z : Site P X := op (AsSmall.up.obj ((points P X).elementsMk T x))
  let f (U : Site P X) : Z ⟶ U := Quiver.Hom.op (ULift.up
    (Functor.Elements.homMk (ht.from (ULift.down U.unop).obj)
      (testPoint.ext (T := T) (X := X) (funext fun _ => isInitialOfIsEmpty.hom_ext _ _))))
  refine ⟨Z, ⟨IsInitial.ofUniqueHom f ?_⟩⟩
  intro U a
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  apply Functor.Elements.hom_ext
  exact ht.hom_ext _ _

/-- In the topology generated in Basic by singleton arrows, every covering
sieve contains an arrow. This includes sieves on the pointed zero prism. -/
theorem flat_cover_nonempty {U : Site P X} (S : Sieve U) (hs : S ∈ flatTopology P X U) :
    ∃ (V : Site P X) (f : V ⟶ U), S f := by
  obtain ⟨T, ⟨ht⟩, _⟩ := zero_test P
  have ro : GrothendieckTopology.RightOreCondition (Under P)ᵒᵖ :=
    fun {_ Y Z} _ _ => ⟨op T, (ht.from Y.unop).op, (ht.from Z.unop).op,
      Quiver.Hom.unop_inj (ht.hom_ext _ _)⟩
  have le : testTopology P ≤ GrothendieckTopology.atomic ro := by
    apply sInf_le
    rintro _ _ ⟨V, f, hf, _⟩
    exact ⟨V, f, hf⟩
  have hm : S.functorPushforward (forgetPoint (points P X)) ∈
      GrothendieckTopology.atomic ro ((forgetPoint (points P X)).obj U) := le _ hs
  obtain ⟨_, _, V, f, _, hf, _⟩ := hm
  exact ⟨V, f, hf⟩

end SingletonCovers

section ConstantSheaf

variable (S : Type (u+1)) [CommRing S]

private theorem constant_flat (M : ModuleCat.{u+1} S) :
    Presheaf.IsSheaf (flatTopology P X) ((Functor.const _).obj M) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat.{u+1} S)),
    isSheaf_iff_isSheaf_of_type]
  obtain ⟨Z, ⟨hz⟩⟩ := exists_initial_test P X
  intro U R hr x hx
  obtain ⟨V, f, hf⟩ := flat_cover_nonempty P X R hr
  refine ⟨@x V f hf, ?_, fun y hy => @hy V f hf⟩
  intro W g hg
  exact hx (hz.to V) (hz.to W) hf hg (hz.hom_ext _ _)

private theorem zero_at_empty (M : (FormalEt X)ᵒᵖ ⥤ ModuleCat.{u+1} S)
    (hM : Presheaf.IsSheaf (JEt X) M) :
    IsZero (M.obj (op (FormalEt.empty P X))) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat.{u+1} S)),
    isSheaf_iff_isSheaf_of_type] at hM
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun _ _ => (hM.isSeparated _ (empty_cover P X)).ext fun _ _ h => False.elim h⟩

private theorem constant_limit_nonzero {C : Type (u+1)} [SmallCategory C] (c : C)
    (M : ModuleCat.{u+1} S) (hm : ¬ IsZero M) :
    ¬ IsZero (limit ((Functor.const C).obj M)) := by
  intro h
  let F := (Functor.const C).obj M
  let s : Cone F := ⟨M, 𝟙 F⟩
  have e : limit.lift F s ≫ limit.π F c = 𝟙 M := limit.lift_π s c
  apply hm
  rw [IsZero.iff_id_eq_zero, ← e, h.eq_of_tgt (limit.lift F s) 0, zero_comp]

/-- Obstruction to using BS Construction 4.4 for *arbitrary* module sheaves with
the singleton-cover convention of Basic. A nonzero constant presheaf is a
flat sheaf. Its slice families on the empty chart still contain the constants,
whereas étale sheaves vanish there. This does not apply to the structure sheaf. -/
theorem exists_sliceFamilies_not_sheaf (M : ModuleCat.{u+1} S) (hm : ¬ IsZero M) :
    ∃ F : Sheaf (flatTopology P X) (ModuleCat.{u+1} S),
      ¬ Presheaf.IsSheaf (JEt X) (sliceFamilies X S F) := by
  let F : Sheaf (flatTopology P X) (ModuleCat.{u+1} S) :=
    ⟨(Functor.const _).obj M, constant_flat P X S M⟩
  refine ⟨F, fun h => ?_⟩
  obtain ⟨Z, _⟩ := exists_initial_test P (FormalEt.empty P X).obj
  exact constant_limit_nonzero S (op Z) M hm (zero_at_empty P X S _ h)

/-- Passing to arbitrary injectives cannot fix the empty-cover obstruction.
Embedding the constant sheaf into an injective still leaves a nonzero
module of compatible families on the empty chart. -/
theorem exists_injective_sliceFamilies_not_sheaf (M : ModuleCat.{u+1} S) (hm : ¬ IsZero M) :
    ∃ I : Sheaf (flatTopology P X) (ModuleCat.{u+1} S), Injective I ∧
      ¬ Presheaf.IsSheaf (JEt X) (sliceFamilies X S I) := by
  let F : Sheaf (flatTopology P X) (ModuleCat.{u+1} S) :=
    ⟨(Functor.const _).obj M, constant_flat P X S M⟩
  let I := Injective.under F
  let V := FormalEt.empty P X
  let G := restrictPoints (testTopology P) S (pointMap V.hom) ⋙
    globalSections S (onElements (points P V.obj) (testTopology P))
  refine ⟨I, inferInstanceAs (Injective (Injective.under F)), fun h => ?_⟩
  have hz : IsZero (G.obj I) := zero_at_empty P X S _ h
  have m : Mono (G.map (Injective.ι F)) := by
    have : PreservesFiniteLimits (globalSections S
        (onElements (points P V.obj) (testTopology P))) :=
      inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ (ModuleCat.{u+1} S) ⋙ lim))
    have hmι : Mono (Injective.ι F) := inferInstance
    exact @Functor.map_mono _ _ _ _ G _ _ _ (Injective.ι F) hmι
  obtain ⟨Z, _⟩ := exists_initial_test P V.obj
  apply constant_limit_nonzero S (op Z) M hm
  change IsZero (G.obj F)
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (G.map (Injective.ι F))]
  exact hz.eq_of_tgt _ _

end ConstantSheaf

section Resolutions

open DerivedCategory
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {B D : Type*} [Category* B] [Abelian B] [Category* D] [Abelian D]
    [EnoughInjectives D] [TauCeti.HasKInjectiveResolutions D]
    {L : B ⥤ D} {U : D ⥤ B} [L.Additive] [U.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]

private theorem local_of_iso {K M : DerivedCategory B} (e : K ≅ M) (h : IsLocalComplex L M) :
    IsLocalComplex L K := by
  intro T hT g
  rw [← cancel_mono e.hom, h T hT (g ≫ e.hom), zero_comp]

/-- A bounded below complex of sheaves acyclic for inclusion represents
a local complex of presheaves. -/
theorem local_of_acyclic (a : L ⊣ U) (K : CochainComplex.Plus D)
    (h : ∀ n, U.rightAcyclic (K.obj.X n)) :
    IsLocalComplex L (Q.obj ((U.mapHomologicalComplex (.up ℤ)).obj K.obj)) := by
  obtain ⟨n, hn⟩ := K.property
  have : K.obj.IsStrictlyGE n := hn
  obtain ⟨I, hI, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let J := (InjectiveObject.ι D).mapCochainComplexPlus.obj I
  have hj : ∀ m, Injective (J.obj.X m) := fun m => (I.obj.X m).property
  have : J.obj.IsStrictlyGE n := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)] at hI
    exact hI
  have : CochainComplex.IsKInjective J.obj := CochainComplex.isKInjective_of_injective J.obj n
  have : QuasiIso i.hom := hi
  have : QuasiIso ((U.mapHomologicalComplex (.up ℤ)).map i.hom) :=
    U.quasiIso_mapHomologicalComplex_of_rightAcyclic i.hom K.property J.property h
      (fun m => U.rightAcyclic_of_injective (J.obj.X m))
  exact local_of_iso (asIso (Q.map ((U.mapHomologicalComplex (.up ℤ)).map i.hom)) ≪≫
    (U.rightDerivedFunctorObjIso J.obj).symm) (local_of_derived_inclusion a _)

private theorem acyclic_unit {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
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
  have : IsIso (Plus.Q.map i) := Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ hi
  have : IsIso ((F.mapCochainComplexPlus ⋙ Plus.Q).map i) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso B) (F.mapCochainComplexPlus.map i) hF
  have : IsIso (F.rightDerivedFunctorPlusUnit.app I ≫
      (Plus.Q ⋙ F.rightDerivedFunctorPlus).map i) := by
    rw [← F.rightDerivedFunctorPlusUnit.naturality i]
    infer_instance
  have : IsIso ((Plus.Q ⋙ F.rightDerivedFunctorPlus).map i) :=
    F.rightDerivedFunctorPlus.map_isIso (Plus.Q.map i)
  exact IsIso.of_isIso_comp_right _ ((Plus.Q ⋙ F.rightDerivedFunctorPlus).map i)

/-- A criterion using ordinary sheaves and acyclic objects. It suffices to
resolve the coefficients by F-acyclic objects whose images are sheaves
acyclic for the inclusion U. No descent of arbitrary F-values is required. -/
theorem local_of_resolution {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    (a : L ⊣ U) (F : C ⥤ B) [F.Additive] {M : C} {I : CochainComplex.Plus C}
    (i : inDegreeZero M ⟶ I) (hi : QuasiIso i.hom)
    (hF : ∀ n, F.rightAcyclic (I.obj.X n))
    (hs : ∀ n, IsIso (a.unit.app (F.obj (I.obj.X n))))
    (hU : ∀ n, U.rightAcyclic (L.obj (F.obj (I.obj.X n)))) :
    IsLocalComplex L (Plus.ι.obj (F.rightDerivedFunctorPlus.obj
      (Plus.Q.obj (inDegreeZero M)))) := by
  have : IsIso (Plus.Q.map i) := Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ hi
  have := acyclic_unit F I hF
  let K := F.mapCochainComplexPlus.obj I
  let η := (NatTrans.mapHomologicalComplex a.unit (.up ℤ)).app K.obj
  have : ∀ n, IsIso (η.f n) := hs
  have := HomologicalComplex.Hom.isIso_of_components η
  exact local_of_iso (Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso (asIso (Plus.Q.map i)) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app I)).symm) ≪≫ Q.mapIso (asIso η))
    (local_of_acyclic a (L.mapCochainComplexPlus.obj K) hU)

/-- A sufficient resolution criterion for the structure modules. The hypotheses
refer to the individual terms, prior to deriving the functor of slice sections. -/
theorem descent_of_resolution
    {I : CochainComplex.Plus (Sheaf (flatTopology P X) (ModuleCat.{u+1} (ULift.{u+1} A)))}
    (i : inDegreeZero (deltaO P X) ⟶ I) (hi : QuasiIso i.hom)
    (hF : ∀ n, (sliceSections X (ULift.{u+1} A)).rightAcyclic (I.obj.X n))
    (hs : ∀ n, Presheaf.IsSheaf (JEt X) (sliceFamilies X (ULift.{u+1} A) (I.obj.X n)))
    (hU : ∀ n, (sheafToPresheaf (JEt X) (ModuleCat.{u+1} (ULift.{u+1} A))).rightAcyclic
      ((presheafToSheaf (JEt X) _).obj (sliceFamilies X (ULift.{u+1} A) (I.obj.X n)))) :
    HasEtaleDescent P X :=
  local_of_resolution (sheafificationAdjunction (JEt X) (ModuleCat.{u+1} (ULift.{u+1} A)))
    (sliceSections X (ULift.{u+1} A)) i hi hF (fun n => isIso_toSheafify (JEt X) (hs n)) hU

end Resolutions

/-- Joint witness over the q-de Rham base at 2. The whole chart has a
nonempty special fibre. The empty chart has an empty cover, satisfies the
descent criterion as a target, and detects failure of the arbitrary-sheaf
formula even on this smooth affine base. -/
theorem etale_example :
    ∃ (Q : BP.{0} 2) (Y : PadicFormalTarget Q),
      SmoothPadic Q Y ∧ AffinePadic Q Y ∧ Nontrivial (Q.obj.carrier ⧸ Q.obj.prism.ideal) ∧
      Nonempty ((FormalEt.whole Y).obj.level 0) ∧
      (⊥ : Sieve (FormalEt.empty Q Y)) ∈ JEt Y (FormalEt.empty Q Y) ∧
      HasEtaleDescent Q (FormalEt.empty Q Y).obj ∧
      ∃ F : Sheaf (flatTopology Q Y) (ModuleCat.{1} (ULift.{1} Q.obj.carrier)),
        ¬ Presheaf.IsSheaf (JEt Y) (sliceFamilies Y (ULift.{1} Q.obj.carrier) F) := by
  obtain ⟨Q, _, _, _, hQ, _⟩ := nontrivial_example
  have hA : Nontrivial Q.obj.carrier :=
    (Ideal.Quotient.mk_surjective (I := Q.obj.prism.ideal)).nontrivial
  let Y := baseTarget Q
  refine ⟨Q, Y, baseTarget_smooth Q, baseTarget_affine Q, hQ, ?_, empty_cover Q Y,
    descent_of_empty Q _ (FormalEt.empty_level Q Y 0), ?_⟩
  · have ht : Nonempty (testLevel Q 0) := by
      by_contra! h
      exact (not_nontrivial_iff_subsingleton.mpr (subsingleton_of_empty_test Q h)) hA
    exact ht.map ((basePoint Q (Under.mk (𝟙 Q))).app 0)
  · apply exists_sliceFamilies_not_sheaf Q Y _ (ModuleCat.of _ (ULift.{1} Q.obj.carrier))
    intro hz
    exact (not_nontrivial_iff_subsingleton.mpr (ModuleCat.isZero_iff_subsingleton.mp hz))
      (inferInstanceAs (Nontrivial (ULift.{1} Q.obj.carrier)))


section EmptyEvaluation

open DerivedCategory

private theorem eval_zero {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [Abelian B] [Abelian C] [Abelian D] [TauCeti.HasKInjectiveResolutions B]
    (U : B ⥤ C) (E : C ⥤ D) [U.Additive] [E.Additive] [PreservesFiniteLimits E]
    [PreservesFiniteColimits E] (h : ∀ M, IsZero (E.obj (U.obj M))) (K : DerivedCategory B) :
    IsZero (E.mapDerivedCategory.obj (U.rightDerivedFunctor.obj K)) := by
  let I := (TauCeti.kInjectiveReplacement B).obj K
  let e : Q.obj I.as ≅ K := (quotientCompQhIso B).symm.app I.as ≪≫
    asIso ((TauCeti.kInjectiveReplacementAdjunction B).counit.app K)
  let M := (U.mapHomologicalComplex (.up ℤ)).obj I.as
  have hM : IsZero ((E.mapHomologicalComplex (.up ℤ)).obj M) := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.Hom.ext
    funext n
    exact (h (I.as.X n)).eq_of_src _ _
  exact (Q.map_isZero hM).of_iso (E.mapDerivedCategory.mapIso
    (U.rightDerivedFunctor.mapIso e.symm ≪≫ U.rightDerivedFunctorObjIso I.as) ≪≫
      E.mapDerivedCategoryFactors.app M)

/-- Derived sections of *any* étale complex vanish on the empty chart. -/
theorem etSections_empty (K : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u+1} (ULift.{u+1} A)))) :
    IsZero ((etSections (FormalEt.empty P X)).obj K) :=
  (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv (R := A)).symm.toRingHom).mapDerivedCategory.map_isZero
    (eval_zero (sheafToPresheaf (JEt X) (ModuleCat.{u+1} (ULift.{u+1} A)))
      ((evaluation _ _).obj (op (FormalEt.empty P X)))
      (fun M => zero_at_empty P X _ M.obj M.property) K)

/-- On the empty chart of an arbitrary X the comparison is invertible
without assuming any descent. This checks that the constant-sheaf obstruction
above disappears there for the actual structure modules. -/
theorem deltaEtComparison_empty : IsIso (deltaEtComparison P X (FormalEt.empty P X)) := by
  let V := FormalEt.empty P X
  have hu : IsZero (RGammaDeltaUp P V.obj) :=
    derived_zero (globalSections (ULift.{u+1} A) (flatTopology P V.obj)) _
      (deltaO_zero_of_empty P V.obj (FormalEt.empty_level P X 0))
  have hs : IsZero (RGammaDelta P V.obj) :=
    (ModuleCat.restrictScalars.{u+1}
      (ULift.ringEquiv (R := A)).symm.toRingHom).mapDerivedCategory.map_isZero hu
  exact ⟨0, hs.eq_of_src _ _, (etSections_empty P X (deltaEt P X)).eq_of_src _ _⟩

end EmptyEvaluation

end Masullo.Foundations.PrismaticSite
