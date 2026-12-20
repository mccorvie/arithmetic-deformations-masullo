module

public import Masullo.Foundations.PrismaticSite.BaseChange
public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import Masullo.PartII.Chapter3.PrimeBase.PrimePrism
public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBase
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePerfect
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Derived
public import Masullo.PartII.Chapter3.PrimewiseComparison.Reduced
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Tensor
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Sheaves
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineBridge_Imports

/-!
# The crystalline specialization of the ordinary prismatic site

Complete II.3.8.2, pp. 207–208. The residue square is a square of actual
bounded prisms. We use the additive derived categories throughout, retaining
the larger module universe of the two sites. The two affine comparisons of
Bhatt–Scholze are hypotheses on maps.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard
universe u

namespace Prismatic

section Bases

variable {l : ℕ} [Fact l.Prime] {T : Type u} [CommRing T] [DeltaRing l T]

/-- Keep the specified ideal definitionally, so both residue and scalar maps
can be used without casts. -/
@[expose] def withIdeal (P : Prism l T) (I : Ideal T) (h : P.ideal = I) : Prism l T :=
  ⟨I, h ▸ P.invertible, h ▸ P.isDerivedComplete, h ▸ P.natCast_mem_sup⟩

theorem withIdeal_eq (P : Prism l T) (I : Ideal T) (h : P.ideal = I) :
    withIdeal P I h = P := Prism.ext h.symm

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. A crystalline base has
Cartier ideal (p) and automatically bounded residue. -/
@[expose] def cbase (P : Prism l T) (hc : P.IsCrystalline) : BP l :=
  ⟨PrismCat.of (withIdeal P _ (P.isCrystalline_iff.mp hc)),
    (withIdeal P _ (P.isCrystalline_iff.mp hc)).isCrystalline_iff.mpr rfl |>.isBounded⟩

end Bases

variable (p : Nat.Primes)
local instance bridgeFactPrime : Fact p.val.Prime := ⟨p.property⟩

section Global
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "S" => B ⧸ IB
local notation "k" => S ⧸ Ideal.span {(p.val : S)}
local notation "π" => Ideal.Quotient.mk IB
local notation "γ" => crystallineBasePowers p N

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Transport the bounded
prism to the completed coefficient ring used in the comparison. -/
theorem completedPrism_exists :
    letI := (completedBase_delta N p).choose
    ∃ P : Prism p.val B, P.ideal = J ∧ P.IsBounded := by
  let := (completedBase_delta N p).choose
  let := G.completedDeltaRing p (N.bounded p)
  obtain ⟨P, hP, hb⟩ := G.comparison_boundedPrism p (N.bounded p)
  let e := (completedBaseEquiv G p).symm.toRingEquiv
  have hd : P.ideal = Ideal.span {algebraMap A _ (N.d p)} := by
    rw [hP, ← N.generates, Ideal.map_span, Set.image_singleton]
  have hC := (IsAdicComplete.congr_ringEquiv _ e).mpr (boundedPrism_complete P hb ⟨_, hd⟩)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast] at hC
  have hδ : DeltaRing.IsDeltaMap p.val e.toRingHom := by
    refine ⟨fun x => ?_⟩
    have hx := (completedBase_delta N p).choose_spec ((completedBaseEquiv G p).symm x)
    rw [AlgEquiv.apply_symm_apply] at hx
    exact hx.symm
  obtain ⟨Q, hQ, he⟩ := boundedPrism_of_flat_deltaMap P hb e.toRingHom
    (RingHom.Flat.of_bijective e.bijective) hδ hC
  refine ⟨Q, he.trans ?_, hQ⟩
  rw [hP, Ideal.map_map]
  exact congrArg (fun g : A →+* B => (G.J p).map g)
    (RingHom.ext (completedBaseEquiv G p).symm.commutes)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The source prism (B,J)
with the δ-structure extending the Adams operations. -/
@[expose] def completedBP : BP p.val :=
  letI := (completedBase_delta N p).choose
  let P := (completedPrism_exists p N).choose
  let h := (completedPrism_exists p N).choose_spec
  ⟨PrismCat.of (withIdeal P J h.1), show (withIdeal P J h.1).IsBounded from
    (withIdeal_eq P J h.1).symm ▸ h.2⟩

local notation "hS" => crystallineBase_prism p N γ

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The bounded prism (S,(p))
with the Frobenius induced by the quotient. -/
@[expose] def crystallineBP : BP p.val :=
  letI := (hS).choose
  let P := (hS).choose_spec.choose
  cbase P (P.isCrystalline_iff.mpr (hS).choose_spec.choose_spec.2.1)

theorem completedBP_frobenius :
    DeltaRing.frobenius p.val (completedBP p N).obj.carrier = completedFrobenius p N := by
  let := (completedBase_delta N p).choose
  let := G.completedDeltaRing p (N.bounded p)
  let e := completedBaseEquiv G p
  change DeltaRing.frobenius p.val B = completedFrobenius p N
  apply RingHom.ext
  intro b
  change DeltaRing.frobenius p.val B b = e.symm (DeltaRing.frobenius p.val _ (e b))
  rw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
    map_natCast, e.symm_apply_apply, (completedBase_delta N p).choose_spec]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The ordinary quotient is
a δ-map since Frobenius descends and p is regular on S. -/
@[expose] def crystallineProjection : completedBP p N ⟶ crystallineBP p N :=
  letI := (completedBase_delta N p).choose
  letI := (hS).choose
  ObjectProperty.homMk (⟨π, by
      apply (DeltaRing.isDeltaMap_iff_comp_frobenius
        ((Commute.isRegular_iff (fun b => mul_comm _ b)).mpr (crystallineBase_regular p N)) _).mpr
      apply RingHom.ext
      intro x
      exact (congrArg π (DFunLike.congr_fun (completedBP_frobenius p N) x)).trans
        ((hS).choose_spec.choose_spec.2.2.2.1 x),
      le_of_eq ((hS).choose_spec.choose_spec.2.2.1.trans (hS).choose_spec.choose_spec.2.1)⟩ :
        Prism.Hom (completedBP p N).obj.prism (crystallineBP p N).obj.prism)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Reduction of the actual
prism morphism gives the unique coefficient map of the crystalline square. -/
theorem crystallineProjection_residue :
    residueMap (crystallineProjection p N) = (crystalline_square p N).exists.choose := by
  apply RingHom.ext
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (DFunLike.congr_fun (crystalline_square p N).exists.choose_spec.1 b).symm

theorem crystallineBP_isCrystalline : (crystallineBP p N).obj.prism.IsCrystalline :=
  (crystallineBP p N).obj.prism.isCrystalline_iff.mpr rfl

variable (G) in
/-- Paper: Complete Equation (II.3.8.2.1), p. 207. Ordinary specialization
to k via the quotient by IB, with no Adams operation. -/
@[expose] def ordinaryResidue : A ⧸ G.I →+* k :=
  (Ideal.Quotient.mk _).comp (Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The two compositions to
k agree, with exactly one Frobenius on the ordinary side. -/
theorem crystallineProjection_square :
    (residueMap (crystallineProjection p N)).comp (completedResidue G p) =
      (residueMap (crysEnd (crystallineBP p N) (crystallineBP_isCrystalline p N))).comp (ordinaryResidue p G) := by
  rw [crystallineProjection_residue]
  refine (crystallineBase_square p N γ).trans ?_
  apply RingHom.ext
  intro x
  exact (crystallineBase_residue_apply p γ (ordinaryResidue p G x)).trans
    (crysEnd_residue (crystallineBP p N) (crystallineBP_isCrystalline p N) _).symm

end Global

section Geometry
variable {l : ℕ} [Fact l.Prime] {P Q R : BP.{u} l}

theorem level_square (a : P ⟶ Q) (n : ℕ) :
    baseChangeLevel a n ≫ baseMap P n =
      baseMap Q n ≫ Spec.map (CommRingCat.ofHom (residueMap a)) := by
  unfold baseChangeLevel baseMap
  erw [← Spec.map_comp, ← Spec.map_comp]
  rfl

-- Pasting the three squares remembers the projection to X as well as the
-- structure map. Both are needed for compatibility with restriction.
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (a : P ⟶ Q) (σ : Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)) ⟶ Y)

local notation "U" => PadicFormalTarget.ofScheme P (pullback.snd f σ)
local notation "V" => bc a U

@[expose] def toScheme (n : ℕ) : (V).level n ⟶ X :=
  bcFst a U n ≫ pullback.fst _ _ ≫ pullback.fst f σ

theorem toScheme_step (n : ℕ) :
    (V).step n ≫ toScheme f a σ (n+1) = toScheme f a σ n := by
  rw [toScheme, ← Category.assoc, bcFst_step, Category.assoc]
  exact congrArg (bcFst a U n ≫ ·) (pullback.lift_fst_assoc _ _ _ _)

theorem toScheme_cartesian (n : ℕ) :
    IsPullback (toScheme f a σ n) ((V).proj n) f
      (baseMap Q n ≫ Spec.map (CommRingCat.ofHom (residueMap a)) ≫ σ) := by
  rw [← Category.assoc, ← level_square, Category.assoc]
  exact (IsPullback.of_hasPullback ((U).proj n) (baseChangeLevel a n)).paste_horiz
    ((IsPullback.of_hasPullback (pullback.snd f σ) (baseMap P n)).paste_horiz
      (IsPullback.of_hasPullback f σ))

@[expose] def sameFibre {T W : PadicFormalTarget Q} {g : ∀ n, baseLevel Q n ⟶ Y}
    (x : ∀ n, T.level n ⟶ X) (y : ∀ n, W.level n ⟶ X)
    (hx : ∀ n, IsPullback (x n) (T.proj n) f (g n))
    (hy : ∀ n, IsPullback (y n) (W.proj n) f (g n))
    (sx : ∀ n, T.step n ≫ x (n+1) = x n) (sy : ∀ n, W.step n ≫ y (n+1) = y n) :
    T ⟶ W where
  app n := (IsPullback.isoIsPullback _ _ (hx n) (hy n)).hom
  «over» n := IsPullback.isoIsPullback_hom_snd _ _ _ _
  naturality n := by
    apply (hy (n+1)).hom_ext
    · rw [Category.assoc, Category.assoc, sy, IsPullback.isoIsPullback_hom_fst, sx,
        IsPullback.isoIsPullback_hom_fst]
    · rw [Category.assoc, Category.assoc, (W.cartesian n).w, IsPullback.isoIsPullback_hom_snd,
        (T.cartesian n).w, ← Category.assoc, IsPullback.isoIsPullback_hom_snd]

/-- Two factorizations of the same residue map give isomorphic completed
fibres, by pullback uniqueness at every precision. -/
@[expose] def fibreIso (b : R ⟶ Q) (τ : Spec (CommRingCat.of (R.obj.carrier ⧸ R.obj.prism.ideal)) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom (residueMap a)) ≫ σ =
      Spec.map (CommRingCat.ofHom (residueMap b)) ≫ τ) :
    V ≅ bc b (PadicFormalTarget.ofScheme R (pullback.snd f τ)) := by
  let x := toScheme f a σ
  let y := toScheme f b τ
  have hx := toScheme_cartesian f a σ
  have hy := toScheme_cartesian f b τ
  rw [h] at hx
  have sx := toScheme_step f a σ
  have sy := toScheme_step f b τ
  refine ⟨sameFibre f x y hx hy sx sy, sameFibre f y x hy hx sy sx, ?_, ?_⟩
  · apply PadicFormalTarget.Hom.ext
    exact funext fun n => (IsPullback.isoIsPullback _ _ (hx n) (hy n)).hom_inv_id
  · apply PadicFormalTarget.Hom.ext
    exact funext fun n => (IsPullback.isoIsPullback _ _ (hy n) (hx n)).hom_inv_id

end Geometry

section Twist

variable {l : ℕ} [Fact l.Prime] {T : Type u} [CommRing T] [DeltaRing l T]
  (P : Prism l T) (hc : P.IsCrystalline)
  {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Geometric pullback of the
ordinary scheme along absolute residue Frobenius. The level maps in `bc`
are induced by `crysEnd_residue`, including over imperfect residue rings. -/
@[expose] def twistedOver : PadicFormalTarget (cbase P hc) :=
  bc (crysEnd (cbase P hc) ((cbase P hc).obj.prism.isCrystalline_iff.mpr rfl))
    (PadicFormalTarget.ofScheme (cbase P hc) g)

end Twist

section Adams

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Formal completion of the
Adams pullback over C, with its actual maps at each precision. -/
@[expose] def adamsOver : PadicFormalTarget (completedBP p N) :=
  PadicFormalTarget.ofScheme _ (pullback.snd f (Spec.map (CommRingCat.ofHom (completedResidue G p))))

local notation "Q" => crystallineBP p N
local notation "U" => pullback.snd f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The residue square identifies
the base-changed Adams target with the single Frobenius twist of Xₖ.
The identification commutes with the transitions in the formal target. -/
@[expose] def adamsTwistIso :
    bc (crystallineProjection p N) (adamsOver p N f) ≅
      twistedOver (Q).obj.prism (crystallineBP_isCrystalline p N) U :=
  fibreIso f (crystallineProjection p N) (Spec.map (CommRingCat.ofHom (completedResidue G p)))
    (crysEnd Q (crystallineBP_isCrystalline p N))
    (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) (by
      erw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) (crystallineProjection_square p N))

end Adams

section Descent

open StacksDraft.Perfect CoefficientReduction
variable {R T : Type u} [CommRing R] [CommRing T]

-- Raise modules and then transport the coefficient action. This is the
-- universe in which the injective diagrams computing sections live.
private theorem perfect_lift (q : R →+* T)
    (hp : letI := q.toModule; IsPerfectModule (R := R) T) :
    IsPerfect ((DerivedCategory.singleFunctor (ModuleCat.{u+1} (ULift.{u+1} R)) 0).obj
      ((ModuleCat.restrictScalars q.ulift).obj (ModuleCat.of _ (ULift.{u+1} T)))) := by
  let := q.toModule
  let F := ModuleCat.uliftFunctor.{u+1,u} R
  let E := ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := R)).toRingHom
  let M := ModuleCat.of R T
  let K := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M
  have h : IsPerfect (F.mapDerivedCategory.obj K) := by
    obtain ⟨L, a, b, ha, hb, hf, hj, ⟨e⟩⟩ := hp
    refine ⟨(F.mapHomologicalComplex (.up ℤ)).obj L, a, b, inferInstance, inferInstance,
      ?_, ?_, ⟨F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app L⟩⟩
    · intro i
      have := hf i
      exact Module.Finite.equiv (ULift.moduleEquiv (R := R) (M := L.X i)).symm
    · intro i
      have := hj i
      exact Module.Projective.of_equiv (ULift.moduleEquiv (R := R) (M := L.X i)).symm
  have h' := isPerfect_restrictScalars_ringEquiv.{u,u+1,u+1}
    (ULift.ringEquiv.{u,u+1} (R := R)) _ h
  exact isPerfect_of_iso.{u+1,u+1} (((E.mapDerivedCategorySingleFunctor 0).app (F.obj M)).symm ≪≫
    E.mapDerivedCategory.mapIso ((F.mapDerivedCategorySingleFunctor 0).app M).symm) h'

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB

include N in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Tensoring with S commutes
with descent. After restriction to B, the perfect tensor model preserves
quasi-isomorphisms and all small limits, agrees with extension on K-flat
complexes, and sends bounded below injective diagrams to K-injective ones.
In particular applying it before or after the limit of an injective resolution
computes the same derived object. No perfectness of φ_S is used. -/
theorem crystallineTensor_descent :
    ∃ (F : CochainComplex (ModuleCat.{u+1} (ULift.{u+1} B)) ℤ ⥤ CochainComplex (ModuleCat.{u+1} (ULift.{u+1} B)) ℤ)
      (θ : F ⟶ (ModuleCat.extendScalars (Ideal.Quotient.mk IB).ulift.{u+1,u+1}).mapHomologicalComplex (.up ℤ) ⋙
        (ModuleCat.restrictScalars (Ideal.Quotient.mk IB).ulift.{u+1,u+1}).mapHomologicalComplex (.up ℤ)),
      (∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g)) ∧
      (∀ Z, CochainComplex.KFlat.{u+1,u+1} Z → QuasiIso (θ.app Z)) ∧
      (∀ (D : Type (u+1)) [SmallCategory D], PreservesLimitsOfShape D F) ∧
      ∀ {D : Type (u+1)} [SmallCategory D] (I : CochainComplex (D ⥤ ModuleCat.{u+1} (ULift.{u+1} B)) ℤ)
        [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)],
        (diagramComplex (I.asFunctor ⋙ F)).IsKInjective ∧
        ∃ e : F.obj (limit I.asFunctor) ≅ limit (I.asFunctor ⋙ F),
          ∀ i, e.hom ≫ limit.π _ i = F.map (limit.π _ i) := by
  obtain ⟨F, θ, hf, hθ, hl, hi⟩ := perfect_tensor_model (Ideal.Quotient.mk IB).ulift.{u+1,u+1}
    (perfect_lift (Ideal.Quotient.mk IB) (crystallineBase_perfect p N))
  refine ⟨F, θ, hf, hθ, hl, ?_⟩
  intro D _ I _ _
  have := hl D
  exact ⟨hi I, preservesLimitIso F _, preservesLimitIso_hom_π _ _⟩

end Descent

section Restrictions
open Masullo.Foundations.ChartSite DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] {R : Type u} [CommRing R]
  {D : Type u} [SmallCategory D] (E : C ⥤ D ⥤ ModuleCat.{u} R) [E.Additive]
  {M : C} (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor C 0).obj M))

/-- Compare sections on a resolution to the derived limit of its values
on a diagram of tests. Uses the derived limit unit even if evaluation
does not preserve injectives. -/
@[expose] def restrictResolution (F : C ⥤ ModuleCat.{u} R) [F.Additive] (r : F ⟶ E ⋙ lim) :
    Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj I.cocomplex) ⟶
      Plus.ι.obj ((derivedLimit R D).obj (Plus.Q.obj
        (E.mapCochainComplexPlus.obj ⟨I.cocomplex, I.boundedBelow⟩))) :=
  Q.map ((NatTrans.mapHomologicalComplex r (.up ℤ)).app I.cocomplex) ≫
    Plus.ι.map ((lim : (D ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightDerivedFunctorPlusUnit.app
      (E.mapCochainComplexPlus.obj ⟨I.cocomplex, I.boundedBelow⟩))

/-- Augment a diagram of rings in degree zero into the evaluated resolution
before taking its derived limit. -/
@[expose] def augmentResolution {L : D ⥤ ModuleCat.{u} R} (a : L ⟶ E.obj M) :
    Plus.ι.obj ((derivedLimit R D).obj (Plus.Q.obj (inDegreeZero L))) ⟶
      Plus.ι.obj ((derivedLimit R D).obj (Plus.Q.obj
        (E.mapCochainComplexPlus.obj ⟨I.cocomplex, I.boundedBelow⟩))) :=
  Plus.ι.map ((derivedLimit R D).map (Plus.Q.map (ObjectProperty.homMk
    ((CochainComplex.singleFunctor _ 0).map a ≫
      (E.mapCochainComplexSingleFunctor 0).inv.app M ≫
      (E.mapHomologicalComplex (.up ℤ)).map I.ι))))

end Restrictions

section PrismaticEvaluation

open Masullo.Foundations.ChartSite DerivedCategory

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} {Y : PadicFormalTarget P}
  {D : Type (u+1)} [SmallCategory D] (d : D ⥤ (Site P Y)ᵒᵖ)

local notation "A" => P.obj.carrier
local notation "J" => flatTopology P Y

/-- Evaluate a prismatic sheaf on the pointed prisms of the diagram. -/
@[expose] def prismEval :
    Sheaf J (ModuleCat.{u+1} (ULift.{u+1} A)) ⥤ D ⥤ ModuleCat.{u+1} (ULift.{u+1} A) :=
  sheafToPresheaf J _ ⋙ (Functor.whiskeringLeft _ _ _).obj d

instance prismEval_additive : (prismEval d).Additive where
  map_add := by intros; rfl

/-- Restrict compatible families of prismatic sections. -/
@[expose] def prismRestriction :
    globalSections (ULift.{u+1} A) J ⟶ prismEval d ⋙ lim where
  app M := limit.pre M.obj d
  naturality M N f := by
    change lim.map f.hom ≫ limit.pre N.obj d =
      limit.pre M.obj d ≫ limMap (Functor.whiskerLeft _ f.hom)
    refine limit.hom_ext fun j => ?_
    rw [Category.assoc, Category.assoc, limit.pre_π, limMap_π, limit.pre_π_assoc,
      lim_map, limMap_π, Functor.whiskerLeft_app]

/-- The sheafification unit on the actual test rings, followed by the
resolution. Invertibility here is the test acyclicity input of BS 3.12. -/
@[expose] def prismAugmentation
    (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor _ 0).obj (deltaO P Y))) :=
  augmentResolution (prismEval d) I (Functor.whiskerLeft d
    ((sheafificationAdjunction J _).unit.app (deltaPre P Y)))

end PrismaticEvaluation

section CrystallineEvaluation

open Crystalline Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Stacks.SheafOfModules (uliftUnit)
open DerivedCategory
attribute [local instance high] instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat

variable {S : Type u} [CommRing S] [Algebra (DividedPowers.IntegersAtPrime p.val) S]
  (γ : DividedPowers (Ideal.span {(p.val : S)}))
  {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
  {D : Type (u+1)} [SmallCategory D]
  (t : D ⥤ (CrystallineThickening (CrystallineTower.site p γ g))ᵒᵖ)

local notation "W" => CrystallineTower.site p γ g
local notation "r" => CrystallineTower.scalars p γ g

/-- Evaluate a crystal on a diagram of genuine small-site PD thickenings.
The base acts via its global functions on each thickening. -/
@[expose] def crysEval : ModuleSheaf W ⥤ D ⥤ ModuleCat.{u+1} (ULift.{u+1} S) :=
  CrystallineTower.Linear.coefficients W ⋙ sheafToPresheaf _ _ ⋙
    (Functor.whiskeringLeft _ _ _).obj t ⋙
    (Functor.whiskeringRight _ _ _).obj
      (ModuleCat.restrictScalars (RingHom.comp r ULift.ringEquiv.toRingHom))

instance crysEval_additive : (crysEval p γ g t).Additive where
  map_add := by intros; rfl

/-- Restrict families on the full small crystalline site to the given
thickenings, retaining the scalar action of S. -/
@[expose] def crysRestriction :
    CrystallineTower.sections p γ g ⋙
        ModuleCat.restrictScalars (ULift.ringEquiv.{u,u+1} (R := S)).toRingHom ⟶
      crysEval p γ g t ⋙ lim where
  app M := limit.lift _ {
    pt := (ModuleCat.restrictScalars (ULift.ringEquiv.{u,u+1} (R := S)).toRingHom).obj
      ((CrystallineTower.sections p γ g).obj M)
    π := {
      app i := ModuleCat.ofHom {
        toFun := fun x => (show M.sections from x).eval (t.obj i)
        map_add' := fun _ _ => rfl
        map_smul' := fun a x =>
          (baseSmul_val_app W ((r) a.down) M (t.obj i) _).symm }
      naturality i j f := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact ((show M.sections from x).property (t.map f)).symm } }
  naturality M N h := by
    apply limit.hom_ext
    intro i
    erw [Category.assoc, limit.lift_π, Category.assoc, lim_map, limMap_π, limit.lift_π_assoc]
    rfl

/-- The actual crystalline augmentation. Its invertibility says the chosen
diagram of thickenings computes crystalline sections. -/
@[expose] def crysAugmentation :=
  restrictResolution (crysEval p γ g t) (CrystallineTower.resolution p γ g)
    _ (crysRestriction p γ g t)

end CrystallineEvaluation

private theorem descend_transformation {R : Type*} [CommRing R] {J : Type*} [Category* J]
    {F G H : J ⥤ ModuleCat.{u+1} R} (a : F ⟶ G) (b : F ⟶ H)
    (h : ∀ i, Function.Surjective (a.app i) ∧
      LinearMap.ker (a.app i).hom ≤ LinearMap.ker (b.app i).hom) :
    ∃! c : G ⟶ H, a ≫ c = b := by
  let v (i : J) : G.obj i ⟶ H.obj i :=
    ModuleCat.ofHom ((a.app i).hom.liftOfSurjective (h i).1 ⟨(b.app i).hom, (h i).2⟩)
  have hv (i) : a.app i ≫ v i = b.app i :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply (h i).1 (h i).2)
  have he (i) : Epi (a.app i) := (ModuleCat.epi_iff_surjective _).mpr (h i).1
  refine ⟨⟨v, ?_⟩, NatTrans.ext (funext hv), ?_⟩
  · intro i j f
    apply (cancel_epi (a.app i)).mp
    rw [← Category.assoc, ← a.naturality, Category.assoc, hv, b.naturality,
      ← Category.assoc, hv]
  · intro w hw
    apply NatTrans.ext
    funext i
    apply (cancel_epi (a.app i)).mp
    exact (NatTrans.congr_app hw i).trans (hv i).symm

section Comparison

open Crystalline Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Stacks.SheafOfModules (uliftUnit)
open Masullo.Foundations.ChartSite DerivedCategory
attribute [local instance high] instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
attribute [local instance] CrystallineTower.products

variable {S : Type u} [CommRing S] [DeltaRing p.val S]
  (P : Prism p.val S) (hc : P.IsCrystalline)
  [Algebra (DividedPowers.IntegersAtPrime p.val) S]
  (γ : DividedPowers (Ideal.span {(p.val : S)}))
  {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))

local notation "Q₀" => cbase P hc
local notation "Y" => twistedOver P hc g
local notation "W" => CrystallineTower.site p γ g
local notation "O" => SmallSite.structureSheaf W

/-- Paper: BS Theorem 5.2, pp. 46–47. The test point of a PD envelope on
the twist, projected back to Z. In particular its coefficients use the
residue of φ, even if the residue field is imperfect. -/
@[expose] def projectedPoint (b : (Site Q₀ Y)ᵒᵖ) :
    testLevel ((toUnder Q₀ Y).obj b).right 0 ⟶ Z :=
  let x : testPoint Q₀ Y ((toUnder Q₀ Y).obj b) := (AsSmall.down.obj b.unop.unop).val
  x.app 0 ≫ bcFst (crysEnd Q₀ ((Q₀).obj.prism.isCrystalline_iff.mpr rfl))
    (PadicFormalTarget.ofScheme Q₀ g) 0 ≫ pullback.fst g _

variable {D : Type (u+1)} [SmallCategory D]
  (d : D ⥤ (Site (cbase P hc) (twistedOver P hc g))ᵒᵖ)
  (t : D ⥤ (CrystallineThickening (CrystallineTower.site p γ g))ᵒᵖ)

/-- Paper: BS Theorem 5.2, p. 47. A diagram of the PD envelopes with
their Frobenius points. The indices may include both simplex and precision.
The map to functions on each thickening is reduction modulo a positive
power of p. For each function on Z there is a lift, and *every* such lift
gives the specified prismatic point by taking its pth power modulo p.
Linearity in the lifted S-module category enforces the base action. -/
structure FrobeniusReduction where
  map : d ⋙ deltaPre Q₀ Y ⟶ (crysEval p γ g t).obj (uliftUnit.{u+1} O)
  reduction : ∀ i,
    let B := ((toUnder Q₀ Y).obj (d.obj i)).right
    let T := (t.obj i).unop.obj
    ∃ r : B.obj.carrier →+* Γ(T.thickening.target.scheme, ⊤),
      B.obj.prism.IsCrystalline ∧ IsAffine T.thickening.target.scheme ∧
      Function.Surjective r ∧ (∃ n : ℕ, RingHom.ker r = Ideal.span {(p.val : B.obj.carrier)} ^ (n+1)) ∧
      (∀ x, map.app i (ULift.up x) = ULift.up (r x)) ∧
      ∀ z : Γ(Z, ⊤),
        let lifts := fun x => T.thickening.immersion.appTop.hom (r x) = T.toX.appTop.hom z
        (∃ x, lifts x) ∧ ∀ x, lifts x →
          (projectedPoint p P hc g (d.obj i)).appTop.hom z =
            (Scheme.ΓSpecIso _).inv.hom (Ideal.Quotient.mk (testIdeal B 0) (x ^ p.val))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The Frobenius of the test
prisms induces a unique semilinear transformation on the finite PD values.
Naturality includes both the simplicial operators and the reductions.
The proof uses preservation of the actual kernels (p^(n+1)). -/
theorem FrobeniusReduction.frobenius (η : FrobeniusReduction p P hc γ g d t) :
    let U := ModuleCat.restrictScalars.{u+1} (DeltaRing.frobenius p.val S).ulift.{u+1,u+1}
    let L := (crysEval p γ g t).obj (uliftUnit.{u+1} O)
    ∃! v : L ⟶ L ⋙ U, η.map ≫ v =
      Functor.whiskerLeft d (deltaPreFrob Q₀ Y) ≫ Functor.whiskerRight η.map U := by
  intro U L
  apply descend_transformation
  intro i
  obtain ⟨r, _, _, hs, ⟨n, hn⟩, he, _⟩ := η.reduction i
  let B := ((toUnder Q₀ Y).obj (d.obj i)).right
  constructor
  · intro y
    obtain ⟨x, hx⟩ := hs y.down
    exact ⟨ULift.up x, (he x).trans (congrArg ULift.up hx)⟩
  · intro z hz
    let x : B.obj.carrier := z.down
    have hx : x ∈ RingHom.ker r := by
      rw [RingHom.mem_ker]
      exact congrArg ULift.down ((he x).symm.trans (LinearMap.mem_ker.mp hz))
    have hφ : DeltaRing.frobenius p.val B.obj.carrier x ∈ RingHom.ker r := by
      rw [hn, Ideal.span_singleton_pow] at hx ⊢
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
      rw [hy, map_mul, map_pow, map_natCast]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    apply LinearMap.mem_ker.mpr
    exact (he _).trans (congrArg ULift.up (RingHom.mem_ker.mp hφ))

variable (I : CochainComplex.InjectiveResolution
  ((CochainComplex.singleFunctor _ 0).obj (deltaO (cbase P hc) (twistedOver P hc g))))

/-- Paper: BS Theorem 5.2, pp. 46–47. Restrict to the Frobenius points,
use acyclicity of the prismatic structure rings, then reduce on the PD
thickenings *before* taking derived limits. The second augmentation is
crystalline descent. Neither input compares the two cohomology theories. -/
@[expose] def crysMap [Smooth g] [IsAffine Z]
    (η : FrobeniusReduction p P hc γ g d t)
    [hΔ : IsIso (prismAugmentation d I)] [hC : IsIso (crysAugmentation p γ g t)] :
    (RGammaDelta Q₀ Y : DerivedCategory (ModuleCat.{u+1} S)) ⟶
      crystallineSections (D := S) p γ g (Ideal.mem_span_singleton_self _) := by
  let F := Masullo.Foundations.ChartSite.globalSections (ULift.{u+1} (Q₀).obj.carrier) (flatTopology Q₀ Y)
  let U := ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := S)).symm.toRingHom
  let a := (F.rightDerivedFunctorPlusInjectiveResolutionIso _ I).hom ≫
    restrictResolution (prismEval d) I F (prismRestriction d)
  let b := augmentResolution (crysEval p γ g t) (CrystallineTower.resolution p γ g) η.map
  let c := a ≫ @inv _ _ _ _ (prismAugmentation d I) hΔ ≫ b ≫ @inv _ _ _ _ (crysAugmentation p γ g t) hC
  exact U.mapDerivedCategory.map c ≫ U.mapDerivedCategoryFactors.hom.app _ ≫
    (CrystallineTower.baseIso p γ g).inv

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Under the affine comparison,
the prismatic sections of the twist compute the tower with the actual
crystalline restriction maps. -/
theorem crysMap_isDerivedLimit [Smooth g] [IsAffine Z]
    (η : FrobeniusReduction p P hc γ g d t)
    [IsIso (prismAugmentation d I)] [IsIso (crysAugmentation p γ g t)]
    (h5 : IsIso (crysMap p P hc γ g d t I η)) :
    Pretriangulated.IsDerivedLimit (CrystallineTower.tower p γ g)
      (RGammaDelta Q₀ Y : DerivedCategory (ModuleCat.{u+1} S)) :=
  Pretriangulated.IsDerivedLimit.of_isoObj (asIso (crysMap p P hc γ g d t I η)).symm
    (CrystallineTower.crystallineSections_isDerivedLimit p γ g (Ideal.mem_span_singleton_self _))

omit [DeltaRing p.val S] in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The crystalline side is
derived p-complete by nilpotence on each finite level and the Milnor triangle. -/
theorem crystallineSections_complete :
    _root_.IsDerivedComplete (Ideal.span {(p.val : S)})
      (crystallineSections p γ g (Ideal.mem_span_singleton_self _)) := by
  have levels (n : ℕ) : _root_.IsDerivedComplete (Ideal.span {(p.val : S)})
      (CrystallineTower.level p γ g n) := by
    apply DerivedCompleteRecurrence.isDerivedComplete_of_iso (CrystallineTower.levelIso p γ g n).symm
    apply (isDerivedComplete_restrictScalars_iff _ _ _ _ _).mpr
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    have hp : IsNilpotent (p.val : S ⧸ (Ideal.span {(p.val : S)})^(n+1)) := by
      refine ⟨n+1, ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨m, hm⟩ := (Commute.all _ y).isNilpotent_mul_right hp
    apply isDerivedCompleteAt_of_isNilpotent
    exact ⟨m, by rw [smul_pow, hm, zero_smul]⟩
  obtain ⟨_, ht⟩ := CrystallineTower.milnor p γ g
  intro a ha
  have h := isDerivedCompleteAt_pi (fun n => levels n a ha)
  exact isDerivedCompleteAt_of_distTriang ht h h

end Comparison

open KoszulCompletion CochainComplex.DerivedTensor

private theorem completeUnit_crystalline {l : ℕ} [Fact l.Prime] (Q : BP.{u} l)
    (hc : Q.obj.prism.IsCrystalline) {K : DerivedCategory (ModuleCat.{u+1} Q.obj.carrier)}
    (h : _root_.IsDerivedComplete (Ideal.span {(l : Q.obj.carrier)}) K) :
    IsIso ((completeUnit Q).app K) := by
  apply (canonicalCompletion_criterion (generators Q)
    (canonicalDerivedTensorProduct (ULift.{u+1} Q.obj.carrier)) K).mp
  rwa [span_generators, Q.obj.prism.isCrystalline_iff.mp hc, sup_idem]

section LargeQuotient

-- The quotient calculation of Classical.CrystallineSource in the
-- larger module universe used by the flat site.
open CategoryTheory.Pretriangulated CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
attribute [local instance] CrystallineTower.products

open scoped Pointwise
variable {T : Type u} [CommRing T] (I : Ideal T)
local notation "q" => Ideal.Quotient.mk I
local notation "E" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "U" => ModuleCat.restrictScalars q
local notation "R" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)

private theorem quotient_exact (d : T) (hd : I = Ideal.span {d}) (M : ModuleCat.{u+1} T) :
    Function.Exact (fun x : M => d • x) ((ModuleCat.extendRestrictScalarsAdj.{u+1} q).unit.app M) ∧
      Function.Surjective ((ModuleCat.extendRestrictScalarsAdj.{u+1} q).unit.app M) := by
  let e : ((ModuleCat.extendScalars.{u,u,u+1} q ⋙ U).obj M) ≃ₗ[T] (M ⧸ (I • (⊤ : Submodule T M))) :=
    TensorProduct.quotTensorEquivQuotSMul M I
  have he (x : M) : e ((ModuleCat.extendRestrictScalarsAdj.{u+1} q).unit.app M x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, hd,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

private def quotientMapComplex (P : CochainComplex (ModuleCat.{u+1} T) ℤ) :
    P ⟶ (R).obj ((E).obj P) where
  f i := (ModuleCat.extendRestrictScalarsAdj.{u+1} q).unit.app (P.X i)
  comm' i j _ := ((ModuleCat.extendRestrictScalarsAdj.{u+1} q).unit.naturality (P.d i j)).symm

private theorem quotientMapComplex_bot (hI : I = ⊥) (P : CochainComplex (ModuleCat.{u+1} T) ℤ) :
    IsIso (quotientMapComplex I P) := by
  have h (i : ℤ) : IsIso ((quotientMapComplex I P).f i) := by
    have h0 : I = Ideal.span {(0 : T)} := by rw [hI, Ideal.span_singleton_eq_bot.mpr rfl]
    obtain ⟨he, hs⟩ := quotient_exact I 0 h0 (P.X i)
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, hs⟩
    apply (injective_iff_map_eq_zero ((ModuleCat.extendRestrictScalarsAdj.{u+1} q).unit.app (P.X i)).hom).mpr
    intro x hx
    obtain ⟨y, hy⟩ := (he x).mp hx
    exact hy.symm.trans (zero_smul T y)
  exact HomologicalComplex.Hom.isIso_of_components _

-- Tensor the length-one free resolution of the quotient with the flat terms of P.
private theorem quotientMapComplex_shortExact (d : T) (hd : IsRegular d)
    (he : I = Ideal.span {d}) (P : CochainComplex (ModuleCat.{u+1} T) ℤ)
    (hP : ∀ i, Module.Flat T (P.X i)) :
    ∃ w : (d • 𝟙 P) ≫ quotientMapComplex I P = 0, (ShortComplex.mk _ _ w).ShortExact := by
  have w : (d • 𝟙 P) ≫ quotientMapComplex I P = 0 := by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      ((quotient_exact I d he (P.X i)).1 _).mpr ⟨x, rfl⟩)
  refine ⟨w, HomologicalComplex.shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  have := hP i
  obtain ⟨hex, hsurj⟩ := quotient_exact I d he (P.X i)
  exact ModuleCat.shortComplex_shortExact _ hex
    (Module.Flat.isSMulRegular_of_isRegular (M := P.X i) hd) hsurj

private theorem complete_quotient_complex
    (hI : I = ⊥ ∨ ∃ d : T, IsRegular d ∧ I = Ideal.span {d})
    (P : CochainComplex (ModuleCat.{u+1} T) ℤ) (hP : ∀ i, Module.Flat T (P.X i))
    {J : Ideal T} (hc : IsDerivedComplete J (Q.obj P)) :
    IsDerivedComplete J (Q.obj ((R).obj ((E).obj P))) := by
  rcases hI with h | ⟨d, hd, he⟩
  · have := quotientMapComplex_bot I h P
    exact DerivedCompleteRecurrence.isDerivedComplete_of_iso (Q.mapIso (asIso (quotientMapComplex I P))) hc
  obtain ⟨_, hs⟩ := quotientMapComplex_shortExact I d hd he P hP
  have hΔ := DerivedCategory.triangleOfSES_distinguished hs
  intro r hr
  have h := isDerivedCompleteAt_map (shiftFunctor (DerivedCategory (ModuleCat.{u+1} T)) (1 : ℤ)) _ r (hc r hr)
  exact isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang _ hΔ)) h h

private theorem complete_extend
    (hI : I = ⊥ ∨ ∃ d : T, IsRegular d ∧ I = Ideal.span {d})
    {X : DerivedCategory (ModuleCat.{u+1} T)}
    (hX : IsDerivedComplete (Ideal.span {(p.val : T)}) X) :
    IsDerivedComplete (Ideal.span {(p.val : T ⧸ I)})
      ((totalDerivedExtensionScalars.{u,u,u+1} q).functor.obj X) := by
  have eI : Ideal.span {(p.val : T ⧸ I)} = (Ideal.span {(p.val : T)}).map q := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [eI]
  apply (isDerivedComplete_restrictScalars_iff T _ q _ _).mp
  obtain ⟨P, f, hP, hflat, hf, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u,u+1} (Q.objPreimage X)
  let e := asIso (Q.map f) ≪≫ Q.objObjPreimageIso X
  have hc := DerivedCompleteRecurrence.isDerivedComplete_of_iso e.symm hX
  let L := totalDerivedExtensionScalars.{u,u,u+1} q
  have := L.comparison_isIso_of_kFlat P hP
  let j := (U).mapDerivedCategoryFactors.symm.app ((E).obj P)
  exact DerivedCompleteRecurrence.isDerivedComplete_of_iso
    (j ≪≫ (U).mapDerivedCategory.mapIso ((asIso (L.comparison.app P)).symm ≪≫ L.functor.mapIso e))
    (complete_quotient_complex I hI P hflat hc)

end LargeQuotient

section Affine
open Crystalline Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
attribute [local instance high] instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
attribute [local instance] CrystallineTower.products

variable {S : Type u} [CommRing S] [DeltaRing p.val S]
  (P : Prism p.val S) (hc : P.IsCrystalline)
  [Algebra (DividedPowers.IntegersAtPrime p.val) S]
  (γ : DividedPowers (Ideal.span {(p.val : S)}))
  {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))

theorem cbase_crystalline : (cbase P hc).obj.prism.IsCrystalline :=
  (cbase P hc).obj.prism.isCrystalline_iff.mpr rfl

local notation "Q₀" => cbase P hc
local notation "φ" => crysEnd Q₀ (cbase_crystalline p P hc)
local notation "V" => PadicFormalTarget.ofScheme Q₀ g

/-- Paper: Complete Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.4).
Apply base change to the Frobenius of the crystalline prism on the affine
open. The second comparison and the finite crystalline tower remove only
the target completion. No commutation of φ-pullback with limits is assumed. -/
theorem affineFrobenius [Smooth g] [IsAffine Z]
    [(Under.map φ).op.IsCocontinuous (testTopology Q₀) (testTopology Q₀)]
    {D : Type (u+1)} [SmallCategory D] (d : D ⥤ (Site Q₀ (twistedOver P hc g))ᵒᵖ)
    (t : D ⥤ (CrystallineThickening (CrystallineTower.site p γ g))ᵒᵖ)
    (I : CochainComplex.InjectiveResolution
      ((CochainComplex.singleFunctor _ 0).obj (deltaO Q₀ (twistedOver P hc g))))
    (η : FrobeniusReduction p P hc γ g d t)
    [IsIso (prismAugmentation d I)] [IsIso (crysAugmentation p γ g t)]
    (h4 : IsIso ((complete Q₀).map (rawBC φ V)))
    (h5 : IsIso (crysMap p P hc γ g d t I η)) :
    ∃ e : (complete Q₀).obj ((ext φ).obj (RGammaDelta Q₀ V)) ≅
        RGammaDelta Q₀ (twistedOver P hc g),
      e.hom ≫ (completeUnit Q₀).app _ = (complete Q₀).map (rawBC φ V) ∧
      Pretriangulated.IsDerivedLimit (CrystallineTower.tower p γ g)
        ((complete Q₀).obj ((ext φ).obj (RGammaDelta Q₀ V))) := by
  let c := asIso (crysMap p P hc γ g d t I η)
  have hu := completeUnit_crystalline Q₀ (cbase_crystalline p P hc)
    (DerivedCompleteRecurrence.isDerivedComplete_of_iso c.symm (crystallineSections_complete p γ g))
  let u := @asIso _ _ _ _ _ hu
  let e := asIso ((complete Q₀).map (rawBC φ V)) ≪≫ u.symm
  refine ⟨e, ?_, Pretriangulated.IsDerivedLimit.of_isoObj e.symm
    (crysMap_isDerivedLimit p P hc γ g d t I η h5)⟩
  exact (Category.assoc _ u.inv u.hom).trans
    ((congrArg ((complete Q₀).map (rawBC φ V) ≫ ·) u.inv_hom_id).trans (Category.comp_id _))

end Affine

private theorem of_complete_map {C : Type*} [Category* C] {F : C ⥤ C}
    (u : 𝟭 _ ⟶ F) {X Y : C} (f : X ⟶ Y)
    (ha : IsIso (u.app X)) (hb : IsIso (u.app Y)) (hf : IsIso (F.map f)) :
    IsIso f := by
  have : IsIso (f ≫ u.app Y) := by
    erw [u.naturality f]
    infer_instance
  exact IsIso.of_isIso_comp_right f (u.app Y)

section Projection

attribute [local instance] CrystallineTower.products
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "B" => CompletedBase G p
local notation "aB" => toCompletedBase G p
local notation "IB" => Ideal.map aB G.I
local notation "S" => B ⧸ IB
local notation "P" => completedBP p N
local notation "Q" => crystallineBP p N
local notation "π" => crystallineProjection p N
local notation "V" => adamsOver p N f
local notation "g" => pullback.snd f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))

private theorem completed_I (N : Normalization G) :
    IB = ⊥ ∨ ∃ d : B, IsRegular d ∧ IB = Ideal.span {d} := by
  rcases N.principal with h | ⟨d, hd, he⟩
  · exact Or.inl (by rw [h, Ideal.map_bot])
  · let : IsNoetherianRing A := N.noetherian
    let : Module.Flat A B := Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
    refine Or.inr ⟨aB d, isLeftRegular_iff_isRegular.mp (hd.isSMulRegular.of_flat («S» := B)), ?_⟩
    rw [he, Ideal.map_span, Set.image_singleton]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. In the site universe,
quotienting a derived p-complete B-complex by IB needs no further completion. -/
theorem projection_complete {K : DerivedCategory (ModuleCat.{u+1} B)}
    (hK : _root_.IsDerivedComplete (Ideal.span {(p.val : B)}) K) :
    IsIso ((completeUnit Q).app ((ext π).obj K)) :=
  completeUnit_crystalline Q (crystallineBP_isCrystalline p N)
    (complete_extend p IB (completed_I p N) hK)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.3).
Use α from II.3.7.1.2 in the inverse direction. The first arrow is the
uncompleted base-change map followed by the geometric residue identification.
The second arrow is the specified comparison on the twist. -/
theorem comparison [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology Q) (testTopology P)]
    {K : DerivedCategory (ModuleCat.{u+1} B)}
    (α : RGammaDelta P V ≅ K)
    (hK : _root_.IsDerivedComplete (Ideal.span {(p.val : B)}) K)
    (h4 : IsIso ((complete Q).map (rawBC π V))) :
    letI := crystallineBaseAlgebra p N
    let C := crystallineSections p (crystallineBasePowers p N) g (Ideal.mem_span_singleton_self _)
    ∀ c : RGammaDelta Q (twistedOver (Q).obj.prism (crystallineBP_isCrystalline p N) g) ⟶ C, IsIso c →
      ∃ (e : (ext π).obj K ≅ RGammaDelta Q (twistedOver (Q).obj.prism (crystallineBP_isCrystalline p N) g))
          (i : RGammaDelta Q (twistedOver (Q).obj.prism (crystallineBP_isCrystalline p N) g) ≅ C),
        e.hom = (ext π).map α.inv ≫ rawBC π V ≫
          (deltaFunctor Q).map (adamsTwistIso p N f).inv.op ∧ i.hom = c ∧
        Pretriangulated.IsDerivedLimit (CrystallineTower.tower p (crystallineBasePowers p N) g)
          ((ext π).obj K) := by
  let := crystallineBaseAlgebra p N
  intro C c hc
  let j := @asIso _ _ _ _ c hc
  let a := (deltaFunctor Q).mapIso (adamsTwistIso p N f).symm.op
  let b := a ≪≫ j
  have ht := completeUnit_crystalline Q (crystallineBP_isCrystalline p N)
    (DerivedCompleteRecurrence.isDerivedComplete_of_iso b.symm
      (crystallineSections_complete p (crystallineBasePowers p N) g))
  have hs := projection_complete p N
    (DerivedCompleteRecurrence.isDerivedComplete_of_iso α.symm hK)
  have hi := of_complete_map (completeUnit Q) (rawBC π V) hs ht h4
  let e := (ext π).mapIso α.symm ≪≫ asIso (rawBC π V) ≪≫ a
  exact ⟨e, j, rfl, rfl, Pretriangulated.IsDerivedLimit.of_isoObj (e ≪≫ j).symm
    (CrystallineTower.crystallineSections_isDerivedLimit p (crystallineBasePowers p N) g
      (Ideal.mem_span_singleton_self _))⟩

end Projection

section Gluing

open DerivedCategory Masullo.Foundations.ChartSite

variable {S : Type u} [CommRing S] {D : Type (u+1)} [SmallCategory D]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Descent of a comparison
on a basis. A coherent map of bounded below complexes of diagrams is required.
Its evaluations are identified with the specified local maps as arrows.
Thus extension of scalars can be performed *on each affine* before descent,
including for the possibly nonperfect Frobenius. -/
theorem comparison_descent
    {F G : CochainComplex.Plus (D ⥤ ModuleCat.{u+1} (ULift.{u+1} S))} (m : F ⟶ G)
    {X Y : D → DerivedCategory (ModuleCat.{u+1} S)} (a : ∀ i, X i ⟶ Y i)
    (e : ∀ i, Arrow.mk (Q.map ((((evaluation D _).obj i).mapHomologicalComplex
        (.up ℤ)).map m.hom)) ≅ Arrow.mk
        ((ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := S)).toRingHom).mapDerivedCategory.map (a i)))
    (h : ∀ i, IsIso (a i)) :
    IsIso ((derivedLimit (ULift.{u+1} S) D).map (Plus.Q.map m)) := by
  have hm : QuasiIso m.hom := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro i
    apply (isIso_Q_map_iff_quasiIso _ _).mp
    exact (Arrow.isIso_iff_isIso_of_isIso (e i).hom).mpr (by infer_instance)
  have : IsIso (Plus.Q.map m) := by
    have : IsIso (Plus.ι.map (Plus.Q.map m)) := (isIso_Q_map_iff_quasiIso _ m.hom).mpr hm
    exact isIso_of_reflects_iso _ Plus.ι
  infer_instance

end Gluing

section Affine
open Crystalline Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
attribute [local instance high] instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
attribute [local instance] CrystallineTower.products

variable {S : Type u} [CommRing S] [DeltaRing p.val S]
  (P : Prism p.val S) (hc : P.IsCrystalline)
  [Algebra (DividedPowers.IntegersAtPrime p.val) S]
  (γ : DividedPowers (Ideal.span {(p.val : S)}))
  {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))

local notation "Q₀" => cbase P hc

/-- Paper: Complete Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.3).
Affine reduction at the actual Frobenius comparison. For the global base
use crystallineProjection, adamsTwistIso and projection_complete.
The identities specify both maps, including their composite to the tower. -/
theorem affineComparison [Smooth g] [IsAffine Z]
    {T : BP.{u} p.val} (a : T ⟶ Q₀)
    [(Under.map a).op.IsCocontinuous (testTopology Q₀) (testTopology T)]
    (X : PadicFormalTarget T) (j : bc a X ≅ twistedOver P hc g)
    {K : DerivedCategory (ModuleCat.{u+1} T.obj.carrier)} (α : RGammaDelta T X ≅ K)
    (hs : IsIso ((completeUnit Q₀).app ((ext a).obj K)))
    {D : Type (u+1)} [SmallCategory D] (d : D ⥤ (Site Q₀ (twistedOver P hc g))ᵒᵖ)
    (t : D ⥤ (CrystallineThickening (CrystallineTower.site p γ g))ᵒᵖ)
    (I : CochainComplex.InjectiveResolution
      ((CochainComplex.singleFunctor _ 0).obj (deltaO Q₀ (twistedOver P hc g))))
    (η : FrobeniusReduction p P hc γ g d t)
    [IsIso (prismAugmentation d I)] [IsIso (crysAugmentation p γ g t)]
    (h4 : IsIso ((complete Q₀).map (rawBC a X)))
    (h5 : IsIso (crysMap p P hc γ g d t I η)) :
    let M := RGammaDelta Q₀ (twistedOver P hc g)
    let C := crystallineSections p γ g (Ideal.mem_span_singleton_self _)
    ∃! r : ((ext a).obj K ≅ M) × (M ≅ C),
      r.1.hom = (ext a).map α.inv ≫ rawBC a X ≫ (deltaFunctor Q₀).map j.inv.op ∧
      r.2.hom = crysMap p P hc γ g d t I η ∧
      Pretriangulated.IsDerivedLimit (CrystallineTower.tower p γ g) ((ext a).obj K) := by
  intro M C
  let i := asIso (crysMap p P hc γ g d t I η)
  let b : RGammaDelta Q₀ (bc a X) ≅ RGammaDelta Q₀ (twistedOver P hc g) :=
    (deltaFunctor Q₀).mapIso j.symm.op
  have ht := completeUnit_crystalline Q₀ (cbase_crystalline p P hc)
    (DerivedCompleteRecurrence.isDerivedComplete_of_iso i.symm (crystallineSections_complete p γ g))
  let m := (ext a).map α.inv ≫ rawBC a X ≫ b.hom
  have hm : IsIso ((complete Q₀).map m) := by
    dsimp only [m]
    erw [Functor.map_comp, Functor.map_comp]
    infer_instance
  have h := of_complete_map (completeUnit Q₀) m hs ht hm
  let e := asIso m
  refine ⟨(e,i), ⟨rfl, rfl, Pretriangulated.IsDerivedLimit.of_isoObj e.symm
    (crysMap_isDerivedLimit p P hc γ g d t I η h5)⟩, ?_⟩
  intro r hr
  exact Prod.ext (Iso.ext hr.1) (Iso.ext hr.2.1)

end Affine

section Charts

variable {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} (a : P ⟶ Q)
  [(Under.map a).op.IsCocontinuous (testTopology Q) (testTopology P)]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. On an affine étale chart
the map from the étale direct image is the restriction to tests followed
by the completed base-change map. Descent for the étale direct image
is the locality condition of EtaleDirectImage. -/
theorem chart_baseChange (X : PadicFormalTarget P) (V : FormalEt X)
    (hd : HasEtaleDescent P X)
    (h4 : IsIso ((complete Q).map (rawBC a ((forgetEt X).obj V)))) :
    IsIso ((complete Q).map ((ext a).map (deltaEtRestriction P X V hd) ≫
      rawBC a ((forgetEt X).obj V))) := by
  have := deltaEt_eval P X V hd
  rw [Functor.map_comp]
  infer_instance

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The completed comparison
on any diagram of affine opens respects all restrictions, including on
overlaps. This applies to the quotient and to crystalline Frobenius. -/
theorem completedBC_diagram {D : Type*} [Category* D]
    (U : D ⥤ (PadicFormalTarget P)ᵒᵖ)
    (h4 : ∀ i, IsIso ((complete Q).map (rawBC a (U.obj i).unop))) :
    IsIso (Functor.whiskerLeft U (Functor.whiskerRight (rawBCNat a) (complete Q))) := by
  have h (i) : IsIso ((Functor.whiskerLeft U
      (Functor.whiskerRight (rawBCNat a) (complete Q))).app i) := h4 i
  exact NatIso.isIso_of_isIso_app _

end Charts

section Compatibility

variable {l : ℕ} [Fact l.Prime] (Q : BP.{u} l) (Y : PadicFormalTarget Q)
  {K C : DerivedCategory (ModuleCat.{u+1} Q.obj.carrier)}

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The two specified
equivalences determine unique semilinear endomorphisms at both ends
compatible with the intrinsic prismatic Frobenius. Their composite
intertwines the two actions too. Identifying these transports with
independently constructed Adams and crystalline operations requires
equivariance of the respective augmentations. -/
theorem compatibleActions (e : K ≅ RGammaDelta Q Y) (i : RGammaDelta Q Y ≅ C) :
    let F := (ModuleCat.restrictScalars.{u+1}
      (DeltaRing.frobenius l Q.obj.carrier)).mapDerivedCategory
    ∃! v : (K ⟶ F.obj K) × (C ⟶ F.obj C),
      e.hom ≫ deltaFrob Q Y = v.1 ≫ F.map e.hom ∧
      i.hom ≫ v.2 = deltaFrob Q Y ≫ F.map i.hom ∧
      (e ≪≫ i).hom ≫ v.2 = v.1 ≫ F.map (e ≪≫ i).hom := by
  intro F
  let a := e.hom ≫ deltaFrob Q Y ≫ F.map e.inv
  let b := i.inv ≫ deltaFrob Q Y ≫ F.map i.hom
  have ha : e.hom ≫ deltaFrob Q Y = a ≫ F.map e.hom := by
    dsimp only [a]
    rw [Category.assoc, Category.assoc, ← F.map_comp, e.inv_hom_id,
      F.map_id, Category.comp_id]
  have hb : i.hom ≫ b = deltaFrob Q Y ≫ F.map i.hom := i.hom_inv_id_assoc _
  refine ⟨(a,b), ⟨ha, hb, ?_⟩, ?_⟩
  · change (e.hom ≫ i.hom) ≫ b = a ≫ F.map (e.hom ≫ i.hom)
    rw [Category.assoc, hb, F.map_comp, ← Category.assoc, ha, Category.assoc]
  · rintro ⟨x,y⟩ ⟨hx, hy, _⟩
    exact Prod.ext ((cancel_mono (F.map e.hom)).mp (hx.symm.trans ha))
      ((cancel_epi i.hom).mp (hy.trans hb.symm))

end Compatibility

/-- The cyclotomic base realizes the residue square with nonzero kernel
and nonzero residue ring, for every prime. The smooth affine base scheme
itself already gives a pair of compatible formal targets. -/
theorem projection_witness :
    ∃ (G : GlobalPrism (PowerSeries ℤ)) (N : Normalization G),
      (∃ x : (completedBP p N).obj.carrier, x ≠ 0 ∧
        (crystallineProjection p N).hom.toRingHom x = 0) ∧
      Nontrivial ((crystallineBP p N).obj.carrier ⧸ (crystallineBP p N).obj.prism.ideal) ∧
      ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of (PowerSeries ℤ ⧸ G.I))),
        Smooth f ∧ IsAffine X ∧ Nonempty (bc (crystallineProjection p N) (adamsOver p N f) ≅
          twistedOver (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
            (pullback.snd f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))))) := by
  obtain ⟨G, N, hI, _, hx, _⟩ := cyclotomic_line_witness p
  let x := (PowerSeries.X : PowerSeries ℤ)
  refine ⟨G, N, ⟨toCompletedBase G p x, ?_, ?_⟩, ?_,
    Spec (CommRingCat.of (PowerSeries ℤ ⧸ G.I)), 𝟙 _, inferInstance, inferInstance,
    ⟨adamsTwistIso p N _⟩⟩
  · intro hz
    apply hx
    change algebraMap (PowerSeries ℤ) (CompletedBase G p) PowerSeries.X = 0 at hz
    rw [hz, map_zero, map_zero]
  · have hm : x ∈ G.I := by rw [hI]; exact Ideal.mem_span_singleton_self _
    exact (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.map (toCompletedBase G p) G.I)).mpr
      (Ideal.mem_map_of_mem (toCompletedBase G p) hm)
  · let a := (Int.castRingHom (ZMod p.val)).comp
      (PowerSeries.constantCoeff (R := ℤ))
    let b := Ideal.Quotient.lift G.I a (by
      suffices G.I ≤ RingHom.ker a from fun _ hy => this hy
      rw [hI, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact (congrArg (Int.castRingHom (ZMod p.val)) PowerSeries.constantCoeff_X).trans (map_zero _))
    let c := Ideal.Quotient.lift (Ideal.span {(p.val : PowerSeries ℤ ⧸ G.I)}) b (by
      suffices Ideal.span {(p.val : PowerSeries ℤ ⧸ G.I)} ≤ RingHom.ker b from fun _ hy => this hy
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, ZMod.natCast_self])
    obtain ⟨e, _⟩ := crystallineBase_residueEquiv p N
    exact (c.comp e.symm.toRingHom).domain_nontrivial

section ReductionWitness

open Crystalline Crystalline.GlobalCrystallineSituation Opposite
open Stacks.SheafOfModules (uliftUnit)

variable {S : Type u} [CommRing S] [DeltaRing p.val S]
  (P : Prism p.val S) (hc : P.IsCrystalline)
  [Algebra (DividedPowers.IntegersAtPrime p.val) S]
  (γ : DividedPowers (Ideal.span {(p.val : S)}))

local notation "Q" => cbase P hc
local notation "k" => S ⧸ Ideal.span {(p.val : S)}
local notation "Z" => Spec (CommRingCat.of k)
local notation "g" => 𝟙 Z
local notation "Y" => twistedOver P hc g
local notation "U" => PadicFormalTarget.ofScheme Q g
local notation "φ" => crysEnd Q (cbase_crystalline p P hc)
local notation "W" => CrystallineTower.site p γ g

private theorem base_test : Nonempty (testPoint Q Y (Under.mk (𝟙 Q))) := by
  have h (n : ℕ) : IsIso ((Y).proj n) := by
    have : IsIso ((U).proj n) := (IsPullback.of_hasPullback g (baseMap Q n)).isIso_snd_of_isIso (by infer_instance)
    exact (IsPullback.of_hasPullback ((U).proj n) (baseChangeLevel φ n)).isIso_snd_of_isIso this
  refine ⟨fun n => testProjection Q n ≫ inv ((Y).proj n), ?_, ?_⟩
  · intro n
    change _ = testMap (𝟙 Q) n ≫ _
    rw [testMap_id, Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · intro n
    apply (cancel_mono ((Y).proj (n+1))).mp
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc, ((Y).cartesian n).w, Category.assoc, IsIso.inv_hom_id_assoc]
    exact testProjection_step Q n

private theorem base_value (x : testPoint Q Y (Under.mk (𝟙 Q))) (b : S) :
    let t := op (op (AsSmall.up.obj ((points Q Y).elementsMk _ x)))
    let r := Ideal.Quotient.mk (Ideal.span {(p.val : S)})
    (projectedPoint p P hc g t).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (r b)) =
      (Scheme.ΓSpecIso _).inv.hom (Ideal.Quotient.mk (testIdeal Q 0) (b ^ p.val)) := by
  intro t r
  let f := (Ideal.Quotient.factor (show (Q).obj.prism.ideal ≤ testIdeal Q 0 from le_sup_left)).comp
    (residueMap φ)
  have he : projectedPoint p P hc g t = Spec.map (CommRingCat.ofHom f) := by
    have h : pullback.fst g (baseMap Q 0) = (U).proj 0 ≫ baseMap Q 0 :=
      (Category.comp_id _).symm.trans pullback.condition
    have hx : x.app 0 ≫ (bc φ U).proj 0 = testProjection Q 0 := by
      have hl := x.over 0
      change _ = testMap (𝟙 Q) _ ≫ _ at hl
      rwa [testMap_id, Category.id_comp] at hl
    change x.app 0 ≫ bcFst φ U 0 ≫ pullback.fst g (baseMap Q 0) = _
    erw [h, ← Category.assoc (bcFst φ U 0), bcFst_proj, Category.assoc, level_square φ]
    erw [← Category.assoc, hx]
    unfold testProjection baseMap
    erw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  erw [he]
  have h := congrArg (fun z => CommRingCat.Hom.hom z (r b))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm
  refine h.trans ?_
  change (Scheme.ΓSpecIso (CommRingCat.of (S ⧸ testIdeal Q 0))).inv.hom (f (r b)) = _
  have hφ := crysEnd_residue Q (cbase_crystalline p P hc) (r b)
  let q := Ideal.Quotient.factor (show (Q).obj.prism.ideal ≤ testIdeal Q 0 from le_sup_left)
  exact congrArg (fun z => (Scheme.ΓSpecIso
    (CommRingCat.of (S ⧸ testIdeal Q 0))).inv.hom (q z)) (hφ.trans (map_pow r _ _).symm)

/-- A nonempty reduction diagram for the smooth affine base at the first
precision. It pairs the prism itself with the identity thickening of its
special fibre. This checks the Frobenius point and the scalar action
without claiming descent from a single precision. -/
theorem reduction_witness :
    ∃ (d : Discrete PUnit.{u+2} ⥤ (Site Q Y)ᵒᵖ)
      (t : Discrete PUnit.{u+2} ⥤ (CrystallineThickening W)ᵒᵖ),
      Nonempty (FrobeniusReduction p P hc γ g d t) := by
  obtain ⟨x⟩ := base_test p P hc
  let b : (Site Q Y)ᵒᵖ := op (op (AsSmall.up.obj ((points Q Y).elementsMk _ x)))
  let T : CrystallineThickening W :=
    ⟨trivialThickening W (𝟙 _), inferInstanceAs (IsOpenImmersion (𝟙 Z))⟩
  let d := (Functor.const (Discrete PUnit.{u+2})).obj b
  let t := (Functor.const (Discrete PUnit.{u+2})).obj (op T)
  let ρ := Ideal.Quotient.mk (Ideal.span {(p.val : S)})
  let r := (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.comp ρ
  have hs : Function.Surjective r :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2.comp
      Ideal.Quotient.mk_surjective
  have he : T.obj.toBase.hom = Spec.map (CommRingCat.ofHom ρ) := by
    change 𝟙 Z ≫ (g ≫ _) ≫ _ = _
    erw [Category.id_comp, Category.id_comp]
    exact DividedPowerScheme.specClosedFiberIso_inv_closedFiberι _
  have hr (a : S) : T.obj.toBase.hom.appTop.hom (CrystallineTower.scalars p γ g a) = r a := by
    rw [he]
    exact congrArg (fun z => CommRingCat.Hom.hom z a)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ρ)).symm
  let L : Discrete PUnit.{u+2} ⥤ ModuleCat.{u+1} (ULift.{u+1} (Q).obj.carrier) :=
    (crysEval p γ g t).obj (uliftUnit.{u+1} (SmallSite.structureSheaf W))
  let m : d ⋙ deltaPre Q Y ⟶ L := {
    app := fun i => ModuleCat.ofHom (X := (deltaPre Q Y).obj b) («Y» := L.obj i) {
      toFun := fun a => ULift.up (r a.down)
      map_add' := fun a b => congrArg ULift.up (map_add r a.down b.down)
      map_smul' := fun a b => by
        let a₀ : S := a.down
        let b₀ : S := b.down
        have hs : (a • b).down = a₀ * b₀ :=
          congrArg (fun z : S => z * b₀) (Prism.Hom.id_apply (Q).obj.prism a.down)
        exact congrArg ULift.up ((congrArg r hs).trans ((map_mul r a.down b.down).trans
          (congrArg (fun j : Γ(Z, ⊤) => j * r b.down) (hr a.down).symm))) }
    naturality := by
      intro i j f
      obtain rfl : i = j := Subsingleton.elim _ _
      erw [Subsingleton.elim f (𝟙 i), (d ⋙ deltaPre Q Y).map_id, L.map_id,
        Category.id_comp] }
  refine ⟨d, t, ⟨m, fun _ => ⟨r, cbase_crystalline p P hc, inferInstanceAs (IsAffine Z),
    hs, ⟨0, ?_⟩, fun _ => rfl, ?_⟩⟩⟩
  · rw [pow_one]
    change RingHom.ker r = Ideal.span {(p.val : S)}
    ext y
    rw [RingHom.mem_ker]
    exact ((map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv).1).trans Ideal.Quotient.eq_zero_iff_mem)
  · intro z
    change (∃ y, (Scheme.Hom.appTop (𝟙 Z)).hom (r y) = (Scheme.Hom.appTop (𝟙 Z)).hom z) ∧
      ∀ y, (Scheme.Hom.appTop (𝟙 Z)).hom (r y) = (Scheme.Hom.appTop (𝟙 Z)).hom z → _
    rw [Scheme.Hom.id_appTop]
    exact ⟨hs z, fun y hy => by
      change r y = z at hy
      subst z
      exact base_value p P hc x y⟩

end ReductionWitness

end Prismatic
end Masullo.ADIV.PrimeComparison
