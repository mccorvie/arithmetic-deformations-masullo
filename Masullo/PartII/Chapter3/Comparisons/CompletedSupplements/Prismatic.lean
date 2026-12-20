module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Charts
public import Masullo.PartII.Chapter3.Comparisons.Classical

/-!
# The relative prismatic site and prismatic sections

Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Test prisms over B = LΛ_(p,I) A, the prismatic
cohomology RΓ_Δ(Y_p^(1)/B), units, evaluation on test prisms and the root marks of a chart.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSupplements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section Prismatic

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (helper). The prime p in the present section. -/
local instance instPrimeSupplements : Fact p.val.Prime := ⟨p.property⟩

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The extension of the Cartier ideal J_p to an
algebra over B = LΛ_(p,I) A. -/
@[expose] def cartierIdeal (G : GlobalPrism A) (p : Nat.Primes)
    (S : CommAlgCat.{u} (CompletedBase G p)) : Ideal S :=
  ((G.J p).map (algebraMap A (CompletedBase G p))).map (algebraMap (CompletedBase G p) S)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The ideal (J_p, p^(n+1)) in a B-algebra S.
Its quotients are the finite stages of the formal scheme Spf(S/J_p S). -/
@[expose] def residueIdeal (S : CommAlgCat.{u} (CompletedBase G p)) (n : ℕ) : Ideal S :=
  cartierIdeal G p S ⊔ Ideal.span {(p.val : S) ^ (n + 1)}

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The ideals (J_p, p^(n+1)) decrease with
n. -/
theorem residueIdeal_succ_le (S : CommAlgCat.{u} (CompletedBase G p)) (n : ℕ) :
    residueIdeal p S (n + 1) ≤ residueIdeal p S n :=
  sup_le_sup_left ((Ideal.span_singleton_le_span_singleton).mpr (pow_dvd_pow _ (Nat.le_succ _))) _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The structure map of S carries J_p B into
(J_p, p^(n+1)). -/
theorem cartierIdeal_le_comap (S : CommAlgCat.{u} (CompletedBase G p)) (n : ℕ) :
    (G.J p).map (algebraMap A (CompletedBase G p)) ≤
      (residueIdeal p S n).comap (algebraMap (CompletedBase G p) S) :=
  Ideal.map_le_iff_le_comap.mp le_sup_left

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The map A₀ → S/(J_p, p^(n+1)) obtained from
σ_p : A₀ → C = B/J_p B, σ_p(ā) = φ_p(a), and the structure map of S. -/
@[expose] def residueScalars (S : CommAlgCat.{u} (CompletedBase G p)) (n : ℕ) :
    A ⧸ G.I →+* S ⧸ residueIdeal p S n :=
  (Ideal.quotientMap _ (algebraMap (CompletedBase G p) S) (cartierIdeal_le_comap p S n)).comp
    (completedResidue G p)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A map of B-algebras carries (J_p, p^(n+1))
into the same ideal of the target. -/
theorem residueIdeal_le_comap {S T : CommAlgCat.{u} (CompletedBase G p)} (g : S ⟶ T) (n : ℕ) :
    residueIdeal p S n ≤ (residueIdeal p T n).comap g.hom.toRingHom := by
  refine sup_le ?_ ?_
  · refine le_trans ?_ (Ideal.comap_mono le_sup_left)
    rw [cartierIdeal, cartierIdeal, Ideal.map_le_iff_le_comap, Ideal.comap_comap,
      show (g.hom.toRingHom).comp (algebraMap (CompletedBase G p) S) =
        algebraMap (CompletedBase G p) T from g.hom.comp_algebraMap]
    exact Ideal.le_comap_map
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, map_natCast]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). An object of the relative prismatic site of
X_p^(1) over the bounded prism B. It consists of a scheme Y étale over X, a bounded prism S over B
with ideal J_p S, and a map Spf(S/J_p S) → Y, given by its compatible finite stages, whose composite
to Spec(A₀) is σ_p. Such a map is the same as a map over C = B/J_p B to the p-completed pullback
X_p^(1) which factors through Y.
Deviation: the étale scheme Y is part of the data, so that the cohomology is visibly functorial for
étale schemes over X. The objects with any prescribed Y are initial among those over Y. -/
structure PrismTest : Type (u + 1) where
  space : X.Etale
  ring : CommAlgCat.{u} (CompletedBase G p)
  delta : DeltaRing p.val ring
  prism : @Prism p.val _ ring _ delta
  bounded : prism.IsBounded
  ideal_eq : prism.ideal = cartierIdeal G p ring
  base_delta (b : CompletedBase G p) : delta.delta (algebraMap (CompletedBase G p) ring b) =
    algebraMap (CompletedBase G p) ring ((completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b)))
  point (n : ℕ) : Spec (CommRingCat.of (ring ⧸ residueIdeal p ring n)) ⟶ space.left
  over (n : ℕ) : point n ≫ space.hom ≫ f =
    Spec.map (CommRingCat.ofHom (residueScalars p ring n))
  point_compatible (n : ℕ) : Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.factor (residueIdeal_succ_le p ring n))) ≫ point (n + 1) = point n

namespace PrismTest
variable {f N p}

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). An arrow of the relative prismatic site is a
map of δ-rings over B, with a map of the étale schemes over X compatible with the points at every
finite stage. -/
@[ext] structure Hom (S T : PrismTest f N p) : Type (u + 1) where
  space : T.space ⟶ S.space
  ring : S.ring ⟶ T.ring
  delta (s : S.ring) : ring.hom (S.delta.delta s) = T.delta.delta (ring.hom s)
  point (n : ℕ) : T.point n ≫ space.left =
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ ring.hom.toRingHom
      (residueIdeal_le_comap p ring n))) ≫ S.point n

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The identity of S induces the identity on
residue quotients. -/
theorem quotientMap_id (S : CommAlgCat.{u} (CompletedBase G p)) (n : ℕ) :
    Ideal.quotientMap _ (𝟙 S : S ⟶ S).hom.toRingHom (residueIdeal_le_comap p (𝟙 S) n) =
      RingHom.id (S ⧸ residueIdeal p S n) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The maps on residue quotients compose. -/
theorem quotientMap_comp {S T U : CommAlgCat.{u} (CompletedBase G p)} (g : S ⟶ T) (h : T ⟶ U)
    (n : ℕ) : Ideal.quotientMap _ (g ≫ h).hom.toRingHom (residueIdeal_le_comap p (g ≫ h) n) =
      (Ideal.quotientMap _ h.hom.toRingHom (residueIdeal_le_comap p h n)).comp
        (Ideal.quotientMap _ g.hom.toRingHom (residueIdeal_le_comap p g n)) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The relative prismatic site as a category,
with arrows in the direction of rings. -/
instance instCategoryPrismTest : SmallCategory (PrismTest f N p) where
  Hom := Hom
  id S := ⟨𝟙 _, 𝟙 _, fun _ => rfl, fun n => by
    rw [quotientMap_id, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    exact Category.comp_id _⟩
  comp {S T U} g h := ⟨h.space ≫ g.space, g.ring ≫ h.ring,
    fun s => (congrArg h.ring.hom (g.delta s)).trans (h.delta _), fun n => by
      rw [quotientMap_comp, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← g.point n,
        ← Category.assoc, ← h.point n, Category.assoc]
      rfl⟩
  id_comp g := Hom.ext (Category.comp_id _) (Category.id_comp _)
  comp_id g := Hom.ext (Category.id_comp _) (Category.comp_id _)
  assoc g h k := Hom.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _)

variable (f N p)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The étale X-scheme through which the point
of a prism factors. -/
@[expose] def toEtale : PrismTest f N p ⥤ X.Etaleᵒᵖ where
  obj S := op S.space
  map g := (Hom.space g).op

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The prismatic structure sheaf S ↦ S on the
test objects. -/
@[expose] def rings : PrismTest f N p ⥤ CommAlgCat.{u} (CompletedBase G p) where
  obj S := S.ring
  map g := Hom.ring g

end PrismTest

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The structure sheaf as a diagram of
B-modules, lifted to the universe of the site. -/
@[expose] def structureModules :
    PrismTest f N p ⥤ ModuleCat.{u + 1} (CompletedBase G p) :=
  PrismTest.rings f N p ⋙ modules (CompletedBase G p) ⋙
    ModuleCat.uliftFunctor.{u + 1, u} (CompletedBase G p)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The structure sheaf of the prismatic site,
placed in degree zero. -/
@[expose] def prismaticComplex :
    CochainComplex (PrismTest f N p ⥤ ModuleCat.{u + 1} (CompletedBase G p)) ℕ :=
  (CochainComplex.single₀ _).obj (structureModules f N p)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The prismatic cohomology RΓ_Δ(Y_p^(1)/B), as
a functor of Y étale over X. It is the derived limit of S over all bounded prisms S over B with a
map Spf(S/J_p S) → Y over σ_p.
Deviation: we use the chaotic topology on the category of test prisms, so the derived limit is the
derived limit of the diagram S over all tests. By [BS, Corollary 3.12] the structure sheaf is a
sheaf for the flat topology without higher cohomology on objects, so the derived global sections of
the flat site agree with this limit. The comparison with the flat-site sections and the
initiality of the fixed-space inclusion among tests over a fixed étale scheme are used only through
this agreement and are not formalized. -/
@[expose] def prismaticSections :
    X.Etaleᵒᵖ ⥤ DerivedCategory (ModuleCat.{u + 1} (CompletedBase G p)) :=
  derivedRan (PrismTest.toEtale f N p) (prismaticComplex f N p)

end Prismatic

section Comparison

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (helper). The prime p in the present section. -/
local instance instPrimeSupplementsComparison : Fact p.val.Prime := ⟨p.property⟩

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The structure maps A → D_(U,V)^0, natural in
the chart. -/
@[expose] def chartUnit : (Functor.const (EtaleChart f)).obj (ModuleCat.of A A) ⟶
    (chartComplex f N).X 0 where
  app C := ModuleCat.ofHom (Algebra.linearMap A (C.diagonal.fractionFactorialLimit 0 N))
  naturality C D g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact ((EtaleChart.factorialMap N g (𝟙 (SimplexCategory.mk 0))).commutes a).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The two cofaces agree on A, so scalars are
cocycles. -/
theorem chartUnit_d : chartUnit f N ≫ (chartComplex f N).d 0 1 = 0 := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The unit A → C_A^fac(Y) in the derived
category. -/
@[expose] def factorialUnit (Y : X.Etaleᵒᵖ) :
    (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶
      (factorialSections f N).obj Y :=
  derivedRanUnit _ (chartComplex f N) (chartUnit f N) (chartUnit_d f N) Y

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The structure maps B → S, natural in the
test prism S. -/
@[expose] def prismaticUnitMap :
    (Functor.const (PrismTest f N p)).obj
      ((ModuleCat.uliftFunctor.{u + 1, u} _).obj
        (ModuleCat.of (CompletedBase G p) (CompletedBase G p))) ⟶
        (prismaticComplex f N p).X 0 :=
  ({ app := fun S => (ModuleCat.uliftFunctor.{u + 1, u} _).map
        (ModuleCat.ofHom (Algebra.linearMap (CompletedBase G p) S.ring))
     naturality := fun S T g => by
        refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
        exact congrArg ULift.up ((PrismTest.Hom.ring g).hom.commutes a.down).symm } :
    _ ⟶ structureModules f N p) ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (structureModules f N p)).inv

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The structure sheaf is in degree zero, so
its differential vanishes. -/
theorem prismaticUnitMap_d : prismaticUnitMap f N p ≫ (prismaticComplex f N p).d 0 1 = 0 := by
  exact (congrArg (prismaticUnitMap f N p ≫ ·)
    (HomologicalComplex.single_obj_d (ComplexShape.up ℕ) 0 (structureModules f N p) 0 1)).trans
      comp_zero

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The unit B → RΓ_Δ(Y_p^(1)/B) in the derived
category. -/
@[expose] def prismaticUnit (Y : X.Etaleᵒᵖ) :
    (DerivedCategory.singleFunctor (ModuleCat.{u + 1} (CompletedBase G p)) 0).obj
      ((ModuleCat.uliftFunctor.{u + 1, u} _).obj
        (ModuleCat.of (CompletedBase G p) (CompletedBase G p))) ⟶
        (prismaticSections f N p).obj Y :=
  derivedRanUnit _ (prismaticComplex f N p) (prismaticUnitMap f N p) (prismaticUnitMap_d f N p) Y

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Evaluation of prismatic cohomology on a
single test prism S. -/
@[expose] def prismaticProjection (S : PrismTest f N p) :
    (prismaticSections f N p).obj (op S.space) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u + 1} (CompletedBase G p)) 0).obj
        ((structureModules f N p).obj S) :=
  (derivedRanProjection (PrismTest.toEtale f N p) (prismaticComplex f N p)).app S ≫
    degreeZeroProjection (K := (prismaticComplex f N p).asFunctor.obj S)
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (structureModules f N p)).hom.app S)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Data for evaluating the chart (U,V) on a
test prism S. The point of S factors through U, and for each generator v we choose s_v in S with
δ_p(s_v) = 0 whose p-th power reduces to the value of v at the point. The exponent p is the Adams
pullback along σ_p in the definition of X_p^(1). The scheme X is smooth over A₀, as in the theorem;
this is part of the data so that the evaluation below is determined by the δ-conditions. -/
structure RootMarks {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    {p : Nat.Primes} (C : EtaleChart f) (S : PrismTest f N p) where
  smooth : Smooth f
  space : S.space ⟶ ((chartOpen X).obj C.base).unop
  root : C.V → S.ring
  delta_root (v : C.V) : S.delta.delta (root v) = 0
  residue (v : C.V) (n : ℕ) : Ideal.Quotient.mk (residueIdeal p S.ring n) (root v ^ p.val) =
    (Scheme.ΓSpecIso _).hom.hom ((S.point n ≫ space.left).appTop.hom v.val)

variable {f N p}

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The conditions on the evaluation D_(U,V)^0 →
S. It extends A → B → S, sends T_v to s_v, is compatible with the p-derivations on the primewise
fractions (the image of a fraction φ_p(x)/d_p and of its δ_p-iterates is determined by S), and is
continuous for the factorial filtration and the (p,I)-adic topology. The δ-compatibility conjunct is
essential: without it a continuous evaluation is not unique, as the evaluation of a prism with
square-zero extension shows (see `.agent/REPORT.md`). -/
@[expose] def RootMarks.IsEvaluation {C : EtaleChart f} {S : PrismTest f N p} (r : RootMarks C S)
    (e : C.diagonal.fractionFactorialLimit 0 N →+* S.ring) : Prop :=
  (∀ a : A, e (algebraMap A (C.diagonal.fractionFactorialLimit 0 N) a) =
    algebraMap (CompletedBase G p) S.ring (algebraMap A (CompletedBase G p) a)) ∧
  (∀ v : C.V, e ((C.diagonal.fractionFactorialSystem 0 N).of
    (algebraMap (MvPolynomial (Fin 1 × C.diagonal.V) A) _ (MvPolynomial.X (0, v)))) = r.root v) ∧
  (let L := C.diagonal.polynomialLambda 0 N
   let K := C.diagonal.kernel 0
   let j : N.primeFractions L K p → N.fractions L K := fun x =>
     ⟨N.includeLocalization p x.val,
       Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x.val, x.property, rfl⟩)⟩
   let t := fun x => e ((C.diagonal.fractionFactorialSystem 0 N).of (j x))
   ∀ x y, (N.localizedDelta L p).delta x.val = y.val → S.delta.delta (t x) = t y) ∧
  ∀ k : ℕ, ∃ n : ℕ, ∀ x : C.diagonal.fractionFactorialLimit 0 N, x.val n = 0 →
    e x ∈ ((Ideal.span {(p.val : A)} ⊔ G.I).map ((algebraMap (CompletedBase G p) S.ring).comp
      (algebraMap A (CompletedBase G p)))) ^ k

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The choice of the s_v determines a unique
continuous evaluation compatible with the p-derivations. Indeed φ_p(x)/d_p makes sense in S for x in
the kernel of the presentation, and the denominators at the other primes are units in S. -/
theorem RootMarks.evaluation_existsUnique {C : EtaleChart f} {S : PrismTest f N p}
    (r : RootMarks C S) :
    ∃! e : C.diagonal.fractionFactorialLimit 0 N →+* S.ring, r.IsEvaluation e := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The evaluation D_(U,V)^0 → S attached to the
elements s_v. -/
def RootMarks.evaluation {C : EtaleChart f} {S : PrismTest f N p} (r : RootMarks C S) :
    C.diagonal.fractionFactorialLimit 0 N →+* S.ring :=
  r.evaluation_existsUnique.exists.choose

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (helper). The definition of
`RootMarks.evaluation`. -/
theorem RootMarks.evaluation_def {C : EtaleChart f} {S : PrismTest f N p} (r : RootMarks C S) :
    r.evaluation = r.evaluation_existsUnique.exists.choose := by
  rfl

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The evaluation satisfies its defining
conditions. -/
theorem RootMarks.evaluation_spec {C : EtaleChart f} {S : PrismTest f N p} (r : RootMarks C S) :
    r.IsEvaluation r.evaluation :=
  r.evaluation_existsUnique.exists.choose_spec

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The evaluation as a map of A-modules from
the degree zero term of the chart complex. -/
@[expose] def RootMarks.evaluationMap {C : EtaleChart f} {S : PrismTest f N p}
    (r : RootMarks C S) : ((chartComplex f N).X 0).obj C ⟶
      (ModuleCat.restrictScalars (toCompletedBase G p)).obj
        ((modules (CompletedBase G p)).obj S.ring) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (toCompletedBase G p)).obj
        ((modules (CompletedBase G p)).obj S.ring))
    { toFun := r.evaluation
      map_add' := map_add r.evaluation
      map_smul' := fun a x => by
        have h := (map_mul r.evaluation (algebraMap A _ a) x).trans
          (congrArg (· * r.evaluation x) (r.evaluation_spec.1 a))
        rw [← Algebra.smul_def, ← Algebra.smul_def] at h
        exact h }

variable (A) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Lift complexes of A-modules to the next
universe, where the prismatic site is small. -/
@[expose] def raise : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u + 1} A) :=
  (ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategory

variable (G p) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Restriction of scalars along A → B on
derived categories. -/
@[expose] def restrictBase : DerivedCategory (ModuleCat.{u + 1} (CompletedBase G p)) ⥤
    DerivedCategory (ModuleCat.{u + 1} A) :=
  (ModuleCat.restrictScalars (toCompletedBase G p)).mapDerivedCategory

variable (G p) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A linear map over A → B from an A-module to
a B-module, read in degree zero of the derived category of A-modules after the universe lift. -/
@[expose] def degreeZeroBaseMap {M : ModuleCat.{u} A} {M' : ModuleCat.{u} (CompletedBase G p)}
    (g : M ⟶ (ModuleCat.restrictScalars (toCompletedBase G p)).obj M') :
    (raise A).obj ((DerivedCategory.singleFunctor _ 0).obj M) ⟶
      (restrictBase G p).obj ((DerivedCategory.singleFunctor _ 0).obj
        ((ModuleCat.uliftFunctor.{u + 1, u} _).obj M')) :=
  ((ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategorySingleFunctor 0).hom.app M ≫
    (DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0).map
      ((ModuleCat.uliftFunctor.{u + 1, u} A).map g) ≫
    ((ModuleCat.restrictScalars.{u + 1}
      (toCompletedBase G p)).mapDerivedCategorySingleFunctor 0).inv.app
      ((ModuleCat.uliftFunctor.{u + 1, u} _).obj M')

variable (G p) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The coefficient map A → B = LΛ_(p,I) A as a
map of A-modules. -/
@[expose] def baseUnitMap : ModuleCat.of A A ⟶ (ModuleCat.restrictScalars (toCompletedBase G p)).obj
    (ModuleCat.of (CompletedBase G p) (CompletedBase G p)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (toCompletedBase G p)).obj
      (ModuleCat.of (CompletedBase G p) (CompletedBase G p)))
    { toFun := toCompletedBase G p
      map_add' := map_add (toCompletedBase G p)
      map_smul' := map_mul (toCompletedBase G p) }

end Comparison

end Masullo.ADIV.CompletedSupplements
