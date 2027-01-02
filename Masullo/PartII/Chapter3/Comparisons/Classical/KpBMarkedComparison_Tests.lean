module

public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBMarkedComparison_Strings
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Points
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.MainTheorem

/-!
# The marked Čech–Alexander diagram as the nerve of a test

Complete, Theorem II.3.8.4.1, p. 211; Theorem II.3.7.1.2, p. 202; BS Construction 4.17, p. 42.

Let `X = Spec R` be affine and let `D` be a marked diagram of prisms for a chart of `R`. Each marked
prism in `D` is a test of the relative prismatic site of `X`, so `D` is a cosimplicial test. If `D`
is the universal (Čech–Alexander) diagram, then this cosimplicial test is the nerve of a weakly
initial test. Hence the total complex of all tests is the affine complex of `D`. The identification
commutes with the Frobenius maps, each of which is given by the δ-structures on its own side.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.KpBMarked

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite ChaoticNerve FibreEval
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimewiseComparisonUncompleted
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}

local instance instPrimeMarkedTests (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "𝐁" => CompletedBase G p
local notation "ℰ" => Scheme.AffineEtale.Spec X
local notation "φB" => completedFrobenius p N

section Frobenius

variable (f N p) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The δ-Frobenius of the tests, as an endomorphism of
the diagram of their rings which is semilinear for the Frobenius of `B`. -/
@[expose] def testFrobenius : PrismTest.rings f N p ⋙ modules 𝐁 ⟶
    (PrismTest.rings f N p ⋙ modules 𝐁) ⋙ ModuleCat.restrictScalars.{u} φB where
  app S := ModuleCat.ofHom (X := (PrismTest.rings f N p ⋙ modules 𝐁).obj S)
    (Y := ((PrismTest.rings f N p ⋙ modules 𝐁) ⋙ ModuleCat.restrictScalars.{u} φB).obj S)
    { toFun := @DeltaRing.frobenius p.val S.ring _ _ S.delta
      map_add' := map_add _
      map_smul' := fun b x => by
        let := S.delta
        let y : S.ring := x
        change DeltaRing.frobenius p.val S.ring (b • y) =
          completedFrobenius p N b • DeltaRing.frobenius p.val S.ring y
        rw [Algebra.smul_def, map_mul, testFrobenius_base, Algebra.smul_def] }
  naturality S T g := by
    let := S.delta
    let := T.delta
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      (DeltaRing.map_frobenius (PrismTest.Hom.ring g).hom (PrismTest.Hom.delta g) x).symm)

/-- The Frobenius of a test is the Frobenius of its δ-structure. -/
theorem testFrobenius_apply (S : PrismTest f N p) (x : S.ring) :
    ((testFrobenius f N p).app S).hom x = @DeltaRing.frobenius p.val S.ring _ _ S.delta x := by rfl

variable (f N p) in
/-- On strings of tests this is the Frobenius used in the prismatic comparison. -/
theorem stringTwist_testFrobenius :
    stringTwist (testFrobenius f N p) = frobeniusCochains (𝟭 (PrismTest f N p)) := by rfl

variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : PrimeComparison.Chart G R}
  (D : MarkedDiagram N V p)

private theorem marked_frobenius_base (a : SimplexCategory) (b : 𝐁) :
    @DeltaRing.frobenius p.val (D.algebras.obj a) _ _ (D.point a).delta
        (algebraMap 𝐁 (D.algebras.obj a) b) =
      algebraMap 𝐁 (D.algebras.obj a) (completedFrobenius p N b) := by
  let := (D.point a).delta
  let := G.completedDeltaRing p (N.bounded p)
  let e := completedBaseEquiv G p
  change _ = algebraMap 𝐁 (D.algebras.obj a) (e.symm (DeltaRing.frobenius p.val _ (e b)))
  rw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
    map_natCast, e.symm_apply_apply, map_add, map_pow, map_mul, map_natCast]
  exact congrArg (fun y => _ + (p.val : D.algebras.obj a) * y) ((D.point a).base_delta b)

/-- Paper: Complete Equation (II.3.8.4.2), pp. 210–211. The δ-Frobenius of a marked diagram of
prisms, as a semilinear endomorphism of its cosimplicial module. -/
@[expose] def markedFrobeniusCochains : underlying D.algebras ⟶
    underlying D.algebras ⋙ ModuleCat.restrictScalars.{u} φB where
  app a := ModuleCat.ofHom (X := (underlying D.algebras).obj a)
    (Y := (underlying D.algebras ⋙ ModuleCat.restrictScalars.{u} φB).obj a)
    { toFun := @DeltaRing.frobenius p.val (D.algebras.obj a) _ _ (D.point a).delta
      map_add' := map_add _
      map_smul' := fun b x => by
        let := (D.point a).delta
        let y : D.algebras.obj a := x
        change DeltaRing.frobenius p.val (D.algebras.obj a) (b • y) =
          completedFrobenius p N b • DeltaRing.frobenius p.val (D.algebras.obj a) y
        rw [Algebra.smul_def, map_mul, marked_frobenius_base, Algebra.smul_def] }
  naturality a b θ := by
    let := (D.point a).delta
    let := (D.point b).delta
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      (DeltaRing.map_frobenius (D.algebras.map θ).hom (D.compatible θ).1 x).symm)

/-- The Frobenius of a marked diagram is the Frobenius of its δ-structures. -/
theorem markedFrobeniusCochains_apply (a : SimplexCategory) (x : D.algebras.obj a) :
    ((markedFrobeniusCochains D).app a).hom x =
      @DeltaRing.frobenius p.val (D.algebras.obj a) _ _ (D.point a).delta x := by rfl

/-- Paper: Complete Equation (II.3.8.4.2), pp. 210–211. The semilinear Frobenius of the affine
complex of a marked diagram, induced by its δ-structures. -/
@[expose] def markedFrobenius : affineComplex D.algebras ⟶
    (ModuleCat.restrictScalars.{u} φB).mapDerivedCategory.obj (affineComplex D.algebras) :=
  derivedTwist (ModuleCat.restrictScalars.{u} φB) (markedFrobeniusCochains D)

end Frobenius

section Diagram

variable {U : X.AffineEtale} [Algebra (A ⧸ G.I) U.left.unop]
  {V : PrimeComparison.Chart G U.left.unop}

local notation "r₀" => pullbackCoordinate G U.left.unop p

private theorem marked_step (D : MarkedDiagram N V p) {a b : SimplexCategory} (θ : a ⟶ b)
    (x : U.left.unop) :
    cartierMap (D.algebras.map θ) ((D.point a).mark (r₀ x)) = (D.point b).mark (r₀ x) := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((D.point a).mark (r₀ x))
  exact (congrArg (cartierMap _) hs.symm).trans ((D.compatible θ).2 _ s hs.symm).symm

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. A marked cosimplicial diagram of prisms is a
cosimplicial test. -/
@[expose] def markedTests
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) = U.hom ≫ f)
    (D : MarkedDiagram N V p) : SimplexCategory ⥤ PrismTest f N p where
  obj a := ofMarking hU (D.point a)
  map {a b} θ := fromMarking (t := ofMarking hU (D.point b)) hU (D.point a) (𝟙 ((ℰ).obj U))
    ((D.point b).mark.comp (r₀)) (by exact ofMarking_isMark hU (D.point b)) (D.algebras.map θ)
    (by exact (D.compatible θ).1) (by exact marked_step D θ)
  map_id a := PrismTest.Hom.ext rfl (D.algebras.map_id a)
  map_comp θ ψ := PrismTest.Hom.ext (Category.comp_id _).symm (D.algebras.map_comp θ ψ)

/-- The rings of the cosimplicial test are the given marked diagram. -/
theorem markedTests_rings
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) = U.hom ≫ f)
    (D : MarkedDiagram N V p) : markedTests hU D ⋙ PrismTest.rings f N p = D.algebras := by rfl

/-- On the cosimplicial test the Frobenius of tests is the Frobenius of the marked diagram. -/
theorem nerveTwist_markedTests
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) = U.hom ≫ f)
    (D : MarkedDiagram N V p) :
    nerveTwist (testFrobenius f N p) (markedTests hU D) = markedFrobeniusCochains D := by rfl

section Whole

variable [IsIso U.hom]

/-- Any étale scheme over `X` maps to an affine presentation of `X`. -/
private def label (Y : X.Etale) : Y ⟶ (ℰ).obj U :=
  MorphismProperty.Over.homMk (Y.hom ≫ inv U.hom :)
    ((Category.assoc _ _ _).trans ((congrArg (Y.hom ≫ ·) (IsIso.inv_hom_id U.hom)).trans
      (Category.comp_id _)))

private theorem label_unique {Y : X.Etale} (g h : Y ⟶ (ℰ).obj U) : g = h := by
  apply MorphismProperty.Over.Hom.ext
  exact (cancel_mono U.hom).mp ((MorphismProperty.Over.w g).trans
    (MorphismProperty.Over.w h).symm)

private theorem test_lifts
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) = U.hom ≫ f)
    (D : MarkedDiagram N V p) (hD : D.IsCechAlexander) (a : SimplexCategory)
    (t : PrismTest f N p) :
    ∃ L : Fin (a.len + 1) × V.generators → t.ring → Prop,
      (∀ i, ∃ s, L i s) ∧
      (∀ b (h : (markedTests hU D).obj b ⟶ t) (i : Fin (b.len + 1)) j (v : V.generators),
        L (j, v) ((show D.algebras.obj b ⟶ t.ring from h.ring).hom (D.lift b (i, v)))) ∧
      ∀ s : Fin (a.len + 1) × V.generators → t.ring, (∀ i, L i (s i)) →
        ∃! h : (markedTests hU D).obj a ⟶ t,
          ∀ i, (show D.algebras.obj a ⟶ t.ring from h.ring).hom (D.lift a i) = s i := by
  obtain ⟨ρ, hρ⟩ := exists_isMark t (label (U := U) t.space)
  have hl := hρ.scalars hU
  have hm (b : SimplexCategory) (h : (markedTests hU D).obj b ⟶ t) (x : U.left.unop) :
      cartierMap (show D.algebras.obj b ⟶ t.ring from h.ring) ((D.point b).mark (r₀ x)) = ρ x := by
    have e : PrismTest.Hom.space h = label (U := U) t.space := label_unique _ _
    exact mark_of_hom hU (D.point b) h ρ (e ▸ hρ) x
  refine ⟨fun i s => Ideal.Quotient.mk (cartierIdeal G p t.ring) s = ρ i.2.val,
    fun i => Ideal.Quotient.mk_surjective _, ?_, fun s hs => ?_⟩
  · intro b h i j v
    refine Eq.trans ?_ (hm b h v.val)
    exact congrArg (cartierMap (show D.algebras.obj b ⟶ t.ring from h.ring)) (D.residue b (i, v))
  · obtain ⟨h, ⟨hh, hs'⟩, hu⟩ := hD a t.ring (toMarking t ρ hl) s fun i =>
      (hs i).trans (toMarking_coordinate t ρ hl i.2.val).symm
    obtain ⟨hd, hr⟩ := (toMarking_preserves t ρ hl (D.point a) h).mp hh
    refine ⟨fromMarking hU (D.point a) (label (U := U) t.space) ρ hρ h hd hr, hs', fun h' e =>
      PrismTest.Hom.ext (label_unique _ _) (hu _ ⟨?_, e⟩)⟩
    exact (toMarking_preserves t ρ hl (D.point a) h'.ring).mpr ⟨h'.delta, hm a h'⟩

/-- Paper: BS Construction 4.17, p. 42. The Čech–Alexander diagram of an affine scheme is the nerve
of a weakly initial test. -/
theorem markedTests_isNerve
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) = U.hom ≫ f)
    (D : MarkedDiagram N V p) (hD : D.IsCechAlexander) : IsNerve (markedTests hU D) where
  weak t := by
    obtain ⟨L, h₁, _, h₂⟩ := test_lifts hU D hD ⦋0⦌ t
    choose s hs using h₁
    exact ⟨(h₂ s hs).exists.choose⟩
  glue n t v := by
    obtain ⟨L, _, h₁, h₂⟩ := test_lifts hU D hD n t
    obtain ⟨L₀, _, h₃, h₄⟩ := test_lifts hU D hD ⦋0⦌ t
    let val (h : (markedTests hU D).obj ⦋0⦌ ⟶ t) (x : V.generators) : t.ring :=
      (show D.algebras.obj ⦋0⦌ ⟶ t.ring from h.ring).hom (D.lift ⦋0⦌ (0, x))
    have ext₀ {h h' : (markedTests hU D).obj ⦋0⦌ ⟶ t} (e : ∀ x, val h x = val h' x) : h = h' := by
      refine (h₄ (fun i => val h' i.2) fun i => h₃ ⦋0⦌ h' 0 i.1 i.2).unique
        (fun i => ?_) (fun i => ?_)
      · obtain ⟨i, x⟩ := i
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact e x
      · obtain ⟨i, x⟩ := i
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
    have hv (g : (markedTests hU D).obj n ⟶ t) (i) (x) :
        val ((markedTests hU D).map (vertex n i) ≫ g) x =
          (show D.algebras.obj n ⟶ t.ring from g.ring).hom (D.lift n (i, x)) :=
      congrArg (show D.algebras.obj n ⟶ t.ring from g.ring).hom
        (D.substitution (vertex n i) (0, x))
    obtain ⟨g, hg, hu⟩ := h₂ (fun i => val (v i.1) i.2) fun i => h₁ ⦋0⦌ (v i.1) 0 i.1 i.2
    refine ⟨g, fun i => ext₀ fun x => (hv g i x).trans (hg (i, x)),
      fun g' e => hu g' fun i => ?_⟩
    exact (hv g' i.1 i.2).symm.trans (congrArg (val · i.2) (e i.1))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, and BS Construction 4.17, p. 42. On an affine scheme
the total complex of all tests is the affine complex of any Čech–Alexander diagram, `B`-linearly and
after the universe lift of the site. -/
@[expose] def testsIso
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) = U.hom ≫ f)
    (D : MarkedDiagram N V p) (hD : D.IsCechAlexander) :
    (total 𝐁).obj (replacement (PrismTest.rings f N p)) ≅
      (raise 𝐁).obj (affineComplex D.algebras) :=
  stringsIso (PrismTest.rings f N p) (markedTests_isNerve hU D hD)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The comparison of the tests with the Čech–Alexander
diagram commutes with the Frobenius maps defined by the δ-structures on the two sides. -/
theorem testsIso_frobenius
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) = U.hom ≫ f)
    (D : MarkedDiagram N V p) (hD : D.IsCechAlexander) :
    totalSemilinear (replacement (PrismTest.rings f N p)) φB (stringTwist (testFrobenius f N p)) ≫
        (ModuleCat.restrictScalars.{u+1} φB).mapDerivedCategory.map (testsIso hU D hD).hom =
      (testsIso hU D hD).hom ≫ (raise 𝐁).map (markedFrobenius D) ≫
        (restrictRaise φB).hom.app _ :=
  stringsIso_twist (testFrobenius f N p) (markedTests_isNerve hU D hD)

end Whole

end Diagram

end Masullo.ADIV.PrimeComparison.KpBMarked
