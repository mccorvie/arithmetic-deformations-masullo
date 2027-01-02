module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Diagrams
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_PrecisionSite
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Charts
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Restriction
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Lift
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Nakayama
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Projections
import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Compare
import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Factorial

/-!
# Primewise evaluation on the uncompleted site

The index for evaluation is the product of the category of *all* affine étale
presentations with the simplex category. The cosimplicial replacement retains
the products of the rings, including in positive cosimplicial degrees.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u v

section

private theorem kp346_square {C : Type*} [Category* C] {F : C ⥤ C} (η : 𝟭 C ⟶ F)
    {X X' Y Y' : C} (g : X ⟶ X') {a : X ⟶ Y} {b : X' ⟶ Y'}
    {e : Y ≅ F.obj X} {d : Y' ≅ F.obj X'}
    (ha : a ≫ e.hom = η.app X) (hb : b ≫ d.hom = η.app X') :
    a ≫ e.hom ≫ F.map g ≫ d.inv = g ≫ b := by
  rw [← Category.assoc, ha, ← Category.assoc, ← η.naturality, ← hb, Functor.id_map,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end

section Restriction

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Restriction of the cohomology
of the completed structure sheaf. Use the unique identification under the
completion map to apply derived completion to restriction on the original site. -/
@[expose] def completedRestriction [Smooth f] :
    DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k) ⟶
      DerivedCategory.Plus.ι.obj (completedSiteCohomology (π ≫ f) N k) :=
  (completedSiteCohomology_iso_completedSiteComplex f N k).exists.choose.hom ≫
    (completionFunctor (completedIdeal G) completedIdeal_fg).map
      ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
        (DerivedCategory.Plus.ι.map (siteRestriction π f N k))) ≫
    (completedSiteCohomology_iso_completedSiteComplex (π ≫ f) N k).exists.choose.inv

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The map on completed sections
extends the actual restriction along the functor of factorial sites. -/
theorem completedRestriction_comm [Smooth f] :
    completionMap f N k ≫ completedRestriction π f N k =
      (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
        (DerivedCategory.Plus.ι.map (siteRestriction π f N k)) ≫ completionMap (π ≫ f) N k := by
  let g := (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
    (DerivedCategory.Plus.ι.map (siteRestriction π f N k))
  have h := (completedSiteCohomology_iso_completedSiteComplex f N k).exists.choose_spec
  have h' := (completedSiteCohomology_iso_completedSiteComplex (π ≫ f) N k).exists.choose_spec
  exact kp346_square (completionUnit (completedIdeal G) completedIdeal_fg) g
    (e := (completedSiteCohomology_iso_completedSiteComplex f N k).exists.choose)
    (d := (completedSiteCohomology_iso_completedSiteComplex (π ≫ f) N k).exists.choose) h h'

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Restriction of (II.3.7.1.4)
along any étale morphism, by functoriality of derived completion at p. -/
@[expose] def KpRestriction [Smooth f] : Kp f N k p ⟶ Kp (π ≫ f) N k p :=
  (completionFunctor (Ideal.span {(p.val : AdicCompletion G.I A)})
    (Submodule.fg_span_singleton _)).map (completedRestriction π f N k)

end Restriction

section Marked

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "B" => CompletedBase J.prism p
local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "Δ" => SimplexCategory
local notation "vars(" i ")" =>
  Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "P(" i ")" => MvPolynomial vars(i) A
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "T" => PrismTest (J.structureMap f) J.normalization p

section

open AllOrders in
private theorem pcs_dvd (σ : Type u) (K : Ideal (MvPolynomial σ A))
    (x : MvPolynomial σ A) (hx : x ∈ K) :
    algebraMap A (adams N σ k K) (N.d p.val) ∣
      algebraMap (MvPolynomial σ A) (adams N σ k K) (polyPsi G σ p.val p.property.ne_zero x) := by
  have hsub : fractions N σ K ≤ adams N σ k K := by
    cases k with
    | primePower => exact le_rfl
    | all => exact MixedOrders.le_fractions _ _ _ _ _
  have hz : primeFraction N σ p x ∈ primeFractions N σ p K :=
    Algebra.mem_sInf.mpr fun _ h => h.1 x hx
  refine ⟨⟨primeInclude N σ p (primeFraction N σ p x),
    hsub (Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _, hz, rfl⟩))⟩, Subtype.ext ?_⟩
  have he := congrArg (primeInclude N σ p) (mul_primeFraction N σ p x)
  rw [map_mul, AlgHom.commutes, AlgHom.commutes] at he
  exact he.symm

private theorem pcs_mark (i : ℭ × Δ) (S : CommAlgCat.{u} B)
    (poly : P(i) →+* S)
    (r : AdicCompletion H(i) F(i) ≃+* S)
    (hr : ∀ x, poly x = r (algebraMap F(i) (AdicCompletion H(i) F(i))
      (algebraMap P(i) F(i) x)))
    (hb : ∀ a : A, poly (algebraMap A P(i) a) = algebraMap B S
      (toCompletedBase J.prism p (algebraMap A (AdicCompletion G.I A) a))) :
    ∃ mark : i.1.U.left.unop →+* S ⧸ cartierIdeal J.prism p S,
      ∀ x, mark (i.1.evaluation i.2.len x) =
        Ideal.Quotient.mk _ (poly (AllOrders.polyPsi G _ p.val p.property.ne_zero x)) := by
  let t := (Ideal.Quotient.mk (cartierIdeal J.prism p S)).comp
    (poly.comp (AllOrders.polyPsi G _ p.val p.property.ne_zero))
  have h : RingHom.ker (i.1.evaluation i.2.len) ≤ RingHom.ker t := by
    intro x hx
    simp only [RingHom.mem_ker, t, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    have hd : poly (algebraMap A P(i) (N.d p.val)) ∈ cartierIdeal J.prism p S := by
      rw [hb, ← J.orders]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (by
        rw [← J.normalization.generates p]
        exact Ideal.mem_span_singleton_self _))
    refine Ideal.mem_of_dvd _ ?_ hd
    rw [hr, hr]
    exact map_dvd r (map_dvd _ (pcs_dvd N k p _ (i.1.kernel i.2.len) x hx))
  exact ⟨(i.1.evaluation i.2.len).liftOfSurjective (chart_evaluation_surjective f i) ⟨t, h⟩,
    (i.1.evaluation i.2.len).liftOfSurjective_comp_apply (chart_evaluation_surjective f i) ⟨t, h⟩⟩

private theorem pcs_over (i : ℭ × Δ) (S : CommAlgCat.{u} B)
    (poly : P(i) →+* S)
    (hb : ∀ a : A, poly (algebraMap A P(i) a) = algebraMap B S
      (toCompletedBase J.prism p (algebraMap A (AdicCompletion G.I A) a)))
    (mark : i.1.U.left.unop →+* S ⧸ cartierIdeal J.prism p S)
    (hm : ∀ x, mark (i.1.evaluation i.2.len x) =
      Ideal.Quotient.mk _ (poly (AllOrders.polyPsi G _ p.val p.property.ne_zero x))) (n : ℕ) :
    Spec.map (CommRingCat.ofHom ((Ideal.Quotient.factor
        (show cartierIdeal J.prism p S ≤ residueIdeal p S n from le_sup_left)).comp mark)) ≫
      i.1.U.hom ≫ J.structureMap f =
        Spec.map (CommRingCat.ofHom (residueScalars p S n)) := by
  rw [JointCompletion.structureMap, ← Category.assoc i.1.U.hom, ← chartScalars_map,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  refine congrArg (fun g => Spec.map (CommRingCat.ofHom g)) (RingHom.ext fun y => ?_)
  let e := RingEquiv.ofBijective _ J.residueMap_bijective
  obtain ⟨a, rfl⟩ := e.surjective y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have ha : i.1.evaluation i.2.len (algebraMap A P(i) a) =
      chartScalars f i.1.U (Ideal.Quotient.mk G.I a) := by
    rw [Masullo.PartII.Chapter2.Chart.evaluation, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  simp only [e, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply, ← ha, hm, AllOrders.polyPsi_C, hb]
  rw [residueScalars, RingHom.comp_apply, RingEquiv.ofBijective_apply, J.residueMap_mk,
    completedResidue_mk, Ideal.quotientMap_mk, GlobalPrism.phi, J.prism.special.coe_adamsRingHom,
    J.adams _ p.property.ne_zero, AllOrders.Prism.psi_apply]
  rfl

private theorem pcs_assemble (E : AdamsDiagram f N k p J) : Nonempty (MarkedCharts f N k p J) := by
  choose m hm using fun i => pcs_mark f N k p J i (E.D.obj i) (E.poly i)
    (E.ring i) (E.poly_eq i) (E.base i)
  let t (i : ℭ × Δ) (n : ℕ) := (Ideal.Quotient.factor
    (show cartierIdeal J.prism p (E.D.obj i) ≤ residueIdeal p (E.D.obj i) n
      from le_sup_left)).comp (m i)
  let obj (i : ℭ × Δ) : T :=
    { space := (Scheme.AffineEtale.Spec X).obj i.1.U
      ring := E.D.obj i
      delta := E.δ i
      prism := E.Q i
      bounded := E.bounded i
      ideal_eq := E.ideal_eq i
      base_delta := E.base_delta i
      point := fun n => Spec.map (CommRingCat.ofHom (t i n))
      «over» := pcs_over f N p J i _ (E.poly i) (E.base i) (m i) (hm i)
      point_compatible := fun n => by
        refine (Spec.map_comp (CommRingCat.ofHom (t i (n+1))) (CommRingCat.ofHom
          (Ideal.Quotient.factor (residueIdeal_succ_le p (E.D.obj i) n)))).symm.trans ?_
        refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
        obtain ⟨x, rfl⟩ := chart_evaluation_surjective f i x
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, t, hm,
          Ideal.Quotient.factor_mk] }
  let map {i j : ℭ × Δ} (g : i ⟶ j) : obj i ⟶ obj j :=
    { space := (Scheme.AffineEtale.Spec X).map g.1.base
      ring := E.D.map g
      delta := E.map_delta g
      point := fun n => by
        let q := Ideal.quotientMap _ (E.D.map g).hom.toRingHom
          (residueIdeal_le_comap p (E.D.map g) n)
        refine (Spec.map_comp g.1.base.left.unop (CommRingCat.ofHom (t j n))).symm.trans
          (Eq.trans ?_ (Spec.map_comp (CommRingCat.ofHom (t i n)) (CommRingCat.ofHom q)))
        refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y => ?_))
        obtain ⟨x, rfl⟩ := chart_evaluation_surjective f i y
        have he : t j n (g.1.base.left.unop (i.1.evaluation i.2.len x)) =
            q (t i n (i.1.evaluation i.2.len x)) := by
          rw [← Masullo.PartII.Chapter2.Chart.evaluation_substitute g.1 g.2]
          simp only [t, RingHom.comp_apply, hm, Ideal.Quotient.factor_mk, q,
            Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            E.substitution, AllOrders.rename_polyPsi]
        exact he }
  let D : ℭ × Δ ⥤ T :=
    { obj := obj
      map := map
      map_id := fun i => PrismTest.Hom.ext ((Scheme.AffineEtale.Spec X).map_id _) (E.D.map_id i)
      map_comp := fun g h => PrismTest.Hom.ext ((Scheme.AffineEtale.Spec X).map_comp _ _)
        (E.D.map_comp g h) }
  exact ⟨⟨D, fun _ => Iso.refl _, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm,
    E.ring, E.poly, E.poly_eq, E.base, E.substitution, m, fun _ _ => Category.comp_id _,
    hm, E.frobenius⟩⟩

end

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The bounded prisms of
Theorem II.3.6.4.1 with their residue points and substitutions assemble
over the full category of affine étale presentations. -/
theorem markedCharts_nonempty [Smooth f] : Nonempty (MarkedCharts f N k p J) := by
  obtain ⟨E⟩ := adamsDiagram_nonempty f N k p J
  exact pcs_assemble f N k p J E

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The chosen diagram of
marked Adams envelopes, simultaneously for every chart and degree. -/
@[expose] def markedCharts [Smooth f] : MarkedCharts f N k p J :=
  Classical.choice (markedCharts_nonempty f N k p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The cosimplicial B-algebra
of sections on all completed diagonals, including their descent data. -/
@[expose] def KpAlgebra [Smooth f] : CosimplicialObject (CommAlgCat.{u+1} B) :=
  replacement ((markedCharts f N k p J).test ⋙
    PrismTest.rings (J.structureMap f) J.normalization p)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The map of cosimplicial
B-algebras computing evaluation on the marked diagonals. -/
@[expose] def alphaAlgebra [Smooth f] :
    replacement (PrismTest.rings (J.structureMap f) J.normalization p) ⟶
      KpAlgebra f N k p J :=
  evaluateStrings _ (markedCharts f N k p J).test

end Marked

section Total

open AlgebraicTopology
open scoped Simplicial
variable {R : Type u} [CommRing R] (D : CosimplicialObject (CommAlgCat.{u+1} R))

local notation "U" => (forget₂ (CommAlgCat R) (AlgCat R) ⋙
    forget₂ (AlgCat R) (ModuleCat R))

/-- Constant cochains in degree zero. -/
@[expose] def scalarCochain :
    (ModuleCat.uliftFunctor.{u+1,u} R).obj (ModuleCat.of R R) ⟶ (D ⋙ U).obj ⦋0⦌ :=
  ModuleCat.ofHom (Y := (D ⋙ U).obj ⦋0⦌)
    { toFun := fun b => algebraMap R (D.obj ⦋0⦌) b.down
      map_add' := fun x y => map_add _ x.down y.down
      map_smul' := fun a x => (map_mul (algebraMap R (D.obj ⦋0⦌)) a x.down).trans
        (Algebra.smul_def a (algebraMap R (D.obj ⦋0⦌) x.down)).symm }

/-- The two cofaces have the same restriction to the coefficient ring. -/
theorem scalarCochain_d :
    scalarCochain D ≫ (AlternatingCofaceMapComplex.obj (D ⋙ U)).d 0 1 = 0 := by
  have h : scalarCochain D ≫ CosimplicialObject.δ (D ⋙ U) (0 : Fin 2) =
      scalarCochain D ≫ CosimplicialObject.δ (D ⋙ U) (1 : Fin 2) := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun a => ((D.δ (0 : Fin 2)).hom.commutes a.down).trans
      ((D.δ (1 : Fin 2)).hom.commutes a.down).symm
  change scalarCochain D ≫ (AlternatingCofaceMapComplex.obj (D ⋙ U)).d 0 (0 + 1) = 0
  simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlternatingCofaceMapComplex.objD]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
    Preadditive.comp_add, Preadditive.comp_neg, h, add_neg_cancel]
  rfl

/-- Unit of a cosimplicial algebra in the derived category. -/
@[expose] def totalUnit :
    (DerivedCategory.singleFunctor (ModuleCat.{u+1} R) 0).obj
      ((ModuleCat.uliftFunctor.{u+1,u} R).obj (ModuleCat.of R R)) ⟶ (total R).obj D :=
  degreeZeroClass (K := AlternatingCofaceMapComplex.obj (D ⋙ U))
    (scalarCochain D) (scalarCochain_d D)

/-- A semilinear map of cosimplicial modules gives a semilinear map of
their total complexes, with the same scalar twist. -/
@[expose] def totalSemilinear (σ : R →+* R)
    (φ : D ⋙ U ⟶ (D ⋙ U) ⋙ ModuleCat.restrictScalars σ) :
    (total R).obj D ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj ((total R).obj D) :=
  let V := ModuleCat.restrictScalars.{u+1} σ
  let K := AlternatingCofaceMapComplex.obj (D ⋙ U)
  let g : K ⟶ (V.mapHomologicalComplex _).obj K :=
    CochainComplex.ofHom (fun n => φ.app ⦋n⦌) fun n => by
      change K.d n (n+1) ≫ φ.app ⦋n+1⦌ = φ.app ⦋n⦌ ≫ V.map (K.d n (n+1))
      simp only [K, AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
        AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul,
        Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
        Preadditive.zsmul_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg ((-1 : ℤ) ^ i.val • ·) (φ.naturality (SimplexCategory.δ i))
  DerivedCategory.Q.map (HomologicalComplex.extendMap g ComplexShape.embeddingUpNat ≫
    (HomologicalComplex.mapHomologicalComplexExtendIso V K ComplexShape.embeddingUpNat).hom) ≫
      V.mapDerivedCategoryFactors.inv.app _

end Total

section Frobenius

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}
  {L : Type (u + 1)} [Category.{v} L] (v : L ⥤ PrismTest f N p)

local notation "B" => CompletedBase G p
local notation "D" => replacement (v ⋙ PrismTest.rings f N p)
local notation "U" => (forget₂ (CommAlgCat B) (AlgCat B) ⋙
    forget₂ (AlgCat B) (ModuleCat B))

local instance kp346_instPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The Frobenius of a test
prism acts on scalars by the Frobenius of B. -/
theorem testFrobenius_base (S : PrismTest f N p) (b : B) :
    let := S.delta
    DeltaRing.frobenius p.val S.ring (algebraMap B S.ring b) =
      algebraMap B S.ring (completedFrobenius p N b) := by
  let := S.delta
  change DeltaRing.frobenius p.val S.ring _ = _
  rw [DeltaRing.frobenius_apply, S.base_delta]
  let e := completedBaseEquiv G p
  let := G.completedDeltaRing p (N.bounded p)
  change _ = algebraMap B S.ring (e.symm (DeltaRing.frobenius p.val _ (e b)))
  rw [DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast, e.symm_apply_apply,
    map_add, map_pow, map_mul, map_natCast]

private theorem kp346_frobenius_map {S T : PrismTest f N p} (g : S ⟶ T) (z : S.ring) :
    let := S.delta
    let := T.delta
    DeltaRing.frobenius p.val T.ring (g.ring.hom z) =
      g.ring.hom (DeltaRing.frobenius p.val S.ring z) := by
  let := S.delta
  let := T.delta
  dsimp only
  rw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
    map_natCast, g.delta]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. On every string of
diagonal substitutions apply the δ-Frobenius in its last ring. -/
@[expose] def frobeniusCochains :
    D ⋙ U ⟶ (D ⋙ U) ⋙ ModuleCat.restrictScalars (completedFrobenius p N) where
  app a := ModuleCat.ofHom
    (X := (D ⋙ U).obj a)
    (Y := ((D ⋙ U) ⋙ ModuleCat.restrictScalars (completedFrobenius p N)).obj a)
    { toFun := fun x s =>
        let S := v.obj (s.obj (Fin.last a.len))
        let := S.delta
        DeltaRing.frobenius p.val S.ring (x s)
      map_add' := fun x y => funext fun _ => map_add _ _ _
      map_smul' := fun b x => by
        funext s
        let S := v.obj (s.obj (Fin.last a.len))
        let := S.delta
        let y : S.ring := x s
        change DeltaRing.frobenius p.val S.ring (b • y) =
          completedFrobenius p N b • DeltaRing.frobenius p.val S.ring y
        rw [Algebra.smul_def, map_mul, testFrobenius_base, Algebra.smul_def] }
  naturality a b θ := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => funext fun s => ?_
    let g := v.map (s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len)))))
    exact kp346_frobenius_map g (x (θ.toOrderHom.toFunctor ⋙ s))

end Frobenius

section Projection

open AlgebraicTopology
open scoped Simplicial

variable {R : Type u} [CommRing R] {I : Type (u + 1)} [Category.{v} I]
local notation "U" => (forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R))

/-- The projection of a totalization to a single ring, given by evaluation
on the constant string of length zero. -/
@[expose] def totalProjection {M : ModuleCat.{u+1} R}
    (D : CosimplicialObject (CommAlgCat.{u+1} R)) (g : (D ⋙ U).obj ⦋0⦌ ⟶ M) :
    (total R).obj D ⟶ (DerivedCategory.singleFunctor _ 0).obj M :=
  degreeZeroProjection (K := AlternatingCofaceMapComplex.obj (D ⋙ U)) g

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Evaluation of a cochain
of the test site on an individual bounded prism. -/
@[expose] def testProjection {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}
    (S : PrismTest f N p) :
    (total (CompletedBase G p)).obj (replacement (PrismTest.rings f N p)) ⟶
      (DerivedCategory.singleFunctor _ 0).obj ((structureModules f N p).obj S) :=
  totalProjection _ (ModuleCat.ofHom
    (Y := (structureModules f N p).obj S)
    { toFun := fun x => ULift.up (x ((Functor.const (Fin 1)).obj S))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })

end Projection

/-! ### Computing sections on the test category -/

section
open Masullo.Roos HomologicalComplex
variable {R : Type v} [CommRing R] {L : Type v} [SmallCategory L]
  (V : L ⥤ ModuleCat.{v} R)
  (I : CochainComplex (L ⥤ ModuleCat.{v} R) ℕ)
  (η : (CochainComplex.single₀ _).obj V ⟶ I)

-- Extend the specified augmentation strictly, so that the comparison respects the unit.
private theorem pcs_lift (hinj : ∀ n, Injective (I.X n)) :
    ∃ g : cobar V ⟶ I, cobarι V ≫ g = η := by
  have hm : Mono (cbAug V) :=
    (NatTrans.mono_iff_mono_app _).mpr fun j => (ModuleCat.mono_iff_injective _).mpr
      (cbAug_injective V j)
  have h0 : cbAug V ≫ (cobar V).d 0 1 = 0 := by
    refine NatTrans.ext (funext fun j => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact cbAug_d V j x
  have h1 : (ShortComplex.mk _ _ h0).Exact :=
    shortComplex_exact_of_pointwise _ fun j x hx => ⟨_, cobar_exact_zero V j x hx⟩
  let a := Injective.factorThru (η.f 0) (cbAug V)
  have ha : cbAug V ≫ a = η.f 0 := Injective.comp_factorThru _ _
  have hz : cbAug V ≫ a ≫ I.d 0 1 = 0 := by
    rw [← Category.assoc, ha, η.comm, single_obj_d, zero_comp]
  let b := h1.descToInjective _ hz
  have hb : (cobar V).d 0 1 ≫ b = a ≫ I.d 0 1 := h1.comp_descToInjective _ _
  refine ⟨CochainComplex.mkHom _ _ a b hb (fun n ⟨x, y, w⟩ => ?_), ?_⟩
  · have h := (exactAt_iff' _ n (n+1) (n+2) (by simp)
      (by simp only [CochainComplex.next]; rfl)).mp (cobar_exactAt_succ V n)
    exact ⟨h.descToInjective (y ≫ I.d (n+1) (n+2)) (by
      erw [← Category.assoc, w, Category.assoc, d_comp_d, comp_zero]),
      h.comp_descToInjective _ _⟩
  · apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    simp only [CochainComplex.fromSingle₀Equiv_apply_coe, comp_f, cobarι]
    exact ha

private theorem pcs_lim (hη : QuasiIso η) (hinj : ∀ n, Injective (I.X n)) :
    ∃ g : cobar V ⟶ I, cobarι V ≫ g = η ∧ QuasiIso ((lim.mapHomologicalComplex _).map g) := by
  obtain ⟨g, hg⟩ := pcs_lift V I η hinj
  have : QuasiIso (cobarι V ≫ g) := hg.symm ▸ hη
  have : QuasiIso g := quasiIso_of_comp_left (cobarι V) g
  have : QuasiIso (extendMap g ComplexShape.embeddingUpNat) :=
    (quasiIso_extendMap_iff _ _).mpr inferInstance
  exact ⟨g, hg, (quasiIso_mapHomologicalComplex_map_extendMap_iff lim
    ComplexShape.embeddingUpNat g).mp (lim_quasiIso _ (isZero_extend_X_neg _)
      (isZero_extend_X_neg _) (roAcyclic_extend_X _ (roAcyclic_cbObj V))
        (roAcyclic_extend_X I fun n => roAcyclic_injective _))⟩

end

section
attribute [local instance] ModuleCat.hasLimitsOfSize
private theorem pcs_limits {R : Type u} [CommRing R] {L : Type (u+1)}
    [SmallCategory L] : HasLimitsOfShape L (ModuleCat.{u+1} R) := ModuleCat.hasLimitsOfShape

attribute [local instance] pcs_limits

private theorem pcs_lim_additive {R : Type u} [CommRing R] {L : Type (u+1)}
    [SmallCategory L] : (lim : (L ⥤ ModuleCat.{u+1} R) ⥤ ModuleCat.{u+1} R).Additive where
  map_add {F G f g} := by
    refine limit.hom_ext fun j => ?_
    simp only [lim_map, limMap_π, Preadditive.add_comp, NatTrans.app_add, Preadditive.comp_add]

attribute [local instance] pcs_lim_additive

section
open HomologicalComplex
variable {R : Type u} [CommRing R]
  {L : Type (u+1)} [SmallCategory L] {E : Type (u+1)} [Category.{u} E]
  (π : L ⥤ E) (Y : E)
  (V : L ⥤ ModuleCat.{u+1} R)

local notation "K" => Functor.obj (CochainComplex.single₀ _) V
local notation "I" => diagramResolution K
local notation "η" => diagramResolutionMap K
local notation "𝓗" => Functor.obj (HomologicalComplex.asFunctor (kanComplex π K)) Y

private def pcs_leg (i : L) (a : Y ⟶ π.obj i) : 𝓗 ⟶ (I).asFunctor.obj i :=
  (kanComplex π K).asFunctor.map a ≫ (kanCounit π K).app i

-- At an initial object the Kan extension is a limit. Keep the formula for every projection.
private theorem pcs_kan (hY : IsInitial Y) (a : ∀ i, Y ⟶ π.obj i) :
    ∃ e : 𝓗 ≅ ((lim (J := L) (C := ModuleCat.{u+1} R)).mapHomologicalComplex (.up ℕ)).obj I,
      ∀ i, e.hom ≫ (NatTrans.mapHomologicalComplex (lim.π i :
        (lim : (L ⥤ (ModuleCat.{u+1} R)) ⥤ (ModuleCat.{u+1} R)) ⟶
          (evaluation L (ModuleCat.{u+1} R)).obj i) _).app I = pcs_leg π Y V i (a i) := by
  let e := π.ranCompLimIso (H := (ModuleCat.{u+1} R))
  let r : π.ran (H := (ModuleCat.{u+1} R)) ⋙ lim ⟶ π.ran ⋙ (evaluation E (ModuleCat.{u+1} R)).obj Y :=
    Functor.whiskerLeft _ (lim.π Y)
  have h (F : L ⥤ (ModuleCat.{u+1} R)) : IsIso (r.app F) :=
    (limit.isLimit (π.ran.obj F)).isIso_π_app_of_isInitial Y hY
  have hr : IsIso r := NatIso.isIso_of_isIso_app _
  let d := (asIso r).symm ≪≫ e
  refine ⟨(NatIso.mapHomologicalComplex d (.up ℕ)).app I, fun i => ?_⟩
  ext n : 1
  let F := (I).X n
  have eq : (d.hom.app F) ≫ limit.π F i =
      (π.ran.obj F).map (a i) ≫ (π.ranCounit.app F).app i := by
    apply (cancel_epi (r.app F)).mp
    dsimp only [d, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    erw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id_app (asIso r), Category.id_comp]
    exact (Functor.limitIsoOfIsRightKanExtension_hom_π (π.ran.obj F)
      (π.ranCounit.app F) i).trans (by
        dsimp only [r, Functor.whiskerLeft_app, lim.π]
        rw [← Category.assoc, limit.w])
  exact eq

private theorem pcs_unit_leg (m : (Functor.const L).obj ((ModuleCat.uliftFunctor.{u+1,u} R).obj
    (ModuleCat.of R R)) ⟶ (K).X 0) (i : L) (a : Y ⟶ π.obj i) :
    (kanUnit π K m).app Y ≫ (pcs_leg π Y V i a).f 0 = m.app i ≫ ((η).f 0).app i := by
  let F := (I).X 0
  have e := ((π.ranAdjunction (ModuleCat.{u+1} R)).homEquiv
    ((Functor.const E).obj ((ModuleCat.uliftFunctor.{u+1,u} R).obj (ModuleCat.of R R))) F).symm_apply_apply
      (m ≫ (η).f 0)
  rw [Adjunction.homEquiv_counit, Functor.ranAdjunction_counit] at e
  have h := NatTrans.congr_app e i
  rw [NatTrans.comp_app] at h
  have hn : (kanUnit π K m).app Y ≫ (π.ran.obj F).map a = (kanUnit π K m).app (π.obj i) :=
    ((kanUnit π K m).naturality a).symm.trans (Category.id_comp _)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (π.ranCounit.app F).app i) hn).trans h)

end

section
open Masullo.Roos HomologicalComplex
variable {R : Type u} [CommRing R] {L : Type (u+1)} [SmallCategory L]

-- Roos cochains use one universe for the ring, index and modules. Transport the
-- resolution across the scalar equivalence, then bring its comparison back.
private def pcs_equiv (R : Type u) [CommRing R] :
    ModuleCat.{u+1} R ≌ ModuleCat.{u+1} (ULift.{u+1} R) :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv

private theorem pcs_W_additive (R : Type u) [CommRing R] : (pcs_equiv R).functor.Additive :=
  inferInstanceAs (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv : ULift.{u+1} R ≃+* R).toRingHom).Additive

private theorem pcs_U_additive (R : Type u) [CommRing R] : (pcs_equiv R).inverse.Additive :=
  inferInstanceAs (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv : ULift.{u+1} R ≃+* R).symm.toRingHom).Additive

attribute [local instance] pcs_W_additive pcs_U_additive

local notation "𝓦" => Equivalence.functor (pcs_equiv R)
local notation "𝓤" => Equivalence.inverse (pcs_equiv R)
local notation "𝓟" => Functor.obj (Functor.whiskeringRight L _ _) 𝓦
local notation "𝓓" => Functor.obj (Functor.whiskeringRight L _ _) 𝓤
variable (V : L ⥤ (ModuleCat.{u+1} R))
local notation "K" => Functor.obj (CochainComplex.single₀ _) V
local notation "I" => diagramResolution K
local notation "η" => diagramResolutionMap K

private theorem pcs_raised :
    ∃ (b : K ⟶ (((𝓓).mapHomologicalComplex (.up ℕ)).obj (cobar (V ⋙ 𝓦))))
      (g : (((𝓓).mapHomologicalComplex (.up ℕ)).obj (cobar (V ⋙ 𝓦))) ⟶ I),
      QuasiIso b ∧ b ≫ g = η ∧
      b.f 0 = (𝓓).map (cbAug (V ⋙ 𝓦)) ∧
      QuasiIso (((lim (J := L) (C := ModuleCat.{u+1} R)).mapHomologicalComplex (.up ℕ)).map g) := by
  let e := (pcs_equiv R).congrRight (E := L)
  have : (𝓟).IsEquivalence := e.isEquivalence_functor
  have : (𝓓).IsEquivalence := e.isEquivalence_inverse
  let P := (𝓟).mapHomologicalComplex (.up ℕ)
  let D := (𝓓).mapHomologicalComplex (.up ℕ)
  let j := (singleMapHomologicalComplex (𝓟) (.up ℕ) 0).inv.app V ≫ P.map η
  have h := (diagramResolution_exists K).choose_spec.choose_spec
  have hq : QuasiIso η := h.1
  have hj : QuasiIso (P.map η) := quasiIso_map_of_preservesHomology _ _
  have hp (n : ℕ) : Injective ((P.obj I).X n) := (e.map_injective_iff _).mpr (h.2 n)
  obtain ⟨g, hg, hlim⟩ := pcs_lim (V ⋙ 𝓦) (P.obj I) j (by dsimp only [j]; infer_instance) hp
  let b : K ⟶ D.obj (cobar (V ⋙ 𝓦)) :=
    (singleMapHomologicalComplex (𝓓) (.up ℕ) 0).inv.app (V ⋙ 𝓦) ≫ D.map (cobarι (V ⋙ 𝓦))
  have hb : QuasiIso (D.map (cobarι (V ⋙ 𝓦))) := quasiIso_map_of_preservesHomology _ _
  have hb' : QuasiIso b := quasiIso_comp
    ((singleMapHomologicalComplex (𝓓) (.up ℕ) 0).inv.app (V ⋙ 𝓦)) (D.map (cobarι (V ⋙ 𝓦)))
  refine ⟨b, D.map g, hb', ?_, ?_, ?_⟩
  · apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    have ht := congrArg (fun f => HomologicalComplex.Hom.f f 0) hg
    simp only [comp_f, j, singleMapHomologicalComplex_inv_app_self, P,
      Functor.mapHomologicalComplex_map_f] at ht
    exact congrArg (𝓓).map ht
  · rfl
  · let t := NatIso.mapHomologicalComplex (preservesLimitNatIso (J := L) (𝓤)) (.up ℕ)
    exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (t.app _) (t.app _)
      (t.hom.naturality g).symm)).mp
        (quasiIso_map_of_preservesHomology ((lim.mapHomologicalComplex _).map g) (𝓤))
end

section
open HomologicalComplex
variable {R : Type u} [CommRing R]
  {K C I : CochainComplex (ModuleCat.{u+1} R) ℕ}
  {M : ModuleCat.{u+1} R}

private theorem pcs_proj (b : K ⟶ C) (g : C ⟶ I) (η : K ⟶ I)
    (hb : QuasiIso b) (hg : b ≫ g = η)
    (r : C.X 0 ⟶ M) (z : K.X 0 ⟶ M) (hz : b.f 0 ≫ r = z)
    (a : DerivedCategory.Q.obj (I.extend ComplexShape.embeddingUpNat) ⟶
      DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat))
    (ha : DerivedCategory.Q.map (extendMap η ComplexShape.embeddingUpNat) ≫ a = 𝟙 _) :
    DerivedCategory.Q.map (extendMap g ComplexShape.embeddingUpNat) ≫ a ≫
      degreeZeroProjection (K := K) z = degreeZeroProjection (K := C) r := by
  have : QuasiIso (extendMap b ComplexShape.embeddingUpNat) :=
    (quasiIso_extendMap_iff _ _).mpr hb
  apply (cancel_epi (DerivedCategory.Q.map (extendMap b ComplexShape.embeddingUpNat))).mp
  rw [← Category.assoc, ← Functor.map_comp, ← extendMap_comp, hg, ← Category.assoc, ha,
    Category.id_comp]
  simp only [degreeZeroProjection, ← Functor.map_comp, ← Category.assoc, ← extendMap_comp]
  congr 3
  apply (CochainComplex.toSingle₀Equiv _ _).injective
  exact hz.symm

private theorem pcs_unit (f : C ⟶ I) (m : M ⟶ C.X 0) (n : M ⟶ I.X 0)
    (hm : m ≫ C.d 0 1 = 0) (hn : n ≫ I.d 0 1 = 0) (h : m ≫ f.f 0 = n) :
    degreeZeroClass (K := C) m hm ≫ DerivedCategory.Q.map (extendMap f ComplexShape.embeddingUpNat) =
      degreeZeroClass (K := I) n hn := by
  simp only [degreeZeroClass, ← Functor.map_comp, Category.assoc, ← extendMap_comp]
  congr 3
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  exact Subtype.ext h

end

section
open Masullo.Roos HomologicalComplex AlgebraicTopology
open scoped Simplicial

variable {R : Type u} [CommRing R] {L : Type (u+1)} [SmallCategory L] (D : L ⥤ CommAlgCat.{u} R)
private def pcs_modules : L ⥤ ModuleCat.{u+1} R :=
  D ⋙ modules R ⋙ ModuleCat.uliftFunctor.{u+1,u} R
local notation "V" => pcs_modules D
local notation "𝓦" => Equivalence.functor (pcs_equiv R)
local notation "𝓤" => Equivalence.inverse (pcs_equiv R)
local notation "𝓓" => Functor.obj (Functor.whiskeringRight L _ _) 𝓤
local notation "𝓐" => (replacement D ⋙ (forget₂ (CommAlgCat R) (AlgCat R) ⋙
  forget₂ (AlgCat R) (ModuleCat R)))

-- The replacement of rings lifts each value to the module universe coordinatewise.
private def pcs_cochains :
    𝓐 ≅ (cosimp (V ⋙ 𝓦) ⋙ 𝓤) :=
  NatIso.ofComponents (fun a => LinearEquiv.toModuleIso
    (show (𝓐).obj a ≃ₗ[R] (cosimp (V ⋙ 𝓦) ⋙ 𝓤).obj a from
      { toFun := fun x s => ULift.up (x s)
        invFun := fun y s => (y s).down
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

private theorem pcs_alt {C E : Type*} [Category* C] [Category* E]
    [Preadditive C] [Preadditive E] (F : C ⥤ E) [F.Additive]
    {X : CosimplicialObject E} {Y : CosimplicialObject C} (φ : X ⟶ Y ⋙ F) (n : ℕ) :
    φ.app ⦋n⦌ ≫ F.map ((AlternatingCofaceMapComplex.obj Y).d n (n+1)) =
      (AlternatingCofaceMapComplex.obj X).d n (n+1) ≫ φ.app ⦋n+1⦌ := by
  symm
  simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d, AlternatingCofaceMapComplex.objD,
    Functor.map_sum, Functor.map_zsmul, Preadditive.comp_sum, Preadditive.sum_comp,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg ((-1 : ℤ) ^ i.val • ·) (φ.naturality (SimplexCategory.δ i))

private def pcs_tot :
    AlternatingCofaceMapComplex.obj 𝓐 ≅
      ((𝓤).mapHomologicalComplex (.up ℕ)).obj (complexFunctor.obj (V ⋙ 𝓦)) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (pcs_cochains D).app ⦋n⦌) (by
    rintro n _ rfl
    have : (𝓤).Additive := pcs_U_additive R
    exact pcs_alt (𝓤) (pcs_cochains D).hom n)

private def pcs_total_limit :
    AlternatingCofaceMapComplex.obj 𝓐 ≅
      ((lim (J := L) (C := ModuleCat.{u+1} R)).mapHomologicalComplex (.up ℕ)).obj
        (((𝓓).mapHomologicalComplex (.up ℕ)).obj (cobar (V ⋙ 𝓦))) :=
  pcs_tot D ≪≫
    ((𝓤).mapHomologicalComplex _).mapIso (limCobarIso (V ⋙ 𝓦)).symm ≪≫
    (NatIso.mapHomologicalComplex (preservesLimitNatIso (J := L) (𝓤)) (.up ℕ)).app
      (cobar (V ⋙ 𝓦))

private theorem pcs_total_leg (i : L) :
    (pcs_total_limit D).hom.f 0 ≫ limit.π ((𝓓).obj (cbObj (V ⋙ 𝓦) 0)) i =
      (pcs_tot D).hom.f 0 ≫ (𝓤).map ((limCone (V ⋙ 𝓦) 0).π.app i) := by
  let F := V ⋙ 𝓦
  have h : (limCobarXIso F 0).inv ≫ limit.π (cbObj F 0) i = (limCone F 0).π.app i :=
    limit.isoLimitCone_inv_π ⟨limCone F 0, limConeIsLimit F 0⟩ i
  have hh : ((pcs_tot D).hom.f 0 ≫ (𝓤).map (limCobarXIso F 0).inv ≫
        (preservesLimitIso (𝓤) (cbObj F 0)).hom) ≫ limit.π (cbObj F 0 ⋙ 𝓤) i =
      (pcs_tot D).hom.f 0 ≫ (𝓤).map ((limCone F 0).π.app i) := by
    rw [Category.assoc, Category.assoc, preservesLimitIso_hom_π, ← Functor.map_comp, h]
  exact hh

end

section
open HomologicalComplex AlgebraicTopology
open scoped Simplicial
variable {R : Type u} [CommRing R] {C P : CochainComplex (ModuleCat.{u+1} R) ℕ}
  {M : ModuleCat.{u+1} R}

private theorem pcs_pre (p : C ⟶ P) (r : P.X 0 ⟶ M) :
    DerivedCategory.Q.map (extendMap p ComplexShape.embeddingUpNat) ≫
      degreeZeroProjection (K := P) r = degreeZeroProjection (K := C) (p.f 0 ≫ r) := by
  simp only [degreeZeroProjection, ← Functor.map_comp, ← Category.assoc, ← extendMap_comp]
  congr 3
  apply (CochainComplex.toSingle₀Equiv _ _).injective
  rfl

private theorem pcs_derived_leg {Y Z I K : CochainComplex (ModuleCat.{u+1} R) ℕ}
    (t : C ⟶ Y) (f : Y ⟶ Z) (k : Z ⟶ I) (q : C ⟶ P) (g : P ⟶ I)
    (hw : t ≫ f ≫ k = q ≫ g)
    (a : DerivedCategory.Q.obj (I.extend ComplexShape.embeddingUpNat) ⟶
      DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat))
    (z : K.X 0 ⟶ M) (r : P.X 0 ⟶ M) (v : C.X 0 ⟶ M)
    (h : DerivedCategory.Q.map (extendMap g ComplexShape.embeddingUpNat) ≫
        a ≫ degreeZeroProjection (K := K) z = degreeZeroProjection (K := P) r)
    (hq : q.f 0 ≫ r = v) :
    DerivedCategory.Q.map (extendMap t ComplexShape.embeddingUpNat) ≫
      DerivedCategory.Q.map (extendMap f ComplexShape.embeddingUpNat) ≫
        (DerivedCategory.Q.map (extendMap k ComplexShape.embeddingUpNat) ≫ a) ≫
          degreeZeroProjection (K := K) z = degreeZeroProjection (K := C) v := by
  have w := congrArg (fun l => DerivedCategory.Q.map (extendMap l ComplexShape.embeddingUpNat)) hw
  simp only [extendMap_comp, Functor.map_comp] at w
  rw [Category.assoc _ a, ← Category.assoc _ _ (a ≫ _), ← Category.assoc, w,
    Category.assoc, h, pcs_pre, hq]

private theorem pcs_unit_comp {E : Type*} [Category* E] {A B C D F G H : E}
    {x : A ⟶ B} {t : B ⟶ C} {u : A ⟶ C} {e : C ⟶ D} {π : D ⟶ F}
    {l : C ⟶ F} {q : B ⟶ G} {g : G ⟶ F} {m : A ⟶ H} {b : H ⟶ G} {η : H ⟶ F}
    (hi : e ≫ π = l) (hw : t ≫ l = q ≫ g) (hx : x ≫ q = m ≫ b)
    (hg : b ≫ g = η) (hu : u ≫ l = m ≫ η) :
    ((x ≫ t) ≫ e) ≫ π = (u ≫ e) ≫ π := by
  rw [Category.assoc, hi, Category.assoc, hw, ← Category.assoc, hx, Category.assoc, hg,
    Category.assoc, hi, hu]

end

section
open HomologicalComplex Masullo.Roos AlgebraicTopology
open scoped Simplicial
variable {R : Type u} [CommRing R] {L : Type (u+1)} [SmallCategory L]
  {E : Type (u+1)} [Category.{u} E] (π : L ⥤ E) (Y : E)
  (D : L ⥤ CommAlgCat.{u} R)
local notation "V" => pcs_modules D
local notation "K" => Functor.obj (CochainComplex.single₀ _) V
local notation "I" => diagramResolution K
local notation "η" => diagramResolutionMap K
local notation "𝓗" => Functor.obj (HomologicalComplex.asFunctor (kanComplex π K)) Y
local notation "𝓐" => (replacement D ⋙ (forget₂ (CommAlgCat R) (AlgCat R) ⋙
  forget₂ (AlgCat R) (ModuleCat R)))
local notation "𝓣" => AlternatingCofaceMapComplex.obj 𝓐
local notation "𝓦" => Equivalence.functor (pcs_equiv R)
local notation "𝓤" => Equivalence.inverse (pcs_equiv R)
local notation "𝓓" => Functor.obj (Functor.whiskeringRight L _ _) 𝓤
local notation "𝓒" => Functor.obj (Functor.mapHomologicalComplex 𝓓 (ComplexShape.up ℕ))
  (cobar (V ⋙ 𝓦))

private def pcs_ev (i : L) : (𝓣).X 0 ⟶ (V).obj i :=
  ModuleCat.ofHom (Y := (V).obj i)
    { toFun := fun x => ULift.up (x ((Functor.const (Fin 1)).obj i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

-- The constant cochain restricts to the given scalar family under the cobar augmentation.
private theorem pcs_scalar_leg
    (m : (Functor.const L).obj ((ModuleCat.uliftFunctor.{u+1,u} R).obj
      (ModuleCat.of R R)) ⟶ (K).X 0)
    (hm : ∀ (i : L) (x : ULift.{u+1} R), (m.app i).hom x =
      ULift.up (algebraMap R (D.obj i) x.down))
    (b : K ⟶ 𝓒) (hb0 : b.f 0 = (𝓓).map (cbAug (V ⋙ 𝓦))) (i : L)
    (q : 𝓣 ⟶ (𝓒).asFunctor.obj i)
    (hc : q.f 0 = (pcs_tot D).hom.f 0 ≫ (𝓤).map ((limCone (V ⋙ 𝓦) 0).π.app i)) :
    scalarCochain (replacement D) ≫ q.f 0 = m.app i ≫ (b.f 0).app i := by
  refine (congrArg (scalarCochain (replacement D) ≫ ·) hc).trans ?_
  refine Eq.trans ?_ (congrArg (m.app i ≫ ·) (NatTrans.congr_app hb0.symm i))
  refine ModuleCat.hom_ext (LinearMap.ext fun x => cbObj_ext (V ⋙ 𝓦) fun σ h => ?_)
  exact (congrArg ULift.up (((D.map h).hom.commutes x.down).symm)).trans
    (congrArg (fun y => ((V).map h).hom y) (hm i x).symm)

-- Compare complexes before passing to the derived category. Each leg factors through
-- the evaluated cobar resolution, with a retraction in degree zero.
private theorem pcs_realize (hY : IsInitial Y) (a : ∀ i, Y ⟶ π.obj i)
    (m : (Functor.const L).obj ((ModuleCat.uliftFunctor.{u+1,u} R).obj
      (ModuleCat.of R R)) ⟶ (K).X 0)
    (hm : ∀ (i : L) (x : ULift.{u+1} R), (m.app i).hom x =
      ULift.up (algebraMap R (D.obj i) x.down)) :
    ∃ t : 𝓣 ⟶ 𝓗, QuasiIso t ∧
      scalarCochain (replacement D) ≫ t.f 0 = (kanUnit π K m).app Y ∧
      ∀ i, ∃ (b : (K).asFunctor.obj i ⟶ (𝓒).asFunctor.obj i)
        (g : (𝓒).asFunctor.obj i ⟶ (I).asFunctor.obj i)
        (p : 𝓣 ⟶ (𝓒).asFunctor.obj i) (r : ((𝓒).asFunctor.obj i).X 0 ⟶ (V).obj i),
        QuasiIso b ∧ b ≫ g = (((evaluation L _).obj i).mapHomologicalComplex _).map η ∧
        t ≫ pcs_leg π Y V i (a i) = p ≫ g ∧
        b.f 0 ≫ r = 𝟙 ((V).obj i) ∧ p.f 0 ≫ r = pcs_ev D i := by
  obtain ⟨b, g, hb, hg, hb0, hlim⟩ := pcs_raised V
  obtain ⟨e, he⟩ := pcs_kan π Y V hY a
  let ℓ := (lim (J := L) (C := ModuleCat.{u+1} R)).mapHomologicalComplex (.up ℕ)
  let c := pcs_total_limit D
  let t : 𝓣 ⟶ 𝓗 := c.hom ≫ ℓ.map g ≫ e.inv
  have ht : t ≫ e.hom = c.hom ≫ ℓ.map g := by
    simp only [t, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let ev := fun i => ((evaluation L (ModuleCat.{u+1} R)).obj i).mapHomologicalComplex (.up ℕ)
  let pr := fun i => NatTrans.mapHomologicalComplex (lim.π i :
    (lim : (L ⥤ ModuleCat.{u+1} R) ⥤ _) ⟶ (evaluation L _).obj i) (.up ℕ)
  have hw (i : L) : t ≫ pcs_leg π Y V i (a i) =
      (c.hom ≫ (pr i).app 𝓒) ≫ (ev i).map g := by
    exact (congrArg (t ≫ ·) (he i).symm).trans
      (((Category.assoc t e.hom _).symm.trans (congrArg (· ≫ (pr i).app I) ht)).trans
        ((Category.assoc c.hom _ _).trans ((congrArg (c.hom ≫ ·) ((pr i).naturality g)).trans
          (Category.assoc _ _ _).symm)))
  have hc (i : L) : (c.hom ≫ (pr i).app 𝓒).f 0 =
      (pcs_tot D).hom.f 0 ≫ (𝓤).map ((limCone (V ⋙ 𝓦) 0).π.app i) :=
    pcs_total_leg D i
  refine ⟨t, by dsimp only [t, ℓ]; infer_instance, ?_, fun i => ?_⟩
  · apply (cancel_mono (e.hom.f 0)).mp
    refine limit.hom_ext fun i => ?_
    have hw' : t.f 0 ≫ (pcs_leg π Y V i (a i)).f 0 =
        (c.hom ≫ (pr i).app 𝓒).f 0 ≫ (g.f 0).app i :=
      congrArg (fun f => HomologicalComplex.Hom.f f 0) (hw i)
    have hi : e.hom.f 0 ≫ limit.π ((I).X 0) i = (pcs_leg π Y V i (a i)).f 0 :=
      congrArg (fun f => HomologicalComplex.Hom.f f 0) (he i)
    have hunit := pcs_scalar_leg D m hm b hb0 i (c.hom ≫ (pr i).app 𝓒) (hc i)
    exact pcs_unit_comp hi hw' hunit
      (NatTrans.congr_app (congrArg (fun f => HomologicalComplex.Hom.f f 0) hg) i)
      (pcs_unit_leg π Y V m i (a i))
  · let r := (𝓤).map (ModuleCat.ofHom (cbEv (V ⋙ 𝓦) ((Functor.const (Fin 1)).obj i) (𝟙 i)))
    refine ⟨(ev i).map b, (ev i).map g, c.hom ≫ (pr i).app 𝓒, r,
      (quasiIso_iff_evaluation _).mp hb i, ?_, hw i, ?_, ?_⟩
    · exact ((ev i).map_comp b g).symm.trans (congrArg (ev i).map hg)
    · have hb' : ((ev i).map b).f 0 = ((𝓓).map (cbAug (V ⋙ 𝓦))).app i :=
        NatTrans.congr_app hb0 i
      refine (congrArg (· ≫ r) hb').trans ?_
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      exact (cbEv_cbAug (V ⋙ 𝓦) x ((Functor.const (Fin 1)).obj i) (𝟙 i)).trans
        (congrArg (fun z : (V ⋙ 𝓦).obj i ⟶ (V ⋙ 𝓦).obj i => z.hom x) ((V ⋙ 𝓦).map_id i))
    · exact congrArg (· ≫ r) (hc i)
end

section
open HomologicalComplex
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)
local notation "B" => CompletedBase G p
local notation "π" => PrismTest.toEtale f N p
local notation "𝓚" => prismaticComplex f N p
local notation "V" => structureModules f N p
local notation "D" => PrismTest.rings f N p
local notation "Y" => wholeSpace X

private def pcs_initial (Z : Scheme.{u}) : IsInitial (wholeSpace Z) := by
  apply IsTerminal.op
  refine IsTerminal.ofUniqueHom (fun S =>
    MorphismProperty.Over.homMk S.hom (Category.comp_id _)) (fun S g => ?_)
  exact MorphismProperty.Over.Hom.ext ((Category.comp_id _).symm.trans g.w)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. For a normalized global prism, the
derived Kan extension at the whole space is the totalization over all tests,
compatibly with the scalar unit and the evaluation at each test. -/
theorem testTotal_of_normalization :
    ∃ e : (prismaticSections f N p).obj Y ≅ (total B).obj (replacement D),
      prismaticUnit f N p Y ≫ e.hom = totalUnit (replacement D) ∧
      ∀ S : PrismTest f N p, e.hom ≫ testProjection S =
        (prismaticSections f N p).map (Quiver.Hom.op (MorphismProperty.Over.homMk S.space.hom
          (Category.comp_id _) : S.space ⟶ (Y).unop)) ≫ prismaticProjection f N p S := by
  let a (S : PrismTest f N p) : Y ⟶ (π).obj S :=
    Quiver.Hom.op (MorphismProperty.Over.homMk S.space.hom
      (Category.comp_id _) : S.space ⟶ (Y).unop)
  obtain ⟨t, ht, hu, hs⟩ := pcs_realize π Y D (pcs_initial X) a (prismaticUnitMap f N p)
    (fun _ _ => rfl)
  let d := ComplexShape.embeddingUpNat
  have : QuasiIso (extendMap t d) := (quasiIso_extendMap_iff _ _).mpr ht
  let e := asIso (DerivedCategory.Q.map (extendMap t d))
  refine ⟨e.symm, ?_, fun i => ?_⟩
  · refine (e.comp_inv_eq).mpr ?_
    exact (pcs_unit t _ _ (scalarCochain_d (replacement D))
      (NatTrans.congr_app (kanUnit_d π 𝓚 (prismaticUnitMap f N p)
        (prismaticUnitMap_d f N p)) Y) hu).symm
  · obtain ⟨b, g, q, r, hb, hg, hw, hr, hq⟩ := hs i
    refine (e.inv_comp_eq).mpr ?_
    let H := @asIso _ _ _ _ (toDerivedMap (diagramResolutionMap 𝓚)) (isIso_diagramResolutionMap 𝓚)
    have h := pcs_proj b g _ hb hg r (𝟙 _) hr (H.inv.app i) (Iso.hom_inv_id_app H i)
    exact (pcs_derived_leg t ((kanComplex π 𝓚).asFunctor.map (a i)) ((kanCounit π 𝓚).app i)
      q g hw (H.inv.app i) (𝟙 ((V).obj i)) r (pcs_ev D i) h hq).symm
end
end

section Realizations

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "B" => CompletedBase J.prism p
local notation "P" => prismaticSections (JointCompletion.structureMap J f) J.normalization p
local notation "D" => PrismTest.rings (JointCompletion.structureMap J f) J.normalization p

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The cochain replacement
computes the derived sections of the test diagram. Its projections are
the evaluation maps of the derived right Kan extension. -/
theorem testTotal_exists :
    ∃ e : (P).obj (wholeSpace X) ≅ (total B).obj (replacement D),
      prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X) ≫ e.hom =
        totalUnit (replacement D) ∧
      ∀ S : PrismTest (J.structureMap f) J.normalization p,
        e.hom ≫ testProjection S =
          (P).map (Quiver.Hom.op (MorphismProperty.Over.homMk S.space.hom
            (Category.comp_id _) : S.space ⟶ (wholeSpace X).unop)) ≫
          prismaticProjection (J.structureMap f) J.normalization p S := by
  exact testTotal_of_normalization (J.structureMap f) J.normalization p

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The B-linear realization of
Kₚ, before forgetting the multiplication of its cosimplicial algebra. -/
@[expose] def KpB [Smooth f] : DerivedCategory (ModuleCat.{u+1} B) :=
  (total B).obj (KpAlgebra f N k p J)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Semilinear Frobenius of
Kₚ, computed on the complete Adams envelopes by their δ-Frobenius. -/
@[expose] def KpBFrobenius [Smooth f] :
    KpB f N k p J ⟶ (ModuleCat.restrictScalars.{u+1} (completedFrobenius p J.normalization)).mapDerivedCategory.obj
      (KpB f N k p J) :=
  totalSemilinear (KpAlgebra f N k p J) (completedFrobenius p J.normalization)
    (frobeniusCochains (markedCharts f N k p J).test)

end Realizations

section SiteValues

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "F(" i ")" => (AllOrders.adams N
  (Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The derived projection from
site sections to the ring at a single chart, degree and factorial order,
using the canonical comparison with the full precision diagram. -/
@[expose] def levelProjection [Smooth f] (i : Index f) :
    DerivedCategory.Plus.ι.obj (siteCohomology f N k) ⟶
      (DerivedCategory.singleFunctor _ 0).obj ((levelModules f N k).obj i) :=
  siteProjection f N k i

/-- The coefficient restriction and the universe lift commute by the
identity map on the lifted module. -/
@[expose] def restrictRaise {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory ⋙ raise R ≅
      raise S ⋙ (ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory :=
  let e : ModuleCat.restrictScalars.{u} φ ⋙ ModuleCat.uliftFunctor.{u+1,u} R ≅
      ModuleCat.uliftFunctor.{u+1,u} S ⋙ ModuleCat.restrictScalars.{u+1} φ :=
    NatIso.ofComponents (fun M => LinearEquiv.toModuleIso
    (show (ModuleCat.uliftFunctor.{u+1,u} R).obj ((ModuleCat.restrictScalars.{u} φ).obj M) ≃ₗ[R]
        (ModuleCat.restrictScalars.{u+1} φ).obj ((ModuleCat.uliftFunctor.{u+1,u} S).obj M) from
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })) (fun _ => rfl)
  Functor.mapDerivedCategorySquareIso e

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The map from the original
site into Kₚ applies first the structure sheaf completion and then the
derived p-completion unit. -/
@[expose] def siteToKp :
    (raise A).obj (DerivedCategory.Plus.ι.obj (siteCohomology f N k)) ⟶
      (restrictAdicRaised G).obj ((raise Â).obj (Kp f N k p)) :=
  (raise A).map (DerivedCategory.Plus.ι.map (completionTheta f N k) ≫
    (restrictAdic G).map ((completionUnit (Ideal.span {(p.val : Â)})
      (Submodule.fg_span_singleton _)).app _)) ≫
    (restrictRaise (algebraMap A Â)).hom.app (Kp f N k p)

local notation "M" => markedCharts f N k p J

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The projection of the
B-linear complex to the completed envelope in any degree on any chart. -/
@[expose] def chartValue [Smooth f] (i : ℭ × SimplexCategory) :
    KpB f N k p J ⟶ (DerivedCategory.singleFunctor _ 0).obj
      ((structureModules (J.structureMap f) J.normalization p).obj ((M).test.obj i)) :=
  totalProjection (KpAlgebra f N k p J) (ModuleCat.ofHom
    (Y := (structureModules (J.structureMap f) J.normalization p).obj ((M).test.obj i))
    { toFun := fun x => ULift.up (x ((Functor.const (Fin 1)).obj i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Identification of the
totalization with the actual Kₚ of the site. At every (p,I)-precision m,
its composite from the uncompleted site must be the projection to a
factorial level followed by reduction. Both maps to the common quotient
are specified on all elements. -/
structure SiteRealization [Smooth f] where
  iso : (raise Â).obj (Kp f N k p) ≅ (restrictBase J.prism p).obj (KpB f N k p J)
  unit : (raise Â).map (KpUnit f N k p) ≫ iso.hom =
    degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
      (restrictBase J.prism p).map (totalUnit (KpAlgebra f N k p J))
  reduction (i : ℭ × SimplexCategory) (m : ℕ) :
    let R := ModuleCat.restrictScalars.{u+1} (toCompletedBase J.prism p)
    let V := ModuleCat.restrictScalars.{u+1} (algebraMap A Â)
    let W := ModuleCat.uliftFunctor.{u+1,u} A
    let Z := (structureModules (J.structureMap f) J.normalization p).obj ((M).test.obj i)
    let Q := W.obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m))
    ∃ (r : ℕ+) (h : N.factorialLevel k (i.1.ideal_le_kernel i.2.len) r ≤ H(i) ^ m)
      (d : V.obj (R.obj Z) ⟶ Q)
      (q : W.obj ((levelModules f N k).obj (i, OrderDual.toDual r)) ⟶ Q),
      (∀ x : ((M).test.obj i).ring,
        d.hom (ULift.up x) = ULift.up (AdicCompletion.evalₐ H(i) m (((M).ring i).symm x))) ∧
      (∀ x : i.1.Level N k i.2.len r, q.hom (ULift.up x) = ULift.up (Ideal.Quotient.factor h x)) ∧
      siteToKp f N k p ≫ (restrictAdicRaised G).map
          (iso.hom ≫ (restrictBase J.prism p).map (chartValue f N k p J i) ≫
            (R.mapDerivedCategorySingleFunctor 0).hom.app Z) ≫
          (V.mapDerivedCategorySingleFunctor 0).hom.app (R.obj Z) ≫
          (DerivedCategory.singleFunctor _ 0).map d =
        (raise A).map (levelProjection f N k (i, OrderDual.toDual r)) ≫
          (W.mapDerivedCategorySingleFunctor 0).hom.app _ ≫
          (DerivedCategory.singleFunctor _ 0).map q

end SiteValues

end Masullo.ADIV.PrimewiseComparisonUncompleted
