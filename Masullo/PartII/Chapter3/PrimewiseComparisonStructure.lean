module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Diagrams
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Imports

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
site sections to the ring at a single chart, degree and factorial order. -/
@[expose] def levelProjection [Smooth f] (i : Index f) :
    DerivedCategory.Plus.ι.obj (siteCohomology f N k) ⟶
      (DerivedCategory.singleFunctor _ 0).obj ((levelModules f N k).obj i) :=
  let K := inDegreeZero (levelModules f N k)
  let E := (evaluation (Index f) (ModuleCat.{u} A)).obj i
  let t := (E.mapHomologicalComplex _).map (toInjectiveModel K).hom
  haveI : QuasiIso t := (HomologicalComplex.quasiIso_iff_evaluation _).mp
    ((exists_injectiveModel K).choose_spec.choose_spec : QuasiIso (toInjectiveModel K).hom) i
  DerivedCategory.Plus.ι.map ((sections_over_charts f N k).choose_spec.choose.hom ≫
    (derivedByModel lim K).hom) ≫
    DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (lim.π i :
      (lim : (Index f ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A) ⟶ E) (ComplexShape.up ℤ)).app
      (injectiveModel K).obj) ≫ inv (DerivedCategory.Q.map t) ≫
    DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex E
      (ComplexShape.up ℤ) 0).hom.app (levelModules f N k)) ≫
    (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app _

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

section

private theorem pcs_base_square {C D E F : Type*} [Category* C] [Category* D]
    [Category* E] [Category* F] (P : C ⥤ D) (Q : E ⥤ F) (L : E ⥤ C) (T : F ⥤ D)
    (e : L ⋙ P ≅ Q ⋙ T) {X : C} {Y Z : E} (f : X ⟶ L.obj Y) (g : Y ⟶ Z) :
    P.map (f ≫ L.map g) ≫ e.hom.app Z =
      (P.map f ≫ e.hom.app Y) ≫ T.map (Q.map g) := by
  rw [P.map_comp, Category.assoc, Category.assoc]
  exact congrArg (P.map f ≫ ·) (e.hom.naturality g)

private theorem pcs_trans_square {C : Type*} [Category* C] {W X Y A B Z : C}
    {a : W ⟶ X} {b : X ⟶ Y} {c : W ⟶ A} {d : A ⟶ B}
    {x : X ⟶ B} {y : Y ⟶ Z} {z : B ⟶ Z}
    (h : a ≫ x = c ≫ d) (h' : b ≫ y = x ≫ z) : (a ≫ b) ≫ y = c ≫ d ≫ z := by
  rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]

private theorem pcs_bijective_comp {C : Type*} [Category* C] {W X Y Z : C}
    {a : W ⟶ X} {b : X ⟶ Y}
    (ha : Function.Bijective (fun q : X ⟶ Z => a ≫ q))
    (hb : Function.Bijective (fun q : Y ⟶ Z => b ≫ q)) :
    Function.Bijective (fun q : Y ⟶ Z => (a ≫ b) ≫ q) := by
  simp only [Category.assoc]
  exact ha.comp hb

private theorem pcs_map_follow {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {W : D} {X Y Z : C} {a : W ⟶ P.obj Y} {d : W ⟶ P.obj X}
    {b : X ⟶ Y} (h : a = d ≫ P.map b) (c : Y ⟶ Z) :
    a ≫ P.map c = d ≫ P.map (b ≫ c) := by rw [h, Category.assoc, Functor.map_comp]

private theorem pcs_unit_descent {C : Type*} [Category* C] {W X Y Z : C}
    {a : W ⟶ X} {b : X ⟶ Y} {u : W ⟶ Y} {t : Y ⟶ Z} {s : X ⟶ Z} {e : W ⟶ Z}
    (h : a ≫ b = u) (ht : b ≫ t = s) (ha : a ≫ s = e) : u ≫ t = e := by
  rw [← h, Category.assoc, ht, ha]

private theorem pcs_nat {C D : Type*} [Category* C] [Category* D] {P : C ⥤ C}
    (Q : C ⥤ D) (η₀ : 𝟭 C ⟶ P) {X Y : C} (f : X ⟶ Y) :
    Q.map (η₀.app X) ≫ Q.map (P.map f) = Q.map f ≫ Q.map (η₀.app Y) := by
  rw [← Q.map_comp, ← Q.map_comp]
  exact congrArg Q.map (η₀.naturality f).symm

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "C(" f ")" => DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)
local notation "U" => raise Â
local notation "V" => restrictAdicRaised G
local notation "R" => restrictBase J.prism p
local notation "L(" f ")" => Functor.obj R (KpB f N k p J)
local notation "M(" f ")" => markedCharts f N k p J
local notation "η" => completionUnit (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)
local notation "Ib" => Ideal.map (toCompletedBase J.prism p) (Ideal.span {(p.val : Â)} ⊔ J.prism.I)
local notation "ℭ" => Masullo.PartII.Chapter2.Chart f

private theorem pcs_dc_marked [Smooth f] (a : SimplexCategory) :
    TauCeti.IsDerivedComplete Ib ((KpAlgebra f N k p J).obj a) :=
  TauCeti.IsDerivedComplete.pi (fun s : Fin (a.len + 1) ⥤ ℭ × SimplexCategory =>
    test_ring_complete ((M(f)).test.obj (s.obj (Fin.last a.len))))

private theorem pcs_dc_restricted [Smooth f] : IsDerivedCompleteAt L(f) (p.val : Â) :=
  restricted_total_complete (toCompletedBase J.prism p)
    (Ideal.span {(p.val : Â)} ⊔ J.prism.I) (KpAlgebra f N k p J)
    (pcs_dc_marked f N k p J) (p.val : Â)
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))

local notation "Site(" f ")" => DerivedCategory.Plus.ι.obj (siteCohomology f N k)
local notation "Ext" => derivedBaseChange (algebraMap A Â)
local notation "Orig(" f ")" => Functor.obj U (Functor.obj Ext Site(f))
local notation "μ(" f ")" => CategoryTheory.Functor.map U (completionMap f N k)
local notation "ξ(" f ")" => μ(f) ≫ CategoryTheory.Functor.map U (NatTrans.app η C(f))
local notation "b₀" => algebraMap A Â (UncompletedSiteCompletion.generator N)
local notation "pull(" π "," f ")" => CategoryTheory.Functor.map U
  (CategoryTheory.Functor.map Ext (CategoryTheory.Functor.map DerivedCategory.Plus.ι (siteRestriction π f N k)))

private theorem pcs_b_generator : completedIdeal G = Ideal.span {b₀} := by
  rw [completedIdeal, (UncompletedSiteCompletion.generator_spec N).1, Ideal.map_span, Set.image_singleton]

private theorem pcs_dc_divisor [Smooth f] : IsDerivedCompleteAt L(f) b₀ :=
  restricted_total_complete (toCompletedBase J.prism p)
    (Ideal.span {(p.val : Â)} ⊔ J.prism.I) (KpAlgebra f N k p J)
    (pcs_dc_marked f N k p J) b₀ (Ideal.mem_sup_right (by
      rw [J.ideal_eq]
      exact Ideal.mem_map_of_mem _ (by
        rw [(UncompletedSiteCompletion.generator_spec N).1]
        exact Ideal.mem_span_singleton_self _)))

private theorem pcs_reflect [Smooth f] :
    IsDerivedCompleteAt ((U).obj C(f)) b₀ ∧
    ∀ E, IsDerivedCompleteAt E b₀ → Function.Bijective
      fun q : (U).obj C(f) ⟶ E => μ(f) ≫ q :=
  raised_completion_reflection (hI := completedIdeal_fg) (pcs_b_generator N) (completionMap f N k)
    (completedSiteCohomology_iso_completedSiteComplex f N k).exists.choose
    (completedSiteCohomology_iso_completedSiteComplex f N k).exists.choose_spec

private def pcs_scalar_unit : Site(f) ⟶ (restrictAdic G).obj (Functor.obj Ext Site(f)) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (algebraMap A Â)).adjunction.unit.app _

private theorem pcs_scalar_fac :
    DerivedCategory.Plus.ι.map (completionTheta f N k) =
      pcs_scalar_unit f N k ≫ (restrictAdic G).map (completionMap f N k) := by
  let ad := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (algebraMap A Â)).adjunction
  exact ((ad.homEquiv _ _).apply_symm_apply
    (DerivedCategory.Plus.ι.map (completionTheta f N k))).symm

private def pcs_to_factorial :
    (raise A).obj Site(f) ⟶ (V).obj Orig(f) :=
  (raise A).map (pcs_scalar_unit f N k) ≫
    (restrictRaise (algebraMap A Â)).hom.app (Functor.obj Ext Site(f))

private theorem pcs_to_factorial_fac :
    siteToKp f N k p = pcs_to_factorial f N k ≫ (V).map (ξ(f)) := by
  have h : DerivedCategory.Plus.ι.map (completionTheta f N k) ≫
      (restrictAdic G).map ((η).app C(f)) =
        pcs_scalar_unit f N k ≫ (restrictAdic G).map (completionMap f N k ≫ (η).app C(f)) := by
    exact pcs_map_follow (restrictAdic G) (pcs_scalar_fac f N k) _
  unfold siteToKp
  erw [h, ← CategoryTheory.Functor.map_comp (U)]
  exact pcs_base_square (raise A) (U) (restrictAdic G) (V)
    (restrictRaise (algebraMap A Â)) (pcs_scalar_unit f N k)
    (completionMap f N k ≫ (η).app C(f))

private def pcs_completed_unit :
    (DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).obj (ModuleCat.of Â Â) ⟶ C(f) :=
  (DerivedCategory.Plus.singleFunctorιIso (ModuleCat.{u} Â) 0).inv.app (ModuleCat.of Â Â) ≫
    DerivedCategory.Plus.ι.map ((qSingleIso (ModuleCat.of Â Â)).inv ≫ completedUnitClass f N k)

private theorem pcs_unit_fac :
    KpUnit f N k p = pcs_completed_unit f N k ≫ (η).app C(f) :=
  (Category.assoc _ _ _).symm

private theorem pcs_prime_natural [Smooth f] :
    (U).map ((η).app C(f)) ≫ (U).map (KpRestriction π f N k p) =
      (U).map (completedRestriction π f N k) ≫ (U).map ((η).app C(π ≫ f)) := by
  exact pcs_nat (U) (η) (completedRestriction π f N k)

private theorem pcs_both_natural [Smooth f] :
    (ξ(f)) ≫ (U).map (KpRestriction π f N k p) = pull(π,f) ≫ (ξ(π ≫ f)) := by
  have hμ : μ(f) ≫ (U).map (completedRestriction π f N k) = pull(π,f) ≫ μ(π ≫ f) := by
    rw [← Functor.map_comp, ← Functor.map_comp, completedRestriction_comm]
  exact pcs_trans_square hμ (pcs_prime_natural π f N k p)

private theorem pcs_joint_universal [Smooth f] :
    Function.Bijective (fun q : (U).obj (Kp f N k p) ⟶ L(π ≫ f) => (ξ(f)) ≫ q) := by
  exact pcs_bijective_comp ((pcs_reflect f N k).2 _ (pcs_dc_divisor (π ≫ f) N k p J))
    (raised_prime_bijective C(f) (p.val : Â) _ (pcs_dc_restricted (π ≫ f) N k p J))

local notation "F(" i ")" => (AllOrders.adams N
  (Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)

private def pcs_finite_square [Smooth f] (t : Orig(f) ⟶ L(f))
    (i : ℭ × SimplexCategory) (m : ℕ)
    (q : (ModuleCat.uliftFunctor.{u+1,u} A).obj ((levelModules f N k).obj (i, OrderDual.toDual (chartOrder p m))) ⟶
      (ModuleCat.uliftFunctor.{u+1,u} A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m))) : Prop :=
  let R₀ := ModuleCat.restrictScalars.{u+1} (toCompletedBase J.prism p)
  let V₀ := ModuleCat.restrictScalars.{u+1} (algebraMap A Â)
  let W := ModuleCat.uliftFunctor.{u+1,u} A
  let Z := (structureModules (J.structureMap f) J.normalization p).obj ((M(f)).test.obj i)
  let a := chartReduction f N k p J (M(f)) i m
  pcs_to_factorial f N k ≫ (V).map
      (t ≫ (R).map (chartValue f N k p J i) ≫
        (R₀.mapDerivedCategorySingleFunctor 0).hom.app Z) ≫
      (V₀.mapDerivedCategorySingleFunctor 0).hom.app (R₀.obj Z) ≫
      (DerivedCategory.singleFunctor _ 0).map a.d =
    (raise A).map (levelProjection f N k (i, OrderDual.toDual (chartOrder p m))) ≫
      (W.mapDerivedCategorySingleFunctor 0).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map q

private def pcs_vertex_compat [Smooth f] (t : Orig(f) ⟶ L(f)) (C : ℭ) (m : ℕ) : Prop :=
    let i := (C, SimplexCategory.mk 0)
    let T := Classical.choice (factorialChartMap_nonempty f N k p J (M(f)) i)
    let r := chartOrder p m
    ∃ q : (ModuleCat.uliftFunctor.{u+1,u} A).obj ((levelModules f N k).obj (i, OrderDual.toDual r)) ⟶
        (ModuleCat.uliftFunctor.{u+1,u} A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m)),
      (∀ x : T.S.limit, q.hom (ULift.up (Ideal.Quotient.factor (T.level r).le (x.val r.natPred))) =
        ULift.up (AdicCompletion.evalₐ H(i) m (T.t x))) ∧
      pcs_finite_square f N k p J t i m q

/-- A chart map on the original factorial cohomology after scalar
extension. Its cone is tested only on the closed fibre. The unit
comes from the same class before both completions. The comparison of
projections only tests the zeroth simplex of a presentation. -/
private structure PcsFactorialMap [Smooth f] where
  t : Orig(f) ⟶ L(f)
  fibre : ClosedFibreIso b₀ (p.val : Â) t
  unit : ∃ a : (U).obj ((DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).obj
      (ModuleCat.of Â Â)) ⟶ Orig(f),
    a ≫ μ(f) = (U).map (pcs_completed_unit f N k) ∧
    a ≫ t = degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
      (R).map (totalUnit (KpAlgebra f N k p J))
  compat (C : ℭ) (m : ℕ) : pcs_vertex_compat f N k p J t C m

private theorem pcs_chart_natural [Smooth f] {i j : ℭ × SimplexCategory} (g : i ⟶ j) :
    let Z := (M(f)).test ⋙ structureModules (J.structureMap f) J.normalization p
    chartValue f N k p J i ≫ (DerivedCategory.singleFunctor _ 0).map (Z.map g) =
      chartValue f N k p J j :=
  replacement_vertex ((M(f)).test ⋙ PrismTest.rings (J.structureMap f) J.normalization p) g

private theorem pcs_pre_vertex {C : Type*} [Category* C] {W X Y Z : C}
    (u : W ⟶ X) {a : X ⟶ Y} {b : X ⟶ Z} {r : Y ⟶ Z} (h : a ≫ r = b) :
    (u ≫ a) ≫ r = u ≫ b := by rw [Category.assoc, h]

private theorem pcs_level_natural [Smooth f] {i j : Index f} (g : i ⟶ j) :
    levelProjection f N k i ≫ (DerivedCategory.singleFunctor _ 0).map ((levelModules f N k).map g) =
      levelProjection f N k j := by
  let K := inDegreeZero (levelModules f N k)
  exact pcs_pre_vertex (DerivedCategory.Plus.ι.map ((sections_over_charts f N k).choose_spec.choose.hom ≫
    (derivedByModel lim K).hom))
    (modelVertex_map (levelModules f N k) (toInjectiveModel K).hom
      (exists_injectiveModel K).choose_spec.choose_spec g)

-- Pull the two coefficient maps back to a vertex. The simplex operator
-- gives an edge in the replacement and an arrow of the factorial diagram.
private theorem pcs_compat_vertex [Smooth f] (b : PcsFactorialMap f N k p J)
    (i : ℭ × SimplexCategory) (m : ℕ) :
    pcs_finite_square f N k p J b.t i m (chartReduction f N k p J (M(f)) i m).q := by
  let R₀ := ModuleCat.restrictScalars.{u+1} (toCompletedBase J.prism p)
  let V₀ := ModuleCat.restrictScalars.{u+1} (algebraMap A Â)
  let W := ModuleCat.uliftFunctor.{u+1,u} A
  let r := chartOrder p m
  let j := (i.1, SimplexCategory.mk 0)
  let g : j ⟶ i := (𝟙 i.1, SimplexCategory.Hom.mk (OrderHom.const _ 0))
  let g' : (j, OrderDual.toDual r) ⟶ (i, OrderDual.toDual r) := (g, 𝟙 _)
  let z := (M(f)).test ⋙ structureModules (J.structureMap f) J.normalization p
  let u := (levelModules f N k).map g'
  let a := chartReduction f N k p J (M(f)) j m
  let a' := chartReduction f N k p J (M(f)) i m
  obtain ⟨v, hd, hq⟩ := marked_reduction_naturality f N k p J (M(f)) g m r
    a.bound a'.bound a.d a'.d a.q a'.q a.hd a'.hd a.hq a'.hq
  have hv := pcs_pre_vertex b.t (transport_projection (R₀.mapDerivedCategorySingleFunctor 0).hom
    (z.map g) (pcs_chart_natural f N k p J g))
  have hl := transport_projection (W.mapDerivedCategorySingleFunctor 0).hom u
    (pcs_level_natural f N k g')
  refine Eq.trans (compare_projections (V₀.mapDerivedCategorySingleFunctor 0).hom
    (R₀.map (z.map g)) hv (pcs_to_factorial f N k) a'.d a'.q (W.map u) hl v hd hq ?_)
    (Category.assoc _ _ _)
  obtain ⟨q, hq₀, he⟩ := b.compat i.1 m
  have h := factorialChartMap_unique f N k p J (M(f)) j m
    (Classical.choice (factorialChartMap_nonempty f N k p J (M(f)) j)) q hq₀
  subst q
  exact he.trans (Category.assoc _ _ _).symm

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. The map out of the
original factorial cohomology to the marked cochains commutes with
étale restriction and is an equivalence modulo I and p. -/
private theorem pcs_chart_comparison :
    ∃ b : ∀ {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth g],
      PcsFactorialMap g N k p J,
    ∀ {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π]
      (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      let ρ := (marked_restriction_iso π f N k p J (M(f)) (M(π ≫ f))).choose
      let r := (marked_pullback π f N k p J (M(f)) (M(π ≫ f)) ρ).choose
      (b f).t ≫ (R).map ((total B).map r) = pull(π,f) ≫ (b (π ≫ f)).t := by
  sorry

private theorem pcs_precomp {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {W X Y : C} {Z : D} {u : W ⟶ Y} {w : W ⟶ X} {t : X ⟶ Y} (h : u = w ≫ t)
    {e : P.obj Y ⟶ Z} {m : P.obj X ⟶ Z} (he : P.map t ≫ e = m) :
    P.map u ≫ e = P.map w ≫ m := by rw [h, P.map_comp, Category.assoc, he]

private theorem pcs_compat {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {W X Y Z : C} {A B₀ : D} {u : A ⟶ P.obj X} {w : A ⟶ P.obj W}
    {t : W ⟶ X} (h : u = w ≫ P.map t) {e : X ⟶ Y} {m : W ⟶ Y}
    (he : t ≫ e = m) {g : Y ⟶ Z} {q : P.obj Z ⟶ B₀} :
    u ≫ P.map (e ≫ g) ≫ q = w ≫ P.map (m ≫ g) ≫ q := by
  rw [h, Category.assoc, ← Category.assoc (P.map t), ← P.map_comp, ← Category.assoc t, he]

private theorem pcs_at_scheme [Smooth f] (b : PcsFactorialMap f N k p J) :
    ∃ e : SiteRealization f N k p J, (ξ(f)) ≫ e.iso.hom = b.t := by
  obtain ⟨hy, hu⟩ := pcs_reflect f N k
  obtain ⟨t, ht, hp⟩ := extend_closed_fibre b.fibre μ(f) hu hy (pcs_dc_divisor f N k p J)
  obtain ⟨e, he⟩ := prime_iso_of_cone C(f) (p.val : Â) t (pcs_dc_restricted f N k p J) hp
  have he' : (ξ(f)) ≫ e.hom = b.t :=
    (Category.assoc _ _ _).trans ((congrArg (μ(f) ≫ ·) he).trans ht)
  obtain ⟨a, ha, ha'⟩ := b.unit
  refine ⟨⟨e, (pcs_precomp (U) (pcs_unit_fac f N k p) he).trans ?_, ?_⟩, he'⟩
  · exact pcs_unit_descent ha ht ha'
  intro i m
  let a := chartReduction f N k p J (M(f)) i m
  refine ⟨chartOrder p m, a.bound, a.d, a.q, a.hd, a.hq, ?_⟩
  exact (pcs_compat (V) (pcs_to_factorial_fac f N k p) he').trans
    (pcs_compat_vertex f N k p J b i m)

private theorem pcs_naturality {C : Type*} [Category* C] {X X' Y Y' Z Z' : C}
    {u : X ⟶ Y} {v : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    {e : Y ⟶ Z} {e' : Y' ⟶ Z'} {a : X ⟶ Z} {b : X' ⟶ Z'}
    (h₀ : Function.Bijective fun t : Y ⟶ Z' => u ≫ t)
    (h₁ : u ≫ g = f ≫ v) (h₂ : u ≫ e = a) (h₃ : v ≫ e' = b) (h₄ : a ≫ h = f ≫ b) :
    e ≫ h = g ≫ e' := by
  apply h₀.injective
  change u ≫ e ≫ h = u ≫ g ≫ e'
  rw [← Category.assoc, h₂, h₄, ← Category.assoc, h₁, Category.assoc, h₃]

end

section Natural

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "M(" g ")" => markedCharts g N k p J

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Realizing the site on
marked charts commutes with restriction. The vertical map on cochains
pulls back strings of charts and uses the identification of the same
marked envelope viewed over X and over Y. -/
structure SiteRealizations where
  atScheme {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth g] :
    SiteRealization g N k p J
  restrict {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π]
      (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] :
    let v := (restrictChart π f).prod (𝟭 SimplexCategory)
    ∃ (ρ : v ⋙ (M(f)).test ≅ (M(π ≫ f)).test ⋙ includeTests π f N p J)
      (r : KpAlgebra f N k p J ⟶ KpAlgebra (π ≫ f) N k p J),
      (∀ i x, (PrismTest.Hom.ring (ρ.hom.app i)).hom ((M(f)).poly (v.obj i) x) =
        (M(π ≫ f)).poly i x) ∧
      (∀ a (x : (KpAlgebra f N k p J).obj a)
        (s : Fin (a.len+1) ⥤ Masullo.PartII.Chapter2.Chart (π ≫ f) × SimplexCategory),
        (r.app a).hom x s =
          (PrismTest.Hom.ring (ρ.hom.app (s.obj (Fin.last a.len)))).hom (x (s ⋙ v))) ∧
      (atScheme f).iso.hom ≫ (restrictBase J.prism p).map ((total B).map r) =
        (raise Â).map (KpRestriction π f N k p) ≫ (atScheme (π ≫ f)).iso.hom

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The identification with
the completed site can be made simultaneously on all smooth schemes,
using the same chart projection at every factorial order. -/
theorem siteRealizations_nonempty : Nonempty (SiteRealizations N k p J) := by
  obtain ⟨b, hb⟩ := pcs_chart_comparison N k p J
  let e {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth g] :=
    (pcs_at_scheme g N k p J (b g)).choose
  refine ⟨⟨e, ?_⟩⟩
  intro X Y π _ f _ v
  have hρ := marked_restriction_iso π f N k p J (M(f)) (M(π ≫ f))
  have hr := marked_pullback π f N k p J (M(f)) (M(π ≫ f)) hρ.choose
  refine ⟨hρ.choose, hr.choose, hρ.choose_spec, hr.choose_spec, ?_⟩
  exact pcs_naturality
    (pcs_joint_universal π f N k p J)
    (pcs_both_natural π f N k p)
    (pcs_at_scheme f N k p J (b f)).choose_spec
    (pcs_at_scheme (π ≫ f) N k p J (b (π ≫ f))).choose_spec (hb π f)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The underlying complex
of the B-algebra is Kₚ of the uncompleted site. -/
@[expose] def KpUnderlying [Smooth f] :
    (raise Â).obj (Kp f N k p) ≅ (restrictBase J.prism p).obj (KpB f N k p J) :=
  ((Classical.choice (siteRealizations_nonempty N k p J)).atScheme f).iso

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The B-algebra unit
restricts to the given unit class of the completed structure sheaf. -/
theorem KpUnderlying_unit [Smooth f] :
    (raise Â).map (KpUnit f N k p) ≫ (KpUnderlying f N k p J).hom =
      degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
        (restrictBase J.prism p).map (totalUnit (KpAlgebra f N k p J)) :=
  ((Classical.choice (siteRealizations_nonempty N k p J)).atScheme f).unit

local notation "P(" g ")" => Functor.obj (prismaticSections (JointCompletion.structureMap J g)
  J.normalization p)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The named comparison
(II.3.7.1.6) over B evaluates prismatic cochains on all the marked
diagonals of (II.3.7.1.7). -/
@[expose] def alphaB [Smooth f] :
    P(f) (wholeSpace X) ⟶ KpB f N k p J :=
  (testTotal_exists f N p J).choose.hom ≫ (total B).map (alphaAlgebra f N k p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Equation (II.3.7.1.6)
with target the original Kₚ after forgetting scalars and lifting universes. -/
@[expose] def alpha [Smooth f] :
    (restrictBase J.prism p).obj (P(f) (wholeSpace X)) ⟶ (raise Â).obj (Kp f N k p) :=
  (restrictBase J.prism p).map (alphaB f N k p J) ≫ (KpUnderlying f N k p J).inv

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Restriction of prismatic
sections by precomposition of cochains with the inclusion of tests over Y. -/
@[expose] def prismaticRestriction :
    P(f) (wholeSpace X) ⟶ P(π ≫ f) (wholeSpace Y) :=
  (testTotal_exists f N p J).choose.hom ≫
    (total B).map (restrictTests π f N p J) ≫ (testTotal_exists (π ≫ f) N p J).choose.inv

end Natural


section TotalMaps

open AlgebraicTopology
open scoped Simplicial

variable {R : Type u} [CommRing R] {C D : CosimplicialObject (CommAlgCat.{u+1} R)}
local notation "U" => (forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R))

/-- Morphisms of cosimplicial algebras preserve the derived unit. -/
theorem totalUnit_map (g : C ⟶ D) :
    totalUnit C ≫ (total R).map g = totalUnit D := by
  let f := AlternatingCofaceMapComplex.map (Functor.whiskerRight g U)
  change _ ≫ DerivedCategory.Q.map (HomologicalComplex.extendMap f
    ComplexShape.embeddingUpNat) = _
  unfold totalUnit degreeZeroClass
  rw [← Functor.map_comp, Category.assoc, ← HomologicalComplex.extendMap_comp]
  congr 3
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => (g.app ⦋0⦌).hom.commutes x.down

/-- Evaluation of a map of cosimplicial algebras at degree zero. -/
theorem total_map_projection (g : C ⟶ D) {M : ModuleCat.{u+1} R}
    (m : (D ⋙ U).obj ⦋0⦌ ⟶ M) :
    (total R).map g ≫ totalProjection D m = totalProjection C ((U).map (g.app ⦋0⦌) ≫ m) := by
  let f := AlternatingCofaceMapComplex.map (Functor.whiskerRight g U)
  change DerivedCategory.Q.map (HomologicalComplex.extendMap f
    ComplexShape.embeddingUpNat) ≫ _ = _
  unfold totalProjection degreeZeroProjection
  rw [← Functor.map_comp, ← Category.assoc, ← HomologicalComplex.extendMap_comp]
  congr 3
  apply (CochainComplex.toSingle₀Equiv _ _).injective
  rfl

end TotalMaps

section
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  [Smooth f]

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "M" => markedCharts f N k p J
local notation "T" => PrismTest (JointCompletion.structureMap J f) J.normalization p
local notation "D" => PrismTest.rings (JointCompletion.structureMap J f) J.normalization p
local notation "Ib" => Ideal.map (toCompletedBase J.prism p) (Ideal.span {(p.val : Â)} ⊔ J.prism.I)
local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "P(" i ")" => MvPolynomial
  (Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))) A
local notation "c" => RingHom.comp (toCompletedBase J.prism p) (algebraMap A Â)
local notation "t₁" => CategoryTheory.Functor.map (testCochains B)
  (alphaAlgebra f N AllOrders.Choice.primePower p J)

omit [Smooth f] in
private theorem pcs_dc_source (a : SimplexCategory) :
    TauCeti.IsDerivedComplete Ib ((replacement D).obj a) :=
  TauCeti.IsDerivedComplete.pi (fun s : Fin (a.len + 1) ⥤ T =>
    test_ring_complete (s.obj (Fin.last a.len)))

private theorem pcs_regular_marked (x : A) (hx : IsLeftRegular x) (i : ℭ × SimplexCategory) :
    IsSMulRegular (((M).test.obj i).ring) ((c) x) := by
  let e := (M).ring i
  have he : e.symm (algebraMap B ((M).test.obj i).ring ((c) x)) = _ :=
    (congrArg e.symm (((M).base i x).symm.trans
      ((M).poly_eq i (algebraMap A P(i) x)))).trans (e.symm_apply_apply _)
  intro y z h
  change (c) x • y = (c) x • z at h
  rw [Algebra.smul_def, Algebra.smul_def] at h
  have h' := congrArg e.symm h
  rw [map_mul, map_mul, he] at h'
  exact e.symm.injective (jointAdams_regular_base f N k p i x hx h')

private theorem pcs_regular_cochains (x : A) (hx : IsLeftRegular x) (a : SimplexCategory) :
    IsSMulRegular ((KpAlgebra f N k p J).obj a) ((c) x) := by
  intro y z h
  change (c) x • y = (c) x • z at h
  exact funext fun s => pcs_regular_marked f N k p J x hx (s.obj (Fin.last a.len)) (congrFun h s)

private theorem pcs_pair_marked (x : A) (hx : IsLeftRegular x)
    (hI : G.I = Ideal.span {x}) (i : ℭ × SimplexCategory)
    (y z : ((M).test.obj i).ring) (h : (p.val : B) • y = (c) x • z) :
    ∃ w, y = (c) x • w := by
  let e := (M).ring i
  have he : e.symm (algebraMap B ((M).test.obj i).ring ((c) x)) = _ :=
    (congrArg e.symm (((M).base i x).symm.trans
      ((M).poly_eq i (algebraMap A P(i) x)))).trans (e.symm_apply_apply _)
  rw [Algebra.smul_def, Algebra.smul_def] at h
  have h' := congrArg e.symm h
  rw [map_mul, map_mul, map_natCast, map_natCast, he] at h'
  obtain ⟨w, hw⟩ := jointAdams_pair f N k p i x hx hI (e.symm y) (e.symm z) h'
  refine ⟨e w, e.symm.injective ?_⟩
  rw [Algebra.smul_def, map_mul, he, e.symm_apply_apply]
  exact hw

private theorem pcs_pair_cochains (x : A) (hx : IsLeftRegular x)
    (hI : G.I = Ideal.span {x}) (a : SimplexCategory)
    (y z : (KpAlgebra f N k p J).obj a) (h : (p.val : B) • y = (c) x • z) :
    ∃ w, y = (c) x • w := by
  choose w hw using fun s : Fin (a.len + 1) ⥤ ℭ × SimplexCategory =>
    pcs_pair_marked f N k p J x hx hI (s.obj (Fin.last a.len)) (y s) (z s) (congrFun h s)
  exact ⟨w, funext hw⟩

include N in
private theorem pcs_regular_prime : IsLeftRegular (p.val : A) := by
  have := N.torsionFree
  rw [isLeftRegular_iff_right_eq_zero_of_mul]
  intro y hy
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (Int.natCast_ne_zero.mpr p.property.ne_zero)).mp
    (by simpa only [zsmul_eq_mul, Int.cast_natCast] using hy)

/-- Paper: Complete Theorem II.3.7.1.2, pp. 203–204. Evaluation from
the derived closed fibre of the full test cochains to the ordinary
closed fibre of the prime-power marked cochains. Reduce by a regular
generator of I when present, then by p. -/
private theorem pcs_fibre_evaluation :
    (G.I = ⊥ → QuasiIso (quotientEvaluation (p.val : B) t₁)) ∧
    ∀ x : A, IsLeftRegular x → G.I = Ideal.span {x} →
      QuasiIso (quotientEvaluation (p.val : B) (quotientEvaluation ((c) x) t₁)) := by
  sorry

private theorem pcs_evaluation : QuasiIso t₁ := by
  have hp : (p.val : B) ∈ Ib := by
    rw [← map_natCast (toCompletedBase J.prism p)]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  rcases N.principal with hI | ⟨x, hx, hI⟩
  · have hreg := pcs_regular_cochains f N .primePower p J _ (pcs_regular_prime N p)
    rw [map_natCast] at hreg
    exact lift_quotient_evaluation _ (pcs_dc_source f N p J) (pcs_dc_marked f N .primePower p J)
      hp hreg ((pcs_fibre_evaluation f N p J).1 hI)
  · have h : (c) x ∈ Ib := by
      apply Ideal.mem_map_of_mem
      apply Ideal.mem_sup_right
      rw [J.ideal_eq]
      exact Ideal.mem_map_of_mem _ (hI.symm ▸ Ideal.mem_span_singleton_self x)
    exact lift_closed_evaluation _ (pcs_dc_source f N p J) (pcs_dc_marked f N .primePower p J)
      h hp (pcs_regular_cochains f N .primePower p J x hx) (pcs_pair_cochains f N .primePower p J x hx hI)
      ((pcs_fibre_evaluation f N p J).2 x hx hI)

end

section Comparison

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "M" => markedCharts f N k p J
local notation "D" => PrismTest.rings (JointCompletion.structureMap J f) J.normalization p
local notation "E" => testTotal_exists f N p J

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Evaluation on the full
diagram of marked envelopes is a quasi-isomorphism. -/
theorem alphaAlgebra_isIso [Smooth f] :
    IsIso ((total B).map (alphaAlgebra f N k p J)) := by
  let M₀ := markedCharts f N .primePower p J
  obtain ⟨ρ⟩ := marked_choices_iso f N .primePower p J M₀ k M
  obtain ⟨e, he⟩ := replacement_change (Functor.isoWhiskerRight ρ D)
  let e' : KpAlgebra f N .primePower p J ≅ KpAlgebra f N k p J := e
  have h : (total B).map (alphaAlgebra f N .primePower p J ≫ e'.hom) =
      (total B).map (alphaAlgebra f N k p J) :=
    evaluateStrings_iso D M₀.test (M).test ρ _ fun a x s =>
      he a (((alphaAlgebra f N .primePower p J).app a).hom x) s
  have : IsIso ((total B).map (alphaAlgebra f N .primePower p J)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{u+1} B)
      ((testCochains B).map (alphaAlgebra f N .primePower p J))).mpr (pcs_evaluation f N p J)
  rw [← h, Functor.map_comp]
  infer_instance

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Clause c2. The comparison
is an equivalence over B represented by a map of cosimplicial commutative
B-algebras. It induces α on the original Kₚ and carries the unit to KpUnit. -/
theorem alpha_multiplicative [Smooth f] :
    IsIso (alphaB f N k p J) ∧ IsIso (alpha f N k p J) ∧
    prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X) ≫ alphaB f N k p J =
      totalUnit (KpAlgebra f N k p J) ∧
    (∀ a (x y : (replacement D).obj a),
      ((alphaAlgebra f N k p J).app a).hom (x * y) =
        ((alphaAlgebra f N k p J).app a).hom x * ((alphaAlgebra f N k p J).app a).hom y) ∧
    alpha f N k p J ≫ (KpUnderlying f N k p J).hom =
      (restrictBase J.prism p).map ((E).choose.hom ≫ (total B).map (alphaAlgebra f N k p J)) ∧
    degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
        (restrictBase J.prism p).map
          (prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X)) ≫
          alpha f N k p J = (raise Â).map (KpUnit f N k p) := by
  have : IsIso (alphaB f N k p J) :=
    IsIso.comp_isIso' (E).choose.isIso_hom (alphaAlgebra_isIso f N k p J)
  have hu : prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X) ≫
      alphaB f N k p J = totalUnit (KpAlgebra f N k p J) := by
    unfold alphaB
    erw [← Category.assoc, (E).choose_spec.1]
    exact totalUnit_map (alphaAlgebra f N k p J)
  refine ⟨inferInstance, ?_, hu, fun _ _ _ => map_mul _ _ _, ?_, ?_⟩
  · unfold alpha
    infer_instance
  · simp only [alpha, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · apply (cancel_mono (KpUnderlying f N k p J).hom).mp
    rw [KpUnderlying_unit]
    simp only [alpha, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    erw [← Functor.map_comp, hu]
    rfl

local notation "𝒞" => Masullo.PartII.Chapter2.Chart f × SimplexCategory
local notation "P(" i ")" => MvPolynomial
  (Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))) A

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Clause c4. In every degree
α is evaluated simultaneously on all affine étale charts and all finite
generating sets. For any two changes to a common presentation the marked
values of any two polynomial lifts of the same section agree modulo J.
No I-crystalline hypothesis enters. -/
theorem alpha_charts [Smooth f] :
    alpha f N k p J ≫ (KpUnderlying f N k p J).hom =
      (restrictBase J.prism p).map ((E).choose.hom ≫ (total B).map (alphaAlgebra f N k p J)) ∧
    (∀ i : 𝒞,
      let S := (M).test.obj i
      alphaB f N k p J ≫ chartValue f N k p J i =
        (prismaticSections (J.structureMap f) J.normalization p).map
          (Quiver.Hom.op (MorphismProperty.Over.homMk S.space.hom
            (Category.comp_id _) : S.space ⟶ (wholeSpace X).unop)) ≫
          prismaticProjection (J.structureMap f) J.normalization p S) ∧
    (∀ a (x : (replacement D).obj a) (s : Fin (a.len + 1) ⥤ 𝒞),
      ((alphaAlgebra f N k p J).app a).hom x s = x (s ⋙ (M).test)) ∧
    ∀ (i j t : 𝒞) (g : i ⟶ t) (h : j ⟶ t) (x : P(i)) (y : P(j)),
      g.1.base.left.unop (i.1.evaluation i.2.len x) =
        h.1.base.left.unop (j.1.evaluation j.2.len y) →
      Ideal.Quotient.mk (cartierIdeal J.prism p ((M).test.obj t).ring)
        ((PrismTest.Hom.ring ((M).test.map g)).hom
          ((M).poly i (AllOrders.polyPsi G _ p.val p.property.ne_zero x))) =
      Ideal.Quotient.mk (cartierIdeal J.prism p ((M).test.obj t).ring)
        ((PrismTest.Hom.ring ((M).test.map h)).hom
          ((M).poly j (AllOrders.polyPsi G _ p.val p.property.ne_zero y))) := by
  refine ⟨?_, ?_, fun _ _ _ => rfl, ?_⟩
  · simp only [alpha, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · intro i
    refine Eq.trans ?_ ((E).choose_spec.2 ((M).test.obj i))
    unfold alphaB chartValue
    erw [Category.assoc, total_map_projection]
    unfold testProjection
    apply congrArg ((E).choose.hom ≫ ·)
    apply congrArg (totalProjection _)
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    have hi : (Functor.const (Fin 1)).obj i ⋙ (M).test =
        (Functor.const (Fin 1)).obj ((M).test.obj i) := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro a b g
      simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (M).test.map_id i
    have hh : ∀ s t : Fin 1 ⥤ PrismTest (J.structureMap f) J.normalization p,
        s = t → HEq (x s) (x t) := by
      rintro s _ rfl
      rfl
    exact congrArg ULift.up (eq_of_heq (hh _ _ hi))
  · intro i j t g h x y hxy
    rw [(M).substitution, (M).substitution, AllOrders.rename_polyPsi,
      AllOrders.rename_polyPsi, ← (M).residue, ← (M).residue,
      Masullo.PartII.Chapter2.Chart.evaluation_substitute,
      Masullo.PartII.Chapter2.Chart.evaluation_substitute, hxy]

end Comparison

section RestrictComparison

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Clause c3. The comparison
commutes with restriction to every étale X-scheme, on the actual Kₚ. -/
theorem alpha_restrict [Smooth f] :
    alpha f N k p J ≫ (raise Â).map (KpRestriction π f N k p) =
      (restrictBase J.prism p).map (prismaticRestriction π f N p J) ≫
        alpha (π ≫ f) N k p J := by
  obtain ⟨ρ, r, _, hr, comm⟩ :=
    (Classical.choice (siteRealizations_nonempty N k p J)).restrict π f
  change (KpUnderlying f N k p J).hom ≫ (restrictBase J.prism p).map ((total B).map r) =
    (raise Â).map (KpRestriction π f N k p) ≫ (KpUnderlying (π ≫ f) N k p J).hom at comm
  have h : (total B).map (alphaAlgebra f N k p J ≫ r) =
      (total B).map (restrictTests π f N p J ≫ alphaAlgebra (π ≫ f) N k p J) := by
    refine evaluateStrings_iso (PrismTest.rings (J.structureMap f) J.normalization p)
      _ _ ρ (alphaAlgebra f N k p J ≫ r) ?_
    exact fun a x s => hr a (((alphaAlgebra f N k p J).app a).hom x) s
  rw [Functor.map_comp, Functor.map_comp] at h
  apply (cancel_mono (KpUnderlying (π ≫ f) N k p J).hom).mp
  simp only [alpha, Category.assoc, ← comm, Iso.inv_hom_id, Category.comp_id]
  erw [Iso.inv_hom_id_assoc (KpUnderlying f N k p J), ← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (restrictBase J.prism p).map
  unfold alphaB prismaticRestriction
  erw [Category.assoc, h, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc (testTotal_exists (π ≫ f) N p J).choose]
  rfl

end RestrictComparison

section Semilinear

open AlgebraicTopology
open scoped Simplicial

variable {R : Type u} [CommRing R]
local notation "U" => (forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R))

private theorem kp346_semilinear {C D : CosimplicialObject (CommAlgCat.{u+1} R)}
    (g : C ⟶ D) (σ : R →+* R)
    (φ : C ⋙ U ⟶ (C ⋙ U) ⋙ ModuleCat.restrictScalars σ)
    (ψ : D ⋙ U ⟶ (D ⋙ U) ⋙ ModuleCat.restrictScalars σ)
    (h : ∀ a, (U).map (g.app a) ≫ ψ.app a =
      φ.app a ≫ (ModuleCat.restrictScalars σ).map ((U).map (g.app a))) :
    (total R).map g ≫ totalSemilinear D σ ψ =
      totalSemilinear C σ φ ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map ((total R).map g) := by
  let V := ModuleCat.restrictScalars.{u+1} σ
  let f := AlternatingCofaceMapComplex.map (Functor.whiskerRight g U)
  let t := HomologicalComplex.extendMap f ComplexShape.embeddingUpNat
  have hn := V.mapDerivedCategoryFactors.inv.naturality t
  simp only [Functor.comp_map] at hn
  change DerivedCategory.Q.map t ≫ _ = _ ≫ V.mapDerivedCategory.map (DerivedCategory.Q.map t)
  unfold totalSemilinear
  dsimp only
  erw [Category.assoc, ← hn, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  apply congrArg (· ≫ _)
  apply congrArg DerivedCategory.Q.map
  let e := ComplexShape.embeddingUpNat
  apply (cancel_mono (HomologicalComplex.mapHomologicalComplexExtendIso V _ e).inv).mp
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc,
    HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality,
    Category.assoc, Iso.hom_inv_id_assoc, ← HomologicalComplex.extendMap_comp,
    ← HomologicalComplex.extendMap_comp]
  apply congrArg (HomologicalComplex.extendMap · _)
  ext n : 1
  exact h ⦋n⦌

end Semilinear

section ComparisonFrobenius

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "B" => CompletedBase J.prism p
local notation "D" => PrismTest.rings (JointCompletion.structureMap J f) J.normalization p
local notation "σ" => completedFrobenius p J.normalization
local notation "E" => testTotal_exists f N p J

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Frobenius on prismatic
sections before crystalline base change, via the δ-rings of the tests. -/
@[expose] def prismaticFrobenius :
    let K := (prismaticSections (J.structureMap f) J.normalization p).obj (wholeSpace X)
    K ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj K :=
  (E).choose.hom ≫ totalSemilinear (replacement D) σ
    (frobeniusCochains (𝟭 (PrismTest (J.structureMap f) J.normalization p))) ≫
      (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (E).choose.inv

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Before base change to S,
evaluation intertwines the Frobenius on the test prisms and that on the
completed Adams envelopes, with the coefficient twist on the target. -/
theorem alphaB_frobenius [Smooth f] :
    alphaB f N k p J ≫ KpBFrobenius f N k p J =
      prismaticFrobenius f N p J ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (alphaB f N k p J) := by
  have h := kp346_semilinear (alphaAlgebra f N k p J) σ
    (frobeniusCochains (𝟭 (PrismTest (J.structureMap f) J.normalization p)))
    (frobeniusCochains (markedCharts f N k p J).test) (fun _ => rfl)
  unfold alphaB KpBFrobenius prismaticFrobenius
  erw [Category.assoc, h]
  simp only [Category.assoc]
  erw [← Functor.map_comp, Iso.inv_hom_id_assoc (E).choose]
  rfl

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Frobenius on the original
Kₚ after the same universe lift as in α. Restriction of scalars changes
the twist from the completed Frobenius to ψᵖ on Â. -/
@[expose] def KpFrobenius [Smooth f] :
    (raise (AdicCompletion G.I A)).obj (Kp f N k p) ⟶
      (ModuleCat.restrictScalars.{u+1} (J.prism.phi p)).mapDerivedCategory.obj
        ((raise (AdicCompletion G.I A)).obj (Kp f N k p)) :=
  let b := toCompletedBase J.prism p
  have h : (completedFrobenius p J.normalization).comp b = b.comp (J.prism.phi p) := by
    ext1 a
    have : Fact p.val.Prime := ⟨p.property⟩
    let F := completedBaseEquiv J.prism p
    let := J.prism.completedDeltaRing p (J.normalization.bounded p)
    apply F.injective
    change F (F.symm (DeltaRing.frobenius p.val _ (F (algebraMap _ _ a)))) =
      F (algebraMap _ _ (J.prism.phi p a))
    rw [F.apply_symm_apply, F.commutes, F.commutes, DeltaRing.frobenius_apply,
      J.prism.completedDeltaRing_apply p (J.normalization.bounded p) a]
    simp only [GlobalPrism.phi, J.prism.special.coe_adamsRingHom,
      adams_eq_pow_add_delta J.prism.lambda J.prism.special p a,
      map_add, map_pow, map_mul, map_natCast]
  let t := (ModuleCat.restrictScalarsComp.{u+1} b (completedFrobenius p J.normalization)).symm ≪≫
    ModuleCat.restrictScalarsComp' (J.prism.phi p) b _ h
  (KpUnderlying f N k p J).hom ≫ (restrictBase J.prism p).map (KpBFrobenius f N k p J) ≫
    (Functor.mapDerivedCategorySquareIso t).hom.app (KpB f N k p J) ≫
    (ModuleCat.restrictScalars.{u+1} (J.prism.phi p)).mapDerivedCategory.map
      (KpUnderlying f N k p J).inv

-- TODO(later): §II.3.8.2 requires the two global comparison maps over S
-- and the Frobenius on the structure crystal to state the specialized square.

end ComparisonFrobenius

section Witness

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Joint witness on Spec ℤ
and its proper open Spec ℤ[1/2], for either system of fractions. The
coefficient completion at 3 and the original factorial level are nonzero. -/
theorem comparison_witness (k : AllOrders.Choice) :
    let p : Nat.Primes := ⟨3, Nat.prime_three⟩
    ∃ (G : AllOrders.Prism ℤ) (_ : G.I = ⊥) (N : AllOrders.Normalized G)
      (J : JointCompletion N)
      (f : Spec (CommRingCat.of (ℤ ⧸ G.I)) ⟶ Spec (CommRingCat.of (ℤ ⧸ G.I)))
      (_ : Smooth f)
      (π : Spec (CommRingCat.of (Localization.Away (2 : ℤ ⧸ G.I))) ⟶
        Spec (CommRingCat.of (ℤ ⧸ G.I))) (_ : Etale π)
      (C : Masullo.PartII.Chapter2.Chart (π ≫ f)),
      ¬ IsIso π ∧ Nontrivial C.U.left.unop ∧
      Nontrivial (((restrictChart π f).obj C).Level N k 0 1) ∧
      Nontrivial (CompletedBase J.prism p) ∧
      Nonempty (MarkedCharts (π ≫ f) N k p J) ∧ Nonempty (SiteRealizations N k p J) ∧
      IsIso (alpha f N k p J) ∧
      alpha f N k p J ≫ (raise (AdicCompletion G.I ℤ)).map (KpRestriction π f N k p) =
        (restrictBase J.prism p).map (prismaticRestriction π f N p J) ≫
          alpha (π ≫ f) N k p J := by
  intro p
  obtain ⟨G, hi, N, f, π, hπ, C, hf, hne, hC, hL⟩ := etaleRestrictionWitness
  obtain ⟨J⟩ := exists_jointCompletion N
  refine ⟨G, hi, N, J, f, hf, π, hπ, C, hne, hC, hL k, ?_,
    markedCharts_nonempty _ _ _ _ _, siteRealizations_nonempty _ _ _ _,
    (alpha_multiplicative f N k p J).2.1, alpha_restrict π f N k p J⟩
  obtain ⟨e, _⟩ := comparison_base_eq N p J
  let I := Ideal.span {(p.val : ℤ)} ⊔ G.I
  have : Nontrivial (ℤ ⧸ I ^ 1) := by
    rw [pow_one, Ideal.Quotient.nontrivial_iff, ne_eq]
    simp only [I, hi, sup_bot_eq, Ideal.span_singleton_eq_top]
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa only [Int.natAbs_natCast] using
      p.property)).not_isUnit
  exact ((AdicCompletion.evalₐ I 1).toRingHom.comp e.toRingHom).domain_nontrivial

open Polynomial in
/-- Paper: Complete Example II.1.2.2.1, p. 141. At each prime the
cyclotomic base has a genuinely nonidentity scalar twist. This example
uses the noncomplete base ℤ[q] and the smooth identity over its residue. -/
theorem frobenius_witness (p : Nat.Primes) (k : AllOrders.Choice) :
    ∃ (G : AllOrders.Prism (Polynomial ℤ)) (N : AllOrders.Normalized G)
      (J : JointCompletion N) (q : CompletedBase J.prism p),
      completedFrobenius p J.normalization q = q ^ p.val ∧ q ^ p.val ≠ q ∧
      Nonempty (SiteRealizations N k p J) ∧
      IsIso (alphaB (𝟙 (Spec (CommRingCat.of (Polynomial ℤ ⧸ G.I)))) N k p J) := by
  obtain ⟨G, hj, hψ, ⟨N⟩⟩ := exists_cyclotomicPrism
  obtain ⟨J⟩ := exists_jointCompletion N
  have : Fact p.val.Prime := ⟨p.property⟩
  let I := Ideal.span {(p.val : Polynomial ℤ)} ⊔ G.I
  let u := (Int.castRingHom (ZMod p.val)).comp (evalRingHom (1 : ℤ))
  have hI : I ≤ RingHom.ker u := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) ?_
    · rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    · rw [← G.J_one, hj, cyclotomic_one, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp only [u, RingHom.comp_apply, map_sub, coe_evalRingHom, eval_X, map_one, sub_self]
  have : IsHausdorff I (Polynomial ℤ) :=
    IsHausdorff.of_isDomain I (ne_top_of_le_ne_top (RingHom.ker_ne_top u) hI)
  obtain ⟨e, he, hd⟩ := comparison_base_eq N p J
  let q := algebraMap _ (CompletedBase J.prism p)
    (algebraMap (Polynomial ℤ) (AdicCompletion G.I (Polynomial ℤ)) X)
  refine ⟨G, N, J, q, ?_, ?_, siteRealizations_nonempty _ _ _ _,
    (alpha_multiplicative _ _ _ _ _).1⟩
  · let F := completedBaseEquiv J.prism p
    let := J.prism.completedDeltaRing p (J.normalization.bounded p)
    apply e.injective
    change e (F.symm (DeltaRing.frobenius p.val _ (F q))) = _
    rw [DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast, F.symm_apply_apply,
      map_add, map_pow, map_mul, map_natCast]
    have hx := hψ p.val p.property.ne_zero
    rw [G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special p X] at hx
    dsimp only [q, F]
    rw [hd X, he X]
    simpa only [map_add, map_pow, map_mul, map_natCast] using
      congrArg (algebraMap (Polynomial ℤ) (AdicCompletion I (Polynomial ℤ))) hx
  · intro heq
    have hq := congrArg e heq
    dsimp only [q] at hq
    rw [map_pow, he, ← map_pow] at hq
    have hx := AdicCompletion.of_injective I (Polynomial ℤ) hq
    change (X : Polynomial ℤ) ^ p.val = X at hx
    have hdeg := congrArg natDegree hx
    rw [natDegree_X_pow, natDegree_X] at hdeg
    exact p.property.ne_one hdeg

end Witness

end Masullo.ADIV.PrimewiseComparisonUncompleted
