module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentCompletedComparison
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentCompletedComparison_Cochains
public import TauCeti.RingTheory.DeltaRing.Basic

/-!
# The completed base change map commutes with Frobenius

Complete, Theorem II.3.8.4.1 and Equation (II.3.8.4.2), pp. 210–211 (`2:thm:p-etale`,
lines 17454–17524).

Let `φ_B` be the Frobenius of the completed base and `φ` the Frobenius of the perfect prism. The
Frobenius maps of the `δ`-rings in a marked diagram give a `φ_B`-semilinear map of its affine
complex. It extends to a `φ`-semilinear map on the derived extension of scalars, and then to the
completion at `(p,e)`, since `φ(e) ≡ e ^ p` modulo `p`. The Frobenius maps of the stage prisms give
a `φ`-semilinear map on the complex of the pushouts.

We prove that `completedBaseChange` commutes with these two maps. The square is checked first on the
elements `1 ⊗ x` of the ordinary tensor products. It passes to the derived extension of scalars by
adjunction, and to the completion because the target is derived complete. Neither Frobenius is
defined by transport along `completedBaseChange`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory TauCeti SemilinearBaseChange CochainComplex.DerivedExtensionScalars
open scoped Simplicial ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}

local instance laurentFrobeniusPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "B" => CompletedBase G p
local notation "q" => algebraMap B B'
local notation "φB" => completedFrobenius p N
local notation "U(" S ")" => forget₂ (CommAlgCat S) (AlgCat S) ⋙
  forget₂ (AlgCat S) (ModuleCat S)
local notation:max "res" r:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars r)

section Source

variable (D : MarkedDiagram N V p)

/-- The Frobenius of the `δ`-ring in one degree of a marked diagram extends the Frobenius of `B`. -/
theorem MarkedDiagram.frobenius_algebraMap (a : SimplexCategory) (b : B) :
    @DeltaRing.frobenius p.val (D.algebras.obj a) _ _ (D.point a).delta
        (algebraMap B (D.algebras.obj a) b) =
      algebraMap B (D.algebras.obj a) (completedFrobenius p N b) := by
  let := (D.point a).delta
  let := G.completedDeltaRing p (N.bounded p)
  let e := completedBaseEquiv G p
  have h : completedFrobenius p N b = e.symm (DeltaRing.frobenius p.val _ (e b)) := rfl
  rw [h, DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
    map_natCast, e.symm_apply_apply, map_add, map_pow, map_mul, map_natCast]
  exact congrArg (fun y => _ + (p.val : D.algebras.obj a) * y) ((D.point a).base_delta b)

/-- The Frobenius in one degree of a marked diagram is semilinear for the Frobenius of `B`. -/
theorem MarkedDiagram.frobenius_smul (a : SimplexCategory) (b : B) (x : D.algebras.obj a) :
    @DeltaRing.frobenius p.val (D.algebras.obj a) _ _ (D.point a).delta (b • x) =
      completedFrobenius p N b •
        @DeltaRing.frobenius p.val (D.algebras.obj a) _ _ (D.point a).delta x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, D.frobenius_algebraMap]

/-- The Frobenius of the `δ`-rings of a marked diagram, as a semilinear cosimplicial map. -/
@[expose] def MarkedDiagram.cosimplicialFrobenius :
    D.algebras ⋙ U(B) ⟶ (D.algebras ⋙ U(B)) ⋙ ModuleCat.restrictScalars φB where
  app a := ModuleCat.ofHom
    (Y := ↑((ModuleCat.restrictScalars φB).obj ((D.algebras ⋙ U(B)).obj a)))
    { toFun := @DeltaRing.frobenius p.val (D.algebras.obj a) _ _ (D.point a).delta
      map_add' := map_add _
      map_smul' := D.frobenius_smul a }
  naturality a b θ := by
    let := (D.point a).delta
    let := (D.point b).delta
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      (DeltaRing.map_frobenius (D.algebras.map θ).hom (D.compatible θ).1 x).symm)

/-- The value of the cosimplicial Frobenius. -/
theorem MarkedDiagram.cosimplicialFrobenius_apply (a : SimplexCategory) (x : D.algebras.obj a) :
    D.cosimplicialFrobenius.app a x =
      @DeltaRing.frobenius p.val (D.algebras.obj a) _ _ (D.point a).delta x := rfl

/-- Paper: Complete Equation (II.3.8.4.2), pp. 210–211. The semilinear Frobenius of the affine
complex `K_p(U)`, induced by the Frobenius of the `δ`-rings of the marked diagram. -/
@[expose] def MarkedDiagram.affineFrobenius :
    affineComplex D.algebras ⟶ (res φB).obj (affineComplex D.algebras) :=
  derivedMap φB (semilinearCochains φB D.cosimplicialFrobenius)

end Source

section Target

variable (T : PerfectTarget p N B')

/-- The Frobenius of the perfect prism. -/
@[expose] def PerfectTarget.frobenius : B' →+* B' := @DeltaRing.frobenius p.val B' _ _ T.delta

/-- The map to the perfect prism commutes with Frobenius. -/
theorem PerfectTarget.frobenius_comp : T.frobenius.comp q = (q).comp φB :=
  RingHom.ext T.over

/-- Paper: Complete Theorem II.3.8.4.1 (proof), p. 211. Modulo `p` the Frobenius takes the equation
`e` to its `p`-th power. -/
theorem PerfectTarget.frobenius_generator : (p.val : B') ∣ T.frobenius T.e - T.e ^ p.val :=
  letI := T.delta
  DeltaRing.natCast_dvd_frobenius_sub_pow T.e

/-- Frobenius maps the ideal `(p,e)` into itself, hence is continuous for the joint adic
topology. -/
theorem PerfectTarget.frobenius_ideal :
    (Ideal.span {(p.val : B'), T.e}).map T.frobenius ≤ Ideal.span {(p.val : B'), T.e} := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  have hp : (p.val : B') ∈ Ideal.span {(p.val : B'), T.e} := Ideal.subset_span (by simp)
  have he : T.e ∈ Ideal.span {(p.val : B'), T.e} := Ideal.subset_span (by simp)
  rcases hx with rfl | rfl
  · rw [map_natCast]
    exact hp
  · rw [← sub_add_cancel (T.frobenius T.e) (T.e ^ p.val)]
    exact add_mem (Ideal.mem_of_dvd _ T.frobenius_generator hp)
      (Ideal.pow_mem_of_mem _ he _ p.property.pos)

end Target

namespace LaurentChart

variable {T : PerfectTarget p N B'} {D : MarkedDiagram N V p} (L : LaurentChart T D)

local notation "φT" => PerfectTarget.frobenius T
local notation "m" => Ideal.span {(p.val : B'), T.e}
local notation "hm" => Submodule.fg_span (Set.Finite.insert (p.val : B') (Set.finite_singleton T.e))

/-- The Frobenius of a stage of the Laurent chart extends the Frobenius of the perfect prism. -/
theorem stage_frobenius_algebraMap (a : SimplexCategory) (b : B') :
    @DeltaRing.frobenius p.val (L.charts.obj a) _ _ (L.stage a).delta
        (algebraMap B' (L.charts.obj a) b) =
      algebraMap B' (L.charts.obj a) (T.frobenius b) :=
  letI := (L.stage a).delta
  letI := T.delta
  (DeltaRing.map_frobenius (algebraMap B' (L.charts.obj a))
    (fun x => ((L.stage a).over x).symm) b).symm

/-- The Frobenius of a stage is semilinear for the Frobenius of the perfect prism. -/
theorem stage_frobenius_smul (a : SimplexCategory) (b : B') (x : L.charts.obj a) :
    @DeltaRing.frobenius p.val (L.charts.obj a) _ _ (L.stage a).delta (b • x) =
      T.frobenius b • @DeltaRing.frobenius p.val (L.charts.obj a) _ _ (L.stage a).delta x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, L.stage_frobenius_algebraMap]

/-- The structure maps of the chart commute with Frobenius. -/
theorem fromChart_frobenius (a : SimplexCategory) (x : D.algebras.obj a) :
    L.fromChart a (@DeltaRing.frobenius p.val (D.algebras.obj a) _ _ (D.point a).delta x) =
      @DeltaRing.frobenius p.val (L.charts.obj a) _ _ (L.stage a).delta (L.fromChart a x) :=
  letI := (L.stage a).delta
  letI := (D.point a).delta
  DeltaRing.map_frobenius (L.fromChart a) (L.delta a) x

/-- All simplicial maps of the integral diagram of a Laurent chart are `δ`-maps. -/
theorem charts_map_delta (hD : D.IsCechAlexander) {a b : SimplexCategory} (θ : a ⟶ b)
    (x : L.charts.obj a) :
    (L.charts.map θ).hom ((L.stage a).delta.delta x) =
      (L.stage b).delta.delta ((L.charts.map θ).hom x) := by
  obtain ⟨k, ⟨hk, hδ⟩, -⟩ := L.universal a (L.charts.obj b) (L.stage b)
    ((L.fromChart b).comp (D.algebras.map θ).hom.toRingHom)
    (fun t => by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
        L.base])
    (fun t => by
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        (D.compatible θ).1, L.delta])
  have h : L.charts.map θ = k := (L.pushout a).hom_ext hD (L.stage b) fun t =>
    (L.substitutes θ t).trans (RingHom.congr_fun hk t).symm
  rw [h]
  exact hδ x

/-- All simplicial maps of the integral diagram of a Laurent chart commute with Frobenius. -/
theorem charts_map_frobenius (hD : D.IsCechAlexander) {a b : SimplexCategory} (θ : a ⟶ b)
    (x : L.charts.obj a) :
    (L.charts.map θ).hom (@DeltaRing.frobenius p.val _ _ _ (L.stage a).delta x) =
      @DeltaRing.frobenius p.val _ _ _ (L.stage b).delta ((L.charts.map θ).hom x) :=
  letI := (L.stage a).delta
  letI := (L.stage b).delta
  DeltaRing.map_frobenius (L.charts.map θ).hom (L.charts_map_delta hD θ) x

/-- The Frobenius of the stage prisms, as a semilinear cosimplicial map. -/
@[expose] def cosimplicialFrobenius (hD : D.IsCechAlexander) :
    L.charts ⋙ U(B') ⟶ (L.charts ⋙ U(B')) ⋙ ModuleCat.restrictScalars φT where
  app a := ModuleCat.ofHom
    (Y := ↑((ModuleCat.restrictScalars φT).obj ((L.charts ⋙ U(B')).obj a)))
    { toFun := @DeltaRing.frobenius p.val (L.charts.obj a) _ _ (L.stage a).delta
      map_add' := map_add _
      map_smul' := L.stage_frobenius_smul a }
  naturality _ _ θ := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (L.charts_map_frobenius hD θ x).symm)

/-- The value of the cosimplicial Frobenius of the stages. -/
theorem cosimplicialFrobenius_apply (hD : D.IsCechAlexander) (a : SimplexCategory)
    (x : L.charts.obj a) :
    (L.cosimplicialFrobenius hD).app a x =
      @DeltaRing.frobenius p.val (L.charts.obj a) _ _ (L.stage a).delta x := rfl

/-- Paper: Complete Equation (II.3.8.4.2), pp. 210–211. The semilinear Frobenius of the affine
complex of the pushouts, induced by the Frobenius of the stage prisms. -/
@[expose] def affineFrobenius (hD : D.IsCechAlexander) :
    affineComplex L.charts ⟶ (res φT).obj (affineComplex L.charts) :=
  derivedMap φT (semilinearCochains φT (L.cosimplicialFrobenius hD))

/-- The square of Frobenius maps on the generators `1 ⊗ x` of the ordinary tensor products. -/
theorem tensorComparison_frobenius_one (hD : D.IsCechAlexander) (a : SimplexCategory)
    (x : D.algebras.obj a) :
    L.tensorComparison.app a ((1 : B') ⊗ₜ[B,q] D.cosimplicialFrobenius.app a x) =
      (L.cosimplicialFrobenius hD).app a (L.tensorComparison.app a ((1 : B') ⊗ₜ[B,q] x)) :=
  (L.tensorComparison_one a _).trans ((L.fromChart_frobenius a x).trans
    (congrArg ((L.cosimplicialFrobenius hD).app a) (L.tensorComparison_one a x)).symm)

/-- Paper: Complete Equation (II.3.8.4.2), pp. 210–211. Before completion, the comparison from the
ordinary tensor products to the pushouts commutes with Frobenius, as a map of cosimplicial
modules. On the tensor products Frobenius sends `b ⊗ x` to `φ(b) ⊗ φ(x)`. -/
theorem tensorComparison_frobenius (hD : D.IsCechAlexander) :
    tensorFrobenius T.frobenius_comp D.cosimplicialFrobenius ≫
        Functor.whiskerRight L.tensorComparison (ModuleCat.restrictScalars φT) =
      L.tensorComparison ≫ L.cosimplicialFrobenius hD :=
  tensorFrobenius_square _ _ _ _ (L.tensorComparison_frobenius_one hD)

end LaurentChart

section Comparison

variable (T : PerfectTarget p N B') (D : MarkedDiagram N V p)

local notation "φT" => PerfectTarget.frobenius T
local notation "m" => Ideal.span {(p.val : B'), T.e}
local notation "hm" => Submodule.fg_span (Set.Finite.insert (p.val : B') (Set.finite_singleton T.e))
local notation "K₀" => affineComplex D.algebras
local notation "K" => Functor.obj (scalarExtension q) K₀

/-- Paper: Complete Equation (II.3.8.4.2), pp. 210–211. The semilinear Frobenius of the derived
extension of scalars, induced by the Frobenius of the marked diagram and of the perfect prism. -/
@[expose] def PerfectTarget.derivedFrobenius : K ⟶ (res φT).obj K :=
  scalarFrobenius T.frobenius_comp D.affineFrobenius

/-- Paper: Complete Equation (II.3.8.4.2), pp. 210–211. The semilinear Frobenius of the completed
derived extension of scalars. -/
@[expose] def PerfectTarget.completedDerivedFrobenius :
    (completionFunctor m hm).obj K ⟶ (res φT).obj ((completionFunctor m hm).obj K) :=
  completionFrobenius m hm T.frobenius_ideal (T.derivedFrobenius D)

/-- The Frobenius of the derived extension of scalars is characterized by its restriction along the
unit map from the original complex. -/
theorem PerfectTarget.derivedFrobenius_unique (F : K ⟶ (res φT).obj K) :
    F = T.derivedFrobenius D ↔
      (scalarAdjunction q).unit.app K₀ ≫ (res q).map F ≫
          (derivedSwap T.frobenius_comp).hom.app _ =
        D.affineFrobenius ≫ (res φB).map ((scalarAdjunction q).unit.app K₀) :=
  scalarFrobenius_unique _ _ _

/-- The Frobenius of the completed derived extension of scalars is characterized by its restriction
along the completion map. -/
theorem PerfectTarget.completedDerivedFrobenius_unique
    (F : (completionFunctor m hm).obj K ⟶ (res φT).obj ((completionFunctor m hm).obj K)) :
    F = T.completedDerivedFrobenius D ↔
      (completionUnit m hm).app K ≫ F =
        T.derivedFrobenius D ≫ (res φT).map ((completionUnit m hm).app K) := by
  have h := unit_completionFrobenius m hm T.frobenius_ideal (T.derivedFrobenius D)
  refine ⟨fun e => e ▸ h, fun e => ?_⟩
  exact (completionFrobenius_existsUnique m hm T.frobenius_ideal (T.derivedFrobenius D)).unique e h

end Comparison

namespace LaurentChart

variable {T : PerfectTarget p N B'} {D : MarkedDiagram N V p} (L : LaurentChart T D)

local notation "φT" => PerfectTarget.frobenius T

/-- The canonical map before completion is the map attached to the comparison of cosimplicial
modules. -/
theorem chartBaseChange_eq :
    L.chartBaseChange =
      (totalDerivedExtensionScalars.{u,u,0} q).comparison.app
          (alternatingCochains (D.algebras ⋙ U(B))) ≫
        DerivedCategory.Q.map (tensorCochains q L.tensorComparison) := rfl

/-- Paper: Complete Equation (II.3.8.4.2), pp. 210–211. The canonical map from the derived extension
of scalars to the complex of the pushouts commutes with the semilinear Frobenius maps. -/
theorem chartBaseChange_frobenius (hD : D.IsCechAlexander) :
    T.derivedFrobenius D ≫ (res φT).map L.chartBaseChange =
      L.chartBaseChange ≫ L.affineFrobenius hD :=
  scalarFrobenius_tensorCochains T.frobenius_comp D.cosimplicialFrobenius L.tensorComparison
    (L.cosimplicialFrobenius hD) (L.tensorComparison_frobenius_one hD)

/-- Paper: Complete Theorem II.3.8.4.1 and Equation (II.3.8.4.2), pp. 210–211. The canonical map
`completedBaseChange` commutes with the semilinear Frobenius maps. On the source Frobenius is
induced by the marked diagram and the perfect prism, on the target by the stage prisms. -/
theorem completedBaseChange_frobenius (hD : D.IsCechAlexander) :
    T.completedDerivedFrobenius D ≫ (res φT).map L.completedBaseChange =
      L.completedBaseChange ≫ L.affineFrobenius hD := by
  apply completionFrobenius_square _ _ _ L.derivedComplete
  rw [L.unit_completedBaseChange]
  exact L.chartBaseChange_frobenius hD

/-- Paper: Complete Equation (II.3.8.4.2), pp. 210–211. Under the isomorphism
`completedBaseChangeIso` the Frobenius of the stage prisms is the Frobenius of the completed derived
extension of scalars. -/
theorem completedBaseChangeIso_frobenius (hD : D.IsCechAlexander) :
    L.affineFrobenius hD =
      (L.completedBaseChangeIso hD).inv ≫ T.completedDerivedFrobenius D ≫
        (res φT).map (L.completedBaseChangeIso hD).hom := by
  rw [Iso.eq_inv_comp, L.completedBaseChangeIso_hom, L.completedBaseChange_frobenius hD]

end LaurentChart

end Masullo.ADIV.PrimeComparison
