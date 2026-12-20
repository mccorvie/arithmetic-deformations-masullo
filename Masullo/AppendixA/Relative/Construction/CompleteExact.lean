module

public import Masullo.AppendixA.Relative.Construction.CompatiblePrecision
public import Masullo.AppendixA.Relative.RelativeCohomology
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RationalFrame
import Masullo.AppendixA.Relative.Construction.CompleteExact_Imports

/-! The underlying comparisons in Complete Theorem A.7.3.6. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open CategoryTheory HomologicalComplex CochainComplex.DerivedExtensionScalars
open Masullo.ADII (h)
open Masullo.ADII.Higher Masullo.ADII.Scholze RelativeTotal
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "B(" R ")" => AdicCompletion
  (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "Bm(" R "," m ")" => B(R) ⧸ (Ideal.span {algebraMap S B(R) h} ^ m)
local notation "Loc(" R "," m "," N ")" =>
  Localization.Away ((Nat.factorial N : ℕ) : Bm(R,m))
local notation "Sm(" R ")" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "ext(" R ")" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R)
local notation "D(" f ")" => totalDerivedExtensionScalars f
local notation "K(" F ")" => chainModel F ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q
local notation "Ω(" R ")" => relDeRham R ⋙ ext(R) ⋙ DerivedCategory.Q
local notation "f(" R "," m "," N ")" => IntegralOrbit.coefficient R m N
local notation "c(" R "," m "," N ")" => RingHom.comp (f(R,m,N)) (constIncl R)

section Charts

variable {d e : ℕ} {R : Type} [CommRing R]
variable (F : ZFrame d R) (E : Sm(R)) (L : RelFrame d e R E.obj)

private theorem sw331_95_section_isIso :
    IsIso (DerivedCategory.Q.map (extendMap (Framed.toTotal L) emb)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((quasiIso_extendMap_iff _ _).mpr (Framed.toTotal_quasiIso L))

/-- The map through the enlarged nerve and the inverse of the section
given by the fibre parameters, applied to the evaluated chain algebra. -/
def lastChartComparison (hL : L.base = F) :
    (K(F)).obj E ⟶ DerivedCategory.Q.obj (L.relComplex.extend emb) :=
  have := sw331_95_section_isIso E L
  eqToHom (congrArg (fun G => (K(G)).obj E) hL.symm) ≫
    DerivedCategory.Q.map ((normalizeModel L.base).app E) ≫
      DerivedCategory.Q.map (extendMap (Framed.fromNerve E L) emb) ≫
        (asIso (DerivedCategory.Q.map (extendMap (Framed.toTotal L) emb))).inv

theorem lastChartComparison_comp_section (hL : L.base = F) :
    lastChartComparison F E L hL ≫ DerivedCategory.Q.map (extendMap (Framed.toTotal L) emb) =
      eqToHom (congrArg (fun G => (K(G)).obj E) hL.symm) ≫
        DerivedCategory.Q.map ((normalizeModel L.base).app E) ≫
          DerivedCategory.Q.map (extendMap (Framed.fromNerve E L) emb) := by
  have := sw331_95_section_isIso E L
  simp only [lastChartComparison, Category.assoc, asIso_inv, IsIso.inv_hom_id, Category.comp_id]

/-- Paper: Complete Theorem A.7.3.6, p. 578. Clause c4. The specified
comparison with the Jackson complex of every relative étale chart is
invertible, and its fibre Jackson operators annihilate the completed base. -/
theorem lastChartComparison_isIso (hL : L.base = F) :
    IsIso (lastChartComparison F E L hL) ∧
      ∀ (j : Fin e) (r : B(R)), L.relPartial j (baseMap R E.obj r) = 0 := by
  constructor
  · have := normalizeModel_quasiIso L.base E
    have := sw331_95_section_isIso E L
    have : QuasiIso (extendMap (Framed.fromNerve E L) emb) :=
      (quasiIso_extendMap_iff _ _).mpr (Framed.fromNerve_quasiIso E L)
    rw [lastChartComparison]
    infer_instance
  · intro j r
    have h1 : L.relPartial j 1 = 0 := by
      apply L.total.lift.ht_regular (Fin.natAdd d j)
      beta_reduce
      rw [RelFrame.relPartial, L.total.lift.partial_difference, map_one, sub_self, mul_zero]
    simpa only [mul_one, h1, mul_zero] using L.relPartial_baseLinear j r 1

/-- The derived special-fibre map on a chart is the specialization of its
Jackson comparison followed by reduction of the Jackson differential. -/
theorem relativeSpecialFibre_chart (hL : L.base = F) :
    (relativeSpecialFibre F).hom.app E =
      (D(constAug R)).functor.map (lastChartComparison F E L hL) ≫ L.derivedReductionIso.hom := by
  sorry

local notation "completedMap(" u ")" => RingHom.comp
  (RingEquiv.toRingHom (RingEquiv.symm (constLiftEquiv _)))
  (RingHom.comp (PowerSeries.map (AlgHom.toRingHom u)) (RingEquiv.toRingHom (constLiftEquiv _)))

/-- Paper: Complete Theorem A.7.3.6, p. 578. Clause c6 on étale charts.
On a restriction preserving the coordinates, the chart comparison
commutes with coefficient substitution in each Jackson exterior symbol. -/
theorem lastChartComparison_restricts {E' : Sm(R)} (L' : RelFrame d e R E'.obj)
    (hL : L.base = F) (hL' : L'.base = F) (u : E ⟶ E')
    (hu : u.hom.hom.comp L.y = L'.y) :
    ∃! k : L.relComplex ⟶ L'.relComplex,
      (∀ (n : ℕ) (x : L.relComplex.X n) (J : Fin n ↪o Fin e),
        (show (Fin n ↪o Fin e) → RelFrame.relCoeff R E'.obj from k.f n x) J =
          completedMap(u.hom.hom) ((show (Fin n ↪o Fin e) → RelFrame.relCoeff R E.obj from x) J)) ∧
      (K(F)).map u ≫ lastChartComparison F E' L' hL' =
        lastChartComparison F E L hL ≫ DerivedCategory.Q.map (extendMap k emb) := by
  sorry

end Charts

section Precision

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)

/-- The derived map obtained from the integral inverse Taylor evaluation
on normalized cochains, with precision `m` and denominator bound `N!`. -/
def factorialComparison {m N : ℕ} (hm : m ≤ N) :
    K(F) ⋙ (D(f(R,m,N))).functor ≅ Ω(R) ⋙ (D(c(R,m,N))).functor :=
  IntegralOrbit.derived F (normalizeModel F) (normalizeModel_quasiIso F) hm

theorem factorialComparison_def {m N : ℕ} (hm : m ≤ N) :
    factorialComparison F hm =
      IntegralOrbit.derived F (normalizeModel F) (normalizeModel_quasiIso F) hm := by rfl

/-- The coefficient at order one factors through the integral augmentation. -/
theorem factorialCoefficient_one (R : Type) [CommRing R] :
    (c(R,1,1)).comp (constAug R) = f(R,1,1) := by
  apply RingHom.ext
  intro x
  refine congrArg (algebraMap Bm(R,1) (Loc(R,1,1))) (Ideal.Quotient.eq.mpr ?_)
  rw [pow_one, ← Projectivity.ker_constAug, RingHom.mem_ker, map_sub]
  exact sub_eq_zero.mpr (constAug_constIncl _)

/-- Paper: Complete Theorem A.7.3.6, p. 578. Clause c2. The integral
special-fibre map is the evaluation at order one under the canonical
scalar-composition map. The only inverted factorial is `1!`. -/
theorem relativeSpecialFibre_evaluation (E : Sm(R)) :
    IsIso (relativeSpecialFibre F).hom ∧
      (D(c(R,1,1))).functor.map ((relativeSpecialFibre F).hom.app E) =
        (totalDerivedExtensionScalarsComp (constAug R) (c(R,1,1))).hom.app ((K(F)).obj E) ≫
          eqToHom (congrArg (fun a => (D(a)).functor.obj ((K(F)).obj E))
            (factorialCoefficient_one R)) ≫
          (factorialComparison F (le_refl 1)).hom.app E := by
  sorry

/-- Paper: Complete Theorem A.7.3.6, p. 578. Clause c5. At every order the
factorial comparison to the termwise extension of ordinary forms is
invertible. Smoothness makes the ordinary complex K-flat over `R`. -/
theorem factorialComparison_ordinary_isIso (m : ℕ) (E : Sm(R)) :
    IsIso ((factorialComparison F (le_refl m)).hom.app E ≫
      (D(c(R,m,m))).comparison.app (((relDeRham R).obj E).extend emb)) := by
  have : Algebra.Smooth R E.obj := E.property
  have hforms : IsIso ((D(c(R,m,m))).comparison.app (((relDeRham R).obj E).extend emb)) :=
    (D(c(R,m,m))).comparison_isIso_of_kFlat _
      (Masullo.ADIV.PrimeComparison.deRhamComplex_kFlat R E.obj)
  exact IsIso.comp_isIso' inferInstance hforms

/-- Paper: Complete Theorem A.7.3.6, p. 578. Clause c5 on normalized cochains.
The named comparison at precision `m` after inverting `m!` is induced by
the integral evaluation with its specified values on tensor generators.
The target of the displayed equality is the ordinary tensor complex. -/
theorem factorialComparison_evaluation (m : ℕ) (E : Sm(R)) :
    (factorialComparison F (le_refl m)).hom.app E ≫
        (D(c(R,m,m))).comparison.app (((relDeRham R).obj E).extend emb) =
      (D(f(R,m,m))).functor.map (DerivedCategory.Q.map ((normalizeModel F).app E)) ≫
        (D(f(R,m,m))).comparison.app (((relativeComplex F).obj E).extend emb) ≫
          DerivedCategory.Q.map
            ((mapHomologicalComplexExtendIso (ModuleCat.extendScalars (f(R,m,m)))
                ((relativeComplex F).obj E) emb).inv ≫
              extendMap ((IntegralOrbit.integralComparison F
                (IntegralOrbit.lattice F (le_refl m))).app E) emb ≫
              (mapHomologicalComplexExtendIso (ModuleCat.extendScalars (c(R,m,m)))
                ((relDeRham R).obj E) emb).hom) := by
  sorry

/-- At every finite precision the factorial comparison, after scalar change
to the rational precision ring, is the inverse Taylor comparison on each
étale chart after applying the named chart map. -/
theorem factorialComparison_chart {e : ℕ} (m : ℕ) (E : Sm(R))
    (L : RelFrame d e R E.obj) (hL : L.base = F) :
    pullCmp (constIncl R) (f(R,m,m)) (IntegralOrbit.embed Bm(R,m) m) (ratPrecMap R m)
        (IntegralOrbit.embed_coefficient R m m) ((K(F)).obj E) ((Ω(R)).obj E)
        ((factorialComparison F (le_refl m)).hom.app E) =
      (D(ratPrecMap R m)).functor.map (lastChartComparison F E L hL) ≫
        (L.derivedRationalIso m).hom := by
  sorry

/-- Paper: Complete Theorem A.7.3.6, p. 578. Clause c6 for the integral
special fibre and the factorial comparisons. The squares commute for every
map of smooth algebras, with the same evaluation maps at the two objects. -/
theorem evaluation_restricts {E E' : Sm(R)} (u : E ⟶ E') :
    (D(constAug R)).functor.map ((K(F)).map u) ≫ (relativeSpecialFibre F).hom.app E' =
        (relativeSpecialFibre F).hom.app E ≫ (Ω(R)).map u ∧
      ∀ m : ℕ,
        (D(f(R,m,m))).functor.map ((K(F)).map u) ≫
            (factorialComparison F (le_refl m)).hom.app E' =
          (factorialComparison F (le_refl m)).hom.app E ≫
            (D(c(R,m,m))).functor.map ((Ω(R)).map u) :=
  ⟨(relativeSpecialFibre F).hom.naturality u, fun m =>
    (factorialComparison F (le_refl m)).hom.naturality u⟩

/-- Paper: Complete Theorem A.7.3.6, p. 578. Clause c6 under reduction
of precision. The named map at `m` pulls back to the named map at `n`
over every common coefficient ring, including `B_n[1/m!]`. -/
theorem factorialComparison_reduces (m n : ℕ) (hn : n ≤ m) (T : Type) [CommRing T]
    (u : Loc(R,m,m) →+* T) (v : Loc(R,n,n) →+* T)
    (huv : u.comp (f(R,m,m)) = v.comp (f(R,n,n))) (E : Sm(R)) :
    pullCmp (constIncl R) (f(R,m,m)) u _ huv ((K(F)).obj E) ((Ω(R)).obj E)
        ((factorialComparison F (le_refl m)).hom.app E) =
      pullCmp (constIncl R) (f(R,n,n)) v _ rfl ((K(F)).obj E) ((Ω(R)).obj E)
        ((factorialComparison F (le_refl n)).hom.app E) := by
  let t := algebraMap S B(R) h
  obtain ⟨p, hp⟩ := IntegralOrbit.coefficient_lift R hn (le_refl m)
  obtain ⟨q, hq⟩ := IntegralOrbit.coefficient_lift R (le_refl n) hn
  have ht : v.comp (f(R,n,n)) t ^ n = 0 := by
    rw [RingHom.comp_apply, ← map_pow, IntegralOrbit.coefficient_nil, map_zero]
  have hu : IsUnit (m.factorial : T) := by
    rw [← map_natCast u]
    exact (IntegralOrbit.coefficient_unit R (le_refl m)).map u
  obtain ⟨w, hw⟩ := IntegralOrbit.lift t n m.factorial _ ht hu
  change w.comp (f(R,n,m)) = v.comp (f(R,n,n)) at hw
  have hwp : w.comp p = u := by
    apply IntegralOrbit.ext t m m.factorial
    change (w.comp p).comp (f(R,m,m)) = u.comp (f(R,m,m))
    rw [RingHom.comp_assoc, hp, hw, huv]
  have hwq : w.comp q = v := by
    apply IntegralOrbit.ext t n n.factorial
    change (w.comp q).comp (f(R,n,n)) = v.comp (f(R,n,n))
    rw [RingHom.comp_assoc, hq, hw]
  have h₁ := IntegralOrbit.pull_trans (constIncl R) _ p _ hp ((K(F)).obj E) ((Ω(R)).obj E)
    ((factorialComparison F (le_refl m)).hom.app E) w u hwp _ hw huv
  have h₂ := IntegralOrbit.pull_trans (constIncl R) _ q _ hq ((K(F)).obj E) ((Ω(R)).obj E)
    ((factorialComparison F (le_refl n)).hom.app E) w v hwq _ hw rfl
  simp only [factorialComparison_def] at h₁ h₂
  erw [IntegralOrbit.derived_transition F (normalizeModel F) (normalizeModel_quasiIso F)
    (le_refl m) hn hn p hp E] at h₁
  erw [IntegralOrbit.derived_transition F (normalizeModel F) (normalizeModel_quasiIso F)
    (le_refl n) hn (le_refl n) q hq E] at h₂
  exact h₁.symm.trans h₂

end Precision

private theorem sw331_95_factorial_nontrivial {R : Type} [CommRing R] (ev : R →+* ℚ) :
    Nontrivial (Loc(R,2,2)) := by
  let a := ev.comp (constAug R)
  have haug : constAug R (algebraMap S B(R) h) = 0 := by
    rw [← RingHom.mem_ker, Projectivity.ker_constAug]
    exact Ideal.mem_span_singleton_self _
  have hh : a (algebraMap S B(R) h) ^ 2 = 0 := by
    change ev (constAug R (algebraMap S B(R) h)) ^ 2 = 0
    rw [haug, map_zero, zero_pow (by decide : 2 ≠ 0)]
  have hunit : IsUnit ((Nat.factorial 2 : ℕ) : ℚ) :=
    isUnit_iff_ne_zero.mpr (by norm_num [Nat.factorial])
  obtain ⟨a', _⟩ := IntegralOrbit.lift (algebraMap S B(R) h) 2 (Nat.factorial 2) a hh hunit
  exact a'.domain_nontrivial

/-- The polynomial line over a polynomial base and its open `x ≠ 0`
provide a genuine restriction preserving one fibre coordinate. The
Jackson derivative of that coordinate is one on the source. -/
theorem evaluation_restriction_witness :
    let R := MvPolynomial (Fin 1) ℤ
    let F := ZFrame.polynomial 1
    let U := MvPolynomial (Fin 1) R
    let x : U := MvPolynomial.X 0
    let V := Localization.Away x
    ∃ (hU : smoothAlgebras R (CommAlgCat.of R U))
      (hV : smoothAlgebras R (CommAlgCat.of R V))
      (L : RelFrame 1 1 R U) (L' : RelFrame 1 1 R V)
      (u : (⟨CommAlgCat.of R U, hU⟩ : Sm(R)) ⟶ ⟨CommAlgCat.of R V, hV⟩)
      (hL : L.base = F) (hL' : L'.base = F),
      let E : Sm(R) := ⟨CommAlgCat.of R U, hU⟩
      let E' : Sm(R) := ⟨CommAlgCat.of R V, hV⟩
      u.hom.hom = IsScalarTower.toAlgHom R U V ∧
        u.hom.hom.comp L.y = L'.y ∧ ¬ Function.Surjective u.hom.hom ∧
        L.relPartial 0 (L.total.lift.t (Fin.natAdd 1 (0 : Fin 1))) = 1 ∧
        Nontrivial U ∧ Nontrivial (Loc(R,2,2)) ∧
        IsIso (lastChartComparison F E L hL) ∧ IsIso (lastChartComparison F E' L' hL') ∧
        IsIso ((relativeSpecialFibre F).hom.app E) ∧
        IsIso ((factorialComparison F (le_refl 2)).hom.app E) := by
  intro R F U x V
  let instEtaleCompleteExact : Algebra.Etale U V := Algebra.Etale.of_isLocalizationAway x
  let a : U →ₐ[R] V := IsScalarTower.toAlgHom R U V
  let hU : smoothAlgebras R (CommAlgCat.of R U) :=
    inferInstanceAs (Algebra.Smooth R U)
  let hV : smoothAlgebras R (CommAlgCat.of R V) := Algebra.Smooth.comp R U V
  let L : RelFrame 1 1 R U := ⟨F, AlgHom.id R U, RingHom.Etale.of_bijective Function.bijective_id⟩
  let L' : RelFrame 1 1 R V := ⟨F, a, RingHom.etale_algebraMap.mpr inferInstance⟩
  have hparam : L.relPartial 0 (L.total.lift.t (Fin.natAdd 1 (0 : Fin 1))) = 1 := by
    have hh : algebraMap S B(U) h = algebraMap S B(U) Polynomial.X - 1 :=
      (map_sub (algebraMap S B(U)) Polynomial.X 1).trans (by rw [map_one])
    apply L.total.lift.ht_regular (Fin.natAdd 1 (0 : Fin 1))
    beta_reduce
    rw [RelFrame.relPartial, L.total.lift.partial_difference, L.total.lift.shift_t, ite_eq_left rfl]
    erw [hh, sub_mul, one_mul, mul_one]
    rfl
  have hsurj : ¬ Function.Surjective a := by
    intro ha
    obtain ⟨y, hy⟩ := ha (IsLocalization.Away.invSelf x)
    have hxy : algebraMap U V (x * y) = algebraMap U V 1 := by
      rw [map_mul, show algebraMap U V y = _ from hy, map_one, IsLocalization.Away.mul_invSelf]
    have hx : x ≠ 0 := MvPolynomial.X_ne_zero _
    have hxy' := IsLocalization.injective V (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
      hxy
    have hz := congrArg (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : Fin 1 => (0 : R))) hxy'
    exact zero_ne_one (by simpa only [x, map_mul, map_one, MvPolynomial.eval₂Hom_X', zero_mul] using hz)
  have hloc := sw331_95_factorial_nontrivial
    (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) (fun _ : Fin 1 => (0 : ℚ)))
  let E : Sm(R) := ⟨CommAlgCat.of R U, hU⟩
  let E' : Sm(R) := ⟨CommAlgCat.of R V, hV⟩
  exact ⟨hU, hV, L, L', ObjectProperty.homMk (CommAlgCat.ofHom a), rfl, rfl, rfl,
    AlgHom.comp_id _, hsurj, hparam, inferInstanceAs (Nontrivial U), hloc,
    (lastChartComparison_isIso F E L rfl).1, (lastChartComparison_isIso F E' L' rfl).1,
    inferInstance, inferInstance⟩

end Masullo.ADI.Scholze.Construction
