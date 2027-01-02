module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineTower_Completed

/-!
# The terms of a marked Adams diagonal modulo `IB`

Complete, Theorem II.3.8.2.1, pp. 208–209, and II.3.7.1.2, pp. 202–204
(equations (II.3.7.1.7) and (II.3.8.2.3)).

Let `C` be a diagonal chart and let `D` be any marked diagram on the chart `Finite.chart N C`
which is an Adams diagonal. In degree `a` the reduction of `D` modulo `IB` is the
`p`-completion of `ordinaryPDAlgebra C a.len`. There are two formulas.

* The unraised variable of `D` goes to the variable of the PD envelope.
* The marked lift of `D` goes to the `p`-th power of the variable.

The identification commutes with every map of marked terms which is given on unraised
variables by restriction of functions and a simplex map.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory AlgebraicGeometry Crystalline
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}

section Terms

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Marked Adams diagonals exist on
the chart used in the finite crystalline comparison. -/
theorem markedDiagram_exists (C : DiagonalChart f) :
    ∃ D : MarkedDiagram N (Finite.chart N C) p, D.IsAdamsDiagonal := by
  obtain ⟨_, D, _, hD⟩ := resolutions_exist N (Finite.chart N C) p
  exact ⟨D, hD⟩

variable {p N} {C : DiagonalChart f} (D : MarkedDiagram N (Finite.chart N C) p)

/-- The term of the marked diagram in degree `a`, reduced modulo `IB`, as an `S`-algebra. -/
@[expose] def markedTerm (a : SimplexCategory) : CommAlgCat.{u} S :=
  (cartierFibre IB).obj (D.algebras.obj a)

/-- Reduction modulo `IB` on a term of the marked diagram. -/
@[expose] def markedClass (a : SimplexCategory) : D.algebras.obj a →+* markedTerm D a :=
  Ideal.Quotient.mk (Ideal.map (algebraMap B (D.algebras.obj a)) IB)

/-- Every element of the reduction has a representative in the marked prism. -/
theorem markedClass_surjective (a : SimplexCategory) : Function.Surjective (markedClass D a) :=
  Ideal.Quotient.mk_surjective

/-- Reduction is compatible with the action of the completed base. -/
theorem markedClass_scalar (a : SimplexCategory) (b : B) :
    markedClass D a (algebraMap B (D.algebras.obj a) b) =
      algebraMap S (markedTerm D a) (Ideal.Quotient.mk IB b) := rfl

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For any marked Adams diagonal on a chart `C`,
its term in degree `a` modulo `IB` is the `p`-completion of the
ordinary PD envelope of `C` in degree `a`, as an algebra over `S`. -/
@[expose] def markedTermEquiv (hD : D.IsAdamsDiagonal) (a : SimplexCategory) :
    markedTerm D a ≃ₐ[S] completedPD p N C a.len :=
  let e : markedTerm D a ≃ₐ[S] (chartDiagram p N C).obj a :=
    crystallineChartEquiv (fibre p N C) D hD a
  e.trans (completedPDEquiv p N C a.len).symm

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The unraised variable of the marked diagram
is the variable of the ordinary PD envelope at the same vertex. -/
theorem markedTermEquiv_variable (hD : D.IsAdamsDiagonal) (a : SimplexCategory) (i : Fin (a.len+1) × C.V) :
    markedTermEquiv D hD a (markedClass D a (D.polynomialMap hD a (MvPolynomial.X i))) =
      completedVariable p N C a.len i := by
  refine (completedPDEquiv p N C a.len).symm_apply_eq.mpr ?_
  exact (crystallineChartEquiv_variable (fibre p N C) D hD a i).trans
    (toEnvelope_variable p N C a.len i).symm

/-- Paper: Complete Equation (II.3.7.1.7), p. 202. The marked lift is the
`p`-th power of the variable. It differs from the image of the unraised variable. -/
theorem markedTermEquiv_lift (hD : D.IsAdamsDiagonal) (a : SimplexCategory) (i : Fin (a.len+1) × C.V) :
    markedTermEquiv D hD a (markedClass D a (D.lift a i)) =
      completedVariable p N C a.len i ^ p.val := by
  refine (completedPDEquiv p N C a.len).symm_apply_eq.mpr ?_
  refine (crystallineChartEquiv_lift (fibre p N C) D hD a i).trans ?_
  refine Eq.trans ?_ (map_pow (completedPDEquiv p N C a.len) _ _).symm
  exact congrArg (· ^ p.val) (toEnvelope_variable p N C a.len i).symm

/-- On constants from `A` the polynomial structure is the structure over `S`. -/
theorem markedClass_constant (hD : D.IsAdamsDiagonal) (a : SimplexCategory) (x : A) :
    markedClass D a (D.polynomialMap hD a (MvPolynomial.C x)) =
      algebraMap S (markedTerm D a) (ρ (Ideal.Quotient.mk G.I x)) :=
  congrArg (markedClass D a) (hD.choose_spec.1 a x)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. On any polynomial over `A` the identification is
reduction of the coefficients modulo `I`, followed by the map to the PD envelope. -/
theorem markedTermEquiv_polynomial (hD : D.IsAdamsDiagonal) (a : SimplexCategory)
    (P : MvPolynomial (Fin (a.len+1) × C.V) A) :
    markedTermEquiv D hD a (markedClass D a (D.polynomialMap hD a P)) =
      toCompletedPD p N C a.len ((C.pdEnvelope a.len).algebraMap.toRingHom
        (MvPolynomial.map (Ideal.Quotient.mk G.I) P)) := by
  let g : MvPolynomial (Fin (a.len+1) × C.V) A →+* completedPD p N C a.len :=
    (markedTermEquiv D hD a).toRingEquiv.toRingHom.comp
      ((markedClass D a).comp (D.polynomialMap hD a))
  let h : MvPolynomial (Fin (a.len+1) × C.V) A →+* completedPD p N C a.len :=
    (toCompletedPD p N C a.len).comp ((C.pdEnvelope a.len).algebraMap.toRingHom.comp
      (MvPolynomial.map (Ideal.Quotient.mk G.I)))
  suffices g = h from RingHom.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro x
    refine (congrArg (markedTermEquiv D hD a) (markedClass_constant D hD a x)).trans ?_
    refine ((markedTermEquiv D hD a).commutes _).trans ?_
    refine (toCompletedPD_scalar p N C a.len (Ideal.Quotient.mk G.I x)).symm.trans ?_
    refine congrArg (toCompletedPD p N C a.len) ?_
    refine (RingHom.congr_fun (C.pdEnvelope a.len).algebraMap_comp
      (Ideal.Quotient.mk G.I x)).symm.trans ?_
    exact congrArg (C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.map_C _ x).symm
  · intro i
    refine (markedTermEquiv_variable D hD a i).trans ?_
    exact congrArg (fun z => toCompletedPD p N C a.len ((C.pdEnvelope a.len).algebraMap.toRingHom z))
      (MvPolynomial.map_X _ i).symm

/-- The inverse sends the variable of the PD envelope to the unraised variable. -/
theorem markedTermEquiv_symm_variable (hD : D.IsAdamsDiagonal) (a : SimplexCategory)
    (i : Fin (a.len+1) × C.V) :
    (markedTermEquiv D hD a).symm (completedVariable p N C a.len i) =
      markedClass D a (D.polynomialMap hD a (MvPolynomial.X i)) :=
  (markedTermEquiv D hD a).symm_apply_eq.mpr (markedTermEquiv_variable D hD a i).symm

/-- The marked lift is the class of the `p`-th power of the unraised variable. -/
theorem markedClass_lift (hD : D.IsAdamsDiagonal) (a : SimplexCategory) (i : Fin (a.len+1) × C.V) :
    markedClass D a (D.lift a i) =
      markedClass D a (D.polynomialMap hD a (MvPolynomial.X i)) ^ p.val :=
  (markedTermEquiv D hD a).injective ((markedTermEquiv_lift D hD a i).trans
    ((congrArg (· ^ p.val) (markedTermEquiv_variable D hD a i)).symm.trans
      (map_pow (markedTermEquiv D hD a) _ _).symm))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Maps of `S`-algebras from the ordinary completed
envelope to a `p`-complete, `p`-torsion-free algebra are determined by the variables. -/
theorem completedPD_algHom_ext {n : ℕ} (T : CommAlgCat.{u} S)
    (hT : IsAdicComplete (pI T) T) (hr : IsLeftRegular (p.val : T))
    {g h : completedPD p N C n →ₐ[S] T}
    (hx : ∀ i, g (completedVariable p N C n i) = h (completedVariable p N C n i)) : g = h := by
  apply AlgHom.toRingHom_injective
  refine completedPDHom_ext p C n hT hr (fun b => ?_) hx
  have hb : completedPolynomial p C n (MvPolynomial.C b) =
      algebraMap S (completedPD p N C n) (ρ b) :=
    (congrArg (toCompletedPD p N C n)
      (RingHom.congr_fun (C.pdEnvelope n).algebraMap_comp b)).trans (toCompletedPD_scalar p N C n b)
  exact (congrArg g hb).trans ((g.commutes _).trans ((congrArg h hb).trans (h.commutes _)).symm)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The identification is the only homomorphism of
`S`-algebras with the displayed value on the unraised variables. -/
theorem markedTermEquiv_unique (hD : D.IsAdamsDiagonal) (a : SimplexCategory)
    (g : markedTerm D a →ₐ[S] completedPD p N C a.len)
    (hg : ∀ i, g (markedClass D a (D.polynomialMap hD a (MvPolynomial.X i))) =
      completedVariable p N C a.len i) : g = (markedTermEquiv D hD a).toAlgHom := by
  let e := markedTermEquiv D hD a
  have h : g.comp e.symm.toAlgHom = AlgHom.id S _ := by
    refine completedPD_algHom_ext (completedPD p N C a.len)
      (completedPD_complete p C a.len) (completedPD_regular p N C a.len) fun i => ?_
    exact (congrArg g (markedTermEquiv_symm_variable D hD a i)).trans (hg i)
  refine AlgHom.ext fun z => ?_
  exact (congrArg g (e.symm_apply_apply z)).symm.trans (AlgHom.congr_fun h (e z))

end Terms

section Naturality

variable {p N} {i j : DiagonalChart f × SimplexCategory}

/-- The effect of an arrow of charts and simplices on the labels of variables:
restrict the function and move the vertex. -/
@[expose] def movedVariable (g : i ⟶ j) (v : Fin (i.2.len+1) × i.1.V) : Fin (j.2.len+1) × j.1.V :=
  (g.2.toOrderHom v.1,
    ⟨restriction g.1 v.2.val, (show i.1.Refines j.1 from leOfHom g.1).members _ v.2.property⟩)

/-- Paper: Complete Theorem II.3.7.1.2, p. 204. A `B`-algebra map of marked terms lies over the
arrow `g` if it sends each unraised variable to the variable with the moved label. -/
@[expose] def IsMarkedSubstitution
    (D : MarkedDiagram N (Finite.chart N i.1) p) (hD : D.IsAdamsDiagonal)
    (E : MarkedDiagram N (Finite.chart N j.1) p) (hE : E.IsAdamsDiagonal)
    (g : i ⟶ j) (k : D.algebras.obj i.2 ⟶ E.algebras.obj j.2) : Prop :=
  ∀ v, k.hom (D.polynomialMap hD i.2 (MvPolynomial.X v)) =
    E.polynomialMap hE j.2 (MvPolynomial.X (movedVariable g v))

/-- Such a map also sends marked lifts to marked lifts, already before reduction. -/
theorem IsMarkedSubstitution.lift
    (D : MarkedDiagram N (Finite.chart N i.1) p) (hD : D.IsAdamsDiagonal)
    (E : MarkedDiagram N (Finite.chart N j.1) p) (hE : E.IsAdamsDiagonal)
    {g : i ⟶ j} {k : D.algebras.obj i.2 ⟶ E.algebras.obj j.2}
    (hk : IsMarkedSubstitution D hD E hE g k) (v : Fin (i.2.len+1) × i.1.V) :
    k.hom (D.lift i.2 v) = E.lift j.2 (movedVariable g v) := by
  have h₁ : D.lift i.2 v = D.polynomialMap hD i.2 (MvPolynomial.X v) ^ p.val :=
    (hD.choose_spec.2.2.2.1 i.2 v).trans (map_pow (D.polynomialMap hD i.2) _ _)
  have h₂ : E.lift j.2 (movedVariable g v) =
      E.polynomialMap hE j.2 (MvPolynomial.X (movedVariable g v)) ^ p.val :=
    (hE.choose_spec.2.2.2.1 j.2 _).trans (map_pow (E.polynomialMap hE j.2) _ _)
  exact (congrArg k.hom h₁).trans ((map_pow k.hom _ _).trans
    ((congrArg (· ^ p.val) (hk v)).trans h₂.symm))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208, and II.3.7.1.2, p. 204. Naturality of the
identification of terms for every change of chart and every simplex map. The equality is
checked on variables in the completed envelope, which has no `p`-torsion. -/
theorem markedTermEquiv_naturality
    (D : MarkedDiagram N (Finite.chart N i.1) p) (hD : D.IsAdamsDiagonal)
    (E : MarkedDiagram N (Finite.chart N j.1) p) (hE : E.IsAdamsDiagonal)
    (g : i ⟶ j) (k : D.algebras.obj i.2 ⟶ E.algebras.obj j.2)
    (hk : IsMarkedSubstitution D hD E hE g k) (z : markedTerm D i.2) :
    markedTermEquiv E hE j.2 (((cartierFibre IB).map k).hom z) =
      ((completedPDAlgebras p N f).map g).hom (markedTermEquiv D hD i.2 z) := by
  let e := markedTermEquiv D hD i.2
  let e' := markedTermEquiv E hE j.2
  let K : markedTerm D i.2 →ₐ[S] markedTerm E j.2 := ((cartierFibre IB).map k).hom
  let L : completedPD p N i.1 i.2.len →ₐ[S] completedPD p N j.1 j.2.len := completedPDMap p N g
  have h : e'.toAlgHom.comp (K.comp e.symm.toAlgHom) = L := by
    refine completedPD_algHom_ext (completedPD p N j.1 j.2.len)
      (completedPD_complete p j.1 j.2.len) (completedPD_regular p N j.1 j.2.len) fun v => ?_
    refine (congrArg (fun x => e' (K x)) (markedTermEquiv_symm_variable D hD i.2 v)).trans ?_
    refine (congrArg (fun x => e' (markedClass E j.2 x)) (hk v)).trans ?_
    exact (markedTermEquiv_variable E hE j.2 _).trans (completedPDAlgebras_variable p N g v).symm
  exact (congrArg (fun x => e' (K x)) (e.symm_apply_apply z)).symm.trans (AlgHom.congr_fun h (e z))

/-- The same naturality as an equality of arrows of `S`-algebras. -/
theorem markedTermEquiv_square
    (D : MarkedDiagram N (Finite.chart N i.1) p) (hD : D.IsAdamsDiagonal)
    (E : MarkedDiagram N (Finite.chart N j.1) p) (hE : E.IsAdamsDiagonal)
    (g : i ⟶ j) (k : D.algebras.obj i.2 ⟶ E.algebras.obj j.2)
    (hk : IsMarkedSubstitution D hD E hE g k) :
    (cartierFibre IB).map k ≫ (CommAlgCat.isoMk (markedTermEquiv E hE j.2)).hom =
      (CommAlgCat.isoMk (markedTermEquiv D hD i.2)).hom ≫ (completedPDAlgebras p N f).map g :=
  CommAlgCat.hom_ext (AlgHom.ext fun z => markedTermEquiv_naturality D hD E hE g k hk z)

end Naturality

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
