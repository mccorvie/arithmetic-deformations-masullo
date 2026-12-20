module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Site
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Chart

/-!
# The Witt target of the coordinate comparison

The Witt identification, the kernel of θ, the point and the actions are
part of the chart input. The arrow out of the envelope is constructed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Opposite TauCeti Masullo.ADI.Scholze PeriodChart
open scoped NormedField Valued Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) {R : smoothZ.FullSubcategory}

local instance wittBaseNonunit :
    Fact ¬ IsUnit (p.val : Masullo.ADII.Scholze.valuationRing c.C) := c.nonunit

local notation "b" => QBase.period c

local instance instWittTowerNonunit (T : (perfectoidTowers c R).FullSubcategory) :
    Fact ¬ IsUnit (p.val : T.obj.T) := ⟨T.property.nonunit⟩

local instance instWittTowerComplete (T : (perfectoidTowers c R).FullSubcategory) :
    IsAdicComplete (Ideal.span {(p.val : T.obj.T)}) T.obj.T := T.obj.complete

local notation "W(" U ")" => WittVector p.val (PreTilt (AffinoidTower.T (ObjectProperty.FullSubcategory.obj U)) p.val)

/-- Paper: BS Theorem 17.2, pp. 118–119. Data required to apply the
coordinate calculation on a very small affine. In particular the actions
on the Witt vectors must come from actual automorphisms of the tower. -/
structure WittChart (R : smoothZ.FullSubcategory) where
  t : QPresentation b R
  unit : ∀ i, IsUnit (t.coord b R i)
  envelope : SmallEnvelope b R t ⦋0⦌
  T : (perfectoidTowers c R).FullSubcategory
  E : ((qPoints b).obj (op R)).Elements
  w : E.obj.U.right.obj.carrier ≃+* W(T)
  base : ∀ x, w (E.obj.U.hom.hom.toRingHom x) =
    WittVector.map (PreTilt.map p.val (algebraMap (Masullo.ADII.Scholze.valuationRing c.C) T.obj.T)) x
  phi : ∀ x, w (DeltaRing.frobenius p.val E.obj.U.right.obj.carrier x) =
    WittVector.frobenius (w x)
  kernel : ∀ x, x ∈ E.obj.J ↔ WittVector.fontaineTheta T.obj.T p.val (w x) = 0
  point : ∀ x z, Ideal.Quotient.mk E.obj.J x =
    qPointHom b (R := R) (E := E.obj) E.val z →
      WittVector.fontaineTheta T.obj.T p.val (w x) = T.obj.point z
  y : QLifts b R t ⦋0⦌ E
  teich : ∀ i s, ∃ a, w (y.x i s) = WittVector.teichmuller p.val a
  action : Fin t.n → (T ≅ T)
  σ : Fin t.n → (E ⟶ E)
  wittAction : ∀ s x, w ((σ s).hom.map.right.hom.toRingHom x) =
    WittVector.map (PreTilt.map p.val (action s).hom.hom.map.hom.toRingHom) (w x)
  comm : ∀ i j, σ i ≫ σ j = σ j ≫ σ i
  scaling : ∀ s i j, (σ s).hom.map.right.hom.toRingHom (y.x i j) = (scale y s).x i j

namespace WittChart
variable {c} (X : WittChart c R)

/-- Paper: BS Theorem 17.2, p. 119. The two models on a chart. -/
@[expose] def source := (decalage b).obj
  (koszul _ (difference_comm (gamma X.envelope) (gamma_comm X.envelope)))

/-- The décalaged Koszul cochains of the tower action on the Witt ring. -/
@[expose] def target := (decalage b).obj (koszul _ (difference_comm X.σ X.comm))

/-- The coefficient map applied on all exterior components. -/
@[expose] def comparison : X.source ⟶ X.target :=
  localPeriodMap X.envelope X.y X.σ X.comm X.scaling

theorem comparison_coordinate (i j) :
    WittVector.fontaineTheta X.T.obj.T p.val
      (X.w ((muZero X.envelope X.y).hom.map.right.hom.toRingHom (X.envelope.lift.x i j))) =
      X.T.obj.point (X.t.coord b R j) := by
  rw [muZero_apply]
  exact X.point _ _ (X.y.reduce i j)

theorem comparison_phi (x : X.envelope.test.obj.U.right.obj.carrier) :
    X.w ((muZero X.envelope X.y).hom.map.right.hom.toRingHom
      (DeltaRing.frobenius p.val X.envelope.test.obj.U.right.obj.carrier x)) =
      WittVector.frobenius (X.w ((muZero X.envelope X.y).hom.map.right.hom.toRingHom x)) := by
  rw [muZero_frobenius, X.phi]

end WittChart

theorem QBase.quotient_reduce (a : QBase p) (x : a.P.obj.carrier) :
    a.quotient (a.reduce x) = Ideal.Quotient.mk a.H x := by
  rw [QBase.quotient, RingEquiv.trans_apply,
    RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.quotEquivOfEq_mk]

/-- All the hypotheses hold together for the chart with no variables.
Its completed tower has integral ring 𝒪 and its Witt map is the identity. -/
@[expose] def integerWittChart : WittChart c integerPoint := by
  let : IsAdicComplete (Ideal.span {(p.val : (QBase.period c).V)}) (QBase.period c).V := c.adic
  refine {
    t := emptyPresentation b
    unit := fun i => Fin.elim0 i
    envelope := (integerEnvelopes b).env ⦋0⦌
    T := pointTower c
    E := integerTest b
    w := RingEquiv.refl _
    base := ?_
    phi := ?_
    kernel := ?_
    point := ?_
    y := ((integerEnvelopes b).env ⦋0⦌).lift
    teich := fun _ i => Fin.elim0 i
    action := fun i => Fin.elim0 i
    σ := fun i => Fin.elim0 i
    wittAction := fun i => Fin.elim0 i
    comm := fun i => Fin.elim0 i
    scaling := fun i => Fin.elim0 i }
  · intro x
    change (Prism.Hom.id (QBase.period c).P.obj.prism) x =
      WittVector.map (PreTilt.map p.val (RingHom.id (Masullo.ADII.Scholze.valuationRing c.C))) x
    rw [Prism.Hom.id_apply, PreTilt.map_id]
    rfl
  · intro x
    exact DFunLike.congr_fun
      (TauCeti.frobenius_wittVector (p := p.val)
        (k := PreTilt (Masullo.ADII.Scholze.valuationRing c.C) p.val)) x
  · intro x
    change x ∈ (QBase.period c).H ↔ (QBase.period c).reduce x = 0
    rw [← (QBase.period c).kernel]
    exact RingHom.mem_ker
  · intro x z h
    change Ideal.Quotient.mk (QBase.period c).H x =
      (QBase.period c).quotient (integerTargetEquiv b z) at h
    apply (QBase.period c).quotient.injective
    exact (QBase.quotient_reduce b x).trans h

end Masullo.Foundations.PrismaticSite
