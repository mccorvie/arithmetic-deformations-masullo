module

public import Masullo.Foundations.PrismaticSite.QCrystallineSite
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# The small q-crystalline Čech–Alexander diagram

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Remark 16.16.
The input presentation has only the finite polynomial surjection. Existence
of the universal thickenings is a separate obligation. All operators and the
restriction map are constructed here, with no cohomology comparison assumed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
open scoped PowerSeries TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard

local notation "SmoothZ" => smoothZ.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p) (R : SmoothZ)

/-- Paper: BS Remark 16.16, pp. 112–113. The finite polynomial presentation
before lifting and completing. No global regular sequence is chosen. -/
structure QPresentation where
  n : ℕ
  π : MvPolynomial (Fin n) b.V →ₐ[b.V] (b.V ⊗[ℤ] R.obj)
  onto : Function.Surjective π

variable (t : QPresentation b R)

local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints b) (op R))

/-- The ordinary coordinates in the completed target. -/
@[expose] def QPresentation.coord (j : Fin t.n) : (qTarget b).obj R :=
  AdicCompletion.of (Ideal.span {(p.val : b.V ⊗[ℤ] R.obj)}) (b.V ⊗[ℤ] R.obj)
    (t.π (MvPolynomial.X j))

/-- Paper: BS Remark 16.16, pp. 112–113. Maps from the polynomial lift with
δ(X) = 0 in each of the m+1 blocks, reducing to the given point on all
coordinates. The same point in every block imposes the diagonal relations. -/
structure QLifts (m : SimplexCategory) (E : Tests) where
  x : Fin (m.len + 1) → Fin t.n → E.obj.U.right.obj.carrier
  delta : ∀ i j, DeltaRing.delta p.val (x i j) = 0
  reduce : ∀ i j, Ideal.Quotient.mk E.obj.J (x i j) =
    qPointHom b (R := R) (E := E.obj) E.val (t.coord b R j)

/-- Paper: BS Lemma 16.10(2), p. 110, and Remark 16.16, p. 113.
An envelope represents lifts in the category of *pointed* q-PD tests.
Its residue is precisely T. The universal property determines every arrow,
including degeneracies. -/
structure SmallEnvelope (m : SimplexCategory) where
  test : Tests
  residue : Function.Bijective (qPointHom b (R := R) (E := test.obj) test.val)
  lift : QLifts b R t m test
  universal : ∀ (E : Tests) (y : QLifts b R t m E),
    ∃! f : test ⟶ E, ∀ i j, f.hom.map.right.hom.toRingHom (lift.x i j) = y.x i j

/-- Degreewise existence of the q-PD envelopes for this presentation.
There are no transition maps or assumptions on derived sections in this input. -/
class SmallEnvelopes where
  env : ∀ m, SmallEnvelope b R t m

namespace SmallEnvelopes

variable [s : SmallEnvelopes b R t] {m n l : SimplexCategory}

/-- Reindex lift coordinates along an arbitrary simplex operator. -/
@[expose] def reindex (f : m ⟶ n) : QLifts b R t m (s.env n).test where
  x i := (s.env n).lift.x (f.toOrderHom i)
  delta i := (s.env n).lift.delta (f.toOrderHom i)
  reduce i := (s.env n).lift.reduce (f.toOrderHom i)

/-- The unique map of envelopes induced by reindexing the polynomial blocks. -/
@[expose] def operator (f : m ⟶ n) : (s.env m).test ⟶ (s.env n).test :=
  ((s.env m).universal _ (reindex b R t f)).choose

theorem operator_apply (f : m ⟶ n) (i : Fin (m.len + 1)) (j : Fin t.n) :
    (operator b R t f).hom.map.right.hom.toRingHom ((s.env m).lift.x i j) =
      (s.env n).lift.x (f.toOrderHom i) j :=
  ((s.env m).universal _ (reindex b R t f)).choose_spec.1 i j

/-- Paper: BS Remark 16.16, p. 113. The small diagram in ring variance. -/
@[expose] def tests : SimplexCategory ⥤ Tests where
  obj m := (s.env m).test
  map f := operator b R t f
  map_id m := by
    symm
    apply ((s.env m).universal _ (reindex b R t (𝟙 m))).choose_spec.2
    intro i j
    exact Prism.Hom.id_apply _ _
  map_comp {m n l} f g := by
    symm
    apply ((s.env m).universal _ (reindex b R t (f ≫ g))).choose_spec.2
    intro i j
    let u := (operator b R t f).hom.map.right.hom
    let v := (operator b R t g).hom.map.right.hom
    refine (Prism.Hom.comp_apply v u _).trans ?_
    exact (congrArg v.toRingHom (operator_apply b R t f i j)).trans
      (operator_apply b R t g (f.toOrderHom i) j)

end SmallEnvelopes

/-- Paper: BS Remark 16.16, p. 113. Cosimplicial D-algebra of small envelopes. -/
@[expose] def smallNerve [SmallEnvelopes b R t] : SimplexCategory ⥤ CommAlgCat.{0} b.ring :=
  SmallEnvelopes.tests b R t ⋙ Functor.Elements.π _ ⋙ QTest.forget b ⋙ underAlgebras b.P

/-- Additive totalization, modeled by the right derived limit over Δ.
The simplex category is raised by equivalence to the universe of the site. -/
@[expose] def nerveTotal {D : Type} [CommRing D] (N : SimplexCategory ⥤ CommAlgCat.{0} D) :
    DerivedCategory (ModuleCat.{1} D) :=
  (lowerSections D).obj (diagramSections (AsSmall.down.{0,0,1} ⋙ N ⋙
    forget₂ (CommAlgCat.{0} D) (AlgCat.{0} D) ⋙ forget₂ (AlgCat.{0} D) (ModuleCat.{0} D) ⋙
      ModuleCat.uliftFunctor.{1,0} D ⋙
        ModuleCat.restrictScalars (ULift.ringEquiv (R := D)).toRingHom))

/-- Paper: BS Remark 16.16, pp. 112–113. Restrict the derived sections cone
directly to the small envelopes. No choice of comparison or inverse enters. -/
@[expose] def smallRes [SmallEnvelopes b R t] :
    (qSections b).obj R ⟶ nerveTotal (smallNerve b R t) :=
  (lowerSections b.ring).map (diagramRestriction (qO b R).obj
    (AsSmall.down.{0,0,1} ⋙ SmallEnvelopes.tests b R t ⋙ AsSmall.up ⋙
      (opOpEquivalence (AsSmall.{1} Tests)).inverse))

section Point

/-- The smooth algebra ℤ. -/
@[expose] def integerPoint : SmoothZ :=
  ⟨CommRingCat.of ℤ, inferInstanceAs (Algebra.Smooth ℤ ℤ)⟩

/-- Presentation of the base point by zero coordinates. -/
@[expose] def emptyPresentation : QPresentation b integerPoint where
  n := 0
  π := ((MvPolynomial.isEmptyAlgEquiv b.V (Fin 0)).trans
    (Algebra.TensorProduct.rid ℤ b.V b.V).symm).toAlgHom
  onto := ((MvPolynomial.isEmptyAlgEquiv b.V (Fin 0)).trans
    (Algebra.TensorProduct.rid ℤ b.V b.V).symm).surjective

/-- The fixed quotient identification for the base test. -/
@[expose] def QBase.quotient : b.V ≃+* b.P.obj.carrier ⧸ b.H :=
  (RingHom.quotientKerEquivOfSurjective b.onto).symm.trans (Ideal.quotEquivOfEq b.kernel)

/-- A q-PD base defines its own test. -/
@[expose] def QBase.selfTest : QTest b where
  U := Under.mk (𝟙 b.P)
  J := b.H
  pair := by
    change IsQPD b.P ((Prism.Hom.id b.P.obj.prism) b.q) b.H
    rw [Prism.Hom.id_apply]
    exact b.pair
  over := fun x hx => by
    change (Prism.Hom.id b.P.obj.prism) x ∈ b.H
    rwa [Prism.Hom.id_apply]
  scalar := b.quotient.toRingHom
  scalar_reduce x := by
    change b.quotient (b.reduce x) =
      Ideal.Quotient.mk b.H ((Prism.Hom.id b.P.obj.prism) x)
    rw [Prism.Hom.id_apply, QBase.quotient, RingEquiv.trans_apply,
      RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.quotEquivOfEq_mk]

variable [IsAdicComplete (Ideal.span {(p.val : b.V)}) b.V]

/-- Completion of V ⊗ ℤ identifies with the complete residue ring. -/
@[expose] def integerTargetEquiv : (qTarget b).obj integerPoint ≃ₐ[b.V] b.V :=
  (AdicCompletion.congrₐ (I := Ideal.span {(p.val : b.V ⊗[ℤ] ℤ)})
    (I' := Ideal.span {(p.val : b.V)}) (Algebra.TensorProduct.rid ℤ b.V b.V)
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans
      (AdicCompletion.ofAlgEquiv _).symm

/-- The point of the base test corresponding to the identity of V. -/
@[expose] def integerTest : ((qPoints b).obj (op integerPoint)).Elements :=
  ((qPoints b).obj (op integerPoint)).elementsMk b.selfTest
    (CommAlgCat.ofHom (X := (qTarget b).obj integerPoint)
      (Y := QTest.residue b b.selfTest)
      ((Algebra.ofId b.V (QTest.residue b b.selfTest)).comp (integerTargetEquiv b).toAlgHom))

theorem integerPoint_unique (E : QTest b)
    (x y : ((qPoints b).obj (op integerPoint)).obj E) : x = y := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  obtain ⟨v, rfl⟩ := (integerTargetEquiv b).symm.surjective z
  have h : (integerTargetEquiv b).symm v =
      algebraMap b.V ((qTarget b).obj integerPoint) v :=
    (integerTargetEquiv b).symm.commutes v
  rw [h]
  exact ((qPointHom b (R := integerPoint) (E := E) x).commutes v).trans
    ((qPointHom b (R := integerPoint) (E := E) y).commutes v).symm

/-- On the integer point the universal envelope is the base in every degree. -/
@[expose, instance_reducible] def integerEnvelopes :
    SmallEnvelopes b integerPoint (emptyPresentation b) where
  env _ :=
    { test := integerTest b
      residue := b.quotient.bijective.comp (integerTargetEquiv b).bijective
      lift := { x := fun _ j => Fin.elim0 j
                delta := fun _ j => Fin.elim0 j
                reduce := fun _ j => Fin.elim0 j }
      universal := by
        intro E _
        let f : b.selfTest ⟶ E.obj :=
          ⟨Under.homMk E.obj.U.hom (Category.id_comp _), E.obj.over⟩
        refine ⟨⟨f, integerPoint_unique b E.obj _ _⟩, fun _ j => Fin.elim0 j, ?_⟩
        intro g _
        apply Functor.Elements.Hom.ext
        apply QTest.Hom.ext
        exact Under.mkIdInitial.hom_ext _ _ }

/-- With no variables the envelope diagram is constant, including the
degeneracies and cofaces. -/
theorem integerTests_constant :
    let _ := integerEnvelopes b
    SmallEnvelopes.tests b integerPoint (emptyPresentation b) =
      (Functor.const SimplexCategory).obj (integerTest b) := by
  dsimp only
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  apply Functor.Elements.Hom.ext
  apply QTest.Hom.ext
  exact Under.mkIdInitial.hom_ext _ _

theorem integerNerve_constant :
    let _ := integerEnvelopes b
    smallNerve b integerPoint (emptyPresentation b) =
      (Functor.const SimplexCategory).obj ((underAlgebras b.P).obj b.selfTest.U) := by
  dsimp only
  unfold smallNerve
  erw [integerTests_constant b]
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  exact ((Functor.Elements.π _ ⋙ QTest.forget b ⋙ underAlgebras b.P).map_id
    (integerTest b)).trans (by
      let Z := (underAlgebras b.P).obj b.selfTest.U
      change 𝟙 Z = 𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z
      rw [Category.id_comp, Category.id_comp])

/-- Joint non-vacuity at the Taylor base. The completed target is nonzero,
all envelopes exist, and the degreewise rings really are the base ring. -/
theorem taylor_empty_nerve (p : Nat.Primes) [Fact p.val.Prime] :
    let a := QBase.taylor p
    Nontrivial ((qTarget a).obj integerPoint) ∧
    ∃ _s : SmallEnvelopes a integerPoint (emptyPresentation a),
      smallNerve a integerPoint (emptyPresentation a) =
        (Functor.const SimplexCategory).obj ((underAlgebras a.P).obj a.selfTest.U) := by
  let a := QBase.taylor p
  have : IsAdicComplete (Ideal.span {(p.val : a.V)}) a.V :=
    inferInstanceAs (IsAdicComplete (Ideal.span {(p.val : ℤ_[p.val])}) ℤ_[p.val])
  have : Nontrivial a.V := inferInstanceAs (Nontrivial ℤ_[p.val])
  exact ⟨(integerTargetEquiv a).surjective.nontrivial, integerEnvelopes a, integerNerve_constant a⟩

end Point

end Masullo.Foundations.PrismaticSite
