module

public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Base
public import Masullo.Foundations.PrismaticSite.QCrystallineNerve
import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Rank_Imports

/-! # The degree-zero pointed q-PD envelope over an arbitrary receiving test -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory TauCeti Masullo.Foundations.PrismaticSite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open Ch ChToric
local instance instPrimeSmallRank (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ}
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "qT(" T ")" => qElt p B(T)

section DegreeZero

open Opposite
open scoped TensorProduct
variable (b : QBase p) (a : Fin d → b.P.obj.carrier)

private def presentation : QPresentation b integerPoint where
  n := d
  π := (Algebra.TensorProduct.rid ℤ b.V b.V).symm.toAlgHom.comp
    (MvPolynomial.aeval fun i => b.reduce (a i))
  onto := by
    intro z
    obtain ⟨v,rfl⟩ := (Algebra.TensorProduct.rid ℤ b.V b.V).symm.surjective z
    exact ⟨MvPolynomial.C v, congrArg (Algebra.TensorProduct.rid ℤ b.V b.V).symm
      (MvPolynomial.aeval_C _ _)⟩

local notation "Pts" => Functor.Elements (Functor.obj (qPoints b) (op integerPoint))

private theorem coordinate (E : Pts) (i : Fin d) :
    qPointHom b (R := integerPoint) (E := E.obj) E.val
      ((presentation b a).coord b integerPoint i) =
    Ideal.Quotient.mk E.obj.J (E.obj.U.hom.hom.toRingHom (a i)) := by
  have h : (presentation b a).coord b integerPoint i =
      algebraMap b.V ((qTarget b).obj integerPoint) (b.reduce (a i)) := by
    change AdicCompletion.of (Ideal.span {(p.val : b.V ⊗[ℤ] ℤ)}) (b.V ⊗[ℤ] ℤ)
      ((Algebra.TensorProduct.rid ℤ b.V b.V).symm
        (MvPolynomial.aeval (fun j => b.reduce (a j)) (MvPolynomial.X i))) = _
    rw [MvPolynomial.aeval_X, show (Algebra.TensorProduct.rid ℤ b.V b.V).symm (b.reduce (a i)) =
      algebraMap b.V (b.V ⊗[ℤ] ℤ) (b.reduce (a i)) from
        (Algebra.TensorProduct.rid ℤ b.V b.V).symm.commutes _]
    rfl
  rw [h, AlgHom.commutes]
  exact E.obj.scalar_reduce _

variable [IsAdicComplete (Ideal.span {(p.val : b.V)}) b.V]

private def pointed (E : QTest b) : Pts :=
  ((qPoints b).obj (op integerPoint)).elementsMk E
    (CommAlgCat.ofHom (X := (qTarget b).obj integerPoint) (Y := QTest.residue b E)
      ((Algebra.ofId b.V (QTest.residue b E)).comp (integerTargetEquiv b).toAlgHom))

private theorem scalar_bijective (E : Pts)
    (he : Function.Bijective (qPointHom b (R := integerPoint) (E := E.obj) E.val)) :
    Function.Bijective E.obj.scalar := by
  have h : (fun x => qPointHom b (R := integerPoint) (E := E.obj) E.val
      ((integerTargetEquiv b).symm x)) = E.obj.scalar := by
    funext x
    rw [show (integerTargetEquiv b).symm x = algebraMap b.V _ x from
      (integerTargetEquiv b).symm.commutes x, AlgHom.commutes]
    rfl
  exact h ▸ he.comp (integerTargetEquiv b).symm.bijective

private theorem universal_rank (hp : IsLeftRegular (p.val : b.V)) :
    ∃ (E : QTest b) (x : Fin d → E.U.right.obj.carrier),
      Function.Bijective E.scalar ∧ (∀ i, DeltaRing.delta p.val (x i) = 0) ∧
      (∀ i, x i - E.U.hom.hom.toRingHom (a i) ∈ E.J) ∧
      ∀ (V : QTest b) (y : Fin d → V.U.right.obj.carrier),
      (∀ i, DeltaRing.delta p.val (y i) = 0) →
      (∀ i, y i - V.U.hom.hom.toRingHom (a i) ∈ V.J) →
      ∃! u : E ⟶ V, ∀ i, u.map.right.hom.toRingHom (x i) = y i := by
  obtain ⟨s⟩ := bs_16_10_smallEnvelopes_integerPoint b hp inferInstance (presentation b a)
  let E := s.env ⟨0⟩
  refine ⟨E.test.obj, E.lift.x 0, scalar_bijective b E.test E.residue, E.lift.delta 0,
    fun i => Ideal.Quotient.eq.mp ((E.lift.reduce 0 i).trans (coordinate b a E.test i)), ?_⟩
  intro V y hd hy
  let l : QLifts b integerPoint (presentation b a) ⟨0⟩ (pointed b V) :=
    { x := fun _ => y
      delta := fun _ => hd
      reduce := fun _ i => (Ideal.Quotient.eq.mpr (hy i)).trans (coordinate b a (pointed b V) i).symm }
  obtain ⟨u,hu,uniq⟩ := E.universal (pointed b V) l
  refine ⟨u.hom,hu 0,fun v hv => ?_⟩
  let w : E.test ⟶ pointed b V := ⟨v,integerPoint_unique b V _ _⟩
  have hw : w = u := uniq w fun i j => by
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]
    exact hv j
  exact congrArg Functor.Elements.Hom.hom hw

end DegreeZero

section Transfer

variable {T : ChTest p R} {Y : Test p R} (E : QTest (qBaseOfChTest T)) (v : T.obj ⟶ Y)

private theorem under_eq (u : E ⟶ relativeTest (T := T) v) :
    (u.map.right.hom.toRingHom.comp E.U.hom.hom.toRingHom) = ρ(v) := by
  refine (Prism.Hom.comp_toRingHom u.map.right.hom E.U.hom.hom).symm.trans ?_
  exact congrArg (fun f : (qBaseOfChTest T).P ⟶ (relativeTest (T := T) v).U.right =>
    f.hom.toRingHom) (Under.w u.map)

private def arrowPrism {X : Test p R} (u : X ⟶ Y) : prismOfTest X ⟶ prismOfTest Y := by
  let := Y.pair.delta
  let := X.pair.delta
  let φ : Prism.Hom X.pair.prism Y.pair.prism :=
    ⟨ρ(u),⟨u.hom.map_delta⟩, by
      rw [X.pair.prism_ideal, Y.pair.prism_ideal, Ideal.map_span, Set.image_singleton,
        QCrys.map_qInteger, show ρ(u) (qT(X)) = qT(Y) from u.hom.map.hom.commutes _]⟩
  exact ObjectProperty.homMk φ

private def restrictArrow (u : fromRelative E ⟶ Y) (hu : inclusion E ≫ u = v) :
    E ⟶ relativeTest (T := T) v := by
  let ψ : E.U.right ⟶ (relativeTest (T := T) v).U.right := arrowPrism u
  have hψ : E.U.hom ≫ ψ = (relativeTest (T := T) v).U.hom := by
    apply ObjectProperty.hom_ext
    apply Prism.Hom.ext
    refine (Prism.Hom.comp_toRingHom ψ.hom E.U.hom.hom).trans ?_
    exact congrArg (fun w : T.obj ⟶ Y => ρ(w)) hu
  exact ⟨Under.homMk ψ hψ,u.hom.map_ideal⟩

private theorem transfer (x : Fin d → E.U.right.obj.carrier) (y : Fin d → B(Y))
    (h : ∃! u : E ⟶ relativeTest (T := T) v,
      ∀ i, u.map.right.hom.toRingHom (x i) = y i) :
    ∃! u : fromRelative E ⟶ Y, inclusion E ≫ u = v ∧ ∀ i, ρ(u) (x i) = y i := by
  obtain ⟨u,hu,uniq⟩ := h
  let g := arrowOver (T := T) (inclusion E) v u.map.right.hom.toRingHom
    u.map.right.hom.isDeltaMap.map_delta u.ideal_le (under_eq E v u)
  refine ⟨g,⟨arrow_inj (under_eq E v u),hu⟩,?_⟩
  rintro w ⟨hw,hx⟩
  apply arrow_inj
  exact congrArg (fun r : E ⟶ relativeTest (T := T) v => r.map.right.hom.toRingHom)
    (uniq (restrictArrow E v w hw) hx)

end Transfer

/-- The pointed envelope of rank-one lifts of the prescribed residues. -/
structure RankEnvelope (T : ChTest p R) (a : Fin d → B(T.obj)) where
  U : Test p R
  residue : Function.Bijective U.point
  base : T.obj ⟶ U
  x : Fin d → B(U)
  rank : ∀ i, U.pair.delta.delta (x i) = 0
  mem : ∀ i, x i - ρ(base) (a i) ∈ U.pair.ideal
  universal : ∀ (V : Test p R) (v : T.obj ⟶ V) (y : Fin d → B(V)),
    (∀ i, V.pair.delta.delta (y i) = 0) →
    (∀ i, y i - ρ(v) (a i) ∈ V.pair.ideal) →
    ∃! u : U ⟶ V, base ≫ u = v ∧ ∀ i, ρ(u) (x i) = y i

/-- Paper: BS Lemma 16.10(2), p. 110. Constructive small-envelope proof at
the integer point with one block of d generators (standard axioms only). -/
theorem rank_exists (T : ChTest p R) (F : ZFrame d R) (a : Fin d → B(T.obj)) :
    Nonempty (RankEnvelope T a) := by
  have := residue_complete T
  obtain ⟨E,x,he,hd,hm,hu⟩ := universal_rank (qBaseOfChTest T) a (residue_regular T F)
  refine ⟨fromRelative E,he.comp T.property,inclusion E,x,hd,hm,?_⟩
  intro V v y hδ hy
  exact transfer E v x y (hu (relativeTest (T := T) v) y hδ hy)

end Masullo.ADII.Scholze.PComplete.ChEnvelope
