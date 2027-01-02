module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SiteCech
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.CechPair
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Complete Theorem II.3.8.2.1, display (II.3.8.2.4), p. 208, and BS Theorem 1.8(5), p. 4.
The canonical base-change map of prismatic cohomology between crystalline prisms is invertible
after derived completion, for the formal target of every smooth affine scheme. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CanonicalRawBC

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite PrismaticPoints SiteCech CechCochains
open SectionModels DerivedCriterion
attribute [local instance] HasDerivedCategory.standard

universe u

/-- A functor inverts one side of a square with two invertible sides as soon as it inverts
the opposite side. -/
private theorem isIso_square {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {A A' B B' : C}
    {a : A ⟶ B} (b : B ≅ B') (c : A ≅ A') {d : A' ⟶ B'} (h : a ≫ b.hom = c.hom ≫ d)
    (hd : IsIso (G.map d)) : IsIso (G.map a) := by
  rw [(Iso.eq_comp_inv b).mpr h, G.map_comp, G.map_comp]
  infer_instance

section Targets

variable {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l}

/-- The formal target of an isomorphism of schemes over the residue base. -/
private def targetIso {Z W : Scheme.{u}}
    {g : Z ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))}
    {h : W ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))}
    (e : Over.mk g ≅ Over.mk h) :
    PadicFormalTarget.ofScheme P g ≅ PadicFormalTarget.ofScheme P h :=
  let m {Z W : Over (Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)))} (k : Z ⟶ W) :
      PadicFormalTarget.ofScheme P Z.hom ⟶ PadicFormalTarget.ofScheme P W.hom :=
    { app n := ((Over.pullback (baseMap P n)).map k).left
      over n := Over.w ((Over.pullback (baseMap P n)).map k)
      naturality n := by
        apply pullback.hom_ext
        · simp only [PadicFormalTarget.ofScheme, Over.pullback_map_left, Category.assoc,
            pullback.lift_fst, pullback.lift_fst_assoc]
        · simp only [PadicFormalTarget.ofScheme, Over.pullback_map_left, Category.assoc,
            pullback.lift_snd, pullback.lift_snd_assoc] }
  { hom := m e.hom
    inv := m e.inv
    hom_inv_id := PadicFormalTarget.Hom.ext (funext fun n => congrArg CommaMorphism.left
      ((Over.pullback (baseMap P n)).mapIso e).hom_inv_id)
    inv_hom_id := PadicFormalTarget.Hom.ext (funext fun n => congrArg CommaMorphism.left
      ((Over.pullback (baseMap P n)).mapIso e).inv_hom_id) }

variable (f : P ⟶ Q) [(Under.map f).op.IsCocontinuous (testTopology Q) (testTopology P)]

/-- Completed base change is invertible on isomorphic targets simultaneously. -/
private theorem transport {X Y : PadicFormalTarget P} (e : X ≅ Y)
    (h : IsIso ((complete Q).map (rawBC f X))) : IsIso ((complete Q).map (rawBC f Y)) := by
  have h₁ : IsIso (deltaPullback P e.hom) := ((deltaFunctor P).mapIso e.op).isIso_hom
  have h₂ : IsIso (deltaPullback Q (bcMap f e.hom)) :=
    ((deltaFunctor Q).mapIso ((bcFunctor f).mapIso e).op).isIso_hom
  exact isIso_square (complete Q) (asIso (deltaPullback Q (bcMap f e.hom)))
    ((ext f).mapIso (asIso (deltaPullback P e.hom))) (rawBC_naturality f e.hom).symm h

/-- An affine scheme smooth over an affine base is the spectrum of a smooth algebra. -/
private theorem presentation {T : Type u} [CommRing T] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (CommRingCat.of T)) [Smooth g] [IsAffine Z] :
    ∃ (R : CommAlgCat.{u} T), Algebra.Smooth T R ∧
      Nonempty (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap T R))) ≅ Over.mk g) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ g)
  let : Algebra T Γ(Z, ⊤) := φ.hom.toAlgebra
  have h : φ.hom.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp (by
    rw [hφ]; infer_instance)
  exact ⟨CommAlgCat.of T Γ(Z, ⊤), h, ⟨Over.isoMk Z.isoSpec.symm hφ.symm⟩⟩

/-- Over a crystalline prism a smooth affine formal target comes from a smooth affine scheme. -/
private theorem affine_target (hP : P.obj.prism.IsCrystalline) (X : PadicFormalTarget P)
    (hs : SmoothPadic P X) (ha : AffinePadic P X) :
    ∃ (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (_ : Smooth (Spec.map (CommRingCat.ofHom
        (algebraMap (P.obj.carrier ⧸ P.obj.prism.ideal) R)))),
      Nonempty (PadicFormalTarget.ofScheme P
        (Spec.map (CommRingCat.ofHom (algebraMap (P.obj.carrier ⧸ P.obj.prism.ideal) R))) ≅ X) := by
  obtain ⟨R, _, ⟨i⟩⟩ := ha
  refine ⟨R, ?_, ⟨i.symm⟩⟩
  let s := Spec.map (CommRingCat.ofHom (algebraMap (P.obj.carrier ⧸ P.obj.prism.ideal) R))
  have hp : (l : P.obj.carrier ⧸ P.obj.prism.ideal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P.obj.prism.ideal)]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [P.obj.prism.isCrystalline_iff.mp hP]
    exact Ideal.mem_span_singleton_self _
  have hb : IsIso (baseMap P 0) := by
    have hz : (Ideal.span {(l : P.obj.carrier ⧸ P.obj.prism.ideal)}) ^ (0 + 1) = ⊥ := by
      rw [zero_add, pow_one, hp, Ideal.span_singleton_zero]
    have hi : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk
        ((Ideal.span {(l : P.obj.carrier ⧸ P.obj.prism.ideal)}) ^ (0 + 1)))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.mk_ker.trans hz),
          Ideal.Quotient.mk_surjective⟩
    exact inferInstanceAs (IsIso (Spec.map _))
  have hi : IsIso (i.inv.app 0) := ⟨i.hom.app 0,
    congrArg (fun k => PadicFormalTarget.Hom.app k 0) i.inv_hom_id,
    congrArg (fun k => PadicFormalTarget.Hom.app k 0) i.hom_inv_id⟩
  have h₀ : Smooth (pullback.snd s (baseMap P 0)) := by
    have e : i.inv.app 0 ≫ X.proj 0 = pullback.snd s (baseMap P 0) := i.inv.over 0
    rw [← e]
    have h₁ : Smooth (i.inv.app 0) := inferInstance
    exact @smooth_comp _ _ (i.inv.app 0) _ (X.proj 0) h₁ (hs.1 0)
  have e : s = inv (pullback.fst s (baseMap P 0)) ≫ pullback.snd s (baseMap P 0) ≫ baseMap P 0 := by
    rw [← pullback.condition, IsIso.inv_hom_id_assoc]
  change Smooth s
  rw [e]
  infer_instance

end Targets

variable {p : Nat.Primes} [Fact p.val.Prime] {P Q : BP.{u} p.val}

section Transpose

variable {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
  {Y : CommAlgCat.{u} (Q.obj.carrier ⧸ Q.obj.prism.ideal)} {f : P ⟶ Q} {u : R →+* Y}

/-- Paper: Complete Theorem II.3.8.2.1, display (II.3.8.2.4), p. 208, and BS Theorem 1.8(5),
p. 4. Under the chosen isomorphisms, the base-change map before completion is the transpose
of the map of Čech–Alexander cochains. -/
theorem rawBC_cech (hu : IsTwist f u)
    (hP : P.obj.prism.ideal = Ideal.span {(p.val : P.obj.carrier)})
    (hQ : Q.obj.prism.ideal = Ideal.span {(p.val : Q.obj.carrier)})
    {E : RelativeCech p R} {E' : RelativeCech p Y} (j : Lift f u E E') :
    letI := instCocontinuous_of_bs_3_12 f
    rawBC f (target P R) ≫ (twistCochains hu hQ E').hom =
      (ext f).map (siteCochains hP E).hom ≫ derivedTranspose f.hom.toRingHom
        (extendAfter (SiteSquare.res f.hom.toRingHom)
          (cechMap f.hom.toRingHom j.map j.base j.natural)) := by
  let := instCocontinuous_of_bs_3_12 f
  refine ((extAdj f).homEquiv_naturality_right_symm _ _).symm.trans ?_
  refine (congrArg ((extAdj f).homEquiv _ _).symm (restrictDelta_cech hu hP hQ j)).trans ?_
  exact (extAdj f).homEquiv_naturality_left_symm _ _

end Transpose

/-- Paper: Complete Theorem II.3.8.2.1, display (II.3.8.2.4), p. 208, and BS Theorem 1.8(5),
p. 4. For a map f of crystalline prisms and the formal target of a smooth affine scheme, the
canonical base-change map becomes an isomorphism after derived completion. No flatness of f is
assumed. -/
theorem rawBC_crystalline_isIso (f : P ⟶ Q) (hP : P.obj.prism.IsCrystalline)
    (hQ : Q.obj.prism.IsCrystalline) {Z : Scheme.{u}}
    (g : Z ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))) [Smooth g] [IsAffine Z] :
    letI := instCocontinuous_of_bs_3_12 f
    IsIso ((complete Q).map (rawBC f (PadicFormalTarget.ofScheme P g))) := by
  let := instCocontinuous_of_bs_3_12 f
  obtain ⟨R, hR, ⟨e⟩⟩ := presentation g
  refine transport f (targetIso e) ?_
  have hP' := P.obj.prism.isCrystalline_iff.mp hP
  have hQ' := Q.obj.prism.isCrystalline_iff.mp hQ
  obtain ⟨Y, u, hu, E, E', j, h⟩ := CechPair.exists_pair f hP hQ R
  have ha : Ideal.span (Set.range (generators Q)) = Ideal.span {(p.val : Q.obj.carrier)} := by
    rw [span_generators, hQ', sup_idem]
  have hc := completion_isIso (generators Q) (p.val : Q.obj.carrier) ha _ h
  exact isIso_square (complete Q) (twistCochains hu hQ' E')
    ((ext f).mapIso (siteCochains hP' E)) (rawBC_cech hu hP' hQ' j) hc

/-- Paper: Complete Theorem II.3.8.2.1, display (II.3.8.2.4), p. 208, and BS Theorem 1.8(5),
p. 4. The base-change theorem for every smooth affine formal target, along a map of crystalline
prisms, with the hypotheses of the statement used in the literature. -/
theorem rawBC_smoothAffine_isIso (f : P ⟶ Q) (hP : P.obj.prism.IsCrystalline)
    (hQ : Q.obj.prism.IsCrystalline)
    [(Under.map f).op.IsCocontinuous (testTopology Q) (testTopology P)]
    (X : PadicFormalTarget P) (hs : SmoothPadic P X) (ha : AffinePadic P X) :
    IsIso ((complete Q).map (rawBC f X)) := by
  obtain ⟨R, hR, ⟨i⟩⟩ := affine_target hP X hs ha
  exact transport f i (rawBC_crystalline_isIso f hP hQ _)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 7), display (II.3.8.2.4), p. 208, and BS
Theorem 1.8(5), p. 4. For every bounded crystalline prism Q and every smooth affine scheme Z
over its residue ring, the canonical Frobenius base-change map of prismatic cohomology becomes
an isomorphism after derived completion. No flatness of Frobenius is assumed. -/
theorem rawBC_crysEnd_isIso (Q : BP.{u} p.val) (hQ : Q.obj.prism.IsCrystalline) {Z : Scheme.{u}}
    (g : Z ⟶ Spec (CommRingCat.of (Q.obj.carrier ⧸ Q.obj.prism.ideal))) [Smooth g] [IsAffine Z] :
    letI := instCocontinuous_of_bs_3_12 (crysEnd Q hQ)
    IsIso ((complete Q).map (rawBC (crysEnd Q hQ) (PadicFormalTarget.ofScheme Q g))) :=
  rawBC_crystalline_isIso (crysEnd Q hQ) hQ hQ g

end Masullo.ADIV.PrimeComparison.CanonicalRawBC
