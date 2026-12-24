module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Sequence
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension
public import Mathlib.Algebra.Category.Ring.Basic

/-!
# The enlarged Kummer tower as input to the pro-étale site

Paper: Theorem I.3.5.3.1, p. 102 (BMS §5.2 and Theorem 14.1).
The diagram on rings uses the actual transition maps of the enlarged tower.
For an analytic realization we require identification of its sections as a
diagram, the finite étale criterion on those charts and point surjectivity.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite

universe v u u' w

open Ideal KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

/-- The direct system of finite generic covers, on coordinate rings. -/
@[expose] def kummerRings : ℕ ⥤ CommRingCat.{0} where
  obj n := CommRingCat.of Kn(p.val, c, b, U, n)
  map {m n} f := CommRingCat.ofHom (transitionK c b U m n (leOfHom f))
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun x => (directed c b U).map_self x)
  map_comp f g := CommRingCat.hom_ext (RingHom.ext fun x =>
    ((directed c b U).map_map (leOfHom f) (leOfHom g) x).symm)

/-- The cocone defining the generic limit before passing to integral elements. -/
@[expose] def kummerCocone : Cocone (kummerRings c b U) where
  pt := CommRingCat.of (GenericLimit c b U)
  ι :=
    { app := fun n => CommRingCat.ofHom (intoK c b U n)
      naturality := fun _ _ f => CommRingCat.hom_ext (RingHom.ext fun x =>
        intoK_transition c b U (leOfHom f) x) }

/-- The colimit in commutative rings is the tower's existing generic limit. -/
def kummerColimit : IsColimit (kummerCocone c b U) where
  desc s := CommRingCat.ofHom (descK c b U (fun n => (s.ι.app n).hom)
    (fun _ _ h x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (s.w (homOfLE h))) x))
  fac s n := CommRingCat.hom_ext (RingHom.ext fun x =>
    descK_into c b U (T := s.pt) (fun i => (s.ι.app i).hom)
      (fun _ _ l y => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (s.w (homOfLE l))) y) n x)
  uniq s m h := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨n, x, rfl⟩ := exists_stage c b U x
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (h n)) x).trans
      (descK_into c b U (T := s.pt) (fun i => (s.ι.app i).hom)
        (fun _ _ l y => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
          (s.w (homOfLE l))) y) n x).symm

section

private theorem iso_finiteEtale {R T : CommRingCat.{0}} (e : R ≅ T) :
    e.hom.hom.Finite ∧ e.hom.hom.Etale :=
  ⟨e.commRingCatIsoToRingEquiv.finite,
    RingHom.Etale.of_bijective e.commRingCatIsoToRingEquiv.bijective⟩

private theorem comp_finiteEtale {R S T : CommRingCat.{0}} {f : R ⟶ S} {g : S ⟶ T}
    (hf : f.hom.Finite ∧ f.hom.Etale) (hg : g.hom.Finite ∧ g.hom.Etale) :
    (f ≫ g).hom.Finite ∧ (f ≫ g).hom.Etale :=
  ⟨hg.1.comp hf.1, RingHom.Etale.stableUnderComposition _ _ hf.2 hg.2⟩

end

/-- All transitions of any diagram identified with the Kummer rings are finite étale. -/
theorem kummer_finiteEtale {F : ℕ ⥤ CommRingCat.{0}} (e : F ≅ kummerRings c b U)
    {m n : ℕ} (f : m ⟶ n) : (F.map f).hom.Finite ∧ (F.map f).hom.Etale := by
  have h : F.map f = e.hom.app m ≫ (kummerRings c b U).map f ≫ e.inv.app n := by
    rw [← Category.assoc, ← e.hom.naturality, Category.assoc, e.hom_inv_id_app, Category.comp_id]
  rw [h]
  exact comp_finiteEtale (iso_finiteEtale (e.app m))
    (comp_finiteEtale (f := (kummerRings c b U).map f) (transitionK_finiteEtale c b U (leOfHom f))
      (iso_finiteEtale (e.app n).symm))

variable {C : Type u} [Category.{0} C] (S : Data C) (V : ℕᵒᵖ ⥤ C)
    (Γ : Cᵒᵖ ⥤ CommRingCat.{0})

/-- The geometric hypotheses on the analytic charts. The criterion only concerns
maps between these charts. In particular it must account for the plus rings. -/
structure KummerCharts where
  sections : V.rightOp ⋙ Γ ≅ kummerRings c b U
  criterion {m n : ℕ} (f : V.obj (op n) ⟶ V.obj (op m)) :
    (Γ.map f.op).hom.Finite → (Γ.map f.op).hom.Etale → S.finiteEtale f
  surjective (n : ℕ) :
    Function.Surjective (S.space.map (V.map (homOfLE (Nat.le_succ n)).op))

/-- Apply the ring calculation to the actual maps of analytic charts. -/
theorem kummer_transitions (H : KummerCharts c b U S V Γ) (n : ℕ) :
    S.transition (V.map (homOfLE (Nat.le_succ n)).op) := by
  have h := kummer_finiteEtale c b U H.sections (homOfLE (Nat.le_succ n))
  exact ⟨H.criterion _ h.1 h.2, (S.covering_iff _).mpr (H.surjective n)⟩

/-- The analytic realization gives a single covering of the level-zero chart. -/
theorem kummer_cover [HasFiniteLimits C] (H : KummerCharts c b U S V Γ) :
    Sieve.generate (Presieve.singleton
      (sequenceProjection S V (kummer_transitions c b U S V Γ H))) ∈
      ProEtaleSite S ((ν S).obj (V.obj (op 0))) :=
  sequence_cover S V _

end Masullo.Foundations.PrismaticSite.ProEtale
