module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmallCovers_Choose

/-!
# Refinements between realizations of one code

Paper: Complete I.3.5.3.1, pp. 102–103. The recorded squares supply the base equation, while the recorded sets give membership of the actual integral generators.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas

open CategoryTheory Masullo.Foundations.ChartSite
open scoped Classical

namespace Record

variable {X Y : Atlas} {t : Code} (a : Record X t) (b : Record Y t)


/-- Transport through the common presentation of the base ring. -/
@[expose] def changeBase : X.base ⟶ Y.base :=
  ObjectProperty.homMk (CommRingCat.ofHom (a.root.symm.trans b.root).toRingHom)

/-- Transport through the common presentation of an individual chart. -/
@[expose] def changeChart (i : Fin t.n) :
    (X.cover.piece (a.label i)).ring ⟶ (Y.cover.piece (b.label i)).ring :=
  ObjectProperty.homMk
    (CommRingCat.ofHom ((a.atChart i).symm.trans (b.atChart i)).toRingHom)

theorem along (i : Fin t.n) :
    Piece.Over (changeBase a b) (X.cover.piece (a.label i)) (Y.cover.piece (b.label i)) := by
  refine ⟨changeChart a b i, ?_, ?_⟩
  · apply ObjectProperty.hom_ext
    apply CommRingCat.hom_ext
    ext z
    obtain ⟨z,rfl⟩ := a.root.surjective z
    change b.atChart i ((a.atChart i).symm ((X.cover.piece (a.label i)).base.hom.hom
      (a.root z))) = (Y.cover.piece (b.label i)).base.hom.hom (b.root (a.root.symm (a.root z)))
    rw [← a.over_base, (a.atChart i).symm_apply_apply, a.root.symm_apply_apply, b.over_base]
  · intro u hu
    apply (b.marked i _).mpr
    change (b.atChart i).symm (b.atChart i ((a.atChart i).symm u.val)) ∈ t.marks i
    rw [(b.atChart i).symm_apply_apply]
    exact (a.marked i u).mp hu

/-- The chart correspondence is a chosen refinement. -/
@[expose] def refineTo : X ⟶ Y :=
  ⟨changeBase a b, a.label ∘ b.label.symm, fun i => by
    change Piece.Over (changeBase a b) (X.cover.piece (a.label (b.label.symm i)))
      (Y.cover.piece i)
    have h := along a b (b.label.symm i)
    rw [b.label.apply_symm_apply] at h
    exact h⟩

end Record

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas
