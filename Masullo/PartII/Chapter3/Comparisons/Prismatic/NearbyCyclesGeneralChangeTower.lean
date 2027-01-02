module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralBase

/-!
# Projections for iterated formal base change
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

variable {H : BP.{u} p} (b : Q ⟶ H)

/-- The actual map of bases at every precision is compatible with composition. -/
theorem level_comp (n : ℕ) :
    baseChangeLevel (a ≫ b) n = baseChangeLevel b n ≫ baseChangeLevel a n := by
  unfold baseChangeLevel
  erw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun l => Spec.map (CommRingCat.ofHom l))
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro r
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact congrArg (Ideal.Quotient.mk (Ideal.span {(p : H.obj.carrier ⧸ H.obj.prism.ideal)} ^ (n + 1)))
    (congrArg (Ideal.Quotient.mk H.obj.prism.ideal) (TauCeti.Prism.Hom.comp_apply b.hom a.hom x))

variable (X : PadicFormalTarget P)

@[expose] def towerLevel (n : ℕ) :
    (bc (a ≫ b) X).level n ⟶ (bc a X).level n :=
  pullback.lift (bcFst (a ≫ b) X n) ((bc (a ≫ b) X).proj n ≫ baseChangeLevel b n)
    (by rw [bcFst_proj, level_comp, assoc])

@[reassoc] theorem towerLevel_fst (n : ℕ) :
    towerLevel a b X n ≫ bcFst a X n = bcFst (a ≫ b) X n :=
  pullback.lift_fst _ _ _

@[reassoc] theorem towerLevel_snd (n : ℕ) :
    towerLevel a b X n ≫ (bc a X).proj n = (bc (a ≫ b) X).proj n ≫ baseChangeLevel b n :=
  pullback.lift_snd _ _ _

theorem towerLevel_step (n : ℕ) :
    (bc (a ≫ b) X).step n ≫ towerLevel a b X (n+1) =
      towerLevel a b X n ≫ (bc a X).step n := by
  have j : IsPullback (bcFst a X (n+1)) ((bc a X).proj (n+1))
      (X.proj (n+1)) (baseChangeLevel a (n+1)) := IsPullback.of_hasPullback _ _
  apply j.hom_ext
  · rw [assoc, towerLevel_fst, assoc, bcFst_step a X n, towerLevel_fst_assoc, bcFst_step]
  · rw [assoc, towerLevel_snd, assoc, ((bc a X).cartesian n).w, towerLevel_snd_assoc,
      ← baseChangeLevel_step, ← assoc, ((bc (a ≫ b) X).cartesian n).w, assoc]

/-- Projection from a composite base change to the first base change. -/
@[expose] def tower : (forgetBase b).obj (bc (a ≫ b) X) ⟶ bc a X where
  app := towerLevel a b X
  «over» := towerLevel_snd a b X
  naturality := towerLevel_step a b X

theorem tower_fst (n : ℕ) :
    (tower a b X).app n ≫ bcFst a X n = bcFst (a ≫ b) X n :=
  pullback.lift_fst _ _ _

/-- Simultaneous change of target and extension of the chosen perfect base. -/
@[expose] def towerMap {Z : PadicFormalTarget P} (f : Z ⟶ X) :
    (forgetBase b).obj (bc (a ≫ b) Z) ⟶ bc a X :=
  tower a b Z ≫ bcMap a f

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
