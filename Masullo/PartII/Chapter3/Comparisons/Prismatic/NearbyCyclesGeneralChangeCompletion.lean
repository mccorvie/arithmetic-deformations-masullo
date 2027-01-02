module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeTower

/-!
# Functoriality of the completed pullback of a scheme
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

variable {U V : Scheme.{u}} {d : U ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))}
    {e : V ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))}

/-- Complete an actual map of schemes over the residue base at every level. -/
@[expose] def completionMap (i : U ⟶ V) (w : i ≫ e = d) :
    PadicFormalTarget.ofScheme P d ⟶ PadicFormalTarget.ofScheme P e where
  app _ := pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _)
    (by erw [assoc, w]; exact pullback.condition)
  «over» _ := pullback.lift_snd _ _ _
  naturality n := by
    apply pullback.hom_ext (f := e) (g := baseMap P (n+1))
    · dsimp only [PadicFormalTarget.ofScheme]
      erw [assoc, pullback.lift_fst, pullback.lift_fst_assoc, assoc, pullback.lift_fst,
        pullback.lift_fst]
    · dsimp only [PadicFormalTarget.ofScheme]
      erw [assoc, pullback.lift_snd, pullback.lift_snd, assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]

variable {Z : Scheme.{u}}

/-- A morphism over the original scheme base induces a map of the completed
pullbacks along the given morphism from the residue base. -/
@[expose] def completedMap (σ : Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)) ⟶ Z)
    {x : U ⟶ Z} {y : V ⟶ Z} (i : U ⟶ V) (w : i ≫ y = x) :
    PadicFormalTarget.ofScheme P (pullback.snd x σ) ⟶
      PadicFormalTarget.ofScheme P (pullback.snd y σ) :=
  completionMap (pullback.lift (pullback.fst x σ ≫ i) (pullback.snd x σ)
    (by rw [assoc, w, pullback.condition])) (pullback.lift_snd _ _ _)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
