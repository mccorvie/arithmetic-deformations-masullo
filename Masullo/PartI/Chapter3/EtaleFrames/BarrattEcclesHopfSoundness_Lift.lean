module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Action
public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Path
public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Square

/-!
# Lifting the interval factorization along the forgetful functor

Given compatible action maps on the cochain paths, the differential,
the two low-arity identities, the categorical factorization, naturality,
the quasi-isomorphism and degreewise surjectivity require no additional
hypotheses. This is a reduction to constructing the action maps.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory HomologicalComplex BarrattEccles InjectionBar
open scoped Mixed
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

namespace BEChainAction
variable (D : BEChainAction R)
local notation "Op" r:max => Homogeneous (DGOperad.obj (BE R) r)

/-- The three identities on an action by maps of complexes that are needed
to equip the underlying complex with a Barratt–Eccles algebra structure. -/
structure Coherent : Prop where
  unit (x : Σ i : ℤ, ↥(D.X.X i)) :
    D.ops.run (r := 1) ⟨0, (BE R).unit.f 0 (1 : R)⟩ (fun _ => x) = x
  equivariant {r : ℕ} (g : Equiv.Perm (Fin r)) (a : Op r)
      (x : Fin r → (Σ i : ℤ, ↥(D.X.X i))) :
    let y := D.ops.run a (x ∘ g.symm)
    D.ops.run (Homogeneous.map ((BE R).action g) a) x =
      ⟨y.1, (-1 : R) ^ inversions g.symm (fun i => (x i).1.natAbs) • y.2⟩
  substitute {r m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m)
      (a : Op r) (d : ∀ i, Op (k i)) (x : Fin m → (Σ i : ℤ, ↥(D.X.X i))) :
    let y := D.ops.run a (fun i => D.ops.run (d i) (fun j => x (b ⟨i,j⟩)))
    let e := BarrattEccles.crossings b (fun i => (d i).deg) (fun j => (x j).1.natAbs)
    D.ops.run (Homogeneous.map ((BE R).sub b) (a.pair (Homogeneous.pack d))) x =
      ⟨y.1, (-1 : R)^e • y.2⟩

theorem laws_iff : D.ops.Laws ↔ D.Coherent :=
  ⟨fun h => ⟨h.unit, h.equivariant, h.substitute⟩, fun h =>
    ⟨h.unit, h.equivariant, h.substitute, D.differential, D.nullary_run, D.binary_run⟩⟩

/-- Bundle an action on a complex using only the operadic diagrams. -/
@[expose] def algebra (h : D.Coherent) : BEAlgebra R := ⟨D.ops, D.laws_iff.mpr h⟩

end BEChainAction

namespace Interval

/-- The possible action maps on the fixed tensor product of cochains. -/
@[expose] def Actions (R : CommRingCat.{0}) := ∀ (A : BEAlgebra R) (r : ℕ),
  beCochains R r ⊗ many (fun _ : Fin r => (path R).obj A.X) ⟶ (path R).obj A.X

variable (d : Actions R)

/-- The chain action specified by a family of interval operations. -/
@[expose] def chainAction (A : BEAlgebra R) : BEChainAction R where
  X := (path R).obj A.X
  action := d A

/-- Conditions on the operations alone. All maps in these conditions
are the fixed chain maps of the interval factorization. -/
structure Compatible : Prop where
  coherent (A : BEAlgebra R) : (chainAction d A).Coherent
  constant_act (A : BEAlgebra R) {r n : ℕ} (p : Fin r → ℤ) (a : ((BE R).obj r).X n)
      (x : ∀ i, A.X.X (p i)) :
    (enter R A.X).f _ (A.act p a x) =
      (chainAction d A).mlAction p a (fun i => (enter R A.X).f _ (x i))
  endpoint_act (A : BEAlgebra R) (t : Bool) {r n : ℕ} (p : Fin r → ℤ) (a : ((BE R).obj r).X n)
      (x : ∀ i, ((path R).obj A.X).X (p i)) :
    (evaluate R A.X t).f _ ((chainAction d A).mlAction p a x) =
      A.act p a (fun i => (evaluate R A.X t).f _ (x i))
  map_act {A B : BEAlgebra R} (f : A ⟶ B) {r n : ℕ} (p : Fin r → ℤ) (a : ((BE R).obj r).X n)
      (x : ∀ i, ((path R).obj A.X).X (p i)) :
    ((path R).map f.map).f _ ((chainAction d A).mlAction p a x) =
      (chainAction d B).mlAction p a (fun i => ((path R).map f.map).f _ (x i))

namespace Compatible
variable {d : Actions R}

/-- Functoriality of the lift for any compatible family of actions. -/
@[expose] def lift (h : Compatible d) : BEAlgebra R ⥤ BEAlgebra R where
  obj A := (chainAction d A).algebra (h.coherent A)
  map f := { map := (path R).map f.map, action := h.map_act f }
  map_id A := BEAlgebra.Hom.ext ((path R).map_id A.X)
  map_comp f g := BEAlgebra.Hom.ext ((path R).map_comp f.map g.map)

/-- The natural inclusion of constant paths into the lift. -/
@[expose] def inclusion (h : Compatible d) : 𝟭 (BEAlgebra R) ⟶ h.lift where
  app A := { map := enter R A.X, action := h.constant_act A }
  naturality _ _ f := BEAlgebra.Hom.ext (enter_natural R f.map)

/-- Evaluation on the lift is natural at both endpoints. -/
@[expose] def evaluation (h : Compatible d) (t : Bool) : h.lift ⟶ 𝟭 (BEAlgebra R) where
  app A := { map := evaluate R A.X t, action := h.endpoint_act A t }
  naturality _ _ f := BEAlgebra.Hom.ext (evaluate_natural R f.map t)

/-- The endpoint map to the square in algebras. -/
@[expose] def endpoints (h : Compatible d) (A : BEAlgebra R) : h.lift.obj A ⟶ A.square :=
  BEAlgebra.pair (fun t => (h.evaluation t).app A)

theorem factorization (h : Compatible d) (A : BEAlgebra R) : h.inclusion.app A ≫ h.endpoints A = A.diagonal :=
  BEAlgebra.factor_diagonal _ _ (fun t => BEAlgebra.Hom.ext (enter_evaluate R A.X t))

theorem weak (h : Compatible d) (A : BEAlgebra R) : BEQuasiIso R (h.inclusion.app A) := enter_quasiIso R A.X

theorem fibration (h : Compatible d) (A : BEAlgebra R) (n : ℤ) : Function.Surjective ((h.endpoints A).map.f n) :=
  BEAlgebra.pair_surjective _ _ (endpoints_surjective R A.X n)

end Compatible
end Interval
end Masullo.Complete.EInfinity
