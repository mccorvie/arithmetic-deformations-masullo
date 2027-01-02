module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_TorsorDescent_Realize
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierTorsor

/-!
# The Artin–Schreier untilt as an étale torsor

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3; BMS Theorem 5.7. For a
perfectoid Tate pair `(S, S⁺)` and `a ∈ S♭` the algebra `Untilt P a` with the automorphisms `σ_j` is
a finite étale `ℤ/p`-torsor over `S` (`untiltAlgebra`). It has an étale torsor on the small étale
site of `Spec S` (`untiltTorsor`).
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
open TauCeti TauCeti.Huber TauCeti.Perfectoid ArtinSchreier
open AlgebraicGeometry
open scoped TensorProduct

variable {p : ℕ} [hp : Fact p.Prime] {S : Type} [CommRing S] [UniformSpace S]
  [IsUniformAddGroup S] [IsTopologicalRing S] [IsTateRing S] [CompleteSpace S] [T2Space S]
  [IsUniform S] [Fact (IsTopologicallyNilpotent (p : S))] [IsTateRing (uniformTilt p S)]
  [Nontrivial S] [IsPerfectoidTateRing p S] (P : Pair S) (a : uniformTilt p S)

/-- Paper: Sch1 Theorem 9.3. The action of `ℤ/p` on the Artin–Schreier untilt by the automorphisms
`σ_j`. -/
@[expose, reducible] def untiltAction :
    MulSemiringAction (Multiplicative (ZMod p)) (Untilt P a) where
  smul j x := Untilt.sigma P a j.toAdd x
  one_smul x := DFunLike.congr_fun (Untilt.sigma_zero P a) x
  mul_smul j k x := Untilt.sigma_add P a j.toAdd k.toAdd x
  smul_zero j := map_zero (Untilt.sigma P a j.toAdd)
  smul_add j := map_add (Untilt.sigma P a j.toAdd)
  smul_one j := map_one (Untilt.sigma P a j.toAdd)
  smul_mul j := map_mul (Untilt.sigma P a j.toAdd)

attribute [local instance] untiltAction

theorem untilt_smulCommClass : SMulCommClass (Multiplicative (ZMod p)) S (Untilt P a) :=
  ⟨fun j s x ↦ map_smul (Untilt.sigma P a j.toAdd) s x⟩

attribute [local instance] untilt_smulCommClass

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The Artin–Schreier untilt is
a finite étale `ℤ/p`-torsor over its base. -/
theorem untilt_isFiniteEtaleTorsor :
    Algebra.IsFiniteEtaleTorsor (Multiplicative (ZMod p)) S (Untilt P a) where
  etale := inferInstance
  finite := inferInstance
  faithfullyFlat := inferInstance
  bijective_tensorToPi := by
    have h : ⇑(MulSemiringAction.tensorToPi S (Untilt P a) (Multiplicative (ZMod p))) =
        (fun f ↦ f ∘ Multiplicative.toAdd) ∘ ⇑(Untilt.torsorMap P a) := by
      funext z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        rw [map_add, hx, hy, Function.comp_apply, Function.comp_apply, Function.comp_apply, map_add]
        rfl
      | tmul x y =>
        rw [Function.comp_apply, Untilt.torsorMap_tmul]
        exact funext fun j ↦ MulSemiringAction.tensorToPi_tmul ..
    rw [h]
    exact ((Multiplicative.toAdd (α := ZMod p)).arrowCongr
      (Equiv.refl (Untilt P a))).symm.bijective.comp (Untilt.torsorMap_bijective P a)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The Artin–Schreier untilt
with the automorphisms `σ_j`, as a finite étale torsor algebra. -/
@[expose] def untiltAlgebra : TorsorAlgebra (ZMod p) S :=
  letI := untiltAction P a
  haveI := untilt_smulCommClass P a
  haveI := untilt_isFiniteEtaleTorsor P a
  { carrier := Untilt P a }

theorem untiltAlgebra_smul (j : ZMod p) (x : Untilt P a) :
    (Multiplicative.ofAdd j • (x : (untiltAlgebra P a).carrier) : (untiltAlgebra P a).carrier) =
      Untilt.sigma P a j x := rfl

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The Artin–Schreier untilt as
a `ℤ/p`-torsor on the small étale site of `Spec S`. -/
@[expose] def untiltTorsor : EtaleTorsor (Spec (CommRingCat.of S)) (coefficients (ZMod p)) :=
  (untiltAlgebra P a).etaleTorsor

end Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
