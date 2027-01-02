module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_TorsorDescent_Tower
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_TorsorDescent_Untilt
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle

/-!
# Descent of `ℤ/p`-torsors from the perfectoid circle to a finite level

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3; BMS Theorem 5.7; BS §9. Let
`Bₘ = circleRings c m` be the levels of the Kummer tower of the circle and `B∞ = circleLimit c`.

* `circle_class`: under `torsorIsoClassesEquivH1` the pullback of torsors along `Spec B∞ → Spec Bₘ`
  is the map `IntegralEtale.finiteEtaleMap` on `H¹`.
* `circle_torsor_descent`: every `ℤ/p`-torsor over `Spec B∞` is the pullback of the étale torsor of
  a finite étale `ℤ/p`-torsor algebra over some `Bₘ`.
* `circle_algebra_descent`: every finite étale `ℤ/p`-torsor algebra over `B∞` is equivariantly
  isomorphic to `B∞ ⊗ B₀` for a finite étale `ℤ/p`-torsor algebra `B₀` over some `Bₘ`.
* `circleRingEquiv`: the ring `TorusRing c 1` over which the Artin–Schreier untilts are built is
  `B∞`.
* `circle_untilt_descent`: for every `a` in the tilt of the perfectoid circle, `Untilt P a` with the
  automorphisms `σ_j` is equivariantly isomorphic to `B∞ ⊗ B₀` for some `B₀` over some `Bₘ`.

The argument is algebraic. It uses that `H¹(Spec B∞, ℤ/p)` is the colimit of the groups
`H¹(Spec Bₘ, ℤ/p)`. It uses no comparison with the étale or pro-étale cohomology of adic spaces.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid
open AlgebraicGeometry KummerCircle ArtinSchreier
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.KummerTorus
open Stacks.EtaleCohomology Stacks.Cohomology.Torsors
open scoped TensorProduct NormedField Valued
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

section Descent

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. If `T` is the pullback of `T₀`
along `Spec B∞ → Spec Bₘ`, the map `IntegralEtale.finiteEtaleMap` on `H¹` carries the class of `T₀`
to the class of `T`. -/
theorem circle_class (m : ℕ)
    {T₀ : EtaleTorsor (Spec ((circleRings c).obj m)) (coefficients (ZMod p.val))}
    {T : EtaleTorsor (Spec (circleLimit c)) (coefficients (ZMod p.val))}
    (α : Pullback (Spec.map ((circleCocone c).ι.app m)) T₀ T) :
    (IntegralEtale.finiteEtaleMap (Spec.map ((circleCocone c).ι.app m)) 1).app
        (coefficients (ZMod p.val)) (torsorIsoClassesEquivH1.{2} _ (isoClass T₀)) =
      torsorIsoClassesEquivH1.{2} _ (isoClass T) :=
  α.class_eq

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **Descent of torsors.** Every
`ℤ/p`-torsor over `Spec B∞` is the pullback of the étale torsor of a finite étale `ℤ/p`-torsor
algebra `B₀` over some level `Bₘ`, and is isomorphic to the étale torsor of `B∞ ⊗ B₀`. -/
theorem circle_torsor_descent
    (T : EtaleTorsor (Spec (circleLimit c)) (coefficients (ZMod p.val))) :
    ∃ (m : ℕ) (B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj m)),
      Nonempty (Pullback (Spec.map ((circleCocone c).ι.app m)) B₀.etaleTorsor T) ∧
      AbelianTorsor.IsIsomorphic (B₀.baseChange ((circleCocone c).ι.app m)).etaleTorsor T :=
  exists_level_torsor (circleCocone c) (circleLimit_colimit c p.val 1) T

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **A trivializing cover at a
finite level.** Every `ℤ/p`-torsor over `Spec B∞` is the pullback of a torsor over some `Spec Bₘ`
which has a section over a finite étale surjective `V → Spec Bₘ`. -/
theorem circle_trivialization
    (T : EtaleTorsor (Spec (circleLimit c)) (coefficients (ZMod p.val))) :
    ∃ (m : ℕ) (T₀ : EtaleTorsor (Spec ((circleRings c).obj m)) (coefficients (ZMod p.val)))
      (V : (Spec ((circleRings c).obj m)).Etale),
      Nonempty (Pullback (Spec.map ((circleCocone c).ι.app m)) T₀ T) ∧
      IsFinite V.hom ∧ Surjective V.hom ∧ Nonempty (T₀.val.presheaf.obj (op V)) := by
  obtain ⟨m, B₀, h, -⟩ := circle_torsor_descent c T
  exact ⟨m, B₀.etaleTorsor, _, h, B₀.exists_trivialization⟩

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **Descent of torsor
algebras.** Every finite étale `ℤ/p`-torsor algebra `B` over `B∞` is isomorphic to `B∞ ⊗ B₀` for a
finite étale `ℤ/p`-torsor algebra `B₀` over some level `Bₘ`. The isomorphism is `B∞`-linear and
compatible with the actions of `ℤ/p`. -/
theorem circle_algebra_descent (B : TorsorAlgebra (ZMod p.val) (circleLimit c)) :
    ∃ (m : ℕ) (B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj m)),
      letI : Algebra ((circleRings c).obj m) (circleLimit c) :=
        RingHom.toAlgebra ((circleCocone c).ι.app m).hom
      ∃ e : circleLimit c ⊗[(circleRings c).obj m] B₀.carrier ≃ₐ[circleLimit c] B.carrier,
        ∀ (j : Multiplicative (ZMod p.val)) (x : circleLimit c) (b : B₀.carrier),
          e (x ⊗ₜ (j • b)) = j • e (x ⊗ₜ b) := by
  obtain ⟨m, B₀, ⟨e⟩⟩ := exists_level_algebra (circleCocone c) (circleLimit_colimit c p.val 1) B
  exact ⟨m, B₀, TorsorAlgebra.exists_tensor_equiv e⟩

end Descent

section Untilt

/-- Paper: BMS §9. The ring `TorusRing c 1` of the perfectoid circle is the ring `B∞`. Both are the
localization at `p` of the completed Kummer torus, and the identification is the identity. -/
@[expose] def circleRingEquiv : TorusRing c 1 ≃+* circleLimit c := RingEquiv.refl (TorusRing c 1)

/-- The identification of the two rings is the identity on the completed Kummer torus. -/
theorem circleRingEquiv_algebraMap (x : Torus((p : ℕ), 𝒪[Cyclo.C c], lattice (p : ℕ) 1)) :
    circleRingEquiv c (algebraMap _ (TorusRing c 1) x) =
      algebraMap _ (Localization.Away
        ((p : ℕ) : Torus((p : ℕ), 𝒪[Cyclo.C c], lattice (p : ℕ) 1))) x :=
  rfl

/-- The map from a level `Bₘ` to the ring of the perfectoid circle. -/
@[expose] def circleLevelMap (m : ℕ) : (circleRings c).obj m →+* TorusRing c 1 :=
  (circleRingEquiv c).symm.toRingHom.comp ((circleCocone c).ι.app m).hom

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **Descent of the
Artin–Schreier untilts of the circle.** Let `a` be any element of the tilt of the perfectoid circle,
for example `1 / T♭` or `1 / (p♭ T♭)`. The algebra `Untilt P a` is isomorphic to `B∞ ⊗ B₀` for a
finite étale `ℤ/p`-torsor algebra `B₀` over some level `Bₘ`. The isomorphism is `B∞`-linear and
carries the action of `j` on `B₀` to the automorphism `σ_j`. -/
theorem circle_untilt_descent (P : Pair (TorusRing c 1))
    (a : uniformTilt p.val (TorusRing c 1)) :
    ∃ (m : ℕ) (B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj m)),
      letI : Algebra ((circleRings c).obj m) (TorusRing c 1) := (circleLevelMap c m).toAlgebra
      ∃ e : TorusRing c 1 ⊗[(circleRings c).obj m] B₀.carrier ≃ₐ[TorusRing c 1] Untilt P a,
        ∀ (j : ZMod p.val) (x : TorusRing c 1) (b : B₀.carrier),
          e (x ⊗ₜ (Multiplicative.ofAdd j • b)) = Untilt.sigma P a j (e (x ⊗ₜ b)) := by
  let B : TorsorAlgebra (ZMod p.val) (TorusRing c 1) := untiltAlgebra P a
  obtain ⟨m, B₀, e, he⟩ := circle_algebra_descent c B
  exact ⟨m, B₀, e, fun j x b ↦ he (Multiplicative.ofAdd j) x b⟩

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The étale torsor of the
Artin–Schreier untilt of any `a` in the tilt of the perfectoid circle is the pullback of the étale
torsor of a finite étale `ℤ/p`-torsor algebra over some level `Bₘ`. -/
theorem circle_untiltTorsor_descent (P : Pair (TorusRing c 1))
    (a : uniformTilt p.val (TorusRing c 1)) :
    ∃ (m : ℕ) (B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj m)),
      Nonempty (Pullback (Spec.map (CommRingCat.ofHom (circleLevelMap c m))) B₀.etaleTorsor
        (untiltTorsor P a)) := by
  let T : EtaleTorsor (Spec (CommRingCat.of (TorusRing c 1))) (coefficients (ZMod p.val)) :=
    untiltTorsor P a
  obtain ⟨m, B₀, h, -⟩ := circle_torsor_descent c T
  exact ⟨m, B₀, h⟩

end Untilt

end Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
