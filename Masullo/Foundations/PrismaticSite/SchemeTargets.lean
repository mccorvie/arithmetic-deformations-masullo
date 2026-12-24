module

public import Masullo.Foundations.PrismaticSite.Basic

/-!
# Formal scheme targets from algebraic schemes

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §1.2 (p. 11) and §4 (p. 36).
Complete, Theorem II.3.8.2.1, p. 208.

Over a crystalline prism `(A, (p))`, the residue base `A / pA` already has `p = 0`,
so the `p`-adic formal target `PadicFormalTarget.ofScheme P g` of a smooth affine
`(A / pA)`-scheme `g : Z' ⟶ Spec (A / pA)` is directly affine and smooth in the sense
of `AffinePadic` and `SmoothPadic`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open AlgebraicGeometry CategoryTheory TauCeti

universe u

open CategoryTheory.Limits PadicFormalTarget

section

/-- Completion by base change is functorial over the residue base. -/
private def completeOver {p : ℕ} [Fact p.Prime] (P : BP.{u} p) :
    Over (Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))) ⥤ PadicFormalTarget P where
  obj X := ofScheme P X.hom
  map f :=
    { app n := ((Over.pullback (baseMap P n)).map f).left
      over n := Over.w ((Over.pullback (baseMap P n)).map f)
      naturality n := by
        apply pullback.hom_ext
        · simp only [ofScheme, Over.pullback_map_left, Category.assoc, pullback.lift_fst,
            pullback.lift_fst_assoc]
        · simp only [ofScheme, Over.pullback_map_left, Category.assoc, pullback.lift_snd,
            pullback.lift_snd_assoc] }
  map_id X := PadicFormalTarget.Hom.ext (funext fun n =>
    (Over.pullback (baseMap P n) ⋙ Over.forget _).map_id X)
  map_comp f g := PadicFormalTarget.Hom.ext (funext fun n =>
    (Over.pullback (baseMap P n) ⋙ Over.forget _).map_comp f g)

/-- The global sections of an affine scheme flat over an affine base give a flat algebra
presenting the scheme over that base. -/
private theorem flatAffinePresentation {R : Type u} [CommRing R] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (CommRingCat.of R)) [Flat g] [IsAffine Z] :
    ∃ (T : CommAlgCat.{u} R), Module.Flat R T ∧
      Nonempty (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R T))) ≅ Over.mk g) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ g)
  let : Algebra R Γ(Z, ⊤) := φ.hom.toAlgebra
  have hflat : φ.hom.Flat := Flat.SpecMap_iff.mp (by rw [hφ]; infer_instance)
  exact ⟨CommAlgCat.of R Γ(Z, ⊤), hflat, ⟨Over.isoMk Z.isoSpec.symm hφ.symm⟩⟩

end

/-- Paper: BS §1.2, p. 11 and §4, p. 36; Complete Theorem II.3.8.2.1, p. 208.
Over a crystalline bounded prism `P`, the formal target attached to a smooth affine scheme
`g : Z' ⟶ Spec (A / I)` is both affine (`AffinePadic`) and smooth (`SmoothPadic`). -/
theorem crystallineAffine {p : ℕ} [Fact p.Prime]
    (P : BP.{u} p) (hc : P.obj.prism.IsCrystalline)
    {Z' : Scheme.{u}} (g : Z' ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)))
    [Smooth g] [IsAffine Z'] :
    AffinePadic P (PadicFormalTarget.ofScheme P g) ∧
    SmoothPadic P (PadicFormalTarget.ofScheme P g) := by
  let R₀ := P.obj.carrier ⧸ P.obj.prism.ideal
  have hp : (p : R₀) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P.obj.prism.ideal)]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [P.obj.prism.isCrystalline_iff.mp hc]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨T, hflat, ⟨e⟩⟩ := flatAffinePresentation g
  have h : IsAdicComplete (Ideal.span {(p : T)}) T := by
    rw [← map_natCast (algebraMap R₀ T), hp, map_zero, Ideal.span_singleton_zero]
    infer_instance
  let i : ofSpf P T h ≅ ofScheme P g := (completeOver P).mapIso e
  have hi (n : ℕ) : IsIso (i.hom.app n) :=
    inferInstanceAs (IsIso ((Over.pullback (baseMap P n) ⋙ Over.forget _).map e.hom))
  refine ⟨⟨T, h, ⟨i.symm⟩⟩, fun n => ?_, fun x => ?_⟩
  · exact inferInstanceAs (Smooth (pullback.snd g (baseMap P n)))
  refine ⟨T, h, i.hom, ?_, ?_, fun n => inferInstance, (i.hom.app 0).surjective x⟩
  · rw [Ideal.span_singleton_eq_bot.mpr hp]
    exact isDerivedComplete_bot
  · exact isCompletelyFlatModule_of_flat (ModuleCat.of R₀ T)

end Masullo.Foundations.PrismaticSite
