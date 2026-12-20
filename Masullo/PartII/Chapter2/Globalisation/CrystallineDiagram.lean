module

public import Masullo.PartII.Chapter2.Globalisation.SmoothDiagram
public import Masullo.GeneralBases.Sec2b
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-! # Crystalline sections as a functor on smooth algebras (§II.2.3.2, pp. 166–167)

Complete, Part II, §II.2.3.2 'Reduction by the ideal of the base', pp. 166–167. A model of
`R ↦ RΓ((Spec R/B)_cris, 𝒪_cris)` over the trivial divided power base `(B, 0)` which is strictly
functorial in the `B`-algebra `R` and carries a cup product of cochains.

The objects used are the affine divided power thickenings `(S, R → S, D)` of `B`-algebras `S` under
`R`: `D` is an object of the affine crystalline category `Cris` of GB Definition 2.2.1 over
`(B, 0)` with augmentation ring `S`. Pullback along `R → R'` is restriction of `R' → S` to `R`. The
derived sections of `𝒪_cris`, `(S, R → S, D) ↦ D`, are the derived limit over this category,
computed by the cosimplicial algebra `[n] ↦ ∏ D_n` over the chains `D_0 → ⋯ → D_n` of thickenings.
`crystallineDiagram_iso` compares it with the crystalline cohomology `crystallineModules` of GB
Theorem 6.2.1 on the site of `Spec R`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u

attribute [local instance] HasDerivedCategory.standard

variable {B : Type u} [CommRing B]

/-- The zero ideal with its trivial divided powers extends to every `B`-algebra. -/
theorem dividedPowersBot_extends {R : Type u} [CommRing R] (f : B →+* R) :
    (dividedPowersBot B).Extends f := by
  have he := (Ideal.map_eq_bot_iff_le_ker f).mpr (bot_le : (⊥ : Ideal B) ≤ _)
  let ε : DividedPowers ((⊥ : Ideal B).map f) := he.symm ▸ dividedPowersBot R
  refine ⟨ε, ?_⟩
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨le_rfl, fun n hn x hx => ?_⟩
  have hx0 : x = 0 := hx
  rw [hx0, map_zero, ε.dpow_eval_zero hn, (dividedPowersBot B).dpow_eval_zero hn, map_zero]

/-- A `B`-algebra `S` as a base of the affine crystalline category over `(B, 0)`. -/
@[expose] def trivialCrisBase (S : CommAlgCat.{u} B) : CrisBase (Crystalline.botDPRing B) where
  R := S
  alg := inferInstanceAs (Algebra B S)
  extends_pd := dividedPowersBot_extends (algebraMap B S)

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167 (GB Definition 2.2.1). An affine divided power
thickening under the `B`-algebra `R`: a `B`-algebra `S` with a map `R → S` and an object `D` of the
affine crystalline category of `S` over `(B, 0)`. -/
structure Thickening (R : CommAlgCat.{u} B) where
  S : CommAlgCat.{u} B
  point : R ⟶ S
  D : Cris (trivialCrisBase S)

namespace Thickening

variable {R R' : CommAlgCat.{u} B}

/-- A map of thickenings under `R`, in the direction of rings: a divided power map `D → D'` over a
map `S → S'` of algebras under `R`. -/
@[ext] structure Hom (T T' : Thickening R) where
  base : T.S ⟶ T'.S
  under : T.point ≫ base = T'.point
  ring : T.D.B →ₐ[Crystalline.botDPRing B] T'.D.B
  pd : DividedPowers.IsDPMorphism T.D.B.dividedPowers T'.D.B.dividedPowers ring.toRingHom
  aug (x : T.D.B) : T'.D.augmentation (ring x) = base.hom (T.D.augmentation x)

/-- Thickenings under `R` form a category. -/
instance instCategoryThickening : Category (Thickening R) where
  Hom := Hom
  id T := ⟨𝟙 _, Category.comp_id _, AlgHom.id _ _,
    (DividedPowers.DPMorphism.id T.D.B.dividedPowers).isDPMorphism, fun _ => rfl⟩
  comp g h := ⟨g.base ≫ h.base,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h.base) g.under).trans h.under),
    h.ring.comp g.ring, h.pd.comp _ g.pd,
    fun x => (h.aug (g.ring x)).trans (congrArg h.base.hom (g.aug x))⟩

/-- The ring `D` of a thickening is an algebra over `B`, the ring of the base `(B, 0)`. -/
instance instAlgebraThickening (T : Thickening R) : Algebra B T.D.B :=
  inferInstanceAs (Algebra (Crystalline.botDPRing B) T.D.B)

/-- The ring of a thickening as a `B`-algebra. -/
@[expose] def functions (T : Thickening R) : CommAlgCat.{u} B := CommAlgCat.of B T.D.B

/-- The underlying map of `B`-algebras of a map of thickenings. -/
@[expose] def Hom.functions {T T' : Thickening R} (g : Hom T T') : T.functions ⟶ T'.functions :=
  CommAlgCat.ofHom { g.ring.toRingHom with commutes' := fun b => g.ring.commutes b }

variable (R) in
/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The structure sheaf on the affine thickenings
under `R`: the `B`-algebra `D`. -/
@[expose] def sections : Thickening R ⥤ CommAlgCat.{u} B where
  obj T := T.functions
  map g := Hom.functions g
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pullback of thickenings along a map `R → R'`: a thickening under `R'` is one under `R`. -/
@[expose] def restrict (g : R ⟶ R') : Thickening R' ⥤ Thickening R where
  obj T := ⟨T.S, g ≫ T.point, T.D⟩
  map h := ⟨h.base, (Category.assoc _ _ _).trans (congrArg (g ≫ ·) h.under), h.ring, h.pd, h.aug⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The restriction of a chain of thickenings along a map of simplices. -/
@[expose] def chainMap {a b : SimplexCategory} (θ : a ⟶ b)
    (σ : ComposableArrows (Thickening R) b.len) : ComposableArrows (Thickening R) a.len :=
  σ.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor

/-- The arrow from the last term of the restricted chain to the last term of the chain. -/
@[expose] def chainLast {a b : SimplexCategory} (θ : a ⟶ b)
    (σ : ComposableArrows (Thickening R) b.len) :
    (chainMap θ σ).obj (Fin.last a.len) ⟶ σ.obj (Fin.last b.len) :=
  σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len))))

variable (R) in
/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The cosimplicial `B`-algebra
`[n] ↦ ∏_{D_0 → ⋯ → D_n} D_n` over the chains of thickenings under `R`, whose total complex is the
derived limit of `sections R`. -/
@[expose] def chainAlgebras : CosimplicialObject (CommAlgCat.{u + 1} B) where
  obj a := CommAlgCat.of B (∀ σ : ComposableArrows (Thickening R) a.len,
    (sections R).obj (σ.obj (Fin.last a.len)))
  map {a b} θ := CommAlgCat.ofHom (AlgHom.pi fun σ =>
    ((sections R).map (chainLast θ σ)).hom.comp (Pi.evalAlgHom B _ (chainMap θ σ)))
  map_id a := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun σ => ?_)
    have h : chainLast (𝟙 a) σ = 𝟙 (σ.obj (Fin.last a.len)) := σ.map_id _
    change ((sections R).map (chainLast (𝟙 a) σ)).hom (x σ) = x σ
    exact (congrArg (fun t => ((sections R).map t).hom (x σ)) h).trans
      (congrArg (fun t => CommAlgCat.Hom.hom t (x σ)) ((sections R).map_id _))
  map_comp {a b c} θ η := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun σ => ?_)
    have h : chainLast (θ ≫ η) σ = chainLast θ (chainMap η σ) ≫ chainLast η σ :=
      (σ.map_comp (homOfLE _) (homOfLE _))
    have h' := ((sections R).congr_map h).trans ((sections R).map_comp _ _)
    exact congrArg (fun t => CommAlgCat.Hom.hom t (x (chainMap θ (chainMap η σ)))) h'

/-- Pullback of the chain algebras along a map `R → R'`. -/
@[expose] def chainPullback (g : R ⟶ R') : chainAlgebras R ⟶ chainAlgebras R' where
  app a := CommAlgCat.ofHom (AlgHom.pi fun σ =>
    Pi.evalAlgHom B (fun τ : ComposableArrows (Thickening R) a.len =>
      (sections R).obj (τ.obj (Fin.last a.len))) (σ ⋙ restrict g))
  naturality _ _ _ := rfl

end Thickening

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The chain algebras of thickenings, strictly
functorially in the `B`-algebra. -/
@[expose] def thickeningAlgebras :
    CommAlgCat.{u} B ⥤ CosimplicialObject (CommAlgCat.{u + 1} B) where
  obj := Thickening.chainAlgebras
  map := Thickening.chainPullback
  map_id _ := rfl
  map_comp _ _ := rfl

variable (B) in
/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The diagram
`R ↦ RΓ((Spec R/B)_cris, 𝒪_cris)` over `(B, 0)` on all smooth `B`-algebras, with its genuine
pullback maps, in the model of thickenings. -/
@[expose] def crystallineDiagram : SmoothAlgebra B ⥤ DerivedCategory (ModuleCat.{u + 1} B) :=
  SmoothAlgebra.toAlgebra B ⋙ thickeningAlgebras ⋙ algebraCochains ⋙ representedBy

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. The cup product on crystalline cohomology: the cup
product of cochains with values in the rings of functions of the thickenings. -/
@[expose] def crystallineCup (R : SmoothAlgebra B) :
    CohomologyProduct ((crystallineDiagram B).obj R) :=
  (alternatingProduct (Thickening.chainAlgebras R.ring)).cup

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. For a smooth `B`-algebra `R` the derived
sections over thickenings are the crystalline cohomology `RΓ((Spec R/B)_cris, 𝒪_cris)` of GB Theorem
6.2.1, `B`-linearly. Both are computed by the Čech–Alexander complex of the divided power envelopes
of a presentation of `R`: these envelopes cover the final object of both categories, and affine
thickenings have no higher cohomology. -/
theorem crystallineDiagram_iso (R : SmoothAlgebra B) :
    Nonempty ((crystallineDiagram B).obj R ≅ DerivedCategory.Plus.ι.obj
      (crystallineModules (Spec.map (CommRingCat.ofHom (algebraMap B R.ring))))) := by
  sorry

end Masullo.PartII.Chapter2
