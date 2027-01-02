module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothLift_Scheme
public import StacksFrontier.AlgebraicGeometry.DeRham.ProperSmoothAffineDeRhamModel

/-!
# Relative de Rham models of the finite orders of the mixed diagonal

Complete, Part II, Theorem II.3.5.2.2, pp. 188–190 (TeX 15678–15750).

For a section at a single order, `model` computes the de Rham cohomology of the
smooth proper lift. The two cartesian squares give `transitionIso` and `chartIso`
by Stacks, Tag 0FM0. The former uses the induced section at the lower order,
and the latter uses uniqueness of sections at order one.

`Comparison` specifies the row identification and its two naturality equations.
Given this data, `Comparison.finiteLevels` supplies the input to the perfect tower
and `Comparison.rowOneIso` identifies the row at the augmentation.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.AmbientDeRham

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal Stacks.DeRhamSmooth
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g]
variable {C D : Chart g} {a b : SimplexCategory} {q r n : ℕ+}

section Pullbacks

variable {T : Type*} [Category* T] {Z W S U V : T} {i : W ⟶ Z} {p : W ⟶ U}
  {z : Z ⟶ S} {u : U ⟶ S} {P : T} {j : P ⟶ Z} {q : P ⟶ V} {v : V ⟶ S} {d : V ⟶ U}

private def induced (h : IsPullback i p z u) (k : IsPullback j q z v) (e : d ≫ u = v) :
    P ⟶ W :=
  h.lift j (q ≫ d) (by rw [Category.assoc, e, k.w])

private theorem induced_fst (h : IsPullback i p z u) (k : IsPullback j q z v)
    (e : d ≫ u = v) : induced h k e ≫ i = j :=
  h.lift_fst _ _ _

private theorem induced_cartesian (h : IsPullback i p z u) (k : IsPullback j q z v)
    (e : d ≫ u = v) : IsPullback (induced h k e) q p d := by
  refine IsPullback.of_right ?_ (h.lift_snd _ _ _) h
  rw [induced_fst, e]
  exact k

end Pullbacks

section Orders

/-- Paper: Complete Theorem II.3.5.2.2, proof, pp. 189–190. The section at order
`r` obtained by reducing a single section at order `q`. -/
@[expose] def reduceSection (a : SimplexCategory) (h : r ≤ q) (s : ChartSection C a.len q) :
    ChartSection C a.len r :=
  s.change (𝟙 C) (𝟙 a) h

/-- The induced section is the composite with the transition of the perfect tower. -/
theorem reduceSection_hom (a : SimplexCategory) (h : r ≤ q) (s : ChartSection C a.len q) :
    (reduceSection a h s).hom = (levelMap C a h).hom.toRingHom.comp s.hom :=
  s.change_comp (𝟙 C) (𝟙 a) h

private theorem transition_spec (a : SimplexCategory) (h : r ≤ q) (s : ChartSection C a.len q) :
    Spec.map (CommRingCat.ofHom (levelMap C a h).hom.toRingHom) ≫ sectionSpec s =
      sectionSpec (reduceSection a h s) :=
  (Spec.map_comp _ _).symm.trans
    (congrArg Spec.map (CommRingCat.hom_ext (reduceSection_hom a h s).symm))

/-- The map of ambient schemes over the transition `D_q → D_r`. -/
def transitionMap (a : SimplexCategory) (h : r ≤ q) (s : ChartSection C a.len q) :
    ambientScheme f (reduceSection a h s) ⟶ ambientScheme f s :=
  induced (ambientScheme_isPullback f s) (ambientScheme_isPullback f _) (transition_spec a h s)

/-- Transitions leave the projection to `X_U` unchanged. -/
theorem transitionMap_source (a : SimplexCategory) (h : r ≤ q) (s : ChartSection C a.len q) :
    transitionMap f a h s ≫ ambientToSource f s = ambientToSource f (reduceSection a h s) :=
  induced_fst (ambientScheme_isPullback f s) (ambientScheme_isPullback f _) (transition_spec a h s)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 190. The lower order ambient scheme is
the pullback along the specified transition. -/
theorem transition_isPullback (a : SimplexCategory) (h : r ≤ q) (s : ChartSection C a.len q) :
    IsPullback (transitionMap f a h s) (ambientToBase f (reduceSection a h s))
      (ambientToBase f s) (Spec.map (CommRingCat.ofHom (levelMap C a h).hom.toRingHom)) :=
  induced_cartesian (ambientScheme_isPullback f s) (ambientScheme_isPullback f _)
    (transition_spec a h s)

end Orders

section First

/-- Paper: Complete (II.3.5.2.3), p. 188. The identification of order one with `R`
is the reduction used to define sections. -/
theorem one_reduction (C : Chart g) (a : SimplexCategory) :
    (chartTruncationOne a.len C).toRingHom = truncReduction C a.len 1 := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (chartReduction_mk C a.len 1 x).symm

/-- Every section at order one is the inverse to the chart identification. -/
theorem one_section (a : SimplexCategory) (s : ChartSection C a.len 1) :
    s.hom = (chartTruncationOne a.len C).symm.toRingHom := by
  refine RingHom.ext fun x => (chartTruncationOne a.len C).injective ?_
  exact (RingHom.congr_fun (one_reduction C a) (s.hom x)).trans
    ((RingHom.congr_fun s.reduce x).trans ((chartTruncationOne a.len C).apply_symm_apply x).symm)

/-- The two order-one sections commute over the actual change of chart rings. -/
theorem one_change (t : C ⟶ D) (θ : a ⟶ b) (s : ChartSection C a.len 1)
    (v : ChartSection D b.len 1) :
    v.hom.comp (baseChartMap t).toRingHom = (levelChange t θ 1).hom.toRingHom.comp s.hom := by
  have e := (one_section b v).trans (one_section b (s.change t θ le_rfl)).symm
  rw [e]
  exact s.change_comp t θ le_rfl

private theorem fibre_cartesian (t : C ⟶ D) :
    IsPullback (fibreSourceMap f t) (pullback.snd f D.U.hom) (pullback.snd f C.U.hom)
      (Spec.map t.base.left.unop) := by
  refine IsPullback.of_right ?_ (fibreSourceMap_snd f t) (IsPullback.of_hasPullback f C.U.hom)
  rw [fibreSourceMap_fst, base_w]
  exact IsPullback.of_hasPullback _ _

private theorem change_spec (t : C ⟶ D) (θ : a ⟶ b) (s : ChartSection C a.len 1)
    (v : ChartSection D b.len 1) :
    Spec.map (CommRingCat.ofHom (levelChange t θ 1).hom.toRingHom) ≫ sectionSpec s =
      sectionSpec v ≫ Spec.map t.base.left.unop :=
  (Spec.map_comp _ _).symm.trans
    ((congrArg Spec.map (CommRingCat.hom_ext (one_change t θ s v).symm)).trans (Spec.map_comp _ _))

/-- The ambient map over an order-one chart change, induced by the map on `X_U`. -/
def chartMap (t : C ⟶ D) (θ : a ⟶ b) (s : ChartSection C a.len 1)
    (v : ChartSection D b.len 1) : ambientScheme f v ⟶ ambientScheme f s :=
  induced (ambientScheme_isPullback f s)
    ((ambientScheme_isPullback f v).paste_horiz (fibre_cartesian f t)) (change_spec t θ s v)

/-- The chart map projects to the specified morphism between the fibres of `f`. -/
theorem chartMap_source (t : C ⟶ D) (θ : a ⟶ b) (s : ChartSection C a.len 1)
    (v : ChartSection D b.len 1) :
    chartMap f t θ s v ≫ ambientToSource f s = ambientToSource f v ≫ fibreSourceMap f t :=
  induced_fst (ambientScheme_isPullback f s)
    ((ambientScheme_isPullback f v).paste_horiz (fibre_cartesian f t)) (change_spec t θ s v)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 190. At order one the ambient square
is cartesian over the change of chart, for any two sections. -/
theorem chart_isPullback (t : C ⟶ D) (θ : a ⟶ b) (s : ChartSection C a.len 1)
    (v : ChartSection D b.len 1) :
    IsPullback (chartMap f t θ s v) (ambientToBase f v) (ambientToBase f s)
      (Spec.map (CommRingCat.ofHom (levelChange t θ 1).hom.toRingHom)) :=
  induced_cartesian (ambientScheme_isPullback f s)
    ((ambientScheme_isPullback f v).paste_horiz (fibre_cartesian f t)) (change_spec t θ s v)

end First

variable [Smooth f] [IsProper f]

attribute [local instance] ambientScheme_proper ambientScheme_smooth

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The model
`RΓ(Z_n, Ω^•_{Z_n/D_n})` attached to one section. -/
@[expose] def model (a : SimplexCategory) (s : ChartSection C a.len n) :
    DerivedCategory (ModuleCat.{u} (levelRing C a n)) :=
  affineDeRhamModel (ambientToBase f s)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 190. Perfectness of the ambient model
by Tag 0FM0 for the smooth proper projection to the truncation. -/
theorem model_isPerfect (a : SimplexCategory) (s : ChartSection C a.len n) :
    StacksDraft.Perfect.IsPerfect (model f a s) :=
  isPerfect_affineDeRhamModel (ambientToBase f s)

section Scalars

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)

/-- Both derived extensions of scalars are left adjoint to the same restriction.
Use the unique isomorphism respecting the two adjunctions. -/
@[expose] def extensionIso :
    (totalDerivedExtensionScalars.{u, u, 0} σ).functor ≅
      (totalDerivedExtensionScalars.{u, u, u} σ).functor :=
  (totalDerivedExtensionScalars.{u, u, 0} σ).adjunction.leftAdjointUniq
    (totalDerivedExtensionScalars.{u, u, u} σ).adjunction

/-- The semilinear map attached to the specified Stacks comparison, in its original universe. -/
@[expose] def adjointMap {M : DerivedCategory (ModuleCat.{u} R)}
    {N : DerivedCategory (ModuleCat.{u} S)}
    (e : N ≅ (totalDerivedExtensionScalars.{u, u, u} σ).functor.obj M) :
    M ⟶ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategory.obj N :=
  (totalDerivedExtensionScalars.{u, u, u} σ).adjunction.homEquiv M N e.inv

/-- Transposing in the tower universe gives precisely the inverse Stacks map after
the canonical change of left adjoint. -/
theorem transpose_adjointMap {M : DerivedCategory (ModuleCat.{u} R)}
    {N : DerivedCategory (ModuleCat.{u} S)}
    (e : N ≅ (totalDerivedExtensionScalars.{u, u, u} σ).functor.obj M) :
    scalarTranspose σ (adjointMap σ e) = (extensionIso σ).hom.app M ≫ e.inv := by
  unfold scalarTranspose adjointMap extensionIso
  rw [Equiv.symm_apply_eq, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]

private theorem transfer {M P : DerivedCategory (ModuleCat.{u} R)}
    {N Q : DerivedCategory (ModuleCat.{u} S)}
    (e : N ≅ (totalDerivedExtensionScalars.{u, u, u} σ).functor.obj M)
    (φ : P ⟶ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategory.obj Q)
    (i : P ≅ M) (j : Q ≅ N)
    (w : i.hom ≫ adjointMap σ e = φ ≫ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategory.map j.hom) :
    IsIso (scalarTranspose σ φ) := by
  refine isIso_scalarTranspose_of_square σ φ _ i.hom j.hom w ?_
  rw [transpose_adjointMap]
  infer_instance

end Scalars

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 190. Tag 0FM0 at the cartesian
square for `D_q → D_r`, using the reduced section. -/
@[expose] def transitionIso (a : SimplexCategory) (h : r ≤ q) (s : ChartSection C a.len q) :
    model f a (reduceSection a h s) ≅
      (totalDerivedExtensionScalars.{u, u, u} (levelMap C a h).hom.toRingHom).functor.obj
        (model f a s) :=
  affineDeRhamModelBaseChangeIsoOfIsPullback (ambientToBase f s)
    (CommRingCat.ofHom (S := truncation (baseEnvelope C a.len) r)
      (levelMap C a h).hom.toRingHom) (transitionMap f a h s)
    (ambientToBase f (reduceSection a h s)) (transition_isPullback f a h s)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 190. Tag 0FM0 for the order-one
change of chart, with the actual map of ambient schemes. -/
@[expose] def chartIso (t : C ⟶ D) (θ : a ⟶ b) (s : ChartSection C a.len 1)
    (v : ChartSection D b.len 1) :
    model f b v ≅
      (totalDerivedExtensionScalars.{u, u, u} (levelChange t θ 1).hom.toRingHom).functor.obj
        (model f a s) :=
  affineDeRhamModelBaseChangeIsoOfIsPullback (ambientToBase f s)
    (CommRingCat.ofHom (S := truncation (baseEnvelope D b.len) 1)
      (levelChange t θ 1).hom.toRingHom) (chartMap f t θ s v)
    (ambientToBase f v) (chart_isPullback f t θ s v)

/-- Paper: Complete (II.3.5.2.6), pp. 188–190. Extension along the identification
`D₁ ≃ R` gives relative de Rham cohomology of `X_U / U`. -/
@[expose] def modelOneIso (a : SimplexCategory) (s : ChartSection C a.len 1) :
    (totalDerivedExtensionScalars.{u, u, 0} (chartTruncationOne a.len C).toRingHom).functor.obj
      (model f a s) ≅ affineDeRhamModel (pullback.snd f C.U.hom) := by
  refine (extensionIso _).app _ ≪≫ (affineDeRhamModelBaseChangeIsoOfIsPullback (ambientToBase f s)
    (CommRingCat.ofHom (S := C.U.left.unop) (chartTruncationOne a.len C).toRingHom)
    (ambientClosed f s) (pullback.snd f C.U.hom) ?_).symm
  rw [one_reduction C a]
  exact ambientClosed_isPullback f s

variable (g) in
/-- Paper: Complete Theorem II.3.5.2.2, proof, pp. 189–190. Comparison data needed
from the Čech–Alexander and smooth ambient calculations (GB Proposition 5.2.1 and
Theorem 6.2.1). Each isomorphism is for one section. The squares compare the given
row arrows with the adjoints of the geometric base change isomorphisms. -/
structure Comparison where
  /-- The row at order `n` computes the chosen ambient de Rham model. -/
  iso : ∀ (C : Chart g) (a : SimplexCategory) (n : ℕ+) (s : ChartSection C a.len n),
    (rowComplex f C a n).obj ≅ model f a s
  /-- Naturality for reduction of the chosen section. -/
  transition : ∀ (C : Chart g) (a : SimplexCategory) {q r : ℕ+} (h : r ≤ q)
    (s : ChartSection C a.len q),
    (iso C a q s).hom ≫ adjointMap (levelMap C a h).hom.toRingHom (transitionIso f a h s) =
      (rowTransition f C a h).hom ≫
        (ModuleCat.restrictScalars.{u} (levelMap C a h).hom.toRingHom).mapDerivedCategory.map
          (iso C a r (reduceSection a h s)).hom
  /-- Naturality for changes of base chart at order one. -/
  baseChange : ∀ {C D : Chart g} {a b : SimplexCategory} (t : C ⟶ D) (θ : a ⟶ b)
    (s : ChartSection C a.len 1) (v : ChartSection D b.len 1),
    (iso C a 1 s).hom ≫ adjointMap (levelChange t θ 1).hom.toRingHom (chartIso f t θ s v) =
      (rowBaseChange f t θ 1).hom ≫
        (ModuleCat.restrictScalars.{u} (levelChange t θ 1).hom.toRingHom).mapDerivedCategory.map
          (iso D b 1 v).hom

variable {f}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 190. The comparison gives base change
for every transition, without choosing a compatible family of sections. -/
theorem Comparison.transition_isIso (c : Comparison g f) (C : Chart g) (a : SimplexCategory)
    (h : r ≤ q) :
    IsIso (scalarTranspose (levelMap C a h).hom.toRingHom (rowTransition f C a h).hom) := by
  obtain ⟨s⟩ := nonempty_chartSection C a.len q
  exact transfer _ (transitionIso f a h s) _ (c.iso C a q s) (c.iso C a r (reduceSection a h s))
    (c.transition C a h s)

/-- Paper: Complete Theorem II.3.5.2.2, proof, pp. 189–190. The two comparison squares
give all three finite-level inputs to the perfect tower. -/
theorem Comparison.finiteLevels (c : Comparison g f) : FiniteLevels (g := g) f where
  isPerfect C a n := by
    obtain ⟨s⟩ := nonempty_chartSection C a.len n
    exact StacksDraft.Perfect.isPerfect_of_iso (c.iso C a n s) (model_isPerfect f a s)
  transition C a n := c.transition_isIso C a (PerfectTower.succ_le (Nat.le_succ n))
  baseChange {C D a b} t θ := by
    obtain ⟨s⟩ := nonempty_chartSection C a.len 1
    obtain ⟨v⟩ := nonempty_chartSection D b.len 1
    exact transfer _ (chartIso f t θ s v) _ (c.iso C a 1 s) (c.iso D b 1 v)
      (c.baseChange t θ s v)

/-- Paper: Complete (II.3.5.2.6), pp. 188–190. Under the comparison, the order-one
row over `D₁ ≃ R` gives the relative de Rham complex of `X_U / U` in `D(R)`. -/
@[expose] def Comparison.rowOneIso (c : Comparison g f) (C : Chart g) (a : SimplexCategory)
    (s : ChartSection C a.len 1) :
    (totalDerivedExtensionScalars.{u, u, 0} (chartTruncationOne a.len C).toRingHom).functor.obj
      (rowComplex f C a 1).obj ≅ affineDeRhamModel (pullback.snd f C.U.hom) :=
  (totalDerivedExtensionScalars.{u, u, 0} (chartTruncationOne a.len C).toRingHom).functor.mapIso
    (c.iso C a 1 s) ≪≫ modelOneIso f a s

end Masullo.PartII.Chapter3.EtaleMixed.AmbientDeRham
