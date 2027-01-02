module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperPuncturedCochains_BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Paper: Complete Theorem I.3.5.3.2, p. 103. Affine Čech diagrams of finite open covers
over a separated base morphism. -/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperPunctured
open CategoryTheory Limits HomologicalComplex Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcSupport LiftConstants
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
universe u

open Support WidePullback

section Powers
variable {U X : Scheme.{u}} (q : U ⟶ X)

private def arrows (n : ℕ) : Fin (n + 1) → (U ⟶ X) := fun _ ↦ q

private def tailMap (n : ℕ) :
    widePullback X _ (arrows q (n+1)) ⟶ widePullback X _ (arrows q n) :=
  lift (base (arrows q (n+1))) (fun i ↦ π (arrows q (n+1)) i.succ)
    (fun i ↦ π_arrow (arrows q (n+1)) i.succ)

private theorem tail_proj (n : ℕ) (i : Fin (n+1)) :
    tailMap q n ≫ π (arrows q n) i = π (arrows q (n+1)) i.succ :=
  lift_π _ _ _ _ _

private theorem power_ext (n : ℕ) {V : Scheme.{u}}
    {a b : V ⟶ widePullback X _ (arrows q n)}
    (h : ∀ i, a ≫ π (arrows q n) i = b ≫ π (arrows q n) i) : a = b := by
  refine WidePullback.hom_ext _ _ _ h ?_
  rw [← π_arrow (arrows q n) 0, ← Category.assoc, h, Category.assoc]

private def successor (n : ℕ) :
    widePullback X _ (arrows q (n+1)) ≅ pullback q (base (arrows q n)) := by
  let b := base (arrows q n)
  let f := π (arrows q (n+1)) 0
  have w : f ≫ q = tailMap q n ≫ b :=
    (π_arrow (arrows q (n+1)) 0).trans (lift_base _ _ _ _).symm
  let d : Fin (n+2) → (pullback q b ⟶ U) :=
    Fin.cases (pullback.fst _ _) (fun i ↦ pullback.snd _ _ ≫ π (arrows q n) i)
  have hd (i) : d i ≫ arrows q (n+1) i = pullback.snd q b ≫ b := by
    cases i using Fin.cases with
    | zero => exact pullback.condition
    | succ j => exact (Category.assoc _ _ _).trans (congrArg (pullback.snd q b ≫ ·)
        (π_arrow (arrows q n) j))
  let l := WidePullback.lift _ d hd
  let k := pullback.lift f (tailMap q n) w
  have h0 : l ≫ f = pullback.fst q b := lift_π _ _ _ _ 0
  have hs (j : Fin (n+1)) : l ≫ π (arrows q (n+1)) j.succ =
      pullback.snd q b ≫ π (arrows q n) j := lift_π _ _ _ _ j.succ
  refine ⟨k, l, ?_, ?_⟩
  · refine power_ext q _ fun i ↦ ?_
    rw [Category.assoc, Category.id_comp]
    cases i using Fin.cases with
    | zero => exact (congrArg (k ≫ ·) h0).trans (pullback.lift_fst _ _ _)
    | succ j =>
      rw [hs, ← Category.assoc]
      exact (congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans (tail_proj q n j)
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      exact (congrArg (l ≫ ·) (pullback.lift_fst _ _ _)).trans h0
    · rw [Category.assoc, Category.id_comp]
      refine (congrArg (l ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
      refine power_ext q _ fun j ↦ ?_
      rw [Category.assoc, tail_proj, hs]

private theorem affine_power [IsAffine U] [IsAffineHom q] (n : ℕ) :
    IsAffine (widePullback X _ (arrows q n)) := by
  induction n with
  | zero =>
    let l : U ⟶ widePullback X _ (arrows q 0) :=
      lift q (fun _ ↦ 𝟙 U) (fun _ ↦ Category.id_comp q)
    have : IsIso (π (arrows q 0) 0) := by
      refine ⟨l, power_ext q _ ?_, lift_π _ _ _ _ _⟩
      intro i
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [Category.assoc, Category.id_comp]
      exact (congrArg (_ ≫ ·) (show l ≫ π (arrows q 0) 0 = 𝟙 U from lift_π _ _ _ _ _)).trans
        (Category.comp_id _)
    exact IsAffine.of_isIso (π (arrows q 0) 0)
  | succ n ih => exact IsAffine.of_isIso (successor q n).hom

private def nerveAug :
    (Functor.const SimplexCategory).obj (op X) ⟶ (Arrow.mk q).cechNerve.rightOp where
  app n := (base (arrows q n.len)).op
  naturality _ _ _ := (Category.id_comp _).trans
    (congrArg Quiver.Hom.op (WidePullback.lift_base _ _ _ _)).symm

private theorem vertex (n : SimplexCategory) (i : Fin (n.len+1)) :
    ((Arrow.mk q).cechNerve.rightOp.map (SimplexCategory.const ⦋0⦌ n i)).unop ≫
      π (arrows q 0) 0 = π (arrows q n.len) i :=
  WidePullback.lift_π _ _ _ _ 0

private theorem isNerve : IsCech _ (nerveAug q) where
  lift n V g a ha := by
    let l : V ⟶ widePullback X _ (arrows q n.len) :=
      lift g (fun i ↦ a i ≫ π (arrows q 0) 0)
        (fun i ↦ (Category.assoc _ _ _).trans
          ((congrArg (a i ≫ ·) (π_arrow (arrows q 0) 0)).trans (ha i)))
    refine ⟨l, fun i ↦ power_ext q 0 fun j ↦ ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    erw [Category.assoc, vertex]
    exact WidePullback.lift_π _ _ _ _ _
  ext n V h k w := by
    refine power_ext q n.len fun i ↦ ?_
    erw [← vertex, ← Category.assoc, w, Category.assoc]
end Powers

section Spectra
variable {X : Scheme.{u}} {D : SimplexCategory ⥤ Scheme.{u}ᵒᵖ}
  [∀ n, IsAffine (D.obj n).unop]

private def toSpectra : D ⟶ spectra (D ⋙ Scheme.Γ) where
  app n := (D.obj n).unop.isoSpec.inv.op
  naturality _ _ k := congrArg Quiver.Hom.op (Scheme.isoSpec_inv_naturality (D.map k).unop).symm

private theorem isoSquare {A B C : Scheme.{u}} (i : A ⟶ B) [IsIso i] (f : B ⟶ C) :
    IsPullback i (i ≫ f) f (𝟙 C) :=
  IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩

private theorem spectraCover {a : (Functor.const SimplexCategory).obj (op X) ⟶ D}
    (ha : Cover a) : Cover (a ≫ toSpectra) := by
  refine ha.change toSpectra (𝟙 _) _ fun n ↦ ?_
  change IsPullback (D.obj n).unop.isoSpec.inv
    ((D.obj n).unop.isoSpec.inv ≫ (a.app n).unop) (a.app n).unop (𝟙 X)
  exact isoSquare (D.obj n).unop.isoSpec.inv ((a.app n).unop : _ ⟶ X)
end Spectra

section Family
variable {X : Scheme.{u}} (U : Scheme.OpenCover.{u} X) [Finite U.I₀]

/-- In degree n this is the ring of the (n+1)-fold fibre product of the disjoint
union of the charts over X. It keeps all ordered intersections in one affine scheme. -/
@[expose] def chartRings : SimplexCategory ⥤ CommRingCat.{u} :=
  (Arrow.mk (Sigma.desc U.f)).cechNerve.rightOp ⋙ Scheme.Γ

private theorem familyCover : Cover (nerveAug (Sigma.desc U.f)) := by
  refine ⟨isNerve _, Scheme.zariskiTopology_le_etaleTopology _ ?_⟩
  apply Scheme.mem_grothendieckTopology_iff.mpr
  refine ⟨U, ?_⟩
  rintro _ _ ⟨i⟩
  let q := Sigma.desc U.f
  let l : U.X i ⟶ widePullback X _ (arrows q 0) :=
    lift (U.f i) (fun _ ↦ Sigma.ι U.X i) (fun _ ↦ Sigma.ι_comp_desc _ _)
  exact ⟨_, l, _, Presieve.singleton.mk, lift_base _ _ _ _⟩

variable {R : CommRingCat.{u}} (f : X ⟶ Spec R) [IsSeparated f] [∀ i, IsAffine (U.X i)]

include f in
private theorem affine_levels (n : SimplexCategory) :
    IsAffine (((Arrow.mk (Sigma.desc U.f)).cechNerve.rightOp.obj n).unop) := by
  have : IsAffineHom (Sigma.desc U.f) := IsAffineHom.of_comp _ f
  exact affine_power (Sigma.desc U.f) n.len

/-- The structural maps of all the affine levels to the model. -/
def chartAug : (Functor.const SimplexCategory).obj (op X) ⟶ spectra (chartRings U) := by
  have := affine_levels U f
  exact nerveAug (Sigma.desc U.f) ≫ toSpectra

/-- A finite affine open cover of a separated model gives an affine Čech diagram. -/
theorem chartCover : Cover (chartAug U f) := by
  have := affine_levels U f
  exact spectraCover (familyCover U)


/-- The open intersection indexed by an ordered nonempty tuple of charts. -/
@[expose] def intersection {n : SimplexCategory} (t : Fin (n.len+1) → U.I₀) : X.Opens :=
  ⨅ i, (U.f (t i)).opensRange

include f in
/-- Every intersection in the Čech diagram is affine. -/
theorem affine_intersection {n : SimplexCategory} (t : Fin (n.len+1) → U.I₀) :
    IsAffineOpen (intersection U t) := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from f]
    infer_instance
  exact IsAffineOpen.iInf fun i ↦ isAffineOpen_opensRange (U.f (t i))

private def tupleMap {n : SimplexCategory} (t : Fin (n.len+1) → U.I₀) :
    (intersection U t).toScheme ⟶ ((Arrow.mk (Sigma.desc U.f)).cechNerve.rightOp.obj n).unop := by
  let V := intersection U t
  have h (i) : Set.range V.ι ⊆ Set.range (U.f (t i)) := by
    rw [Scheme.Opens.range_ι]
    exact show V ≤ (U.f (t i)).opensRange from iInf_le _ i
  refine WidePullback.lift V.ι
    (fun i ↦ IsOpenImmersion.lift (U.f (t i)) V.ι (h i) ≫ Sigma.ι U.X (t i)) (fun i ↦ ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Sigma.ι_comp_desc U.f (t i))).trans
    (IsOpenImmersion.lift_fac _ _ _))

/-- Projection of the level ring onto the ring of a specified intersection. -/
def tupleRingMap {n : SimplexCategory} (t : Fin (n.len+1) → U.I₀) :
    (chartRings U).obj n ⟶ Γ((intersection U t).toScheme, ⊤) :=
  (tupleMap U t).appTop

private theorem toSpec_comp {A B C : Scheme.{u}} [IsAffine B] (l : A ⟶ B) (r : B ⟶ C) :
    A.toSpecΓ ≫ Spec.map l.appTop ≫ B.isoSpec.inv ≫ r = l ≫ r := by
  rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    Scheme.toSpecΓ_isoSpec_inv_assoc]

/-- The map of an individual intersection to the model is exactly its open inclusion. -/
theorem tuple_over {n : SimplexCategory} (t : Fin (n.len+1) → U.I₀) :
    (intersection U t).toScheme.toSpecΓ ≫ Spec.map (tupleRingMap U t) ≫
      ((chartAug U f).app n).unop = (intersection U t).ι := by
  have := affine_levels U f
  exact (toSpec_comp (tupleMap U t) (base (arrows (Sigma.desc U.f) n.len))).trans
    (lift_base _ _ _ _)

/-- On projecting a level to any ordered intersection, the completion map is the
one for that intersection. This applies to all three functors of the support sequence. -/
theorem tuple_completion (p : ℕ) {n : SimplexCategory} (t : Fin (n.len+1) → U.I₀)
    (P : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ) :
    P.map ((unit p).app ((chartRings U).obj n)) ≫
        P.map ((completion p).map (tupleRingMap U t)) =
      P.map (tupleRingMap U t) ≫
        P.map ((unit p).app Γ((intersection U t).toScheme, ⊤)) := by
  rw [← P.map_comp, ← P.map_comp]
  exact congrArg P.map ((unit p).naturality (tupleRingMap U t)).symm

/-- The projection to the tuple is restriction along the lift with the
indicated vertex summands and the common open inclusion as base. -/
theorem tupleRingMap_lift {n : SimplexCategory} (t : Fin (n.len + 1) → U.I₀) :
    tupleRingMap U t =
      let V := intersection U t
      let h (i) : Set.range V.ι ⊆ Set.range (U.f (t i)) := by
        rw [Scheme.Opens.range_ι]
        exact show V ≤ (U.f (t i)).opensRange from iInf_le _ i
      (WidePullback.lift V.ι
        (fun i => IsOpenImmersion.lift (U.f (t i)) V.ι (h i) ≫ Sigma.ι U.X (t i))
        (fun i => (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Sigma.ι_comp_desc U.f (t i))).trans
            (IsOpenImmersion.lift_fac _ _ _)))).appTop := by rfl
end Family
end Masullo.Complete.BettiLattices.FormalGluing.ProperPunctured
