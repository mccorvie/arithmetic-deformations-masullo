module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateEtaleReduction_Lifting
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import StacksFrontier.AlgebraicGeometry.Thickenings.Affine

/-!
# Affine charts of the formal étale site

Complete, Theorem II.3.8.3.1 and Proposition II.3.8.3.2, pp. 209–210. The formal étale charts of a
formal scheme have fibre products, computed at every precision. The charts whose reductions are
affine are stable under fibre products over affine charts.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti Masullo.Foundations.PrismaticSite

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}

section Product

variable {U V W : FormalEt Y} (f : U ⟶ V) (g : W ⟶ V)

private theorem target_square {X Z : PadicFormalTarget P} (h : X ⟶ Z) (n : ℕ) :
    IsPullback (X.step n) (h.app n) (h.app (n + 1)) (Z.step n) := by
  apply IsPullback.of_bot _ (h.naturality n) (Z.cartesian n)
  rw [h.over, h.over]
  exact X.cartesian n

private def productStep (n : ℕ) : pullback (f.left.app n) (g.left.app n) ⟶
    pullback (f.left.app (n + 1)) (g.left.app (n + 1)) :=
  pullback.lift (pullback.fst _ _ ≫ U.obj.step n) (pullback.snd _ _ ≫ W.obj.step n)
    (by rw [Category.assoc, f.left.naturality, ← Category.assoc, pullback.condition,
      Category.assoc, ← g.left.naturality, Category.assoc])

private theorem productStep_cartesian (n : ℕ) :
    IsPullback (productStep f g n) (pullback.snd _ _) (pullback.snd _ _) (W.obj.step n) := by
  apply IsPullback.of_right _ (show productStep f g n ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ W.obj.step n from pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [productStep, pullback.lift_fst, g.left.naturality]
  exact (IsPullback.of_hasPullback _ _).paste_horiz (target_square f.left n)

private def productTarget : PadicFormalTarget P where
  level n := pullback (f.left.app n) (g.left.app n)
  proj n := pullback.snd _ _ ≫ W.obj.proj n
  step := productStep f g
  cartesian n := (productStep_cartesian f g n).paste_vert (W.obj.cartesian n)

private def targetSnd : productTarget f g ⟶ W.obj where
  app _ := pullback.snd _ _
  over _ := rfl
  naturality n := (productStep_cartesian f g n).w

private def targetFst : productTarget f g ⟶ U.obj where
  app n := pullback.fst _ _
  over n := by
    change pullback.fst _ _ ≫ U.obj.proj n = pullback.snd _ _ ≫ W.obj.proj n
    rw [← f.left.over, ← Category.assoc, pullback.condition, Category.assoc, g.left.over]
  naturality _ := pullback.lift_fst _ _ _

private theorem target_comm : targetFst f g ≫ f.left = targetSnd f g ≫ g.left :=
  PadicFormalTarget.Hom.ext (funext fun _ => pullback.condition)

/-- The fibre product of two formal étale charts. -/
def product : FormalEt Y where
  obj := productTarget f g
  hom := targetSnd f g ≫ W.hom
  etale n := by
    have := FormalEt.etale_map f n
    have := W.etale n
    exact inferInstanceAs (Etale (pullback.snd (f.left.app n) (g.left.app n) ≫ W.hom.app n))

/-- The first projection of the fibre product of charts. -/
def productFst : product f g ⟶ U :=
  ⟨targetFst f g, by
    change targetFst f g ≫ U.hom = targetSnd f g ≫ W.hom
    rw [← f.w, ← Category.assoc, target_comm, Category.assoc, g.w]⟩

/-- The second projection of the fibre product of charts. -/
def productSnd : product f g ⟶ W := ⟨targetSnd f g, rfl⟩

/-- At every precision the fibre product of charts is the fibre product of schemes. -/
theorem product_level (n : ℕ) : IsPullback ((productFst f g).left.app n)
    ((productSnd f g).left.app n) (f.left.app n) (g.left.app n) :=
  IsPullback.of_hasPullback _ _

theorem product_comm : productFst f g ≫ f = productSnd f g ≫ g :=
  FormalEt.Hom.ext (target_comm f g)

/-- A square of charts which is cartesian at every precision is cartesian. -/
theorem isPullback_of_levels {T : FormalEt Y} {a : T ⟶ U} {b : T ⟶ W} (w : a ≫ f = b ≫ g)
    (h : ∀ n, IsPullback (a.left.app n) (b.left.app n) (f.left.app n) (g.left.app n)) :
    IsPullback a b f g := by
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => ?_) (fun s => ?_) (fun s => ?_) ?_⟩⟩
  · have e (n : ℕ) : s.fst.left.app n ≫ f.left.app n = s.snd.left.app n ≫ g.left.app n :=
      congrArg (fun q : s.pt ⟶ V => q.left.app n) s.condition
    have hl (n : ℕ) := (h n).lift_fst _ _ (e n)
    have hr (n : ℕ) := (h n).lift_snd _ _ (e n)
    refine ⟨⟨fun n => (h n).lift _ _ (e n), fun n => ?_, fun n => ?_⟩, ?_⟩
    · rw [← b.left.over, ← Category.assoc, hr, s.snd.left.over]
    · apply (h (n + 1)).hom_ext
      · rw [Category.assoc, hl, s.fst.left.naturality, Category.assoc, a.left.naturality,
          ← Category.assoc, hl]
      · rw [Category.assoc, hr, s.snd.left.naturality, Category.assoc, b.left.naturality,
          ← Category.assoc, hr]
    · rw [← s.snd.w, ← b.w, ← Category.assoc]
      exact congrArg (· ≫ W.hom) (PadicFormalTarget.Hom.ext (funext hr))
  · exact FormalEt.Hom.ext (PadicFormalTarget.Hom.ext (funext fun n => (h n).lift_fst _ _ _))
  · exact FormalEt.Hom.ext (PadicFormalTarget.Hom.ext (funext fun n => (h n).lift_snd _ _ _))
  · intro s m h₁ h₂
    apply FormalEt.Hom.ext
    apply PadicFormalTarget.Hom.ext
    funext n
    apply (h n).hom_ext
    · exact (congrArg (fun q : s.pt ⟶ U => q.left.app n) h₁).trans ((h n).lift_fst _ _ _).symm
    · exact (congrArg (fun q : s.pt ⟶ W => q.left.app n) h₂).trans ((h n).lift_snd _ _ _).symm

theorem product_isPullback : IsPullback (productFst f g) (productSnd f g) f g :=
  isPullback_of_levels f g (product_comm f g) (product_level f g)

end Product

/-- The formal étale site has fibre products. -/
theorem formalEt_hasPullbacks : HasPullbacks (FormalEt Y) :=
  have (U V W : FormalEt Y) (f : U ⟶ V) (g : W ⟶ V) : HasLimit (cospan f g) :=
    (product_isPullback f g).hasPullback
  hasPullbacks_of_hasLimit_cospan _

variable (Y) in
/-- The reduction of charts at one precision. -/
@[expose] def levelEt (n : ℕ) : FormalEt Y ⥤ Scheme.{u} where
  obj V := V.obj.level n
  map f := f.left.app n
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Reduction at one precision preserves fibre products. -/
theorem levelEt_preserves (n : ℕ) : PreservesLimitsOfShape WalkingCospan (levelEt Y n) :=
  ⟨fun {K} => by
    have h := (product_isPullback (K.map WalkingCospan.Hom.inl) (K.map WalkingCospan.Hom.inr))
    have : PreservesLimit (cospan (K.map WalkingCospan.Hom.inl) (K.map WalkingCospan.Hom.inr))
        (levelEt Y n) :=
      preservesLimit_of_preserves_limit_cone h.isLimit
        ((isLimitMapConePullbackConeEquiv _ h.w).symm
          (product_level (K.map WalkingCospan.Hom.inl) (K.map WalkingCospan.Hom.inr) n).isLimit)
    exact preservesLimit_of_iso_diagram _ (diagramIsoCospan K).symm⟩

variable (Y) in
/-- The formal étale charts all of whose reductions are affine. -/
@[expose] def affineCharts : Set (FormalEt Y) := {V | ∀ n, IsAffine (V.obj.level n)}

theorem mem_affineCharts (V : FormalEt Y) : V ∈ affineCharts Y ↔ ∀ n, IsAffine (V.obj.level n) := by
  rfl

section Refinement

/-- The transitions of a formal scheme are closed immersions. -/
theorem step_isClosedImmersion (X : PadicFormalTarget P) (n : ℕ) :
    IsClosedImmersion (X.step n) := by
  have h : IsClosedImmersion (baseStep P n) := by
    unfold baseStep
    apply IsClosedImmersion.spec_of_surjective
    let I := Ideal.span {(p : P.obj.carrier ⧸ P.obj.prism.ideal)}
    exact Ideal.Quotient.factor_surjective
      (show I ^ (n + 1 + 1) ≤ I ^ (n + 1) from Ideal.pow_le_pow_right (Nat.le_succ _))
  exact MorphismProperty.of_isPullback (X.cartesian n).flip h

private theorem isAffine_step (X : PadicFormalTarget P) (n : ℕ) (h : IsAffine (X.level n)) :
    IsAffine (X.level (n + 1)) :=
  Stacks.Thickenings.isAffine_of_isThickening (i := X.step n)
    ⟨step_isClosedImmersion X n, ContinuousForms.step_surjective X n⟩

/-- A chart is affine as soon as its special reduction is. -/
theorem mem_affineCharts_of_zero (V : FormalEt Y) (h : IsAffine (V.obj.level 0)) :
    V ∈ affineCharts Y := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact isAffine_step V.obj n ih

/-- Opens of the reductions of a formal scheme which correspond under the transitions. -/
private def CompatibleOpens (X : PadicFormalTarget P) (O : ∀ n, (X.level n).Opens) : Prop :=
  ∀ n, X.step n ⁻¹ᵁ O (n + 1) = O n

private theorem exists_opens (X : PadicFormalTarget P) (O₀ : (X.level 0).Opens) :
    ∃ O : ∀ n, (X.level n).Opens, O 0 = O₀ ∧ CompatibleOpens X O := by
  have hs (n : ℕ) (U : (X.level n).Opens) : ∃ V : (X.level (n + 1)).Opens, X.step n ⁻¹ᵁ V = U := by
    have h := HodgeTateChart.universal_step X n
    have hh : IsHomeomorph (X.step n) := h.universally_isHomeomorph _ _ _ .of_id_snd
    refine ⟨⟨X.step n '' U, hh.isOpenMap _ U.isOpen⟩, ?_⟩
    apply TopologicalSpace.Opens.ext
    exact Set.preimage_image_eq _ hh.injective
  choose next hnext using hs
  exact ⟨fun n => Nat.rec O₀ (fun n U => next n U) n, rfl, fun n => hnext n _⟩

private theorem open_cartesian {X Z : Scheme.{u}} (s : X ⟶ Z) (U : X.Opens) (V : Z.Opens)
    (h : s ⁻¹ᵁ V = U) : ∃ t : U.toScheme ⟶ V.toScheme, IsPullback t U.ι V.ι s := by
  subst h
  exact ⟨s ∣_ V, isPullback_morphismRestrict s V⟩

/-- Every point of a chart lies in the image of an open immersion from an affine chart. -/
theorem exists_affine_chart (V : FormalEt Y) (x : V.obj.level 0) :
    ∃ (W : FormalEt Y) (f : W ⟶ V), W ∈ affineCharts Y ∧ (∀ n, IsOpenImmersion (f.left.app n)) ∧
      ∃ y, f.left.app 0 y = x := by
  obtain ⟨_, ⟨O₀, hO, rfl⟩, hx, _⟩ :=
    (V.obj.level 0).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨O, h₀, hc⟩ := exists_opens V.obj O₀
  choose t ht using fun n => open_cartesian (V.obj.step n) (O n) (O (n + 1)) (hc n)
  let X : PadicFormalTarget P :=
    { level := fun n => (O n).toScheme
      proj := fun n => (O n).ι ≫ V.obj.proj n
      step := t
      cartesian := fun n => (ht n).paste_vert (V.obj.cartesian n) }
  let i : X ⟶ V.obj := ⟨fun n => (O n).ι, fun _ => rfl, fun n => (ht n).w⟩
  let W : FormalEt Y := ⟨X, i ≫ V.hom, fun n => by
    have := V.etale n
    exact inferInstanceAs (Etale ((O n).ι ≫ V.hom.app n))⟩
  refine ⟨W, ⟨i, rfl⟩, mem_affineCharts_of_zero W ?_,
    fun n => inferInstanceAs (IsOpenImmersion (O n).ι), ?_⟩
  · change IsAffine (O 0).toScheme
    rw [h₀]
    exact hO
  · refine ⟨⟨x, ?_⟩, rfl⟩
    rw [h₀]
    exact hx

/-- A finite jointly surjective family of affine charts over a chart. -/
structure AffineCover (V : FormalEt Y) (E : PreZeroHypercover.{u} V) : Prop where
  target : V ∈ affineCharts Y
  finite : Finite E.I₀
  source : ∀ i, E.X i ∈ affineCharts Y
  surjective : ∀ x : V.obj.level 0, ∃ i y, (E.f i).left.app 0 y = x

theorem AffineCover.sieve_mem {V : FormalEt Y} {E : PreZeroHypercover.{u} V}
    (h : AffineCover V E) : E.sieve₀ ∈ JEt Y V := by
  intro x
  obtain ⟨i, y, hy⟩ := h.surjective x
  exact ⟨E.X i, E.f i, Sieve.ofArrows_mk _ _ i, y, hy⟩

/-- Affine covers are jointly surjective at every precision. -/
theorem AffineCover.surjective_level {V : FormalEt Y} {E : PreZeroHypercover.{u} V}
    (h : AffineCover V E) (n : ℕ) (x : V.obj.level n) :
    ∃ i y, (E.f i).left.app n y = x := by
  obtain ⟨U, f, ⟨Z, a, b, ⟨i⟩, rfl⟩, y, hy⟩ := ContinuousForms.cover_level h.sieve_mem n x
  exact ⟨i, a.left.app n y, hy⟩

/-- Every covering sieve of an affine chart is refined by a finite affine cover. -/
theorem exists_affineCover (V : FormalEt Y) (hV : V ∈ affineCharts Y) (S : Sieve V)
    (hS : S ∈ JEt Y V) : ∃ E : PreZeroHypercover.{u} V, AffineCover V E ∧ E.sieve₀ ≤ S := by
  have loc (x : V.obj.level 0) : ∃ (W : FormalEt Y) (f : W ⟶ V), W ∈ affineCharts Y ∧ S f ∧
      ∃ y, f.left.app 0 y = x := by
    obtain ⟨U, f, hf, y, rfl⟩ := hS x
    obtain ⟨W, g, hW, _, z, rfl⟩ := exists_affine_chart U y
    exact ⟨W, g ≫ f, hW, S.downward_closed hf g, z, rfl⟩
  choose W f hW hf y hy using loc
  have hA : IsAffine (V.obj.level 0) := hV 0
  have ho (x : V.obj.level 0) : IsOpen (Set.range ((f x).left.app 0)) := by
    have := FormalEt.etale_map (f x) 0
    exact ((f x).left.app 0).isOpenMap.isOpen_range
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x, y x, hy x⟩)
  refine ⟨{ I₀ := s, X := fun i => W i, f := fun i => f i }, ⟨hV, ?_, fun i => hW i, ?_⟩, ?_⟩
  · exact inferInstanceAs (Finite s)
  · intro x
    obtain ⟨i, hi, z, hz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, z, hz⟩
  · rw [PreZeroHypercover.sieve₀, Sieve.ofArrows, Sieve.generate_le_iff]
    rintro Z g ⟨i⟩
    exact hf i

end Refinement

end Masullo.ADIV.PrimeComparison.LineCohomology
