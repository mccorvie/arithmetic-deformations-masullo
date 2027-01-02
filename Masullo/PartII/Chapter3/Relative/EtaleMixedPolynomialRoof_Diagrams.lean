module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPolynomialRoof_Laws

/-!
# The two comparisons over affine étale charts

The functors are over the actual base truncations. The same action on
mixed charts gives restriction within a fibre, order transitions, and
change of fibre by transport.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PolynomialRoof

open CategoryTheory AlgebraicGeometry DividedPowers Crystalline
open Masullo.PartII.Chapter2 SpecialDiagonal SmoothLift PolynomialChange
open AmbientForms (polynomial restrict identity_square)

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]
  {M M₁ M₂ : MixedChart g f} {a a₁ a₂ : SimplexCategory} {n n₁ n₂ : ℕ+}
  {C C₁ : Chart g}

attribute [local instance] CrisNerve.finiteType

variable (g f) in
/-- Complexes on mixed charts with semilinear maps for substitution in
the two sets of variables and reduction in the base order. -/
structure Action where
  obj : ∀ (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+),
    CochainComplex (ModuleCat.{u} (truncation (baseEnvelope M.base a.len) n)) ℕ
  map : ∀ {M M₁ : MixedChart g f} {a a₁ : SimplexCategory} {n n₁ : ℕ+}
    (e : M ⟶ M₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n), obj M a n ⟶
      (restrict (baseTruncationMap e.base θ hn).toRingHom).obj (obj M₁ a₁ n₁)
  identity : ∀ (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+) (k : ℕ)
    (x : (obj M a n).X k), (map (𝟙 M) (𝟙 a) (le_refl n)).f k x = x
  composition : ∀ {M M₁ M₂ : MixedChart g f} {a a₁ a₂ : SimplexCategory} {n n₁ n₂ : ℕ+}
    (e : M ⟶ M₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n) (d : M₁ ⟶ M₂) (η : a₁ ⟶ a₂) (hm : n₂ ≤ n₁)
    (k : ℕ) (x : (obj M a n).X k), (map d η hm).f k ((map e θ hn).f k x) =
      (map (e ≫ d) (θ ≫ η) (hm.trans hn)).f k x

variable (g f) in
/-- The action on the common polynomial total complex. -/
@[expose] def totals : Action g f where
  obj M a n := middle (polynomial M a n)
  map e θ hn := middleMap (block e θ hn)
  identity M a n := middle_id (block (𝟙 M) (𝟙 a) (le_refl n))
    (congrArg DPMorphism.toRingHom (baseTruncationMap_id (C := M.base) (a := a) (n := n)))
    (RingHom.congr_fun (block_id M a n))
  composition e θ hn d η hm := middle_comp (block e θ hn) (block d η hm)
    (block (e ≫ d) (θ ≫ η) (hm.trans hn))
    (congrArg DPMorphism.toRingHom (baseTruncationMap_comp e.base θ hn d.base η hm))
    (RingHom.congr_fun (block_comp e θ hn d η hm))

variable (g f) in
/-- The action on the Čech–Alexander complex of the structure rings. -/
@[expose] def cochains : Action g f where
  obj M a n := alternating (polynomial M a n)
  map e θ hn := alternatingMap (block e θ hn)
  identity M a n := alternating_id (block (𝟙 M) (𝟙 a) (le_refl n))
    (congrArg DPMorphism.toRingHom (baseTruncationMap_id (C := M.base) (a := a) (n := n)))
    (RingHom.congr_fun (block_id M a n))
  composition e θ hn d η hm := alternating_comp (block e θ hn) (block d η hm)
    (block (e ≫ d) (θ ≫ η) (hm.trans hn))
    (congrArg DPMorphism.toRingHom (baseTruncationMap_comp e.base θ hn d.base η hm))
    (RingHom.congr_fun (block_comp e θ hn d η hm))

namespace Action

variable (P : Action g f)

section

/-- Composition with explicitly identified endpoints in both index categories. -/
theorem path (e : M ⟶ M₁) (θ : a ⟶ a₁) (d : M₁ ⟶ M₂) (η : a₁ ⟶ a₂)
    (l : M ⟶ M₂) (δ : a ⟶ a₂) (he : e ≫ d = l) (hθ : θ ≫ η = δ)
    (hn : n₁ ≤ n) (hm : n₂ ≤ n₁) (k : ℕ) (x : (P.obj M a n).X k) :
    (P.map d η hm).f k ((P.map e θ hn).f k x) =
      (P.map l δ (hm.trans hn)).f k x := by
  subst l δ
  exact P.composition e θ hn d η hm k x

/-- Remove restriction along a ring map equal to the identity. -/
@[expose] def linearize {R : Type u} [CommRing R] {σ : R →+* R} (h : σ = RingHom.id R)
    {K L : CochainComplex (ModuleCat.{u} R) ℕ} (p : K ⟶ (restrict σ).obj L) : K ⟶ L :=
  p ≫ ((ModuleCat.restrictScalarsId' σ h).hom.mapHomologicalComplex (.up ℕ)).app L ≫
    (Functor.mapHomologicalComplexIdIso (ModuleCat.{u} R) (.up ℕ)).hom.app L

end

local notation "pair(" U ")" => Functor.obj (fibreInclusion f C) U

/-- Restriction to a single fibre over a fixed base simplex and order. -/
@[expose] def diagram (C : Chart g) (a : SimplexCategory) (n : ℕ+) :
    Chart (fibreStructure f C) ⥤ CochainComplex
      (ModuleCat.{u} (truncation (baseEnvelope C a.len) n)) ℕ where
  obj W := P.obj ((fibreInclusion f C).obj W) a n
  map τ := linearize (σ := (baseTruncationMap (𝟙 C) (𝟙 a) (le_refl n)).toRingHom)
    (congrArg DPMorphism.toRingHom baseTruncationMap_id)
    (P.map ((fibreInclusion f C).map τ) (𝟙 a) (le_refl n))
  map_id W := HomologicalComplex.Hom.ext (funext fun k ↦ ModuleCat.hom_ext
    (LinearMap.ext (P.identity ((fibreInclusion f C).obj W) a n k)))
  map_comp τ υ := HomologicalComplex.Hom.ext (funext fun k ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ (P.path ((fibreInclusion f C).map τ) (𝟙 a)
      ((fibreInclusion f C).map υ) (𝟙 a) ((fibreInclusion f C).map (τ ≫ υ)) (𝟙 a)
      ((fibreInclusion f C).map_comp τ υ).symm (Category.id_comp _) le_rfl le_rfl k x).symm))

section

/-- A square of mixed charts gives the same map on elements by either path. -/
theorem square {W V : Chart (fibreStructure f C)} {W₁ V₁ : Chart (fibreStructure f C₁)}
    (τ : W ⟶ V) (υ : W₁ ⟶ V₁)
    (e : pair(W) ⟶ (fibreInclusion f C₁).obj W₁)
    (d : pair(V) ⟶ (fibreInclusion f C₁).obj V₁)
    (w : (fibreInclusion f C).map τ ≫ d = e ≫ (fibreInclusion f C₁).map υ)
    (θ : a ⟶ a₁) (hn : n₁ ≤ n) (k : ℕ) (x : ((P.diagram C a n).obj W).X k) :
    (P.map d θ hn).f k (((P.diagram C a n).map τ).f k x) =
      ((P.diagram C₁ a₁ n₁).map υ).f k ((P.map e θ hn).f k x) :=
  (P.path ((fibreInclusion f C).map τ) (𝟙 a) d θ _ θ rfl (Category.id_comp θ)
    le_rfl hn k x).trans
    (P.path e θ ((fibreInclusion f C₁).map υ) (𝟙 a₁) _ θ w.symm (Category.comp_id θ)
      hn le_rfl k x).symm

end

/-- The semilinear arrow of diagrams for a reduction in base order. -/
@[expose] def transition (C : Chart g) (a : SimplexCategory) (hn : n₁ ≤ n) :
    P.diagram C a n ⟶ P.diagram C a n₁ ⋙
      restrict (baseTruncationMap (𝟙 C) (𝟙 a) hn).toRingHom where
  app W := P.map (𝟙 ((fibreInclusion f C).obj W)) (𝟙 a) hn
  naturality _ _ τ := HomologicalComplex.Hom.ext (funext fun k ↦ ModuleCat.hom_ext
    (LinearMap.ext (P.square τ τ (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (𝟙 a) hn k)))

/-- The semilinear arrow over the specified transport functor. -/
@[expose] def baseChange (t : C ⟶ C₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n) :
    transport f t ⋙ P.diagram C a n ⟶ P.diagram C₁ a₁ n₁ ⋙
      restrict (baseTruncationMap t θ hn).toRingHom where
  app W := P.map ((transportLift f t).app W) θ hn
  naturality W V τ := HomologicalComplex.Hom.ext (funext fun k ↦ ModuleCat.hom_ext
    (LinearMap.ext (P.square ((transport f t).map τ) τ ((transportLift f t).app W)
      ((transportLift f t).app V) ((transportLift f t).naturality τ) θ hn k)))

end Action

section Comparison

variable (f) (C : Chart g) (a : SimplexCategory) (n : ℕ+)

local notation "pair(" U ")" => Functor.obj (fibreInclusion f C) U

/-- The comparison to rings as a map of diagrams over the fibre. -/
@[expose] def toRings : (totals g f).diagram C a n ⟶ (cochains g f).diagram C a n where
  app W := left (polynomial pair(W) a n)
  naturality W V τ := by
    apply HomologicalComplex.Hom.ext
    funext k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (left_square (block ((fibreInclusion f C).map τ) (𝟙 a) (le_refl n))).symm k) x

/-- The comparison to ordinary forms as a map of diagrams over the fibre. -/
@[expose] def toForms (s : ChartSection C a.len n) :
    (totals g f).diagram C a n ⟶ AmbientChange.diagram f C a n s where
  app W := right pair(W) a n s
  naturality W V τ := by
    apply HomologicalComplex.Hom.ext
    funext k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Eq.trans ?_ (AmbientChange.fibreMap_apply f C a n s τ ((right pair(W) a n s).f k x)).symm
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (right_square ((fibreInclusion f C).map τ) (𝟙 a) (le_refl n) s s
        (identity_square pair(W) a s)).symm k) x

/-- The ring comparison is a quasi-isomorphism at each chart. -/
theorem toRings_quasiIso (W : Chart (fibreStructure f C)) :
    QuasiIso ((toRings f C a n).app W) :=
  left_quasiIso (polynomial pair(W) a n)

/-- The ordinary de Rham comparison is a quasi-isomorphism at each chart. -/
theorem toForms_quasiIso (s : ChartSection C a.len n) (W : Chart (fibreStructure f C)) :
    QuasiIso ((toForms f C a n s).app W) :=
  right_quasiIso pair(W) a n s

end Comparison

section Squares

variable (f)

/-- Order reduction on the two section-independent diagrams. -/
theorem toRings_transition (C : Chart g) (a : SimplexCategory) (h : n₁ ≤ n) :
    toRings f C a n ≫ (cochains g f).transition C a h =
      (totals g f).transition C a h ≫ Functor.whiskerRight (toRings f C a n₁)
        (restrict (baseTruncationMap (𝟙 C) (𝟙 a) h).toRingHom) :=
  NatTrans.ext (funext fun W ↦ left_square (block (𝟙 ((fibreInclusion f C).obj W)) (𝟙 a) h))

/-- Order reduction followed by evaluation on the induced section. -/
theorem toForms_transition (a : SimplexCategory) (s : ChartSection C a.len n) (h : n₁ ≤ n) :
    toForms f C a n s ≫ AmbientChange.transition f a s h =
      (totals g f).transition C a h ≫ Functor.whiskerRight
        (toForms f C a n₁ (s.change (𝟙 C) (𝟙 a) h))
        (restrict (baseTruncationMap (𝟙 C) (𝟙 a) h).toRingHom) :=
  NatTrans.ext (funext fun W ↦ right_square (𝟙 ((fibreInclusion f C).obj W)) (𝟙 a) h s _
    (s.change_comp (𝟙 C) (𝟙 a) h))

/-- The ring comparison respects transport across base charts. -/
theorem toRings_baseChange (t : C ⟶ C₁) (θ : a ⟶ a₁) (h : n₁ ≤ n) :
    Functor.whiskerLeft (transport f t) (toRings f C a n) ≫ (cochains g f).baseChange t θ h =
      (totals g f).baseChange t θ h ≫ Functor.whiskerRight (toRings f C₁ a₁ n₁)
        (restrict (baseTruncationMap t θ h).toRingHom) :=
  NatTrans.ext (funext fun W ↦ left_square (block ((transportLift f t).app W) θ h))

/-- The ordinary forms comparison respects transport for every compatible pair of sections. -/
theorem toForms_baseChange (t : C ⟶ C₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n)
    (s : ChartSection C a.len n) (v : ChartSection C₁ a₁.len n₁)
    (h : v.hom.comp (baseChartMap t).toRingHom = (baseTruncationMap t θ hn).toRingHom.comp s.hom) :
    Functor.whiskerLeft (transport f t) (toForms f C a n s) ≫ AmbientChange.baseChange f θ s v t hn h =
      (totals g f).baseChange t θ hn ≫ Functor.whiskerRight (toForms f C₁ a₁ n₁ v)
        (restrict (baseTruncationMap t θ hn).toRingHom) :=
  NatTrans.ext (funext fun W ↦ right_square ((transportLift f t).app W) θ hn s v h)

end Squares

end Masullo.PartII.Chapter3.EtaleMixed.PolynomialRoof
