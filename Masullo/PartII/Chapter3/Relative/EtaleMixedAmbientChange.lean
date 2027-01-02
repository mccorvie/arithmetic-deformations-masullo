module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientChange_Joint

/-!
# The ordinary de Rham diagram of the mixed lifts

Complete II.3.5.2.2, pp. 189–190. The complexes are nonnegative complexes of
small modules. The direction of a chart arrow is the direction on rings.
Transport of a fibre chart precedes the change of base.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.AmbientChange

open AlgebraicGeometry CategoryTheory Crystalline DividedPowers
open Masullo.PartII.Chapter2 SpecialDiagonal SmoothLift CrisNerve AmbientForms
open KaehlerDifferential (deRhamComplex)

universe u

section Pullbacks

variable {R S T B C D : Type u} [CommRing R] [CommRing S] [CommRing T]
  [CommRing B] [CommRing C] [CommRing D] [Algebra R B] [Algebra S C] [Algebra T D]

/-- Identity on the base and algebra induces identity on every ordinary form. -/
theorem pull_id (σ : R →+* R) (f : B →+* B)
    (hf : f.comp (algebraMap R B) = (algebraMap R B).comp σ)
    (hσ : σ = RingHom.id R) (he : f = RingHom.id B)
    {k : ℕ} (x : (deRhamComplex R B).X k) :
    (pull σ f hf).f k x = x := by
  let i := ModuleCat.restrictScalarsId'App σ hσ ((deRhamComplex R B).X k)
  suffices (pull σ f hf).f k = i.inv from ConcreteCategory.congr_hom this x
  apply deRham_ext
  intro b w
  refine (pull_apply σ f hf b w).trans ?_
  subst f
  rfl

/-- Composition of ordinary pullbacks, comparing values in the final module
independently of the way scalar restrictions are parenthesized. -/
theorem pull_comp (σ : R →+* S) (τ : S →+* T) (ρ : R →+* T)
    (f : B →+* C) (p : C →+* D) (q : B →+* D)
    (hf : f.comp (algebraMap R B) = (algebraMap S C).comp σ)
    (hp : p.comp (algebraMap S C) = (algebraMap T D).comp τ)
    (hq : q.comp (algebraMap R B) = (algebraMap T D).comp ρ)
    (hρ : τ.comp σ = ρ) (he : p.comp f = q) {k : ℕ} (x : (deRhamComplex R B).X k) :
    (pull τ p hp).f k ((pull σ f hf).f k x) = (pull ρ q hq).f k x := by
  let i := ModuleCat.restrictScalarsComp'App σ τ ρ hρ.symm ((deRhamComplex T D).X k)
  suffices (pull σ f hf).f k ≫ (ModuleCat.restrictScalars σ).map ((pull τ p hp).f k) =
      (pull ρ q hq).f k ≫ i.hom from ConcreteCategory.congr_hom this x
  apply deRham_ext
  intro b w
  refine Eq.trans ?_ (pull_apply ρ q hq b w).symm
  refine (congrArg ((pull τ p hp).f k) (pull_apply σ f hf b w)).trans ?_
  refine (pull_apply τ p hp (f b) (f ∘ w)).trans ?_
  subst q
  rfl

end Pullbacks

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]
  {M M₁ M₂ : MixedChart g f} {a a₁ a₂ : SimplexCategory} {n n₁ n₂ : ℕ+}

attribute [local instance] CrisNerve.finiteType ambientSmooth

/-- Paper: Complete II.3.5.2.2, p. 189. Ordinary forms on the affine lift at one order. -/
@[expose] def ordinary (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+)
    (s : ChartSection M.base a.len n) :
    CochainComplex (ModuleCat.{u} (truncation (baseEnvelope M.base a.len) n)) ℕ :=
  deRhamComplex (truncation (baseEnvelope M.base a.len) n) (ambientObject M a n s).B

section Maps

variable (e : M ⟶ M₁) (θ : a ⟶ a₁) (s : ChartSection M.base a.len n)
  (s₁ : ChartSection M₁.base a₁.len n₁)

local notation "σ(" i ")" => DPMorphism.toRingHom (baseTruncationMap (MixedChart.Hom.base e) θ i)

/-- Paper: Complete II.3.5.2.2, p. 190. Pullback for compatible lifts over
a mixed chart map, allowing the order to decrease. -/
@[expose] def ordinaryMap (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom = (σ(hn)).comp s.hom) :
    ordinary M a n s ⟶ (restrict σ(hn)).obj (ordinary M₁ a₁ n₁ s₁) :=
  pull (B := (ambientObject M a n s).B) (C := (ambientObject M₁ a₁ n₁ s₁).B)
    σ(hn) (chartAmbientMap e θ hn s s₁ h).toRingHom (chartAmbientMap_structure e θ hn s s₁ h)

/-- The identity on a mixed chart induces the identity on ordinary forms. -/
theorem ordinaryMap_id (a : SimplexCategory) (s : ChartSection M.base a.len n)
    {k : ℕ} (x : (ordinary M a n s).X k) :
    (ordinaryMap (𝟙 M) (𝟙 a) s s (le_refl n) (identity_square M a s)).f k x = x := by
  let h := identity_square M a s
  refine pull_id (B := (ambientObject M a n s).B)
    (baseTruncationMap (𝟙 M.base) (𝟙 a) (le_refl n)).toRingHom
    (chartAmbientMap (𝟙 M) (𝟙 a) (le_refl n) s s h).toRingHom
    (chartAmbientMap_structure (𝟙 M) (𝟙 a) (le_refl n) s s h)
    (congrArg DPMorphism.toRingHom baseTruncationMap_id) ?_ x
  refine ambient_hom_ext ?_ ?_
  · exact (chartAmbientMap_structure (𝟙 M) (𝟙 a) (le_refl n) s s h).trans
      (congrArg (fun u ↦ (chartAmbientStructure M a.len n s).toRingHom.comp u.toRingHom)
        (baseTruncationMap_id (C := M.base) (a := a) (n := n)))
  · exact chartAmbientMap_fibre (𝟙 M) (𝟙 a) (le_refl n) s s h

/-- Successive changes of the chart, simplex and order on ordinary forms. -/
theorem ordinaryMap_comp (e₁ : M₁ ⟶ M₂) (θ₁ : a₁ ⟶ a₂) (s₂ : ChartSection M₂.base a₂.len n₂)
    (hn : n₁ ≤ n) (hm : n₂ ≤ n₁)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom = (σ(hn)).comp s.hom)
    (h₁ : s₂.hom.comp (baseChartMap e₁.base).toRingHom =
      (baseTruncationMap e₁.base θ₁ hm).toRingHom.comp s₁.hom)
    (h₂ : s₂.hom.comp (baseChartMap (e ≫ e₁).base).toRingHom =
      (baseTruncationMap (e ≫ e₁).base (θ ≫ θ₁) (hm.trans hn)).toRingHom.comp s.hom)
    {k : ℕ} (x : (ordinary M a n s).X k) :
    (ordinaryMap e₁ θ₁ s₁ s₂ hm h₁).f k ((ordinaryMap e θ s s₁ hn h).f k x) =
      (ordinaryMap (e ≫ e₁) (θ ≫ θ₁) s s₂ (hm.trans hn) h₂).f k x :=
  pull_comp (B := (ambientObject M a n s).B) (C := (ambientObject M₁ a₁ n₁ s₁).B)
    (D := (ambientObject M₂ a₂ n₂ s₂).B)
    σ(hn) (baseTruncationMap e₁.base θ₁ hm).toRingHom
    (baseTruncationMap (e ≫ e₁).base (θ ≫ θ₁) (hm.trans hn)).toRingHom
    (chartAmbientMap e θ hn s s₁ h).toRingHom (chartAmbientMap e₁ θ₁ hm s₁ s₂ h₁).toRingHom
    (chartAmbientMap (e ≫ e₁) (θ ≫ θ₁) (hm.trans hn) s s₂ h₂).toRingHom
    (chartAmbientMap_structure e θ hn s s₁ h) (chartAmbientMap_structure e₁ θ₁ hm s₁ s₂ h₁)
    (chartAmbientMap_structure (e ≫ e₁) (θ ≫ θ₁) (hm.trans hn) s s₂ h₂)
    (congrArg DPMorphism.toRingHom (baseTruncationMap_comp e.base θ hn e₁.base θ₁ hm))
    (congrArg DPMorphism.toRingHom (chartAmbientMap_comp e θ hn e₁ θ₁ hm s s₁ s₂ h h₁ h₂)) x

end Maps

section

private theorem path (e : M ⟶ M₁) (θ : a ⟶ a₁) (e₁ : M₁ ⟶ M₂) (θ₁ : a₁ ⟶ a₂)
    (d : M ⟶ M₂) (η : a ⟶ a₂) (he : e ≫ e₁ = d) (hθ : θ ≫ θ₁ = η)
    (s : ChartSection M.base a.len n) (s₁ : ChartSection M₁.base a₁.len n₁)
    (s₂ : ChartSection M₂.base a₂.len n₂) (hn : n₁ ≤ n) (hm : n₂ ≤ n₁)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom)
    (h₁ : s₂.hom.comp (baseChartMap e₁.base).toRingHom =
      (baseTruncationMap e₁.base θ₁ hm).toRingHom.comp s₁.hom)
    (h₂ : s₂.hom.comp (baseChartMap d.base).toRingHom =
      (baseTruncationMap d.base η (hm.trans hn)).toRingHom.comp s.hom)
    {k : ℕ} (x : (ordinary M a n s).X k) :
    (ordinaryMap e₁ θ₁ s₁ s₂ hm h₁).f k ((ordinaryMap e θ s s₁ hn h).f k x) =
      (ordinaryMap d η s s₂ (hm.trans hn) h₂).f k x := by
  subst d η
  exact ordinaryMap_comp e θ s s₁ e₁ θ₁ s₂ hn hm h h₁ h₂ x

private def linearize {R : Type u} [CommRing R] {σ : R →+* R} (h : σ = RingHom.id R)
    {P Q : CochainComplex (ModuleCat.{u} R) ℕ} (p : P ⟶ (restrict σ).obj Q) : P ⟶ Q :=
  p ≫ ((ModuleCat.restrictScalarsId' σ h).hom.mapHomologicalComplex (.up ℕ)).app Q ≫
    (Functor.mapHomologicalComplexIdIso (ModuleCat.{u} R) (.up ℕ)).hom.app Q

end

section Fibre

variable (f) (C : Chart g) (a : SimplexCategory) (n : ℕ+) (s : ChartSection C a.len n)
  {W W₁ W₂ : Chart (fibreStructure f C)}

local notation "pair(" U ")" => (MixedChart.mk C U : MixedChart g f)
local notation "inc" => fibreInclusion f C
local notation "Dn" => truncation (baseEnvelope C a.len) n

/-- The ordinary restriction on fibre charts, linear over the fixed base. -/
def fibreMap (τ : W ⟶ W₁) :
    ordinary pair(W) a n s ⟶ ordinary pair(W₁) a n s :=
  linearize (σ := (baseTruncationMap (𝟙 C) (𝟙 a) (le_refl n)).toRingHom)
    (congrArg DPMorphism.toRingHom baseTruncationMap_id)
    (ordinaryMap ((inc).map τ) (𝟙 a) s s (le_refl n) (identity_square pair(W) a s))

/-- Restriction is the mixed pullback with identity base, including in degree zero. -/
theorem fibreMap_apply (τ : W ⟶ W₁) {k : ℕ} (x : (ordinary pair(W) a n s).X k) :
    (fibreMap f C a n s τ).f k x =
    (ordinaryMap ((inc).map τ) (𝟙 a) s s (le_refl n) (identity_square pair(W) a s)).f k x := by
  rfl

section

private theorem fibre_id (W : Chart (fibreStructure f C)) :
    fibreMap f C a n s (𝟙 W) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine (fibreMap_apply f C a n s (𝟙 W) x).trans ?_
  exact ordinaryMap_id (M := pair(W)) a s x

private theorem fibre_comp (τ : W ⟶ W₁) (υ : W₁ ⟶ W₂) :
    fibreMap f C a n s (τ ≫ υ) =
      fibreMap f C a n s (W := W) (W₁ := W₁) τ ≫ fibreMap f C a n s (W := W₁) (W₁ := W₂) υ := by
  apply HomologicalComplex.Hom.ext
  funext k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (path ((inc).map τ) (𝟙 a) ((inc).map υ) (𝟙 a) ((inc).map (τ ≫ υ)) (𝟙 a)
    ((inc).map_comp τ υ).symm (Category.id_comp _) s s s le_rfl le_rfl
    (identity_square pair(W) a s) (identity_square pair(W₁) a s)
    (identity_square pair(W) a s) x).symm

end

/-- Paper: Complete II.3.5.2.2, p. 189. The ordinary de Rham diagram on affine
étale charts with their lists of generators, at a fixed section and order. -/
@[expose] def diagram : Chart (fibreStructure f C) ⥤ CochainComplex (ModuleCat.{u} Dn) ℕ where
  obj W := ordinary pair(W) a n s
  map τ := fibreMap f C a n s τ
  map_id W := by exact fibre_id f C a n s W
  map_comp τ υ := by exact fibre_comp f C a n s τ υ

end Fibre

section Naturality

variable {C C₁ : Chart g} (θ : a ⟶ a₁) (s : ChartSection C a.len n)
  (s₁ : ChartSection C₁ a₁.len n₁)

section

private theorem square {W V : Chart (fibreStructure f C)} {W₁ V₁ : Chart (fibreStructure f C₁)}
    (τ : W ⟶ V) (υ : W₁ ⟶ V₁)
    (e : (fibreInclusion f C).obj W ⟶ (fibreInclusion f C₁).obj W₁)
    (d : (fibreInclusion f C).obj V ⟶ (fibreInclusion f C₁).obj V₁)
    (w : (fibreInclusion f C).map τ ≫ d = e ≫ (fibreInclusion f C₁).map υ)
    (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom)
    (j : s₁.hom.comp (baseChartMap d.base).toRingHom =
      (baseTruncationMap d.base θ hn).toRingHom.comp s.hom)
    {k : ℕ} (x : ((diagram f C a n s).obj W).X k) :
    (ordinaryMap d θ s s₁ hn j).f k (((diagram f C a n s).map τ).f k x) =
      ((diagram f C₁ a₁ n₁ s₁).map υ).f k ((ordinaryMap e θ s s₁ hn h).f k x) := by
  let l := (fibreInclusion f C).map τ
  let r := (fibreInclusion f C₁).map υ
  have hd : s₁.hom.comp (baseChartMap (l ≫ d).base).toRingHom =
      (baseTruncationMap (l ≫ d).base θ hn).toRingHom.comp s.hom := by
    have hb : (l ≫ d).base = d.base := Category.id_comp d.base
    rw [hb]
    exact j
  exact (path l (𝟙 a) d θ (l ≫ d) θ rfl (Category.id_comp θ) s s s₁ le_rfl hn
    (identity_square ((fibreInclusion f C).obj W) a s) j hd x).trans
      (path e θ r (𝟙 a₁) (l ≫ d) θ w.symm (Category.comp_id θ) s s₁ s₁ hn le_rfl
        h (identity_square ((fibreInclusion f C₁).obj W₁) a₁ s₁) hd x).symm

end

variable (f)

/-- Paper: Complete II.3.5.2.2, p. 190. The map of diagrams for a decrease
of order uses the induced section on the target. -/
@[expose] def transition (a : SimplexCategory) (s : ChartSection C a.len n) (hn : n₁ ≤ n) :
    diagram f C a n s ⟶ diagram f C a n₁ (s.change (𝟙 C) (𝟙 a) hn) ⋙
      restrict (baseTruncationMap (𝟙 C) (𝟙 a) hn).toRingHom where
  app W := ordinaryMap (𝟙 ((fibreInclusion f C).obj W)) (𝟙 a) s _ hn
    (s.change_comp (𝟙 C) (𝟙 a) hn)
  naturality W V τ := by
    apply HomologicalComplex.Hom.ext
    funext k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact square (𝟙 a) s (s.change (𝟙 C) (𝟙 a) hn) τ τ (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) hn
      (s.change_comp (𝟙 C) (𝟙 a) hn) (s.change_comp (𝟙 C) (𝟙 a) hn) x

/-- Paper: Complete II.3.5.2.2, pp. 188–190. On the target fibre, compare
the source diagram after transport with the target diagram after restriction
of scalars. Both simplex and precision can change at the same time. -/
@[expose] def baseChange (t : C ⟶ C₁) (hn : n₁ ≤ n)
    (h : s₁.hom.comp (baseChartMap t).toRingHom =
      (baseTruncationMap t θ hn).toRingHom.comp s.hom) :
    transport f t ⋙ diagram f C a n s ⟶
      diagram f C₁ a₁ n₁ s₁ ⋙ restrict (baseTruncationMap t θ hn).toRingHom where
  app W := ordinaryMap ((transportLift f t).app W) θ s s₁ hn h
  naturality W V τ := by
    apply HomologicalComplex.Hom.ext
    funext k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact square θ s s₁ ((transport f t).map τ) τ ((transportLift f t).app W)
      ((transportLift f t).app V) ((transportLift f t).naturality τ) hn h h x

/-- At order one every pair of sections satisfies the compatibility square. -/
theorem one_square (t : C ⟶ C₁) (s : ChartSection C a.len 1) (s₁ : ChartSection C₁ a₁.len 1) :
    s₁.hom.comp (baseChartMap t).toRingHom =
      (baseTruncationMap t θ (le_refl 1)).toRingHom.comp s.hom := by
  have he : (chartTruncationOne a₁.len C₁).toRingHom = truncReduction C₁ a₁.len 1 := by
    refine RingHom.ext fun z ↦ ?_
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (chartReduction_mk C₁ a₁.len 1 z).symm
  refine RingHom.ext fun x ↦ (chartTruncationOne a₁.len C₁).injective ?_
  refine (RingHom.congr_fun he _).trans (Eq.trans ?_ (RingHom.congr_fun he _).symm)
  exact (RingHom.congr_fun s₁.reduce (baseChartMap t x)).trans
    ((RingHom.congr_fun (chartReduction_natural t θ (le_refl 1)) (s.hom x)).trans
      (congrArg (baseChartMap t) (RingHom.congr_fun s.reduce x))).symm

/-- Paper: Complete II.3.5.2.2, p. 190. Transport at the augmentation,
for arbitrary choices of the order-one sections. -/
@[expose] def baseChangeOne (t : C ⟶ C₁) (s : ChartSection C a.len 1)
    (s₁ : ChartSection C₁ a₁.len 1) :
    transport f t ⋙ diagram f C a 1 s ⟶
      diagram f C₁ a₁ 1 s₁ ⋙ restrict (baseTruncationMap t θ (le_refl 1)).toRingHom :=
  baseChange f θ s s₁ t le_rfl (one_square θ t s s₁)

end Naturality

end Masullo.PartII.Chapter3.EtaleMixed.AmbientChange
