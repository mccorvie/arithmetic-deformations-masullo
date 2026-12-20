module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Basic_Descent
import Masullo.PartIII.Chapter4.LubinTateCrystals.Basic_Extension_Imports

/-! Extension of Cartesian diagrams to crystals in Complete III.4.3.1.3, p. 326. -/

noncomputable section

namespace Masullo.ADIII.LTCrystals.Pullback

open NumberField IsDedekindDomain CategoryTheory Opposite AlgebraicGeometry Limits
open Masullo.ADIV ModuleCat

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory}

local notation "Site" => DeformationSiteObj M X

/-! ### Descent for finite affine refinements of étale covers

We use the pullback square of Complete III.4.2.4.1, p. 322, as in the
structure sheaf proof in `CompletedDeformation`. On an affine base a finite
affine refinement suffices. Its rings are jointly faithfully flat, so the
module descent lemma applies without a projectivity hypothesis. -/

section Covers

-- Pull back a fixed-chart arrow along any site arrow. The new object is
-- étale over the source chart via the first projection.
private theorem coverSquare {A T : DeformationSiteObj M X} (f : A ⟶ T)
    {W : (deformationChartScheme M T.chart).Etale}
    (g : DeformationSiteHom M ⟨T.chart, W⟩ T) (hi : g.chartHom = 𝟙 T.chart)
    (he : AlgebraicGeometry.Etale g.schemeHom) :
    ∃ (V : (deformationChartScheme M A.chart).Etale)
      (p : DeformationSiteHom M ⟨A.chart, V⟩ A)
      (q : DeformationSiteHom M ⟨A.chart, V⟩ ⟨T.chart, W⟩),
      p ≫ f = q ≫ g ∧ p.chartHom = 𝟙 A.chart ∧ AlgebraicGeometry.Etale p.schemeHom ∧
      IsPullback p.schemeHom q.schemeHom f.schemeHom g.schemeHom := by
  let u := pullback.fst f.schemeHom g.schemeHom
  let v := pullback.snd f.schemeHom g.schemeHom
  have hu : AlgebraicGeometry.Etale u :=
    inferInstanceAs (AlgebraicGeometry.Etale (pullback.fst f.schemeHom g.schemeHom))
  let V : (deformationChartScheme M A.chart).Etale :=
    MorphismProperty.Over.mk ⊤ (u ≫ A.etale.hom) inferInstance
  have hg : g.schemeHom ≫ T.etale.hom = W.hom := by
    rw [g.comm, hi, schemeMap_id]
    exact Category.comp_id W.hom
  have huv : u ≫ f.schemeHom = v ≫ g.schemeHom := pullback.condition
  let p : DeformationSiteHom M ⟨A.chart, V⟩ A :=
    ⟨𝟙 A.chart, u, by
      rw [schemeMap_id]
      exact (Category.comp_id (u ≫ A.etale.hom)).symm⟩
  let q : DeformationSiteHom M ⟨A.chart, V⟩ ⟨T.chart, W⟩ :=
    ⟨f.chartHom, v, by
      change v ≫ W.hom = (u ≫ A.etale.hom) ≫ deformationChartSchemeMap M f.chartHom
      rw [← hg, ← Category.assoc, ← huv, Category.assoc, f.comm, Category.assoc]⟩
  refine ⟨V, p, q, DeformationSiteHom.ext ?_ huv, rfl, hu, IsPullback.of_hasPullback _ _⟩
  change 𝟙 A.chart ≫ f.chartHom = f.chartHom ≫ g.chartHom
  rw [hi, Category.id_comp, Category.comp_id]

private theorem pullCover {A T : DeformationSiteObj M X} (s : Sieve T)
    (hs : ContainsDeformationCover M T s) (f : A ⟶ T) :
    ContainsDeformationCover M A (s.pullback f) := by
  intro x
  obtain ⟨W, g, hg, hi, he, y, hy⟩ := hs (f.schemeHom.base x)
  obtain ⟨V, p, q, h, hp, ep, H⟩ := coverSquare f g hi he
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback H x y hy.symm
  refine ⟨V, p, ?_, hp, ep, z, hz⟩
  rw [Sieve.pullback_apply, h]
  exact s.downward_closed hg q

private theorem affineRefine {o : Site} (s : Sieve o) (hs : ContainsDeformationCover M o s)
    (x : o.etale.left) :
    ∃ (W : (deformationChartScheme M o.chart).Etale) (f : DeformationSiteHom M ⟨o.chart, W⟩ o),
      s f ∧ f.chartHom = 𝟙 o.chart ∧ Etale f.schemeHom ∧ IsAffine W.left ∧
        x ∈ Set.range f.schemeHom.base := by
  obtain ⟨V, g, hg, hi, he, y, hy⟩ := hs x
  let U := V.left.affineCover
  let p := U.f (U.idx y)
  have hp : Etale p := inferInstanceAs (Etale (V.left.affineCover.f _))
  let W : (deformationChartScheme M o.chart).Etale :=
    MorphismProperty.Over.mk ⊤ (p ≫ V.hom) inferInstance
  let k : DeformationSiteHom M ⟨o.chart, W⟩ ⟨o.chart, V⟩ :=
    ⟨𝟙 o.chart, p, by rw [schemeMap_id]; exact (Category.comp_id _).symm⟩
  obtain ⟨z, hz⟩ := U.covers y
  let r : (⟨o.chart, W⟩ : Site) ⟶ o := k ≫ g
  refine ⟨W, r, s.downward_closed hg k, (Category.id_comp _).trans hi,
    inferInstanceAs (Etale (p ≫ g.schemeHom)),
    inferInstanceAs (IsAffine (V.left.affineCover.X (U.idx y))), z, ?_⟩
  exact (congrArg g.schemeHom.base hz).trans hy

private structure ChartCover (o : Site) where
  I : Type
  finite : Finite I
  W : I → (deformationChartScheme M o.chart).Etale
  f : ∀ i, DeformationSiteHom M ⟨o.chart, W i⟩ o
  hi : ∀ i, (f i).chartHom = 𝟙 o.chart
  he : ∀ i, Etale (f i).schemeHom
  ha : ∀ i, IsAffine (W i).left
  covers : ∀ x : o.etale.left, ∃ i, x ∈ Set.range (f i).schemeHom.base

variable {o : DeformationSiteObj M X}

private theorem finiteCover (ho : IsAffine o.etale.left)
    (s : Sieve o) (hs : ContainsDeformationCover M o s) :
    ∃ d : ChartCover (M := M) (X := X) o, ∀ i, s (d.f i) := by
  choose W f hf hi he ha hc using affineRefine s hs
  let U (x : o.etale.left) := Set.range (f x).schemeHom.base
  have hu : Set.univ ⊆ ⋃ x, U x := fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hc x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U
    (fun i ↦ (f i).schemeHom.isOpenMap.isOpen_range) hu
  have h (x : o.etale.left) : ∃ i : t, x ∈ U i.val := by
    obtain ⟨i, h⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
    obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨i, hi⟩, hx⟩
  exact ⟨⟨t, inferInstance, fun i ↦ W i, fun i ↦ f i, fun i ↦ hi i, fun i ↦ he i,
    fun i ↦ ha i, h⟩, fun i ↦ hf i⟩

private def ChartCover.family (d : ChartCover (M := M) (X := X) o) : Presieve o :=
  Presieve.ofArrows (fun i ↦ (⟨o.chart, d.W i⟩ : Site)) d.f

private theorem ChartCover.covering (d : ChartCover (M := M) (X := X) o) :
    ContainsDeformationCover M o (Sieve.generate d.family) := by
  intro x
  obtain ⟨i, hi⟩ := d.covers x
  exact ⟨_, d.f i, Sieve.le_generate d.family _ _ (.mk i), d.hi i, d.he i, hi⟩

variable {P : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)}

private theorem restriction_eq {C : Type 1} [Category.{0} C] (R : Cᵒᵖ ⥤ CommRingCat.{0})
    (P : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat)) {i j : Cᵒᵖ} (f : i ⟶ j) :
    Stacks.PresheafOfModules.restrictionBaseChange P f = chartPullback R P f :=
  ((extendRestrictScalarsAdj (R.map f).hom).homEquiv _ _).symm_apply_eq.mpr
    (chartPullback_homEquiv R P f).symm

-- Apply the ring criterion directly. Importing the larger affine-site
-- criterion would also load a second copy of Module.Flat.pi.
private theorem flatSections {U : Scheme.{0}} [IsAffine U] {I : Type} [Finite I]
    (V : I → Scheme.{0}) [∀ i, IsAffine (V i)] (f : ∀ i, V i ⟶ U) [∀ i, Flat (f i)]
    (hc : ∀ x : U, ∃ i, x ∈ Set.range (f i).base) :
    (RingHom.pi (fun i ↦ (f i).appTop.hom)).FaithfullyFlat := by
  apply RingHom.FaithfullyFlat.pi _ fun i ↦ (f i).flat_appTop
  intro p
  obtain ⟨x, hx⟩ := U.isoSpec.hom.surjective p
  obtain ⟨i, y, rfl⟩ := hc x
  refine ⟨i, (V i).isoSpec.hom y, ?_⟩
  exact (congrArg (fun k : V i ⟶ Spec Γ(U, ⊤) ↦ k y)
    (Scheme.isoSpec_hom_naturality (f i))).trans hx

private theorem ChartCover.flat (d : ChartCover (M := M) (X := X) o) (ho : IsAffine o.etale.left)
    (hP : OnAffines P) :
    Presieve.IsSheafFor (P.presheaf ⋙ forget _) d.family := by
  let V (i : d.I) : Site := ⟨o.chart, d.W i⟩
  have := d.finite
  have hA (i : d.I) : IsAffine (V i).etale.left := d.ha i
  have hE (i : d.I) : Etale (d.f i).schemeHom := d.he i
  have hF (i : d.I) : Flat (d.f i).schemeHom := inferInstance
  choose W p q hpq _ _ H using fun i j ↦ coverSquare (d.f i) (d.f j) (d.hi j) (d.he j)
  have hW (i j : d.I) : IsAffine (W i j).left :=
    IsAffine.of_isIso (H i j).isoPullback.hom
  refine Stacks.PresheafOfModules.isSheafFor_of_isIso_restrictionBaseChange
    (siteRings M X) P V d.f (fun i j ↦ ⟨(V i).chart, W i j⟩) p q hpq ?_ ?_
    (fun i ↦ by rw [restriction_eq]; exact hP (d.f i) ho (hA i))
    (fun i j ↦ by rw [restriction_eq]; exact hP (p i j ≫ d.f i) ho (hW i j))
  · exact flatSections (fun i ↦ (V i).etale.left)
      (fun i ↦ (d.f i).schemeHom) d.covers
  · exact fun i j ↦ isPushout_appTop_of_isPullback (H i j)

private theorem affine_sep (hP : OnAffines P) (ho : IsAffine o.etale.left)
    (s : Sieve o) (hs : ContainsDeformationCover M o s) {x y : P.obj (op o)}
    (h : ∀ ⦃u : Site⦄ (f : u ⟶ o), IsAffine u.etale.left → s f → P.map f.op x = P.map f.op y) :
    x = y := by
  obtain ⟨d, hd⟩ := finiteCover ho s hs
  apply (d.flat ho hP).isSeparatedFor.ext (t₁ := x) (t₂ := y)
  rintro _ _ ⟨i⟩
  exact h (d.f i) (d.ha i) (hd i)

private def BasisExt (P : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)) : Prop :=
  ∀ ⦃o : Site⦄ {x y : P.obj (op o)}, (∀ ⦃u : Site⦄ (f : u ⟶ o), IsAffine u.etale.left →
    P.map f.op x = P.map f.op y) → x = y

private theorem separated (hP : OnAffines P) (he : BasisExt P)
    (s : Sieve o) (hs : ContainsDeformationCover M o s) :
    Presieve.IsSeparatedFor (P.presheaf ⋙ forget _) s.arrows := by
  intro a x y hx hy
  apply he (o := o) (x := x) (y := y)
  intro u f hu
  refine affine_sep hP hu _ (pullCover s hs f) ?_
  intro v k _ hk
  exact (P.map_comp_apply f.op k.op x).symm.trans
    (((hx (k ≫ f) hk).trans (hy (k ≫ f) hk).symm).trans (P.map_comp_apply f.op k.op y))

private theorem affineSheaf (hP : OnAffines P) (he : BasisExt P) (ho : IsAffine o.etale.left)
    (s : Sieve o) (hs : ContainsDeformationCover M o s) :
    Presieve.IsSheafFor (P.presheaf ⋙ forget _) s.arrows := by
  obtain ⟨d, hd⟩ := finiteCover ho s hs
  have h : d.family ≤ s.arrows := by rintro _ _ ⟨i⟩; exact hd i
  exact Presieve.isSheafFor_subsieve_aux _ ((Sieve.generate_le_iff d.family s).2 h)
    ((Presieve.isSheafFor_iff_generate _).mp (d.flat ho hP))
    (fun _ f _ ↦ separated hP he _ (pullCover _ d.covering f))

private def atArrow (P : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    {u o : Site} (f : u ⟶ o) (x : P.obj (op o)) : P.obj (op u) := P.map f.op x

private theorem atArrow_comp (P : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    {v u o : Site} (k : v ⟶ u) (f : u ⟶ o) (x : P.obj (op o)) :
    atArrow P k (atArrow P f x) = atArrow P (k ≫ f) x :=
  (P.map_comp_apply f.op k.op x).symm

private def BasisGlue (P : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)) : Prop :=
  ∀ (o : Site) (x : ∀ u : Site, IsAffine u.etale.left → (u ⟶ o) → P.obj (op u)),
    (∀ (u v : Site) hu hv (f : u ⟶ o) (k : v ⟶ u), atArrow P k (x u hu f) = x v hv (k ≫ f)) →
      ∃ y : P.obj (op o), ∀ u hu (f : u ⟶ o), atArrow P f y = x u hu f

private theorem globalSheaf (hP : OnAffines P) (he : BasisExt P) (hg : BasisGlue P)
    (s : Sieve o) (hs : ContainsDeformationCover M o s) :
    Presieve.IsSheafFor (P.presheaf ⋙ forget _) s.arrows := by
  intro a ha
  have h (u : Site) (hu : IsAffine u.etale.left) (f : u ⟶ o) :
      ∃ x : P.obj (op u), ∀ ⦃v : Site⦄ (k : v ⟶ u) (hk : s (k ≫ f)),
        atArrow P k x = a (k ≫ f) hk :=
    (affineSheaf hP he hu _ (pullCover s hs f) (a.pullback f) (ha.pullback f)).exists
  choose x hx using h
  have hn (u v : Site) (hu : IsAffine u.etale.left) (hv : IsAffine v.etale.left)
      (f : u ⟶ o) (k : v ⟶ u) : atArrow P k (x u hu f) = x v hv (k ≫ f) := by
    refine affine_sep hP hv _ (pullCover s hs (k ≫ f)) ?_
    intro w t _ ht
    change atArrow P t (atArrow P k _) = atArrow P t _
    rw [atArrow_comp, hx _ _ _ _ ht, hx _ _ _ _ (show s ((t ≫ k) ≫ f) by rw [Category.assoc]; exact ht)]
    congr 1
  obtain ⟨y, hy⟩ := hg o x hn
  have hm : a.IsAmalgamation y := by
    intro u f hf
    refine he (o := u) (x := atArrow P f y) (y := a f hf) ?_
    intro v k hv
    change atArrow P k (atArrow P f y) = atArrow P k (a f hf)
    rw [atArrow_comp, hy _ hv]
    refine Eq.trans ?_ ((Presieve.compatible_iff_sieveCompatible a).mp ha f k hf)
    have ht := hx v hv (k ≫ f) (𝟙 v) (by rw [Category.id_comp]; exact s.downward_closed hf k)
    have hid (z : P.obj (op v)) : atArrow P (𝟙 v) z = z := by
      change P.map (𝟙 (op v)) z = _
      rw [P.map_id]
      rfl
    rw [hid] at ht
    exact ht.trans (by congr 1)
  exact ⟨y, hm, fun z hz ↦ separated hP he s hs a z y hz hm⟩

private theorem isCrystal_of_basis (hP : OnAffines P) (he : BasisExt P) (hg : BasisGlue P) :
    IsCrystal M X P := by
  refine ⟨?_, hP⟩
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab.{0})
  rw [isSheaf_iff_isSheaf_of_type]
  let Q := P.presheaf ⋙ forget Ab.{0}
  have le : deformationSiteTopology M X ≤ Sheaf.finestTopologySingle Q := by
    apply sInf_le
    intro T s hs A f
    exact globalSheaf hP he hg _ (pullCover s hs f)
  intro T s hs
  have h := le T hs T (𝟙 T)
  rw [Sieve.pullback_id] at h
  exact h

end Covers

/-! ### Extension from affine objects

A section on an arbitrary object is a compatible family on every affine
object mapping to it. A fixed affine cover detects equality, which allows
us to keep the section modules in the same universe as the input. -/

section Families

variable (P : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))

private def coeff {u o : Site} (f : u ⟶ o) : ModuleCat.{0} ((siteRings M X).obj (op o)) :=
  (restrictScalars ((siteRings M X).map f.op).hom).obj (P.obj (op u))

private def families (o : Site) : Submodule ((siteRings M X).obj (op o))
    (∀ u : Site, PLift (IsAffine u.etale.left) → ∀ f : u ⟶ o, coeff P f) where
  carrier := {x | ∀ (u v : Site) hu hv (f : u ⟶ o) (k : v ⟶ u),
    atArrow P k (x u ⟨hu⟩ f) = x v ⟨hv⟩ (k ≫ f)}
  zero_mem' := fun _ _ _ _ _ k ↦ map_zero (P.map k.op).hom
  add_mem' := fun {x y} hx hy u v hu hv f k ↦
    (map_add (P.map k.op).hom (x u ⟨hu⟩ f) (y u ⟨hu⟩ f)).trans
      (congrArg₂ (· + ·) (hx u v hu hv f k) (hy u v hu hv f k))
  smul_mem' := fun b x hx u v hu hv f k ↦ by
    have h := P.map_smul k.op ((siteRings M X).map f.op b) (x u ⟨hu⟩ f)
    have he : (siteRings M X).map k.op ((siteRings M X).map f.op b) =
        (siteRings M X).map (k ≫ f).op b :=
      congrArg (fun a ↦ a b) ((siteRings M X).map_comp f.op k.op).symm
    exact h.trans (congrArg₂ (fun (b : (siteRings M X).obj (op v)) (z : P.obj (op v)) ↦ b • z)
      he (hx u v hu hv f k))

private def get {o u : Site} (x : families P o) (f : u ⟶ o) (hu : IsAffine u.etale.left) :
    P.obj (op u) := x.val u ⟨hu⟩ f

private theorem get_comp {o u v : Site} (x : families P o) (f : u ⟶ o) (k : v ⟶ u)
    (hu : IsAffine u.etale.left) (hv : IsAffine v.etale.left) :
    atArrow P k (get P x f hu) = get P x (k ≫ f) hv := x.property u v hu hv f k

private theorem families_ext {o : Site} {x y : families P o}
    (h : ∀ (u : Site) (hu : IsAffine u.etale.left) (f : u ⟶ o), get P x f hu = get P y f hu) :
    x = y :=
  Subtype.ext (funext fun u ↦ funext fun hu ↦ funext fun f ↦ h u hu.down f)

private theorem smallFamilies (hP : OnAffines P) (o : Site) : Small.{0} (families P o) := by
  have ht : ContainsDeformationCover M o ⊤ :=
    fun x ↦ ⟨o.etale, 𝟙 o, trivial, rfl, inferInstanceAs (Etale (𝟙 o.etale.left)), x, rfl⟩
  choose W f _ hi he ha hc using affineRefine ⊤ ht
  let V (i : o.etale.left) : Site := ⟨o.chart, W i⟩
  let R := Presieve.ofArrows V f
  have hR : ContainsDeformationCover M o (Sieve.generate R) :=
    fun x ↦ ⟨_, f x, Sieve.le_generate R _ _ (.mk x), hi x, he x, hc x⟩
  let e (x : families P o) : ∀ i, P.obj (op (V i)) := fun i ↦ get P x (f i) (ha i)
  refine small_of_injective (f := e) ?_
  intro x y h
  apply families_ext P
  intro u hu p
  refine affine_sep hP hu _ (pullCover _ hR p) ?_
  intro v k hv hk
  change atArrow P k (get P x p hu) = atArrow P k (get P y p hu)
  rw [get_comp _ _ _ _ hu hv, get_comp _ _ _ _ hu hv]
  change (Sieve.generate R) (k ≫ p) at hk
  obtain ⟨_, a, _, ⟨i⟩, hki⟩ := hk
  rw [← hki, ← get_comp P x _ _ (ha i), ← get_comp P y _ _ (ha i)]
  exact congrArg (atArrow P a) (congrFun h i)

private theorem existsSmall (hP : OnAffines P) (o : Site) :
    ∃ D : ModuleCat.{0} ((siteRings M X).obj (op o)),
      Nonempty (D ≃ₗ[(siteRings M X).obj (op o)] families P o) := by
  have := smallFamilies P hP o
  exact ⟨ModuleCat.of _ (Shrink.{0} (families P o)), ⟨Shrink.linearEquiv _ _⟩⟩

private def precomp {o u : Site} (p : u ⟶ o) (x : families P o) : families P u :=
  ⟨fun _ hv k ↦ get P x (k ≫ p) hv.down, fun _ _ hv hw k l ↦
    (get_comp P x (k ≫ p) l hv hw).trans
      (congrArg (fun f ↦ get P x f hw) (Category.assoc _ _ _).symm)⟩

private theorem precomp_add {o u : Site} (p : u ⟶ o) (x y : families P o) :
    precomp P p (x + y) = precomp P p x + precomp P p y :=
  families_ext P fun _ _ _ ↦ rfl

private theorem precomp_smul {o u : Site} (p : u ⟶ o)
    (b : (siteRings M X).obj (op o)) (x : families P o) :
    precomp P p (b • x) = (siteRings M X).map p.op b • precomp P p x := by
  apply families_ext P
  intro v hv k
  have h : (siteRings M X).map (k ≫ p).op b = (siteRings M X).map k.op ((siteRings M X).map p.op b) :=
    congrArg (fun a ↦ a b) ((siteRings M X).map_comp p.op k.op)
  exact congrArg (fun t : (siteRings M X).obj (op v) ↦ t • get P x (k ≫ p) hv) h

private theorem precomp_id (o : Site) (x : families P o) : precomp P (𝟙 o) x = x :=
  families_ext P fun _ hu f ↦ congrArg (fun k ↦ get P x k hu) (Category.comp_id f)

private theorem precomp_comp {o u v : Site} (p : u ⟶ o) (k : v ⟶ u) (x : families P o) :
    precomp P (k ≫ p) x = precomp P k (precomp P p x) :=
  families_ext P fun _ hw t ↦ congrArg (fun a ↦ get P x a hw) (Category.assoc t k p).symm

/-- A small module representing the compatible families over each object. -/
private structure FamilyModel where
  obj : ∀ o : Site, ModuleCat.{0} ((siteRings M X).obj (op o))
  equiv : ∀ o, obj o ≃ₗ[(siteRings M X).obj (op o)] families P o

variable (d : FamilyModel P)

private def act {o u : Site} (p : u ⟶ o) (x : d.obj o) : d.obj u :=
  (d.equiv u).symm (precomp P p (d.equiv o x))

private theorem act_eq {o u : Site} (p : u ⟶ o) (x : d.obj o) :
    d.equiv u (act P d p x) = precomp P p (d.equiv o x) := (d.equiv u).apply_symm_apply _

private theorem act_id (o : Site) (x : d.obj o) : act P d (𝟙 o) x = x :=
  (d.equiv o).injective ((act_eq P d _ _).trans (precomp_id P _ _))

private theorem act_comp {o u v : Site} (p : u ⟶ o) (k : v ⟶ u) (x : d.obj o) :
    act P d (k ≫ p) x = act P d k (act P d p x) := by
  apply (d.equiv v).injective
  rw [act_eq, act_eq, act_eq, precomp_comp]

private def completed : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat) where
  obj o := d.obj o.unop
  map {o u} p := ModuleCat.homEquiv.symm
    { toFun := act P d p.unop
      map_add' := fun x y ↦ by
        change act P d p.unop (x + y) = act P d p.unop x + act P d p.unop y
        apply (d.equiv u.unop).injective
        rw [act_eq, map_add, precomp_add, map_add, act_eq, act_eq]
      map_smul' := fun b x ↦ by
        change act P d p.unop (b • x) = (siteRings M X).map p b • act P d p.unop x
        apply (d.equiv u.unop).injective
        rw [act_eq, map_smul, precomp_smul, map_smul, act_eq]
        rfl }
  map_id o := ModuleCat.hom_ext (LinearMap.ext (act_id P d o.unop))
  map_comp f k := ModuleCat.hom_ext (LinearMap.ext (act_comp P d f.unop k.unop))

private def familyOf (o : Site) (x : P.obj (op o)) : families P o :=
  ⟨fun _ _ f ↦ atArrow P f x, fun _ _ _ _ f k ↦ atArrow_comp P k f x⟩

private def toCompletion : P ⟶ completed P d where
  app o := ModuleCat.homEquiv.symm
    { toFun := fun x ↦ (d.equiv o.unop).symm (familyOf P o.unop x)
      map_add' := fun x y ↦ by
        have h : familyOf P o.unop (x + y) = familyOf P o.unop x + familyOf P o.unop y :=
          families_ext P fun _ _ f ↦ map_add (P.map f.op).hom x y
        rw [h, map_add]
        rfl
      map_smul' := fun b x ↦ by
        have h : familyOf P o.unop (b • x) = b • familyOf P o.unop x :=
          families_ext P fun _ _ f ↦ P.map_smul f.op b x
        rw [h, map_smul]
        rfl }
  naturality {o u} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (d.equiv u.unop).symm (familyOf P u.unop (atArrow P f.unop x)) =
      act P d f.unop ((d.equiv o.unop).symm (familyOf P o.unop x))
    apply (d.equiv u.unop).injective
    rw [LinearEquiv.apply_symm_apply, act_eq, LinearEquiv.apply_symm_apply]
    exact families_ext P fun _ _ k ↦ atArrow_comp P k f.unop x

private theorem iso_aff (o : Site) (ho : IsAffine o.etale.left) :
    IsIso ((toCompletion P d).app (op o)) := by
  let a := (toCompletion P d).app (op o)
  let e (x : d.obj o) := get P (d.equiv o x) (𝟙 o) ho
  have h (m : P.obj (op o)) : d.equiv o (a m) = familyOf P o m := (d.equiv o).apply_symm_apply _
  have hi (x : P.obj (op o)) : e (a x) = x := by
    rw [show e (a x) = get P (d.equiv o (a x)) (𝟙 o) ho from rfl, h]
    change P.map (𝟙 (op o)) x = _
    rw [P.map_id]
    rfl
  have hs (x : d.obj o) : a (e x) = x := by
    apply (d.equiv o).injective
    rw [h]
    refine families_ext P fun _ hu f ↦ (get_comp P (d.equiv o x) (𝟙 o) f ho hu).trans ?_
    rw [Category.comp_id]
  exact (ConcreteCategory.isIso_iff_bijective a).mpr
    ⟨Function.LeftInverse.injective hi, Function.RightInverse.surjective hs⟩

private theorem completed_onAffines (hP : OnAffines P) : OnAffines (completed P d) := by
  intro o u f ho hu
  let a := toCompletion P d
  let R := siteRings M X
  have ho' : IsIso (a.app (op o)) := iso_aff P d o ho
  have hu' : IsIso (a.app (op u)) := iso_aff P d u hu
  have h := hP f ho hu
  have eq := Stacks.PresheafOfModules.restrictionBaseChange_naturality a f.op
  rw [restriction_eq, restriction_eq] at eq
  rw [← isIso_comp_left_iff ((extendScalars (R.map f.op).hom).map (a.app (op o))), eq]
  infer_instance

private def readAt {u : Site} (hu : IsAffine u.etale.left) (x : d.obj u) : P.obj (op u) :=
  get P (d.equiv u x) (𝟙 u) hu

private theorem read_res {o u : Site} (f : u ⟶ o) (hu : IsAffine u.etale.left) (x : d.obj o) :
    readAt P d hu (atArrow (completed P d) f x) = get P (d.equiv o x) f hu := by
  change get P (d.equiv u (act P d f x)) (𝟙 u) hu = _
  rw [act_eq]
  exact congrArg (fun k ↦ get P (d.equiv o x) k hu) (Category.id_comp f)

private theorem completed_ext : BasisExt (completed P d) := by
  intro o x y h
  apply (d.equiv o).injective
  apply families_ext P
  intro u hu f
  exact (read_res P d f hu x).symm.trans ((congrArg (readAt P d hu)
    (h f hu)).trans (read_res P d f hu y))

private theorem completed_glue : BasisGlue (completed P d) := by
  intro o x hx
  let t : families P o :=
    ⟨fun u hu f ↦ readAt P d hu.down (x u hu.down f), fun u v hu hv f k ↦ by
      refine (get_comp P (d.equiv u (x u hu f)) (𝟙 u) k hu hv).trans ?_
      rw [Category.comp_id]
      exact (read_res P d k hv (x u hu f)).symm.trans
        (congrArg (readAt P d hv) (hx u v hu hv f k))⟩
  refine ⟨(d.equiv o).symm t, fun u hu f ↦ ?_⟩
  apply (d.equiv u).injective
  change d.equiv u (act P d f ((d.equiv o).symm t)) = _
  rw [act_eq, LinearEquiv.apply_symm_apply]
  apply families_ext P
  intro v hv k
  exact (congrArg (readAt P d hv) (hx u v hu hv f k).symm).trans (read_res P d k hv _)

private theorem complete (hP : OnAffines P) :
    ∃ (Q : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)) (a : P ⟶ Q),
      IsCrystal M X Q ∧ ∀ (o : Site), IsAffine o.etale.left → IsIso (a.app (op o)) := by
  choose D' hD using existsSmall P hP
  let m : FamilyModel P := ⟨D', fun o ↦ Classical.choice (hD o)⟩
  exact ⟨completed P m, toCompletion P m,
    isCrystal_of_basis (completed_onAffines P m hP) (completed_ext P m)
      (completed_glue P m), iso_aff P m⟩

end Families
/-! ### Scalar extension from the chart diagram to the site -/

section Whole

open Stacks.PresheafOfModules.ChangeOfRings

private def project (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory) :
    DeformationSiteObj M X ⥤ DeformationChart X where
  obj o := o.chart
  map f := f.chartHom
  map_id _ := rfl
  map_comp _ _ := rfl

private def wholeMap (o : Site) : o ⟶ wholeChart (M := M) o.chart :=
  ⟨𝟙 o.chart, o.etale.hom, congrArg (o.etale.hom ≫ ·) (schemeMap_id o.chart).symm⟩

private theorem wholeSquare {o u : Site} (f : u ⟶ o) :
    f ≫ wholeMap o = wholeMap u ≫ wholeChartHom f.chartHom :=
  DeformationSiteHom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) f.comm

private def comparison (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory) :
    (project M X).op ⋙ chartRings M X ⟶ siteRings M X where
  app i := (chartRingsToSite M X).app (op i.unop.chart) ≫ (siteRings M X).map (wholeMap i.unop).op
  naturality {i j} f := by
    have h := (chartRingsToSite M X).naturality f.unop.chartHom.op
    have e : (wholeChartHom (M := M) f.unop.chartHom).op ≫ (wholeMap j.unop).op =
        (wholeMap i.unop).op ≫ f := congrArg Quiver.Hom.op (wholeSquare f.unop).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg ((chartRingsToSite M X).app (op i.unop.chart) ≫ ·)
      (((siteRings M X).map_comp _ _).symm.trans
        ((congrArg (siteRings M X).map e).trans ((siteRings M X).map_comp _ _)))

private theorem compare_whole (i : (DeformationChart X)ᵒᵖ) :
    (comparison M X).app ((wholeChartFunctor M X).op.obj i) = (chartRingsToSite M X).app i := by
  change (chartRingsToSite M X).app i ≫ (siteRings M X).map (𝟙 (op (wholeChart i.unop))) = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

private theorem unit_bijective {C : Type 1} [Category.{0} C] {R S : Cᵒᵖ ⥤ CommRingCat.{0}}
    (θ : R ⟶ S) (P : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat))
    (i : Cᵒᵖ) (hi : IsIso (θ.app i)) :
    Function.Bijective (⇑(((changeOfRingsAdjunction θ).unit.app P).app i).hom) := by
  let a := (asIso (θ.app i)).commRingCatIsoToRingEquiv
  let L := extendRestrictScalarsAdj a.toRingHom
  have hu : IsIso (L.unit.app (P.obj i)) := by
    let : (extendScalars a.toRingHom).IsEquivalence := L.isEquivalence_left_of_isEquivalence_right
    infer_instance
  have hb := (ConcreteCategory.isIso_iff_bijective _).mp hu
  have eq (x : P.obj i) : (((changeOfRingsAdjunction θ).unit.app P).app i).hom x =
      (L.unit.app (P.obj i)) x :=
    (changeOfRingsAdjunction_unit_app_apply θ P i x).trans
      (extendRestrictScalarsAdj_unit_app_apply a.toRingHom (P.obj i) x).symm
  exact (funext eq).symm ▸ hb

variable (N : PresheafOfModules.{0} (chartRings M X ⋙ forget₂ _ RingCat))

private def viewOnSite : PresheafOfModules.{0} (((project M X).op ⋙ chartRings M X) ⋙ forget₂ _ RingCat) :=
  (PresheafOfModules.pushforward₀OfCommRingCat (project M X) (chartRings M X)).obj N

private def raw : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat) :=
  (changeOfRings (comparison M X)).obj (viewOnSite N)

private theorem raw_cartesian (hN : Cartesian M X N) : OnAffines (raw N) := by
  intro o u f _ _
  have h := hN ((project M X).op.map f.op)
  rw [← chartPullback_pushforward₀ (chartRings M X) (project M X) N f.op] at h
  have : IsIso (Stacks.PresheafOfModules.restrictionBaseChange (viewOnSite N) f.op) := by
    rw [restriction_eq]
    exact h
  rw [← restriction_eq]
  exact isIso_restrictionBaseChange_changeOfRings (comparison M X) (viewOnSite N) f.op

private def eta := (changeOfRingsAdjunction (comparison M X)).unit.app (viewOnSite N)

private def rawMap : N ⟶ wholeRestriction.obj (raw N) where
  app i := ModuleCat.homEquiv.symm
    { toFun := (eta N).app ((wholeChartFunctor M X).op.obj i)
      map_add' := map_add _
      map_smul' := fun b x ↦ by
        let j := (wholeChartFunctor M X).op.obj i
        have h := map_smul ((eta N).app j).hom (show ((project M X).op ⋙ chartRings M X).obj j from b)
          (show (viewOnSite N).obj j from x)
        exact h.trans (congrArg (fun a : (siteRings M X).obj j ↦
          a • (show (raw N).obj j from (eta N).app j x))
          (congrArg (fun a ↦ a b) (compare_whole (M := M) i))) }
  naturality {i j} f := ModuleCat.hom_ext (LinearMap.ext
    (PresheafOfModules.naturality_apply (eta N) ((wholeChartFunctor M X).op.map f)))

private theorem rawIso (i : (DeformationChart X)ᵒᵖ) : IsIso ((rawMap N).app i) := by
  have hi : IsIso ((comparison M X).app ((wholeChartFunctor M X).op.obj i)) := by
    rw [compare_whole]
    exact inferInstanceAs (IsIso (Scheme.ΓSpecIso (CommRingCat.of (deformationChartRing M i.unop))).inv)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (unit_bijective _ _ _ hi)

private theorem comparison_iso {Q : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)}
    (a : raw N ⟶ Q) (ha : ∀ o : Site, IsAffine o.etale.left → IsIso (a.app (op o))) :
    Nonempty (N ≅ wholeRestriction.obj Q) := by
  let t := rawMap N ≫ wholeRestriction.map a
  have hi (i : (DeformationChart X)ᵒᵖ) : IsIso (t.app i) := by
    have hr := rawIso N i
    have ho : IsAffine (wholeChart (M := M) i.unop).etale.left := by
      change IsAffine (Spec (CommRingCat.of (deformationChartRing M i.unop)))
      infer_instance
    have hb := (ConcreteCategory.isIso_iff_bijective _).mp (ha _ ho)
    have h : IsIso ((wholeRestriction.map a).app i) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hb
    exact IsIso.comp_isIso' hr h
  exact ⟨PresheafOfModules.isoMk (fun i ↦ asIso (t.app i)) (fun _ _ f ↦ t.naturality f)⟩

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. Extend a Cartesian diagram
by scalar extension along the structure maps to each chart, then take
compatible families on affine objects. The latter step leaves all affine
values unchanged, in particular the values on the whole charts. -/
public theorem extend_crystal (hN : Cartesian M X N) :
    ∃ Q : (IsCrystal M X).FullSubcategory, Nonempty (N ≅ wholeRestriction.obj Q.obj) := by
  obtain ⟨Q, a, hQ, ha⟩ := complete (raw N) (raw_cartesian N hN)
  exact ⟨⟨Q, hQ⟩, comparison_iso N a ha⟩

end Whole
end Masullo.ADIII.LTCrystals.Pullback
