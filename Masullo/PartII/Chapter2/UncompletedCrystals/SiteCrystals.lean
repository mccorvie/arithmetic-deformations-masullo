module

public import Masullo.PartII.Chapter2.UncompletedCrystals.LevelRings
public import Masullo.PartII.Chapter2.UncompletedCrystals.Invertible
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals

/-! # Finite locally free crystals on `𝒫_fac(X/A)`, stratifications and connections

Complete, Part II, §II.2.2.1–§II.2.2.2, pp. 160–162. A finite locally free crystal on the site
`𝒫_fac(X/A)` of `Masullo.PartII.Chapter2.UncompletedSite` is a sheaf of `O_fac`-modules whose
values on the affine charts `(i, W)` are finite projective and whose restriction maps become
isomorphisms after extension of scalars (`IsFacCrystal`). Restricting to the whole charts
`T_i = Spec B^a_{U,V,r}` (`facRestrict`) gives a finite cartesian module over the diagram of rings
`levelRings` of `LevelRings`, to which the engine modules
`Stratify`, `StratifyMonoidal`, `Connection`, `ConnectionTransport` apply:

* `facStratification`: crystals → stratified systems of `Proposition II.2.2.1.1`;
* `facConnection`: crystals → systems with an integrable connection of `Theorem II.2.2.2.2`.

Both are tensor functors (`instMonoidalFacStratification`, `instMonoidalFacConnection`); the clauses
of the two statements are `facStratification_equivalence` (c1), `facStratification_monoidal` (c2),
`facConnection_equivalence` (c1), `facConnection_monoidal` (c2) and
`facConnection_incl_nabla` (c3, the formula `∇v = ε(1 ⊗_{p₁} v) - 1 ⊗_{p₀} v`).
The clauses c3 and c4 of Proposition II.2.2.1.1 are in `EtaleDeRham`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-! ### Crystals on the site -/

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. A finite locally free crystal on `𝒫_fac(X/A)`:
a sheaf of `O_fac`-modules (for the topology of Definition II.2.1.1.1) whose value on every chart
`(i, W)` is a finite projective `Γ(W, O_W)`-module and whose restriction maps along every map of the
site induce isomorphisms after extension of scalars.

Deviation: "finite locally free" is read as finite projective on every affine chart, with locally
constant rank; the two agree on affine schemes. `f` is an arbitrary morphism to `Spec (A/I)`; the
paper takes `X` smooth over `A₀`, the hypothesis `[Smooth f]` of the statements below. -/
@[expose] def IsFacCrystal : ObjectProperty
    (PresheafOfModules.{u} (EtaleChart.sections f N k ⋙ forget₂ CommRingCat RingCat)) :=
  fun M => Presheaf.IsSheaf (EtaleChart.topology f N k) M.presheaf ∧
    ADIV.FiniteCartesian (EtaleChart.sections f N k) M

/-- The structure presheaf `O_fac` is a sheaf of sets, elementwise. -/
theorem sections_isSheaf_forget :
    Presieve.IsSheaf (EtaleChart.topology f N k)
      (EtaleChart.sections f N k ⋙ forget CommRingCat) :=
  EtaleChart.isSheaf_of_atIndex (P := EtaleChart.sections f N k ⋙ forget CommRingCat)
    fun _ => affineEtaleRings_isSheaf _

/-- The unit module `O_fac` is a finite locally free crystal. -/
theorem isFacCrystal_unit : IsFacCrystal f N k (𝟙_ (PresheafOfModules.{u}
    (EtaleChart.sections f N k ⋙ forget₂ CommRingCat RingCat))) := by
  refine ⟨?_, ADIV.finiteCartesian_unit _⟩
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  exact sections_isSheaf_forget f N k

/-- A tensor product of finite cartesian modules is again a sheaf: the sheaf condition for a
finite projective module is read off from the sheaf condition for the ring through a finite dual
basis. -/
theorem isFacCrystal_tensor {M M' : PresheafOfModules.{u}
    (EtaleChart.sections f N k ⋙ forget₂ CommRingCat RingCat)}
    (hM : IsFacCrystal f N k M) (hM' : IsFacCrystal f N k M') :
    IsFacCrystal f N k (M ⊗ M') := by
  refine ⟨?_, ADIV.finiteCartesian_tensor _ hM.2 hM'.2⟩
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  exact fun X S hS => ADIV.projective_sheafFor _ (ADIV.finiteCartesian_tensor _ hM.2 hM'.2) S
    (sections_isSheaf_forget f N k S hS)

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. Crystals form a tensor category. -/
instance instIsMonoidalIsFacCrystal : (IsFacCrystal f N k).IsMonoidal where
  prop_unit := isFacCrystal_unit f N k
  prop_tensor _ _ hM hM' := isFacCrystal_tensor f N k hM hM'

/-! ### Restriction to the whole charts -/

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. Restriction of modules on `𝒫_fac(X/A)` to the
whole charts `T_{U,V,a,r}`, a module over the diagram of rings `levelRings`. -/
@[expose] def facRestrict : PresheafOfModules.{u} (EtaleChart.sections f N k ⋙
    forget₂ CommRingCat RingCat) ⥤ PresheafOfModules.{u} (levelRings f N k ⋙
      forget₂ CommRingCat RingCat) :=
  PresheafOfModules.pushforward₀OfCommRingCat (levelSite f N k) (EtaleChart.sections f N k)

/-- Restriction to the whole charts is a tensor functor. -/
instance instMonoidalFacRestrict : (facRestrict f N k).Monoidal :=
  inferInstanceAs (PresheafOfModules.pushforward₀OfCommRingCat (levelSite f N k)
    (EtaleChart.sections f N k)).Monoidal

/-- A crystal restricts to a finite cartesian module on the diagram of rings `levelRings`. -/
theorem facRestrict_finiteCartesian {M : PresheafOfModules.{u}
    (EtaleChart.sections f N k ⋙ forget₂ CommRingCat RingCat)} (hM : IsFacCrystal f N k M) :
    Cosimplicial.IsCartesian (levelRings f N k) ((facRestrict f N k).obj M) :=
  ⟨fun i => hM.2.1 _, fun g => by
    have h := hM.2.2 ((levelSite f N k).op.map g)
    rw [← ADIV.chartPullback_pushforward₀] at h
    exact h⟩

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. Crystals as cartesian modules over the diagram
of rings `B^a_{U,V,r}`. -/
@[expose] def facToCartesian : (IsFacCrystal f N k).FullSubcategory ⥤
    (Cosimplicial.IsCartesian (levelRings f N k)).FullSubcategory :=
  (Cosimplicial.IsCartesian (levelRings f N k)).lift
    ((IsFacCrystal f N k).ι ⋙ facRestrict f N k) fun M => facRestrict_finiteCartesian f N k M.property

/-- The restriction of crystals to cartesian modules is a tensor functor. -/
instance instMonoidalFacToCartesian : (facToCartesian f N k).Monoidal :=
  liftMonoidal (Cosimplicial.IsCartesian (levelRings f N k))
    ((IsFacCrystal f N k).ι ⋙ facRestrict f N k) fun M => facRestrict_finiteCartesian f N k M.property

/-! ### Proposition II.2.2.1.1: stratifications -/

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. The system `N_{U,V,r}` with the isomorphism
`ε : p₁^*N → p₀^*N` of a crystal: "the two crystal identifications in degree one give `ε`". -/
@[expose] def facStratification : (IsFacCrystal f N k).FullSubcategory ⥤
    (IsStratified (levelRings f N k)).FullSubcategory :=
  facToCartesian f N k ⋙ stratification (levelRings f N k)

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. Crystals form a tensor category and `ε` of a
tensor product is `ε ⊗ ε'`: the functor to stratified systems is a tensor functor. -/
instance instMonoidalFacStratification : (facStratification f N k).Monoidal :=
  inferInstanceAs ((facToCartesian f N k ⋙ stratification (levelRings f N k)).Monoidal)

/-- Characterizing lemma for `facStratification`: the system of a crystal is its restriction to the
whole charts in degree zero. -/
theorem facStratification_system (M : (IsFacCrystal f N k).FullSubcategory) :
    ((facStratification f N k).obj M).obj.system =
      (Cosimplicial.inZero (levelRings f N k)).obj ((facRestrict f N k).obj M.obj) := by rfl

/-- Characterizing lemma for `facStratification`: `ε = θ₀⁻¹ ∘ θ₁`, where `θ_i` are the crystal
identifications of the restriction to the whole charts. -/
theorem facStratification_map (M : (IsFacCrystal f N k).FullSubcategory) (c : Chart f × ℕ+ᵒᵈ) :
    ((facStratification f N k).obj M).obj.map c =
      Cosimplicial.edge (facRestrict_finiteCartesian f N k M.property) c := by rfl

section Reconstruction

open Masullo.ADIV ModuleCat Cosimplicial

/- The vertex argument follows the truncated construction in Crystals.StratificationTransport.
Here the indices range over all simplices, and the compatibility laws are those of Transport. -/

section TensorGenerators

variable {S T U : Type u} [CommRing S] [CommRing T] [CommRing U]

private theorem p28ii2222_extend_hom_ext (f : S →+* T) {M : ModuleCat.{u} S} {N : ModuleCat.{u} T}
    {g h : (extendScalars f).obj M ⟶ N} (w : ∀ x : M, g (ChartDescent.gen f x) = h (ChartDescent.gen f x)) :
    g = h := by
  apply ((extendRestrictScalarsAdj f).homEquiv M N).injective
  exact ModuleCat.hom_ext (LinearMap.ext w)

private theorem p28ii2222_map_generator (f : S →+* T) {M N : ModuleCat.{u} S} (g : M ⟶ N) (x : M) :
    (extendScalars f).map g (ChartDescent.gen f x) = ChartDescent.gen f (g x) :=
  congrArg (fun h => h x) ((extendRestrictScalarsAdj f).unit.naturality g).symm

private def p28ii2222_scalarComp (f : S →+* T) (g : T →+* U) (h : S →+* U)
    (w : g.comp f = h) (M : ModuleCat.{u} S) :
    (extendScalars h).obj M ≅ (extendScalars g).obj ((extendScalars f).obj M) :=
  eqToIso (congrArg (fun z => (extendScalars z).obj M) w.symm) ≪≫
    (extendScalarsComp f g).app M

private theorem p28ii2222_scalarComp_generator (f : S →+* T) (g : T →+* U) (h : S →+* U)
    (w : g.comp f = h) {M : ModuleCat.{u} S} (x : M) :
    (p28ii2222_scalarComp f g h w M).hom (ChartDescent.gen h x) =
      ChartDescent.gen g (ChartDescent.gen f x) := by
  subst h
  simp only [p28ii2222_scalarComp, eqToIso_refl, Iso.refl_trans]
  exact extendScalarsComp_hom_app_one_tmul f g M x

private theorem p28ii2222_extend_hom_ext_twice {V : Type u} [CommRing V]
    (p : S →+* T) (s : T →+* V) {L : ModuleCat.{u} S} {N : ModuleCat.{u} V}
    {g h : (extendScalars s).obj ((extendScalars p).obj L) ⟶ N}
    (w : ∀ x : L, g (ChartDescent.gen s (ChartDescent.gen p x)) =
      h (ChartDescent.gen s (ChartDescent.gen p x))) :
    g = h := by
  apply ((extendRestrictScalarsAdj s).homEquiv _ _).injective
  apply p28ii2222_extend_hom_ext p
  exact w

end TensorGenerators

section MapCompatibility
variable {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ CommRingCat.{u})
    {M M' : PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat)}

/-- `χ` at the target of `p` restricts to `ψ` at its source. -/
private def p28ii2222_Compat {i j : Cᵒᵖ} (p : i ⟶ j) (ψ : M.obj i ⟶ M'.obj i) (χ : M.obj j ⟶ M'.obj j) :
    Prop := ∀ x, χ (M.map p x) = M'.map p (ψ x)

private theorem p28ii2222_compat_iff {i j : Cᵒᵖ} (p : i ⟶ j) (ψ : M.obj i ⟶ M'.obj i)
    (χ : M.obj j ⟶ M'.obj j) :
    p28ii2222_Compat F p ψ χ ↔
      chartPullback F M p ≫ χ = (extendScalars (F.map p).hom).map ψ ≫ chartPullback F M' p := by
  constructor
  · intro h
    apply p28ii2222_extend_hom_ext
    intro x
    simp only [ModuleCat.comp_apply, p28ii2222_map_generator, chartPullback_one_tmul]
    exact h x
  · intro h x
    have := congrArg (fun g => g (ChartDescent.gen (F.map p).hom x)) h
    simp only [ModuleCat.comp_apply, p28ii2222_map_generator, chartPullback_one_tmul] at this
    exact this

private theorem p28ii2222_compat_unique {i j : Cᵒᵖ} (p : i ⟶ j) (hp : IsIso (chartPullback F M p))
    {ψ : M.obj i ⟶ M'.obj i} {χ₁ χ₂ : M.obj j ⟶ M'.obj j}
    (h₁ : p28ii2222_Compat F p ψ χ₁) (h₂ : p28ii2222_Compat F p ψ χ₂) : χ₁ = χ₂ := by
  rw [p28ii2222_compat_iff] at h₁ h₂
  rw [← cancel_epi (chartPullback F M p), h₁, h₂]

private theorem p28ii2222_compat_exists {i j : Cᵒᵖ} (p : i ⟶ j) (hp : IsIso (chartPullback F M p))
    (ψ : M.obj i ⟶ M'.obj i) : ∃ χ, p28ii2222_Compat F p ψ χ :=
  ⟨inv (chartPullback F M p) ≫ (extendScalars (F.map p).hom).map ψ ≫ chartPullback F M' p,
    (p28ii2222_compat_iff F p ψ _).2 (by rw [IsIso.hom_inv_id_assoc])⟩

private theorem p28ii2222_compat_trans {i j k : Cᵒᵖ} {p : i ⟶ j} {g : j ⟶ k}
    {ψ : M.obj i ⟶ M'.obj i} {χ : M.obj j ⟶ M'.obj j} {ω : M.obj k ⟶ M'.obj k}
    (h₁ : p28ii2222_Compat F p ψ χ) (h₂ : p28ii2222_Compat F g χ ω) : p28ii2222_Compat F (p ≫ g) ψ ω := by
  intro x
  exact (congrArg ω (M.map_comp_apply p g x)).trans ((h₂ _).trans
    ((congrArg (M'.map g) (h₁ x)).trans (M'.map_comp_apply p g (ψ x)).symm))

private theorem p28ii2222_compat_of_eq {i j : Cᵒᵖ} {p q : i ⟶ j} (h : p = q)
    {ψ : M.obj i ⟶ M'.obj i} {χ : M.obj j ⟶ M'.obj j} (hp : p28ii2222_Compat F p ψ χ) :
    p28ii2222_Compat F q ψ χ := h ▸ hp

private theorem p28ii2222_compat_id {i : Cᵒᵖ} (ψ : M.obj i ⟶ M'.obj i) : p28ii2222_Compat F (𝟙 i) ψ ψ := by
  intro x
  rw [M.map_id_apply, M'.map_id_apply]

private theorem p28ii2222_compat_hom (t : M ⟶ M') {i j : Cᵒᵖ} (p : i ⟶ j) :
    p28ii2222_Compat F p (t.app i) (t.app j) := fun x => PresheafOfModules.naturality_apply t p x

/-- The edge condition for a coefficient map is a common compatible extension. -/
private theorem p28ii2222_edge_iff (hM : FiniteCartesian F M) (hM' : FiniteCartesian F M')
    {i j : Cᵒᵖ} (p₀ p₁ : i ⟶ j) (ψ : M.obj i ⟶ M'.obj i) :
    (edgeTransport F M hM p₀ p₁).hom ≫ (extendScalars (F.map p₀).hom).map ψ =
        (extendScalars (F.map p₁).hom).map ψ ≫ (edgeTransport F M' hM' p₀ p₁).hom ↔
      ∃ χ, p28ii2222_Compat F p₀ ψ χ ∧ p28ii2222_Compat F p₁ ψ χ := by
  have := hM'.2 p₀
  constructor
  · intro h
    obtain ⟨χ, hχ⟩ := p28ii2222_compat_exists F p₀ (hM.2 p₀) ψ
    refine ⟨χ, hχ, (p28ii2222_compat_iff F p₁ ψ χ).2 ?_⟩
    have h' := (p28ii2222_compat_iff F p₀ ψ χ).1 hχ
    rw [← edgeTransport_hom_chartPullback F M hM p₀ p₁, Category.assoc, h', ← Category.assoc, h,
      Category.assoc, edgeTransport_hom_chartPullback]
  · rintro ⟨χ, h₀, h₁⟩
    rw [← cancel_mono (chartPullback F M' p₀), Category.assoc, Category.assoc,
      ← (p28ii2222_compat_iff F p₀ ψ χ).1 h₀, edgeTransport_hom_chartPullback_assoc,
      edgeTransport_hom_chartPullback, (p28ii2222_compat_iff F p₁ ψ χ).1 h₁]

private def p28ii2222_homOfCompat (t : ∀ X, M.obj X ⟶ M'.obj X)
    (h : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), p28ii2222_Compat F g (t X) (t Y)) : M ⟶ M' where
  app := t
  naturality g := ModuleCat.hom_ext (LinearMap.ext (h g))

end MapCompatibility

section ScalarExtension

variable {S T U : Type u} [CommRing S] [CommRing T] [CommRing U]
    {L : ModuleCat.{u} S} {M : ModuleCat.{u} T} {N : ModuleCat.{u} U}

/-- A function exhibiting its target as the indicated extension of scalars. -/
private def p28ii2222_BaseMap (p : S →+* T) (a : L → M) : Prop :=
  ∃ e : (extendScalars p).obj L ≅ M, ∀ x, e.hom (ChartDescent.gen p x) = a x

private theorem p28ii2222_BaseMap.congr {p q : S →+* T} {a : L → M}
    (ha : p28ii2222_BaseMap p a) (h : p = q) : p28ii2222_BaseMap q a := h ▸ ha

private theorem p28ii2222_BaseMap.gen (p : S →+* T) (L : ModuleCat.{u} S) :
    p28ii2222_BaseMap p (ChartDescent.gen p (M := L)) :=
  ⟨Iso.refl _, fun _ => rfl⟩

private theorem p28ii2222_BaseMap.id (p : S →+* S) (h : p = RingHom.id _) (L : ModuleCat.{u} S) :
    p28ii2222_BaseMap p (fun x : L => x) := by
  subst p
  exact ⟨(extendScalarsId S).app L, extendScalarsId_hom_app_one_tmul L⟩

private theorem p28ii2222_BaseMap.comp {p : S →+* T} {s : T →+* U} {q : S →+* U}
    {a : L → M} {b : M → N} (ha : p28ii2222_BaseMap p a) (hb : p28ii2222_BaseMap s b) (h : s.comp p = q) :
    p28ii2222_BaseMap q (fun x => b (a x)) := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  refine ⟨p28ii2222_scalarComp p s q h L ≪≫ (extendScalars s).mapIso e ≪≫ d, fun x => ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply, p28ii2222_scalarComp_generator,
    p28ii2222_map_generator, he, hd]

private theorem p28ii2222_BaseMap.factor {p : S →+* T} (s : T →+* U) {q : S →+* U}
    {a : L → M} {b : L → N} (ha : p28ii2222_BaseMap p a) (hb : p28ii2222_BaseMap q b) (h : s.comp p = q) :
    ∃ c : M → N, p28ii2222_BaseMap s c ∧ ∀ x, c (a x) = b x := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  let i := p28ii2222_scalarComp p s q h L ≪≫ (extendScalars s).mapIso e
  let j := i.symm ≪≫ d
  refine ⟨fun y => j.hom (ChartDescent.gen s y), ⟨j, fun _ => rfl⟩, fun x => ?_⟩
  have hi : i.hom (ChartDescent.gen q x) = ChartDescent.gen s (a x) := by
    simp only [i, Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply, p28ii2222_scalarComp_generator,
      p28ii2222_map_generator, he]
  dsimp only
  rw [← hi, ← ModuleCat.comp_apply, show i.hom ≫ j.hom = d.hom from i.hom_inv_id_assoc _, hd]

private theorem p28ii2222_BaseMap.ext {p : S →+* T} {s : T →+* U}
    {a : L → M} {b c : M → N} (ha : p28ii2222_BaseMap p a)
    (hb : p28ii2222_BaseMap s b) (hc : p28ii2222_BaseMap s c)
    (h : ∀ x, b (a x) = c (a x)) : b = c := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  obtain ⟨i, hi⟩ := hc
  have hdi : d.hom = i.hom := by
    rw [← cancel_epi ((extendScalars s).map e.hom)]
    apply p28ii2222_extend_hom_ext_twice
    intro x
    simp only [ModuleCat.comp_apply, p28ii2222_map_generator, he, hd, hi, h]
  funext y
  rw [← hd, ← hi, hdi]

private theorem p28ii2222_finiteProjective_extension (p : S →+* T) (L : ModuleCat.{u} S)
    (h : Module.Finite S L ∧ Module.Projective S L) :
    Module.Finite T ((extendScalars p).obj L) ∧ Module.Projective T ((extendScalars p).obj L) := by
  let := p.toAlgebra
  obtain ⟨_, _⟩ := h
  exact ⟨inferInstanceAs (Module.Finite T (TensorProduct S T L)),
    inferInstanceAs (Module.Projective T (TensorProduct S T L))⟩

end ScalarExtension

section EdgePairs

variable {S T U V : Type u} [CommRing S] [CommRing T] [CommRing U] [CommRing V]
    {L : ModuleCat.{u} S} {N : ModuleCat.{u} U} {p₀ p₁ : S →+* T}
    {E : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L}

/-- The two maps from a vertex module into a common module are related by
the edge if they are induced by one base change from the edge module. -/
private def p28ii2222_EdgePair (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    (t : T →+* U) (a b : L → N) : Prop :=
  ∃ d : (extendScalars p₀).obj L → N, p28ii2222_BaseMap t d ∧
    (∀ x, d (ChartDescent.gen p₀ x) = a x) ∧ (∀ x, d (ε.hom (ChartDescent.gen p₁ x)) = b x)

private theorem p28ii2222_EdgePair.congr {t t' : T →+* U} {a b a' b' : L → N}
    (h : p28ii2222_EdgePair E t a b) (ht : t = t') (ha : ∀ x, a x = a' x) (hb : ∀ x, b x = b' x) :
    p28ii2222_EdgePair E t' a' b' := by
  rw [← ht, ← funext ha, ← funext hb]
  exact h

private theorem p28ii2222_EdgePair.unique {t : T →+* U} {a b a' b' : L → N}
    (h : p28ii2222_EdgePair E t a b) (h' : p28ii2222_EdgePair E t a' b') (h₀ : ∀ x, a x = a' x) :
    ∀ x, b x = b' x := by
  obtain ⟨d, hd, ha, hb⟩ := h
  obtain ⟨d', hd', ha', hb'⟩ := h'
  have he := (p28ii2222_BaseMap.gen p₀ L).ext hd hd' fun x => (ha x).trans ((h₀ x).trans (ha' x).symm)
  subst d'
  exact fun x => (hb x).symm.trans (hb' x)

private theorem p28ii2222_EdgePair.post {t : T →+* U} {s : U →+* V} {q : T →+* V}
    {a b : L → N} {P : ModuleCat.{u} V} {c : N → P}
    (h : p28ii2222_EdgePair E t a b) (hc : p28ii2222_BaseMap s c) (w : s.comp t = q) :
    p28ii2222_EdgePair E q (fun x => c (a x)) (fun x => c (b x)) := by
  obtain ⟨d, hd, ha, hb⟩ := h
  exact ⟨_, hd.comp hc w, fun x => congrArg c (ha x), fun x => congrArg c (hb x)⟩

/-- A semilinear map from a scalar extension is cartesian if its composite
with the generator map exhibits the target as the composite scalar extension. -/
private theorem p28ii2222_base_of_square {p : S →+* T} {s : T →+* V} {q : S →+* V}
    {P : ModuleCat.{u} V} (d : Pull p L →ₛₗ[s] P)
    (hb : p28ii2222_BaseMap q (fun x => d (pullGen p L x))) (w : s.comp p = q) :
    p28ii2222_BaseMap s (fun x => d x) := by
  obtain ⟨e, he⟩ := hb
  let i := p28ii2222_scalarComp p s q w L
  let j := i.symm ≪≫ e
  refine ⟨j, ?_⟩
  have h : j.hom = pullLift s d := by
    apply (cancel_epi i.hom).mp
    apply p28ii2222_extend_hom_ext
    intro x
    have hi : i.hom (ChartDescent.gen q x) = pullGen s (Pull p L) (pullGen p L x) :=
      p28ii2222_scalarComp_generator p s q w x
    refine (congrArg (fun f => f (ChartDescent.gen q x))
      (show i.hom ≫ j.hom = e.hom from i.hom_inv_id_assoc _)).trans ((he x).trans ?_)
    exact ((congrArg (pullLift s d) hi).trans (pullLift_gen s d _)).symm
  intro x
  exact (congrArg (fun f => f (ChartDescent.gen s x)) h).trans (pullLift_gen s d x)

private theorem p28ii2222_edgePair_pull (t : T →+* U) (q₁ q₀ : S →+* U)
    (w₁ : t.comp p₁ = q₁) (w₀ : t.comp p₀ = q₀)
    (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L) :
    p28ii2222_BaseMap q₁ (fun x => edgePull t w₀ w₁ ε.hom (ChartDescent.gen q₁ x)) ∧
    p28ii2222_EdgePair ε t (ChartDescent.gen q₀)
      (fun x => edgePull t w₀ w₁ ε.hom (ChartDescent.gen q₁ x)) := by
  let d := pullBase t w₀ L
  have hd : p28ii2222_BaseMap t (fun x => d x) :=
    p28ii2222_base_of_square d ⟨Iso.refl _, fun x => (pullBase_gen t w₀ L x).symm⟩ w₀
  have h₁ : p28ii2222_BaseMap p₁ (fun x => ε.hom (ChartDescent.gen p₁ x)) := ⟨ε, fun _ => rfl⟩
  refine ⟨?_, _, hd, pullBase_gen t w₀ L, fun x => (edgePull_gen t w₀ w₁ ε.hom x).symm⟩
  have h := h₁.comp hd w₁
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun x => (he x).trans (edgePull_gen t w₀ w₁ ε.hom x).symm⟩

private theorem p28ii2222_edgePair_exists (t : T →+* U) {q₀ q₁ : S →+* U}
    (w₀ : t.comp p₀ = q₀) (w₁ : t.comp p₁ = q₁)
    (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    {a : L → N} (ha : p28ii2222_BaseMap q₀ a) :
    ∃ b : L → N, p28ii2222_BaseMap q₁ b ∧ p28ii2222_EdgePair ε t a b := by
  obtain ⟨d, hd, e⟩ := (p28ii2222_BaseMap.gen p₀ L).factor t ha w₀
  have h₁ : p28ii2222_BaseMap p₁ (fun x => ε.hom (ChartDescent.gen p₁ x)) := ⟨ε, fun _ => rfl⟩
  exact ⟨_, h₁.comp hd w₁, d, hd, e, fun _ => rfl⟩

private theorem p28ii2222_pairs_of_cocycle
    (t₀ t₁ t₂ : T →+* U) (q₀ q₁ q₂ : S →+* U)
    (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    (h₀₂ : t₀.comp p₁ = q₂) (h₀₁ : t₀.comp p₀ = q₁)
    (h₂₁ : t₂.comp p₁ = q₁) (h₂₀ : t₂.comp p₀ = q₀)
    (h₁₂ : t₁.comp p₁ = q₂) (h₁₀ : t₁.comp p₀ = q₀)
    (law : edgePull t₀ h₀₁ h₀₂ ε.hom ≫ edgePull t₂ h₂₀ h₂₁ ε.hom =
      edgePull t₁ h₁₀ h₁₂ ε.hom) :
    ∃ b c : L → (extendScalars q₀).obj L,
      p28ii2222_EdgePair ε t₂ (ChartDescent.gen q₀) b ∧
      p28ii2222_EdgePair ε t₁ (ChartDescent.gen q₀) c ∧ p28ii2222_EdgePair ε t₀ b c := by
  obtain ⟨ha, a⟩ := p28ii2222_edgePair_pull t₂ q₁ q₀ h₂₁ h₂₀ ε
  obtain ⟨_, b⟩ := p28ii2222_edgePair_pull t₁ q₂ q₀ h₁₂ h₁₀ ε
  refine ⟨_, _, a, b, ?_⟩
  let d := (edgePull t₂ h₂₀ h₂₁ ε.hom).hom.comp (pullBase t₀ h₀₁ L)
  have hd : p28ii2222_BaseMap t₀ (fun x => d x) := by
    refine p28ii2222_base_of_square d ?_ h₀₁
    simp only [d, LinearMap.comp_apply, pullBase_gen]
    exact ha
  refine ⟨_, hd, fun x => congrArg (edgePull t₂ h₂₀ h₂₁ ε.hom) (pullBase_gen t₀ h₀₁ L x), ?_⟩
  intro x
  exact (congrArg (edgePull t₂ h₂₀ h₂₁ ε.hom) (edgePull_gen t₀ h₀₁ h₀₂ ε.hom x).symm).trans
    (congrArg (fun f => f.hom (ChartDescent.gen q₂ x)) law)

end EdgePairs

section Assembly

variable {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ CommRingCat.{u})
    (A : ∀ X, ModuleCat.{u} (F.obj X)) (f : ∀ {X Y : Cᵒᵖ}, (X ⟶ Y) → A X → A Y)

private def p28ii2222_assembleMap
    (hf : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), p28ii2222_BaseMap (F.map g).hom (f g)) {X Y : Cᵒᵖ} (g : X ⟶ Y) :
    A X ⟶ (restrictScalars (F.map g).hom).obj (A Y) :=
  (extendRestrictScalarsAdj (F.map g).hom).homEquiv _ _ (hf g).choose.hom

private theorem p28ii2222_assembleMap_apply
    (hf : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), p28ii2222_BaseMap (F.map g).hom (f g)) {X Y : Cᵒᵖ} (g : X ⟶ Y) (x : A X) :
    p28ii2222_assembleMap F A f hf g x = f g x := (hf g).choose_spec x

private def p28ii2222_assemble (hf : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), p28ii2222_BaseMap (F.map g).hom (f g))
    (hid : ∀ X (x : A X), f (𝟙 X) x = x)
    (hcomp : ∀ {X Y Z : Cᵒᵖ} (g : X ⟶ Y) (h : Y ⟶ Z) (x : A X), f (g ≫ h) x = f h (f g x)) :
    PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat) where
  obj := A
  map := p28ii2222_assembleMap F A f hf
  map_id X := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (p28ii2222_assembleMap_apply F A f hf (𝟙 X) x).trans (hid X x))
  map_comp g h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change p28ii2222_assembleMap F A f hf (g ≫ h) x =
      p28ii2222_assembleMap F A f hf h (p28ii2222_assembleMap F A f hf g x)
    rw [p28ii2222_assembleMap_apply, p28ii2222_assembleMap_apply, p28ii2222_assembleMap_apply, hcomp]

private theorem p28ii2222_assemble_cartesian
    (hf : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), p28ii2222_BaseMap (F.map g).hom (f g))
    (hid : ∀ X (x : A X), f (𝟙 X) x = x)
    (hcomp : ∀ {X Y Z : Cᵒᵖ} (g : X ⟶ Y) (h : Y ⟶ Z) (x : A X), f (g ≫ h) x = f h (f g x))
    (hA : ∀ X, Module.Finite (F.obj X) (A X) ∧ Module.Projective (F.obj X) (A X)) :
    FiniteCartesian F (p28ii2222_assemble F A f hf hid hcomp) := by
  refine ⟨hA, fun {X Y} g => ?_⟩
  have he : chartPullback F (p28ii2222_assemble F A f hf hid hcomp) g = (hf g).choose.hom := by
    apply p28ii2222_extend_hom_ext
    intro x
    exact (chartPullback_one_tmul _ _ g x).trans
      ((p28ii2222_assembleMap_apply F A f hf g x).trans ((hf g).choose_spec x).symm)
  rw [he]
  exact (hf g).choose.isIso_hom

private theorem p28ii2222_baseMap_of_cartesian (M : PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat))
    (hM : FiniteCartesian F M) {X Y : Cᵒᵖ} (g : X ⟶ Y) :
    p28ii2222_BaseMap (F.map g).hom (fun x : M.obj X => (M.map g x : M.obj Y)) := by
  have := hM.2 g
  exact ⟨asIso (chartPullback F M g), chartPullback_one_tmul F M g⟩

end Assembly

section BaseIso

variable {S : Type u} [CommRing S]

private theorem p28ii2222_BaseMap.iso {L M : ModuleCat.{u} S} {p : S →+* S}
    {a : L → M} (ha : p28ii2222_BaseMap p a) (hp : p = RingHom.id _) :
    ∃ e : L ≅ M, ∀ x, e.hom x = a x := by
  subst p
  obtain ⟨e, he⟩ := ha
  exact ⟨((extendScalarsId S).app L).symm ≪≫ e, he⟩

private theorem p28ii2222_iso_of_baseMaps {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ CommRingCat.{u})
    (M N : PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat)) (v : ∀ i, M.obj i → N.obj i)
    (hv : ∀ i, p28ii2222_BaseMap (RingHom.id (F.obj i)) (v i))
    (hr : ∀ {i j : Cᵒᵖ} (g : i ⟶ j) x, N.map g (v i x) = v j (M.map g x)) :
    ∃ e : M ≅ N, ∀ i x, e.hom.app i x = v i x := by
  choose e he using fun i => (hv i).iso rfl
  refine ⟨PresheafOfModules.isoMk e ?_, he⟩
  intro i j g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (he j (M.map g x)).trans ((hr g x).symm.trans (congrArg (N.map g) (he i x).symm))

end BaseIso

section EdgeIso

private theorem p28ii2222_realizes_of_pair {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ CommRingCat.{u})
    (M : PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat)) (hM : FiniteCartesian F M)
    {i j : Cᵒᵖ} (p₀ p₁ : i ⟶ j)
    {A : ModuleCat.{u} (F.obj i)} (e : A ≅ M.obj i)
    (E : (extendScalars (F.map p₁).hom).obj A ≅ (extendScalars (F.map p₀).hom).obj A)
    (h : p28ii2222_EdgePair E (RingHom.id (F.obj j))
      (fun x => (M.map p₀ (e.hom x) : M.obj j)) (fun x => (M.map p₁ (e.hom x) : M.obj j))) :
    edgeTransport F M hM p₀ p₁ ≪≫ (extendScalars (F.map p₀).hom).mapIso e.symm =
      (extendScalars (F.map p₁).hom).mapIso e.symm ≪≫ E := by
  obtain ⟨d, hd, h₀, h₁⟩ := h
  obtain ⟨D, he⟩ := hd.iso rfl
  let P := extendScalars (F.map p₀).hom
  let Q := extendScalars (F.map p₁).hom
  have a : P.map e.hom ≫ chartPullback F M p₀ = D.hom := by
    apply p28ii2222_extend_hom_ext
    intro x
    simp only [P, ModuleCat.comp_apply, p28ii2222_map_generator, he, h₀, chartPullback_one_tmul]
    rfl
  have b : Q.map e.hom ≫ chartPullback F M p₁ = E.hom ≫ D.hom := by
    apply p28ii2222_extend_hom_ext
    intro x
    simp only [Q, ModuleCat.comp_apply, p28ii2222_map_generator, he, h₁, chartPullback_one_tmul]
    rfl
  apply Iso.ext
  rw [← cancel_epi (Q.map e.hom), ← cancel_mono D.hom]
  change (Q.map e.hom ≫ (edgeTransport F M hM p₀ p₁).hom ≫ P.map e.inv) ≫ D.hom =
    (Q.map e.hom ≫ Q.map e.inv ≫ E.hom) ≫ D.hom
  rw [Iso.hom_inv_id_map_assoc, ← b, Category.assoc, Category.assoc, ← a,
    Iso.inv_hom_id_map_assoc, edgeTransport_hom_chartPullback]

end EdgeIso

universe v w
variable {K : Type v} [Category.{w} K] (B : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u})
local notation "Tr" => (K × SimplexCategory)ᵒᵖ
local notation "Rz" => (Functor.op (zeroIndex K) ⋙ B)
local notation "res" => PresheafOfModules.pushforward₀OfCommRingCat (zeroIndex K) B
local notation "Conn" => ObjectProperty.FullSubcategory (IsCartesian B)

private def p28ii2222_vertexInclusion (i : K) (k : Fin 2) :=
  arrow (𝟙 i) (SimplexCategory.const (.mk 0) (.mk 1) k)

private def p28ii2222_vertexTo (X : (Tr)ᵒᵖ) (k : Fin (X.unop.unop.2.len + 1)) :
    op (op (X.unop.unop.1, SimplexCategory.mk 0)) ⟶ X :=
  arrow (𝟙 X.unop.unop.1) (SimplexCategory.const _ _ k)

private def p28ii2222_edgeTo (X : (Tr)ᵒᵖ) (k : Fin (X.unop.unop.2.len + 1)) :
    op (op (X.unop.unop.1, SimplexCategory.mk 1)) ⟶ X :=
  arrow (𝟙 X.unop.unop.1) (SimplexCategory.mkOfLe 0 k (Fin.zero_le _))

private theorem p28ii2222_vertexTo_comp {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) :
    p28ii2222_vertexTo X 0 ≫ g = (zeroIndex K).op.map g.unop.unop.1.op.op ≫
      p28ii2222_vertexTo Y (g.unop.unop.2.toOrderHom 0) := by
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm) rfl

private theorem p28ii2222_vertexTo_self (i : K) :
    p28ii2222_vertexTo (op (op (i, SimplexCategory.mk 0))) 0 = 𝟙 _ := by
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  exact Prod.ext rfl SimplexCategory.const_eq_id

private theorem p28ii2222_inclusion_edgeTo (X : (Tr)ᵒᵖ) (k : Fin (X.unop.unop.2.len + 1)) (j : Fin 2) :
    p28ii2222_vertexInclusion X.unop.unop.1 j ≫ p28ii2222_edgeTo X k =
      p28ii2222_vertexTo X ((SimplexCategory.mkOfLe 0 k (Fin.zero_le _)).toOrderHom j) := by
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  exact Prod.ext (Category.id_comp _) rfl

private theorem p28ii2222_compat_res {M M' : PresheafOfModules.{u} (B ⋙ forget₂ _ RingCat)}
    (φ : (res).obj M ⟶ (res).obj M') {i j : (Kᵒᵖ)ᵒᵖ} (τ : i ⟶ j) :
    p28ii2222_Compat B ((zeroIndex K).op.map τ) (φ.app i) (φ.app j) :=
  fun x => PresheafOfModules.naturality_apply φ τ x

/-- Extend a morphism from degree zero. Compatibility with the edge gives the same
extension along every vertex, which forces naturality for every simplex operator. -/
private theorem p28ii2222_res_hom_edge (M M' : Conn) (φ : (res).obj M.obj ⟶ (res).obj M'.obj) :
    (∀ i : K,
      (edgeTransport B M.obj M.property (p28ii2222_vertexInclusion i 0) (p28ii2222_vertexInclusion i 1)).hom ≫
        (ModuleCat.extendScalars (posMap B i 1 0)).map (φ.app (op (op i))) =
      (ModuleCat.extendScalars (posMap B i 1 1)).map (φ.app (op (op i))) ≫
        (edgeTransport B M'.obj M'.property (p28ii2222_vertexInclusion i 0) (p28ii2222_vertexInclusion i 1)).hom) →
    ∃! t : M ⟶ M', (res).map t.hom = φ := by
  intro hedge
  have hE (i : K) := (p28ii2222_edge_iff B M.property M'.property
      (p28ii2222_vertexInclusion i 0) (p28ii2222_vertexInclusion i 1) (φ.app (op (op i)))).1 (hedge i)
  have hex (X : (Tr)ᵒᵖ) := p28ii2222_compat_exists B (p28ii2222_vertexTo X 0) (M.property.2 _)
    (φ.app (op (op (X.unop.unop.1))))
  let t : ∀ X, M.obj.obj X ⟶ M'.obj.obj X := fun X => (hex X).choose
  have ht (X : (Tr)ᵒᵖ) : p28ii2222_Compat B (p28ii2222_vertexTo X 0) (φ.app (op (op (X.unop.unop.1)))) (t X) :=
    (hex X).choose_spec
  have hv (X : (Tr)ᵒᵖ) (k : Fin (X.unop.unop.2.len + 1)) :
      p28ii2222_Compat B (p28ii2222_vertexTo X k) (φ.app (op (op (X.unop.unop.1)))) (t X) := by
    obtain ⟨χ, h₀, h₁⟩ := hE (X.unop.unop.1)
    obtain ⟨ω, hω⟩ := p28ii2222_compat_exists B (p28ii2222_edgeTo X k) (M.property.2 _) χ
    have e0 : ω = t X :=
      p28ii2222_compat_unique B (p28ii2222_vertexTo X 0) (M.property.2 _)
        (p28ii2222_compat_of_eq B (p28ii2222_inclusion_edgeTo X k 0) (p28ii2222_compat_trans B h₀ hω)) (ht X)
    rw [← e0]
    exact p28ii2222_compat_of_eq B (p28ii2222_inclusion_edgeTo X k 1) (p28ii2222_compat_trans B h₁ hω)
  have hnat {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) : p28ii2222_Compat B g (t X) (t Y) := by
    obtain ⟨ω, hω⟩ := p28ii2222_compat_exists B g (M.property.2 g) (t X)
    have h1 := p28ii2222_compat_trans B (ht X) hω
    have h2 := p28ii2222_compat_trans B (p28ii2222_compat_res B φ (g.unop.unop.1).op.op)
      (hv Y (g.unop.unop.2.toOrderHom 0))
    have e : ω = t Y := p28ii2222_compat_unique B _ (M.property.2 _) h1
      (p28ii2222_compat_of_eq B (p28ii2222_vertexTo_comp g).symm h2)
    rw [← e]
    exact hω
  let T : M ⟶ M' := ObjectProperty.homMk (p28ii2222_homOfCompat B t hnat)
  have hT : (res).map T.hom = φ := by
    apply PresheafOfModules.hom_ext
    rintro ⟨⟨i⟩⟩
    exact p28ii2222_compat_unique B (p28ii2222_vertexTo (op (op (i, SimplexCategory.mk 0))) 0)
      (M.property.2 _) (ht _)
        (p28ii2222_compat_of_eq B (p28ii2222_vertexTo_self i).symm (p28ii2222_compat_id B _))
  refine ⟨T, hT, fun T' hT' => ?_⟩
  apply ObjectProperty.hom_ext
  apply PresheafOfModules.hom_ext
  intro X
  have hX : T'.hom.app (op (op ((X.unop.unop.1), SimplexCategory.mk 0))) =
      φ.app (op (op (X.unop.unop.1))) := by
    rw [← hT']
    rfl
  exact p28ii2222_compat_unique B _ (M.property.2 _)
    (hX ▸ p28ii2222_compat_hom B T'.hom (p28ii2222_vertexTo X 0)) (ht X)

section VertexMaps

variable (Y₀ : (IsStratified B).FullSubcategory)
private def p28ii2222_system : PresheafOfModules.{u} ((Rz) ⋙ forget₂ _ RingCat) :=
  Y₀.obj.system

local notation "M₀" => p28ii2222_system B Y₀

private def p28ii2222_eps (i : K) : Pull (posMap B i 1 1) (Y₀.obj.system.value i) ≅
    Pull (posMap B i 1 0) (Y₀.obj.system.value i) :=
  letI := Y₀.property.2 i
  asIso (Y₀.obj.map i)

local notation "L" i:max => PresheafOfModules.obj M₀ (op (op i))
local notation "ρ" f:max => CommRingCat.Hom.hom (CategoryTheory.Functor.map B f)

private theorem p28ii2222_scalar_triangle {X Y Z : (Tr)ᵒᵖ} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) : (ρ g).comp (ρ f) = ρ h := by
  rw [← w, Functor.map_comp]
  rfl

private def p28ii2222_edgeBetween (X : (Tr)ᵒᵖ) (i j : Fin (X.unop.unop.2.len + 1)) (h : i ≤ j) :
    op (op ((X.unop.unop.1), SimplexCategory.mk 1)) ⟶ X :=
  arrow (𝟙 X.unop.unop.1) (SimplexCategory.mkOfLe i j h)

private def p28ii2222_tripleTo (X : (Tr)ᵒᵖ) (i j : Fin (X.unop.unop.2.len + 1)) (h : i ≤ j) :
    op (op ((X.unop.unop.1), SimplexCategory.mk 2)) ⟶ X :=
  arrow (𝟙 X.unop.unop.1) (SimplexCategory.mkOfLeComp 0 i j (Fin.zero_le _) h)

private def p28ii2222_faceTo (i : K) (k : Fin 3) := arrow (𝟙 i) (SimplexCategory.δ (n := 1) k)

private theorem p28ii2222_faceTo_tripleTo (X : (Tr)ᵒᵖ) (i j : Fin (X.unop.unop.2.len + 1)) (h : i ≤ j) :
    p28ii2222_faceTo (X.unop.unop.1) 2 ≫ p28ii2222_tripleTo X i j h = p28ii2222_edgeTo X i ∧
    p28ii2222_faceTo (X.unop.unop.1) 1 ≫ p28ii2222_tripleTo X i j h = p28ii2222_edgeTo X j ∧
    p28ii2222_faceTo (X.unop.unop.1) 0 ≫ p28ii2222_tripleTo X i j h = p28ii2222_edgeBetween X i j h := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    exact Prod.ext (Category.id_comp _) (SimplexCategory.Hom.ext_one_left _ _ rfl rfl)

@[reducible] private def p28ii2222_tripleVertex (i : K) (k : Fin 3) :=
  arrow (𝟙 i) (SimplexCategory.const (.mk 0) (.mk 2) k)

/-- The three face comparisons have one common middle vertex by the cocycle. -/
private theorem p28ii2222_triple_pairs (i : K) :
    let p := ρ (p28ii2222_tripleVertex i 0)
    let a := ChartDescent.gen p (M := L i)
    ∃ b c : (L i) → (extendScalars p).obj (L i),
      p28ii2222_EdgePair (p28ii2222_eps B Y₀ i) (ρ (p28ii2222_faceTo i 2)) a b ∧
      p28ii2222_EdgePair (p28ii2222_eps B Y₀ i) (ρ (p28ii2222_faceTo i 1)) a c ∧
      p28ii2222_EdgePair (p28ii2222_eps B Y₀ i) (ρ (p28ii2222_faceTo i 0)) b c := by
  exact p28ii2222_pairs_of_cocycle _ _ _ _ _ _ (p28ii2222_eps B Y₀ i)
    (edgeMap_posMap B i 0 1 (l := 2) rfl) (edgeMap_posMap B i 0 0 (l := 1) rfl)
    (edgeMap_posMap B i 2 1 (l := 1) rfl) (edgeMap_posMap B i 2 0 (l := 0) rfl)
    (edgeMap_posMap B i 1 1 (l := 2) rfl) (edgeMap_posMap B i 1 0 (l := 0) rfl) (Y₀.obj.cocycle i)

private def p28ii2222_simplexModule (X : (Tr)ᵒᵖ) : ModuleCat.{u} (B.obj X) :=
  (extendScalars (ρ (p28ii2222_vertexTo X 0))).obj (L (X.unop.unop.1))

/-- Extend from position zero along each edge out of zero. Pulling back the
triple along the positions `0, i, j` shows that these maps realize every edge,
including when two or all three positions coincide. -/
private theorem p28ii2222_vertex_maps (X : (Tr)ᵒᵖ) :
    ∃ v : Fin (X.unop.unop.2.len + 1) → (L (X.unop.unop.1)) → p28ii2222_simplexModule B Y₀ X,
      (∀ i, p28ii2222_BaseMap (ρ (p28ii2222_vertexTo X i)) (v i)) ∧
      ∀ i j (h : i ≤ j), p28ii2222_EdgePair (p28ii2222_eps B Y₀ (X.unop.unop.1))
        (ρ (p28ii2222_edgeBetween X i j h)) (v i) (v j) := by
  let a := X.unop.unop.1
  let p := ρ (p28ii2222_vertexTo X 0)
  have hex (k : Fin (X.unop.unop.2.len + 1)) : ∃ b : (L a) → p28ii2222_simplexModule B Y₀ X,
      p28ii2222_BaseMap (ρ (p28ii2222_vertexTo X k)) b ∧
      p28ii2222_EdgePair (p28ii2222_eps B Y₀ a) (ρ (p28ii2222_edgeTo X k)) (ChartDescent.gen p) b :=
    p28ii2222_edgePair_exists (ρ (p28ii2222_edgeTo X k))
      (p28ii2222_scalar_triangle B (p28ii2222_inclusion_edgeTo X k 0))
      (p28ii2222_scalar_triangle B (p28ii2222_inclusion_edgeTo X k 1))
      (p28ii2222_eps B Y₀ a) (p28ii2222_BaseMap.gen p (L a))
  choose v hv hw using hex
  refine ⟨v, hv, fun i j h => ?_⟩
  let q := ρ (p28ii2222_tripleVertex a 0)
  let t := ρ (p28ii2222_tripleTo X i j h)
  obtain ⟨d, hd, he⟩ := (p28ii2222_BaseMap.gen q (L a)).factor t (p28ii2222_BaseMap.gen p (L a))
    (p28ii2222_scalar_triangle B (f := p28ii2222_tripleVertex a 0) (g := p28ii2222_tripleTo X i j h)
      (h := p28ii2222_vertexTo X 0) (by
        apply Quiver.Hom.unop_inj
        apply Quiver.Hom.unop_inj
        exact Prod.ext (Category.id_comp _) rfl))
  obtain ⟨b, c, hb, hc, hbc⟩ := p28ii2222_triple_pairs B Y₀ a
  obtain ⟨fi, fj, fij⟩ := p28ii2222_faceTo_tripleTo X i j h
  have hi := (hb.post hd (p28ii2222_scalar_triangle B fi)).unique (hw i) he
  have hj := (hc.post hd (p28ii2222_scalar_triangle B fj)).unique (hw j) he
  rw [← funext hi, ← funext hj]
  exact hbc.post hd (p28ii2222_scalar_triangle B fij)

private def p28ii2222_changeEdge {i j : K} (t : i ⟶ j) := arrow t (𝟙 (SimplexCategory.mk 1))

private theorem p28ii2222_change_pair (h₀ : FiniteCartesian (Rz) M₀)
    {i j : K} (t : i ⟶ j) :
    p28ii2222_EdgePair (p28ii2222_eps B Y₀ i) (ρ (p28ii2222_changeEdge t))
      (fun x => ChartDescent.gen (posMap B j 1 0) ((M₀).map t.op.op x : L j))
      (fun x => (p28ii2222_eps B Y₀ j).hom (ChartDescent.gen (posMap B j 1 1) ((M₀).map t.op.op x : L j))) := by
  let d := pullSquare (degMap B t (𝟙 (SimplexCategory.mk 1)))
    (degMap_posMap B t (𝟙 (SimplexCategory.mk 1)) 0) (Y₀.obj.system.trans t)
  have hd : p28ii2222_BaseMap (ρ (p28ii2222_changeEdge t)) (fun x => d x) := by
    refine p28ii2222_base_of_square d ?_ (degMap_posMap B t (𝟙 (SimplexCategory.mk 1)) 0)
    obtain ⟨e, he⟩ := (p28ii2222_baseMap_of_cartesian (Rz) M₀ h₀ t.op.op).comp
      (p28ii2222_BaseMap.gen (posMap B j 1 0) (L j))
      (q := (posMap B j 1 0).comp (degMap B t (𝟙 (SimplexCategory.mk 0)))) rfl
    exact ⟨e, fun x => (he x).trans (pullSquare_gen _ (degMap_posMap B t
      (𝟙 (SimplexCategory.mk 1)) 0) (Y₀.obj.system.trans t) x).symm⟩
  exact ⟨_, hd, pullSquare_gen _ (degMap_posMap B t (𝟙 (SimplexCategory.mk 1)) 0) (Y₀.obj.system.trans t),
    Y₀.obj.natural t⟩

private theorem p28ii2222_edgeTo_comp {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) (k : Fin (X.unop.unop.2.len + 1)) :
    let θ := g.unop.unop.2.toOrderHom
    p28ii2222_edgeTo X k ≫ g = p28ii2222_changeEdge (g.unop.unop.1) ≫
      p28ii2222_edgeBetween Y (θ 0) (θ k) (θ.monotone (Fin.zero_le _)) := by
  intro θ
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    (SimplexCategory.Hom.ext_one_left _ _ rfl rfl)

/-- The comparison defined on the first vertex respects every other vertex.
Compare the two ways of mapping the edge from zero to that vertex. -/
private theorem p28ii2222_arrow_map
    (v : ∀ X : (Tr)ᵒᵖ, Fin (X.unop.unop.2.len + 1) →
      (L (X.unop.unop.1)) → p28ii2222_simplexModule B Y₀ X)
    (h₀ : FiniteCartesian (Rz) M₀)
    (hv : ∀ X i, p28ii2222_BaseMap (ρ (p28ii2222_vertexTo X i)) (v X i))
    (hw : ∀ X i j (h : i ≤ j),
      p28ii2222_EdgePair (p28ii2222_eps B Y₀ (X.unop.unop.1)) (ρ (p28ii2222_edgeBetween X i j h)) (v X i) (v X j))
    {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) :
    ∃ f : p28ii2222_simplexModule B Y₀ X → p28ii2222_simplexModule B Y₀ Y, p28ii2222_BaseMap (ρ g) f ∧
      ∀ k x, f (v X k x) =
        v Y (g.unop.unop.2.toOrderHom k) ((M₀).map (g.unop.unop.1).op.op x) := by
  let t := g.unop.unop.1
  let θ := g.unop.unop.2.toOrderHom
  have hm := (p28ii2222_baseMap_of_cartesian (Rz) M₀ h₀ t.op.op).comp (hv Y (θ 0))
    (q := (posMap B Y.unop.unop.1 Y.unop.unop.2.len (θ 0)).comp (degMap B t (𝟙 (SimplexCategory.mk 0)))) rfl
  obtain ⟨f, hf, h⟩ := (hv X 0).factor (ρ g) hm (degMap_posMap B t g.unop.unop.2 0)
  refine ⟨f, hf, fun k => ?_⟩
  have h₁ := (hw X 0 k (Fin.zero_le _)).post hf (p28ii2222_scalar_triangle B (p28ii2222_edgeTo_comp g k))
  obtain ⟨d, hd, ha, hb⟩ := hw Y (θ 0) (θ k) (θ.monotone (Fin.zero_le _))
  have h₂ := (p28ii2222_change_pair B Y₀ h₀ t).post hd
    (p28ii2222_scalar_triangle B (f := p28ii2222_changeEdge t)
      (g := p28ii2222_edgeBetween Y (θ 0) (θ k) (θ.monotone (Fin.zero_le _))) rfl)
  exact fun x => (h₁.unique h₂ (fun y => (h y).trans (ha _).symm) x).trans (hb _)

private theorem p28ii2222_scalar_self (F : (Tr)ᵒᵖ ⥤ CommRingCat.{u}) {X : (Tr)ᵒᵖ} {g : X ⟶ X} (h : g = 𝟙 _) :
    (F.map g).hom = RingHom.id _ := by
  rw [h, F.map_id]
  rfl

/-- Composition and identity can be tested on the generators at position zero. -/
private theorem p28ii2222_diagram
    (v : ∀ X : (Tr)ᵒᵖ, Fin (X.unop.unop.2.len + 1) →
      (L (X.unop.unop.1)) → p28ii2222_simplexModule B Y₀ X)
    (h₀ : FiniteCartesian (Rz) M₀)
    (hv : ∀ X i, p28ii2222_BaseMap (ρ (p28ii2222_vertexTo X i)) (v X i))
    (hw : ∀ X i j (h : i ≤ j),
      p28ii2222_EdgePair (p28ii2222_eps B Y₀ (X.unop.unop.1))
        (ρ (p28ii2222_edgeBetween X i j h)) (v X i) (v X j)) :
    ∃ f : ∀ {X Y : (Tr)ᵒᵖ}, (X ⟶ Y) → p28ii2222_simplexModule B Y₀ X → p28ii2222_simplexModule B Y₀ Y,
      (∀ {X Y} (g : X ⟶ Y), p28ii2222_BaseMap (ρ g) (f g)) ∧
      (∀ X x, f (𝟙 X) x = x) ∧
      (∀ {X Y Z} (g : X ⟶ Y) (h : Y ⟶ Z) x, f (g ≫ h) x = f h (f g x)) ∧
      ∀ {X Y} (g : X ⟶ Y) k x, f g (v X k x) =
        v Y (g.unop.unop.2.toOrderHom k) ((M₀).map (g.unop.unop.1).op.op x) := by
  have maps {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) := p28ii2222_arrow_map B Y₀ v h₀ hv hw g
  let f {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) := (maps g).choose
  have hf {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) : p28ii2222_BaseMap (ρ g) (f g) := (maps g).choose_spec.1
  have ht {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) k x : f g (v X k x) =
      v Y (g.unop.unop.2.toOrderHom k) ((M₀).map (g.unop.unop.1).op.op x) :=
    (maps g).choose_spec.2 k x
  refine ⟨@f, @hf, ?_, ?_, @ht⟩
  · intro X x
    refine congrFun ((hv X 0).ext (hf (𝟙 X))
      (p28ii2222_BaseMap.id _ (p28ii2222_scalar_self B (g := 𝟙 X) rfl) _) ?_) x
    intro x
    exact (ht (𝟙 X) 0 x).trans (congrArg (v X 0) ((M₀).map_id_apply _ x))
  · intro X Y Z g h y
    have hc := (hf g).comp (hf h) (p28ii2222_scalar_triangle B (f := g) (g := h) (h := g ≫ h) rfl)
    refine congrFun ((hv X 0).ext (hf (g ≫ h)) hc ?_) y
    intro x
    let k := g.unop.unop.2.toOrderHom 0
    let l := h.unop.unop.2.toOrderHom k
    have w := congrArg (v Z l)
      ((M₀).map_comp_apply (g.unop.unop.1).op.op (h.unop.unop.1).op.op x)
    exact (ht (g ≫ h) 0 x).trans (w.trans ((ht h k ((M₀).map (g.unop.unop.1).op.op x)).symm.trans
      (congrArg (f h) (ht g 0 x).symm)))

private theorem p28ii2222_edgeBetween_self (i : K) :
    p28ii2222_edgeBetween (op (op (i, SimplexCategory.mk 1))) 0 1 (Fin.zero_le _) = 𝟙 _ := by
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  exact Prod.ext rfl (SimplexCategory.Hom.ext_one_left _ _ rfl rfl)

/-- Assemble the maps on tensor generators, retaining the compatible vertex
maps so the original coefficients and transport can be recovered. -/
private theorem p28ii2222_cartesian_presentation (h₀ : FiniteCartesian (Rz) M₀) :
    ∃ (M : Conn) (v : ∀ X : (Tr)ᵒᵖ, Fin (X.unop.unop.2.len + 1) →
      (L (X.unop.unop.1)) → M.obj.obj X),
      (∀ X i, p28ii2222_BaseMap (ρ (p28ii2222_vertexTo X i)) (v X i)) ∧
      (∀ X i j (h : i ≤ j),
        p28ii2222_EdgePair (p28ii2222_eps B Y₀ (X.unop.unop.1))
          (ρ (p28ii2222_edgeBetween X i j h)) (v X i) (v X j)) ∧
      ∀ {X Y} (g : X ⟶ Y) k x, M.obj.map g (v X k x) =
        v Y (g.unop.unop.2.toOrderHom k) ((M₀).map (g.unop.unop.1).op.op x) := by
  choose v hv hw using p28ii2222_vertex_maps B Y₀
  obtain ⟨f, hf, hid, hc, ht⟩ := p28ii2222_diagram B Y₀ v h₀ hv hw
  let A := p28ii2222_simplexModule B Y₀
  let P := p28ii2222_assemble B A (@f) (@hf) hid (@hc)
  have hP : FiniteCartesian B P :=
    p28ii2222_assemble_cartesian B A (@f) (@hf) hid (@hc) fun X =>
      p28ii2222_finiteProjective_extension (ρ (p28ii2222_vertexTo X 0)) _ (h₀.1 (op (op (X.unop.unop.1))))
  have hr {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) k x :
      P.map g (v X k x) = v Y (g.unop.unop.2.toOrderHom k)
        ((M₀).map (g.unop.unop.1).op.op x) :=
    (p28ii2222_assembleMap_apply B A (@f) (@hf) g _).trans (ht g k x)
  exact ⟨⟨P, hP⟩, v, hv, hw, @hr⟩

end VertexMaps

section Identification

/-- At a degree-zero object the sole vertex is the identity. The corresponding
base change gives the required isomorphism of coefficient systems. -/
private theorem p28ii2222_identify_vertices
    (F : (Tr)ᵒᵖ ⥤ CommRingCat.{u})
    (M₀ : PresheafOfModules.{u} (((zeroIndex K).op ⋙ F) ⋙ forget₂ _ RingCat))
    (M : PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat))
    (v : ∀ X : (Tr)ᵒᵖ, Fin (X.unop.unop.2.len + 1) →
      M₀.obj (op (op (X.unop.unop.1))) → M.obj X)
    (hv : ∀ X i, p28ii2222_BaseMap (F.map (p28ii2222_vertexTo X i)).hom (v X i))
    (hr : ∀ {X Y} (g : X ⟶ Y) k x, M.map g (v X k x) =
      v Y (g.unop.unop.2.toOrderHom k) (M₀.map (g.unop.unop.1).op.op x)) :
    ∃ E : M₀ ≅ (PresheafOfModules.pushforward₀OfCommRingCat (zeroIndex K) F).obj M, ∀ i x,
      E.hom.app (op (op i)) x = v (op (op (i, SimplexCategory.mk 0))) 0 x := by
  let w (i : (Kᵒᵖ)ᵒᵖ) : M₀.obj i →
      ((PresheafOfModules.pushforward₀OfCommRingCat (zeroIndex K) F).obj M).obj i :=
    v ((zeroIndex K).op.obj i) 0
  have h (i : (Kᵒᵖ)ᵒᵖ) : p28ii2222_BaseMap (RingHom.id (((zeroIndex K).op ⋙ F).obj i)) (w i) := by
    have hi := hv (op (op (i.unop.unop, SimplexCategory.mk 0))) 0
    exact hi.congr (p28ii2222_scalar_self F (p28ii2222_vertexTo_self i.unop.unop))
  obtain ⟨E, hE⟩ := p28ii2222_iso_of_baseMaps ((zeroIndex K).op ⋙ F) M₀
    ((PresheafOfModules.pushforward₀OfCommRingCat (zeroIndex K) F).obj M) w h
    (fun {i j} g x => hr ((zeroIndex K).op.map g) 0 x)
  exact ⟨E, fun i => hE (op (op i))⟩

private theorem p28ii2222_identify_edge
    (F : (Tr)ᵒᵖ ⥤ CommRingCat.{u})
    (M₀ : PresheafOfModules.{u} (((zeroIndex K).op ⋙ F) ⋙ forget₂ _ RingCat))
    (ε : ∀ i : K, (extendScalars (F.map (p28ii2222_vertexInclusion i 1)).hom).obj (M₀.obj (op (op i))) ≅
      (extendScalars (F.map (p28ii2222_vertexInclusion i 0)).hom).obj (M₀.obj (op (op i))))
    (M : PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat))
    (v : ∀ X : (Tr)ᵒᵖ, Fin (X.unop.unop.2.len + 1) →
      M₀.obj (op (op (X.unop.unop.1))) → M.obj X)
    (hw : ∀ X i j (h : i ≤ j),
      p28ii2222_EdgePair (ε (X.unop.unop.1)) (F.map (p28ii2222_edgeBetween X i j h)).hom (v X i) (v X j))
    (hr : ∀ {X Y} (g : X ⟶ Y) k x, M.map g (v X k x) =
      v Y (g.unop.unop.2.toOrderHom k) (M₀.map (g.unop.unop.1).op.op x))
    (E : M₀ ≅ (PresheafOfModules.pushforward₀OfCommRingCat (zeroIndex K) F).obj M)
    (he : ∀ i x, E.hom.app (op (op i)) x = v (op (op (i, SimplexCategory.mk 0))) 0 x)
    (i : K) :
    let X := op (op (i, SimplexCategory.mk 1))
    let a := fun (k : Fin 2) (x : M₀.obj (op (op i))) =>
      (M.map (p28ii2222_vertexInclusion i k) (E.hom.app (op (op i)) x) : M.obj X)
    p28ii2222_EdgePair (ε i) (RingHom.id (F.obj X)) (a 0) (a 1) := by
  intro X a
  have h (k : Fin 2) (x : M₀.obj (op (op i))) : a k x = v X k x :=
    (congrArg (M.map (p28ii2222_vertexInclusion i k)) (he i x)).trans
      ((hr (p28ii2222_vertexInclusion i k) 0 x).trans
        (congrArg (v X k) (M₀.map_id_apply (op (op i)) x)))
  have pair := hw (op (op (i, SimplexCategory.mk 1))) 0 1 (Fin.zero_le _)
  exact pair.congr (p28ii2222_scalar_self F (p28ii2222_edgeBetween_self i)) (fun x => (h 0 x).symm)
    (fun x => (h 1 x).symm)

end Identification

private theorem p28ii2222_edge_eq (M : Conn) (i : K) :
    edge M.property i =
      (edgeTransport B M.obj M.property (p28ii2222_vertexInclusion i 0) (p28ii2222_vertexInclusion i 1)).hom := by
  have := position_isIso M.property i 1 0
  apply (cancel_mono (position M.obj i 1 0)).mp
  have h : edge M.property i ≫ position M.obj i 1 0 = position M.obj i 1 1 :=
    ModuleCat.hom_ext (LinearMap.ext (position_edge M.property i))
  refine h.trans ?_
  rw [position_eq_chartPullback, position_eq_chartPullback]
  exact (edgeTransport_hom_chartPullback B M.obj M.property _ _).symm

private theorem p28ii2222_unique_lift (M M' : Conn)
    (φ : (stratification B).obj M ⟶ (stratification B).obj M') :
    ∃! t : M ⟶ M', (stratification B).map t = φ := by
  have h (i : K) : edge M.property i ≫ pullMap _ (DegreeZeroSystem.component φ.hom.hom i) =
      pullMap _ (DegreeZeroSystem.component φ.hom.hom i) ≫ edge M'.property i :=
    (φ.hom.comm i).symm
  obtain ⟨t, ht, hu⟩ := p28ii2222_res_hom_edge B M M' φ.hom.hom fun i => by
    have e := h i
    rw [p28ii2222_edge_eq B M, p28ii2222_edge_eq B M'] at e
    exact e
  refine ⟨t, ObjectProperty.hom_ext _ (Transport.hom_ext ht), fun t' ht' => hu t' ?_⟩
  exact congrArg (fun x => x.hom.hom) ht'

/-- The comparison on vertices identifies the reconstructed transport with
the original one since the two identifications agree on the universal edge. -/
private theorem p28ii2222_presentation (Y : (IsStratified B).FullSubcategory) :
    ∃ M : Conn, Nonempty ((stratification B).obj M ≅ Y) := by
  obtain ⟨M, v, hv, hw, hr⟩ := p28ii2222_cartesian_presentation B Y Y.property.1
  obtain ⟨E, hE⟩ := p28ii2222_identify_vertices B Y.obj.system M.obj v hv hr
  refine ⟨M, ⟨ObjectProperty.isoMk _ (Transport.isoMk (X := (stratify B).obj M)
    (Y := Y.obj) E.symm ?_)⟩⟩
  intro i
  let F := PresheafOfModules.evaluation.{u} ((Rz) ⋙ forget₂ _ RingCat) (op (op i))
  have a := p28ii2222_realizes_of_pair B M.obj M.property
    (p28ii2222_vertexInclusion i 0) (p28ii2222_vertexInclusion i 1)
    (F.mapIso E) (p28ii2222_eps B Y i)
    (p28ii2222_identify_edge B Y.obj.system (p28ii2222_eps B Y) M.obj v hw hr E hE i)
  apply (Transport.comm_iff (X := (stratify B).obj M) (Y := Y.obj) E.symm.hom i).mp
  have h : pullMap _ (DegreeZeroSystem.component (M := (inZero B).obj M.obj)
      (N := Y.obj.system) E.symm.hom i) ≫ Y.obj.map i =
      edge M.property i ≫ pullMap _ (DegreeZeroSystem.component (M := (inZero B).obj M.obj)
        (N := Y.obj.system) E.symm.hom i) := by
    rw [p28ii2222_edge_eq B M]
    exact (congrArg Iso.hom a).symm
  exact h

private theorem p28ii2222_strat_equiv : (stratification B).IsEquivalence where
  full := ⟨fun {M M'} φ => (p28ii2222_unique_lift B M M' φ).exists⟩
  faithful := ⟨fun {M M' _ _} h => (p28ii2222_unique_lift B M M' _).unique h rfl⟩
  essSurj := ⟨p28ii2222_presentation B⟩

end Reconstruction

section WholeCharts

open Masullo.ADIV

local notation "I" => Functor.op (levelSite f N k)

/-- The structure map to the whole chart gives a distinguished factorization.
Every other factorization maps to this one by its underlying index map. -/
private def p28ii2222_center (Y : (EtaleChart f N k)ᵒᵖ) : CostructuredArrow I Y :=
  CostructuredArrow.mk (Y := op (op ((Y.unop.index.1.1, Y.unop.index.2), Y.unop.index.1.2)))
    Y.unop.toWhole.op

private def p28ii2222_toCenter {Y : (EtaleChart f N k)ᵒᵖ} (a : CostructuredArrow I Y) :
    a ⟶ p28ii2222_center f N k Y := by
  let g := a.hom.unop.indices
  refine CostructuredArrow.homMk (Cosimplicial.arrow (g.1.1, g.2) g.1.2) ?_
  apply Quiver.Hom.unop_inj
  exact EtaleChart.hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (Spec _))))
    (Category.comp_id g)

private theorem p28ii2222_toCenter_natural {Y : (EtaleChart f N k)ᵒᵖ}
    {a b : CostructuredArrow I Y} (t : a ⟶ b) :
    t ≫ p28ii2222_toCenter f N k b = p28ii2222_toCenter f N k a := by
  have h := congrArg (fun g => g.unop.indices) (CostructuredArrow.w t)
  apply CostructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  exact congrArg (fun g => ((g.1.1, g.2), g.1.2)) h

private theorem p28ii2222_initial : (I).Initial := by
  constructor
  intro Y
  have : Nonempty (CostructuredArrow I Y) := ⟨p28ii2222_center f N k Y⟩
  apply IsConnected.of_constant_of_preserves_morphisms
  intro α F h a b
  exact (h (p28ii2222_toCenter f N k a)).trans (h (p28ii2222_toCenter f N k b)).symm

/-- Extend by scalar extension to affine étale charts. The distinguished
factorizations trivialize the descent diagrams, and finite projectivity
transfers the sheaf condition from the rings to the modules. -/
private theorem p28ii2222_whole_essSurj : (facToCartesian f N k).EssSurj := by
  have := p28ii2222_initial f N k
  constructor
  intro M
  have ht : ∀ (Y : (EtaleChart f N k)ᵒᵖ)
      (F : CostructuredArrow I Y ⥤ ModuleCat.{u} ((EtaleChart.sections f N k).obj Y))
      [∀ {i j} (t : i ⟶ j), IsIso (F.map t)],
      ∃ (B : ModuleCat.{u} ((EtaleChart.sections f N k).obj Y)) (e : ∀ i, F.obj i ≅ B),
        ∀ {i j} (t : i ⟶ j), F.map t ≫ (e j).hom = (e i).hom := by
    intro Y F _
    refine ⟨F.obj (p28ii2222_center f N k Y), fun i =>
      asIso (F.map (p28ii2222_toCenter f N k i)), ?_⟩
    intro i j t
    exact (F.map_comp t _).symm.trans (congrArg F.map (p28ii2222_toCenter_natural f N k t))
  obtain ⟨E, hE, ⟨e⟩⟩ := ChartDescent.extend_of_trivial (levelSite f N k)
    (EtaleChart.sections f N k) (M := M.obj) M.property ht
  have hs : IsFacCrystal f N k E := by
    refine ⟨?_, hE⟩
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
    rw [isSheaf_iff_isSheaf_of_type]
    exact fun X S hS => projective_sheafFor E hE S (sections_isSheaf_forget f N k S hS)
  exact ⟨⟨E, hs⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

private theorem p28ii2222_whole_equiv : (facToCartesian f N k).IsEquivalence := by
  have := p28ii2222_initial f N k
  have hb (M M' : (IsFacCrystal f N k).FullSubcategory) :
      Function.Bijective ((facRestrict f N k).map (X := M.obj) (Y := M'.obj)) :=
    restriction_bijective (levelSite f N k) (EtaleChart.sections f N k) M.property.2
  refine ⟨⟨?_⟩, ⟨?_⟩, p28ii2222_whole_essSurj f N k⟩
  · intro M M' g h e
    exact ObjectProperty.hom_ext _ ((hb M M').1 (congrArg (fun t => t.hom) e))
  · intro M M' g
    obtain ⟨h, hh⟩ := (hb M M').2 g.hom
    exact ⟨ObjectProperty.homMk h, ObjectProperty.hom_ext _ hh⟩

end WholeCharts

/-- Paper: Complete Proposition II.2.2.1.1 (c1), p. 160. The finite locally free crystals on
`𝒫_fac(X/A)` are equivalent to the systems of finite projective modules `N_{U,V,r}` over
`B^0_{U,V,r}`, with transitive base change isomorphisms in `(U, V, r)` and compatible isomorphisms
`ε : p₁^*N ≅ p₀^*N` over `B^1_{U,V,r}` with `s^*ε = 1` and `p₀₁^*ε ∘ p₁₂^*ε = p₀₂^*ε`.

Forward proof: the quasi-inverse takes `p₀^*N` in degree `a` and uses `ε` pulled back along
`(0, θ(0))` to change positions (proof of Proposition II.2.2.1.1, "Conversely in degree `a`"). -/
theorem facStratification_equivalence [Smooth f] : (facStratification f N k).IsEquivalence := by
  have := p28ii2222_whole_equiv f N k
  have := p28ii2222_strat_equiv (levelRings f N k)
  exact Functor.isEquivalence_trans (facToCartesian f N k) (stratification (levelRings f N k))

/-- Paper: Complete Proposition II.2.2.1.1 (c2), p. 160. The equivalence of (c1) is an equivalence
of tensor categories: `facStratification` is a tensor functor (`instMonoidalFacStratification`,
with `ε ⊗ ε'` on tensor products) and an equivalence, so the comparison maps of the tensor
structures are invertible. -/
theorem facStratification_monoidal [Smooth f] :
    (facStratification f N k).IsEquivalence ∧
      ∀ M M' : (IsFacCrystal f N k).FullSubcategory,
        IsIso (Functor.LaxMonoidal.μ (facStratification f N k) M M') :=
  ⟨facStratification_equivalence f N k, fun _ _ => inferInstance⟩

/-! ### Theorem II.2.2.2.2: connections -/

/-- The ring maps of the substitutions `(1,0)`, `(0,1,0)` and `(1,0,1)` of positions on the rings
`B^a_{U,V,r}` of the diagram `levelRings`, with their identities (`PositionSwaps`). The
substitutions `T_{j,v} ↦ T_{ρ(j), v}` are not order preserving, but they preserve the kernel of
evaluation, hence are of the form `Normalized.adamsMap` (`levelRingsRelabel`). -/
theorem levelRings_positionSwaps (C : Chart f) (r : ℕ+) :
    Nonempty (PositionSwaps (levelRings f N k) (C, OrderDual.toDual r)) := by
  have pos (a : ℕ) (i : Fin (a + 1)) :
      posMap (levelRings f N k) (C, OrderDual.toDual r) a i =
        levelRingsRelabel (N := N) (k := k) C r (fun _ => i) :=
    degMap_levelRings_id_eq C r _
  have edge (i : Fin 3) :
      edgeMap (levelRings f N k) (C, OrderDual.toDual r) i =
        levelRingsRelabel (N := N) (k := k) C r (Fin.succAbove i : Fin 2 → Fin 3) :=
    degMap_levelRings_id_eq C r _
  have degen : degenMap (levelRings f N k) (C, OrderDual.toDual r) =
      levelRingsRelabel (N := N) (k := k) C r
        ((SimplexCategory.σ (n := 0) 0).toOrderHom : Fin 2 → Fin 1) :=
    degMap_levelRings_id_eq C r _
  have cmp {a b d : ℕ} (ρ : Fin (a + 1) → Fin (b + 1)) (ρ' : Fin (b + 1) → Fin (d + 1))
      (σ : Fin (a + 1) → Fin (d + 1)) (h : ρ' ∘ ρ = σ) :
      (levelRingsRelabel (N := N) (k := k) C r ρ').comp
        (levelRingsRelabel (N := N) (k := k) C r ρ) =
          levelRingsRelabel (N := N) (k := k) C r σ :=
    (levelRingsRelabel_comp C r ρ ρ').trans (congrArg _ h)
  refine ⟨{
    swap := levelRingsRelabel (N := N) (k := k) C r (![1, 0] : Fin 2 → Fin 2)
    left := levelRingsRelabel (N := N) (k := k) C r (![0, 1, 0] : Fin 3 → Fin 2)
    right := levelRingsRelabel (N := N) (k := k) C r (![1, 0, 1] : Fin 3 → Fin 2)
    swap_zero := ?_, swap_one := ?_, left_zero := ?_, left_one := ?_, left_two := ?_,
    right_zero := ?_, right_one := ?_, right_two := ?_ }⟩
  · rw [pos, pos]
    exact cmp _ _ _ (funext fun x => rfl)
  · rw [pos, pos]
    exact cmp _ _ _ (funext fun x => rfl)
  · rw [edge]
    exact cmp _ _ _ (funext fun x => by fin_cases x <;> rfl)
  · rw [edge, pos, degen]
    refine (cmp _ _ _ (funext fun x => by fin_cases x <;> rfl)).trans
      (cmp _ _ _ (funext fun x => rfl)).symm
  · rw [edge]
    exact (cmp _ _ id (funext fun x => by fin_cases x <;> rfl)).trans
      (levelRingsRelabel_id C r 1)
  · rw [edge]
    exact (cmp _ _ id (funext fun x => by fin_cases x <;> rfl)).trans
      (levelRingsRelabel_id C r 1)
  · rw [edge, pos, degen]
    refine (cmp _ _ _ (funext fun x => by fin_cases x <;> rfl)).trans
      (cmp _ _ _ (funext fun x => rfl)).symm
  · rw [edge]
    exact cmp _ _ _ (funext fun x => by fin_cases x <;> rfl)

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. "Why is `T` necessarily invertible? The
substitution of positions `(0, 1, 0)` for `(0, 1, 2)` defines a ring map `B² → B¹`", and
`(1, 0, 1)` another; applied to the cocycle identity they give `T₀₁T₁₀ = 1 = T₁₀T₀₁`. Hence every
system with a transport over the rings `B^a_{U,V,r}` has invertible `ε`.

The substitutions are not order preserving, so the maps of `Chart.levelMap` (monotone `θ`) do not
supply them; they are the maps `levelRingsRelabel` of the substitutions `T_{j,v} ↦ T_{ρ(j),v}`,
which preserve the kernel of evaluation, hence are of the form `Normalized.adamsMap`
(`levelRings_positionSwaps`). -/
theorem levelRings_transport_isIso [Smooth f] (Y : Transport (levelRings f N k))
    (c : Chart f × ℕ+ᵒᵈ) : IsIso (Y.map c) := by
  obtain ⟨C, r⟩ := c
  obtain ⟨h⟩ := levelRings_positionSwaps f N k C (OrderDual.ofDual r)
  exact Transport.isIso_of_positionSwaps Y (C, r) h

/-- Paper: Complete Theorem II.2.2.2.2, p. 162. The system `N_{U,V,r}` with the integrable
connection `∇v = ε(1 ⊗_{p₁} v) - 1 ⊗_{p₀} v` of a finite locally free crystal. -/
@[expose] def facConnection : (IsFacCrystal f N k).FullSubcategory ⥤
    (IsConnectionSystem (levelRings f N k)).FullSubcategory :=
  facStratification f N k ⋙ stratifiedToConnection (levelRings f N k)

/-- The functor from crystals to systems with connection is a tensor functor. -/
instance instMonoidalFacConnection : (facConnection f N k).Monoidal :=
  inferInstanceAs ((facStratification f N k ⋙ stratifiedToConnection (levelRings f N k)).Monoidal)

/-- Paper: Complete Theorem II.2.2.2.2 (c1), p. 162. The category of finite locally free
crystals is equivalent to the category of systems of finite projective modules `N_{U,V,r}` with
compatible base changes and an integrable connection as in Definition II.2.2.2.1.

Forward proof: `facStratification_equivalence` and `levelRings_transport_isIso`, with
`stratifiedToConnection_isEquivalence`. -/
theorem facConnection_equivalence [Smooth f] : (facConnection f N k).IsEquivalence := by
  have h1 := facStratification_equivalence f N k
  have h2 : (stratifiedToConnection (levelRings f N k)).IsEquivalence :=
    stratifiedToConnection_isEquivalence fun Y c => levelRings_transport_isIso f N k Y c
  exact Functor.isEquivalence_trans (facStratification f N k)
    (stratifiedToConnection (levelRings f N k))

/-- Paper: Complete Theorem II.2.2.2.2 (c2), p. 162. The equivalence of (c1) is an equivalence of
tensor categories: on tensor products the isomorphism is `T ⊗ T'`, so that
`∇(v ⊗ w) = ∇v ⊗ w + v ⊗ ∇'w + ∇v ⊗ ∇'w` with the last term multiplied in `B¹`. -/
theorem facConnection_monoidal [Smooth f] :
    (facConnection f N k).IsEquivalence ∧
      ∀ M M' : (IsFacCrystal f N k).FullSubcategory,
        IsIso (Functor.LaxMonoidal.μ (facConnection f N k) M M') :=
  ⟨facConnection_equivalence f N k, fun _ _ => inferInstance⟩

/-- Paper: Complete Theorem II.2.2.2.2 (c3), p. 162, equation (II.2.2.2.4). The connection
associated to a crystal with stratification `ε` is `∇v = ε(1 ⊗_{p₁} v) - 1 ⊗_{p₀} v`, an equality in
`p₀^*N ⊇ H ⊗_{B⁰,p₀} N`: after the inclusion `H ⊗_{B⁰,p₀} N → p₀^*N`. -/
theorem facConnection_incl_nabla (M : (IsFacCrystal f N k).FullSubcategory)
    (c : Chart f × ℕ+ᵒᵈ) (v : ((facConnection f N k).obj M).obj.system.value c) :
    idealIncl (posMap (levelRings f N k) c 1 0) _ _ (((facConnection f N k).obj M).obj.nabla c v) =
      ((facStratification f N k).obj M).obj.map c (pullGen _ _ v) - pullGen _ _ v :=
  Transport.incl_operator _ c v

end Masullo.PartII.Chapter2
