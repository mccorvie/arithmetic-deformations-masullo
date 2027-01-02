module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Cocycle

/-!
# Classes in degree one killed by a covering

Paper: Complete Theorem I.3.5.3.2, p. 103. Let a site be contained in a larger one, for example the
étale spaces over an affinoid in the site which also contains the étale schemes over the spectrum.
Let `W` cover the terminal object of the larger site and suppose that `W` and its products have
models in the smaller site with the same sections of a constant sheaf. Then restriction in degree
one is injective on the classes killed by `W`, and its image contains each class killed by the
model of `W`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ConstantSheaf Stacks.Cohomology.Torsors
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

section Sections
variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}

/-- Restriction of sections of an abelian sheaf. -/
@[expose] def res (P : Sheaf J Ab₁) {z w : C} (f : z ⟶ w) : P.obj.obj (op w) →+ P.obj.obj (op z) :=
  (P.obj.map f.op).hom

theorem res_res (P : Sheaf J Ab₁) {x z w : C} (f : x ⟶ z) (g : z ⟶ w) (s : P.obj.obj (op w)) :
    res P f (res P g s) = res P (f ≫ g) s :=
  (ConcreteCategory.congr_hom (P.obj.map_comp g.op f.op) s).symm

theorem res_id (P : Sheaf J Ab₁) {w : C} (s : P.obj.obj (op w)) : res P (𝟙 w) s = s :=
  ConcreteCategory.congr_hom (P.obj.map_id (op w)) s

theorem res_app {P Q : Sheaf J Ab₁} (φ : P ⟶ Q) {z w : C} (f : z ⟶ w) (s : P.obj.obj (op w)) :
    res Q f (φ.hom.app (op w) s) = φ.hom.app (op z) (res P f s) :=
  (ConcreteCategory.congr_hom (φ.hom.naturality f.op) s).symm

theorem res_valueAt {P : Sheaf J Ab₁} (q : (constantSheaf J Ab₁).obj ℤ₁ ⟶ P) {z w : C}
    (f : z ⟶ w) : res P f (valueAt q w) = valueAt q z :=
  valueAt_map q f

private theorem setSheaf (P : Sheaf J Ab₁) : Presieve.IsSheaf J (P.obj ⋙ forget Ab₁) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp (GrothendieckTopology.HasSheafCompose.isSheaf _ P.property)

/-- Sections which agree on a covering are equal. -/
theorem res_separated (P : Sheaf J Ab₁) {z : C} {S : Sieve z} (hS : S ∈ J z)
    {x y : P.obj.obj (op z)}
    (h : ∀ ⦃w : C⦄ (f : w ⟶ z), S f → res P f x = res P f y) : x = y :=
  ((setSheaf P).isSeparated S hS).ext h

/-- An object covers a terminal object if it receives a morphism from each member of some
covering. -/
@[expose] def CoversTerminal (J : GrothendieckTopology C) (t W : C) : Prop :=
  ∃ S ∈ J t, ∀ ⦃z : C⦄ (f : z ⟶ t), S f → Nonempty (z ⟶ W)

/-- Sections over a covering object with equal restrictions along all pairs of morphisms
descend. -/
theorem res_descend (P : Sheaf J Ab₁) {t W : C} (ht : IsTerminal t) (hW : CoversTerminal J t W)
    (s : P.obj.obj (op W)) (h : ∀ ⦃z : C⦄ (f g : z ⟶ W), res P f s = res P g s) :
    ∃ x : P.obj.obj (op t), res P (ht.from W) x = s := by
  obtain ⟨S, hS, hn⟩ := hW
  let k {z : C} (f : z ⟶ t) (hf : S f) : z ⟶ W := (hn f hf).some
  let x : Presieve.FamilyOfElements (P.obj ⋙ forget Ab₁) S.arrows := fun z f hf ↦ res P (k f hf) s
  have hx : x.Compatible := by
    intro y₁ y₂ z g₁ g₂ f₁ f₂ h₁ h₂ _
    exact (res_res P g₁ _ s).trans ((h _ _).trans (res_res P g₂ _ s).symm)
  obtain ⟨y, hy, _⟩ := setSheaf P S hS x hx
  refine ⟨y, res_separated P (J.pullback_stable (ht.from W) hS) fun w f hf ↦ ?_⟩
  exact (res_res P _ _ _).trans ((hy _ hf).trans (h _ _))

/-- Sections over a terminal object are determined on a covering object. -/
theorem res_terminal_injective (P : Sheaf J Ab₁) {t W : C} (ht : IsTerminal t)
    (hW : CoversTerminal J t W) : Function.Injective (res P (ht.from W)) := by
  obtain ⟨S, hS, hn⟩ := hW
  intro x y h
  refine res_separated P hS fun w f hf ↦ ?_
  obtain ⟨k⟩ := hn f hf
  rw [ht.hom_ext f (k ≫ ht.from W), ← res_res, ← res_res, h]

theorem app_congr {P Q : Sheaf J Ab₁} {φ ψ : P ⟶ Q} (h : φ = ψ) (z : C)
    (s : P.obj.obj (op z)) : φ.hom.app (op z) s = ψ.hom.app (op z) s := by
  rw [h]

theorem sections_injective {P Q R : Sheaf J Ab₁} {f : P ⟶ Q} {g : Q ⟶ R} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact)
    (z : C) : Function.Injective (f.hom.app (op z)) :=
  (shortExact_sections_left_exact _ hS (op z)).1

theorem sections_kernel {P Q R : Sheaf J Ab₁} {f : P ⟶ Q} {g : Q ⟶ R} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact)
    {z : C} (s : Q.obj.obj (op z)) (h : g.hom.app (op z) s = 0) :
    ∃ a, f.hom.app (op z) a = s :=
  (shortExact_sections_left_exact _ hS (op z)).2 s h

theorem sections_zero {P Q R : Sheaf J Ab₁} {f : P ⟶ Q} {g : Q ⟶ R} {w : f ≫ g = 0}
    {z : C} (a : P.obj.obj (op z)) :
    g.hom.app (op z) (f.hom.app (op z) a) = 0 :=
  shortComplex_sections_zero (ShortComplex.mk f g w) (op z) a

end Sections

variable {C E : Type 1} [Category.{0} C] [Category.{0} E] {J : GrothendieckTopology C}
  {L : GrothendieckTopology E} (i : C ⥤ E)

/-- A model of an object of the larger site: morphisms from the smaller site to the object lift
locally to the model, and the lifts are unique. -/
structure Model (J : GrothendieckTopology C) (Z : E) where
  obj : C
  map : i.obj obj ⟶ Z
  lift {z : C} (f : i.obj z ⟶ Z) : ∃ S ∈ J z, ∀ ⦃w : C⦄ (g : w ⟶ z), S g →
    ∃ h : w ⟶ obj, i.map h ≫ map = i.map g ≫ f
  ext {z : C} {g g' : z ⟶ obj} (h : i.map g ≫ map = i.map g' ≫ map) : g = g'

variable {i} [i.IsContinuous J L] [i.IsCocontinuous J L]

/-- The model of a covering object covers. -/
theorem Model.covers {W : E} (M : Model i J W) {t : E} {b : C} (ht : IsTerminal t)
    (hW : CoversTerminal L t W) : CoversTerminal J b M.obj := by
  obtain ⟨S, hS, hn⟩ := hW
  let T := (S.pullback (ht.from (i.obj b))).functorPullback i
  have hT : T ∈ J b := i.cover_lift J L (L.pullback_stable _ hS)
  let R : Sieve b := { arrows := fun z _ ↦ Nonempty (z ⟶ M.obj)
                       downward_closed := fun ⟨k⟩ g ↦ ⟨g ≫ k⟩ }
  refine ⟨R, J.transitive hT R fun z f hf ↦ ?_, fun _ _ h ↦ h⟩
  obtain ⟨k⟩ := hn _ hf
  obtain ⟨U, hU, hl⟩ := M.lift k
  exact J.superset_covering (fun w g hg ↦ ⟨(hl g hg).choose⟩) hU

section Kernel
variable {A : Ab₁}

local notation "F" => Functor.obj (constantSheaf L Ab₁) A
local notation "G" => Functor.obj (constantSheaf J Ab₁) A

/-- Restriction to the model on the sections of the constant sheaf. -/
@[expose] def Model.sections {Z : E} (M : Model i J Z) (L : GrothendieckTopology E) (A : Ab₁) :
    ((constantSheaf L Ab₁).obj A).obj.obj (op Z) →+
      ((constantSheaf L Ab₁).obj A).obj.obj (op (i.obj M.obj)) :=
  res ((constantSheaf L Ab₁).obj A) M.map

/-- The restriction of an exact sequence starting with a constant sheaf. -/
theorem restricted_exact {P Q : Sheaf L Ab₁} {f : F ⟶ P} {g : P ⟶ Q} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) :
    ∃ w, (ShortComplex.mk ((constantRestrict J L i).hom.app A ≫ (siteRestrict J L i).map f)
      ((siteRestrict J L i).map g) w).ShortExact := by
  have hw : ((constantRestrict J L i).hom.app A ≫ (siteRestrict J L i).map f) ≫
      (siteRestrict J L i).map g = 0 := by
    rw [Category.assoc, ← Functor.map_comp, w, Functor.map_zero, comp_zero]
  let e : (ShortComplex.mk f g w).map (siteRestrict J L i) ≅ ShortComplex.mk _ _ hw :=
    ShortComplex.isoMk ((constantRestrict J L i).app A).symm (Iso.refl _) (Iso.refl _)
      (by
        change (constantRestrict J L i).inv.app A ≫ (constantRestrict J L i).hom.app A ≫
          (siteRestrict J L i).map f = (siteRestrict J L i).map f ≫ 𝟙 _
        rw [Iso.inv_hom_id_app_assoc, Category.comp_id])
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact ⟨hw, ShortComplex.shortExact_of_iso e (hS.map_of_exact (siteRestrict J L i))⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction in degree one is injective on the classes
killed by a covering object whose product has a model with the same sections. -/
theorem restrictH_one_injective {t : E} {b : C} (ht : IsTerminal t) (hb : IsTerminal b) {W W₂ : E}
    (hW : CoversTerminal L t W) (p₁ p₂ : W₂ ⟶ W)
    (hp : ∀ ⦃z : E⦄ (w₁ w₂ : z ⟶ W), ∃ h : z ⟶ W₂, h ≫ p₁ = w₁ ∧ h ≫ p₂ = w₂)
    (M : Model i J W) (M₂ : Model i J W₂) (hM : Function.Surjective (M.sections L A))
    (hM₂ : Function.Injective (M₂.sections L A)) {P Q : Sheaf L Ab₁} {f : F ⟶ P} {g : P ⟶ Q}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact)
    (q : (constantSheaf L Ab₁).obj ℤ₁ ⟶ Q) (s : P.obj.obj (op W))
    (hs : g.hom.app (op W) s = valueAt q W)
    (h : restrictH.{2} J L i 1 A (boundary hS q) = 0) : boundary hS q = 0 := by
  obtain ⟨w', hT⟩ := restricted_exact (J := J) (i := i) (A := A) hS
  have h₀ := restrictH_boundary J L i hS hT (𝟙 _) (𝟙 _)
    (by
      rw [Iso.inv_hom_id_app_assoc, Category.comp_id])
    ((Category.comp_id _).trans (Category.id_comp _).symm) q
  have h₁ := h₀.symm.trans h
  rw [Category.comp_id] at h₁
  obtain ⟨s', hs'⟩ := (boundary_eq_zero hT hb _).mp h₁
  change P.obj.obj (op (i.obj b)) at s'
  replace hs' : g.hom.app (op (i.obj b)) s' = valueAt q (i.obj b) :=
    hs'.trans (valueAt_restrict J L i q b)
  let v := i.map (hb.from M.obj)
  obtain ⟨a', ha'⟩ := sections_kernel hS (res P M.map s - res P v s') (by
    rw [map_sub, ← res_app, ← res_app, hs, hs', res_valueAt, res_valueAt, sub_self])
  obtain ⟨a, ha⟩ := hM a'
  let r := s - f.hom.app (op W) a
  have hr : res P M.map r = res P v s' := by
    rw [map_sub, res_app]
    change _ - f.hom.app _ (M.sections L A a) = _
    rw [ha, ha', sub_sub_cancel]
  have hg : g.hom.app (op W) r = valueAt q W := by
    rw [map_sub, sections_zero (w := w), sub_zero, hs]
  have key : res P p₁ r = res P p₂ r := by
    obtain ⟨d, hd⟩ := sections_kernel hS (res P p₁ r - res P p₂ r) (by
      rw [map_sub, ← res_app, ← res_app, hg, res_valueAt, res_valueAt, sub_self])
    have h₂ : d = 0 := by
      apply hM₂
      refine Eq.trans ?_ (map_zero _).symm
      apply sections_injective hS
      refine Eq.trans ?_ (map_zero _).symm
      obtain ⟨S₁, h₁, l₁⟩ := M.lift (M₂.map ≫ p₁)
      obtain ⟨S₂, h₂, l₂⟩ := M.lift (M₂.map ≫ p₂)
      refine res_separated ((siteRestrict J L i).obj P) (J.intersection_covering h₁ h₂)
        fun z k hk ↦ ?_
      obtain ⟨k₁, e₁⟩ := l₁ k hk.1
      obtain ⟨k₂, e₂⟩ := l₂ k hk.2
      change res P (i.map k) (f.hom.app _ (res F M₂.map d)) = res P (i.map k) 0
      have hk' (m : z ⟶ M.obj) (p : W₂ ⟶ W) (e : i.map m ≫ M.map = i.map k ≫ M₂.map ≫ p) :
          res P (i.map k) (res P M₂.map (res P p r)) =
            res P (i.map (hb.from z)) s' := by
        rw [res_res, res_res, Category.assoc, ← e, ← res_res, hr, res_res, ← i.map_comp,
          hb.hom_ext (m ≫ hb.from M.obj) (hb.from z)]
      rw [← res_app, hd, map_sub, map_sub, hk' k₁ p₁ e₁, hk' k₂ p₂ e₂, sub_self, map_zero]
    rw [h₂, map_zero] at hd
    exact sub_eq_zero.mp hd.symm
  obtain ⟨x, hx⟩ := res_descend P ht hW r fun z u v ↦ by
    obtain ⟨k, rfl, rfl⟩ := hp u v
    rw [← res_res, ← res_res, key]
  refine (boundary_eq_zero hS ht q).mpr ⟨x, ?_⟩
  apply res_terminal_injective Q ht hW
  rw [res_app, hx, hg, res_valueAt]

/-- The same statement for a class of the first cohomology. -/
theorem restrictH_one_eq_zero {t : E} {b : C} (ht : IsTerminal t) (hb : IsTerminal b) {W W₂ : E}
    (hW : CoversTerminal L t W) (p₁ p₂ : W₂ ⟶ W)
    (hp : ∀ ⦃z : E⦄ (w₁ w₂ : z ⟶ W), ∃ h : z ⟶ W₂, h ≫ p₁ = w₁ ∧ h ≫ p₂ = w₂)
    (M : Model i J W) (M₂ : Model i J W₂) (hM : Function.Surjective (M.sections L A))
    (hM₂ : Function.Injective (M₂.sections L A)) (y : Sheaf.H.{2} F 1) (hy : KilledAt y W)
    (h : restrictH.{2} J L i 1 A y = 0) : y = 0 := by
  obtain ⟨q, rfl, s, hs⟩ := (killedAt_def _ _).mp hy
  exact restrictH_one_injective ht hb hW p₁ p₂ hp M M₂ hM hM₂ (embedding_exact F) q s hs h

private theorem extend_maps {P Q : Sheaf L Ab₁} {f : F ⟶ P} {g : P ⟶ Q} {w : f ≫ g = 0}
    {P' Q' : Sheaf J Ab₁} {f' : G ⟶ P'} {g' : P' ⟶ Q'} (w' : f' ≫ g' = 0)
    (hS : (ShortComplex.mk f g w).ShortExact) (hP : Injective P') :
    ∃ (φ : (siteRestrict J L i).obj P ⟶ P') (ψ : (siteRestrict J L i).obj Q ⟶ Q'),
      (siteRestrict J L i).map f ≫ φ = (constantRestrict J L i).inv.app A ≫ f' ∧
      (siteRestrict J L i).map g ≫ ψ = φ ≫ g' := by
  have hR := hS.map_of_exact (siteRestrict J L i)
  have h₁ : Mono ((siteRestrict J L i).map f) := hR.mono_f
  have h₂ : Epi ((siteRestrict J L i).map g) := hR.epi_g
  let φ := Injective.factorThru ((constantRestrict J L i).inv.app A ≫ f')
    ((siteRestrict J L i).map f)
  have hφ : (siteRestrict J L i).map f ≫ φ = (constantRestrict J L i).inv.app A ≫ f' :=
    Injective.comp_factorThru _ _
  have h₀ : (siteRestrict J L i).map f ≫ φ ≫ g' = 0 := by
    rw [← Category.assoc, hφ, Category.assoc, w', comp_zero]
  have := hR.epi_g
  exact ⟨φ, hR.exact.desc _ h₀, hφ, hR.exact.g_desc _ h₀⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A class of the smaller site killed by the model of a
covering object is the restriction of a class killed by the object, if the double and triple
products have models with the same sections. -/
theorem restrictH_one_surjective {t : E} {b : C} (ht : IsTerminal t) (hb : IsTerminal b)
    {W W₂ W₃ : E} (hW : CoversTerminal L t W) (p₁ p₂ : W₂ ⟶ W)
    (hp : ∀ ⦃z : E⦄ (w₁ w₂ : z ⟶ W), ∃ h : z ⟶ W₂, h ≫ p₁ = w₁ ∧ h ≫ p₂ = w₂)
    (hp' : ∀ ⦃z : E⦄ (h h' : z ⟶ W₂), h ≫ p₁ = h' ≫ p₁ → h ≫ p₂ = h' ≫ p₂ → h = h')
    (p₁₂ p₂₃ p₁₃ : W₃ ⟶ W₂) (e₁ : p₁₂ ≫ p₁ = p₁₃ ≫ p₁) (e₂ : p₁₂ ≫ p₂ = p₂₃ ≫ p₁)
    (e₃ : p₂₃ ≫ p₂ = p₁₃ ≫ p₂)
    (hq : ∀ ⦃z : E⦄ (w₁ w₂ w₃ : z ⟶ W), ∃ h : z ⟶ W₃,
      h ≫ p₁₂ ≫ p₁ = w₁ ∧ h ≫ p₁₂ ≫ p₂ = w₂ ∧ h ≫ p₂₃ ≫ p₂ = w₃)
    (M : Model i J W) (M₂ : Model i J W₂) (M₃ : Model i J W₃)
    (r₁ r₂ : M₂.obj ⟶ M.obj) (hr₁ : i.map r₁ ≫ M.map = M₂.map ≫ p₁)
    (hr₂ : i.map r₂ ≫ M.map = M₂.map ≫ p₂)
    (hM₂ : Function.Surjective (M₂.sections L A)) (hM₃ : Function.Injective (M₃.sections L A))
    {P Q : Sheaf L Ab₁} {f : F ⟶ P} {g : P ⟶ Q} {w : f ≫ g = 0} {P' Q' : Sheaf J Ab₁}
    {f' : G ⟶ P'} {g' : P' ⟶ Q'} {w' : f' ≫ g' = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (hP : Injective P)
    (hT : (ShortComplex.mk f' g' w').ShortExact) (hP' : Injective P')
    (q' : (constantSheaf J Ab₁).obj ℤ₁ ⟶ Q') (s' : P'.obj.obj (op M.obj))
    (hs' : g'.hom.app (op M.obj) s' = valueAt q' M.obj) :
    ∃ (q : (constantSheaf L Ab₁).obj ℤ₁ ⟶ Q) (s : P.obj.obj (op W)),
      g.hom.app (op W) s = valueAt q W ∧
        restrictH.{2} J L i 1 A (boundary hS q) = boundary hT q' := by
  obtain ⟨φ, ψ, hφ, hψ⟩ := extend_maps (J := J) (i := i) w' hS hP'
  let κ := (constantRestrict J L i).inv.app A
  have hφ' {z : C} (a : (F).obj.obj (op (i.obj z))) :
      φ.hom.app (op z) (f.hom.app (op (i.obj z)) a) = f'.hom.app (op z) (κ.hom.app (op z) a) :=
    app_congr hφ z a
  have hψ' {z : C} (a : P.obj.obj (op (i.obj z))) :
      ψ.hom.app (op z) (g.hom.app (op (i.obj z)) a) = g'.hom.app (op z) (φ.hom.app (op z) a) :=
    app_congr hψ z a
  obtain ⟨a, ha⟩ := sections_kernel hT (res P' r₁ s' - res P' r₂ s') (by
    rw [map_sub, ← res_app, ← res_app, hs', res_valueAt, res_valueAt, sub_self])
  let a' : (F).obj.obj (op (i.obj M₂.obj)) :=
    ((constantRestrict J L i).hom.app A).hom.app (op M₂.obj) a
  have ha' : κ.hom.app (op M₂.obj) a' = a :=
    app_congr ((constantRestrict J L i).hom_inv_id_app A) M₂.obj a
  obtain ⟨c, hc⟩ := hM₂ a'
  change res F M₂.map c = a' at hc
  have hinj {z : C} {u u' : (F).obj.obj (op (i.obj z))}
      (h : f'.hom.app (op z) (κ.hom.app (op z) u) = f'.hom.app (op z) (κ.hom.app (op z) u')) :
      u = u' := by
    have h₁ := sections_injective hT z h
    have h₂ (u) : ((constantRestrict J L i).hom.app A).hom.app (op z) (κ.hom.app (op z) u) = u :=
      app_congr ((constantRestrict J L i).inv_hom_id_app A) z u
    exact (h₂ u).symm.trans ((congrArg _ h₁).trans (h₂ u'))
  -- The restriction of `c` along a morphism to the model of the product.
  have hval {z : C} (h : z ⟶ M₂.obj) : f'.hom.app (op z) (κ.hom.app (op z)
      (res F (i.map h) a')) = res P' (h ≫ r₁) s' - res P' (h ≫ r₂) s' := by
    have h₁ : κ.hom.app (op z) (res F (i.map h) a') = res G h a :=
      (res_app κ h a').symm.trans (congrArg _ ha')
    rw [h₁, ← res_app, ha, map_sub, res_res, res_res]
  have hc₃ : res F p₁₂ c + res F p₂₃ c = res F p₁₃ c := by
    apply hM₃
    obtain ⟨S₁, h₁, l₁⟩ := M₂.lift (M₃.map ≫ p₁₂)
    obtain ⟨S₂, h₂, l₂⟩ := M₂.lift (M₃.map ≫ p₂₃)
    obtain ⟨S₃, h₃, l₃⟩ := M₂.lift (M₃.map ≫ p₁₃)
    refine res_separated ((siteRestrict J L i).obj F)
      (J.intersection_covering h₁ (J.intersection_covering h₂ h₃)) fun z j hj ↦ ?_
    obtain ⟨k₁, m₁⟩ := l₁ j hj.1
    obtain ⟨k₂, m₂⟩ := l₂ j hj.2.1
    obtain ⟨k₃, m₃⟩ := l₃ j hj.2.2
    change res F (i.map j) (res F M₃.map (res F p₁₂ c + res F p₂₃ c)) =
      res F (i.map j) (res F M₃.map (res F p₁₃ c))
    have hk (k : z ⟶ M₂.obj) (p : W₃ ⟶ W₂) (e : i.map k ≫ M₂.map = i.map j ≫ M₃.map ≫ p) :
        res F (i.map j) (res F M₃.map (res F p c)) = res F (i.map k) a' := by
      rw [res_res, res_res, Category.assoc, ← e, ← res_res, hc]
    have hr (k k' : z ⟶ M₂.obj) (p p' : W₃ ⟶ W₂) (u u' : M₂.obj ⟶ M.obj) (v v' : W₂ ⟶ W)
        (e : i.map k ≫ M₂.map = i.map j ≫ M₃.map ≫ p)
        (e' : i.map k' ≫ M₂.map = i.map j ≫ M₃.map ≫ p')
        (hu : i.map u ≫ M.map = M₂.map ≫ v) (hu' : i.map u' ≫ M.map = M₂.map ≫ v')
        (hh : p ≫ v = p' ≫ v') : k ≫ u = k' ≫ u' := by
      apply M.ext
      rw [i.map_comp, i.map_comp, Category.assoc, Category.assoc, hu, hu', ← Category.assoc,
        ← Category.assoc, e, e']
      simp only [Category.assoc, hh]
    rw [map_add, map_add, hk k₁ _ m₁, hk k₂ _ m₂, hk k₃ _ m₃]
    apply hinj
    refine (congrArg (f'.hom.app (op z)) (map_add (κ.hom.app (op z)).hom _ _)).trans ?_
    refine (map_add (f'.hom.app (op z)).hom _ _).trans ?_
    refine (congrArg₂ (· + ·) (hval k₁) (hval k₂)).trans (Eq.trans ?_ (hval k₃).symm)
    rw [hr k₁ k₃ _ _ r₁ r₁ _ _ m₁ m₃ hr₁ hr₁ e₁, hr k₁ k₂ _ _ r₂ r₁ _ _ m₁ m₂ hr₂ hr₁ e₂,
      hr k₂ k₃ _ _ r₂ r₂ _ _ m₂ m₃ hr₂ hr₂ e₃, sub_add_sub_cancel]
  choose m hm₁ hm₂ using hp
  have hm {z z' : E} (f : z' ⟶ z) (w₁ w₂ : z ⟶ W) : f ≫ m w₁ w₂ = m (f ≫ w₁) (f ≫ w₂) :=
    hp' _ _ (by rw [Category.assoc, hm₁, hm₁]) (by rw [Category.assoc, hm₂, hm₂])
  obtain ⟨s, hs⟩ := cocycle_coboundary (W := W) (I := P.obj)
    (fun {z} w₁ w₂ ↦ f.hom.app (op z) (res F (m w₁ w₂) c))
    (fun {z} w₁ w₂ w₃ ↦ by
      obtain ⟨h, h₁, h₂, h₃⟩ := hq w₁ w₂ w₃
      have n₁ : m w₁ w₂ = h ≫ p₁₂ :=
        hp' _ _ (by rw [hm₁, Category.assoc, h₁]) (by rw [hm₂, Category.assoc, h₂])
      have n₂ : m w₂ w₃ = h ≫ p₂₃ :=
        hp' _ _ (by rw [hm₁, Category.assoc, ← e₂, h₂]) (by rw [hm₂, Category.assoc, h₃])
      have n₃ : m w₁ w₃ = h ≫ p₁₃ :=
        hp' _ _ (by rw [hm₁, Category.assoc, ← e₁, h₁]) (by rw [hm₂, Category.assoc, ← e₃, h₃])
      rw [← map_add, n₁, n₂, n₃, ← res_res, ← res_res, ← res_res, ← map_add, hc₃])
    (fun {z z'} j w₁ w₂ ↦ by
      refine (res_app f j _).trans ?_
      rw [res_res, hm])
    (presheaf_injective _ hP)
  replace hs {z : E} (w₁ w₂ : z ⟶ W) :
      res P w₁ s - res P w₂ s = f.hom.app (op z) (res F (m w₁ w₂) c) := hs w₁ w₂
  obtain ⟨x, hx⟩ := res_descend Q ht hW (g.hom.app (op W) s) fun z u v ↦ by
    rw [res_app, res_app, ← sub_eq_zero, ← map_sub, hs, sections_zero (w := w)]
  obtain ⟨q, hq⟩ := (valueAt_bijective ht Q).2 x
  change valueAt q t = x at hq
  have hqW : g.hom.app (op W) s = valueAt q W := by rw [← hx, ← hq, res_valueAt]
  refine ⟨q, s, hqW, ?_⟩
  refine (restrictH_boundary J L i hS hT φ ψ hφ hψ q).trans ?_
  refine sub_eq_zero.mp ((boundary_sub hT _ q').symm.trans ?_)
  have hV : CoversTerminal J b M.obj := M.covers ht hW
  let r := φ.hom.app (op M.obj) (res P M.map s) - s'
  obtain ⟨y, hy⟩ := res_descend P' hb hV r fun z u v ↦ by
    obtain ⟨S₁, h₁, l₁⟩ := M₂.lift (m (i.map u ≫ M.map) (i.map v ≫ M.map))
    refine res_separated P' h₁ fun z' k hk ↦ ?_
    obtain ⟨h, e⟩ := l₁ k hk
    have n₁ : h ≫ r₁ = k ≫ u := M.ext (by
      rw [i.map_comp, i.map_comp, Category.assoc, Category.assoc, hr₁, ← Category.assoc, e,
        Category.assoc, hm₁])
    have n₂ : h ≫ r₂ = k ≫ v := M.ext (by
      rw [i.map_comp, i.map_comp, Category.assoc, Category.assoc, hr₂, ← Category.assoc, e,
        Category.assoc, hm₂])
    rw [res_res, res_res, ← n₁, ← n₂, ← sub_eq_zero]
    have h₂ (u : z' ⟶ M.obj) : res P' u r =
        φ.hom.app (op z') (res P (i.map u ≫ M.map) s) - res P' u s' := by
      refine (map_sub (res P' u) _ _).trans (congrArg (· - res P' u s') ?_)
      exact (res_app φ u _).trans (congrArg (φ.hom.app (op z')) (res_res P (i.map u) M.map s))
    have h₃ : m (i.map (h ≫ r₁) ≫ M.map) (i.map (h ≫ r₂) ≫ M.map) = i.map h ≫ M₂.map :=
      hp' _ _ (by rw [hm₁, i.map_comp, Category.assoc, hr₁, Category.assoc])
        (by rw [hm₂, i.map_comp, Category.assoc, hr₂, Category.assoc])
    have h₄ : φ.hom.app (op z') (res P (i.map (h ≫ r₁) ≫ M.map) s) -
        φ.hom.app (op z') (res P (i.map (h ≫ r₂) ≫ M.map) s) =
          res P' (h ≫ r₁) s' - res P' (h ≫ r₂) s' := by
      refine (map_sub (φ.hom.app (op z')).hom _ _).symm.trans ?_
      refine (congrArg (φ.hom.app (op z')) (hs _ _)).trans ?_
      rw [h₃, ← res_res, hc]
      exact (hφ' _).trans (hval h)
    rw [h₂, h₂, sub_sub_sub_comm, h₄, sub_self]
  refine (boundary_eq_zero hT hb _).mpr ⟨y, ?_⟩
  apply res_terminal_injective Q' hb hV
  rw [res_app, hy, res_valueAt, map_sub, hs', valueAt_sub]
  congr 1
  rw [valueAt_comp, valueAt_restrict, ← hψ', ← res_app, hqW, res_valueAt]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The same statement for a class of the first
cohomology: a class killed by the model of `W` is the restriction of a class killed by `W`. -/
theorem restrictH_one_exists {t : E} {b : C} (ht : IsTerminal t) (hb : IsTerminal b)
    {W W₂ W₃ : E} (hW : CoversTerminal L t W) (p₁ p₂ : W₂ ⟶ W)
    (hp : ∀ ⦃z : E⦄ (w₁ w₂ : z ⟶ W), ∃ h : z ⟶ W₂, h ≫ p₁ = w₁ ∧ h ≫ p₂ = w₂)
    (hp' : ∀ ⦃z : E⦄ (h h' : z ⟶ W₂), h ≫ p₁ = h' ≫ p₁ → h ≫ p₂ = h' ≫ p₂ → h = h')
    (p₁₂ p₂₃ p₁₃ : W₃ ⟶ W₂) (e₁ : p₁₂ ≫ p₁ = p₁₃ ≫ p₁) (e₂ : p₁₂ ≫ p₂ = p₂₃ ≫ p₁)
    (e₃ : p₂₃ ≫ p₂ = p₁₃ ≫ p₂)
    (hq : ∀ ⦃z : E⦄ (w₁ w₂ w₃ : z ⟶ W), ∃ h : z ⟶ W₃,
      h ≫ p₁₂ ≫ p₁ = w₁ ∧ h ≫ p₁₂ ≫ p₂ = w₂ ∧ h ≫ p₂₃ ≫ p₂ = w₃)
    (M : Model i J W) (M₂ : Model i J W₂) (M₃ : Model i J W₃)
    (r₁ r₂ : M₂.obj ⟶ M.obj) (hr₁ : i.map r₁ ≫ M.map = M₂.map ≫ p₁)
    (hr₂ : i.map r₂ ≫ M.map = M₂.map ≫ p₂)
    (hM₂ : Function.Surjective (M₂.sections L A)) (hM₃ : Function.Injective (M₃.sections L A))
    (x : Sheaf.H.{2} G 1) (hx : KilledAt x M.obj) :
    ∃ y : Sheaf.H.{2} F 1, KilledAt y W ∧ restrictH.{2} J L i 1 A y = x := by
  obtain ⟨q', rfl, s', hs'⟩ := (killedAt_def _ _).mp hx
  obtain ⟨q, s, hs, h⟩ := restrictH_one_surjective ht hb hW p₁ p₂ hp hp' p₁₂ p₂₃ p₁₃ e₁ e₂ e₃ hq
    M M₂ M₃ r₁ r₂ hr₁ hr₂ hM₂ hM₃ (embedding_exact F) (embedding_injective F) (embedding_exact G)
    (embedding_injective G) q' s' hs'
  exact ⟨boundary (embedding_exact F) q, (killedAt_def _ _).mpr ⟨q, rfl, s, hs⟩, h⟩

/-- A class of the larger site which is killed by an object coming from the smaller site has a
restriction killed by this object. -/
theorem KilledAt.restrict {y : Sheaf.H.{2} F 1} {z : C} (h : KilledAt y (i.obj z)) :
    KilledAt (restrictH.{2} J L i 1 A y) z := by
  obtain ⟨q, rfl, s, hs⟩ := (killedAt_def _ _).mp h
  obtain ⟨φ, ψ, hφ, hψ⟩ := extend_maps (J := J) (i := i) (embedding G).zero (embedding_exact F)
    (embedding_injective G)
  refine (killedAt_def _ _).mpr ⟨restrictValue J L i q ≫ ψ,
    (restrictH_boundary J L i (embedding_exact F) (embedding_exact G) φ ψ hφ hψ q).symm,
    φ.hom.app (op z) s, ?_⟩
  refine (app_congr hψ z s).symm.trans ?_
  refine (congrArg (ψ.hom.app (op z)) (hs.trans (valueAt_restrict J L i q z).symm)).trans ?_
  exact (valueAt_comp (restrictValue J L i q) ψ z).symm

end Kernel

end Masullo.Complete.BettiLattices.FormalGluing
