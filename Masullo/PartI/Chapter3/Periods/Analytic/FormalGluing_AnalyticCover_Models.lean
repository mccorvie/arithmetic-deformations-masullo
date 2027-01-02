module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Levels
import Mathlib.Algebra.Category.Ring.Epi
import Mathlib.RingTheory.OrzechProperty

/-!
# Fibre products of the étale spaces of finite étale algebras

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. Let `D` be a strongly noetherian
affinoid. Let `S` be a finite étale algebra over the ring of `D`, and let `M` be its étale space.

* `functions_isIso`: the morphism from the spectrum of the functions on `M` to the spectrum of `S`
  is an isomorphism.
* `exists_lift`: a morphism from the spectrum of the functions on an affinoid to the spectrum of `S`
  comes from a morphism to `M`.
* `spaceCoord`, `algebraArrow_coord`: the ring of functions on `M` is `S`, naturally in `S`.
* `algebraArrow`: the morphism of étale spaces given by a map of finite étale algebras.
* `arrow_isPullback`: a fibre product of spectra of finite étale algebras gives a fibre product of
  their étale spaces.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale (globalFunctions AffinoidFiniteEtale
  affinoidFiniteEtale_of_chart)
open Masullo.Complete.BettiLattices.ProperBeta KummerCircle
open AlgebraicGeometry (Scheme Spec Etale)
open scoped TensorProduct

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

section Algebra
variable {R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
  [Module.Finite R S'] [Algebra.Etale R S] [Algebra.Etale R S']

/-- A map of finite étale algebras which can be cancelled on the right in finite étale algebras is
surjective. -/
private theorem surjective_of_cancel (σ : S →ₐ[R] S')
    (h : ∀ (T : Type) [CommRing T] [Algebra R T] [Module.Finite R T] [Algebra.Etale R T]
      (a b : S' →ₐ[R] T), a.comp σ = b.comp σ → a = b) : Function.Surjective σ := by
  let := σ.toRingHom.toAlgebra
  have : IsScalarTower R S S' := .of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  have : Algebra.Etale S S' := .of_restrictScalars R S S'
  have hf : Module.Finite S S' := .of_restrictScalars_finite R S S'
  have : Module.Finite R (S' ⊗[S] S') := .trans S' _
  have : Algebra.Etale R (S' ⊗[S] S') := .comp R S' _
  have e := h (S' ⊗[S] S')
    ((Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').restrictScalars R)
    ((Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').restrictScalars R)
    (AlgHom.ext fun x ↦
      ((Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').commutes x).trans
        ((Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').commutes x).symm)
  have he : Algebra.IsEpi S S' := (Algebra.isEpi_iff_forall_one_tmul_eq S S').mpr fun x ↦
    (DFunLike.congr_fun e x).symm
  exact Algebra.isEpi_iff_surjective_algebraMap_of_finite.mp he

end Algebra

section Functions
variable {D : Test} {S : Type} [CommRing S] [Algebra D.R S] [Algebra.Etale D.R S]
  (M : FiniteModel D S)

/-- The morphism from the spectrum of the functions on the étale space to the spectrum of `S`. -/
private def under : Spec (globalFunctions.obj (op M.W.space)) ⟶ Spec (CommRingCat.of S) :=
  M.functions.left

/-- The map on spectra of functions given by a morphism of étale spaces. -/
private theorem function_map {V W : AnalyticEtale D.space} (f : V ⟶ W) :
    ((functionSpace D).map f).left =
      Spec.map (globalFunctions.map ((AnalyticEtale.toAdic D.space).map f).op) := rfl

private theorem exists_comparison : ∃ θ : S →+* M.W.R,
    evalAt (𝟙 M.W.space) ≫ under M = sp θ := by
  obtain ⟨r, hr⟩ := AlgebraicGeometry.Spec.map_surjective (evalAt (𝟙 M.W.space) ≫ under M)
  exact ⟨r.hom, hr.symm⟩

/-- The map of rings underlying the morphism from the spectrum of the functions. -/
private def comparison : S →+* M.W.R := (exists_comparison M).choose

private theorem comparison_spec : evalAt (𝟙 M.W.space) ≫ under M = sp (comparison M) :=
  (exists_comparison M).choose_spec

private theorem eval_comparison {B : Test} (g : B.space ⟶ M.W.space) :
    evalAt g ≫ under M = sp (ρ(g).comp (comparison M)) := by
  rw [sp_comp, ← comparison_spec, ← Category.assoc, pull_evalAt, Category.comp_id]

private theorem eval_base {B : Test} (c : B.space ⟶ D.space) :
    evalAt (𝟙 B.space) ≫ Spec.map ((testFunctions D).inv ≫ globalFunctions.map c.op) =
      sp ρ(c) := by
  rw [AlgebraicGeometry.Spec.map_comp, ← Category.assoc, evalAt_map, Category.id_comp]
  exact evalAt_functions c

private theorem under_base : under M ≫ sp (algebraMap D.R S) =
    Spec.map ((testFunctions D).inv ≫ globalFunctions.map M.π.op) := Over.w M.functions

private theorem comparison_algebraMap : (comparison M).comp (algebraMap D.R S) = ρ(M.π) := by
  apply sp_inj
  rw [sp_comp, ← comparison_spec, Category.assoc, under_base]
  exact eval_base M.π

/-- The comparison map, as an endomorphism of the algebra. -/
private def twist : S →ₐ[D.R] S where
  toRingHom := M.iso.symm.toRingHom.comp (comparison M)
  commutes' x := M.iso.symm_apply_eq.mpr
    ((DFunLike.congr_fun (comparison_algebraMap M) x).trans
      (DFunLike.congr_fun M.comm x).symm)

private theorem iso_twist (x : S) : M.iso (twist M x) = comparison M x :=
  M.iso.apply_symm_apply _

/-- The morphism of étale spaces given by a morphism of affinoids. -/
private def affinoidMap {S' : Type} [CommRing S'] [Algebra D.R S'] [Algebra.Etale D.R S']
    (M' : FiniteModel D S') (g : M'.W.space ⟶ M.W.space) (h : g ≫ M.π = M'.π) :
    M'.etaleSpace ⟶ M.etaleSpace := AnalyticEtale.homMk g h

/-- Morphisms to the spectrum of `S` are determined by the maps of rings. -/
private theorem function_ext {B : Test} {T : Over (Spec (CommRingCat.of D.R))}
    (c : B.space ⟶ D.space) (hc : IsEtaleLocalDescription c)
    {u v : (functionSpace D).obj (AnalyticEtale.mk c hc) ⟶ T}
    (h : evalAt (𝟙 B.space) ≫ (show Spec (globalFunctions.obj (op B.space)) ⟶ T.left from u.left) =
      evalAt (𝟙 B.space) ≫ (show Spec (globalFunctions.obj (op B.space)) ⟶ T.left from v.left)) :
    u = v :=
  Over.OverMorphism.ext ((cancel_epi (evalAt (𝟙 B.space))).mp h)

private theorem eval_function {B : Test} (c : B.space ⟶ D.space)
    (hc : IsEtaleLocalDescription c) (g : B.space ⟶ M.W.space) (h : g ≫ M.π = c) :
    evalAt (𝟙 B.space) ≫ (show Spec (globalFunctions.obj (op B.space)) ⟶ Spec (CommRingCat.of S)
        from ((functionSpace D).map (AnalyticEtale.homMk (U := AnalyticEtale.mk c hc)
          (V := M.etaleSpace) g h) ≫ M.functions).left) =
      sp (ρ(g).comp (comparison M)) := by
  rw [← eval_comparison]
  change evalAt (𝟙 B.space) ≫ Spec.map (globalFunctions.map g.op) ≫ under M = _
  rw [← Category.assoc, evalAt_map, Category.id_comp]

variable [IsTateRing D.R] [IsStronglyNoetherian D.R]

private theorem twist_surjective [Module.Finite D.R S] : Function.Surjective (twist M) := by
  refine surjective_of_cancel (twist M) fun T _ _ _ _ a b hab ↦ ?_
  let M' : FiniteModel D T := spaceModel D T
  have key (a : S →ₐ[D.R] T) : ∃ g : M'.W.space ⟶ M.W.space, g ≫ M.π = M'.π ∧
      ρ(g).comp M.iso.toRingHom = M'.iso.toRingHom.comp a.toRingHom := by
    refine M.lift M'.π (M'.iso.toRingHom.comp a.toRingHom) ?_
    rw [RingHom.comp_assoc, ← M'.comm]
    exact congrArg _ a.comp_algebraMap
  obtain ⟨g, hg, eg⟩ := key a
  obtain ⟨g', hg', eg'⟩ := key b
  have hf {g : M'.W.space ⟶ M.W.space} {a : S →ₐ[D.R] T}
      (eg : ρ(g).comp M.iso.toRingHom = M'.iso.toRingHom.comp a.toRingHom) :
      ρ(g).comp (comparison M) = M'.iso.toRingHom.comp (a.comp (twist M)).toRingHom :=
    RingHom.ext fun x ↦ (congrArg ρ(g) (iso_twist M x).symm).trans (DFunLike.congr_fun eg _)
  have e : (functionSpace D).map (affinoidMap M M' g hg) ≫ M.functions =
      (functionSpace D).map (affinoidMap M M' g' hg') ≫ M.functions := by
    refine function_ext M'.π (.of_isFiniteEtale M'.finite) ?_
    refine (eval_function M M'.π _ g hg).trans (Eq.trans ?_ (eval_function M M'.π _ g' hg').symm)
    rw [hf eg, hf eg', hab]
  have e' : g = g' := congrArg (AnalyticEtale.toAdic D.space).map (M.model.ext e)
  refine AlgHom.ext fun x ↦ M'.iso.injective ?_
  exact (DFunLike.congr_fun eg x).symm.trans
    ((congrArg (fun g ↦ ρ(g) (M.iso x)) e').trans (DFunLike.congr_fun eg' x))

private theorem comparison_bijective [Module.Finite D.R S] :
    Function.Bijective (comparison M) := by
  have h := twist_surjective M
  have hi : Function.Injective (twist M) :=
    OrzechProperty.injective_of_surjective_endomorphism (twist M).toLinearMap h
  have e : ⇑(comparison M) = M.iso ∘ twist M := funext fun x ↦ (iso_twist M x).symm
  rw [e]
  exact M.iso.bijective.comp ⟨hi, h⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The identification of `S` with the ring of functions
on its étale space, through the morphism of spectra `FiniteModel.functions`. -/
def modelCoord [Module.Finite D.R S] : S ≃+* M.W.R :=
  RingEquiv.ofBijective _ (comparison_bijective M)

theorem modelCoord_algebraMap [Module.Finite D.R S] (x : D.R) :
    modelCoord M (algebraMap D.R S x) = ρ(M.π) x :=
  DFunLike.congr_fun (comparison_algebraMap M) x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The morphism from the spectrum of the functions on
the étale space of `S` to the spectrum of `S` is an isomorphism. -/
theorem functions_isIso [Module.Finite D.R S] : IsIso M.functions := by
  have h₁ : IsIso (sp (comparison M)) :=
    inferInstanceAs (IsIso (Spec.map
      (RingEquiv.ofBijective _ (comparison_bijective M)).toCommRingCatIso.hom))
  have h₂ : IsIso (evalAt (𝟙 M.W.space) ≫ under M) := (comparison_spec M).symm ▸ h₁
  have h₃ : IsIso (under M) := IsIso.of_isIso_comp_left (evalAt (𝟙 M.W.space)) (under M)
  have : IsIso ((Over.forget _).map M.functions) := h₃
  exact isIso_of_reflects_iso M.functions (Over.forget _)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A morphism over the base from the spectrum of the
functions on an étale affinoid to the spectrum of `S` comes from a morphism to the étale space of
`S`. -/
theorem exists_lift [Module.Finite D.R S] {B : Test} (c : B.space ⟶ D.space)
    (hc : IsEtaleLocalDescription c) (h : (functionSpace D).obj (AnalyticEtale.mk c hc) ⟶
      (Scheme.Etale.forget _).obj (algebraEtale D S)) :
    ∃ g : AnalyticEtale.mk c hc ⟶ M.etaleSpace,
      (functionSpace D).map g ≫ M.functions = h := by
  let h' : Spec (globalFunctions.obj (op B.space)) ⟶ Spec (CommRingCat.of S) := h.left
  have hw : h' ≫ sp (algebraMap D.R S) =
      Spec.map ((testFunctions D).inv ≫ globalFunctions.map c.op) := Over.w h
  obtain ⟨r, hr⟩ := AlgebraicGeometry.Spec.map_surjective (evalAt (𝟙 B.space) ≫ h')
  let l : S →+* B.R := r.hom
  have hl : sp l = evalAt (𝟙 B.space) ≫ h' := hr
  have hla : l.comp (algebraMap D.R S) = ρ(c) := by
    apply sp_inj
    rw [sp_comp, hl, Category.assoc, hw]
    exact eval_base c
  let e := RingEquiv.ofBijective _ (comparison_bijective M)
  have he (x : S) : e.symm (comparison M x) = x := e.symm_apply_apply x
  obtain ⟨g, hg, eg⟩ := M.lift c ((l.comp e.symm.toRingHom).comp M.iso.toRingHom) (by
    rw [RingHom.comp_assoc, M.comm, ← comparison_algebraMap, ← hla]
    exact RingHom.ext fun x ↦ congrArg l (he _))
  refine ⟨AnalyticEtale.homMk g hg, function_ext c hc ?_⟩
  refine (eval_function M c hc g hg).trans (Eq.trans ?_ hl)
  refine congrArg sp (RingHom.ext fun x ↦ ?_)
  obtain ⟨y, hy⟩ := M.iso.surjective (comparison M x)
  exact (congrArg ρ(g) hy.symm).trans ((DFunLike.congr_fun eg y).trans
    (congrArg (fun z ↦ l (e.symm z)) hy |>.trans (congrArg l (he x))))

end Functions

section Arrows
variable (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R]
  (S : Type) [CommRing S] [Algebra D.R S] [Module.Finite D.R S] [Algebra.Etale D.R S]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The étale space of a finite étale algebra over the
ring of an affinoid. -/
@[expose] def algebraSpace : AnalyticEtale D.space := (spaceModel D S).etaleSpace

variable {S} {S' S'' : Type} [CommRing S'] [Algebra D.R S'] [Module.Finite D.R S']
  [Algebra.Etale D.R S'] [CommRing S''] [Algebra D.R S''] [Module.Finite D.R S'']
  [Algebra.Etale D.R S'']

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The morphism of étale spaces given by a map of finite
étale algebras. -/
def algebraArrow (φ : S →ₐ[D.R] S') : algebraSpace D S' ⟶ algebraSpace D S :=
  ((spaceModel D S).map_exists (spaceModel D S') φ).choose

/-- The morphism of étale spaces is compatible with the map of algebras. -/
theorem algebraArrow_functions (φ : S →ₐ[D.R] S') :
    (functionSpace D).map (algebraArrow D φ) ≫ (spaceModel D S).functions =
      (spaceModel D S').functions ≫ (Scheme.Etale.forget _).map (algebraEtaleMap D φ) :=
  ((spaceModel D S).map_exists (spaceModel D S') φ).choose_spec

variable {D}

/-- Morphisms to the étale space of an algebra are determined by the maps of spectra. -/
theorem space_ext {V : AnalyticEtale D.space} {f g : V ⟶ algebraSpace D S}
    (h : (functionSpace D).map f ≫ (spaceModel D S).functions =
      (functionSpace D).map g ≫ (spaceModel D S).functions) : f = g :=
  (spaceModel D S).model.ext h

/-- The affinoid of a finite étale algebra underlies its étale space. -/
@[expose] def arrowTest (f : algebraSpace D S' ⟶ algebraSpace D S) :
    (algebraTest D S').space ⟶ (algebraTest D S).space := (AnalyticEtale.toAdic D.space).map f

variable (D S) in
/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The ring of the affinoid of a finite étale algebra is
the algebra. This identification is natural, see `algebraArrow_coord`. -/
def spaceCoord : S ≃+* (algebraTest D S).R := modelCoord (spaceModel D S)

theorem spaceCoord_algebraMap (x : D.R) :
    spaceCoord D S (algebraMap D.R S x) = ρ(algebraProjection D S) x :=
  modelCoord_algebraMap (spaceModel D S) x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. On functions the morphism of étale spaces is the
given map of algebras. -/
theorem algebraArrow_coord (φ : S →ₐ[D.R] S') (x : S) :
    ρ(arrowTest (algebraArrow D φ)) (spaceCoord D S x) = spaceCoord D S' (φ x) := by
  have h := congrArg (fun k ↦ evalAt (𝟙 (algebraTest D S').space) ≫
    (show Spec (globalFunctions.obj (op (algebraTest D S').space)) ⟶ Spec (CommRingCat.of S)
      from k.left)) (algebraArrow_functions D φ)
  have h₁ := (eval_function (spaceModel D S) (spaceModel D S').π
    (.of_isFiniteEtale (spaceModel D S').finite) (arrowTest (algebraArrow D φ))
      (AnalyticEtale.w (algebraArrow D φ))).symm.trans h
  have h₂ : evalAt (𝟙 (algebraTest D S').space) ≫ under (spaceModel D S') ≫ sp φ.toRingHom =
      sp ((comparison (spaceModel D S')).comp φ.toRingHom) := by
    rw [sp_comp, ← comparison_spec, Category.assoc]
    rfl
  exact DFunLike.congr_fun (sp_inj (h₁.trans h₂)) x

/-- The compatibility with the map of algebras characterizes the morphism of étale spaces. -/
theorem eq_algebraArrow (φ : S →ₐ[D.R] S') {r : algebraSpace D S' ⟶ algebraSpace D S}
    (h : (functionSpace D).map r ≫ (spaceModel D S).functions =
      (spaceModel D S').functions ≫ (Scheme.Etale.forget _).map (algebraEtaleMap D φ)) :
    r = algebraArrow D φ :=
  space_ext (h.trans (algebraArrow_functions D φ).symm)

private theorem paste_id {B C E : Type*} [Category* B] [Category* C] [Category* E] (G : C ⥤ E)
    (F : B ⥤ E) {x : C} {a : B} (u : G.obj x ⟶ F.obj a) :
    G.map (𝟙 x) ≫ u = u ≫ F.map (𝟙 a) := by
  rw [G.map_id, F.map_id, Category.id_comp, Category.comp_id]

private theorem paste_comp {B C E : Type*} [Category* B] [Category* C] [Category* E] (G : C ⥤ E)
    (F : B ⥤ E) {x y z : C} {a b c : B} {u : G.obj x ⟶ F.obj a} {v : G.obj y ⟶ F.obj b}
    {w : G.obj z ⟶ F.obj c} {f : x ⟶ y} {g : y ⟶ z} {f' : a ⟶ b} {g' : b ⟶ c}
    (hf : G.map f ≫ v = u ≫ F.map f') (hg : G.map g ≫ w = v ≫ F.map g') :
    G.map (f ≫ g) ≫ w = u ≫ F.map (f' ≫ g') := by
  rw [G.map_comp, F.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

private theorem paste_map {B C : Type*} [Category* B] [Category* C] (G : B ⥤ C) {x y z : B}
    {u v : C} {g : x ⟶ y} {f : y ⟶ z} {a : G.obj z ⟶ u} {b : G.obj y ⟶ v} {t : v ⟶ u}
    (h : G.map f ≫ a = b ≫ t) : G.map (g ≫ f) ≫ a = (G.map g ≫ b) ≫ t := by
  rw [G.map_comp, Category.assoc, h, Category.assoc]

variable (D S) in
theorem algebraArrow_id : algebraArrow D (AlgHom.id D.R S) = 𝟙 (algebraSpace D S) := by
  refine (eq_algebraArrow _ ((paste_id _ _ _).trans (congrArg (_ ≫ (Scheme.Etale.forget _).map ·)
    ?_))).symm
  exact MorphismProperty.Over.Hom.ext (AlgebraicGeometry.Spec.map_id _).symm

theorem algebraArrow_comp (φ : S →ₐ[D.R] S') (ψ : S' →ₐ[D.R] S'') :
    algebraArrow D ψ ≫ algebraArrow D φ = algebraArrow D (ψ.comp φ) := by
  refine eq_algebraArrow _ ((paste_comp _ _ (algebraArrow_functions D ψ)
    (algebraArrow_functions D φ)).trans (congrArg (_ ≫ (Scheme.Etale.forget _).map ·) ?_))
  exact MorphismProperty.Over.Hom.ext (sp_comp ψ.toRingHom φ.toRingHom).symm

variable (D S) in
private theorem projection_finite : AffinoidFiniteEtale (spaceModel D S).π :=
  affinoidFiniteEtale_of_chart (algebraModel D S).finiteπ

private theorem arrow_finite (f : algebraSpace D S' ⟶ algebraSpace D S) :
    AffinoidFiniteEtale ((AnalyticEtale.toAdic D.space).map f) := by
  refine AffinoidFiniteEtale.of_comp (projection_finite D S) ?_
  exact (congrArg AffinoidFiniteEtale (AnalyticEtale.w f)).mpr (projection_finite D S')

section Product
variable {A B P : Type} [CommRing A] [Algebra D.R A] [Module.Finite D.R A] [Algebra.Etale D.R A]
  [CommRing B] [Algebra D.R B] [Module.Finite D.R B] [Algebra.Etale D.R B]
  [CommRing P] [Algebra D.R P] [Module.Finite D.R P] [Algebra.Etale D.R P]
  {φ : S →ₐ[D.R] A} {ψ : S →ₐ[D.R] B} {i : A →ₐ[D.R] P} {j : B →ₐ[D.R] P}

local notation "Fo" => Scheme.Etale.forget (Spec (CommRingCat.of D.R))

private theorem over_ext (hP : IsPullback (sp i.toRingHom) (sp j.toRingHom) (sp φ.toRingHom)
    (sp ψ.toRingHom)) {X : Over (Spec (CommRingCat.of D.R))} {u v : X ⟶ (Fo).obj (algebraEtale D P)}
    (h₁ : u ≫ (Fo).map (algebraEtaleMap D i) = v ≫ (Fo).map (algebraEtaleMap D i))
    (h₂ : u ≫ (Fo).map (algebraEtaleMap D j) = v ≫ (Fo).map (algebraEtaleMap D j)) : u = v :=
  Over.OverMorphism.ext (hP.hom_ext (congrArg (fun k ↦ k.left) h₁) (congrArg (fun k ↦ k.left) h₂))

private theorem over_lift (hP : IsPullback (sp i.toRingHom) (sp j.toRingHom) (sp φ.toRingHom)
    (sp ψ.toRingHom)) {X : Over (Spec (CommRingCat.of D.R))} (a : X ⟶ (Fo).obj (algebraEtale D A))
    (b : X ⟶ (Fo).obj (algebraEtale D B))
    (e : a ≫ (Fo).map (algebraEtaleMap D φ) = b ≫ (Fo).map (algebraEtaleMap D ψ)) :
    ∃ h : X ⟶ (Fo).obj (algebraEtale D P), h ≫ (Fo).map (algebraEtaleMap D i) = a ∧
      h ≫ (Fo).map (algebraEtaleMap D j) = b := by
  have ha : a.left ≫ sp (algebraMap D.R A) = X.hom := Over.w a
  have e' : a.left ≫ sp φ.toRingHom = b.left ≫ sp ψ.toRingHom := congrArg (fun k ↦ k.left) e
  let l := hP.lift a.left b.left e'
  have h₁ : l ≫ sp i.toRingHom = a.left := hP.lift_fst _ _ _
  have h₂ : l ≫ sp j.toRingHom = b.left := hP.lift_snd _ _ _
  have hl : l ≫ sp (algebraMap D.R P) = X.hom := by
    rw [← i.comp_algebraMap, sp_comp, ← Category.assoc]
    exact (congrArg (· ≫ sp (algebraMap D.R A)) h₁).trans ha
  exact ⟨Over.homMk l hl, Over.OverMorphism.ext h₁, Over.OverMorphism.ext h₂⟩

private theorem map_arrow {V : AnalyticEtale D.space} (g : V ⟶ algebraSpace D S')
    (φ : S →ₐ[D.R] S') : (functionSpace D).map (g ≫ algebraArrow D φ) ≫
      (spaceModel D S).functions = ((functionSpace D).map g ≫ (spaceModel D S').functions) ≫
        (Fo).map (algebraEtaleMap D φ) :=
  paste_map _ (algebraArrow_functions D φ)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If the spectrum of `P` is the fibre product of the
spectra of `A` and `B` over that of `S`, the étale space of `P` is the fibre product of the étale
spaces of `A` and `B` over that of `S`. -/
theorem arrow_isPullback (hP : IsPullback (sp i.toRingHom) (sp j.toRingHom) (sp φ.toRingHom)
    (sp ψ.toRingHom)) :
    IsPullback (algebraArrow D i) (algebraArrow D j) (algebraArrow D φ) (algebraArrow D ψ) := by
  have comm : i.comp φ = j.comp ψ := AlgHom.ext fun x ↦ DFunLike.congr_fun
    (sp_inj ((sp_comp _ _).trans (hP.w.trans (sp_comp _ _).symm)) :
      i.toRingHom.comp φ.toRingHom = j.toRingHom.comp ψ.toRingHom) x
  have hw : algebraArrow D i ≫ algebraArrow D φ = algebraArrow D j ≫ algebraArrow D ψ := by
    rw [algebraArrow_comp, algebraArrow_comp, comm]
  have joint {Z : AnalyticEtale D.space} {u v : Z ⟶ algebraSpace D P}
      (h₁ : u ≫ algebraArrow D i = v ≫ algebraArrow D i)
      (h₂ : u ≫ algebraArrow D j = v ≫ algebraArrow D j) : u = v := by
    refine space_ext (over_ext hP ?_ ?_)
    · exact (map_arrow u i).symm.trans ((congrArg (fun k ↦ (functionSpace D).map k ≫ _) h₁).trans
        (map_arrow v i))
    · exact (map_arrow u j).symm.trans ((congrArg (fun k ↦ (functionSpace D).map k ≫ _) h₂).trans
        (map_arrow v j))
  let T : TateChart := (algebraModel D B).chart
  obtain ⟨C, a₀, b, sq₀, ha⟩ := arrow_finite (algebraArrow D φ) T (spaceModel D B).noetherian
    ((AnalyticEtale.toAdic D.space).map (algebraArrow D ψ))
  let a : (chartTest C).space ⟶ (AnalyticEtale.toAdic D.space).obj (algebraSpace D B) := a₀
  have sq : IsPullback a b ((AnalyticEtale.toAdic D.space).map (algebraArrow D ψ))
      ((AnalyticEtale.toAdic D.space).map (algebraArrow D φ)) := sq₀
  let c : (chartTest C).space ⟶ D.space := a ≫ (algebraSpace D B).π
  have hc : IsEtaleLocalDescription c := .of_isFiniteEtale
    (((affinoidFiniteEtale_of_chart ha).comp (projection_finite D B)).geom (test_noetherian D))
  let V : AnalyticEtale D.space := AnalyticEtale.mk c hc
  let a' : V ⟶ algebraSpace D B := AnalyticEtale.homMk a rfl
  have hb : b ≫ (algebraSpace D A).π = c := by
    refine (congrArg (b ≫ ·) (AnalyticEtale.w (algebraArrow D φ)).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq.w.symm).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (AnalyticEtale.w (algebraArrow D ψ)))
  let b' : V ⟶ algebraSpace D A := AnalyticEtale.homMk b hb
  have hab : b' ≫ algebraArrow D φ = a' ≫ algebraArrow D ψ :=
    (AnalyticEtale.toAdic D.space).map_injective (((AnalyticEtale.toAdic D.space).map_comp b'
      _).trans (sq.w.symm.trans ((AnalyticEtale.toAdic D.space).map_comp a' _).symm))
  obtain ⟨h, h₁, h₂⟩ := over_lift hP ((functionSpace D).map b' ≫ (spaceModel D A).functions)
    ((functionSpace D).map a' ≫ (spaceModel D B).functions)
    ((map_arrow b' φ).symm.trans ((congrArg (fun k ↦ (functionSpace D).map k ≫ _) hab).trans
      (map_arrow a' ψ)))
  obtain ⟨d, hd⟩ := exists_lift (spaceModel D P) c hc h
  have hdi : d ≫ algebraArrow D i = b' :=
    space_ext ((map_arrow d i).trans ((congrArg (· ≫ _) hd).trans h₁))
  have hdj : d ≫ algebraArrow D j = a' :=
    space_ext ((map_arrow d j).trans ((congrArg (· ≫ _) hd).trans h₂))
  refine ⟨⟨hw⟩, ⟨PullbackCone.isLimitAux' _ fun s ↦ ?_⟩⟩
  have e : (AnalyticEtale.toAdic D.space).map s.snd ≫
      (AnalyticEtale.toAdic D.space).map (algebraArrow D ψ) =
      (AnalyticEtale.toAdic D.space).map s.fst ≫
        (AnalyticEtale.toAdic D.space).map (algebraArrow D φ) := by
    rw [← Functor.map_comp, ← Functor.map_comp, s.condition]
  let l := sq.lift _ _ e
  have hl : l ≫ a = (AnalyticEtale.toAdic D.space).map s.snd := sq.lift_fst _ _ _
  have hl' : l ≫ b = (AnalyticEtale.toAdic D.space).map s.fst := sq.lift_snd _ _ _
  have hlc : l ≫ c = s.pt.π :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans (AnalyticEtale.w s.snd))
  let l' : s.pt ⟶ V := AnalyticEtale.homMk l hlc
  have e₁ : l' ≫ b' = s.fst := (AnalyticEtale.toAdic D.space).map_injective
    (((AnalyticEtale.toAdic D.space).map_comp _ _).trans hl')
  have e₂ : l' ≫ a' = s.snd := (AnalyticEtale.toAdic D.space).map_injective
    (((AnalyticEtale.toAdic D.space).map_comp _ _).trans hl)
  have f₁ : (l' ≫ d) ≫ algebraArrow D i = s.fst :=
    (Category.assoc _ _ _).trans ((congrArg (l' ≫ ·) hdi).trans e₁)
  have f₂ : (l' ≫ d) ≫ algebraArrow D j = s.snd :=
    (Category.assoc _ _ _).trans ((congrArg (l' ≫ ·) hdj).trans e₂)
  exact ⟨l' ≫ d, f₁, f₂, fun {m} hm hn ↦ joint (hm.trans f₁.symm) (hn.trans f₂.symm)⟩

end Product
end Arrows
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
