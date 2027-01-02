module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Finite
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Constant
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Agree
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.InverseImageSectionsLimit
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The étale space of a finite étale algebra

Paper: Complete Theorem I.3.5.3.2, p. 103. A finite étale algebra `S` over the ring of a strongly
noetherian affinoid gives a finite étale scheme over the spectrum of the ring and a finite étale
space over the adic spectrum. In the site joining the two étale sites, the second represents
locally the morphisms from étale spaces to the first. For finite coefficients both have the same
sections of a constant sheaf.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber
  TauCeti.ValuationSpectrum
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open PreAdicSpace TopologicalSpace Stacks.EtaleCohomology
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)
local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Points

/-- The points of schemes étale over a base. -/
@[expose] def etalePoints (X : Scheme.{0}) : X.Etale ⥤ Type where
  obj U := U.left
  map f := ↾f.left
  map_id _ := by ext; rfl
  map_comp f g := by
    ext x
    exact Scheme.Hom.comp_apply f.left g.left x

instance etalePoints_topology (X : Scheme.{0}) (U : X.Etale) :
    TopologicalSpace ((etalePoints X).obj U) :=
  inferInstanceAs (TopologicalSpace U.left)

private theorem left_etale {X : Scheme.{0}} {U V : X.Etale} (f : U ⟶ V) : Etale f.left := by
  have hf : f.left ≫ V.hom = U.hom := MorphismProperty.Over.w f
  have : Etale V.hom := V.prop
  have : Etale (f.left ≫ V.hom) := hf ▸ U.prop
  exact Etale.of_comp f.left V.hom

theorem etale_objectPoints (X : Scheme.{0}) (U : X.Etale) :
    ObjectPoints X.smallEtaleTopology (etalePoints X) U where
  covers R hR x := exists_mem_range_of_mem_smallEtaleTopology R hR x
  covering {U} R h := by
    choose V f hf hx using h
    refine X.smallEtaleTopology.superset_covering ?_
      ((Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr (Set.eq_univ_of_forall fun x ↦
        Set.mem_iUnion.mpr ⟨x, hx x⟩))
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨x⟩
    exact hf x
  isOpen {V} f := by
    have := left_etale f
    exact f.left.isOpenMap.isOpen_range
  common {V W} f g x y h := by
    obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback x y h
    have hp := (IsPullback.of_hasPullback f g).map (Scheme.Etale.forget X ⋙ Over.forget X)
    exact ⟨pullback f g, pullback.fst f g, pullback.snd f g, pullback.condition,
      ⟨hp.isoPullback.inv z⟩⟩
  basis {O} hO x hx := by
    let O' : U.left.Opens := ⟨O, hO⟩
    have : Etale U.hom := U.prop
    let V : X.Etale := Scheme.Etale.mk (O'.ι ≫ U.hom)
    let f : V ⟶ U := MorphismProperty.Over.homMk O'.ι rfl trivial
    refine ⟨V, f, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact y.2

instance adicPoints_topology (X : AdicSpace.{0}) (U : AnalyticEtale X) :
    TopologicalSpace ((AnalyticEtale.points X).obj U) :=
  inferInstanceAs (TopologicalSpace ((AnalyticEtale.toAdic X).obj U).obj)

/-- An open immersion to an étale space, as a morphism of the étale site. -/
private theorem adic_near {X : AdicSpace.{0}} (U : AnalyticEtale X)
    {O : Set ((AnalyticEtale.toAdic X).obj U).obj} (hO : IsOpen O)
    {x : ((AnalyticEtale.toAdic X).obj U).obj} (hx : x ∈ O) :
    ∃ (C : Test) (u : C.space ⟶ (AnalyticEtale.toAdic X).obj U)
      (_ : IsEtaleLocalDescription (u ≫ U.π)), IsOpenImmersion u.hom ∧
        x ∈ Set.range u.hom.base ∧ Set.range u.hom.base ⊆ O := by
  obtain ⟨C, u, hu, h, hr⟩ := Local.near ((AnalyticEtale.toAdic X).obj U).property hO hx
  let u' : C.space ⟶ (AnalyticEtale.toAdic X).obj U := ObjectProperty.homMk u
  have : IsOpenImmersion u'.hom := hu
  exact ⟨C, u', U.etale.isOpenImmersion_comp u', hu, h, hr⟩

theorem adic_objectPoints {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (U : AnalyticEtale X) :
    ObjectPoints (AnalyticEtale.topology X) (AnalyticEtale.points X) U where
  covers R hR x := (AnalyticEtale.mem_topology hX).mp hR x
  covering R h := (AnalyticEtale.mem_topology hX).mpr h
  isOpen f := (AnalyticEtale.isOpenMap hX f).isOpen_range
  common {V W} f g x y h := by
    have := AnalyticEtale.hasPullbacks hX
    have := AnalyticEtale.toAdic_preservesPullbacks hX
    obtain ⟨z, _, _⟩ := exists_pullback_point
      ((IsPullback.of_hasPullback f g).map (AnalyticEtale.toAdic _))
      (V.etale.isLocallyNoetherianAnalytic_source hX)
      (AnalyticEtale.etale_map hX g) x y h
    exact ⟨_, pullback.fst f g, pullback.snd f g, pullback.condition, ⟨z⟩⟩
  basis {O} hO x hx := by
    obtain ⟨C, u, h, _, hx, hr⟩ := adic_near U hO hx
    exact ⟨AnalyticEtale.mk (u ≫ U.π) h, AnalyticEtale.homMk u rfl, hx, hr⟩

end Points

section Algebra
variable (D : Test) (S : Type) [CommRing S] [Algebra D.R S] [Algebra.Etale D.R S]

theorem algebra_etale : Etale (sp (algebraMap D.R S)) :=
  (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale.{0})).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)

/-- The spectrum of an étale algebra, as an object of the étale site. -/
@[expose] def algebraEtale : (Spec (CommRingCat.of D.R)).Etale :=
  MorphismProperty.Over.mk ⊤ (sp (algebraMap D.R S)) (algebra_etale D S)

variable {S} in
/-- The morphism of étale schemes given by a map of étale algebras. -/
@[expose] def algebraEtaleMap {S' : Type} [CommRing S'] [Algebra D.R S'] [Algebra.Etale D.R S']
    (φ : S →ₐ[D.R] S') : algebraEtale D S' ⟶ algebraEtale D S :=
  MorphismProperty.Over.homMk (sp φ.toRingHom)
    ((sp_comp _ _).symm.trans (congrArg sp φ.comp_algebraMap)) trivial

theorem algebraEtale_left : (algebraEtale D S).left = Spec (CommRingCat.of S) := by
  rfl

theorem algebraEtale_forget : (Scheme.Etale.forget _).obj (algebraEtale D S) =
    Over.mk (sp (algebraMap D.R S)) := by
  rfl

end Algebra

namespace FiniteModel
variable {D : Test} {S : Type} [CommRing S] [Algebra D.R S] [Algebra.Etale D.R S]
  (M : FiniteModel D S)

/-- The étale space of a finite étale algebra. -/
@[expose] def etaleSpace : AnalyticEtale D.space :=
  AnalyticEtale.mk M.π (.of_isFiniteEtale M.finite)

/-- The morphism from the spectrum of the functions on the étale space to the spectrum of the
algebra. -/
def functions : (functionSpace D).obj M.etaleSpace ⟶
    (Scheme.Etale.forget _).obj (algebraEtale D S) :=
  Over.homMk (Spec.map (testFunctions M.W).inv ≫ sp M.iso.toRingHom) (by
    change (Spec.map (testFunctions M.W).inv ≫ sp M.iso.toRingHom) ≫ sp (algebraMap D.R S) =
      Spec.map ((testFunctions D).inv ≫ globalFunctions.map M.π.op)
    have n : CommRingCat.ofHom ρ(M.π) ≫ (testFunctions M.W).inv =
        (testFunctions D).inv ≫ globalFunctions.map M.π.op := by
      rw [Iso.comp_inv_eq, Category.assoc, testFunctions_naturality, Iso.inv_hom_id_assoc]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((sp_comp _ _).symm.trans (congrArg sp M.comm))).trans ?_
    exact (AlgebraicGeometry.Spec.map_comp _ _).symm.trans (congrArg Spec.map n))

private theorem eval_functions {B : Test} (g : B.space ⟶ M.W.space) :
    evalAt g ≫ M.functions.left = sp (ρ(g).comp M.iso.toRingHom) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ sp M.iso.toRingHom) (evalAt_functions g)).trans (sp_comp _ _).symm)

/-- The support of a point of the étale space, as a point of the spectrum of the algebra. -/
def point (x : (AnalyticEtale.points D.space).obj M.etaleSpace) :
    (etalePoints _).obj (algebraEtale D S) :=
  sp M.iso.toRingHom (supportPoint M.W x)

private theorem iso_homeomorph : IsHomeomorph (sp M.iso.toRingHom) := by
  have : IsIso (CommRingCat.ofHom M.iso.toRingHom) :=
    inferInstanceAs (IsIso (M.iso.toCommRingCatIso.hom))
  have : IsIso (sp M.iso.toRingHom) := inferInstanceAs (IsIso (Spec.map _))
  exact (Scheme.homeoOfIso (asIso (sp M.iso.toRingHom))).isHomeomorph

/-- Every nonempty open and closed subset of the spectrum contains the support of a point. -/
theorem point_hits (O : Set ((etalePoints _).obj (algebraEtale D S))) (hO : IsClopen O)
    (h : O.Nonempty) : ∃ x, M.point x ∈ O := by
  have hi := M.iso_homeomorph
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', rfl⟩ := hi.surjective y
  exact support_hits M.W (sp M.iso.toRingHom ⁻¹' O) (hO.preimage hi.continuous) ⟨y', hy⟩

/-- Every open and closed subset of the étale space is an inverse image. -/
theorem point_lifts (U : Set ((AnalyticEtale.points D.space).obj M.etaleSpace)) (hU : IsClopen U) :
    ∃ O : Set ((etalePoints _).obj (algebraEtale D S)), IsClopen O ∧ M.point ⁻¹' O = U := by
  have := M.tate
  have := M.noetherian
  have hi := M.iso_homeomorph
  obtain ⟨O, hO, e⟩ := support_lifts M.W U hU
  refine ⟨sp M.iso.toRingHom '' O, ⟨hi.isClosedMap _ hO.isClosed, hi.isOpenMap _ hO.isOpen⟩, ?_⟩
  rw [← e]
  ext x
  exact ⟨fun ⟨y, hy, h⟩ ↦
    show supportPoint M.W x ∈ O from Set.mem_of_eq_of_mem (hi.injective h).symm hy,
    fun h ↦ ⟨_, h, rfl⟩⟩

variable [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}

/-- The map on points is compatible with the morphism in the joined site. -/
theorem point_over (hp : IsPseudoUniformizer (p : D.R)) :
    PointsOver (i₁ := Bridge.inFirst (functionSpace D) (Scheme.Etale.forget _))
      (i₂ := Bridge.inSecond (functionSpace D) (Scheme.Etale.forget _))
      (Spec (CommRingCat.of D.R)).smallEtaleTopology (AnalyticEtale.points D.space)
      (etalePoints _) (Bridge.across M.functions) M.point := by
  intro R hR x
  obtain ⟨T, hT, hl⟩ := functions_lift D hp M.functions R hR
  obtain ⟨V, a, ha, y, rfl⟩ := (AnalyticEtale.mem_topology (test_noetherian D)).mp hT x
  obtain ⟨W, r, l, hr, e⟩ := hl a ha
  obtain ⟨C, u, h, _, ⟨c, rfl⟩, _⟩ := adic_near V isOpen_univ (Set.mem_univ y)
  let V' := AnalyticEtale.mk (u ≫ V.π) h
  let b : V' ⟶ V := AnalyticEtale.homMk u rfl
  refine ⟨V', b ≫ a, W, r, Bridge.across ((functionSpace D).map b ≫ l), hr, ⟨c, ?_⟩, ?_,
    (evalAt (𝟙 C.space) ≫ ((functionSpace D).map b ≫ l).left) (supportPoint C c), ?_⟩
  · rw [(AnalyticEtale.points D.space).map_comp]
    rfl
  · rw [Bridge.map_across, Bridge.across_map, Category.assoc, e, Functor.map_comp, Category.assoc]
  · have e₁ : ((functionSpace D).map b ≫ l).left ≫ r.left =
        ((functionSpace D).map (b ≫ a)).left ≫ M.functions.left := by
      have e' : ((functionSpace D).map b ≫ l) ≫ (Scheme.Etale.forget _).map r =
          (functionSpace D).map (b ≫ a) ≫ M.functions := by
        rw [Category.assoc, e, Functor.map_comp, Category.assoc]
      exact congrArg (fun k ↦ k.left) e'
    let g : C.space ⟶ M.W.space := (AnalyticEtale.toAdic D.space).map (b ≫ a)
    have e₂ : evalAt (𝟙 C.space) ≫ ((functionSpace D).map (b ≫ a)).left = evalAt g :=
      (evalAt_map (𝟙 C.space) g).trans (congrArg evalAt (Category.id_comp g))
    have e₃ : (evalAt (𝟙 C.space) ≫ ((functionSpace D).map b ≫ l).left) ≫ r.left =
        sp ρ(g) ≫ sp M.iso.toRingHom := by
      refine (Category.assoc _ _ _).trans ((congrArg (evalAt (𝟙 C.space) ≫ ·) e₁).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ M.functions.left) e₂).trans ?_)
      exact (M.eval_functions g).trans (sp_comp _ _)
    have h₁ : r.left ((evalAt (𝟙 C.space) ≫ ((functionSpace D).map b ≫ l).left)
        (supportPoint C c)) = sp M.iso.toRingHom (sp ρ(g) (supportPoint C c)) :=
      (Scheme.Hom.comp_apply _ _ _).symm.trans
        ((congrArg (fun k ↦ k (supportPoint C c)) e₃).trans (Scheme.Hom.comp_apply _ _ _))
    refine h₁.trans ?_
    rw [supportPoint_map]
    have h₂ : g.hom.base c = ((AnalyticEtale.toAdic D.space).map a).hom.base (u.hom.base c) := by
      change ((AnalyticEtale.toAdic D.space).map (b ≫ a)).hom.base c = _
      rw [Functor.map_comp]
      rfl
    exact congrArg (fun k ↦ sp M.iso.toRingHom (supportPoint M.W k)) h₂

omit [IsStronglyNoetherian D.R] [IsTateRing D.R] in
/-- Morphisms from an affinoid to the spectrum of the algebra lift to the étale space. -/
private theorem lift_test {C : Test} {X : AdicSpace.{0}} (u : C.space ⟶ X) (q : X ⟶ D.space)
    (f : Spec (globalFunctions.obj (op X)) ⟶ Spec (CommRingCat.of S))
    (hf : f ≫ sp (algebraMap D.R S) = Spec.map ((testFunctions D).inv ≫ globalFunctions.map q.op)) :
    ∃ g : C.space ⟶ M.W.space, g ≫ M.π = u ≫ q ∧ evalAt g ≫ M.functions.left = evalAt u ≫ f := by
  obtain ⟨m, hm⟩ := AlgebraicGeometry.Spec.map_surjective (evalAt u ≫ f)
  have hl : m.hom.comp (algebraMap D.R S) = ρ(u ≫ q) := by
    apply sp_inj
    rw [sp_comp]
    refine (congrArg (· ≫ sp (algebraMap D.R S)) hm).trans ?_
    rw [Category.assoc, hf, AlgebraicGeometry.Spec.map_comp, ← Category.assoc, evalAt_map,
      evalAt_functions]
  obtain ⟨g, hg, hg'⟩ := M.lift (u ≫ q) m.hom hl
  refine ⟨g, hg, ?_⟩
  rw [eval_functions, hg']
  exact hm

omit [IsStronglyNoetherian D.R] [IsTateRing D.R] in
private theorem map_functions {V W : AnalyticEtale D.space} {C : Test}
    (u : C.space ⟶ (AnalyticEtale.toAdic _).obj V) (f : V ⟶ W) :
    evalAt u ≫ ((functionSpace D).map f).left =
      evalAt (u ≫ (AnalyticEtale.toAdic _).map f) := evalAt_map _ _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The étale space of a finite étale algebra is a model
of its spectrum in the joined site. -/
@[expose] def model : Model (Bridge.inFirst (functionSpace D) (Scheme.Etale.forget _))
    (AnalyticEtale.topology D.space)
    ((Bridge.inSecond (functionSpace D) (Scheme.Etale.forget _)).obj (algebraEtale D S)) where
  obj := M.etaleSpace
  map := Bridge.across M.functions
  lift {V} f := by
    obtain ⟨f, rfl⟩ := Bridge.across_surjective f
    refine ⟨{ arrows := fun W g ↦ ∃ h : W ⟶ M.etaleSpace,
                (functionSpace D).map h ≫ M.functions = (functionSpace D).map g ≫ f
              downward_closed := ?_ }, ?_, fun W g hg ↦ hg⟩
    · rintro W W' g ⟨h, e⟩ a
      exact ⟨a ≫ h, by rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, e]⟩
    · refine (AnalyticEtale.mem_topology (test_noetherian D)).mpr fun x ↦ ?_
      obtain ⟨C, u, h, _, hx, _⟩ := adic_near V isOpen_univ (Set.mem_univ x)
      obtain ⟨g, hg, e⟩ := M.lift_test u V.π f.left (Over.w f)
      refine ⟨AnalyticEtale.mk (u ≫ V.π) h, AnalyticEtale.homMk u rfl,
        ⟨AnalyticEtale.homMk g hg, ?_⟩, hx⟩
      apply Over.OverMorphism.ext
      apply (cancel_epi (evalAt (𝟙 C.space))).mp
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      refine (congrArg (· ≫ M.functions.left) (evalAt_map (𝟙 C.space) g)).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ f.left) (evalAt_map (𝟙 C.space) u).symm)
      rw [Category.id_comp, Category.id_comp]
      exact e
  ext {V g g'} h := by
    have h' : (functionSpace D).map g ≫ M.functions = (functionSpace D).map g' ≫ M.functions := h
    apply (AnalyticEtale.toAdic D.space).map_injective
    apply ObjectProperty.hom_ext
    apply hom_ext_of_forall_exists_isOpenImmersion
      ((AnalyticEtale.toAdic D.space).obj V).property.isSheafy
    intro x
    obtain ⟨C, u, _, hu, hx, _⟩ := adic_near V isOpen_univ (Set.mem_univ x)
    refine ⟨_, u.hom, hu, hx, ?_⟩
    have e : u ≫ (AnalyticEtale.toAdic D.space).map g =
        u ≫ (AnalyticEtale.toAdic D.space).map g' := by
      apply M.hom_ext
      apply sp_inj
      have k (f : V ⟶ M.etaleSpace) :
          sp (ρ(u ≫ (AnalyticEtale.toAdic D.space).map f).comp M.iso.toRingHom) =
            evalAt u ≫ ((functionSpace D).map f ≫ M.functions).left :=
        (M.eval_functions _).symm.trans
          ((congrArg (· ≫ M.functions.left) (map_functions u f).symm).trans (Category.assoc _ _ _))
      exact (k g).trans ((congrArg (fun k ↦ evalAt u ≫ k.left) h').trans (k g').symm)
    exact congrArg (fun k ↦ k.hom) e

theorem model_obj : M.model.obj = M.etaleSpace := by
  rfl

omit [IsStronglyNoetherian D.R] [IsTateRing D.R] in
/-- A map of finite étale algebras gives a morphism of étale spaces, compatible with the morphism
of spectra. -/
theorem map_exists {S' : Type} [CommRing S'] [Algebra D.R S'] [Algebra.Etale D.R S']
    (M' : FiniteModel D S') (φ : S →ₐ[D.R] S') :
    ∃ r : M'.etaleSpace ⟶ M.etaleSpace,
      (functionSpace D).map r ≫ M.functions =
        M'.functions ≫ (Scheme.Etale.forget _).map (algebraEtaleMap D φ) := by
  have hf : (M'.functions.left ≫ sp φ.toRingHom) ≫ sp (algebraMap D.R S) =
      Spec.map ((testFunctions D).inv ≫ globalFunctions.map M'.π.op) :=
    (Category.assoc _ _ _).trans ((congrArg (M'.functions.left ≫ ·)
      ((sp_comp _ _).symm.trans (congrArg sp φ.comp_algebraMap))).trans (Over.w M'.functions))
  obtain ⟨g, hg, e⟩ := M.lift_test (𝟙 M'.W.space) M'.π (M'.functions.left ≫ sp φ.toRingHom) hf
  refine ⟨AnalyticEtale.homMk g (hg.trans (Category.id_comp _)), ?_⟩
  apply Over.OverMorphism.ext
  apply (cancel_epi (evalAt (𝟙 M'.W.space))).mp
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ M.functions.left) (evalAt_map (𝟙 M'.W.space) g)).trans ?_
  rw [Category.id_comp]
  exact e

variable (A : Ab₁) [Finite A]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. For finite coefficients the spectrum of a finite
étale algebra and its étale space have the same sections of a constant sheaf. -/
theorem sections_bijective (hp : IsPseudoUniformizer (p : D.R)) :
    Function.Bijective (M.model.sections (affinoidSite D hp) A) :=
  ⟨constant_restrict_injective (J₁ := AnalyticEtale.topology D.space)
      (adic_objectPoints (test_noetherian D) _) (etale_objectPoints _ _) (M.point_over hp)
      M.point_hits,
    constant_restrict_surjective (J₁ := AnalyticEtale.topology D.space)
      (adic_objectPoints (test_noetherian D) _) (etale_objectPoints _ _) (M.point_over hp)
      M.point_hits M.point_lifts⟩

end FiniteModel

end Masullo.Complete.BettiLattices.FormalGluing
