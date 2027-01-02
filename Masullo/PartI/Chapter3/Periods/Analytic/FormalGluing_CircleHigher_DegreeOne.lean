module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Killing

/-!
# The comparison map in degree one

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. Let `D` be a strongly noetherian
affinoid with pseudouniformizer `p` and `A` a finite group. We prove that the comparison map from
the étale cohomology of the spectrum of the ring to the cohomology of the site `AnalyticEtale` is
injective in degree one. Its image consists of the classes which are killed by the étale space of
a finite étale algebra covering the spectrum. Hence it is bijective exactly if every class is
killed by a finite étale algebra.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open Stacks.EtaleCohomology
open scoped TensorProduct
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Products
variable {D : Test} {S T : Type} [CommRing S] [Algebra D.R S] [Algebra.Etale D.R S]
  [CommRing T] [Algebra D.R T] [Algebra.Etale D.R T]

instance etale_product_algebra : Algebra.Etale D.R (S ⊗[D.R] T) :=
  Algebra.Etale.comp D.R S (S ⊗[D.R] T)

/-- The two projections of the spectrum of the product algebra. -/
private def left (D : Test) (S T : Type) [CommRing S] [Algebra D.R S] [Algebra.Etale D.R S]
    [CommRing T] [Algebra D.R T] [Algebra.Etale D.R T] :
    algebraEtale D (S ⊗[D.R] T) ⟶ algebraEtale D S :=
  algebraEtaleMap D Algebra.TensorProduct.includeLeft

private def right (D : Test) (S T : Type) [CommRing S] [Algebra D.R S] [Algebra.Etale D.R S]
    [CommRing T] [Algebra D.R T] [Algebra.Etale D.R T] :
    algebraEtale D (S ⊗[D.R] T) ⟶ algebraEtale D T :=
  algebraEtaleMap D Algebra.TensorProduct.includeRight

private theorem spec_pullback : IsPullback
    (sp (Algebra.TensorProduct.includeLeft : S →ₐ[D.R] S ⊗[D.R] T).toRingHom)
    (sp (Algebra.TensorProduct.includeRight : T →ₐ[D.R] S ⊗[D.R] T).toRingHom)
    (sp (algebraMap D.R S)) (sp (algebraMap D.R T)) :=
  AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct D.R S T)

/-- The spectrum of the product algebra is the product over the spectrum of the ring. -/
private theorem over_product {X : Over (Spec (CommRingCat.of D.R))}
    (a : X ⟶ (Scheme.Etale.forget _).obj (algebraEtale D S))
    (b : X ⟶ (Scheme.Etale.forget _).obj (algebraEtale D T)) :
    ∃! h : X ⟶ (Scheme.Etale.forget _).obj (algebraEtale D (S ⊗[D.R] T)),
      h ≫ (Scheme.Etale.forget _).map (left D S T) = a ∧
        h ≫ (Scheme.Etale.forget _).map (right D S T) = b := by
  have hP := spec_pullback (D := D) (S := S) (T := T)
  have ha : a.left ≫ sp (algebraMap D.R S) = X.hom := Over.w a
  have hb : b.left ≫ sp (algebraMap D.R T) = X.hom := Over.w b
  let l := hP.lift a.left b.left (ha.trans hb.symm)
  have h₁ : l ≫ _ = a.left := hP.lift_fst _ _ _
  have h₂ : l ≫ _ = b.left := hP.lift_snd _ _ _
  have hl : l ≫ sp (algebraMap D.R (S ⊗[D.R] T)) = X.hom := by
    rw [← (Algebra.TensorProduct.includeLeft : S →ₐ[D.R] S ⊗[D.R] T).comp_algebraMap, sp_comp,
      ← Category.assoc]
    exact (congrArg (· ≫ sp (algebraMap D.R S)) h₁).trans ha
  refine ⟨Over.homMk l hl, ⟨Over.OverMorphism.ext h₁, Over.OverMorphism.ext h₂⟩, ?_⟩
  rintro k ⟨k₁, k₂⟩
  apply Over.OverMorphism.ext
  apply hP.hom_ext
  · exact (congrArg (fun k ↦ k.left) k₁).trans h₁.symm
  · exact (congrArg (fun k ↦ k.left) k₂).trans h₂.symm

local notation "In₂" => Bridge.inSecond (functionSpace D) (Scheme.Etale.forget _)

private theorem joined_product :
    ∀ {z : Bridge (functionSpace D) (Scheme.Etale.forget (Spec (CommRingCat.of D.R)))}
      (a : z ⟶ (In₂).obj (algebraEtale D S)) (b : z ⟶ (In₂).obj (algebraEtale D T)),
      ∃! h : z ⟶ (In₂).obj (algebraEtale D (S ⊗[D.R] T)),
        h ≫ (In₂).map (left D S T) = a ∧ h ≫ (In₂).map (right D S T) = b
  | .first _, a, b => over_product (S := S) (T := T) a b
  | .second Z, a, b => by
    let F := Scheme.Etale.forget (Spec (CommRingCat.of D.R))
    obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := over_product (S := S) (T := T) (F.map a) (F.map b)
    obtain ⟨k, rfl⟩ := F.map_surjective h
    refine ⟨k, ⟨F.map_injective ((F.map_comp _ _).trans h₁),
      F.map_injective ((F.map_comp _ _).trans h₂)⟩, ?_⟩
    rintro k' ⟨e₁, e₂⟩
    exact F.map_injective (hu _ ⟨(F.map_comp _ _).symm.trans (congrArg F.map e₁),
      (F.map_comp _ _).symm.trans (congrArg F.map e₂)⟩)

end Products

section Main
variable (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}

/-- The terminal object of the joined site. -/
private def joinedTerminal : IsTerminal ((Bridge.inSecond (functionSpace D)
    (Scheme.Etale.forget _)).obj (etaleSiteTerminal (Spec (CommRingCat.of D.R)))) :=
  Bridge.secondTerminal (etaleSiteTerminalIsTerminal _) Over.mkIdTerminal

variable {D}

private theorem algebra_covers (hp : IsPseudoUniformizer (p : D.R)) {S : Type} [CommRing S]
    [Algebra D.R S] [Algebra.Etale D.R S] (hS : Function.Surjective (sp (algebraMap D.R S))) :
    CoversTerminal (affinoidSite D hp) ((Bridge.inSecond (functionSpace D)
      (Scheme.Etale.forget _)).obj (etaleSiteTerminal (Spec (CommRingCat.of D.R))))
      ((Bridge.inSecond (functionSpace D) (Scheme.Etale.forget _)).obj (algebraEtale D S)) := by
  let U := etaleSiteTerminal (Spec (CommRingCat.of D.R))
  refine ⟨{ arrows := fun z _ ↦ Nonempty (z ⟶ _)
            downward_closed := fun ⟨k⟩ g ↦ ⟨g ≫ k⟩ }, ?_, fun _ _ h ↦ h⟩
  refine (Bridge.mem_second (functions_lift D hp) (y := U) _).mpr
    ((etale_objectPoints (Spec (CommRingCat.of D.R)) U).covering _ fun x ↦ ?_)
  obtain ⟨y, hy⟩ := hS x
  let f := (etaleSiteTerminalIsTerminal (Spec (CommRingCat.of D.R))).from (algebraEtale D S)
  have hf : f.left = sp (algebraMap D.R S) :=
    (Category.comp_id _).symm.trans (MorphismProperty.Over.w f)
  exact ⟨algebraEtale D S, f, ⟨𝟙 _⟩, y, (congrArg
    (fun k : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of D.R) ↦ k y) hf).trans hy⟩

private theorem second_class (hp : IsPseudoUniformizer (p : D.R)) {A : Ab₁}
    (x : Sheaf.H.{2} ((constantSheaf (Spec (CommRingCat.of D.R)).smallEtaleTopology Ab₁).obj A) 1) :
    ∃ y : Sheaf.H.{2} ((constantSheaf (affinoidSite D hp) Ab₁).obj A) 1,
      restrictH.{2} _ (affinoidSite D hp) (Bridge.inSecond _ _) 1 A y = x :=
  (affinoid_second_bijective D hp 1 A).2 x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. For finite coefficients the
comparison map from étale cohomology of the spectrum to the cohomology of the site `AnalyticEtale`
of the adic spectrum is injective in degree one. -/
theorem affinoidMap_one_injective (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A] :
    Function.Injective (affinoidMap D hp 1 A) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := second_class hp x
  rw [affinoidMap_restrict] at hx
  obtain ⟨S, _, _, _, _, hS, hy⟩ := algebra_kills D hp A y
  obtain ⟨M⟩ := finiteModel_exists D S
  obtain ⟨M₂⟩ := finiteModel_exists D (S ⊗[D.R] S)
  have h := restrictH_one_eq_zero (joinedTerminal D)
    (AnalyticEtale.baseIsTerminal (test_noetherian D)) (algebra_covers hp hS)
    ((Bridge.inSecond _ _).map (left D S S)) ((Bridge.inSecond _ _).map (right D S S))
    (fun _ a b ↦ (joined_product a b).exists) M.model M₂.model (M.sections_bijective A hp).2
    (M₂.sections_bijective A hp).1 y hy hx
  rw [h, map_zero]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. A class of degree one on the site
`AnalyticEtale` with finite coefficients comes from the étale cohomology of the spectrum if it is
killed by the étale space of a finite étale algebra covering the spectrum. -/
theorem affinoidMap_one_of_killed (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A]
    (x : Sheaf.H.{2} ((constantSheaf (AnalyticEtale.topology D.space) Ab₁).obj A) 1) {S : Type}
    [CommRing S] [Algebra D.R S] [Module.Finite D.R S] [Algebra.Etale D.R S]
    (hS : Function.Surjective (sp (algebraMap D.R S))) (M : FiniteModel D S)
    (hx : KilledAt x M.etaleSpace) : ∃ y, affinoidMap D hp 1 A y = x := by
  obtain ⟨M₂⟩ := finiteModel_exists D (S ⊗[D.R] S)
  obtain ⟨M₃⟩ := finiteModel_exists D (S ⊗[D.R] (S ⊗[D.R] S))
  let i := Bridge.inSecond (functionSpace D) (Scheme.Etale.forget (Spec (CommRingCat.of D.R)))
  let p₁ := i.map (left D S S)
  let p₂ := i.map (right D S S)
  let q := i.map (left D S (S ⊗[D.R] S))
  let r := i.map (right D S (S ⊗[D.R] S))
  obtain ⟨a, ha₁, ha₂⟩ := (joined_product (S := S) (T := S) q (r ≫ p₁)).exists
  obtain ⟨b, hb₁, hb₂⟩ := (joined_product (S := S) (T := S) q (r ≫ p₂)).exists
  obtain ⟨r₁, hr₁⟩ := M.map_exists M₂ (Algebra.TensorProduct.includeLeft : S →ₐ[D.R] S ⊗[D.R] S)
  obtain ⟨r₂, hr₂⟩ := M.map_exists M₂ (Algebra.TensorProduct.includeRight : S →ₐ[D.R] S ⊗[D.R] S)
  obtain ⟨y, _, hy⟩ := restrictH_one_exists (joinedTerminal D)
    (AnalyticEtale.baseIsTerminal (test_noetherian D)) (algebra_covers hp hS) p₁ p₂
    (fun _ a b ↦ (joined_product a b).exists)
    (fun _ h h' e e' ↦ (joined_product (h' ≫ p₁) (h' ≫ p₂)).unique ⟨e, e'⟩ ⟨rfl, rfl⟩)
    a r b (ha₁.trans hb₁.symm) ha₂ hb₂.symm
    (fun _ w₁ w₂ w₃ ↦ by
      obtain ⟨k, hk₁, hk₂⟩ := (joined_product (S := S) (T := S) w₂ w₃).exists
      obtain ⟨h, hh₁, hh₂⟩ := (joined_product (S := S) (T := S ⊗[D.R] S) w₁ k).exists
      refine ⟨h, (congrArg (h ≫ ·) ha₁).trans hh₁, (congrArg (h ≫ ·) ha₂).trans ?_, ?_⟩
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p₁) hh₂).trans hk₁)
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p₂) hh₂).trans hk₂))
    M.model M₂.model M₃.model r₁ r₂ hr₁ hr₂ (M₂.sections_bijective A hp).2
    (M₃.sections_bijective A hp).1 x hx
  exact ⟨_, (affinoidMap_restrict D hp 1 A y).trans hy⟩

/-- A class of degree one on the site `AnalyticEtale` is killed by a finite étale algebra if its
torsor has a section over the étale space of a finite étale algebra which covers the spectrum. -/
@[expose] def KilledByAlgebra (D : Test) {A : Ab₁}
    (x : Sheaf.H.{2} ((constantSheaf (AnalyticEtale.topology D.space) Ab₁).obj A) 1) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : Algebra D.R S) (_ : Module.Finite D.R S)
    (_ : Algebra.Etale D.R S) (M : FiniteModel D S),
      Function.Surjective (sp (algebraMap D.R S)) ∧ KilledAt x M.etaleSpace

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The image of the comparison map in
degree one consists of the classes killed by a finite étale algebra. -/
theorem affinoidMap_one_range (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A]
    (x : Sheaf.H.{2} ((constantSheaf (AnalyticEtale.topology D.space) Ab₁).obj A) 1) :
    (∃ y, affinoidMap D hp 1 A y = x) ↔ KilledByAlgebra D x := by
  constructor
  · rintro ⟨y', rfl⟩
    obtain ⟨y, rfl⟩ := second_class hp y'
    obtain ⟨S, _, _, _, _, hS, hy⟩ := algebra_kills D hp A y
    obtain ⟨M⟩ := finiteModel_exists D S
    refine ⟨S, _, _, ‹_›, ‹_›, M, hS, ?_⟩
    rw [affinoidMap_restrict]
    exact (hy.map M.model.map).restrict
  · rintro ⟨S, _, _, _, _, M, hS, hx⟩
    exact affinoidMap_one_of_killed hp A x hS M hx

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The comparison map in degree one
with finite coefficients is bijective exactly if each class on the site `AnalyticEtale` is killed
by a finite étale algebra. -/
theorem affinoidMap_one_bijective_iff (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A] :
    Function.Bijective (affinoidMap D hp 1 A) ↔
      ∀ x : Sheaf.H.{2} ((constantSheaf (AnalyticEtale.topology D.space) Ab₁).obj A) 1,
        KilledByAlgebra D x :=
  ⟨fun h x ↦ (affinoidMap_one_range hp A x).mp (h.2 x),
    fun h ↦ ⟨affinoidMap_one_injective hp A, fun x ↦ (affinoidMap_one_range hp A x).mpr (h x)⟩⟩

end Main

end Masullo.Complete.BettiLattices.FormalGluing
