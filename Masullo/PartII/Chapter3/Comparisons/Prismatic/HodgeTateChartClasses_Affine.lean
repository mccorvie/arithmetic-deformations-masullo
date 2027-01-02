module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartClasses_Reduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Adams
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Diagram

/-!
# The Hodge–Tate cohomology of one affine chart

Complete, Theorem II.3.8.3.1, p. 209. Let `R` be a smooth algebra over `A/I` and let `M` be a
presentation of `R`. The derived reduction modulo `J` of the prismatic cohomology of the Adams
pullback of `Spec R` is computed by the quotient cochains of the Adams diagonal of `M`. In each
degree this gives the classes of `M`. The identification respects arbitrary maps of algebras, with
independent presentations of the source and the target.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Simplicial Opposite
open Masullo.Foundations.PrismaticSite Prismatic FibreEval HodgeTateCup
open SiteSquare HomologicalComplex CechCochains
open Masullo.Foundations.PrismaticSite.SectionModels
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
attribute [local instance] HasDerivedCategory.standard

universe u

local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "df" F:arg => CategoryTheory.Functor.mapDerivedCategory F

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {N : Normalization G} {p : Nat.Primes}

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J

section Source

variable {R : CommAlgCat.{u} (A ⧸ G.I)} (M : Presentation N p R)

/-- A relative Čech–Alexander diagram on the generators of the presentation. -/
def source : MarkedDiagram N M.V p := (resolutions_exist N M.V p).choose

theorem source_isCechAlexander : (source M).IsCechAlexander :=
  (resolutions_exist N M.V p).choose_spec.choose_spec.1

/-- The evaluation of the Čech–Alexander diagram on the Adams diagonal of the presentation. -/
def evaluation : (source M).algebras ⟶ M.D.algebras :=
  (evaluation_existsUnique (source M) M.D (source_isCechAlexander M)).exists.choose

theorem evaluation_isEvaluation : IsEvaluation (F := source M) (D := M.D) (evaluation M) :=
  (evaluation_existsUnique (source M) M.D (source_isCechAlexander M)).exists.choose_spec

theorem evaluation_isIso {F : MarkedDiagram N M.V p} (hF : F.IsCechAlexander)
    {α : F.algebras ⟶ M.D.algebras} (hα : IsEvaluation (F := F) (D := M.D) α) :
    IsIso (realMor (cechLin α)) :=
  realMor_isIso _ (cechLin_quasiIso α (p_comparison F M.D hF M.hD α hα))

theorem realCech_comp {T : Type u} [CommRing T] {L L' L'' : CosimplicialObject (CommAlgCat.{u} T)}
    (d : L ⟶ L') (d' : L' ⟶ L'') :
    realMor (cechLin (d ≫ d')) = realMor (cechLin d) ≫ realMor (cechLin d') :=
  (congrArg realMor (cechLin_comp d d')).trans (realMor_comp _ _)

end Source

section Identity

variable [Fact p.val.Prime] {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
  {g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

theorem covers_id : Covers N p (Spec.map (CommRingCat.ofHom
    (AlgHom.id (A ⧸ G.I) R).toRingHom)) (𝟙 (adamsOver p N g)) := by
  intro n
  have h : Spec.map (CommRingCat.ofHom (AlgHom.id (A ⧸ G.I) R).toRingHom) = 𝟙 _ := Spec.map_id _
  rw [h]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem spec_id : Spec.map (CommRingCat.ofHom (AlgHom.id (A ⧸ G.I) R).toRingHom) ≫ g = g :=
  (congrArg (· ≫ g) (Spec.map_id (CommRingCat.of R))).trans (Category.id_comp g)

/-- An evaluation is a map of marked diagrams over the identity. -/
theorem isRestriction_of_evaluation {F F' : MarkedDiagram N V p} {α : F.algebras ⟶ F'.algebras}
    (h : IsEvaluation (F := F) (D := F') α) : IsRestriction (AlgHom.id (A ⧸ G.I) R) F F' α := by
  refine fun a => ⟨(h a).1.1, fun x => ?_⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((F.point a).mark (pullbackCoordinate G R p x))
  exact (congrArg (cartierMap (α.app a)) hs.symm).trans ((h a).1.2 _ s hs.symm).symm

theorem evaluation_comp {F F' D : MarkedDiagram N V p} {α : F.algebras ⟶ F'.algebras}
    {β : F'.algebras ⟶ D.algebras} (h : IsEvaluation (F := F) (D := F') α)
    (h' : IsEvaluation (F := F') (D := D) β) : IsEvaluation (F := F) (D := D) (α ≫ β) := by
  refine fun a => ⟨⟨fun s => ?_, fun y s hs => ?_⟩, fun i => ?_⟩
  · exact (congrArg (β.app a).hom ((h a).1.1 s)).trans ((h' a).1.1 _)
  · exact (h' a).1.2 y _ ((h a).1.2 y s hs)
  · exact (congrArg (β.app a).hom ((h a).2 i)).trans ((h' a).2 i)

end Identity

section Diagonal

variable [Fact p.val.Prime] {R R' : CommAlgCat.{u} (A ⧸ G.I)} (M : Presentation N p R)
  (M' : Presentation N p R')
  {g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {g' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The derived sections of the Adams pullback of
`Spec R` are the cochains of the Adams diagonal of a presentation. -/
@[expose] def diagonalSections
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g) :
    RGammaDelta (completedBP p N) (adamsOver p N g) ≅ real (cech M.D.algebras) :=
  sourceSections hg (source M) (source_isCechAlexander M) ≪≫
    @asIso _ _ _ _ (realMor (cechLin (evaluation M)))
      (evaluation_isIso M (source_isCechAlexander M) (evaluation_isEvaluation M))

/-- The computation does not depend on the Čech–Alexander diagram through which it is made. -/
theorem diagonalSections_hom
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    {F : MarkedDiagram N M.V p} (hF : F.IsCechAlexander)
    {α : F.algebras ⟶ M.D.algebras} (hα : IsEvaluation (F := F) (D := M.D) α) :
    (diagonalSections M hg).hom = (sourceSections hg F hF).hom ≫ realMor (cechLin α) := by
  obtain ⟨f, hf⟩ := (evaluation_existsUnique (source M) F (source_isCechAlexander M)).exists
  have h := sourceSections_restrict hg hg (AlgHom.id _ R) spec_id covers_id
    (source_isCechAlexander M) hF f (isRestriction_of_evaluation hf)
  rw [deltaPullback_id, Category.id_comp] at h
  have e : evaluation M = f ≫ α :=
    (evaluation_existsUnique (source M) M.D (source_isCechAlexander M)).unique
      (evaluation_isEvaluation M) (evaluation_comp hf hα)
  refine (congrArg (fun k => (sourceSections hg (source M) (source_isCechAlexander M)).hom ≫
    realMor (cechLin k)) e).trans ?_
  refine (congrArg (_ ≫ ·) (realCech_comp f α)).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ realMor (cechLin α)) h.symm

variable {v : adamsOver p N g' ⟶ adamsOver p N g}

/-- Paper: Complete Theorem II.3.7.1.2, p. 204. If the generators are compatible, restriction of
derived sections is given by a map of the two Adams diagonals. -/
theorem diagonalSections_restrict
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (hg' : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R')) = g') (ρ : R →ₐ[A ⧸ G.I] R')
    (w : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ g = g')
    (hv : Covers N p (Spec.map (CommRingCat.ofHom ρ.toRingHom)) v)
    (hρ : ∀ x ∈ M.V.generators, ρ x ∈ M'.V.generators) :
    ∃ (r : adamsPullback G R p →ₐ[C] adamsPullback G R' p) (d : M.D.algebras ⟶ M'.D.algebras),
      Restricts ρ hρ r M.D M'.D d ∧
      deltaPullback (completedBP p N) v ≫ (diagonalSections M' hg').hom =
        (diagonalSections M hg).hom ≫ realMor (cechLin d) := by
  obtain ⟨r, f, d, hr, hf, hd, -, e⟩ := evaluation_restriction ρ hρ (source M) M.D (source M') M'.D
    (source_isCechAlexander M) M.hD (source_isCechAlexander M') M'.hD (evaluation M)
    (evaluation_isEvaluation M) (evaluation M') (evaluation_isEvaluation M')
  refine ⟨r, d, hd, ?_⟩
  have h := sourceSections_restrict hg hg' ρ w hv (source_isCechAlexander M)
    (source_isCechAlexander M') f (isRestriction_of_restricts hr hf)
  let c := (sourceSections hg (source M) (source_isCechAlexander M)).hom
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc c _ _).trans (Eq.trans (congrArg (c ≫ ·) ?_) (Category.assoc c _ _).symm)
  exact (realCech_comp f (evaluation M')).symm.trans
    ((congrArg (fun k => realMor (cechLin k)) e.symm).trans (realCech_comp (evaluation M) d))

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The generator `d_p` stays regular on every term of
the Adams diagonal, because the terms are marked prisms. Hence the derived reduction modulo `J` of
the diagonal cochains is the ordinary quotient term by term. -/
theorem diagonal_reduce_isIso : IsIso (reduceTranspose J M.D.algebras) :=
  reduceTranspose_isIso J M.D.algebras (toCompletedBase G p (N.d p)) (completedBP_ideal p N)
    (isRegular_iff_mem_nonZeroDivisors.mpr (completedBP_regular p N))
    (markedGenerator_regular M.D)

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The derived reduction modulo `J` of the prismatic
cohomology of an affine chart, computed by the quotient cochains of the Adams diagonal. -/
@[expose] def reducedDiagonal
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g) :
    (totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk J)).functor.obj
        (RGammaDelta (completedBP p N) (adamsOver p N g)) ≅
      real (cech (M.D.algebras ⋙ cartierFibre J)) :=
  (totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk J)).functor.mapIso
      (diagonalSections M hg) ≪≫
    @asIso _ _ _ _ (reduceTranspose J M.D.algebras) (diagonal_reduce_isIso M)

theorem reducedDiagonal_hom
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g) : (reducedDiagonal M hg).hom =
    (totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk J)).functor.map
      (diagonalSections M hg).hom ≫ reduceTranspose J M.D.algebras := by rfl

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The computation respects the reduction map from the
prismatic cohomology over `B`: on cochains of the marked diagonal it is the quotient map. -/
theorem reducedDiagonal_unit
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g) :
    (totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk J)).adjunction.unit.app
        (RGammaDelta (completedBP p N) (adamsOver p N g)) ≫
      (df (CechCochains.res (Ideal.Quotient.mk J))).map (reducedDiagonal M hg).hom =
    (diagonalSections M hg).hom ≫
      act (CechCochains.res (Ideal.Quotient.mk J)) (reduceMap J M.D.algebras) := by
  let a := (totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk J)).adjunction
  have h := a.unit.naturality (diagonalSections M hg).hom
  refine (congrArg (_ ≫ ·) ((df (CechCochains.res (Ideal.Quotient.mk J))).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg ((diagonalSections M hg).hom ≫ ·)
    (reduceTranspose_unit J M.D.algebras))

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The cohomology in degree `j` of the derived
reduction modulo `J` of the prismatic cohomology of an affine chart is the module of classes of a
presentation, in the module universe of the site. -/
@[expose] def affineClasses
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g) (j : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)).obj
        ((totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk J)).functor.obj
          (RGammaDelta (completedBP p N) (adamsOver p N g))) ≅
      (ModuleCat.uliftFunctor.{u + 1, u} C).obj (M.classes j) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)).mapIso (reducedDiagonal M hg) ≪≫
    liftedHomology ((affineCochains C).obj (M.D.algebras ⋙ cartierFibre J)) j

theorem affineClasses_hom
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g) (j : ℕ) :
    (affineClasses M hg j).hom =
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)).map (reducedDiagonal M hg).hom ≫
      (liftedHomology ((affineCochains C).obj (M.D.algebras ⋙ cartierFibre J)) j).hom := by rfl

private theorem affineClasses_generators
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (hg' : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R')) = g') (ρ : R →ₐ[A ⧸ G.I] R')
    (w : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ g = g')
    (hv : Covers N p (Spec.map (CommRingCat.ofHom ρ.toRingHom)) v)
    (hρ : ∀ x ∈ M.V.generators, ρ x ∈ M'.V.generators) (j : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)).map
        ((totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk J)).functor.map
          (deltaPullback (completedBP p N) v)) ≫ (affineClasses M' hg' j).hom =
      (affineClasses M hg j).hom ≫
        (ModuleCat.uliftFunctor.{u + 1, u} C).map (M.map M' ρ j) := by
  obtain ⟨r, d, hd, h⟩ := diagonalSections_restrict M M' hg hg' ρ w hv hρ
  let E := (totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk J)).functor
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)
  let d' := Functor.whiskerRight d (cartierFibre J)
  have h₁ : E.map (deltaPullback (completedBP p N) v) ≫ (reducedDiagonal M' hg').hom =
      (reducedDiagonal M hg).hom ≫ realMor (cechLin d') := by
    rw [reducedDiagonal_hom, reducedDiagonal_hom]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((E.map_comp _ _).symm.trans ((congrArg E.map h).trans (E.map_comp _ _)))).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (reduceTranspose_natural J d)).trans (Category.assoc _ _ _).symm)
  have h₂ := liftedHomology_natural ((affineCochains C).map d') j
  rw [affineClasses_hom, affineClasses_hom, M.map_eq M' ρ hρ r d hd j]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((H.map_comp _ _).symm.trans ((congrArg H.map h₁).trans (H.map_comp _ _)))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

private theorem restrict_id (j : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)).map
        ((totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk J)).functor.map
          (deltaPullback (completedBP p N) (𝟙 (adamsOver p N g)))) = 𝟙 _ :=
  let E := (totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk J)).functor
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)
  (congrArg (fun k => H.map (E.map k)) (deltaPullback_id _ _)).trans
    ((congrArg H.map (E.map_id _)).trans (H.map_id _))

private theorem cancel_refinement {K : Type*} [Category* K] {X X' Y Y' Z : K} {t : X ⟶ X'}
    {c : X ⟶ Y} (c' : X' ≅ Y') {q : X' ⟶ Z} [IsIso q] {m : Y ⟶ Y'} {n : Y' ⟶ Z} {k : Y ⟶ Z}
    (h : t ≫ q = c ≫ k) (h' : q = c'.hom ≫ n) (hk : k = m ≫ n) : t ≫ c'.hom = c ≫ m := by
  subst hk
  have : IsIso n := by
    have : IsIso (c'.hom ≫ n) := h' ▸ inferInstance
    exact IsIso.of_isIso_comp_left c'.hom n
  rw [← cancel_mono n, Category.assoc, Category.assoc, ← h', h]

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The identification with the classes of presentations
is natural for every map of smooth algebras. The presentations of the source and of the target are
chosen independently. For the identity of `R` this is independence of the presentation. -/
theorem affineClasses_restrict
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (hg' : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R')) = g') (ρ : R →ₐ[A ⧸ G.I] R')
    (w : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ g = g')
    (hv : Covers N p (Spec.map (CommRingCat.ofHom ρ.toRingHom)) v) (j : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)).map
        ((totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk J)).functor.map
          (deltaPullback (completedBP p N) v)) ≫ (affineClasses M' hg' j).hom =
      (affineClasses M hg j).hom ≫
        (ModuleCat.uliftFunctor.{u + 1, u} C).map (M.map M' ρ j) := by
  obtain ⟨Q, h, h', -⟩ := M.realized M' ρ
  have h₁ := affineClasses_generators M Q hg hg' ρ w hv h j
  have h₂ := affineClasses_generators M' Q hg' hg' (AlgHom.id _ R') spec_id covers_id h' j
  have h₃ := (congrArg (· ≫ (affineClasses Q hg' j).hom) (restrict_id j)).symm.trans h₂
  refine cancel_refinement (affineClasses M' hg' j) h₁ ((Category.id_comp _).symm.trans h₃) ?_
  rw [← CategoryTheory.Functor.map_comp, ← M.map_comp M' Q ρ (AlgHom.id _ R')]
  rfl

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. Two presentations of the same algebra give the same
identification, up to the change of presentation on classes. -/
theorem affineClasses_change
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (M₂ : Presentation N p R) (j : ℕ) :
    (affineClasses M₂ hg j).hom = (affineClasses M hg j).hom ≫
      (ModuleCat.uliftFunctor.{u + 1, u} C).map (M.map M₂ (AlgHom.id _ R) j) := by
  have h := affineClasses_restrict M M₂ hg hg (AlgHom.id _ R) spec_id covers_id j
  exact (Category.id_comp _).symm.trans
    ((congrArg (· ≫ (affineClasses M₂ hg j).hom) (restrict_id j)).symm.trans h)

end Diagonal

end Masullo.ADIV.PrimeComparison.HodgeTateChart
