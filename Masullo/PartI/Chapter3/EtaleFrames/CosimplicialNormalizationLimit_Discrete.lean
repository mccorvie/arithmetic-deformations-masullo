module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Transport
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraResolution_Realization
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit

/-!
# The underlying diagram of discrete commutative algebras

Paper: Complete I.1.6.4.3, p. 46.
Forgetting the product of the coherent algebra attached to an ordinary algebra gives, as coherent
diagrams, the module of the algebra placed in degree zero. No flatness is assumed.
-/

public section
noncomputable section

open CategoryTheory TauCeti SSet SSet.HomotopyCategory Opposite Simplicial MonoidalCategory
open Masullo.ADII.Affine.DerivedPilot (intoNerve marking)

namespace Masullo.Complete.EInfinity.SectionLimit

open CAlgEndpoint

variable {C E : Type 1} [Category.{0} C] [Category.{0} E] {B : SSet.{1}}

theorem diagram_obj_eq (q : nerve C ⟶ B) (c : C) :
    (diagram q).obj c = HomotopyCategory.mk (q.app (op ⦋0⦌) (nerveEquiv.symm c)) := rfl

theorem diagram_obj_nerveMap (F : E ⥤ C) (q : nerve C ⟶ B) (e : E) :
    (diagram (nerveMap F ≫ q)).obj e = (diagram q).obj (F.obj e) :=
  congrArg (fun x ↦ HomotopyCategory.mk (q.app (op ⦋0⦌) x)) (nerveMap_app_nerveEquiv_symm F e)

theorem isIso_diagram_map (q : nerve C ⟶ B) {X Y : C} (f : X ⟶ Y)
    (h : (Edge.mk' (q.app (op ⦋1⦌) (ComposableArrows.mk₁ f))).IsEquivalence) :
    IsIso ((diagram q).map f) := by
  have : ((nerve.edgeMk f).map q).IsEquivalence := (Edge.isEquivalence_iff_of_edge_eq
    (e := (nerve.edgeMk f).map q) (e' := Edge.mk' (q.app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
      (congrArg (q.app (op ⦋1⦌)) (nerve.edgeMk_edge f))).2 h
  exact this.isIso_homotopyCategoryHomMk

/-- The comparison given by a natural transformation which becomes invertible. Its component at an
object is the class of the component of the transformation. -/
theorem exists_comparison_of_transformation [Quasicategory B] {F G : E ⥤ C} (τ : F ⟶ G)
    (q : nerve C ⟶ B)
    (h : ∀ c, (Edge.mk' (q.app _ (ComposableArrows.mk₁ (τ.app c)))).IsEquivalence) :
    ∃ t, Comparison (nerveMap F ≫ q) (nerveMap G ≫ q) t ∧
      ∀ e : E, t (nerveEquiv.symm e) = eqToHom (diagram_obj_nerveMap F q e) ≫
        (diagram q).map (τ.app e) ≫ eqToHom (diagram_obj_nerveMap G q e).symm := by
  have key (κ : ComposableArrows E 0) :
      track (slide τ ≫ q) κ = q.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app (κ.obj 0))) :=
    (track_comp _ _ _).trans (congrArg _ (track_slide τ κ))
  have h₀ : atEnd 0 _ ≫ slide τ ≫ q = nerveMap F ≫ q := by
    rw [← Category.assoc, atEnd_slide_zero]
  have h₁ : atEnd 1 _ ≫ slide τ ≫ q = nerveMap G ≫ q := by
    rw [← Category.assoc, atEnd_slide_one]
  refine ⟨fun x ↦ homMk (trackEdge (slide τ ≫ q) h₀ h₁ x), ⟨slide τ ≫ q, h₀, h₁,
    fun (κ : ComposableArrows E 0) ↦ ?_, fun _ ↦ rfl⟩, fun e ↦ ?_⟩
  · rw [key κ]
    exact h _
  · refine (homMk_cast (congrArg (q.app (op ⦋0⦌)) (nerveMap_app_nerveEquiv_symm F e).symm)
      (congrArg (q.app (op ⦋0⦌)) (nerveMap_app_nerveEquiv_symm G e).symm)
      ((nerve.edgeMk (τ.app e)).map q) _ ?_).symm
    exact (congrArg (q.app (op ⦋1⦌)) (nerve.edgeMk_edge _)).trans (key (nerveEquiv.symm e)).symm

end Masullo.Complete.EInfinity.SectionLimit

/-- The fibre over the singleton is a quasicategory. -/
theorem Masullo.Complete.EInfinity.TotalLoc.quasicategory_singleton (R : Type) [CommRing R] :
    Quasicategory (fiber (Masullo.Complete.EInfinity.derivedArity R) (FinPointed.mk 1).vertex :
        SSet) := by
  have := Masullo.Complete.EInfinity.derivedArity_symmetricMonoidal R (endpoint R).1 (endpoint R).2
  infer_instance

namespace Masullo.Complete.EInfinity.DiscreteResolution

open CAlgEndpoint SectionLimit HomologicalComplex

attribute [local instance high] resolutionFlatBraided

variable (R : CommRingCat.{0})
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

/-- The augmentation of the K-flat replacement of a K-flat complex. -/
@[expose] def flatCounit : (flatCochains R).ι ⋙ flatReplacement R ⟶ 𝟭 Flat where
  app X := ObjectProperty.homMk ((flatAugmentation R).app X.obj)
  naturality _ _ f := InducedCategory.hom_ext ((flatAugmentation R).naturality f.hom)

theorem isEquivalence_flatCounit (X : Flat) : (Edge.mk' ((onSingleton R).app (op ⦋1⦌)
    (ComposableArrows.mk₁ ((flatCounit R).app X)))).IsEquivalence :=
  (isEquivalence_map_iff _).1 (onSingleton_inverts R _
    ⟨_, _, _, flatAugmentation_quasiIso R X.obj, rfl⟩)

theorem toCAlg_underlying : toCAlg R ≫ TotalLoc.underlying R =
    nerveMap (resolution R ⋙ strictForget R) ≫ onSingleton R :=
  (Category.assoc _ _ _).trans (congrArg (nerveMap (resolution R) ≫ ·)
    (strictToCAlg_forget R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2))

theorem isEquivalence_augmentation (A : CommAlgCat.{0} R) :
    (Edge.mk' ((toSingleton R).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((augmentation R).app A)))).IsEquivalence :=
  (isEquivalence_map_iff _).1 ((toSingleton_localizes R (TotalLoc.endpoint R).2).isEquivalence_map _
    ⟨_, _, _, (HomologicalComplex.mem_quasiIso_iff _).2 (augmentation_quasiIso A), rfl⟩)

theorem diagram_underlying_obj (A : CommAlgCat.{0} R) :
    (diagram (toCAlg R ≫ TotalLoc.underlying R)).obj A =
      (diagram (onSingleton R)).obj ((resolution R).obj A).X := by
  rw [toCAlg_underlying]
  exact diagram_obj_nerveMap _ _ A

theorem diagram_singleton_obj (X : Flat) : (diagram (toSingleton R)).obj X.obj =
    (diagram (onSingleton R)).obj ((flatReplacement R).obj X.obj) :=
  diagram_obj_nerveMap _ _ X.obj

private theorem isIso_cast {E : Type*} [Category* E] {a b b' c d : E} {f : b ⟶ a} {g : b' ⟶ c}
    (hf : IsIso f) (h : b = b') (hg : IsIso g) (h₁ : c = d) :
    IsIso (inv f ≫ eqToHom h ≫ g ≫ eqToHom h₁) := by
  subst h h₁
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  infer_instance

/-- The equivalence from the module of an algebra, in degree zero, to the underlying object of the
coherent algebra. It is the inverse of the augmentation of the K-flat resolution, followed by the
augmentation of the K-flat replacement. -/
@[expose] def underlyingEquivalence (A : CommAlgCat.{0} R) :
    (diagram (toSingleton R)).obj ((degreeZero R).obj ((underlying R).obj A)) ⟶
      (diagram (toCAlg R ≫ TotalLoc.underlying R)).obj A :=
  have := isIso_diagram_map (toSingleton R) _ (isEquivalence_augmentation R A)
  inv ((diagram (toSingleton R)).map ((augmentation R).app A)) ≫
    eqToHom (diagram_singleton_obj R ((resolution R).obj A).X) ≫
      (diagram (onSingleton R)).map ((flatCounit R).app ((resolution R).obj A).X) ≫
        eqToHom (diagram_underlying_obj R A).symm

/-- The augmentations of the replacements of the K-flat resolutions. -/
@[expose] def resolutionCounit : (resolution R ⋙ flatUnderlying R) ⋙ flatReplacement R ⟶
    resolution R ⋙ strictForget R where
  app A := (flatCounit R).app ((resolution R).obj A).X
  naturality _ _ f := (flatCounit R).naturality ((resolution R).map f).hom.hom

theorem isIso_underlyingEquivalence (A : CommAlgCat.{0} R) : IsIso (underlyingEquivalence R A) := by
  have h₁ := isIso_diagram_map (toSingleton R) _ (isEquivalence_augmentation R A)
  have h₂ := isIso_diagram_map (onSingleton R) _
    (isEquivalence_flatCounit R ((resolution R).obj A).X)
  exact isIso_cast h₁ (diagram_singleton_obj R ((resolution R).obj A).X) h₂
    (diagram_underlying_obj R A).symm

private theorem glue {A B : SSet.{1}} [Quasicategory B] {u u' v w w' : A ⟶ B}
    {t₁ : Components u v} {t₂ : Components u' w} (hu : u = u') (hw : w = w')
    (h₁ : Comparison u v t₁) (h₂ : Comparison u' w t₂) : ∃ t, Comparison v w' t ∧
      ∀ x, t₁ x ≫ t x = eqToHom (congrArg (fun f : A ⟶ B ↦ HomotopyCategory.mk (f.app _ x)) hu) ≫
        t₂ x ≫ eqToHom (congrArg (fun f : A ⟶ B ↦ HomotopyCategory.mk (f.app _ x)) hw) := by
  subst hu hw
  obtain ⟨s, hs, hs'⟩ := h₁.symm
  refine ⟨_, hs.trans h₂, fun x ↦ ?_⟩
  rw [← Category.assoc, (hs' x).1, eqToHom_refl, eqToHom_refl, Category.comp_id]

private theorem cast_glue {E : Type*} [Category* E] {a a' b b' c c' d d' e : E} (h₁ : a = a')
    (h₂ : b' = b) (h₃ : a = c) (h₄ : c = c') (h₅ : d' = d) (h₆ : d = e) (h₇ : a' = c')
    (h₈ : d' = e) (f : a' ⟶ b') (hf : IsIso f) (g : c' ⟶ d') {t : b ⟶ e}
    (h : (eqToHom h₁ ≫ f ≫ eqToHom h₂) ≫ t = eqToHom h₃ ≫ (eqToHom h₄ ≫ g ≫ eqToHom h₅) ≫
      eqToHom h₆) : t = eqToHom h₂.symm ≫ inv f ≫ eqToHom h₇ ≫ g ≫ eqToHom h₈ := by
  subst h₁ h₂ h₃ h₄ h₅
  simpa [← cancel_epi f] using h

/-- **The underlying diagram of discrete algebras.** The coherent diagram of underlying objects of
the coherent algebras of all ordinary algebras is equivalent to the diagram of their modules in
degree zero. The components are the equivalences `underlyingEquivalence`. -/
theorem exists_underlying_comparison :
    ∃ t, Comparison (nerveMap (underlying R ⋙ degreeZero R) ≫ toSingleton R)
      (toCAlg R ≫ TotalLoc.underlying R) t ∧
        ∀ A : CommAlgCat.{0} R, t (nerveEquiv.symm A) =
          eqToHom ((diagram_obj_eq (nerveMap (underlying R ⋙ degreeZero R) ≫ toSingleton R)
            A).symm.trans (diagram_obj_nerveMap (underlying R ⋙ degreeZero R) (toSingleton R) A)) ≫
              underlyingEquivalence R A := by
  have := TotalLoc.quasicategory_singleton R
  obtain ⟨t₁, h₁, e₁⟩ := exists_comparison_of_transformation (augmentation R) (toSingleton R)
    (isEquivalence_augmentation R)
  obtain ⟨t₂, h₂, e₂⟩ := exists_comparison_of_transformation (resolutionCounit R) (onSingleton R)
    fun A ↦ isEquivalence_flatCounit R _
  obtain ⟨t, h, e⟩ := glue rfl (toCAlg_underlying R).symm h₁ h₂
  refine ⟨t, h, fun A ↦ ?_⟩
  have := isIso_diagram_map (toSingleton R) _ (isEquivalence_augmentation R A)
  have hA := e (nerveEquiv.symm A)
  rw [e₁, e₂] at hA
  exact cast_glue _ _ _ _ _ _ (diagram_singleton_obj R ((resolution R).obj A).X)
    (diagram_underlying_obj R A).symm _ this _ hA

end Masullo.Complete.EInfinity.DiscreteResolution
