module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Resolution
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections

/-! # Hypercohomology of smooth schemes as a derived right Kan extension

Complete, Part II, §II.3.1.3, p. 176. Smooth affine schemes are dense among smooth schemes of finite
type. So the sections of an injective étale sheaf are determined, with their pullbacks, by the
sections over smooth affine schemes. This identifies the hypercohomology functor of a complex of
étale sheaves with the derived right Kan extension `computesPullback` from smooth algebras.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory Masullo.ADIV
open Masullo.ADII.Scholze (smoothAlgebras)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Density

variable {A : Type} [CommRing A] (G : AllOrders.Prism A)

local notation "B" => ObjectProperty.FullSubcategory (smoothAlgebras (A ⧸ G.I))

private def affinePoint : (B)ᵒᵖ ⥤ SmFT G where
  obj T := ⟨((smoothSpec (A ⧸ G.I)).obj T).obj, ((smoothSpec (A ⧸ G.I)).obj T).property,
    inferInstanceAs (QuasiCompact (Spec.map _))⟩
  map f := ObjectProperty.homMk ((smoothSpec (A ⧸ G.I)).map f).hom
  map_id T := ObjectProperty.hom_ext _ (congrArg (fun t => t.hom) ((smoothSpec _).map_id T))
  map_comp f g := ObjectProperty.hom_ext _
    (congrArg (fun t => t.hom) ((smoothSpec (A ⧸ G.I)).map_comp f g))

/-- Paper: Complete §II.3.1.3, p. 176. The functor `T ↦ Spec T` from smooth algebras to smooth
schemes of finite type. -/
@[expose] def affineFiniteType : SmoothAlg G ⥤ (SmFT G)ᵒᵖ where
  obj T := op ⟨((smoothSpec (A ⧸ G.I)).obj (op T)).obj,
    ((smoothSpec (A ⧸ G.I)).obj (op T)).property, inferInstanceAs (QuasiCompact (Spec.map _))⟩
  map f := Quiver.Hom.op (ObjectProperty.homMk ((smoothSpec (A ⧸ G.I)).map (Quiver.Hom.op f)).hom)
  map_id T := congrArg Quiver.Hom.op (ObjectProperty.hom_ext _
    (congrArg (fun t => t.hom) ((smoothSpec (A ⧸ G.I)).map_id (op T))))
  map_comp f g := congrArg Quiver.Hom.op (ObjectProperty.hom_ext _
    (congrArg (fun t => t.hom) ((smoothSpec (A ⧸ G.I)).map_comp (Quiver.Hom.op g) (Quiver.Hom.op f))))

/-- Paper: Complete §II.3.1.3, p. 176. This is the usual spectrum functor. -/
theorem affineFiniteType_spec : Nonempty (affineFiniteType G ⋙ (smoothFiniteType G).ι.op ≅
    (smoothAlgebras (A ⧸ G.I)).ι ⋙ (algSpec (CommRingCat.of (A ⧸ G.I))).rightOp) :=
  ⟨NatIso.ofComponents (fun T => Iso.op (Over.isoMk (Iso.refl _) (by exact Category.id_comp _)))
    (fun f => by
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      exact (Category.id_comp _).trans (Category.comp_id _).symm)⟩

local notation "incl" => finiteTypeInclusion G
local notation "J" => smoothTopology (A ⧸ G.I)

private theorem incl_full : (incl).Full :=
  ⟨fun f => ⟨ObjectProperty.homMk f.hom, rfl⟩⟩

private theorem incl_faithful : (incl).Faithful :=
  ⟨fun h => ObjectProperty.hom_ext _ (congrArg (fun t => t.hom) h)⟩

attribute [local instance] incl_full incl_faithful

private theorem incl_dense : (incl).IsCoverDense J := by
  have := smoothSpec_dense (A ⧸ G.I)
  constructor
  intro Z
  refine (J).superset_covering ?_ ((smoothSpec (A ⧸ G.I)).is_cover_of_isCoverDense J Z)
  rintro Y f ⟨⟨T, a, b, h⟩⟩
  exact ⟨⟨(affinePoint G).obj T, a, b, h⟩⟩

attribute [local instance] incl_dense

private theorem point_dense : (affinePoint G).IsCoverDense ((incl).inducedTopology J) := by
  have := smoothSpec_dense (A ⧸ G.I)
  constructor
  intro X
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
  refine (J).superset_covering ?_ ((smoothSpec (A ⧸ G.I)).is_cover_of_isCoverDense J ((incl).obj X))
  rintro Y f ⟨⟨T, a, b, h⟩⟩
  exact ⟨(affinePoint G).obj T, (incl).preimage b, a,
    Presieve.in_coverByImage (affinePoint G) _,
    h.symm.trans (congrArg (fun t => a ≫ t) ((incl).map_preimage
      (X := (affinePoint G).obj T) (Y := X) b).symm)⟩

private theorem point_full : (affinePoint G).Full := by
  have := (smoothSpec_fullyFaithful (A ⧸ G.I)).full
  exact ⟨fun {T T'} f => ⟨(smoothSpec (A ⧸ G.I)).preimage (X := T) (Y := T')
      (ObjectProperty.homMk f.hom),
    ObjectProperty.hom_ext _ (congrArg (fun t => t.hom)
      ((smoothSpec (A ⧸ G.I)).map_preimage (X := T) (Y := T') (ObjectProperty.homMk f.hom)))⟩⟩

private theorem point_faithful : (affinePoint G).Faithful := by
  have := (smoothSpec_fullyFaithful (A ⧸ G.I)).faithful
  exact ⟨fun h => (smoothSpec (A ⧸ G.I)).map_injective
    (ObjectProperty.hom_ext _ (congrArg (fun t => t.hom) h))⟩

variable (R : Type) [CommRing R]
local notation "V" => (ModuleCat R : Type 1)

private theorem point_bijective (P : (SmFT G)ᵒᵖ ⥤ V) (S : Sheaf J V) : Function.Bijective
    (fun f : P ⟶ (diagramSections (incl) R).obj S => Functor.whiskerLeft (affineFiniteType G) f) := by
  have := point_dense G
  have := point_full G
  have := point_faithful G
  have hS : Presheaf.IsSheaf ((incl).inducedTopology J) ((diagramSections (incl) R).obj S) :=
    (((incl).sheafPushforwardContinuous V ((incl).inducedTopology J) J).obj S).property
  have h := Functor.whiskerLeft_obj_map_bijective_of_isCoverDense ((incl).inducedTopology J)
    (affinePoint G) P _ hS
  let W := (Functor.whiskeringLeft B (Bᵒᵖᵒᵖ) V).obj (opOpEquivalence B).inverse
  have hW : Function.Bijective (fun f : (affinePoint G).op ⋙ P ⟶
      (affinePoint G).op ⋙ (diagramSections (incl) R).obj S => W.map f) :=
    (Functor.FullyFaithful.ofFullyFaithful W).map_bijective _ _
  exact hW.comp h

/-- Paper: Complete §II.3.1.3, p. 176. The sections of a sheaf over the spectra of smooth
algebras. -/
@[expose] def onAlgebras : Sheaf J V ⥤ (SmoothAlg G ⥤ V) := onBasis (A ⧸ G.I) R

/-- Paper: Complete §II.3.1.3, p. 176. Sections over the spectra of smooth algebras are additive. -/
instance instOnAlgebrasAdditive : (onAlgebras G R).Additive :=
  inferInstanceAs (onBasis (A ⧸ G.I) R).Additive

/-- Paper: Complete §II.3.1.3, p. 176. The sections of a sheaf over the spectra of smooth algebras
are its values on smooth affine schemes. -/
@[expose] def affineSections (S : Sheaf J V) :
    affineFiniteType G ⋙ (diagramSections (incl) R).obj S ⟶ (onAlgebras G R).obj S :=
  𝟙 ((onAlgebras G R).obj S)

/-- Paper: Complete §II.3.1.3, p. 176. The sections of a sheaf over all smooth schemes of finite
type, with their pullbacks, are the right Kan extension of its sections over smooth affine
schemes. -/
theorem affineSections_kan (S : Sheaf J V) :
    ((diagramSections (incl) R).obj S).IsRightKanExtension (affineSections G R S) := by
  have hb (P : (SmFT G)ᵒᵖ ⥤ V) : Function.Bijective (fun f : P ⟶ (diagramSections (incl) R).obj S =>
      Functor.whiskerLeft (affineFiniteType G) f ≫ affineSections G R S) := by
    have h : (fun f : P ⟶ (diagramSections (incl) R).obj S =>
        Functor.whiskerLeft (affineFiniteType G) f ≫ affineSections G R S) =
        fun f => Functor.whiskerLeft (affineFiniteType G) f := funext fun f => Category.comp_id _
    exact h ▸ point_bijective G R P S
  exact ⟨⟨IsTerminal.ofUniqueHom
    (fun E => CostructuredArrow.homMk ((hb E.left).surjective E.hom).choose
      ((hb E.left).surjective E.hom).choose_spec)
    (fun E m => CostructuredArrow.hom_ext _ _ ((hb E.left).injective
      ((CostructuredArrow.w m).trans ((hb E.left).surjective E.hom).choose_spec.symm)))⟩⟩

end Density

section Computation

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (n : DivisorOrder)
  (M : Submonoid (A ⧸ G.J n.val))

local notation "B" => ObjectProperty.FullSubcategory (smoothAlgebras (A ⧸ G.I))
local notation "R" => Coeff n M
local notation "V" => (ModuleCat R : Type 1)
local notation "incl" => finiteTypeInclusion G

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. The hypercohomology functor of the complex of
étale sheaves defined by `P` is the derived right Kan extension of `P` from smooth affine schemes.
So its values and its pullback maps are those determined by `P` on smooth algebras. -/
theorem hypercohomology_computesPullback (P : CochainComplex (B ⥤ V) ℕ)
    (hP : ∀ a, IsAffineAcyclic R (P.homology a)) (H : ℕ → ((SmFT G)ᵒᵖ ⥤ V))
    (hH : ∀ a : ℕ, Nonempty ((hypercohomology (incl) R a).obj
      (natComplex (((sheafOf (A ⧸ G.I) R).mapHomologicalComplex (.up ℕ)).obj P)) ≅ H a)) :
    computesPullback n M (affineFiniteType G) P H := by
  obtain ⟨I, w, u, hw, hI, hu, hI', -⟩ := exists_basisResolution R P hP
  refine ⟨((onAlgebras G R).mapHomologicalComplex (.up ℕ)).obj I, u,
    ((diagramSections (incl) R).mapHomologicalComplex (.up ℕ)).obj I,
    { f := fun a => affineSections G R (I.X a)
      comm' := fun i j _ => (Category.id_comp _).trans (Category.comp_id _).symm },
    hu, hI', fun a => affineSections_kan G R (I.X a), fun a => ?_⟩
  exact ⟨(injective_computes (diagramSections (incl) R) w hw hI a).some.symm ≪≫ (hH a).some⟩

end Computation

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
