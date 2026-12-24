module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveLocalization_Split

/-!
# Localization on ordinary tuple categories

The equivalence of the split fibre with the tuple category preserves
the markings in both directions. Their hom universes differ, so use
the simplicial maps of the two functors directly. The comparison argument
adapts the resolution argument of DerivedCAlgEndpoint_Operators.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeNerve

open CategoryTheory SSet TauCeti Masullo.ADII.Affine.DerivedPilot
open scoped Simplicial

section Transfer

universe u v
variable {A B C : SSet.{u}}
/-- Equivalence in the functor quasicategory, for the comparison arguments below. -/
private def Related (f g : A ⟶ B) : Prop :=
  Nonempty (SSet.HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm f) ≅
    SSet.HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g))

private theorem Related.of_edge [Quasicategory B] {f g : A ⟶ B}
    (e : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g))
    (he : e.IsEquivalence) : Related f g :=
  SSet.HomotopyCategory.nonempty_iso_mk_iff.mpr ⟨e, he⟩

private theorem Related.edge [Quasicategory B] {f g : A ⟶ B} (h : Related f g) :
    ∃ e : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g),
      e.IsEquivalence :=
  SSet.HomotopyCategory.nonempty_iso_mk_iff.mp h

private theorem Related.trans {f g k : A ⟶ B} (h : Related f g) (h' : Related g k) :
    Related f k := ⟨h.some ≪≫ h'.some⟩

private theorem Related.pre {f g : A ⟶ B} (h : Related f g) (k : C ⟶ A) :
    Related (k ≫ f) (k ≫ g) := by
  have i := (mapHomotopyCategory ((MonoidalClosed.pre k).app B)).mapIso h.some
  simp only [mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm] at i
  exact ⟨i⟩

private theorem Related.post {f g : A ⟶ B} (h : Related f g) (k : B ⟶ C) :
    Related (f ≫ k) (g ≫ k) := by
  have i := (mapHomotopyCategory ((ihom A).map k)).mapIso h.some
  have hv (l : A ⟶ B) : ((ihom A).map k).app _ ((ihomObj₀Equiv _ _).symm l) =
      (ihomObj₀Equiv _ _).symm (l ≫ k) :=
    (Equiv.eq_symm_apply _).2 (by simp)
  simp only [mapHomotopyCategory_obj_mk, hv] at i
  exact ⟨i⟩

private theorem categorical_of_inverse [Quasicategory A] [Quasicategory B]
    (f : A ⟶ B) (g : B ⟶ A) (h : Related (f ≫ g) (𝟙 A)) (h' : Related (g ≫ f) (𝟙 B)) :
    QCat.IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
      (ObjectProperty.homMk f) := by
  let F : (⟨A, inferInstance⟩ : QCat) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk f
  let G : (⟨B, inferInstance⟩ : QCat) ⟶ ⟨A, inferInstance⟩ := ObjectProperty.homMk g
  obtain ⟨a, ha⟩ := h.edge
  obtain ⟨b, hb⟩ := h'.edge
  have i := QCat.nonempty_iso_of_isEquivalence (f := F ≫ G) (g := 𝟙 _) (α := a) ha
  have j := QCat.nonempty_iso_of_isEquivalence (f := G ≫ F) (g := 𝟙 _) (α := b) hb
  exact (QCat.isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit i.some.symm j.some, rfl⟩

private theorem cancel_localization {W : Set (C _⦋1⦌)}
    {i : C ⟶ A} (hi : IsLocalization i W)
    {T : SSet.{u}} {p : T ⟶ B} {u : C ⟶ T} {v : T ⟶ C}
    {g : A ⟶ B} {k : B ⟶ A}
    (hg : Related (i ≫ g) (u ≫ p)) (hk : Related (p ≫ k) (v ≫ i))
    (h : Related (u ≫ v) (𝟙 C)) [Quasicategory A] : Related (g ≫ k) (𝟙 A) := by
  apply (hi.nonempty_iso_comp_iff _ _).mp
  rw [← Category.assoc, Category.comp_id]
  apply (hg.post k).trans
  rw [Category.assoc]
  apply (hk.pre u).trans
  simpa only [Category.assoc, Category.id_comp] using h.post i

private theorem transfer {W : Set (C _⦋1⦌)} {T : SSet.{u}} {V : Set (T _⦋1⦌)}
    {p : T ⟶ B} [Quasicategory B] (hp : IsLocalization p V)
    (u : C ⟶ T) (v : T ⟶ C)
    (hu : ∀ w ∈ W, u.app _ w ∈ V) (hv : ∀ w ∈ V, v.app _ w ∈ W)
    (h : Related (u ≫ v) (𝟙 C)) (h' : Related (v ≫ u) (𝟙 T)) :
    IsLocalization (u ≫ p) W := by
  obtain ⟨Z,i,hZ,hi⟩ := exists_isLocalization _ W
  obtain ⟨g,e,he⟩ := hi.exists_factorization_up_to_equivalence (u ≫ p) fun w hw ↦
    (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' w).map (u ≫ p))
      (e' := (Edge.mk' (u.app _ w)).map p) rfl).2 (hp.isEquivalence_map _ (hu w hw))
  obtain ⟨k,d,hd⟩ := hp.exists_factorization_up_to_equivalence (v ≫ i) fun w hw ↦
    (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' w).map (v ≫ i))
      (e' := (Edge.mk' (v.app _ w)).map i) rfl).2 (hi.isEquivalence_map _ (hv w hw))
  have a := Related.of_edge e he
  have c := Related.of_edge d hd
  have hg := categorical_of_inverse g k (cancel_localization hi a c h)
    (cancel_localization hp c a h')
  exact ((IsLocalization.comp_iff hg).mpr hi).of_isEquivalence e he

private theorem related_nerve {E : Type 1} [Category.{v} E] {U : E ⥤ E} (e : U ≅ 𝟭 E) :
    Related (nerveMap U) (𝟙 (nerve E)) := by
  let a := (ihomEdgeEquiv _ _).symm e.hom.nerveHomotopy
  apply Related.of_edge a
  apply (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2
  intro x
  obtain ⟨X,rfl⟩ := nerveEquiv.symm.surjective x
  refine (Edge.isEquivalence_iff_of_edge_eq (e' := nerve.edgeMk (e.hom.app X)) ?_).mpr
    ((nerve.isEquivalence_edgeMk_iff _).mpr inferInstance)
  unfold a
  erw [ihomEdgeEquiv_symm_map_evalAt_edge, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_lift_const_id, NatTrans.nerveHomotopy_h_app_verticalEdge]

end Transfer

open Packet
variable (R : Type) [CommRing R] (n : FinPointed.{1})
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

/-- Ordinary evaluation, inverse to inclusion up to natural isomorphism. -/
def evaluate : Packet R n ⥤ (Fin n.len → Flat) := (includeTuples R n).asEquivalence.inverse

theorem evaluate_quasiIso {X Y : Packet R n} (f : X ⟶ Y) (hf : packetQuasiIso R n f) :
    tupleQuasiIso R n ((evaluate R n).map f) := by
  obtain ⟨A,B,g,hg,⟨e⟩⟩ := hf
  let a : Arrow.mk ((evaluate R n).map f) ≅ Arrow.mk g :=
    (evaluate R n).mapArrow.mapIso e ≪≫
      Arrow.isoOfNatIso (includeTuples R n).asEquivalence.unitIso.symm (Arrow.mk g)
  intro i
  let H := CategoryTheory.Pi.eval (fun _ : Fin n.len ↦ Flat) i ⋙ (flatCochains R).ι
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (H.mapArrow.mapIso a)).2 (hg i)

/-- The simplicial inclusion, allowing for the change of hom universe. -/
@[expose] def tuples : nerve (Fin n.len → Flat) ⟶ nerve (Packet R n) where
  app _ := ↾fun x ↦ x ⋙ includeTuples R n
  naturality _ _ _ := rfl

private def forgetPacket : nerve (Packet R n) ⟶ nerve (Fin n.len → Flat) where
  app _ := ↾fun x ↦ x ⋙ evaluate R n
  naturality _ _ _ := rfl

/-- The maps on the original tuples, with the prescribed quasi-isomorphisms. -/
theorem tuples_isLocalization :
    IsLocalization (tuples R n ≫ (localizeFibres R).app n) (marking (tupleQuasiIso R n)) := by
  refine transfer (localizeFibres_isLocalization R n) _ (forgetPacket R n) ?_ ?_ ?_ ?_
  · rintro _ ⟨X,Y,f,hf,rfl⟩
    exact ⟨_,_,(includeTuples R n).map f,⟨_,_,f,hf,⟨Iso.refl _⟩⟩,
      ComposableArrows.mk₁_hom ((nerve.edgeMk f).edge ⋙ includeTuples R n)⟩
  · rintro _ ⟨X,Y,f,hf,rfl⟩
    exact ⟨_,_,_,evaluate_quasiIso R n f hf,
      ComposableArrows.mk₁_hom ((nerve.edgeMk f).edge ⋙ evaluate R n)⟩
  · exact related_nerve (includeTuples R n).asEquivalence.unitIso.symm
  · exact related_nerve (includeTuples R n).asEquivalence.counitIso

end Masullo.Complete.EInfinity.RelativeNerve
