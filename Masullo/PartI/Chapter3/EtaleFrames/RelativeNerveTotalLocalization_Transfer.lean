module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization_Split

/-!
# Transfer along the split comparison

Paper: HinichDK, §§2.2.4–2.2.5, p. 20. Combine the vertical localization
and the categorical equivalence from the first-vertex model. On the
ordinary side the inverse to the split equivalence takes marked arrows to
arrows isomorphic to marked arrows.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.TotalLoc

open CategoryTheory SSet TauCeti RelativeNerve CategoryOfOperators
open scoped Simplicial

-- The following calculus of equivalences of functors adapts the private
-- lemmas in RelativeNerveLocalization_Tuples to a common source.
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


private theorem transfer {T O : SSet.{u}} [Quasicategory A] [Quasicategory B]
    {W : Set (C _⦋1⦌)} {V : Set (O _⦋1⦌)}
    {i : C ⟶ T} {j : O ⟶ A} {p : T ⟶ B}
    (hi : IsLocalization i ∅) (hj : IsLocalization j V) (hp : IsLocalization (i ≫ p) W)
    (u : O ⟶ T) (v : T ⟶ O)
    (h : Related (u ≫ v) (𝟙 O)) (h' : Related (v ≫ u) (𝟙 T))
    (hu : ∀ w ∈ V, ((Edge.mk' w).map (u ≫ p)).IsEquivalence)
    (hv : ∀ w ∈ W, ((Edge.mk' w).map (i ≫ v ≫ j)).IsEquivalence) :
    IsLocalization (u ≫ p) V := by
  obtain ⟨g,e,he⟩ := hj.exists_factorization_up_to_equivalence (u ≫ p) hu
  obtain ⟨k,d,hd⟩ := hp.exists_factorization_up_to_equivalence (i ≫ v ≫ j) hv
  have a := Related.of_edge e he
  have c : Related (p ≫ k) (v ≫ j) := by
    apply (hi.nonempty_iso_comp_iff _ _).mp
    rw [← Category.assoc]
    exact Related.of_edge d hd
  have hl : Related (g ≫ k) (𝟙 A) := by
    apply (hj.nonempty_iso_comp_iff _ _).mp
    rw [← Category.assoc, Category.comp_id]
    apply (a.post k).trans
    rw [Category.assoc]
    apply (c.pre u).trans
    simpa only [Category.assoc, Category.id_comp] using h.post j
  have hr : Related (k ≫ g) (𝟙 B) := by
    apply (hp.nonempty_iso_comp_iff _ _).mp
    have hr' : Related (p ≫ k ≫ g) p := by
      rw [← Category.assoc]
      apply (c.post g).trans
      rw [Category.assoc]
      apply (a.pre v).trans
      simpa only [Category.assoc, Category.id_comp] using h'.post p
    rw [Category.assoc, Category.comp_id]
    exact hr'.pre i
  exact ((IsLocalization.comp_iff (categorical_of_inverse g k hl hr)).mpr hj).of_isEquivalence e he

end Transfer

section Markings

open SSet.HomotopyCategory

private def toHo (C : Type 1) [Category.{1} C] : C ⥤ (nerve C).HomotopyCategory where
  obj X := SSet.HomotopyCategory.mk (nerveEquiv.symm X)
  map f := homMk (nerve.edgeMk f)
  map_id X := (congrArg homMk (nerve.edgeMk_id X)).trans (homMk_id _)
  map_comp f g := (homMk_comp_homMk ((nerve.nonempty_compStruct_iff f g _).2 rfl).some).symm

private theorem iso_arrow {C : Type 1} [Category.{1} C] {Z : SSet.{1}} [Quasicategory Z]
    (q : nerve C ⟶ Z) {a b : Arrow C} (e : a ≅ b)
    (h : ((nerve.edgeMk b.hom).map q).IsEquivalence) :
    ((nerve.edgeMk a.hom).map q).IsEquivalence := by
  let L := toHo C ⋙ mapHomotopyCategory q
  have ha : IsIso (L.map b.hom) := by
    change IsIso ((mapHomotopyCategory q).map (homMk _))
    erw [mapHomotopyCategory_map_homMk]
    exact h.isIso_homotopyCategoryHomMk
  have hc : IsIso (L.map a.hom) :=
    (Arrow.isIso_iff_isIso_of_isIso (L.mapArrow.mapIso e).hom).mpr ha
  change IsIso ((mapHomotopyCategory q).map (homMk _)) at hc
  erw [mapHomotopyCategory_map_homMk] at hc
  exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 hc

end Markings

open Split
variable (R : Type) [CommRing R]

local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "P" => splitFibres R ⋙ MarkedSSet.forget

private def back : relNerve (P) ⟶ nerve (KFlatOp R) :=
  inv (toRelative R) ≫ nerveMap (toSplit R).inv

private theorem forward_back : Related (viaSplit R ≫ back R) (𝟙 _) := by
  unfold viaSplit back
  rw [Category.assoc, IsIso.hom_inv_id_assoc]
  exact related_nerve (toSplit R).asEquivalence.unitIso.symm

private theorem back_forward : Related (back R ≫ viaSplit R) (𝟙 _) := by
  have h := ((related_nerve (toSplit R).asEquivalence.counitIso).pre
    (inv (toRelative R))).post (toRelative R)
  rw [Category.comp_id, IsIso.inv_hom_id] at h
  unfold viaSplit back
  rw [Category.assoc, ← Category.assoc (nerveMap (toSplit R).inv)]
  rw [Category.assoc] at h
  exact h


private theorem forward_inverts (w : (nerve (KFlatOp R)) _⦋1⦌) (hw : w ∈ operatorMarking R) :
    ((Edge.mk' w).map (viaSplit R ≫ relMap (localizeFibres R))).IsEquivalence := by
  obtain ⟨m,X,Y,f,hf,rfl⟩ := hw
  let t := (Packet.includeTuples R m).map f
  let v : (firstNerve (P)) _⦋1⦌ := ⟨ComposableArrows.mk₁ (𝟙 m),(nerve.edgeMk t).edge⟩
  have hv : v ∈ Descent.markings (splitFibres R) :=
    Descent.mark_fibre _ _ _ ⟨_,_,t,⟨X,Y,f,hf,⟨Iso.refl _⟩⟩,rfl⟩
  have he : (viaSplit R).app _ (nerve.edgeMk ((ι Flat m).map f)).edge =
      (firstComparison (P)).app _ v := by
    unfold viaSplit
    rw [NatTrans.comp_app, types_comp_apply]
    erw [nerveMap_app_mk₁]
    exact (fibre_edge R t).symm
  let : Quasicategory (relNerve (splitFibres R ⋙ functorialLoc)) := totalQuasicategory R
  have h := (Descent.global (splitFibres R)).isEquivalence_map v hv
  exact (Edge.isEquivalence_iff_of_edge_eq
    (e := (Edge.mk' (nerve.edgeMk ((ι Flat m).map f)).edge).map
      (viaSplit R ≫ relMap (localizeFibres R)))
    (e' := (Edge.mk' v).map (firstComparison (P) ≫ relMap (localizeFibres R)))
    (congrArg ((relMap (localizeFibres R)).app _) he)).mpr h

private theorem inv_marked {m : FinPointed.{1}} {X Y : Packet R m} (f : X ⟶ Y)
    (hf : packetQuasiIso R m f) :
    ((nerve.edgeMk ((toSplit R).inv.map ((Grothendieck.ι (splitCat R) m).map f))).map
      (localizeOp R)).IsEquivalence := by
  obtain ⟨A,B,g,hg,⟨e⟩⟩ := hf
  let L : Packet R m ⥤ KFlatOp R := Grothendieck.ι (splitCat R) m ⋙ (toSplit R).inv
  let a := (ι Flat m).map g
  let b : Arrow.mk (L.map f) ≅ Arrow.mk a :=
    L.mapArrow.mapIso e ≪≫
      Arrow.isoOfNatIso (toSplit R).asEquivalence.unitIso.symm (Arrow.mk a)
  apply iso_arrow (localizeOp R) b
  have h := (localizeOp_isLocalization R).isEquivalence_map _
    ⟨m,A,B,g,hg,rfl⟩
  exact (Edge.isEquivalence_iff_of_edge_eq
    (e := (nerve.edgeMk a).map (localizeOp R))
    (e' := (Edge.mk' (nerve.edgeMk a).edge).map (localizeOp R)) rfl).mpr h

private theorem back_inverts (w : (firstNerve (P)) _⦋1⦌)
    (hw : w ∈ Descent.markings (splitFibres R)) :
    ((Edge.mk' w).map (firstComparison (P) ≫ back R ≫ localizeOp R)).IsEquivalence := by
  obtain ⟨m,_,⟨X,Y,f,hf,rfl⟩,rfl⟩ := Descent.marked_edge _ w hw
  let a := (Grothendieck.ι (splitCat R) m).map f
  refine (Edge.isEquivalence_iff_of_edge_eq
    (e' := (nerve.edgeMk ((toSplit R).inv.map a)).map (localizeOp R)) ?_).mpr
    (inv_marked R f hf)
  let z := (nerve.edgeMk a).edge
  have he : (back R).app _ ((toRelative R).app _ z) = (nerve.edgeMk ((toSplit R).inv.map a)).edge := by
    change (toRelative R ≫ back R).app _ z = _
    rw [back, IsIso.hom_inv_id_assoc]
    exact nerveMap_app_mk₁ _ _
  exact congrArg ((localizeOp R).app _)
    ((congrArg ((back R).app _) (fibre_edge R f)).trans he)

/-- Paper: HinichDK, Proposition 2.1.4 and (36)–(37). The canonical
comparison through the split Grothendieck construction is a localization of
the operator nerve at exactly the vertical tuple quasi-isomorphisms. -/
theorem split_isLocalization :
    IsLocalization (splitTotal R) (operatorMarking R) := by
  let : ∀ b, Quasicategory ((P).obj b) := fun b ↦
    inferInstanceAs (Quasicategory (nerve (Packet R b)))
  let : Quasicategory (relNerve (splitFibres R ⋙ functorialLoc)) := totalQuasicategory R
  exact transfer (firstComparison_isLocalization (P)) (localizeOp_isLocalization R)
    (Descent.global (splitFibres R)) (viaSplit R) (back R)
    (forward_back R) (back_forward R) (forward_inverts R) (back_inverts R)

/-- Paper: Complete, Theorem I.1.6.4.3, p. 46. The total comparison
localizes once identified on arrows with its defining packet formula. -/
theorem totalMap_isLocalization (h : ArrowFormula R) :
    IsLocalization (totalMap R) (operatorMarking R) := by
  rw [totalMap_eq, viaSplit_eq R h]
  exact split_isLocalization R

end Masullo.Complete.EInfinity.TotalLoc
