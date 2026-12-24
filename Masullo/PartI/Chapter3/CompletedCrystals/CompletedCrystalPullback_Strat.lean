module

public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalPullback_Lists
public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Linear

/-! # Fixed-list scalar extension

Comparisons are made before choosing a degreewise extension functor, via the
equivalence with cartesian systems. For a map not preserving the lists, first
adjoin the images to the list at the receiving end.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.Presented
open CategoryTheory ModuleCat Opposite Masullo.ADII.Site Masullo.ADII.Site.Lifting
local notation "Δ" => SimplexCategory

section
variable {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
  {L : ModuleCat.{0} S} {M : ModuleCat.{0} T} {N : ModuleCat.{0} U}

private theorem idChange (L : ModuleCat.{0} S) :
    IsIso (((extendRestrictScalarsAdj (RingHom.id S)).homEquiv L L).symm
      ((restrictScalarsId' (RingHom.id S) rfl).inv.app L)) := by
  have e : ((extendRestrictScalarsAdj (RingHom.id S)).homEquiv L L).symm
      ((restrictScalarsId' (RingHom.id S) rfl).inv.app L) = (extendScalarsId S).hom.app L :=
    (Equiv.symm_apply_eq _).mpr (homEquiv_extendScalarsId L).symm
  rw [e]
  infer_instance

private theorem apply_gen {p : S →+* T} (a : L ⟶ (restrictScalars p).obj M) (x : L) :
    ((extendRestrictScalarsAdj p).homEquiv L M).symm a (gen p x) = a x :=
  congrArg (fun k => k x) (((extendRestrictScalarsAdj p).homEquiv L M).apply_symm_apply a)

private theorem compChange (p : S →+* T) (q : T →+* U)
    (a : L ⟶ (restrictScalars p).obj M) (b : M ⟶ (restrictScalars q).obj N)
    (ha : IsIso (((extendRestrictScalarsAdj p).homEquiv L M).symm a))
    (hb : IsIso (((extendRestrictScalarsAdj q).homEquiv M N).symm b)) :
    IsIso (((extendRestrictScalarsAdj (q.comp p)).homEquiv L N).symm
      (a ≫ (restrictScalars p).map b ≫ (restrictScalarsComp'App p q _ rfl N).inv)) := by
  let e := asIso (((extendRestrictScalarsAdj p).homEquiv L M).symm a)
  let d := asIso (((extendRestrictScalarsAdj q).homEquiv M N).symm b)
  let k := (extendScalarsComp p q).app L ≪≫ (extendScalars q).mapIso e ≪≫ d
  suffices h : ((extendRestrictScalarsAdj (q.comp p)).homEquiv L N).symm
      (a ≫ (restrictScalars p).map b ≫ (restrictScalarsComp'App p q _ rfl N).inv) = k.hom by
    rw [h]
    infer_instance
  refine Step.gen_ext _ fun x => (apply_gen _ x).trans ?_
  have w : ((extendScalarsComp p q).app L).hom (gen (q.comp p) x) = gen q (gen p x) :=
    extendScalarsComp_hom_app_one_tmul p q L x
  have w₁ : e.hom (gen p x) = a x := apply_gen a x
  have w₂ : d.hom (gen q (a x)) = b (a x) := apply_gen b _
  simp only [k, Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply, w]
  exact ((congrArg d.hom (Step.map_gen q e.hom (gen p x))).trans
    ((congrArg (fun z : M => d.hom (gen q z)) w₁).trans w₂)).symm
end

section
variable {C : Type*} [Category* C] {A B D : Cᵒᵖ ⥤ CommRingCat.{0}} {f : A ⟶ B} {g : B ⟶ D}

private def identityExt (A : Cᵒᵖ ⥤ CommRingCat.{0}) : Extension (𝟙 A) where
  push := 𝟭 _
  unit M t := (restrictScalarsId' (RingHom.id _) rfl).inv.app (M.obj.obj t)
  baseChange M t := idChange (M.obj.obj t)
  natural _ _ _ _ _ := rfl
  on_maps _ _ _ := rfl

private def compExt (P : Extension f) (Q : Extension g) : Extension (f ≫ g) where
  push := P.push ⋙ Q.push
  unit M t := P.unit M t ≫ (restrictScalars (f.app t).hom).map (Q.unit _ t) ≫
    (restrictScalarsComp'App (f.app t).hom (g.app t).hom _ rfl _).inv
  baseChange M t := compChange (f.app t).hom (g.app t).hom (P.unit M t) (Q.unit _ t)
    (P.baseChange M t) (Q.baseChange _ t)
  natural M {_ u} a x := (Q.natural _ a _).trans (congrArg (Q.unit _ u) (P.natural M a x))
  on_maps a t x := (Q.on_maps (P.push.map a) t _).trans (congrArg (Q.unit _ t) (P.on_maps a t x))

end

section
variable {A B C : Δ ⥤ CommRingCat.{0}}

private def cancelRight {I J K : Type*} [Category* I] [Category* J] [Category* K]
    (E : J ≌ K) {F G : I ⥤ J} (e : F ⋙ E.functor ≅ G ⋙ E.functor) : F ≅ G :=
  Iso.isoCompInverse (H := E) e ≪≫ Iso.compInverseIso (H := E) (Iso.refl _)

/-- Scalar extension of stratifications along the identity. -/
def stratId (A : Δ ⥤ CommRingCat.{0}) : bc (𝟙 A) ≅ 𝟭 _ :=
  cancelRight (nerveEquiv A) (nerve_bc (u := 𝟙 A) (identityExt (onNerve A)))

/-- Two successive substitutions on stratifications agree with the composite. -/
def stratComp (u : A ⟶ B) (v : B ⟶ C) : bc u ⋙ bc v ≅ bc (u ≫ v) := by
  let P := (exists_extension (Functor.whiskerLeft (opOpEquivalence Δ).functor u)).some
  let Q := (exists_extension (Functor.whiskerLeft (opOpEquivalence Δ).functor v)).some
  exact cancelRight (nerveEquiv C)
    (Functor.isoWhiskerLeft (bc u) (nerve_bc Q) ≪≫
     Functor.isoWhiskerRight (nerve_bc P) Q.push ≪≫
     (nerve_bc (u := u ≫ v) (compExt P Q)).symm)
end

variable {P Q T : Presented}

def pullStratId (P : Presented) : pullStrat (𝟙 P) ≅ 𝟭 _ :=
  eqToIso (congrArg bc (substLimit_id P)) ≪≫ stratId _

def pullStratComp (f : P ⟶ Q) (g : Q ⟶ T) :
    pullStrat f ⋙ pullStrat g ≅ pullStrat (f ≫ g) :=
  stratComp _ _ ≪≫ eqToIso (congrArg bc (substLimit_comp f g).symm)

section
open Masullo.ADII Masullo.ADII.Affine
open scoped Classical

/-- Adjoin the images to a given receiving list. -/
@[expose] def withImages (P Q : Presented) (f : P.ring ⟶ Q.ring) :
    generatingSets Q.ring.obj :=
  ⟨Q.list.val ∪ P.list.val.image f.hom, top_unique (Q.list.property.symm.trans_le
    (Algebra.adjoin_mono (show Q.list.val ⊆ Q.list.val ∪ P.list.val.image f.hom from
      Finset.subset_union_left)))⟩

variable (P Q : Presented) (f : P.ring ⟶ Q.ring)

theorem le_withImages : Q.list ≤ withImages P Q f := Finset.subset_union_left

/-- The substitution on the enlarged list. -/
@[expose] def toImages : P ⟶ (⟨Q.ring, withImages P Q f⟩ : Presented) :=
  ⟨f, fun _ hx => Finset.mem_union_right _ (Finset.mem_image_of_mem f.hom hx)⟩

/-- The old list embeds by an equivalence on stratifications. -/
@[expose] def imagesEquiv :
    Strat (forgetAlg (DV Q.ring Q.list)) ≌ Strat (forgetAlg (DV Q.ring (withImages P Q f))) :=
  let u : Q ⟶ (⟨Q.ring, withImages P Q f⟩ : Presented) :=
    ⟨𝟙 _, fun _ hx => le_withImages P Q f hx⟩
  have : (pullStrat u).IsEquivalence := pullStrat_enlarge Q.ring (le_withImages P Q f)
  (pullStrat u).asEquivalence

/-- Paper: Complete Proposition I.3.4.3.1, pp. 97–98. Pullback with both
lists prescribed, without assuming the receiving list contains all images. -/
@[expose] def pullLists :
    Strat (forgetAlg (DV P.ring P.list)) ⥤ Strat (forgetAlg (DV Q.ring Q.list)) :=
  pullStrat (toImages P Q f) ⋙ (imagesEquiv P Q f).inverse


/-- If the lists already match, pullback agrees with direct scalar extension. -/
def pullLists_compatible (u : P ⟶ Q) :
    pullLists P Q u.base ≅ pullStrat u := by
  let v : Q ⟶ (⟨Q.ring, withImages P Q u.base⟩ : Presented) :=
    ⟨𝟙 _, fun _ hx => le_withImages P Q u.base hx⟩
  have hv : u ≫ v = toImages P Q u.base := Hom.ext (Category.comp_id _)
  have d : pullStrat (toImages P Q u.base) ≅ pullStrat u ⋙ pullStrat v :=
    eqToIso (congrArg pullStrat hv.symm) ≪≫ (pullStratComp u v).symm
  exact Iso.compInverseIso (H := imagesEquiv P Q u.base) (G := pullStrat u) d

private def triangle {I J K L : Type*} [Category* I] [Category* J] [Category* K] [Category* L]
    (H : J ⥤ K) [H.IsEquivalence] (A : I ⥤ K) (B : J ⥤ L) (C : K ⥤ L) (D : I ⥤ L)
    (h : B ≅ H ⋙ C) (k : A ⋙ C ≅ D) : (A ⋙ H.inv) ⋙ B ≅ D :=
  Functor.isoWhiskerLeft (A ⋙ H.inv) h ≪≫
    Functor.isoWhiskerLeft A (Functor.isoWhiskerRight H.asEquivalence.counitIso C) ≪≫ k

/-- The enlargement by the images may be replaced by any larger list. -/
def pullLists_enlarge {V : generatingSets Q.ring.obj} (h : Q.list ≤ V)
    (a : P ⟶ (⟨Q.ring, V⟩ : Presented)) (ha : f = a.base) :
    pullLists P Q f ⋙ pullStrat
      (show Q ⟶ (⟨Q.ring, V⟩ : Presented) from ⟨𝟙 _, fun _ hx => h hx⟩) ≅ pullStrat a := by
  let K : Presented := ⟨Q.ring, withImages P Q f⟩
  let L : Presented := ⟨Q.ring, V⟩
  let u : Q ⟶ K := ⟨𝟙 _, fun _ hx => le_withImages P Q f hx⟩
  let w : Q ⟶ L := ⟨𝟙 _, fun _ hx => h hx⟩
  have h' : withImages P Q f ≤ V := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact h hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [ha]
    exact a.labels _ hy
  let v : K ⟶ L := ⟨𝟙 _, fun _ hx => h' hx⟩
  have hw : w = u ≫ v := Hom.ext (Category.comp_id _).symm
  have hv : toImages P Q f ≫ v = a := Hom.ext ((Category.comp_id _).trans ha)
  have b : pullStrat w ≅ pullStrat u ⋙ pullStrat v :=
    eqToIso (congrArg pullStrat hw) ≪≫ (pullStratComp u v).symm
  have c : pullStrat (toImages P Q f) ⋙ pullStrat v ≅ pullStrat a :=
    pullStratComp (toImages P Q f) v ≪≫ eqToIso (congrArg pullStrat hv)
  have : (pullStrat u).IsEquivalence := pullStrat_enlarge Q.ring (le_withImages P Q f)
  exact triangle (pullStrat u) (pullStrat (toImages P Q f)) (pullStrat w)
    (pullStrat v) (pullStrat a) b c

/-- Identity comparison for unrestricted lists. -/
def pullListsId : pullLists P P (𝟙 _) ≅ 𝟭 _ :=
  pullLists_compatible P P (𝟙 P) ≪≫ pullStratId P

private def pentagon {I J K L M : Type*} [Category* I] [Category* J] [Category* K]
    [Category* L] [Category* M] (A : I ⥤ J) (B : J ⥤ K) (D : I ⥤ K)
    (u : J ⥤ L) (v : K ⥤ M) [v.IsEquivalence] (a : I ⥤ L) (b : L ⥤ M)
    (c₁ : A ⋙ u ≅ a) (c₂ : B ⋙ v ≅ u ⋙ b) (c₃ : D ⋙ v ≅ a ⋙ b) :
    A ⋙ B ≅ D :=
  cancelRight v.asEquivalence (F := A ⋙ B) (G := D)
    (Functor.isoWhiskerLeft A c₂ ≪≫ Functor.isoWhiskerRight c₁ b ≪≫ c₃.symm)

/-- Compare successive pullbacks by enlarging the last list to contain
the images of both preceding lists. -/
def pullListsComp (T : Presented) (g : Q.ring ⟶ T.ring) :
    pullLists P Q f ⋙ pullLists Q T g ≅ pullLists P T (f ≫ g) := by
  let K : Presented := ⟨Q.ring, withImages P Q f⟩
  let L : Presented := ⟨T.ring, withImages K T g⟩
  let u : Q ⟶ K := ⟨𝟙 _, fun _ hx => le_withImages P Q f hx⟩
  let v : T ⟶ L := ⟨𝟙 _, fun _ hx => le_withImages K T g hx⟩
  let a : P ⟶ K := toImages P Q f
  let b : K ⟶ L := toImages K T g
  have c₁ : pullLists P Q f ⋙ pullStrat u ≅ pullStrat a :=
    pullLists_enlarge P Q f (le_withImages P Q f) a rfl
  have c₂ : pullLists Q T g ⋙ pullStrat v ≅ pullStrat (u ≫ b) :=
    pullLists_enlarge Q T g (le_withImages K T g) (u ≫ b) (Category.id_comp _).symm
  have c₃ : pullLists P T (f ≫ g) ⋙ pullStrat v ≅ pullStrat (a ≫ b) :=
    pullLists_enlarge P T _ (le_withImages K T g) (a ≫ b) rfl
  have : (pullStrat v).IsEquivalence := pullStrat_enlarge T.ring (le_withImages K T g)
  exact pentagon (pullLists P Q f) (pullLists Q T g) (pullLists P T (f ≫ g))
    (pullStrat u) (pullStrat v) (pullStrat a) (pullStrat b)
    c₁ (c₂ ≪≫ (pullStratComp u b).symm) (c₃ ≪≫ (pullStratComp a b).symm)
end
end Masullo.Complete.Crystals.Presented
