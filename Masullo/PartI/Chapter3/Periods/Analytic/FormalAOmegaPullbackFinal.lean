module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackFinal_Change
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackFinal_Sections
import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackFinal_Imports

/-!
# Flat change of site for sheafified décalage

Paper: Complete, Theorem I.3.5.3.1, p. 102. BMS Definition 9.1 and the
flat change of topos lemma. We check the actual mate using its universal
property on cohomology, then pass from presheaves to sheaves.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.PullbackFinal

open CategoryTheory CategoryTheory.Limits PullbackClosure
attribute [local instance] HasDerivedCategory.standard

section

variable {C D B : Type*} [Category* C] [Category* D] [Category* B]

/-- Every morphism between values of the functor can be realized on a span
after precomposition with an epimorphism in its image. -/
private def HasSpans (H : C ⥤ D) : Prop :=
  ∀ ⦃X Y : C⦄ (f : H.obj X ⟶ H.obj Y), ∃ (Z : C) (p : Z ⟶ X) (q : Z ⟶ Y),
    Epi (H.map p) ∧ H.map p ≫ f = H.map q

private theorem extend {H : C ⥤ D} (h : HasSpans H) {F G : D ⥤ B}
    [F.PreservesEpimorphisms] (t : ∀ X, F.obj (H.obj X) ⟶ G.obj (H.obj X))
    (ht : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.map (H.map f) ≫ t Y = t X ≫ G.map (H.map f))
    {X Y : C} (f : H.obj X ⟶ H.obj Y) :
    F.map f ≫ t Y = t X ≫ G.map f := by
  obtain ⟨Z, p, q, hp, e⟩ := h f
  rw [← cancel_epi (F.map (H.map p)), ← Category.assoc, ← F.map_comp, e, ht,
    ← Category.assoc, ht, Category.assoc, ← G.map_comp, e]

end

section
open HomologicalComplex

variable {A : Type*} [Category* A] [Abelian A] (i : ℤ)

private def fromCycles {K : CochainComplex A ℤ} {W : A} (f : W ⟶ K.cycles i) :
    (single A (.up ℤ) i).obj W ⟶ K :=
  mkHomFromSingle (f ≫ K.iCycles i) (fun j _ => by
    rw [Category.assoc, iCycles_d, Limits.comp_zero])

private theorem fromCycles_homology {K : CochainComplex A ℤ} {W : A} (f : W ⟶ K.cycles i) :
    (singleObjHomologySelfIso (.up ℤ) i W).inv ≫ homologyMap (fromCycles i f) i =
      f ≫ K.homologyπ i := by
  have h : (singleObjCyclesSelfIso (.up ℤ) i W).inv ≫ cyclesMap (fromCycles i f) i = f := by
    rw [← cancel_mono (K.iCycles i), Category.assoc, cyclesMap_i, ← Category.assoc,
      singleObjCyclesSelfIso_inv_iCycles]
    simp only [fromCycles, mkHomFromSingle_f, Iso.inv_hom_id_assoc]
  rw [← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc, homologyπ_naturality,
    ← Category.assoc, h]

end

section
open DerivedCategory
variable {A : Type*} [Category* A] [Abelian A] (i : ℤ)
    {E : DerivedCategory A ⥤ A} (π : homologyFunctor A i ⟶ E)

private theorem quotientSpans (hπ : ∀ X, Epi (π.app X)) : HasSpans E := by
  intro X Y f
  let K := Q.objPreimage X
  let L := Q.objPreimage Y
  let a : Q.obj K ≅ X := Q.objObjPreimageIso X
  let b : Q.obj L ≅ Y := Q.objObjPreimageIso Y
  let t := (homologyFunctorFactors A i).inv ≫ Functor.whiskerLeft Q π
  have et (M : CochainComplex A ℤ) : Epi (t.app M) := by
    have := hπ (Q.obj M)
    dsimp only [t, NatTrans.comp_app, Functor.whiskerLeft_app]
    infer_instance
  let u := K.homologyπ i ≫ t.app K ≫ E.map a.hom
  let v := L.homologyπ i ≫ t.app L ≫ E.map b.hom
  have : Epi u := by unfold u; infer_instance
  have : Epi v := by unfold v; infer_instance
  let W := pullback (u ≫ f) v
  let p : W ⟶ K.cycles i := pullback.fst _ _
  let q : W ⟶ L.cycles i := pullback.snd _ _
  have : Epi p := by unfold p; infer_instance
  let S := (HomologicalComplex.single A (.up ℤ) i).obj W
  let w := (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) i W).inv ≫ t.app S
  have : Epi w := by unfold w; infer_instance
  have lift {M : CochainComplex A ℤ} {Z : DerivedCategory A}
      (k : W ⟶ M.cycles i) (s : Q.obj M ⟶ Z) :
      w ≫ E.map (Q.map (fromCycles i k) ≫ s) = k ≫ M.homologyπ i ≫ t.app M ≫ E.map s := by
    have e : t.app S ≫ E.map (Q.map (fromCycles i k)) =
        HomologicalComplex.homologyMap (fromCycles i k) i ≫ t.app M :=
      (t.naturality _).symm
    unfold w
    rw [E.map_comp, Category.assoc, ← Category.assoc (t.app S), e,
      Category.assoc, ← Category.assoc, fromCycles_homology, Category.assoc]
  refine ⟨Q.obj S, Q.map (fromCycles i p) ≫ a.hom, Q.map (fromCycles i q) ≫ b.hom, ?_, ?_⟩
  · exact epi_of_epi_fac (lift p a.hom)
  · rw [← cancel_epi w, ← Category.assoc, lift, lift]
    exact (Category.assoc p u f).trans pullback.condition

end

section

variable {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    {L : C ⥤ D} {R : D ⥤ C} {U : A ⥤ B} {V : B ⥤ A}
    {H : C ⥤ A} {I : D ⥤ B} (a : L ⊣ R)
    (l : L ⋙ I ≅ H ⋙ U) (r : R ⋙ H ≅ I ⋙ V)

private def transportedUnit (X : C) : H.obj X ⟶ V.obj (U.obj (H.obj X)) :=
  H.map (a.unit.app X) ≫ r.hom.app (L.obj X) ≫ V.map (l.hom.app X)

private def transportedCounit (Y : D) : U.obj (V.obj (I.obj Y)) ⟶ I.obj Y :=
  U.map (r.inv.app Y) ≫ l.inv.app (R.obj Y) ≫ I.map (a.counit.app Y)

private theorem unitNat (h : HasSpans H) {X Y : C} (f : H.obj X ⟶ H.obj Y) :
    f ≫ transportedUnit a l r Y = transportedUnit a l r X ≫ V.map (U.map f) := by
  refine extend (F := 𝟭 A) (G := U ⋙ V) h (transportedUnit a l r) ?_ f
  intro P Q g
  have h₁ : H.map (R.map (L.map g)) ≫ r.hom.app (L.obj Q) =
      r.hom.app (L.obj P) ≫ V.map (I.map (L.map g)) := r.hom.naturality (L.map g)
  have h₂ : I.map (L.map g) ≫ l.hom.app Q = l.hom.app P ≫ U.map (H.map g) :=
    l.hom.naturality g
  dsimp only [Functor.id_map, Functor.comp_map, transportedUnit]
  rw [← Category.assoc, ← H.map_comp, ← a.unit_naturality, H.map_comp, Category.assoc,
    ← Category.assoc (H.map (R.map _)), h₁]
  simp only [Category.assoc, ← V.map_comp, h₂]

private theorem counitNat [U.PreservesEpimorphisms] [V.PreservesEpimorphisms]
    (h : HasSpans I) {X Y : D} (f : I.obj X ⟶ I.obj Y) :
    U.map (V.map f) ≫ transportedCounit a l r Y = transportedCounit a l r X ≫ f := by
  refine extend (F := V ⋙ U) (G := 𝟭 B) h (transportedCounit a l r) ?_ f
  intro P Q g
  have h₁ : V.map (I.map g) ≫ r.inv.app Q = r.inv.app P ≫ H.map (R.map g) :=
    r.inv.naturality g
  have h₂ : U.map (H.map (R.map g)) ≫ l.inv.app (R.obj Q) =
      l.inv.app (R.obj P) ≫ I.map (L.map (R.map g)) := l.inv.naturality (R.map g)
  dsimp only [Functor.id_map, Functor.comp_map, transportedCounit]
  rw [← Category.assoc, ← U.map_comp, h₁, U.map_comp, Category.assoc,
    ← Category.assoc (U.map (H.map _)), h₂]
  simp only [Category.assoc, ← I.map_comp, a.counit_naturality]

private theorem cancelLeft (X : C) :
    U.map (H.map (a.unit.app X) ≫ r.hom.app (L.obj X)) ≫
      transportedCounit a l r (L.obj X) = l.inv.app X := by
  have e : U.map (H.map (a.unit.app X)) ≫ l.inv.app (R.obj (L.obj X)) =
      l.inv.app X ≫ I.map (L.map (a.unit.app X)) := l.inv.naturality _
  unfold transportedCounit
  rw [U.map_comp, Category.assoc, ← Category.assoc (U.map (r.hom.app _)),
    ← U.map_comp, Iso.hom_inv_id_app, U.map_id, Category.id_comp, ← Category.assoc, e,
    Category.assoc, ← I.map_comp, a.left_triangle_components, I.map_id]
  exact Category.comp_id _

private theorem cancelRight (Y : D) :
    transportedUnit a l r (R.obj Y) ≫ V.map (l.inv.app (R.obj Y) ≫ I.map (a.counit.app Y)) =
      r.hom.app Y := by
  have e : r.hom.app (L.obj (R.obj Y)) ≫ V.map (I.map (a.counit.app Y)) =
      H.map (R.map (a.counit.app Y)) ≫ r.hom.app Y := (r.hom.naturality _).symm
  unfold transportedUnit
  rw [Category.assoc, Category.assoc, ← V.map_comp, Iso.hom_inv_id_app_assoc, e,
    ← Category.assoc, ← H.map_comp, a.right_triangle_components, H.map_id, Category.id_comp]

include l in
/-- Transport the adjunction on the values of the two cohomology functors.
Spans ensure the transported unit and counit are natural for all maps
between these values. -/
private theorem transposeBijective [U.PreservesEpimorphisms] [V.PreservesEpimorphisms]
    (h : HasSpans H) (k : HasSpans I) (X : C) (Y : D) :
    Function.Bijective (fun f : I.obj (L.obj X) ⟶ I.obj Y =>
      H.map (a.unit.app X) ≫ r.hom.app (L.obj X) ≫ V.map f) := by
  let t := fun f : H.obj X ⟶ V.obj (I.obj Y) =>
    l.hom.app X ≫ U.map f ≫ transportedCounit a l r Y
  refine Function.bijective_iff_has_inverse.mpr ⟨t, ?_, ?_⟩
  · intro f
    dsimp only [t]
    rw [← Category.assoc (H.map _), U.map_comp, Category.assoc, counitNat a l r k f,
      ← Category.assoc (U.map _), cancelLeft, Iso.hom_inv_id_app_assoc]
  · intro f
    dsimp only [t]
    have e := unitNat a l r h (X := X) (f ≫ r.inv.app Y)
    unfold transportedCounit
    rw [V.map_comp, ← Category.assoc (U.map f), ← U.map_comp, V.map_comp,
      ← Category.assoc (r.hom.app _), ← Category.assoc, ← Category.assoc]
    change (transportedUnit a l r X ≫ V.map (U.map (f ≫ r.inv.app Y))) ≫ _ = _
    rw [← e, Category.assoc, cancelRight, Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _

end

section
variable {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    {L : C ⥤ D} {R : D ⥤ C} {U : A ⥤ B} {V : B ⥤ A}
    {H : C ⥤ A} {I : D ⥤ B} (a : L ⊣ R) (b : U ⊣ V)
    (l : L ⋙ I ≅ H ⋙ U) (r : R ⋙ H ≅ I ⋙ V)

include l in
private theorem mateAt [U.PreservesEpimorphisms] [V.PreservesEpimorphisms]
    (h : HasSpans H) (k : HasSpans I) (X : C) (m : U.obj (H.obj X) ⟶ I.obj (L.obj X))
    (hm : b.unit.app (H.obj X) ≫ V.map m = H.map (a.unit.app X) ≫ r.hom.app (L.obj X)) :
    IsIso m := by
  have t := transposeBijective a l r h k X (L.obj X)
  let e := b.homEquiv (H.obj X) (I.obj (L.obj X))
  have eq (g : I.obj (L.obj X) ⟶ I.obj (L.obj X)) :
      e (m ≫ g) = H.map (a.unit.app X) ≫ r.hom.app (L.obj X) ≫ V.map g := by
    rw [show e = b.homEquiv _ _ from rfl, b.homEquiv_naturality_right,
      Adjunction.homEquiv_unit, hm, Category.assoc]
  obtain ⟨g, hg⟩ := t.surjective (e (l.inv.app X))
  have hg' := e.injective ((eq g).trans hg)
  have id : m ≫ g ≫ l.hom.app X = 𝟙 _ := by rw [← Category.assoc, hg', Iso.inv_hom_id_app]; rfl
  refine ⟨g ≫ l.hom.app X, id, t.injective ?_⟩
  rw [← eq, ← eq, ← Category.assoc, id, Category.id_comp, Category.comp_id]

end

section
variable {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    {L : C ⥤ D} {R : D ⥤ C} {U : A ⥤ B} {V : B ⥤ A}
    {H : C ⥤ A} {I : D ⥤ B} (a : L ⊣ R) (b : U ⊣ V)
    (l : L ⋙ I ≅ H ⋙ U) (r : R ⋙ H ≅ I ⋙ V)

include a b l r in
private theorem mapMate [U.PreservesEpimorphisms] [V.PreservesEpimorphisms]
    {S : C ⥤ C} {T : D ⥤ D} (e : R ⋙ S ≅ T ⋙ R)
    (d : L ⋙ T ⋙ I ≅ (S ⋙ H) ⋙ U)
    (h : HasSpans H) (k : HasSpans I) (h' : HasSpans (S ⋙ H)) (k' : HasSpans (T ⋙ I))
    (X : C) (f : L.obj (S.obj X) ⟶ T.obj (L.obj X))
    (hf : S.map (a.unit.app X) ≫ e.hom.app (L.obj X) =
      a.unit.app (S.obj X) ≫ R.map f) : IsIso (I.map f) := by
  let m := ((mateEquiv (G := H) (H := I) a b).symm r.hom).app (S.obj X)
  have hm : b.unit.app (H.obj (S.obj X)) ≫ V.map m =
      H.map (a.unit.app (S.obj X)) ≫ r.hom.app (L.obj (S.obj X)) :=
    (unit_mateEquiv_symm (G := H) (H := I) a b r.hom _).symm
  have := mateAt a b l r h k _ m hm
  let t : R ⋙ S ⋙ H ≅ (T ⋙ I) ⋙ V :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e H ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft T r ≪≫ (Functor.associator _ _ _).symm
  have eq : t.hom.app (L.obj X) =
      H.map (e.hom.app (L.obj X)) ≫ r.hom.app (T.obj (L.obj X)) := by
    simp only [t, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.associator_hom_app,
      Category.id_comp, Category.comp_id]
    rfl
  have : IsIso (m ≫ I.map f) := by
    refine mateAt a b d t h' k' X _ ?_
    have n : H.map (R.map f) ≫ r.hom.app (T.obj (L.obj X)) =
        r.hom.app (L.obj (S.obj X)) ≫ V.map (I.map f) := r.hom.naturality f
    dsimp only [Functor.comp_map, Functor.comp_obj]
    rw [V.map_comp, ← Category.assoc, hm, Category.assoc, ← n, eq,
      ← Category.assoc, ← Category.assoc, ← H.map_comp, ← H.map_comp, hf]
  exact IsIso.of_isIso_comp_left m _

end

section
variable {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    {L : C ⥤ D} {U : A ⥤ B} {V : B ⥤ A}
    {H E : C ⥤ A} {I F : D ⥤ B} {σ : 𝟭 A ⟶ 𝟭 A} {τ : 𝟭 B ⟶ 𝟭 B}

private def imageChange [Abelian B] [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]
    (b : U ⊣ V) (s : ∀ Y, V.map (τ.app Y) = σ.app (V.obj Y))
    (l : L ⋙ I ≅ H ⋙ U) (d : CohomologyImage σ H E) (e : CohomologyImage τ I F) :
    L ⋙ F ≅ E ⋙ U := by
  have c (X : A) : U.map (σ.app X) = τ.app (U.obj X) := by
    apply (b.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, s]
    exact (b.unit.naturality (σ.app X)).symm.trans (σ.naturality (b.unit.app X)).symm
  let p := Functor.whiskerLeft L e.quotient
  let j := Functor.whiskerLeft L e.inclusion
  let q := l.hom ≫ Functor.whiskerRight d.quotient U
  let i := Functor.whiskerRight d.inclusion U ≫ l.inv
  have : Epi p := (NatTrans.epi_iff_epi_app _).mpr fun X => e.epi _
  have : Mono j := (NatTrans.mono_iff_mono_app _).mpr fun X => e.mono _
  have : Epi q := (NatTrans.epi_iff_epi_app _).mpr fun X => by
    have := d.epi X
    dsimp only [q, NatTrans.comp_app, Functor.whiskerRight_app]
    infer_instance
  have : Mono i := (NatTrans.mono_iff_mono_app _).mpr fun X => by
    have := d.mono X
    dsimp only [i, NatTrans.comp_app, Functor.whiskerRight_app]
    infer_instance
  have := strongEpi_of_epi p
  have := strongEpi_of_epi q
  have fac : q ≫ i = p ≫ j := by
    apply NatTrans.ext
    funext X
    have n : l.hom.app X ≫ τ.app (U.obj (H.obj X)) =
        τ.app (I.obj (L.obj X)) ≫ l.hom.app X := τ.naturality _
    dsimp only [q, i, p, j, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    rw [Category.assoc, ← Category.assoc (U.map _), ← U.map_comp, d.fac, c,
      ← Category.assoc, n, Category.assoc, Iso.hom_inv_id_app, e.fac]
    exact Category.comp_id _
  exact image.isoStrongEpiMono p j (show p ≫ j = p ≫ j from rfl) ≪≫
    (image.isoStrongEpiMono q i fac).symm

end

section
open DerivedCategory

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (A : Type 1) [CommRing A]
    (x : A) (u : C ⥤ B) [RepresentablyFlat u]

private theorem exactLan :
    PreservesFiniteLimits (u.op.lan : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ (Bᵒᵖ ⥤ ModuleCat.{1} A)) := by
  let U := forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1}
  let R₁ := (Functor.whiskeringRight Cᵒᵖ _ _).obj U
  let R₂ := (Functor.whiskeringRight Bᵒᵖ _ _).obj U
  let : U.PreservesPointwiseLeftKanExtensions u.op := fun _ => by infer_instance
  let : PreservesFiniteLimits (u.op.lan : (Cᵒᵖ ⥤ AddCommGrpCat.{1}) ⥤ Bᵒᵖ ⥤ _) :=
    Stacks.Sites.LowerShriek.preservesFiniteLimits_lan_ab_of_representablyFlat.{1} u
  let : PreservesFiniteLimits (R₁ ⋙ u.op.lan) := comp_preservesFiniteLimits _ _
  let : PreservesFiniteLimits ((u.op.lan : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ (Bᵒᵖ ⥤ ModuleCat.{1} A)) ⋙ R₂) :=
    preservesFiniteLimits_of_natIso (Functor.lanCompIsoOfPreserves U u.op).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ R₂

private theorem reindexMate
    {M : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} A)}
    (a : M ⊣ ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op).mapDerivedCategory)
    (l : ∀ i : ℤ, M ⋙ homologyFunctor (Bᵒᵖ ⥤ ModuleCat.{1} A) i ≅
      homologyFunctor (Cᵒᵖ ⥤ ModuleCat.{1} A) i ⋙
        (u.op.lan : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ (Bᵒᵖ ⥤ ModuleCat.{1} A)))
    (X : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A)) :
    IsIso (((mateEquiv (G := presheafEta C A x) (H := presheafEta B A x) a a).symm
      (presheafEtaReindex A x u).hom).app X) := by
  have := exactLan A u
  apply (DerivedCategory.isIso_iff _ _).mpr
  intro i
  let d := presheafEtaImage C A x i
  let e := presheafEtaImage B A x i
  let b := u.op.lanAdjunction (ModuleCat.{1} A)
  let j := imageChange b (fun _ => rfl) (l i) d e
  exact mapMate a b (l i)
    (((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op).mapDerivedCategoryHomologyIso i)
    (presheafEtaReindex A x u) j
    (quotientSpans i (𝟙 _) (fun _ => by simp only [NatTrans.id_app]; infer_instance))
    (quotientSpans i (𝟙 _) (fun _ => by simp only [NatTrans.id_app]; infer_instance))
    (quotientSpans i d.quotient d.epi) (quotientSpans i e.quotient e.epi) X _
    (unit_mateEquiv_symm (G := presheafEta C A x) (H := presheafEta B A x) a a
      (presheafEtaReindex A x u).hom X)

end

section
variable {P Q C D : Type*} [Category* P] [Category* Q] [Category* C] [Category* D]
    {F : P ⥤ C} {G : Q ⥤ D} {A : C ⥤ P} {B : D ⥤ Q}
    {L : C ⥤ D} {U : D ⥤ C} {M : P ⥤ Q} {R : Q ⥤ P}
    (p : F ⊣ A) (q : G ⊣ B) (u : L ⊣ U) (v : M ⊣ R) (a : U ⋙ A ≅ B ⋙ R)

private theorem squareIso {X : P} {Y : D} (t : L.obj (F.obj X) ⟶ Y)
    (s : G.obj (M.obj X) ⟶ Y)
    (h : p.homEquiv _ _ (u.homEquiv _ _ t) ≫ a.hom.app Y =
      v.homEquiv _ _ (q.homEquiv _ _ s)) :
    IsIso t ↔ IsIso s := by
  let j := (p.comp u).ofNatIsoRight a
  let k := v.comp q
  have e : j.homEquiv _ _ t = k.homEquiv _ _ s := by
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv,
      show k = v.comp q from rfl, Adjunction.comp_homEquiv]
    exact h
  have et : t = (j.leftAdjointUniq k).hom.app X ≫ s := by
    apply (j.homEquiv _ _).injective
    rw [e, j.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app]
    rfl
  rw [et, isIso_comp_left_iff]

private def toSections (X : C) : M.obj (A.obj X) ⟶ B.obj (L.obj X) :=
  (v.homEquiv _ _).symm (A.map (u.unit.app X) ≫ a.hom.app (L.obj X))

private theorem sectionsLocal [IsIso p.counit] [IsIso q.counit] (X : C) :
    IsIso (G.map (toSections u v a X)) := by
  have e := squareIso p q u v a (L.map (p.counit.app X))
    (G.map (toSections u v a X) ≫ q.counit.app (L.obj X))
  have h : IsIso (G.map (toSections u v a X) ≫ q.counit.app (L.obj X)) := by
    refine (e ?_).mp (by infer_instance)
    erw [q.homEquiv_naturality_left, q.homEquiv_unit, q.right_triangle_components,
      Category.comp_id, toSections, Equiv.apply_symm_apply, u.homEquiv_unit,
      u.unit_naturality, p.homEquiv_naturality_right, p.homEquiv_unit,
      p.right_triangle_components, Category.id_comp]
    rfl
  exact IsIso.of_isIso_comp_right _ (q.counit.app (L.obj X))

private theorem transposedMate {S : P ⥤ P} {T : Q ⥤ Q}
    (b : R ⋙ S ≅ T ⋙ R) {X : P} {Y : Q} (g : M.obj X ⟶ Y) :
    v.homEquiv _ _ (((mateEquiv (G := S) (H := T) v v).symm b.hom).app X ≫ T.map g) =
      S.map (v.homEquiv _ _ g) ≫ b.hom.app Y := by
  have n : S.map (R.map g) ≫ b.hom.app Y =
      b.hom.app (M.obj X) ≫ R.map (T.map g) := b.hom.naturality g
  erw [v.homEquiv_naturality_right, v.homEquiv_unit, v.homEquiv_unit,
    ← unit_mateEquiv_symm (G := S) (H := T) v v b.hom, S.map_comp,
    Category.assoc, Category.assoc, n]

private theorem sheafMate [IsIso p.counit] [IsIso q.counit]
    {S : P ⥤ P} {T : Q ⥤ Q} (b : R ⋙ S ≅ T ⋙ R) (X : C)
    (h : IsIso (((mateEquiv (G := S) (H := T) v v).symm b.hom).app (A.obj X)))
    (loc : ∀ ⦃Y Z : Q⦄ (g : Y ⟶ Z), IsIso (G.map g) → IsIso (G.map (T.map g)))
    (t : L.obj (F.obj (S.obj (A.obj X))) ⟶ G.obj (T.obj (B.obj (L.obj X))))
    (ht : u.homEquiv _ _ t =
      F.map (S.map (A.map (u.unit.app X) ≫ a.hom.app (L.obj X)) ≫ b.hom.app (B.obj (L.obj X))) ≫
        ((mateEquiv (G := R) (H := U) q p).symm a.inv).app (T.obj (B.obj (L.obj X)))) :
    IsIso t := by
  let g := toSections u v a X
  let m := ((mateEquiv (G := S) (H := T) v v).symm b.hom).app (A.obj X)
  let Y := T.obj (B.obj (L.obj X))
  have hk : p.homEquiv _ _ (((mateEquiv (G := R) (H := U) q p).symm a.inv).app Y) =
      R.map (q.unit.app Y) ≫ a.inv.app (G.obj Y) :=
    (unit_mateEquiv_symm (G := R) (H := U) q p a.inv Y).symm
  refine (squareIso p q u v a t (G.map (m ≫ T.map g)) ?_).mpr ?_
  · erw [ht, p.homEquiv_naturality_left, hk, Category.assoc, Category.assoc (R.map _), Iso.inv_hom_id_app,
      Category.comp_id, q.homEquiv_unit, q.unit_naturality, v.homEquiv_naturality_right,
      transposedMate v b]
    dsimp only [g, toSections]
    erw [Equiv.apply_symm_apply]
  · have := loc g (sectionsLocal p q u v a X)
    rw [G.map_comp]
    have : IsIso m := h
    infer_instance

end

section
open DerivedCategory Stacks.DerivedFunctor Stacks.Cohomology.SiteCohomologyPresheaf

private def exactRetract {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M]
    [Abelian N] [IsGrothendieckAbelian.{1} M] (F : M ⥤ N) (V : N ⥤ M)
    [F.Additive] [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (e : F ⋙ V ≅ 𝟭 M) :
    totalRightDerived F ⋙ V.mapDerivedCategory ≅ 𝟭 _ := by
  let W := HomotopyCategory.quasiIso M (.up ℤ)
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
  have := Functor.isRightDerivedFunctor_of_inverts W _ (𝟭 M).mapDerivedCategoryFactorsh
  refine Iso.trans ?_ (Functor.mapDerivedCategoryIdIso M)
  refine Functor.rightDerivedNatIso _ _
    (totalRightDerivedCompUnit (homotopyMap F) V.mapDerivedCategory)
    (𝟭 M).mapDerivedCategoryFactorsh.inv W ?_
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ V.mapDerivedCategoryFactorsh ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso e (.up ℤ)) Qh

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (A : Type 1) [CommRing A] (x : A) (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u]

local instance finalGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

private theorem sheafCounit : IsIso (derivedSheafificationAdj J A).counit :=
  (derivedSheafificationAdj J A).isIso_counit_of_iso
    (exactRetract _ _ (asIso (sheafificationAdjunction J (ModuleCat.{1} A)).counit))

private theorem pullFormula (X : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    let a := sectionsReindex J K A u
    let b := presheafEtaReindex A x u
    let F := (presheafToSheaf J (ModuleCat.{1} A)).mapDerivedCategory
    let U := derivedPush J K A u
    let R := ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op).mapDerivedCategory
    let Z := (derivedPull J K A u).obj X
    let Y := (totalRightDerived (sheafToPresheaf K (ModuleCat.{1} A))).obj Z
    let d := (mateEquiv (G := R) (H := U) (derivedSheafificationAdj K A)
      (derivedSheafificationAdj J A)).symm a.inv
    (siteAdjunction J K A u).homEquiv _ _ ((sheafifiedEtaPull J K A x u).app X) =
      F.map ((presheafEta C A x).map
        ((totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A))).map
          ((siteAdjunction J K A u).unit.app X) ≫ a.hom.app Z) ≫ b.hom.app Y) ≫
            d.app ((presheafEta B A x).obj Y) := by
  intro a b F U R Z Y d
  have h := sheafifiedEtaPull_transpose J K A x u (M := X) (𝟙 Z)
  erw [(sheafifiedEta K A x).map_id, Category.comp_id, Adjunction.homEquiv_id, sheafifiedEtaPush_app] at h
  refine h.trans ?_
  dsimp only [sheafifiedEta, Functor.comp_map]
  erw [(presheafEta C A x).map_comp, Category.assoc, ← Category.assoc (F.map _), ← F.map_comp]

/-- Paper: BMS, flat change of topos. The mate of reindexing for the
sheafified diagram construction is invertible on the unbounded derived category. -/
instance sheafifiedEtaPull_isIso : IsIso (sheafifiedEtaPull J K A x u) := by
  have := sheafCounit J A
  have := sheafCounit K A
  have := exactLan A u
  let L := (u.op.lan : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ (Bᵒᵖ ⥤ ModuleCat.{1} A))
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  let v := (u.op.lanAdjunction (ModuleCat.{1} A)).mapDerivedCategory
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun X => ?_
  exact sheafMate (derivedSheafificationAdj J A) (derivedSheafificationAdj K A)
    (siteAdjunction J K A u) v (sectionsReindex J K A u) (presheafEtaReindex A x u) X
    (reindexMate A x u v L.mapDerivedCategoryHomologyIso _)
    (fun _ _ g => presheafEta_localIso A x K g) _ (pullFormula J K A x u X)

/-- Paper: BMS, flat change of topos. Inverse image commutes with Lη
via the comparison used in the pullback of formal AΩ. -/
instance LηPull_isIso : IsIso (LηPull J K A x u) :=
  LηPull_isIso_of J K A x u

end

end Masullo.Foundations.PrismaticSite.AOmega.PullbackFinal
