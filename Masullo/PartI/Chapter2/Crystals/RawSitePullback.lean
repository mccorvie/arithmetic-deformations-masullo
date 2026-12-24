module

public import Masullo.PartI.Chapter2.Crystals.RawSiteRestriction
public import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Models
public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact
public import Masullo.PartI.Chapter3.QDeRham.CompletedCrisPullback
import Masullo.PartI.Chapter2.Crystals.RawSitePullback_Imports

/-!
# Raw pullback along maps of smooth schemes (Complete I.2.1.2.1, pp. 55–56)

Postcompose the maps from smooth affine tests. On the small representatives this
preserves coordinate rings, finite sets of generators, simplex positions and
precision strictly. The extra names in the test site are removed by an equivalence.

The comparison uses the cone of restrictions of the affine bar. We resolve
coefficients once, before varying the base scheme. The same cone can be
restricted to the joint diagram without assuming descent on that diagram.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.RawSitePullback

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Site.ChartLabels Masullo.Complete.Crystals
  Masullo.Complete.Globalisation PairedSite RawSiteRestriction Descent.SmallCharts

attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
local notation "Sp" => Functor.rightOp (smoothRings.ι.op ⋙ Scheme.Spec)
local notation "U₀" => Descent.SmallCharts.U
local notation "Sources" X => CostructuredArrow U₀ (ObjectProperty.FullSubcategory.obj X)

/-! ## Restriction on the normalized complexes

The comparison must intertwine the given restriction of the site. We
adapt the private construction of the restriction lift in
`RawSiteRestriction` and `PairedSiteNaturalityExact_Comparison`. The two resolutions and the
isomorphism on normalized complexes give one presentation restriction,
with the required maps on global sections and on every finite level.
-/

section
variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  [Abelian A] [Abelian B] [Abelian E] [EnoughInjectives A] [EnoughInjectives B]
  {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {G : A ⥤ E} {G' : B ⥤ E} [G.Additive] [G'.Additive] (α : G ⟶ F ⋙ G')

private def exactComparison (K : CochainComplex.Plus A) :
    G.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ⟶
      G'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K)) :=
  (PairedSite.derivedRestriction α).app _ ≫ G'.rightDerivedFunctorPlus.map ((exactDerivedFac F).hom.app K)

private theorem exactComparison_unit (K : CochainComplex.Plus A) :
    G.rightDerivedFunctorPlusUnit.app K ≫ exactComparison α K =
      DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus α).app K) ≫
        G'.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) := by
  rw [exactComparison, ← Category.assoc, PairedSite.derivedRestriction_unit, Category.assoc, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app]
  erw [G'.rightDerivedFunctorPlus.map_id, Category.comp_id]

private theorem exactComparison_degreeZero (X : A) :
    exactComparison α (ChartSite.inDegreeZero X) ≫ G'.rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (ObjectProperty.homMk
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X) :
        F.mapCochainComplexPlus.obj (ChartSite.inDegreeZero X) ⟶ ChartSite.inDegreeZero (F.obj X))) =
      derivedValue α (F := X) (𝟙 (F.obj X)) := by
  rw [exactComparison, derivedValue, Category.assoc, ← Functor.map_comp]
  dsimp only [PairedSite.restrictDegreeZero]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

private theorem exactComparison_natural {K L : CochainComplex.Plus A} (i : K ⟶ L) :
    G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) ≫ exactComparison α L =
      exactComparison α K ≫ G'.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i)) := by
  have h := (exactDerivedFac F).hom.naturality i
  dsimp only [Functor.comp_map] at h
  rw [exactComparison, exactComparison, ← Category.assoc, (PairedSite.derivedRestriction α).naturality]
  dsimp only [Functor.comp_map]
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]

end

section
universe u v
section
open ChartSite
universe w w'
variable {A₀ : Type u} [CommRing A₀]
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  [EnoughInjectives B] [EnoughInjectives E]
  {S : Type w} {T : Type w'} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
  (P : B ⥤ S ⥤ ModuleCat.{u} A₀) (P' : E ⥤ T ⥤ ModuleCat.{u} A₀)
  [(P ⋙ lim).Additive] [(P' ⋙ lim).Additive] (v : T ⥤ S)
  (F : B ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (η : P ⋙ (Functor.whiskeringLeft _ _ _).obj v ⟶ F ⋙ P')

variable (α : P ⋙ lim ⟶ F ⋙ P' ⋙ lim)

/-- Resolve the source first, then resolve its image under the exact functor.
The composite through that image resolves the target and gives a strictly commuting square. -/
private theorem compatibleResolutions (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
    (k : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj) :
    ∃ (I : CochainComplex.Plus (InjectiveObject B)) (J : CochainComplex.Plus (InjectiveObject E))
      (i : K ⟶ (InjectiveObject.ι B).mapCochainComplexPlus.obj I)
      (j : L ⟶ (InjectiveObject.ι E).mapCochainComplexPlus.obj J)
      (l : F.mapCochainComplexPlus.obj ((InjectiveObject.ι B).mapCochainComplexPlus.obj I) ⟶
        (InjectiveObject.ι E).mapCochainComplexPlus.obj J),
      QuasiIso i.hom ∧ QuasiIso j.hom ∧
        k.hom ≫ j.hom = (F.mapHomologicalComplex _).map i.hom ≫ l.hom := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism B).RightResolution K))
  let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ I := r.w
  have hi : QuasiIso i.hom := r.hw
  obtain ⟨s⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism E).RightResolution (F.mapCochainComplexPlus.obj I)))
  let J := (InjectiveObject.ι E).mapCochainComplexPlus.obj s.X₁
  let l : F.mapCochainComplexPlus.obj I ⟶ J := s.w
  have hl : QuasiIso l.hom := s.hw
  let j : L ⟶ J := ObjectProperty.homMk
    (k.inv ≫ (F.mapHomologicalComplex _).map i.hom ≫ l.hom)
  have hj : QuasiIso j.hom := by
    dsimp only [j, ObjectProperty.homMk_hom]
    infer_instance
  exact ⟨r.X₁, s.X₁, i, j, l, hi, hj, k.hom_inv_id_assoc _⟩

private theorem whisker_square {X Y : B} {X' Y' : E} (f : X ⟶ Y) (g : X' ⟶ Y')
    (i : F.obj X ⟶ X') (j : F.obj Y ⟶ Y') (h : F.map f ≫ j = i ≫ g) :
    Functor.whiskerLeft v (P.map f) ≫ η.app Y ≫ P'.map j =
      (η.app X ≫ P'.map i) ≫ P'.map g := by
  have nat : Functor.whiskerLeft v (P.map f) ≫ η.app Y = η.app X ≫ P'.map (F.map f) :=
    η.naturality f
  rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp, h]

/-- Pass from an isomorphism of complexes after reindexing to a restriction on resolutions. -/
private theorem liftRestriction
    (ha : ∀ X t, α.app X ≫ limit.π (P'.obj (F.obj X)) t =
      limit.π (P.obj X) (v.obj t) ≫ (η.app X).app t) (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
    (k : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj) :
    ∃ t : RestrictionLift P P' v K L, t.pull = exactComparison α K ≫
      (P' ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (ObjectProperty.homMk k.hom)) ∧ ∀ n, t.base n =
      η.app (K.obj.X n) ≫ P'.map (k.hom.f n) := by
  obtain ⟨R, S', i, j, l₀, hi, hj, h⟩ := compatibleResolutions F K L k
  let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj R
  let J := (InjectiveObject.ι E).mapCochainComplexPlus.obj S'
  let l : F.mapCochainComplexPlus.obj I ⟶ J := l₀
  have hi' : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  let a : (P ⋙ lim).mapCochainComplexPlus.obj I ⟶ (P' ⋙ lim).mapCochainComplexPlus.obj J :=
    α.mapCochainComplexPlus.app I ≫ (P' ⋙ lim).mapCochainComplexPlus.map l
  refine ⟨{
    base := fun n => η.app _ ≫ P'.map (k.hom.f n)
    base_chain := fun m n => whisker_square P P' v F η (K.obj.d m n) (L.obj.d m n)
      (k.hom.f m) (k.hom.f n) (k.hom.comm m n).symm
    I := I, J := J, i := i, j := j, qi := hi, qj := hj
    injI := fun n => (R.obj.X n).property
    injJ := fun n => (S'.obj.X n).property
    lift := fun n => η.app _ ≫ P'.map (l.hom.f n)
    chain := fun m n => whisker_square P P' v F η (I.obj.d m n) (J.obj.d m n)
      (l.hom.f m) (l.hom.f n) (l.hom.comm m n).symm
    square := fun n => whisker_square P P' v F η (i.hom.f n) (j.hom.f n)
      (k.hom.f n) (l.hom.f n) (congrArg (fun g => g.f n) h.symm)
    sections := a
    projections := fun n t => ?_
    pull := exactComparison α K ≫ (P' ⋙ lim).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (ObjectProperty.homMk k.hom))
    invertible := inferInstance
    computes := ?_ }, rfl, fun _ => rfl⟩
  · suffices (α.app (I.obj.X n) ≫ lim.map (P'.map (l.hom.f n))) ≫
        limit.π (P'.obj (J.obj.X n)) t = limit.π (P.obj (I.obj.X n)) (v.obj t) ≫
          (η.app _ ≫ P'.map (l.hom.f n)).app t from this
    rw [Category.assoc, limit.map_π, ← Category.assoc, ha, Category.assoc, NatTrans.comp_app]
    rfl
  · have hsq : (ObjectProperty.homMk k.hom : F.mapCochainComplexPlus.obj K ⟶ L) ≫ j =
        F.mapCochainComplexPlus.map i ≫ l := ObjectProperty.hom_ext _ h
    have hn := (P' ⋙ lim).rightDerivedFunctorPlusUnit.naturality l
    dsimp only [Functor.comp_map] at hn
    dsimp only [a]
    rw [Category.assoc (exactComparison α K), ← Functor.map_comp, ← Functor.map_comp,
      hsq, DerivedCategory.Plus.Q.map_comp, Functor.map_comp, ← Category.assoc (exactComparison α K),
      ← exactComparison_natural, Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc,
      exactComparison_unit, Category.assoc, ← hn, DerivedCategory.Plus.Q.map_comp, Category.assoc]

end

section
open ChartSite
variable {C C' : Type} [SmallCategory C] [SmallCategory C']
  (U : C' ⥤ C) (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)

local notation "W" => Functor.prod (Functor.prod U (𝟭 SimplexCategory)) (𝟭 ℕ+ᵒᵈ)
local notation "ModT" => (ModuleCat Habiro : Type 1)

private def preMap : (lim : (C ⥤ ModT) ⥤ ModT) ⟶
    (Functor.whiskeringLeft C' C ModT).obj U ⋙ lim where
  app X := limit.pre X U
  naturality _ _ f := limit.map_pre f U

private theorem extendIso {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (F : B ⥤ E) [F.Additive] (K : CochainComplex B ℕ) (L : CochainComplex E ℕ)
    (p : ∀ n, F.obj (K.X n) ≅ L.X n)
    (hp : ∀ n, (p n).hom ≫ L.d n (n+1) = F.map (K.d n (n+1)) ≫ (p (n+1)).hom) :
    ∃ k : (F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat) ≅
        L.extend ComplexShape.embeddingUpNat,
      ∀ a : ℕ, k.hom.f a ≫ (L.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom =
        F.map (K.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom ≫ (p a).hom := by
  let e := ComplexShape.embeddingUpNat
  let t : ∀ n : ℤ, F.obj ((K.extend e).X n) ≅ (L.extend e).X n := fun n =>
    if h : 0 ≤ n then
      F.mapIso (K.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)) ≪≫ p n.toNat ≪≫
        (L.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)).symm
    else (F.map_isZero (K.isZero_extend_X e n (fun i => by
      simp only [e, ComplexShape.embeddingUpNat_f]; omega))).iso
        (L.isZero_extend_X e n (fun i => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))
  have ht (a : ℕ) : t a = F.mapIso (K.extendXIso e (i := a) rfl) ≪≫ p a ≪≫
      (L.extendXIso e (i := a) rfl).symm := by
    dsimp only [t]
    rw [dite_eq_left (Int.natCast_nonneg a)]
    rfl
  refine ⟨HomologicalComplex.Hom.isoOfComponents t ?_, ?_⟩
  · intro i j hij
    suffices (t i).hom ≫ (L.extend e).d i j =
        F.map ((K.extend e).d i j) ≫ (t j).hom from this
    by_cases h : 0 ≤ i
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨_, (Int.toNat_of_nonneg h).symm⟩
      have hj : j = ((n+1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Eq.symm hij
      erw [hj, ht, ht, K.extend_d_eq e (i := n) (j := n+1) rfl rfl,
        L.extend_d_eq e (i := n) (j := n+1) rfl rfl]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
        Category.assoc, Iso.inv_hom_id_assoc]
      rw [Iso.inv_hom_id_map_assoc, ← Category.assoc (p n).hom, hp, Category.assoc]
    · exact (F.map_isZero (K.isZero_extend_X e i
        (fun a => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))).eq_of_src _ _
  · intro a
    suffices (t a).hom ≫ (L.extendXIso e (i := a) rfl).hom =
        F.map (K.extendXIso e (i := a) rfl).hom ≫ (p a).hom from this
    rw [ht]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

private def curryIso {B E G H₀ : Type*} [Category* B] [Category* E] [Category* G]
    [Category* H₀] (V : B ⥤ E) {P : E × G ⥤ H₀} {Q : B × G ⥤ H₀}
    (f : V.prod (𝟭 G) ⋙ P ≅ Q) : V ⋙ Functor.curry.obj P ≅ Functor.curry.obj Q :=
  NatIso.ofComponents (fun b => NatIso.ofComponents (fun g => f.app (b, g)) (by
    intro x y h
    have he : P.map (Prod.mkHom (V.map (𝟙 b)) h) ≫ f.hom.app (b,y) =
        f.hom.app (b,x) ≫ Q.map (Prod.mkHom (𝟙 b) h) :=
      f.hom.naturality (Prod.mkHom (𝟙 b) h)
    rw [V.map_id] at he
    exact he)) (fun h => NatTrans.ext (funext fun g => f.hom.naturality (Prod.mkHom h (𝟙 g))))

section
variable {A : Type u} [CommRing A]
variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  (U : C' ⥤ C) (M : C ⥤ CosimplicialObject (ModuleCat.{u} A))
  (N : C' ⥤ CosimplicialObject (ModuleCat.{u} A)) (β : U ⋙ M ≅ N)

private def normalizedIso (n : ℕ) :
    U ⋙ (ChartSite.normalizedCochains M).X n ≅ (ChartSite.normalizedCochains N).X n :=
  NatIso.ofComponents (fun c =>
    { hom := ModuleCat.ofHom (((β.hom.app c).app (.mk n)).hom.restrict (normMap_mem _ n))
      inv := ModuleCat.ofHom (((β.inv.app c).app (.mk n)).hom.restrict (normMap_mem _ n))
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (congrArg (fun f => f.app (.mk n)) (β.hom_inv_id_app c)) x.val))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (congrArg (fun f => f.app (.mk n)) (β.inv_hom_id_app c)) x.val)) })
    (fun f => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      (ConcreteCategory.congr_hom (congrArg (fun g => g.app (.mk n)) (β.hom.naturality f)) x.val)))

private theorem normalizedIso_d (n : ℕ) :
    (normalizedIso U M N β n).hom ≫ (ChartSite.normalizedCochains N).d n (n+1) =
      Functor.whiskerLeft U ((ChartSite.normalizedCochains M).d n (n+1)) ≫
        (normalizedIso U M N β (n+1)).hom := by
  dsimp only [ChartSite.normalizedCochains, CochainComplex.of]
  rw [CochainComplex.of_d, CochainComplex.of_d]
  exact NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (normMap_cofaceSum (β.hom.app c) n x.val).symm))

end

/-- Reindexing commutes with completion in precision, normalization and extension by
zero. The resulting cochain isomorphism respects projection to every finite level. -/
private theorem reindexCochains :
    ∃ k : (((Functor.whiskeringLeft C' C ModT).obj U).mapCochainComplexPlus.obj
        (cechDiagram D)).obj ≅ (cechDiagram (W ⋙ D)).obj, ∀ c (a : ℕ) r,
      (k.hom.f a).app c ≫ projectDegree (W ⋙ D) c a r =
        projectDegree D (U.obj c) a r := by
  let F := (Functor.whiskeringLeft C' C ModT).obj U
  let b : U ⋙ completedLevels D ≅ completedLevels (W ⋙ D) :=
    curryIso (P := Functor.curry.obj (levelModules D) ⋙ lim) U (Functor.isoWhiskerRight
      (curryIso (P := levelModules D) (U.prod (𝟭 SimplexCategory)) (Iso.refl (levelModules (W ⋙ D)))) lim)
  obtain ⟨k, hk⟩ := extendIso F (ChartSite.normalizedCochains (completedLevels D))
    (ChartSite.normalizedCochains (completedLevels (W ⋙ D))) (normalizedIso U _ _ b)
    (normalizedIso_d U _ _ b)
  refine ⟨k, fun c a r => ?_⟩
  let x := (ChartSite.normalizedCochains (completedLevels D)).extendXIso ComplexShape.embeddingUpNat
    (i := a) rfl
  let y := (ChartSite.normalizedCochains (completedLevels (W ⋙ D))).extendXIso ComplexShape.embeddingUpNat
    (i := a) rfl
  have ha : (k.hom.f a).app c ≫ y.hom.app c =
      x.hom.app (U.obj c) ≫ (normalizedIso U _ _ b a).hom.app c :=
    congrArg (fun z => z.app c) (hk a)
  let l := (curryIso (P := levelModules D) (U.prod (𝟭 SimplexCategory))
    (Iso.refl (levelModules (W ⋙ D)))).hom.app (c, .mk a)
  let q : ((ChartSite.normalizedCochains (completedLevels D)).X a).obj (U.obj c) ⟶
      ((completedLevels D).obj (U.obj c)).obj (.mk a) := ModuleCat.ofHom (Submodule.subtype _)
  let q' : ((ChartSite.normalizedCochains (completedLevels (W ⋙ D))).X a).obj c ⟶
      ((completedLevels (W ⋙ D)).obj c).obj (.mk a) := ModuleCat.ofHom (Submodule.subtype _)
  have hb : (normalizedIso U _ _ b a).hom.app c ≫ q' = q ≫ lim.map l :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  let p := limit.π ((Functor.curry.obj (levelModules D)).obj (U.obj c, .mk a)) r
  let p' := limit.π ((Functor.curry.obj (levelModules (W ⋙ D))).obj (c, .mk a)) r
  have hl : lim.map l ≫ p' = p := (limit.map_π l r).trans (Category.comp_id _)
  suffices (k.hom.f a).app c ≫ y.hom.app c ≫ q' ≫ p' = x.hom.app (U.obj c) ≫ q ≫ p from this
  erw [← Category.assoc, ha, Category.assoc, ← Category.assoc
    ((normalizedIso U _ _ b a).hom.app c), hb, Category.assoc, hl]
  rfl

private theorem presentationLift :
    ∃ (t : PresentationRestriction D (W ⋙ D))
      (k : (((Functor.whiskeringLeft C' C ModT).obj U).mapCochainComplexPlus.obj
        (cechDiagram D)).obj ≅ (cechDiagram (W ⋙ D)).obj),
      t.site.pull = siteRestriction W D ∧
      t.cech.pull = exactComparison (preMap U) (cechDiagram D) ≫
        (derivedLimit Habiro C').map (DerivedCategory.Plus.Q.map (ObjectProperty.homMk k.hom)) ∧
      ∀ c (a : ℕ) r, (k.hom.f a).app c ≫ projectDegree (W ⋙ D) c a r =
        projectDegree D (U.obj c) a r := by
  let V := PairedSite.reindex W D
  let P := sheafToPresheaf (EtaleChart.topology D) (ModuleCat.{0} Habiro)
  let P' := sheafToPresheaf (EtaleChart.topology (W ⋙ D)) (ModuleCat.{0} Habiro)
  let F := PairedSite.restrictSheaf Habiro W D
  let X := EtaleChart.structureSheaf D
  obtain ⟨s, hs, hb⟩ := liftRestriction P P' V.op F (𝟙 _) (PairedSite.sectionsRestriction (A := Habiro) W D)
    (fun Z t => (limit.pre_π Z.obj V.op t).trans (Category.comp_id _).symm)
    (structureComplex D) (structureComplex (W ⋙ D))
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app X)

  obtain ⟨k, hk⟩ := reindexCochains U D
  obtain ⟨q, hq, hq'⟩ := liftRestriction (𝟭 (C ⥤ ModT)) (𝟭 (C' ⥤ ModT)) U
    ((Functor.whiskeringLeft C' C ModT).obj U) (𝟙 _) (preMap U)
    (fun Z t => (limit.pre_π Z U t).trans (Category.comp_id _).symm)
    (cechDiagram D) (cechDiagram (W ⋙ D)) k

  have heq : s.pull = siteRestriction W D := by
    exact hs.trans (exactComparison_degreeZero (PairedSite.sectionsRestriction (A := Habiro) W D) X)
  refine ⟨{
    U := U, V := V, site := s, cech := q
    w := fun _ => 𝟙 _
    coherent := fun b => (Category.comp_id _).trans (Category.id_comp _).symm
    levels := fun _ => 𝟙 _
    agrees := fun i => ?_
    allDegrees := fun c a r => ?_ }, k, heq, hq, hk⟩
  · have he := hb 0
    dsimp only [Iso.app_hom, NatTrans.id_app] at he
    erw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Category.id_comp] at he
    erw [he, op_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  · erw [hq', NatTrans.id_app, Category.id_comp]
    exact (hk c a r).trans (Category.comp_id _).symm

end

end

section Restriction

open ChartSite
local notation "Lim" I => (lim : (I ⥤ ModH) ⥤ ModH)
local notation "Q₊" => DerivedCategory.Plus.Q

variable {I J : Type} [SmallCategory I] [SmallCategory J] (v : J ⥤ I)

private theorem localized_iso {A : Type*} [Category* A] [Abelian A]
    {K L : CochainComplex.Plus A} (a : K ⟶ L) (ha : QuasiIso a.hom) :
    IsIso ((Q₊).map a) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso A) _ ha

/-- Compute the derived restriction on a complex injective on both diagrams. -/
private theorem on_injectives (L : CochainComplex.Plus (I ⥤ ModH))
    (hi : ∀ n, Injective (L.obj.X n))
    (hj : ∀ n, Injective (v ⋙ L.obj.X n))
    (hp : ∀ n, IsIso (limit.pre (L.obj.X n) v)) :
    IsIso (exactComparison (preMap v) L) := by
  let a := (preMap v).mapCochainComplexPlus.app L
  have ha : IsIso a.hom :=
    @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ hp
  have hu := limit_unit_isIso (Lim I) L hi
  have hv := limit_unit_isIso (Lim J)
    (((Functor.whiskeringLeft J I ModH).obj v).mapCochainComplexPlus.obj L) hj
  apply (isIso_comp_left_iff ((Lim I).rightDerivedFunctorPlusUnit.app L) _).mp
  rw [exactComparison_unit]
  exact IsIso.comp_isIso' (localized_iso a (by infer_instance)) hv

/-- A quasi-isomorphism of whole diagrams also gives a quasi-isomorphism
after restriction. Use naturality before taking any projection to a chart. -/
private theorem on_resolution {K L : CochainComplex.Plus (I ⥤ ModH)}
    (a : K ⟶ L) (ha : QuasiIso a.hom) (hL : IsIso (exactComparison (preMap v) L)) :
    IsIso (exactComparison (preMap v) K) := by
  let b := ((Functor.whiskeringLeft J I ModH).obj v).mapCochainComplexPlus.map a
  have hb : QuasiIso b.hom := (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun j =>
    (HomologicalComplex.quasiIso_iff_evaluation a.hom).mp ha (v.obj j)
  have h₁ := localized_iso a ha
  have h₂ := localized_iso b hb
  have h₃ := (derivedLimit Habiro J).map_isIso ((Q₊).map b)
  apply (isIso_comp_right_iff _ ((derivedLimit Habiro J).map ((Q₊).map b))).mp
  exact (congrArg IsIso (exactComparison_natural (preMap v) a)).mp
    (IsIso.comp_isIso' ((derivedLimit Habiro I).map_isIso ((Q₊).map a)) hL)

local notation "W" => Functor.prod (Functor.prod v (𝟭 SimplexCategory)) (𝟭 ℕ+ᵒᵈ)

/-- Use a single natural comparison on both sites. Its change of normalized
cochains is an isomorphism before taking derived limits. -/
private theorem site_iso (D : (I × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (h : SurjectivePrecision D) (h' : SurjectivePrecision (W ⋙ D))
    (hc : IsIso (exactComparison (preMap v) (cechDiagram D))) :
    IsIso (siteRestriction W D) := by
  obtain ⟨N⟩ := nonempty_naturalComparison
  obtain ⟨t, k, hs, hq, _⟩ := presentationLift v D
  have hk := localized_iso
    (K := ((Functor.whiskeringLeft J I ModH).obj v).mapCochainComplexPlus.obj (cechDiagram D))
    (L := cechDiagram (W ⋙ D)) (ObjectProperty.homMk k.hom)
    (show QuasiIso k.hom by infer_instance)
  have hq' : IsIso t.cech.pull := by
    rw [hq]
    exact IsIso.comp_isIso' hc (@Functor.map_isIso _ _ _ _ _ _ (derivedLimit Habiro J) _ hk)
  rw [← hs]
  apply (isIso_comp_right_iff _ (N.iso _ h').hom).mp
  exact (congrArg IsIso (N.natural D _ h h' t)).mp
    (IsIso.comp_isIso' (N.iso D h).isIso_hom hq')

end Restriction

section Representatives
open ChartSite

variable {I J : Type} [SmallCategory I] [SmallCategory J]

private theorem generators_image {A B : SmoothZ} (e : A ≅ B) (V : generatingSets A.obj) :
    ∃ W : generatingSets B.obj,
      (∀ x ∈ V.val, e.hom.hom x ∈ W.val) ∧ ∀ y ∈ W.val, e.inv.hom y ∈ V.val := by
  classical
  let f := e.hom.hom.hom.toIntAlgHom
  have h (x : A.obj) : e.inv.hom (f x) = x :=
    ConcreteCategory.congr_hom (congrArg (fun g => g.hom) e.hom_inv_id) x
  have hs : Function.Surjective f := fun y =>
    ⟨e.inv.hom y, ConcreteCategory.congr_hom (congrArg (fun g => g.hom) e.inv_hom_id) y⟩
  refine ⟨⟨V.val.image f, ?_⟩, fun _ hx => Finset.mem_image_of_mem f hx, ?_⟩
  · change Algebra.adjoin ℤ (↑(V.val.image f) : Set B.obj) = ⊤
    rw [Finset.coe_image, Algebra.adjoin_image, show Algebra.adjoin ℤ (V.val : Set A.obj) = ⊤
      from V.property, Algebra.map_top, f.range_eq_top]
    exact hs
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (h x).symm ▸ hx

private theorem labels_equivalence (v : J ⥤ I) [v.IsEquivalence] (A : I ⥤ SmoothZ) :
    (labelReindex v A).IsEquivalence where
  faithful := ⟨fun h => Arrow.ext (v.map_injective (congrArg (fun g => g.base) h))⟩
  full := ⟨fun {x y} g => by
    refine ⟨⟨v.preimage g.base, ?_⟩, Arrow.ext (v.map_preimage _)⟩
    erw [Functor.comp_map, v.map_preimage]
    exact g.labels⟩
  essSurj := ⟨fun x => by
    let e := v.objObjPreimageIso x.chart
    obtain ⟨W, h, h'⟩ := generators_image (A.mapIso e.symm) x.generators
    exact ⟨⟨v.objPreimage x.chart, W⟩,
      ⟨⟨⟨e.hom, h'⟩, ⟨e.inv, h⟩, Arrow.ext e.hom_inv_id, Arrow.ext e.inv_hom_id⟩⟩⟩⟩

/-- Changing the small model of the charts is harmless already on normalized
cochains. This step uses no comparison with the affine rule. -/
private theorem equiv_site (v : J ⥤ I) [v.IsEquivalence] (A : I ⥤ SmoothZ)
    {B : J ⥤ SmoothZ} (e : v ⋙ A = B) : IsIso (siteLabelRestriction v A e) := by
  have hv := labels_equivalence v A
  have h' : SurjectivePrecision (towerReindex v A ⋙ chartAlgebras A) := by
    rw [towerReindex_chartAlgebras]
    exact chartAlgebras_surjectivePrecision _
  have hs : IsIso (siteRestriction (towerReindex v A) (chartAlgebras A)) := by
    apply site_iso (labelReindex v A) _ (chartAlgebras_surjectivePrecision A) h'
    let K := cechDiagram (chartAlgebras A)
    obtain ⟨r⟩ := (inferInstance : Nonempty
      ((CochainComplex.Plus.localizerMorphism _).RightResolution K))
    have hi (n) : Injective (((InjectiveObject.ι _).mapCochainComplexPlus.obj r.X₁).obj.X n) :=
      (r.X₁.obj.X n).property
    exact on_resolution _ r.w r.hw (on_injectives _ _ hi
      (fun n => ((labelReindex v A).asEquivalence.toAdjunction.whiskerLeft ModH).map_injective _
        (hi n)) (fun _ => Functor.Initial.limit_pre_isIso _))
  rw [siteLabelRestriction]
  infer_instance

end Representatives

public section
section Pullback

variable (X : SmSch)

/-- Include the representatives with no extra chart names. -/
@[expose] def reps : (Sources X)ᵒᵖ ⥤ tests X :=
  Functor.op (show (Sources X) ⥤ testSources X from {
    obj i := (Sum.inl i : (Sources X) ⊕ (Chart X)ᵒᵖ)
    map f := InducedCategory.homMk f })

/-- The rings on the representatives are pulled back from the small affine category. -/
@[expose] def repRings : (Sources X)ᵒᵖ ⥤ SmoothZ :=
  (CostructuredArrow.proj U₀ X.obj).op ⋙ equiv.leftOp.functor

theorem reps_rings : reps X ⋙ R X = repRings X := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j g
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Restriction to one name for each test. -/
@[expose] def restrictReps : ChartSite.siteCohomology (testDiagram X) ⟶
    ChartSite.siteCohomology (chartAlgebras (repRings X)) :=
  siteLabelRestriction (reps X) (R X) (reps_rings X)

theorem restrictReps_iso : IsIso (restrictReps X) := by
  have hf : (forgetNames X).op.IsEquivalence := (forgetNames X).asEquivalence.op.isEquivalence_functor
  have hr : (reps X ⋙ (forgetNames X).op).IsEquivalence :=
    inferInstanceAs (𝟭 (Sources X)ᵒᵖ).IsEquivalence
  have := @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ (reps X) (forgetNames X).op hf hr
  exact equiv_site (reps X) (R X) (reps_rings X)

variable {X Y : SmSch}

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. Reconstruction: postcompose each
test by the scheme morphism, keeping its small smooth affine source. -/
@[expose] def postTests (f : X ⟶ Y) : tests X ⥤ tests Y :=
  (forgetNames X).op ⋙ (CostructuredArrow.map f.hom).op ⋙ reps Y

theorem postTests_rings (f : X ⟶ Y) : (reps X ⋙ postTests f) ⋙ R Y = repRings X :=
  congrArg (fun t => (CostructuredArrow.map (S := U₀) f.hom).op ⋙ t) (reps_rings Y)

/-- Restriction along a map of tests which preserves the rings on representatives.
Working on representatives avoids transporting a choice of generators along an
isomorphism of coordinate rings. -/
@[expose] def siteRes (v : tests X ⥤ tests Y) (hv : (reps X ⋙ v) ⋙ R Y = repRings X) :
    ChartSite.siteCohomology (testDiagram Y) ⟶ ChartSite.siteCohomology (testDiagram X) :=
  siteLabelRestriction (reps X ⋙ v) (R Y) hv ≫
    @inv _ _ _ _ (restrictReps X) (restrictReps_iso X)

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. Reconstruction: pullback of
raw structure sheaf cohomology by restriction on the smooth affine tests. -/
@[expose] def rawPB (f : X ⟶ Y) : cohomology Y ⟶ cohomology X :=
  @inv _ _ _ _ (restrictTests Y) (tests_iso Y) ≫
    siteRes (postTests f) (postTests_rings f) ≫ restrictTests X

theorem restrictTests_rawPB (f : X ⟶ Y) :
    restrictTests Y ≫ rawPB f =
      siteRes (postTests f) (postTests_rings f) ≫ restrictTests X :=
  @IsIso.hom_inv_id_assoc _ _ _ _ _ (tests_iso Y) _ _

end Pullback
end

/-! ## The specified comparison on labels

We need the quasi-isomorphism for the very map `labelToRule` that commutes
with restriction. We adapt the private normalization and independence
arguments of `PairedSiteNaturalityExact_Comparison` and use the strict
completion comparison before passing to any reduction.
-/

section
open Masullo.ADII.Hab.TaylorNatural
local notation "ForgetH" => (forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) ModH)
local notation "upNat" => ComplexShape.embeddingUpNat
local notation "AltH" => AlgebraicTopology.alternatingCofaceMapComplex ModH

-- The inverse is determined at precision r by the H-coordinate at 3r.
-- Surjectivity uses the positive coordinates of the inverse of GHEquiv.
section StageIso

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) (a : SimplexCategory)

private theorem stage_coord (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) (r : ℕ+) :
    Ideal.Quotient.factor (((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.H_three_le_G r.val)
      ((stageValue R ℓ a x).val (3 * r.val)) =
      limit.π ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a)) (OrderDual.toDual r) x := by
  let n := 3 * r.val
  have hr : r ≤ n.succPNat := by
    change r.val ≤ 3 * r.val + 1
    omega
  obtain ⟨y, hy⟩ := Index.res_surjective _ (levelCoordinate R ℓ a n x)
  have h := ConcreteCategory.congr_hom
    (limit.w ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a))
    (homOfLE hr : OrderDual.toDual n.succPNat ⟶ OrderDual.toDual r)) x
  refine Eq.trans ?_ h
  exact (congrArg (fun z => Ideal.Quotient.factor
      (((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.H_three_le_G r.val)
      (levelResidue R ℓ a n z)) hy.symm).trans
      ((Index.ringMap_precision ℓ a hr y).symm.trans
        (congrArg (Index.ringMap (X := ⟨⟨ℓ, r⟩, a⟩) (Y := towerAt R ℓ a n)
          ⟨⟨𝟙 ℓ, hr⟩, 𝟙 a⟩).hom hy))

private theorem stage_surj (z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.GSystem.limit) :
    ∃ x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a,
      stageValue R ℓ a x = ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.GHEquiv z := by
  let T := (Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a)
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget ModH) (limit.isLimit T))
  let B := ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional
  let s : (T ⋙ forget ModH).sections := by
    refine ⟨fun r => z.val (OrderDual.ofDual r).val, ?_⟩
    intro i j f
    have h : OrderDual.ofDual j ≤ OrderDual.ofDual i := leOfHom f
    refine Eq.trans ?_ (B.GSystem.compat z (show (OrderDual.ofDual j).val ≤
      (OrderDual.ofDual i).val from h))
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val (OrderDual.ofDual i).val)
    exact (congrArg (Index.ringMap (X := ⟨⟨ℓ, OrderDual.ofDual j⟩, a⟩)
      (Y := ⟨⟨ℓ, OrderDual.ofDual i⟩, a⟩) ⟨⟨𝟙 ℓ, h⟩, 𝟙 a⟩).hom hy.symm).trans
        ((Index.ringMap_precision ℓ a h y).trans
          (congrArg (Ideal.Quotient.factor (B.GSystem.anti (show (OrderDual.ofDual j).val ≤ (OrderDual.ofDual i).val from h))) hy))
  refine ⟨e.symm s, Subtype.ext (funext fun n => ?_)⟩
  have h : levelCoordinate R ℓ a n (e.symm s) = z.val (n+1) :=
    congrArg (fun t => t.val (OrderDual.toDual n.succPNat)) (e.apply_symm_apply s)
  refine (congrArg (levelResidue R ℓ a n) h).trans ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val (n+1))
  have hz := (congrArg (Ideal.Quotient.factor (B.GSystem.anti n.le_succ)) hy).trans
    (B.GSystem.compat z n.le_succ)
  exact (congrArg (levelResidue R ℓ a n) hy.symm).trans
    (congrArg (Ideal.quotientMap _ (RingHom.id _)
      (B.G_le_H n)) hz)

private theorem stage_iso : IsIso (chartStageMap R ℓ) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun b => (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · intro x y h
    refine Concrete.limit_ext ((Functor.curry.obj (ChartSite.levelModules
      (chartAlgebras R))).obj (ℓ, b)) x y fun r => ?_
    exact (stage_coord R ℓ b x (OrderDual.ofDual r)).symm.trans
      ((congrArg (fun z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.HSystem.limit => Ideal.Quotient.factor
        (((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.H_three_le_G
          (OrderDual.ofDual r).val) (z.val (3 * (OrderDual.ofDual r).val)))
        (show stageValue R ℓ b x = stageValue R ℓ b y from h)).trans
          (stage_coord R ℓ b y (OrderDual.ofDual r)))
  · intro y
    obtain ⟨z, hz⟩ := ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.GHEquiv.surjective y
    obtain ⟨x, hx⟩ := stage_surj R ℓ b z
    exact ⟨x, hx.trans hz⟩

end StageIso

-- Enumerating a generating set gives a list without repetitions. Its substitution
-- to the set of values is invertible even before totalization.
section Independence

local notation "S" => Polynomial ℤ
local notation "NormH" => Scholze.RelNormalization.functor Habiro
local notation "Tot" => ((NormH) ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)
open scoped Classical

private theorem stage_subst_inverse {n m : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (P : ToricPresentation n T) (Q : ToricPresentation m T)
    (v : Fin n → Fin m) (w : Fin m → Fin n)
    (hv : ∀ i, (AlgHom.id S T) (P.ε (MvPolynomial.X i)) = Q.ε (MvPolynomial.X (v i)))
    (hw : ∀ i, (AlgHom.id S T) (Q.ε (MvPolynomial.X i)) = P.ε (MvPolynomial.X (w i)))
    (h : ∀ i, w (v i) = i) :
    substitution habiroData P Q (AlgHom.id S T) v hv ≫
      substitution habiroData Q P (AlgHom.id S T) w hw = 𝟙 _ := by
  refine NatTrans.ext (funext fun a => ?_)
  obtain ⟨f, hf, ef, af⟩ := substitution_app habiroData P Q _ v hv a
  obtain ⟨g, hg, eg, ag⟩ := substitution_app habiroData Q P _ w hw a
  refine (congrArg₂ (· ≫ ·) af ag).trans ?_
  refine (habiroData.map_eq_comp f g _ hf hg (id_mem_J (P.blocks a.len)) ?_).symm.trans
    (habiroData.map_id _)
  apply presentationMap_ext
  refine RingHom.ext fun x => ?_
  have hc : (g.comp f).toRingHom x = g.toRingHom (f.toRingHom x) := by
    change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
    simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]
  rw [hc, ef, eg]
  let u : Fin ((a.len+1)*n) → Fin ((a.len+1)*m) := fun t =>
    finProdFinEquiv ((finProdFinEquiv.symm t).1, v (finProdFinEquiv.symm t).2)
  let u' : Fin ((a.len+1)*m) → Fin ((a.len+1)*n) := fun t =>
    finProdFinEquiv ((finProdFinEquiv.symm t).1, w (finProdFinEquiv.symm t).2)
  have he : u' ∘ u = id := by
    funext t
    simp only [Function.comp_apply, u, u', Equiv.symm_apply_apply, h, Prod.mk.eta,
      Equiv.apply_symm_apply, id_eq]
  change TauCeti.PreLambdaHom.id _ x = MvPolynomial.rename u' (MvPolynomial.rename u x)
  rw [TauCeti.PreLambdaHom.coe_id, id_eq, MvPolynomial.rename_rename, he, MvPolynomial.rename_id_apply]

private theorem stage_subst_iso (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) (hi : Function.Injective V) :
    IsIso (listToValues A V hV) := by
  let W := listValues A V hV
  let v := listValueIndex A V hV
  have val (i : Fin n) : (W.val.equivFin.symm (v i)).val = V i :=
    congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)
  have bij : Function.Bijective v := by
    refine ⟨fun i j e => hi ((val i).symm.trans
      ((congrArg (fun k => (W.val.equivFin.symm k).val) e).trans (val j))), fun j => ?_⟩
    have hj : (W.val.equivFin.symm j).val ∈ Finset.univ.image V := by
      rw [← listValues_val A V hV]
      exact (W.val.equivFin.symm j).property
    obtain ⟨i, -, he⟩ := Finset.mem_image.mp hj
    exact ⟨i, W.val.equivFin.symm.injective (Subtype.ext ((val i).trans he))⟩
  let e := Equiv.ofBijective v bij
  let P := listPresentation A V hV
  let Q := stage A W
  have hv := listValueIndex_eval A V hV
  have hw (j) : (AlgHom.id S _) (Q.ε (MvPolynomial.X j)) = P.ε (MvPolynomial.X (e.symm j)) :=
    (congrArg (fun k => Q.ε (MvPolynomial.X k)) (e.apply_symm_apply j).symm).trans
      (hv (e.symm j)).symm
  exact ⟨substitution habiroData Q P (AlgHom.id S _) e.symm hw,
    stage_subst_inverse P Q v e.symm hv hw e.symm_apply_apply,
    stage_subst_inverse Q P e.symm v hw hv e.apply_symm_apply⟩

private theorem stage_independent (A : SmoothZ) (W : generatingSets A.obj) :
    IsIso ((Tot).map (Functor.whiskerRight (colimit.ι (stages habiroData A) W) ForgetH) ≫
      cyclotomicCompletionUnit.app ((Tot).obj (cosimplicialModule habiroData A)) ≫
      cyclotomicCompletionFunctor.map (normalizedCommonInclusion A)) := by
  let V : Fin W.val.card → A.obj := fun i => (W.val.equivFin.symm i).val
  have hr : Set.range V = (W.val : Set A.obj) := by
    ext x
    exact ⟨by rintro ⟨i, rfl⟩; exact (W.val.equivFin.symm i).property,
      fun hx => ⟨W.val.equivFin ⟨x, hx⟩, congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)⟩⟩
  have hV : Algebra.adjoin ℤ (Set.range V) = ⊤ := by rw [hr]; exact W.property
  have he : listValues A V hV = W := by
    refine Subtype.ext ?_
    rw [listValues_val]
    exact Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hr])
  have hi := stage_subst_iso A V hV (Subtype.val_injective.comp W.val.equivFin.symm.injective)
  have h := isIso_listToHabiro A V hV
  rw [listToHabiro, Functor.whiskerRight_comp, Functor.map_comp] at h
  have hi' : IsIso ((Tot).map (Functor.whiskerRight (listToValues A V hV) ForgetH)) :=
    (Tot).map_isIso _
  have h' := (isIso_comp_left_iff ((Tot).map (Functor.whiskerRight (listToValues A V hV) ForgetH))
    (_ ≫ _)).mp ((congrArg IsIso (Category.assoc _ _ _)).mp h)
  rw [← he]
  exact h'

end Independence

section Normalization

open Scholze.RelNormalization

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R)

private def stage_term (M : CosimplicialObject ModH) (a : ℕ) :
    ModuleCat.of Habiro (ChartSite.cosimplicialNormSubmodule M a) ≅ (complex M).X a := by
  cases a <;> exact Iso.refl _

private theorem stage_term_spec (M : CosimplicialObject ModH) (a : ℕ) :
    (stage_term M a).hom ≫ (inclusion M).f a = normalizedIncl M a := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine (inclusion_apply M a ((stage_term M a).hom x)).trans ?_
  cases a <;> rfl

private theorem stage_norm_iso :
    let M := (ChartSite.completedLevels (chartAlgebras R)).obj ℓ
    let K := ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))
    ∃ k : ((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj ≅
        (complex M).extend upNat, ∀ a : ℕ,
      k.hom.f a ≫ ((complex M).extendXIso upNat (i := a) rfl).hom =
        (K.extendXIso upNat (i := a) rfl).hom.app ℓ ≫ (stage_term M a).hom := by
  intro M K
  refine extendIso ((evaluation _ ModH).obj ℓ) K (complex M) (stage_term M) ?_
  intro a
  have hm : Mono ((inclusion M).f (a+1)) := (ModuleCat.mono_iff_injective _).mpr
    (fun x y e => Subtype.ext ((inclusion_apply M _ x).symm.trans (e.trans (inclusion_apply M _ y))))
  apply (cancel_mono ((inclusion M).f (a+1))).mp
  erw [Category.assoc, Category.assoc, ← (inclusion M).comm, ← Category.assoc,
    stage_term_spec, stage_term_spec]
  exact (normalizedIncl_d R ℓ a).symm

private def stage_chartCochainMap :
    ((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj ⟶
      ((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extend upNat :=
  (stage_norm_iso R ℓ).choose.hom ≫ HomologicalComplex.extendMap
    (Scholze.RelNormalization.map (chartNerveMap R ℓ) ≫
      inclusion (habiroNerve.obj (R.obj ℓ.chart))) upNat

private theorem stage_chartCochainMap_f (a : ℕ) :
    (stage_chartCochainMap R ℓ).f a ≫
        (((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extendXIso upNat (i := a) rfl).hom =
      ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).extendXIso
        upNat (i := a) rfl).hom.app ℓ ≫ normalizedIncl _ a ≫ (chartNerveMap R ℓ).app (.mk a) := by
  let M := (ChartSite.completedLevels (chartAlgebras R)).obj ℓ
  have h := (stage_norm_iso R ℓ).choose_spec a
  erw [stage_chartCochainMap, map_inclusion, HomologicalComplex.comp_f,
    HomologicalComplex.extendMap_f _ upNat (i := a) (i' := (a : ℤ)) rfl]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, HomologicalComplex.comp_f]
  erw [← Category.assoc, h, Category.assoc, ← Category.assoc (stage_term M a).hom,
    stage_term_spec]
  rfl

private theorem stage_comparison_eq :
    chartCochainMap R ℓ = stage_chartCochainMap R ℓ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  by_cases hn : ∃ a : ℕ, (a : ℤ) = n
  · obtain ⟨a, rfl⟩ := hn
    exact (cancel_mono (((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extendXIso
      upNat (i := a) rfl).hom).mp
        ((chartCochainMap_f R ℓ a).trans (stage_chartCochainMap_f R ℓ a).symm)
  · have h0 : IsZero (((ChartSite.normalizedCochains (ChartSite.completedLevels
        (chartAlgebras R))).extend upNat).X n) :=
      HomologicalComplex.isZero_extend_X _ _ n fun i hi => hn ⟨i, hi⟩
    exact (h0.obj ℓ).eq_of_src _ _

end Normalization

section LabelIso

local notation "Tot" => (Scholze.RelNormalization.functor Habiro ⋙
  ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)

private theorem stage_unit (A : SmoothZ) (W : generatingSets A.obj) :
    IsIso ((Tot).map (Functor.whiskerRight (colimit.ι (stages habiroData A) W) ForgetH) ≫
      normalizedCommonInclusion A ≫
        cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) := by
  have h := stage_independent A W
  erw [← normalizedCommonInclusion_unit A] at h
  exact h

private theorem stage_chart_iso {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) :
    IsIso (DerivedCategory.Q.map (chartCochainMap R ℓ) ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj (R.obj ℓ.chart))) := by
  let A := R.obj ℓ.chart
  let k := (stage_norm_iso R ℓ).choose
  let t := chartStageMap R ℓ
  let u := Functor.whiskerRight (colimit.ι (stages habiroData A) ℓ.generators) ForgetH
  let i := Scholze.RelNormalization.inclusion (cosimplicialModule habiroData A)
  have ht : IsIso t := stage_iso R ℓ
  have hh : IsIso (DerivedCategory.Q.map k.hom ≫ (Tot).map t ≫ (Tot).map u ≫
      (Qℕ).map i ≫ cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) :=
    IsIso.comp_isIso' (DerivedCategory.Q.map_isIso k.hom)
      (IsIso.comp_isIso' ((Tot).map_isIso t) (stage_unit A ℓ.generators))
  have he : chartCochainMap R ℓ =
      k.hom ≫ ((upNat).extendFunctor ModH).map
        ((Scholze.RelNormalization.functor Habiro).map (t ≫ u) ≫ i) :=
    stage_comparison_eq R ℓ
  erw [he, DerivedCategory.Q.map_comp]
  suffices IsIso ((DerivedCategory.Q.map k.hom ≫ (Qℕ).map
      ((Scholze.RelNormalization.functor Habiro).map (t ≫ u) ≫ i)) ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) from this
  erw [Functor.map_comp (Qℕ)]
  suffices IsIso ((DerivedCategory.Q.map k.hom ≫ (Tot).map (t ≫ u) ≫ (Qℕ).map i) ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) from this
  erw [Functor.map_comp (Tot), Category.assoc, Category.assoc, Category.assoc]
  exact hh

private theorem label_quasi {I : Type} [SmallCategory I] (A : I ⥤ SmoothZ) (x : Label A) :
    QuasiIso ((labelToRule A).app x) := by
  obtain ⟨e, he⟩ := habiroCohomologyComplex_comparison.exists
  have hu : cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj (A.obj x.chart)) ≫
      e.hom.app (A.obj x.chart) =
      DerivedCategory.Q.map (habiroCohomologyComplexUnit.app (A.obj x.chart)) :=
    (congrArg (· ≫ e.hom.app (A.obj x.chart)) (habiroCohomologyUnit_app _).symm).trans
      (congr_app he (A.obj x.chart))
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  dsimp only [labelToRule]
  erw [DerivedCategory.Q.map_comp, ← hu, ← Category.assoc]
  exact IsIso.comp_isIso' (stage_chart_iso A x) (e.app _).isIso_hom

end LabelIso
end

section
open ChartSite Masullo.ADII.Hab.TaylorNatural
local notation "upNat" => ComplexShape.embeddingUpNat
local notation "AltH" => AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat Habiro)
variable {C C' : Type} [SmallCategory C] [SmallCategory C'] (φ : C' ⥤ C) (R : C ⥤ SmoothZ)
local notation "V₀" => labelReindex φ R
local notation "D₀" => chartAlgebras R
local notation "D₁" => chartAlgebras (φ ⋙ R)

/-- The finite-level projections determine the chart map, by taking the residue at each
positive precision and then passing to the colimit over generating sets. -/
private theorem reindex_component (x : Label (φ ⋙ R))
    (v : ((complexAt Habiro ((V₀).obj x)).obj (cechDiagram D₀)).obj ⟶
      ((complexAt Habiro x).obj (cechDiagram D₁)).obj)
    (hv : ∀ (a : ℕ) r, v.f a ≫ projectDegree D₁ x a r =
      projectDegree D₀ ((V₀).obj x) a r) :
    v ≫ chartCochainMap (φ ⋙ R) x = chartCochainMap R ((V₀).obj x) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  by_cases hn : ∃ a : ℕ, (a : ℤ) = n
  · obtain ⟨a, rfl⟩ := hn
    let e := ((AltH).obj (habiroNerve.obj ((φ ⋙ R).obj x.chart))).extendXIso upNat (i := a) rfl
    apply (cancel_mono e.hom).mp
    have h := (Category.assoc (v.f a) ((chartCochainMap (φ ⋙ R) x).f a) e.hom).trans
      (congrArg (v.f a ≫ ·) (chartCochainMap_f (φ ⋙ R) x a))
    refine h.trans (Eq.trans ?_ (chartCochainMap_f R ((V₀).obj x) a).symm)
    let i := Functor.whiskerRight (colimit.ι (stages habiroData ((φ ⋙ R).obj x.chart)) x.generators)
      (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ _ (ModuleCat.{0} Habiro))
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    refine congrArg (fun z => i.app (.mk a) z) ?_
    refine Subtype.ext (funext fun m => ?_)
    exact congrArg (levelResidue (φ ⋙ R) x (.mk a) m)
      (ConcreteCategory.congr_hom (hv a (OrderDual.toDual m.succPNat)) w)
  · have h0 : IsZero (((ChartSite.normalizedCochains (completedLevels D₀)).extend upNat).X n) :=
      HomologicalComplex.isZero_extend_X _ _ n fun i hi => hn ⟨i, hi⟩
    exact (h0.obj ((V₀).obj x)).eq_of_src _ _

local notation "Q₊" => DerivedCategory.Plus.Q

private theorem reindex_normalized (N : NaturalComparison)
    {I J : Type} [SmallCategory I] [SmallCategory J] (U : J ⥤ I)
    (D : (I × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (E : (J × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (eq : (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ) ⋙ D = E)
    (h : SurjectivePrecision D) (h' : SurjectivePrecision E) :
    ∃ k : ((Functor.whiskeringLeft J I ModH).obj U).mapCochainComplexPlus.obj
        (cechDiagram D) ⟶ cechDiagram E,
      (siteRestriction ((U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ)) D ≫
        eqToHom (congrArg (fun T => siteCohomology T) eq)) ≫ (N.iso E h').hom =
        (N.iso D h).hom ≫ exactComparison (preMap U) (cechDiagram D) ≫
          (derivedLimit Habiro J).map ((Q₊).map k) ∧
      ∀ c (a : ℕ) r, HEq ((k.hom.f a).app c ≫ projectDegree E c a r)
        (projectDegree D (U.obj c) a r) := by
  subst E
  obtain ⟨t, k, hs, hq, hk⟩ := presentationLift U D
  refine ⟨ObjectProperty.homMk k.hom, ?_, fun c a r => heq_of_eq (hk c a r)⟩
  rw [eqToHom_refl, Category.comp_id, ← hs]
  exact (N.natural D _ h h' t).symm.trans (congrArg (_ ≫ ·) hq)

private theorem reindex_label (N : NaturalComparison) :
    ∃ k : ((Functor.whiskeringLeft _ _ ModH).obj (V₀)).mapCochainComplexPlus.obj (cechDiagram D₀) ⟶ cechDiagram D₁,
      siteLabelRestriction φ R rfl ≫ (N.iso D₁ (chartAlgebras_surjectivePrecision _)).hom =
        (N.iso D₀ (chartAlgebras_surjectivePrecision _)).hom ≫
          exactComparison (preMap (V₀)) (cechDiagram D₀) ≫
            (derivedLimit Habiro _).map ((Q₊).map k) ∧
      ∀ x, ((complexAt Habiro x).map k).hom ≫ (labelToRule (φ ⋙ R)).app x =
        (labelToRule R).app ((V₀).obj x) := by
  obtain ⟨k, he, hk⟩ := reindex_normalized N (V₀) D₀ D₁ (towerReindex_chartAlgebras φ R)
    (chartAlgebras_surjectivePrecision _) (chartAlgebras_surjectivePrecision _)
  refine ⟨k, ?_, fun x => ?_⟩
  · simp only [siteLabelRestriction, eqToHom_refl, Category.comp_id] at he ⊢
    exact he
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (reindex_component φ R x _ (fun a r => eq_of_heq (hk x a r))))

end

/-! ## The resolved affine bar

These degreewise product arguments are adapted from `Comparison_Models_Bar`.
Here we retain the actual cone on the comma category for each base so we
can compare its maps under postcomposition.
-/
section
open Comparison.Replacement

open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Higher Weighted
  Descent.AffineBar IAlgebra.Precision
open scoped Simplicial
open Masullo.ADII.Scholze IAlgebra

variable {R : Type} [CommRing R]
local notation "Mod" => (ModuleCat R : Type 1)
local notation "CxR" => (CochainComplex (ModuleCat R) ℤ : Type 1)
local notation "Δ" => SimplexCategory
local notation "Tot" => total (simplexChains R)
variable {J : Type} [SmallCategory J] {D : Type 1} [Category.{0} D] (U : J ⥤ D)
  (G : Jᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

attribute [local instance] complexProducts

section
variable (a : Δ) (q : ℤ) (Z : D)

private def prodLimit :
    IsLimit (Fan.mk ((((bar U G).obj (op Z)).obj a).X q)
      (fun s : Index U Z a => (π G s).f q) :
      Fan (fun s : Index U Z a => (coeff G s).X q)) :=
  isLimitOfHasProductOfPreservesLimit (HomologicalComplex.eval _ _ q) (coeff G)

end

/-- The resolution at the representables. -/
private def expanded := U.op ⋙ bar U G ⋙ Tot

section
variable (n : ℤ)
local notation "T" => (expanded U G ⋙ HomologicalComplex.eval _ _ n)

private def component (j : Jᵒᵖ) (p : ℕ) (q : ℤ) (h : -(p : ℤ) + n = q) :
    (T).obj j ⟶ (((bar U G).obj (op (U.obj j.unop))).obj ⦋p⦌).X q :=
  ModuleCat.ofHom (singletonComponent _ n p q h)

private def coord (j : Jᵒᵖ) (p : ℕ) (s : Index U (U.obj j.unop) ⦋p⦌) :
    (T).obj j ⟶ (G.obj (op (s.chain.obj 0))).X (n - p) :=
  component U G n j p _ (by omega) ≫ (π G s).f (n - p)

private theorem coord_map {i j : Jᵒᵖ} (f : i ⟶ j) (p : ℕ)
    (s : Index U (U.obj j.unop) ⦋p⦌) :
    (T).map f ≫ coord U G n j p s = coord U G n i p (s.post (U.map f.unop)) := by
  let g := (bar U G).map (U.map f.unop).op
  have h : (T).map f ≫ component U G n j p (n - p) (by omega) =
      component U G n i p (n - p) (by omega) ≫ (g.app ⦋p⦌).f (n - p) :=
    ModuleCat.hom_ext (LinearMap.ext (singletonComponent_map g n p (n - p) (by omega)))
  unfold coord
  rw [← Category.assoc, h, Category.assoc, ← HomologicalComplex.comp_f, pullback_π]
  rfl

private theorem coord_ext (j : Jᵒᵖ) {M : Mod} {f g : M ⟶ (T).obj j}
    (h : ∀ (p : ℕ) (s : Index U (U.obj j.unop) ⦋p⦌),
      f ≫ coord U G n j p s = g ≫ coord U G n j p s) : f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => singleton_ext _ fun p => ?_)
  have he : f ≫ component U G n j p (n - p) (by omega) =
      g ≫ component U G n j p (n - p) (by omega) := by
    apply Fan.IsLimit.hom_ext (prodLimit U G ⦋p⦌ (n - p) _)
    intro s
    erw [Category.assoc, Category.assoc]
    exact h p s
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x

private theorem coord_lift (j : Jᵒᵖ) {M : Mod}
    (u : ∀ (p : ℕ) (s : Index U (U.obj j.unop) ⦋p⦌),
      M ⟶ (G.obj (op (s.chain.obj 0))).X (n - p)) :
    ∃ f : M ⟶ (T).obj j, ∀ p s, f ≫ coord U G n j p s = u p s := by
  let v (p : ℕ) := Fan.IsLimit.lift (prodLimit U G ⦋p⦌ (n - p) _) (u p)
  let f : M ⟶ (T).obj j := ModuleCat.ofHom
    ((singletonFamilyEquiv ((bar U G).obj (op (U.obj j.unop))) n).symm.toLinearMap.comp
      (LinearMap.pi fun p => (v p).hom))
  have he (p : ℕ) : f ≫ component U G n j p (n - p) (by omega) = v p :=
    ModuleCat.hom_ext (LinearMap.ext fun x => singletonComponent_family_symm _ n
      (fun r => v r x) p)
  refine ⟨f, fun p s => ?_⟩
  rw [coord, ← Category.assoc, he]
  exact Fan.IsLimit.fac (prodLimit U G ⦋p⦌ (n - p) _) (u p) s

variable [U.Full] [U.Faithful]

/-- A term of the replacement is a product of co-representable diagrams. -/
private theorem expanded_injective (hG : ∀ q, Injective (G ⋙ HomologicalComplex.eval _ _ q)) :
    Injective T where
  factors {A B} g f hf := by
    have hfa := (NatTrans.mono_iff_mono_app f).mp hf
    let k (p : ℕ) (σ : Fin (p + 1) ⥤ J) := op (σ.obj (Fin.last p))
    let base (p : ℕ) (σ : Fin (p + 1) ⥤ J) : Index U (U.obj (k p σ).unop) ⦋p⦌ :=
      ⟨σ, 𝟙 _⟩
    let v (p : ℕ) (σ : Fin (p + 1) ⥤ J) :=
      g.app (k p σ) ≫ coord U G n _ p (base p σ)
    have hi (p : ℕ) (σ : Fin (p + 1) ⥤ J) : Injective ((G.obj (op (σ.obj 0))).X (n - p)) :=
      Masullo.Roos.injective_obj_of_injective (G ⋙ HomologicalComplex.eval _ _ (n - p)) _
    let e (p : ℕ) (σ : Fin (p + 1) ⥤ J) := Injective.factorThru (v p σ) (f.app (k p σ))
    choose l hl using fun j : Jᵒᵖ => coord_lift U G n j (M := B.obj j)
      (fun p s => B.map (U.preimage s.t).op ≫ e p s.chain)
    refine ⟨{ app := l, naturality := fun i j a => ?_ }, ?_⟩
    · apply coord_ext U G n j
      intro p s
      erw [Category.assoc, hl, Category.assoc, coord_map, hl, ← Category.assoc, ← B.map_comp]
      dsimp only [Index.post]
      erw [Functor.preimage_comp, Functor.preimage_map, op_comp]
      rfl
    · refine NatTrans.ext (funext fun j => coord_ext U G n j fun p s => ?_)
      let a := (U.preimage s.t).op
      have he : f.app (k p s.chain) ≫ e p s.chain = v p s.chain := Injective.comp_factorThru _ _
      erw [NatTrans.comp_app, Category.assoc, hl, ← Category.assoc, ← f.naturality a,
        Category.assoc, he]
      dsimp only [v]
      erw [← Category.assoc, g.naturality, Category.assoc, coord_map]
      dsimp only [a, Index.post, base]
      erw [U.map_preimage, Category.id_comp]

private theorem bounded (b : ℤ) (hG : ∀ q < b, ∀ j, IsZero ((G.obj j).X q))
    (hn : n < b) (j : Jᵒᵖ) : IsZero (((expanded U G).obj j).X n) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply coord_ext U G n j
  intro p s
  exact (hG _ (by omega) _).eq_of_tgt _ _

end

section
variable (Y : D)

private def fullCone : Cone ((CostructuredArrow.proj U Y).op ⋙ U.op ⋙ bar U G) where
  pt := (bar U G).obj (op Y)
  π := {
    app j := (bar U G).map j.unop.hom.op
    naturality i j f := by
      erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, Functor.comp_map,
        ← Functor.map_comp, ← op_comp, CostructuredArrow.w] }

section

variable {A : Type*} [Category* A] (L : CochainComplex (ModuleCat.{0} R) ℤ ⥤ A)
  [∀ I : Type, PreservesLimitsOfShape (Discrete I) L] (a : Δ)

private def projections (Z : D) :
    IsLimit (Fan.mk (L.obj (((bar U G).obj (op Z)).obj a))
      (fun s : Index U Z a => L.map (π G s)) :
      Fan (fun s : Index U Z a => L.obj (coeff G s))) :=
  isLimitOfHasProductOfPreservesLimit L (coeff G)

private lemma pull_proj {Z W : D} (f : Z ⟶ W) (s : Index U Z a) :
    L.map (((bar U G).map f.op).app a) ≫ L.map (π G s) = L.map (π G (s.post f)) := by
  rw [← L.map_comp, pullback_π]
  rfl

variable [U.Full] [U.Faithful]

/-- On each simplex degree, the full product is the limit of its restrictions.
A chain already occurs at the stage given by its last vertex. -/
private def fullLimit :
    IsLimit ((((evaluation Δ CxR).obj a) ⋙ L).mapCone (fullCone U G Y)) := by
  let u (s : Index U Y a) := CostructuredArrow.mk (S := U) s.t
  let base (s : Index U Y a) : Index U (U.obj (u s).left) a := ⟨s.chain, 𝟙 _⟩
  let leg (c : Cone (((CostructuredArrow.proj U Y).op ⋙ U.op ⋙ bar U G) ⋙
      ((evaluation Δ CxR).obj a) ⋙ L)) (s : Index U Y a) :=
    c.π.app (op (u s)) ≫ L.map (π G (base s))
  refine { lift := fun c => Fan.IsLimit.lift (projections U G L a Y) (leg c)
           fac := ?_, uniq := ?_ }
  · intro c j
    apply Fan.IsLimit.hom_ext (projections U G L a (U.obj j.unop.left))
    intro s
    let f := j.unop.hom
    let k := U.preimage s.t
    let v : u (s.post f) ⟶ j.unop := CostructuredArrow.homMk k
      (congrArg (· ≫ f) (U.map_preimage s.t))
    have h := c.w v.op
    change c.π.app j ≫ L.map (((bar U G).map (U.map k).op).app a) =
      c.π.app (op (u (s.post f))) at h
    change (_ ≫ L.map (((bar U G).map f.op).app a)) ≫ L.map (π G s) =
      c.π.app j ≫ L.map (π G s)
    rw [Category.assoc, pull_proj]
    refine (Fan.IsLimit.fac (projections U G L a Y) (leg c) (s.post f)).trans ?_
    dsimp only [leg]
    erw [← h, Category.assoc, pull_proj, show U.map k = s.t from U.map_preimage _]
    dsimp only [base, Index.post]
    rw [Category.id_comp]
  · intro c m hm
    apply Fan.IsLimit.hom_ext (projections U G L a Y)
    intro s
    refine Eq.trans ?_ (Fan.IsLimit.fac (projections U G L a Y) (leg c) s).symm
    have h : (base s).post ((u s).hom) = s := by
      dsimp only [base, Index.post]
      rw [Category.id_comp]
      rfl
    change m ≫ L.map (π G s) = c.π.app (op (u s)) ≫ L.map (π G (base s))
    rw [← hm, Category.assoc]
    erw [pull_proj]
    have e := Pi.π_comp_eqToHom (coeff G) h
    erw [eqToHom_refl, Category.comp_id] at e
    rw [show π G ((base s).post (u s).hom) = π G s from e]
    rfl

end

/-- The total over the base is the limit of all the totals over representables. -/
private def totalConeLimit [U.Full] [U.Faithful] :
    IsLimit ((Tot).mapCone (fullCone U G Y)) :=
  totalLimit _ (fun a => fullLimit U G Y (𝟭 _) a)

end
local notation "η" => constComparison (simplexChainsAugmentation R)

section
variable {E : Type 1} [Category.{1} E] [HasProducts.{0} E]
  {L : E ⥤ CochainComplex (ModuleCat.{0} R) ℤ} {G} {F : Jᵒᵖ ⥤ E} (z : F ⋙ L ⟶ G)

private theorem changeCoeff_π {Y : D} {a : Δ} (s : Index U Y a) :
    (changeCoeff U z Y).app a ≫ π G s =
      L.map (Bar.π F s) ≫ z.app (op (s.chain.obj 0)) := by
  unfold changeCoeff
  erw [Category.assoc, Pi.map_π, piComparison_comp_π_assoc]
  rfl

variable [U.Full] [U.Faithful]

private theorem local_square (j : J) :
    (Functor.constComp Δ (F.obj (op j)) L).inv ≫
      Functor.whiskerRight ((Bar.augmentation U F).app (op j)) L ≫
        changeCoeff U z (U.obj j) =
      (Functor.const Δ).map (z.app (op j)) ≫ (augmentation U G).app (op j) := by
  refine NatTrans.ext (funext fun a => Descent.AffineBar.hom_ext fun s => ?_)
  erw [NatTrans.comp_app, Functor.constComp_inv_app, Category.id_comp, NatTrans.comp_app,
    Category.assoc, changeCoeff_π, ← Category.assoc, ← L.map_comp, Bar.augmentation_π,
    NatTrans.comp_app, Category.assoc, augmentation_π]
  exact z.naturality (U.preimage s.base).op

private def expandMap (G : Jᵒᵖ ⥤ CxR) : G ⟶ expanded U G :=
  Functor.whiskerLeft G η ≫ Functor.whiskerRight (augmentation U G) Tot

private theorem augmentation_of_map [∀ I : Type, PreservesLimitsOfShape (Discrete I) L]
    (hz : ∀ i, QuasiIso (z.app i)) (j : Jᵒᵖ) :
    QuasiIso ((Tot).map ((augmentation U G).app j)) := by
  have h := Weighted.quasiIso_total_map (simplexChains R)
    ((Functor.const Δ).map (z.app j)) (fun _ => hz j)
  rw [← quasiIso_iff_comp_left _ _ (hφ := h), ← Functor.map_comp]
  erw [← local_square U z j.unop, Functor.map_comp, Functor.map_comp]
  exact quasiIso_comp _ _ (hφ' := quasiIso_comp _ _ (hφ := quasiIso_prefix U F j.unop L)
    (hφ' := changeCoeff_weak U z hz _))

end

variable [U.Full] [U.Faithful]
variable {G}

/-- Raise only the hom universe to use the contraction for large-hom coefficients. -/
private theorem augmentation_weak (j : J) :
    QuasiIso ((Tot).map ((augmentation U G).app (op j))) := by
  let e : CxR ≌ ULiftHom.{1} CxR := ULiftHom.equiv
  have : HasProducts.{0} (ULiftHom.{1} CxR) :=
    ⟨fun I => hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape e.inverse⟩
  let z : (G ⋙ e.functor) ⋙ e.inverse ⟶ G := Functor.whiskerLeft G e.unitIso.inv
  exact augmentation_of_map U z (fun i => quasiIso_of_isIso _) (op j)

private theorem expandMap_weak (G : Jᵒᵖ ⥤ CxR) (j : Jᵒᵖ) :
    QuasiIso ((expandMap U G).app j) :=
  quasiIso_comp _ _ (hφ := quasiIso_constComparison_simplexChains (G.obj j))
    (hφ' := augmentation_weak U j.unop)
end
section
open Masullo.ADII.Higher Weighted Descent.AffineBar
attribute [local instance] Comparison.Replacement.complexProducts
local notation "Δ" => SimplexCategory

variable {R : Type} [CommRing R]
variable {J : Type} [SmallCategory J] {Base : Type 1} [Category.{0} Base] (V : J ⥤ Base)
variable {F G : Jᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (τ : F ⟶ G)

/-- Objectwise quasi-isomorphisms of coefficients induce quasi-isomorphisms on the bar. -/
private theorem barMap_weak (hτ : ∀ j, QuasiIso (τ.app j)) (Y : Baseᵒᵖ) :
    QuasiIso ((total (simplexChains R)).map ((Descent.BarLinear.barMap V τ).app Y)) := by
  apply Weighted.quasiIso_total_map
  intro a
  have := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := ModuleCat.{0} R) (I := Index V Y.unop a)
  exact MorphismProperty.limMap (W := HomologicalComplex.quasiIso _ _)
    (Discrete.natTrans (F := Discrete.functor (coeff F))
      (G := Discrete.functor (coeff G)) (fun s => τ.app (op (s.as.chain.obj 0))))
    (fun _ => hτ _)
end

/-! ## Cones on the affine rule and their restriction

An ordinary cone on a resolution gives a map to the derived limit by
the unit. It also gives a map to site cohomology, via the inverse of
the *same* comparison on labels. This works even when the resolution
does not remain injective on a smaller family of charts.
-/

open ChartSite
local notation "Q₊" => DerivedCategory.Plus.Q
local notation "Q" => DerivedCategory.Q
local notation "ι" => DerivedCategory.Plus.ι
local notation "L" I => (lim : (I ⥤ ModH) ⥤ ModH)

private structure Model where
  P : Scheme.{0}ᵒᵖ ⥤ Cx
  unit : habiroCohomologyComplex ⟶ Sp ⋙ P
  quasi : ∀ A, QuasiIso (unit.app A)
  bounded : ∃ b : ℤ, ∀ n < b, ∀ A, IsZero (((Sp ⋙ P).obj A).X n)

section Cones
variable (M : Model) (N : NaturalComparison)
  {I J : Type} [SmallCategory I] [SmallCategory J] (A : I ⥤ SmoothZ)
local notation "D" A => (projection A ⋙ A ⋙ Sp ⋙ M.P)

private def labelled :=
  diagramPlus (D A) (M.bounded.imp fun _ h n hn x => h n hn (A.obj x.chart))

private def onLabels : cechDiagram (chartAlgebras A) ⟶ labelled M A :=
  ObjectProperty.homMk (toDiagramComplex
    (labelToRule A ≫ Functor.whiskerLeft (projection A ⋙ A) M.unit))

private theorem onLabels_iso : IsIso ((Q₊).map (onLabels M A)) :=
  localized_iso _ ((HomologicalComplex.quasiIso_iff_evaluation _).mpr fun x =>
    quasiIso_comp _ _ (hφ := label_quasi A x) (hφ' := M.quasi (A.obj x.chart)))

private def identify : siteCohomology (chartAlgebras A) ≅
    (derivedLimit Habiro _).obj ((Q₊).obj (labelled M A)) :=
  N.iso _ (chartAlgebras_surjectivePrecision A) ≪≫
    (derivedLimit Habiro _).mapIso (@asIso _ _ _ _ _ (onLabels_iso M A))

variable (v : J ⥤ I)

private theorem identify_pre :
    siteLabelRestriction v A rfl ≫ (identify M N (v ⋙ A)).hom =
      (identify M N A).hom ≫ exactComparison (preMap (labelReindex v A)) (labelled M A) := by
  obtain ⟨k, he, hk⟩ := reindex_label v A N
  let F := (Functor.whiskeringLeft _ _ ModH).obj (labelReindex v A)
  have h : k ≫ onLabels M (v ⋙ A) = F.mapCochainComplexPlus.map (onLabels M A) := by
    apply ObjectProperty.hom_ext
    refine HomologicalComplex.hom_ext _ _ fun n => NatTrans.ext (funext fun x => ?_)
    exact HomologicalComplex.congr_hom ((Category.assoc _ _ (M.unit.app (A.obj (v.obj x.chart)))).symm.trans
      (congrArg (· ≫ _) (hk x))) n
  dsimp only [identify, Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
  erw [← Category.assoc, he, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, h, ← exactComparison_natural, Category.assoc]
  rfl

variable {Y : Scheme.{0}} (p : (Functor.const I).obj (op Y) ⟶ A ⋙ Sp)

private def barCone : Cone (A ⋙ Sp ⋙ M.P) where
  pt := M.P.obj (op Y)
  π := (Functor.constComp I (op Y) M.P).inv ≫ Functor.whiskerRight p M.P

private theorem barCone_app (i : I) :
    (barCone M A p).π.app i = M.P.map (p.app i) := Category.id_comp _

private def coneMap : M.P.obj (op Y) ⟶
    ((L (Label A)).mapCochainComplexPlus.obj (labelled M A)).obj :=
  limit.lift _ (barCone M A p) ≫ limit.pre (A ⋙ Sp ⋙ M.P) (projection A) ≫ limitToLim (D A)

private theorem coneMap_π (n : ℤ) (x : Label A) :
    (coneMap M A p).f n ≫ limit.π ((labelled M A).obj.X n) x =
      (M.P.map (p.app x.chart)).f n := by
  let E := HomologicalComplex.eval ModH (.up ℤ) n
  let F := A ⋙ Sp ⋙ M.P
  have h : (limit.lift F (barCone M A p) ≫ limit.pre F (projection A)) ≫
      limit.π (D A) x = M.P.map (p.app x.chart) := by
    erw [Category.assoc, limit.pre_π, limit.lift_π, barCone_app]
    rfl
  unfold coneMap
  erw [← Category.assoc]
  refine (Category.assoc _ (limit.post (D A) E) _).trans ?_
  exact (congrArg (_ ≫ ·) (limit.post_π (D A) E x)).trans (HomologicalComplex.congr_hom h n)

private def fromCone : (Q).obj (M.P.obj (op Y)) ⟶ (ι).obj (siteCohomology (chartAlgebras A)) :=
  (Q).map (coneMap M A p) ≫ (ι).map
    ((L (Label A)).rightDerivedFunctorPlusUnit.app (labelled M A) ≫ (identify M N A).inv)

private theorem fromCone_iso
    (hi : ∀ n, Injective ((diagramComplex (A ⋙ Sp ⋙ M.P)).X n))
    (hl : IsLimit (barCone M A p)) : IsIso (fromCone M N A p) := by
  have hp : (projection A).Initial := by
    constructor
    intro c
    have := Masullo.ADII.Site.ChartLabels.filtered A c
    exact IsFiltered.isConnected _
  have hu := filtered_lan_mono (projection A) (Masullo.ADII.Site.ChartLabels.filtered A)
  have ht := limit_unit_isIso (L (Label A)) (labelled M A)
    (fun n => ((projection A).lanAdjunction ModH).map_injective _ (hi n))
  have hc : IsIso (coneMap M A p) :=
    IsIso.comp_isIso' (show IsIso (limit.lift _ (barCone M A p)) from
      (hl.conePointUniqueUpToIso (limit.isLimit _)).isIso_hom)
      (IsIso.comp_isIso' (Functor.Initial.limit_pre_isIso _) (limitToLim_isIso _))
  unfold fromCone
  exact IsIso.comp_isIso' ((Q).map_isIso _) (@Functor.map_isIso _ _ _ _ _ _ (ι) _
    (IsIso.comp_isIso' ht (identify M N A).isIso_inv))

private theorem fromCone_pre {X : Scheme.{0}} {B : J ⥤ SmoothZ} (e : v ⋙ A = B)
    (q : (Functor.const J).obj (op X) ⟶ B ⋙ Sp) (f : X ⟶ Y)
    (h : ∀ j, p.app (v.obj j) ≫ eqToHom (congrArg (Sp).obj (Functor.congr_obj e j)) =
      f.op ≫ q.app j) :
    fromCone M N A p ≫ (ι).map (siteLabelRestriction v A e) =
      (Q).map (M.P.map f.op) ≫ fromCone M N B q := by
  subst B
  let U := labelReindex v A
  let s := (preMap U).mapCochainComplexPlus.app (labelled M A)
  have hc : coneMap M A p ≫ s.hom = M.P.map f.op ≫ coneMap M (v ⋙ A) q := by
    refine HomologicalComplex.hom_ext _ _ fun n => limit.hom_ext fun x => ?_
    have hx := h x.chart
    rw [eqToHom_refl, Category.comp_id] at hx
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc,
      limit.pre_π, coneMap_π, Category.assoc, coneMap_π, hx, M.P.map_comp]
    rfl
  have ha := exactComparison_unit (preMap U) (labelled M A)
  have hb := identify_pre M N A v
  have hd : (identify M N A).inv ≫ siteLabelRestriction v A rfl =
      exactComparison (preMap U) (labelled M A) ≫ (identify M N (v ⋙ A)).inv := by
    erw [Iso.inv_comp_eq, ← Category.assoc, ← hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold fromCone
  erw [Category.assoc, ← (ι).map_comp, Category.assoc, hd,
    ← Category.assoc _ (exactComparison (preMap U) (labelled M A)), ha,
    Category.assoc, (ι).map_comp]
  rw [← Category.assoc ((Q).map (coneMap M A p)), ← Category.assoc ((Q).map (M.P.map f.op))]
  exact congrArg (· ≫ _) (((Q).map_comp (coneMap M A p) s.hom).symm.trans
    ((congrArg (Q).map hc).trans ((Q).map_comp _ _)))

end Cones

section Resolution
open Masullo.ADII.Higher Weighted Descent.AffineBar

attribute [local instance] Comparison.Replacement.complexProducts
local notation "Tot" => total (simplexChains Habiro)
local notation "F" => (equiv.leftOp.functor ⋙ habiroCohomologyComplex)
local notation "Z" => Comparison.nonemptyZariski
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

private theorem affine_rule_bounded :
    ∃ b : ℤ, ∀ n < b, ∀ c : Cᵒᵖ, IsZero (((F).obj c).X n) := by
  refine ⟨-1, fun n hn c => ?_⟩
  let A := equiv.leftOp.functor.obj c
  have h : (habiroCohomologyComplex.obj A).IsStrictlyGE (-1) := by
    simp only [habiroCohomologyComplex, Functor.comp_obj, ComplexShape.Embedding.extendFunctor_obj]
    simpa only [zero_sub] using cyclotomicCompletionComplex_isStrictlyGE
      (((totalComplexFunctor habiroData).obj A).extend ComplexShape.embeddingUpNat) 0
  exact (habiroCohomologyComplex.obj A).isZero_of_isStrictlyGE (-1) n hn

private def resolution : HyperModel Z F :=
  (exists_hyperModel Z F affine_rule_bounded).some

private def resolved := bar U₀ resolution.val ⋙ Tot

private def resolve : Comparison.allAffine ⟶ resolved :=
  Functor.whiskerRight (Descent.BarLinear.barMap U₀ resolution.unit) Tot

private theorem resolve_quasi (Y : Scheme.{0}ᵒᵖ) : QuasiIso (resolve.app Y) :=
  barMap_weak U₀ resolution.unit (Comparison.affine_rule_nonemptyZariski resolution) Y

private def specTransport : equiv.leftOp.inverse ⋙ (U₀).op ⟶ Sp where
  app A := (specIso A).inv.op
  naturality _ _ f := by
    erw [← op_comp, ← op_comp]
    exact congrArg Quiver.Hom.op (specIso_inv_naturality f).symm

private def affineUnit : habiroCohomologyComplex ⟶ Sp ⋙ resolved :=
  (Functor.isoWhiskerRight equiv.leftOp.counitIso.symm habiroCohomologyComplex).hom ≫
    Functor.whiskerLeft equiv.leftOp.inverse (resolution.unit ≫ expandMap U₀ resolution.val) ≫
    Functor.whiskerRight specTransport resolved

private def model : Model where
  P := resolved
  unit := affineUnit
  quasi A := by
    let i := equiv.leftOp.inverse.obj A
    have h := quasiIso_comp (resolution.unit.app i) ((expandMap U₀ resolution.val).app i)
      (hφ := Comparison.affine_rule_nonemptyZariski resolution i)
      (hφ' := expandMap_weak U₀ resolution.val i)
    have ht : QuasiIso (resolved.map (specIso A).inv.op) := by
      have : IsIso (resolved.map (specIso A).inv.op) := (resolved.mapIso (specIso A).op).isIso_inv
      exact quasiIso_of_isIso _
    exact quasiIso_comp (habiroCohomologyComplex.map (equiv.leftOp.counitIso.inv.app A))
      ((resolution.unit.app i ≫ (expandMap U₀ resolution.val).app i) ≫
        resolved.map (specIso A).inv.op) (hφ' := quasiIso_comp _ _ (hφ := h) (hφ' := ht))
  bounded := by
    obtain ⟨b, hb⟩ := resolution.bounded
    refine ⟨b, fun n hn A => ?_⟩
    let i := equiv.leftOp.inverse.obj A
    exact (bounded U₀ resolution.val n b hb hn i).of_iso
      ((HomologicalComplex.eval _ _ n).mapIso (resolved.mapIso (specIso A).op))

variable (X : SmSch)

private def repMaps : (Functor.const (Sources X)ᵒᵖ).obj (op X.obj) ⟶ repRings X ⋙ Sp where
  app i := i.unop.hom.op
  naturality i j g := by
    erw [Functor.const_obj_map, Category.id_comp, ← op_comp]
    exact congrArg Quiver.Hom.op (CostructuredArrow.w g.unop).symm

private def projectionMaps : CostructuredArrow.proj U₀ X.obj ⋙ U₀ ⟶
    (Functor.const _).obj X.obj where
  app i := i.hom
  naturality _ _ g := (CostructuredArrow.w g).trans (Category.comp_id _).symm

private theorem local_projection :
    Comparison.Presentation.Local ⊥ U₀ (CostructuredArrow.proj U₀ X.obj) (projectionMaps X) where
  cover f := ⟨⊤, GrothendieckTopology.top_mem _ _, fun _ b _ =>
    ⟨CostructuredArrow.mk f, b, rfl⟩⟩
  pair {A i j} f g h := by
    let k := CostructuredArrow.mk (S := U₀) ((U₀).map f ≫ i.hom)
    exact ⟨⊤, GrothendieckTopology.top_mem _ _, fun _ b _ =>
      ⟨k, CostructuredArrow.homMk f rfl, CostructuredArrow.homMk g h.symm, b, rfl, rfl⟩⟩
  parallel {A i j} u v f h := by
    let k := CostructuredArrow.mk (S := U₀) ((U₀).map f ≫ i.hom)
    exact ⟨⊤, GrothendieckTopology.top_mem _ _, fun _ b _ =>
      ⟨k, CostructuredArrow.homMk f rfl, b, CostructuredArrow.hom_ext _ _ h, rfl⟩⟩

private theorem reps_injective (n : ℤ) :
    Injective ((diagramComplex (repRings X ⋙ Sp ⋙ model.P)).X n) := by
  have hc : (⊤ : ObjectProperty (GrothendieckTopology.Point.{0}
      (⊥ : GrothendieckTopology C))).IsConservativeFamilyOfPoints := by
    refine ⟨⟨fun f hf => ?_⟩⟩
    have h := (GrothendieckTopology.isConservative_pointsBot.{0} C).jointlyReflectIsomorphisms_type
    exact (h.isIso_iff f).mpr (fun i => hf ⟨i.obj, trivial⟩)
  have hg (q : ℤ) : Injective (termPresheaf resolution.val q) :=
    (sheafificationAdjunction Z ModH).map_injective _ (resolution.injective q)
  let E := sheafBotEquivalence (C := C) ModH
  exact Comparison.Presentation.injective Habiro (local_projection X) hc _
    (E.toAdjunction.map_injective _ (expanded_injective U₀ resolution.val n hg))

private def reps_limit : IsLimit (barCone model (repRings X) (repMaps X)) := by
  let c := (Tot).mapCone (fullCone U₀ resolution.val X.obj)
  have he : c ≅ barCone model (repRings X) (repMaps X) :=
    Cone.ext (Iso.refl _) fun i => ((barCone_app model (repRings X) (repMaps X) i).symm.trans (Category.id_comp _).symm)
  exact IsLimit.ofIsoLimit (totalConeLimit U₀ resolution.val X.obj) he

end Resolution

section TestMaps
variable (X : SmSch)

private def testMaps : (Functor.const (tests X)).obj (op X.obj) ⟶ R X ⋙ Sp :=
  Functor.whiskerLeft (forgetNames X).op (repMaps X) ≫
    Functor.whiskerRight (representativeIso X).hom Sp

private theorem testMaps_reps (j : (Sources X)ᵒᵖ) :
    (testMaps X).app ((reps X).obj j) = j.unop.hom.op := by
  change j.unop.hom.op ≫ (Sp).map (𝟙 _) = _
  erw [(Sp).map_id, Category.comp_id]

private def chartMaps : (Functor.const (Chart X)).obj (op X.obj) ⟶ etaleRings X ⋙ Sp where
  app i := ((chartScheme X).obj i).unop.hom.op
  naturality i j g := by
    erw [Functor.const_obj_map, Category.id_comp, ← op_comp]
    exact congrArg Quiver.Hom.op (ChartSite.EtaleChart.affineEtale_w ((chartScheme X).map g).unop).symm

private theorem testMaps_inc (i : Chart X) :
    (testMaps X).app ((inc X).obj i) = (chartMaps X).app i := by
  let A := (etaleRings X).obj i
  let g := ((chartScheme X).obj i).unop.hom
  let e := (smoothRings.ι.op ⋙ Scheme.Spec).mapIso (equiv.counitIso.app (op A))
  have he : (specIso A).hom = e.hom := specIso_hom_eq_counit A
  change ((specIso A).hom ≫ g).op ≫ e.inv.op = g.op
  erw [← op_comp, he, Iso.inv_hom_id_assoc]
  rfl

end TestMaps

/-! ## Naturality of the comparison and functoriality on tests -/

section Naturality

private def comparison := nonempty_naturalComparison.some

variable (X : SmSch)

private def toTests : (Q).obj (resolved.obj (op X.obj)) ⟶
    (ι).obj (siteCohomology (testDiagram X)) :=
  fromCone model comparison (R X) (testMaps X)

private theorem toTests_reps : toTests X ≫ (ι).map (restrictReps X) =
    fromCone model comparison (repRings X) (repMaps X) := by
  have h := fromCone_pre model comparison (R X) (reps X) (testMaps X)
    (reps_rings X) (repMaps X) (𝟙 X.obj) (fun i => by
      erw [eqToHom_refl, Category.comp_id, op_id, Category.id_comp]
      exact testMaps_reps X i)
  rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

private theorem toTests_iso : IsIso (toTests X) := by
  have := restrictReps_iso X
  apply (isIso_comp_right_iff _ ((ι).map (restrictReps X))).mp
  rw [toTests_reps]
  exact fromCone_iso model comparison _ _ (reps_injective X) (reps_limit X)

private def toRaw : (Q).obj (resolved.obj (op X.obj)) ≅ (ι).obj (cohomology X) :=
  @asIso _ _ _ _ _ (toTests_iso X) ≪≫ (ι).mapIso (@asIso _ _ _ _ _ (tests_iso X))

private theorem toRaw_chart :
    (toRaw X).hom = fromCone model comparison (etaleRings X) (chartMaps X) := by
  have h := fromCone_pre model comparison (R X) (inc X) (testMaps X)
    (inc_rings X) (chartMaps X) (𝟙 X.obj) (fun i => by
      erw [eqToHom_refl, Category.comp_id, op_id, Category.id_comp]
      exact testMaps_inc X i)
  rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

private def resolveIso : (Q).obj (Comparison.allAffine.obj (op X.obj)) ≅
    (Q).obj (resolved.obj (op X.obj)) :=
  @asIso _ _ _ _ _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (resolve_quasi _))

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. The comparison with the
additive bar on all smooth affine tests, using the restriction to étale charts. -/
public def rawIso : (ι).obj (cohomology X) ≅
    (Q).obj (Comparison.allAffine.obj (op X.obj)) :=
  (toRaw X).symm ≪≫ (resolveIso X).symm

variable {X Y Z : SmSch} (f : X ⟶ Y)
local notation "res" f => siteRes (postTests f) (postTests_rings f)

private theorem toTests_post :
    toTests Y ≫ (ι).map (res f) =
      (Q).map (resolved.map f.hom.op) ≫ toTests X := by
  have := restrictReps_iso X
  apply (cancel_mono ((ι).map (restrictReps X))).mp
  have h : (res f) ≫ restrictReps X =
      siteLabelRestriction (reps X ⋙ postTests f) (R Y) (postTests_rings f) := by
    erw [siteRes, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [Category.assoc, ← (ι).map_comp, h, Category.assoc, toTests_reps]
  exact fromCone_pre model comparison (R Y) (reps X ⋙ postTests f) (testMaps Y)
    (postTests_rings f) (repMaps X) f.hom (fun i => by
      erw [eqToHom_refl, Category.comp_id]
      exact testMaps_reps Y ((CostructuredArrow.map f.hom).op.obj i))

private theorem siteRes_id (X : SmSch) : (res (𝟙 X)) = 𝟙 _ := by
  have := toTests_iso X
  apply (ι).map_injective
  apply (cancel_epi (toTests X)).mp
  rw [toTests_post, ObjectProperty.FullSubcategory.id_hom, op_id, resolved.map_id, (Q).map_id,
    (ι).map_id, Category.id_comp, Category.comp_id]

private theorem siteRes_comp (g : Y ⟶ Z) : (res (f ≫ g)) = (res g) ≫ (res f) := by
  have := toTests_iso Z
  apply (ι).map_injective
  apply (cancel_epi (toTests Z)).mp
  rw [toTests_post, ObjectProperty.FullSubcategory.comp_hom, op_comp, resolved.map_comp,
    (Q).map_comp, (ι).map_comp, ← Category.assoc (toTests Z), toTests_post, Category.assoc,
    Category.assoc, toTests_post]

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. Identity pullback. -/
public theorem rawPB_id (X : SmSch) : rawPB (𝟙 X) = 𝟙 _ := by
  have := tests_iso X
  apply (cancel_epi (restrictTests X)).mp
  rw [restrictTests_rawPB, siteRes_id, Category.id_comp, Category.comp_id]

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. Contravariant composition,
cancelling the intermediate restriction to étale charts. -/
public theorem rawPB_comp (g : Y ⟶ Z) : rawPB (f ≫ g) = rawPB g ≫ rawPB f := by
  have := tests_iso Z
  apply (cancel_epi (restrictTests Z)).mp
  rw [restrictTests_rawPB, siteRes_comp, ← Category.assoc (restrictTests Z),
    restrictTests_rawPB, Category.assoc, Category.assoc, restrictTests_rawPB]

private theorem toRaw_post : (toRaw Y).hom ≫ (ι).map (rawPB f) =
    (Q).map (resolved.map f.hom.op) ≫ (toRaw X).hom := by
  dsimp only [toRaw, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
  rw [Category.assoc, ← (ι).map_comp, restrictTests_rawPB, (ι).map_comp,
    ← Category.assoc, toTests_post, Category.assoc]

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. The comparison intertwines
the actual pullback by postcomposition with the map of the affine bar. -/
public theorem raw_square :
    (ι).map (rawPB f) ≫ (rawIso X).hom =
      (rawIso Y).hom ≫ (Q).map (Comparison.allAffine.map f.hom.op) := by
  have h : (resolveIso Y).hom ≫ (Q).map (resolved.map f.hom.op) =
      (Q).map (Comparison.allAffine.map f.hom.op) ≫ (resolveIso X).hom :=
    ((Q).map_comp _ _).symm.trans
      ((congrArg (Q).map (resolve.naturality f.hom.op).symm).trans ((Q).map_comp _ _))
  apply (cancel_epi (toRaw Y).hom).mp
  apply (cancel_mono (resolveIso X).hom).mp
  dsimp only [rawIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc (toRaw Y).hom, toRaw_post]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h, Iso.inv_hom_id_assoc]

end Naturality

/-! ## Restricting tests to another named family

Give every member of the family an extra name in the comma category.
The two inclusions preserve the original coordinate rings. The inclusion
of the representatives is an equivalence, so the span defines restriction
even when different objects have the same small representative.
-/

section NamedFamily
variable (Y : SmSch) {I : Type} [SmallCategory I] (A : I ⥤ SmoothZ)
  (p : (Functor.const I).obj (op Y.obj) ⟶ A ⋙ Sp)

private def asTests : I ⥤ (Sources Y)ᵒᵖ :=
  ((A.op ⋙ equiv.inverse).toCostructuredArrow U₀ Y.obj
    (fun i => (specIso (A.obj i.unop)).hom ≫ (p.app i.unop).unop)
    (fun {i j} f => by
      erw [← Category.assoc, specIso_hom_naturality (A.map f.unop), Category.assoc]
      have h := p.naturality f.unop
      erw [Functor.const_obj_map, Category.id_comp] at h
      exact congrArg (_ ≫ ·) (congrArg Quiver.Hom.unop h.symm))).rightOp

local notation "names" => Sum.elim id (CategoryTheory.Functor.obj (asTests Y A p))
local notation "Extra" => InducedCategory (Sources Y)ᵒᵖ names
local notation "proj" => inducedFunctor names

private def old : (Sources Y)ᵒᵖ ⥤ Extra where
  obj j := (Sum.inl j : (Sources Y)ᵒᵖ ⊕ I)
  map g := InducedCategory.homMk g

private def extra : I ⥤ Extra where
  obj i := (Sum.inr i : (Sources Y)ᵒᵖ ⊕ I)
  map g := InducedCategory.homMk ((asTests Y A p).map g)
  map_id i := InducedCategory.hom_ext ((asTests Y A p).map_id i)
  map_comp g h := InducedCategory.hom_ext ((asTests Y A p).map_comp g h)

private def extraIso (j : Extra) : (proj ⋙ repRings Y).obj j ≅ Sum.elim (repRings Y).obj A.obj j :=
  Sum.rec (motive := fun j : (Sources Y)ᵒᵖ ⊕ I =>
      (proj ⋙ repRings Y).obj j ≅ Sum.elim (repRings Y).obj A.obj j)
    (fun _ => Iso.refl _) (fun i => equiv.leftOp.counitIso.app (A.obj i)) j

private def extraRings : Extra ⥤ SmoothZ :=
  (proj ⋙ repRings Y).copyObj _ (extraIso Y A p)

private def extraMaps : (Functor.const Extra).obj (op Y.obj) ⟶ extraRings Y A p ⋙ Sp :=
  Functor.whiskerLeft proj (repMaps Y) ≫ Functor.whiskerRight
    ((proj ⋙ repRings Y).isoCopyObj _ (extraIso Y A p)).hom Sp

private theorem old_rings : old Y A p ⋙ extraRings Y A p = repRings Y := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j g
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem extra_rings : extra Y A p ⋙ extraRings Y A p = A := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j g
  let e := equiv.leftOp.counitIso
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (congrArg (e.inv.app _ ≫ ·) (e.hom.naturality (A.map g))).trans (e.inv_hom_id_app_assoc _ _)

private theorem old_iso : IsIso (siteLabelRestriction (old Y A p) _ (old_rings Y A p)) := by
  have : (old Y A p).IsEquivalence := {
    full := ⟨fun g => ⟨g.hom, rfl⟩⟩
    faithful := ⟨fun h => congrArg (fun g => g.hom) h⟩
    essSurj := ⟨fun j => ⟨(proj).obj j, ⟨InducedCategory.isoMk (Iso.refl _)⟩⟩⟩ }
  exact equiv_site _ _ _

private def familyRes : siteCohomology (testDiagram Y) ⟶ siteCohomology (chartAlgebras A) :=
  restrictReps Y ≫ @inv _ _ _ _ _ (old_iso Y A p) ≫
    siteLabelRestriction (extra Y A p) _ (extra_rings Y A p)

private theorem familyRes_eq : toTests Y ≫ (ι).map (familyRes Y A p) =
    fromCone model comparison A p := by
  have ho := fromCone_pre model comparison (extraRings Y A p) (old Y A p) (extraMaps Y A p)
    (old_rings Y A p) (repMaps Y) (𝟙 Y.obj) (fun j => by
      erw [eqToHom_refl, Category.comp_id, op_id, Category.id_comp]
      change j.unop.hom.op ≫ (Sp).map (𝟙 _) = j.unop.hom.op
      erw [(Sp).map_id, Category.comp_id])
  have he := fromCone_pre model comparison (extraRings Y A p) (extra Y A p) (extraMaps Y A p)
    (extra_rings Y A p) p (𝟙 Y.obj) (fun i => by
      erw [eqToHom_refl, Category.comp_id, op_id, Category.id_comp]
      let e := (smoothRings.ι.op ⋙ Scheme.Spec).mapIso (equiv.counitIso.app (op (A.obj i)))
      have h : (specIso (A.obj i)).hom = e.hom := specIso_hom_eq_counit _
      change ((specIso (A.obj i)).hom ≫ (p.app i).unop).op ≫ e.inv.op = p.app i
      erw [← op_comp, h, Iso.inv_hom_id_assoc]
      rfl)
  rw [op_id, model.P.map_id, (Q).map_id, Category.id_comp] at ho he
  have := old_iso Y A p
  erw [familyRes, (ι).map_comp, ← Category.assoc, toTests_reps, ← ho,
    Category.assoc, ← (ι).map_comp, IsIso.hom_inv_id_assoc]
  exact he

end NamedFamily

section Joint

variable {X Y : SmSch} (f : X ⟶ Y)

private def overMaps (Y : SmSch) :
    (Functor.const (AffineOver Y)).obj (op Y.obj) ⟶ overRings Y ⋙ Sp where
  app i := i.unop.hom.hom.op
  naturality i j g := by
    erw [Functor.const_obj_map, Category.id_comp, ← op_comp]
    exact congrArg (fun m => m.hom.op) (CostructuredArrow.w g.unop).symm

private def jointMaps : (Functor.const (JointChart f)).obj (op Y.obj) ⟶ jointRings f ⋙ Sp :=
  Functor.whiskerLeft (inducedFunctor (Sum.elim (chartsAlong (𝟙 Y)).obj (chartsAlong f).obj))
    (overMaps Y)

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. Restrict all tests over the
target to the joint family of source and target charts. -/
public def restrictJoint : siteCohomology (testDiagram Y) ⟶
    siteCohomology (chartAlgebras (jointRings f)) :=
  familyRes Y (jointRings f) (jointMaps f)

/-- The target branch of joint restriction recovers restriction to étale charts. -/
public theorem restrictJoint_target :
    restrictJoint f ≫ targetRestrictionO f = restrictTests Y := by
  have := toTests_iso Y
  apply (ι).map_injective
  apply (cancel_epi (toTests Y)).mp
  rw [(ι).map_comp, ← Category.assoc]
  have h := fromCone_pre model comparison (jointRings f) (targetCharts f) (jointMaps f)
    (jointRings_charts f).1 (chartMaps Y) (𝟙 Y.obj) (fun i => by
      erw [eqToHom_refl, Category.comp_id])
  rw [op_id, model.P.map_id, (Q).map_id, Category.id_comp] at h
  exact (congrArg (· ≫ (ι).map (targetRestrictionO f))
    (familyRes_eq Y _ (jointMaps f))).trans (h.trans (toRaw_chart Y).symm)

/-- The source branch of joint restriction first postcomposes the source tests. -/
public theorem restrictJoint_source :
    restrictJoint f ≫ sourceRestrictionO f =
      siteRes (postTests f) (postTests_rings f) ≫ restrictTests X := by
  have := toTests_iso Y
  apply (ι).map_injective
  apply (cancel_epi (toTests Y)).mp
  rw [(ι).map_comp, (ι).map_comp, ← Category.assoc, ← Category.assoc (toTests Y),
    toTests_post, Category.assoc _ (toTests X)]
  have h := fromCone_pre model comparison (jointRings f) (sourceCharts f) (jointMaps f)
    (jointRings_charts f).2 (chartMaps X) f.hom (fun i => by
      erw [eqToHom_refl, Category.comp_id])
  exact (congrArg (· ≫ (ι).map (sourceRestrictionO f))
    (familyRes_eq Y _ (jointMaps f))).trans
      (h.trans (congrArg (_ ≫ ·) (toRaw_chart X).symm))

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. Agreement with both branches
after precomposition from all smooth affine tests over the target. -/
public theorem rawPB_joint :
    restrictJoint f ≫ targetRestrictionO f ≫ rawPB f = restrictJoint f ≫ sourceRestrictionO f := by
  rw [← Category.assoc, restrictJoint_target, restrictTests_rawPB, restrictJoint_source]

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The completed pullback
extends the raw map under the completion units. -/
public theorem rawPB_completed :
    completionMap Y ≫ completedPullback f = rawPB f ≫ completionMap X := by
  have := tests_iso Y
  apply (cancel_epi (restrictTests Y)).mp
  rw [← restrictJoint_target f, Category.assoc, completionMap_completedPullback]
  simpa only [Category.assoc] using congrArg (· ≫ completionMap X) (rawPB_joint f).symm

/-- Paper: Complete §I.2.3.1, p. 63. The specified map to étale sections
intertwines the raw and sheafified pullbacks. -/
public theorem rawPB_etale (N : NaturalComparison) (M : HabiroModel) :
    (ι).map (rawPB f) ≫ siteToEtale N M X =
      siteToEtale N M Y ≫ M.pullback f := by
  have := tests_iso Y
  apply (cancel_epi ((ι).map (restrictTests Y))).mp
  rw [← Category.assoc, ← (ι).map_comp, restrictTests_rawPB, ← restrictJoint_source,
    ← restrictJoint_target f, (ι).map_comp, (ι).map_comp, Category.assoc,
    Category.assoc, siteToEtale_joint]

end Joint

/-! ## The two affine restrictions and the chart-pair formula -/

section Affine
open CrisPullback Masullo.ADII.Hab.TaylorNatural
local notation "X(" A ")" => smoothSpec.obj (op A)
variable (F : Fin 2 ⥤ SmoothZ)
local notation "Pairs" => InducedCategory (Comma F (𝟭 SmoothZ)) (chartObject F)

private def baseMap (i : Fin 2) : F.obj 0 ⟶ F.obj i :=
  F.map (homOfLE (Fin.zero_le i))

private def pairMaps : (Functor.const Pairs).obj (op (X(F.obj 0)).obj) ⟶ rings F ⋙ Sp where
  app i := (Sp).map (baseMap F (chartObject F i).left ≫ (chartObject F i).hom)
  naturality i j g := by
    erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, ← (Sp).map_comp,
      Category.assoc, ← g.hom.w, ← Category.assoc, baseMap, baseMap, ← F.map_comp]
    exact congrArg (fun k => (Sp).map (F.map k ≫ _)) (Subsingleton.elim _ _)

private theorem siteRestriction_cast {I J : Type} [SmallCategory I] [SmallCategory J]
    (v : J ⥤ I) (A : I ⥤ CommAlgCat.{0} Habiro) (B : J ⥤ CommAlgCat.{0} Habiro)
    (h : v ⋙ A = B) :
    (show siteCohomology A ⟶ siteCohomology B from by
      rw [← h]
      exact siteRestriction v A) =
        siteRestriction v A ≫ eqToHom (congrArg (fun E => siteCohomology E) h) := by
  subst B
  exact (Category.comp_id _).symm

private theorem labelRestriction_cast {I J : Type} [SmallCategory I] [SmallCategory J]
    (v : J ⥤ I) (A : I ⥤ SmoothZ) :
    siteLabelRestriction v A rfl =
      siteRestriction (towerReindex v A) (chartAlgebras A) ≫
        eqToHom (congrArg (fun E => siteCohomology E) (towerReindex_chartAlgebras v A)) := by
  rw [siteLabelRestriction, eqToHom_refl, Category.comp_id]

private theorem pair_restriction (i : Fin 2) :
    restriction F i = siteLabelRestriction (charts F i) (rings F)
      (show charts F i ⋙ rings F = etaleRings X(F.obj i) from rfl) := by
  have h := siteRestriction_cast (indices F i) (chartAlgebras (rings F)) _ (indices_diagram F i)
  exact h.trans (labelRestriction_cast (charts F i) (rings F)).symm

private theorem pair_end (i : Fin 2) :
    fromCone model comparison (rings F) (pairMaps F) ≫ (ι).map (restriction F i) =
      (Q).map (resolved.map ((smoothSpec.map (baseMap F i).op).hom.op)) ≫
        (toRaw X(F.obj i)).hom := by
  rw [pair_restriction, toRaw_chart]
  refine fromCone_pre model comparison (rings F) (charts F i) (pairMaps F) rfl _
    (smoothSpec.map (baseMap F i).op).hom ?_
  intro j
  erw [eqToHom_refl, Category.comp_id]
  let g := ((chartScheme X(F.obj i)).obj j).unop.hom
  change (Sp).map (baseMap F i ≫ (ObjectProperty.homMk (Spec.preimage g) :
    F.obj i ⟶ (etaleRings X(F.obj i)).obj j)) = (Sp).map (baseMap F i) ≫ g.op
  rw [(Sp).map_comp]
  exact congrArg (_ ≫ ·) (congrArg Quiver.Hom.op (Spec.map_preimage g))

variable {A B : SmoothZ} (φ : A ⟶ B)

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. On spectra, the raw pullback
is precisely the pullback by the two restrictions of `CrisPullback`. -/
public theorem rawPB_affine : rawPB (smoothSpec.map φ.op) = crisPullbackUncompleted φ := by
  let G := ComposableArrows.mk₁ φ
  have h : fromCone model comparison (rings G) (pairMaps G) ≫ (ι).map (restriction G 0) =
      (toRaw X(A)).hom := by
    have a := pair_end G 0
    have hb : baseMap G 0 = 𝟙 _ := rfl
    rw [hb, op_id, smoothSpec.map_id, ObjectProperty.FullSubcategory.id_hom,
      op_id, resolved.map_id, (Q).map_id, Category.id_comp] at a
    exact a
  have := restriction_zero_isIso G
  apply (ι).map_injective
  apply (cancel_epi (toRaw X(A)).hom).mp
  erw [toRaw_post, ← h, Category.assoc, ← (ι).map_comp]
  have hb : restriction G 0 ≫ crisPullbackUncompleted φ = restriction G 1 :=
    @IsIso.hom_inv_id_assoc _ _ _ _ _ (restriction_zero_isIso G) _ _
  erw [hb]
  exact (pair_end G 1).symm

/-- The completed global and affine pullbacks agree under the same units. -/
public theorem completedPullback_affine :
    (ι).map (completedPullback (smoothSpec.map φ.op)) = crisPullback φ := by
  apply (existsUnique_crisPullback φ).unique _ (completionMap_crisPullback φ)
  rw [← (ι).map_comp, rawPB_completed, rawPB_affine, (ι).map_comp]

end Affine

section ChartPairs
open Masullo.ADII.Hab.TaylorNatural Masullo.Complete.UncompletedCrystalline

local notation "X(" A ")" => smoothSpec.obj (op A)

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. The affine identification
chosen simultaneously for all rings by the comparison of the two restrictions. -/
public def rawAffineIso (A : SmoothZ) : (ι).obj (cohomology X(A)) ≅
    (Q).obj (habiroCohomologyComplex.obj A) :=
  exists_crisPullback_comparison.choose A ≪≫ strictIso.app A

/-- The affine identification is the value at the whole chart. -/
public theorem rawAffineIso_whole (A : SmoothZ) :
    ∃ c, IsChartProjection X(A) c ∧
      (rawAffineIso A).hom = c (ChartSite.AffineEtale.whole A.obj) :=
  exists_crisPullback_comparison.choose_spec.1 A

private theorem rawAffineIso_natural {A B : SmoothZ} (u : A ⟶ B) :
    (ι).map (crisPullbackUncompleted u) ≫ (rawAffineIso B).hom =
      (rawAffineIso A).hom ≫ (Q).map (habiroCohomologyComplex.map u) := by
  dsimp only [rawAffineIso, Iso.trans_hom, Iso.app_hom]
  rw [← Category.assoc, exists_crisPullback_comparison.choose_spec.2 A B u,
    Category.assoc, strictIso.hom.naturality, Category.assoc]
  rfl

variable {X Y : SmSch} (f : X ⟶ Y) (U : Y.obj.AffineEtale) (V : X.obj.AffineEtale)
  (u : (Descent.chartRings Y).obj (op U) ⟶ (Descent.chartRings X).obj (op V))

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. On a pair of charts the map
between the affine tests is the two-restriction pullback. -/
public theorem rawPB_chartPair (h : Spec.map u.hom ≫ U.hom = V.hom ≫ f.hom) :
    rawPB f ≫ rawPB (ObjectProperty.homMk V.hom : X((Descent.chartRings X).obj (op V)) ⟶ X) =
      rawPB (ObjectProperty.homMk U.hom : X((Descent.chartRings Y).obj (op U)) ⟶ Y) ≫
        crisPullbackUncompleted u := by
  rw [← rawPB_affine, ← rawPB_comp, ← rawPB_comp]
  exact congrArg rawPB (ObjectProperty.hom_ext _ h.symm)

/-- Evaluate the raw cohomology map to a chart at its whole affine chart. -/
@[expose] public def rawProjection (Y : SmSch) (U : Y.obj.AffineEtale) :
    (ι).obj (cohomology Y) ⟶ (Q).obj ((chartRule Y).obj (op U)) :=
  (ι).map (rawPB (ObjectProperty.homMk U.hom : X((Descent.chartRings Y).obj (op U)) ⟶ Y)) ≫
    (rawAffineIso ((Descent.chartRings Y).obj (op U))).hom

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. The chart-pair formula, with
the actual pullback defined by postcomposition on all tests. -/
public theorem rawPB_pair (h : Spec.map u.hom ≫ U.hom = V.hom ≫ f.hom) :
    (ι).map (rawPB f) ≫ rawProjection X V =
      rawProjection Y U ≫ (Q).map (habiroCohomologyComplex.map u) := by
  unfold rawProjection
  erw [← Category.assoc, ← (ι).map_comp, rawPB_chartPair f U V u h, (ι).map_comp,
    Category.assoc, rawAffineIso_natural, ← Category.assoc _ (rawAffineIso _).hom]
  rfl

end ChartPairs

/-! ## The square after completion -/

section Completion
open Masullo.ADII.Hab.TaylorNatural

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Complete the comparison
with the affine bar using the completion unit of the structure sheaf. -/
public def completedRawIso (X : SmSch) :
    (ι).obj (completedSiteCohomology X) ≅
      taylorCompletionFunctor.obj ((Q).obj (Comparison.allAffine.obj (op X.obj))) :=
  (completedSiteCohomology_iso X _ (rawIso X)).exists.choose

/-- Compatibility of the completed comparison with the two units. -/
public theorem completedRawIso_unit (X : SmSch) :
    (ι).map (completionMap X) ≫ (completedRawIso X).hom =
      (rawIso X).hom ≫ taylorCompletionUnit.app _ :=
  (completedSiteCohomology_iso X _ (rawIso X)).exists.choose_spec

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Under this comparison
the completed pullback is the completion of postcomposition on the bar. -/
public theorem completed_raw_square {X Y : SmSch} (f : X ⟶ Y) :
    (ι).map (completedPullback f) ≫ (completedRawIso X).hom =
      (completedRawIso Y).hom ≫
        taylorCompletionFunctor.map ((Q).map (Comparison.allAffine.map f.hom.op)) := by
  have hc := taylorCompletion_complete
    (isTaylorCompletion_obj ((Q).obj (Comparison.allAffine.obj (op X.obj))))
    (algebraMap (Polynomial ℤ) Habiro h) (Ideal.mem_span_singleton_self _)
  apply (bijective_precomp_of_taylor_reduction (completedSiteCohomology_isCompletion Y).2 hc).injective
  have h := congrArg (ι).map (rawPB_completed f)
  simp only [CategoryTheory.Functor.map_comp] at h
  dsimp only
  rw [← Category.assoc, h, Category.assoc, completedRawIso_unit, ← Category.assoc,
    raw_square, Category.assoc, ← Category.assoc ((ι).map (completionMap Y)),
    completedRawIso_unit, Category.assoc]
  exact congrArg ((rawIso Y).hom ≫ ·)
    (taylorCompletionUnit.naturality ((Q).map (Comparison.allAffine.map f.hom.op)))

end Completion

end Masullo.Complete.CrystallineSite.RawSitePullback
