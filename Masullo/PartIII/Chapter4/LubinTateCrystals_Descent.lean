module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward
public import Masullo.PartIII.Chapter4.LubinTateCrystals_Reduction
import Masullo.PartIII.Chapter4.LubinTateCrystals_Descent_Imports

/-! Complete, Theorem III.4.3.5.1, p. 334. Computation on the deformation site by
whole charts, inverse limits over orders and the Roos complex. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.ChartLimit
attribute [local instance] HasDerivedCategory.standard

section RoosComparison
open CategoryTheory Limits HomologicalComplex CochainComplex Roos

section Lift
open DerivedCategory
variable {D : Type*} [Category* D] [Abelian D] {K L : CochainComplex D ℤ}

private theorem realize [CochainComplex.IsKInjective L] (a : Q.obj K ⟶ Q.obj L) :
    ∃ f : K ⟶ L, Q.map f = a := by
  obtain ⟨g, hg⟩ := (IsKInjective.Qh_map_bijective ((HomotopyCategory.quotient _ _).obj K) L).2
    ((quotientCompQhIso D).hom.app _ ≫ a ≫ (quotientCompQhIso D).inv.app _)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨f, ?_⟩
  rw [← cancel_epi ((quotientCompQhIso D).hom.app K),
    ← quotientCompQhIso_hom_naturality, hg, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

private theorem map_eq [CochainComplex.IsKInjective L] {T : Type*} [Category* T] [Abelian T]
    (P : D ⥤ T) [P.Additive]
    (f g : K ⟶ L) (h : Q.map f = Q.map g) :
    Q.map ((P.mapHomologicalComplex _).map f) = Q.map ((P.mapHomologicalComplex _).map g) := by
  apply Q_map_eq_of_homotopy
  apply P.mapHomotopy
  apply HomotopyCategory.homotopyOfEq
  apply (IsKInjective.Qh_map_bijective _ L).1
  rw [← cancel_mono ((quotientCompQhIso D).hom.app L), quotientCompQhIso_hom_naturality,
    quotientCompQhIso_hom_naturality, h]

end Lift

section Cobar
variable {B : Type 1} [CommRing B] {J : Type 1} [Category.{1} J]
  {V W : J ⥤ ModuleCat.{1} B} (φ : V ⟶ W)

private def changeCobar (n : ℕ) : cbObj V n ⟶ cbObj W n where
  app _ := ModuleCat.ofHom (LinearMap.pi fun σ ↦ LinearMap.pi fun g ↦
    (φ.app _).hom.comp (cbEv V σ g))
  naturality _ _ _ := rfl

private def cobarMap : cobar V ⟶ cobar W :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).map
    (show cbCosimp V ⟶ cbCosimp W from
      { app i := changeCobar φ i.len
        naturality := by
          intro i j θ
          refine NatTrans.ext (funext fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
            cbObj_ext W fun σ g ↦ ?_))
          let f := θ.toOrderHom
          exact ConcreteCategory.congr_hom (φ.naturality
            (σ.map (homOfLE (Fin.le_last (f (Fin.last i.len))))))
            (cbEv V (f.monotone.functor ⋙ σ) (g ≫ σ.map (homOfLE (Fin.zero_le (f 0)))) x) })

private theorem cobar_naturality :
    (single₀ _).map φ ≫ cobarι W = cobarι V ≫ cobarMap φ := by
  apply (fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  simp only [fromSingle₀Equiv_apply_coe, comp_f, single₀_map_f_zero, cobarι]
  exact NatTrans.ext (funext fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
    cbObj_ext W fun σ g ↦ ConcreteCategory.congr_hom (φ.naturality g).symm x))

private theorem limCobar_naturality :
    (lim.mapHomologicalComplex _).map (cobarMap φ) ≫ (limCobarIso W).hom =
      (limCobarIso V).hom ≫ Roos.complexFunctor.map φ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext σ
  exact congrArg (cbEv W σ (𝟙 _)) (ConcreteCategory.congr_hom
    (limMap_π (changeCobar φ n) (σ.obj 0)) x)

end Cobar

section Comparison

open DerivedCategory
variable {B : Type 1} [CommRing B] {J : Type 1} [Category.{1} J]
    {C : Type*} [Category* C] (F : C ⥤ (J ⥤ ModuleCat.{1} B))
    (T : C ⥤ CochainComplex (J ⥤ ModuleCat.{1} B) ℕ)
    (u : F ⋙ single₀ _ ⟶ T)

local notation "emb" => ComplexShape.embeddingUpNat

private theorem resolve (hu : ∀ c, QuasiIso (u.app c)) (hi : ∀ c n, Injective ((T.obj c).X n))
    (c : C) :
    ∃ f : (cobar (F.obj c)).extend emb ⟶ (T.obj c).extend emb, QuasiIso f ∧
      Q.map (extendMap (cobarι (F.obj c)) emb) ≫ Q.map f = Q.map (extendMap (u.app c) emb) := by
  have hc : ∀ n, Injective ((T.obj c).X n) := hi c
  have h₁ := (quasiIso_extendMap_iff (cobarι (F.obj c)) emb).mpr inferInstance
  have h₂ := (quasiIso_extendMap_iff (u.app c) emb).mpr (hu c)
  obtain ⟨f, hf⟩ := realize (inv (Q.map (extendMap (cobarι (F.obj c)) emb)) ≫
    Q.map (extendMap (u.app c) emb))
  refine ⟨f, (isIso_Q_map_iff_quasiIso _ _).mp ?_, ?_⟩
  · rw [hf]
    infer_instance
  · rw [hf, IsIso.hom_inv_id_assoc]

private theorem compare_maps
    (f : ∀ c, (cobar (F.obj c)).extend emb ⟶ (T.obj c).extend emb)
    (hf : ∀ c, Q.map (extendMap (cobarι (F.obj c)) emb) ≫ Q.map (f c) =
      Q.map (extendMap (u.app c) emb)) {c d : C} (a : c ⟶ d) :
    Q.map (extendMap (cobarMap (F.map a)) emb ≫ f d) =
      Q.map (f c ≫ extendMap (T.map a) emb) := by
  have h₁ := (quasiIso_extendMap_iff (cobarι (F.obj c)) emb).mpr inferInstance
  have hu : (single₀ _).map (F.map a) ≫ u.app d = u.app c ≫ T.map a := u.naturality a
  rw [← cancel_epi (Q.map (extendMap (cobarι (F.obj c)) emb)),
    Q.map_comp, Q.map_comp, ← Category.assoc, ← Q.map_comp, ← extendMap_comp,
    ← cobar_naturality, extendMap_comp, Q.map_comp, Category.assoc, hf d,
    ← Category.assoc, hf c, ← Q.map_comp, ← extendMap_comp, hu, extendMap_comp, Q.map_comp]

private def fromRoos (V : J ⥤ ModuleCat.{1} B) :
    (Roos.complexFunctor.obj V).extend emb ≅
      (lim.mapHomologicalComplex _).obj ((cobar V).extend emb) :=
  ((emb).extendFunctor _).mapIso (limCobarIso V).symm ≪≫
    mapHomologicalComplexExtendIso lim (cobar V) emb

private theorem fromRoos_natural {V W : J ⥤ ModuleCat.{1} B} (φ : V ⟶ W) :
    extendMap (Roos.complexFunctor.map φ) emb ≫ (fromRoos W).hom =
      (fromRoos V).hom ≫ (lim.mapHomologicalComplex _).map (extendMap (cobarMap φ) emb) := by
  have e : Roos.complexFunctor.map φ ≫ (limCobarIso W).inv =
      (limCobarIso V).inv ≫ (lim.mapHomologicalComplex _).map (cobarMap φ) := by
    rw [← cancel_mono (limCobarIso W).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, limCobar_naturality, Iso.inv_hom_id_assoc]
  dsimp only [fromRoos, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.symm_hom,
    ComplexShape.Embedding.extendFunctor_map]
  rw [← Category.assoc, ← extendMap_comp, e, extendMap_comp, Category.assoc, Category.assoc,
    ← cancel_mono (mapHomologicalComplexExtendIso lim (cobar W) emb).inv, Category.assoc,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, Category.assoc,
    mapHomologicalComplexExtendIso_inv_naturality, Iso.hom_inv_id_assoc]

private theorem lim_comparison
    (hu : ∀ c, QuasiIso (u.app c)) (hi : ∀ c n, Injective ((T.obj c).X n)) :
    Nonempty (F ⋙ Roos.complexFunctor ⋙ (emb).extendFunctor _ ⋙ Q ≅
      T ⋙ (emb).extendFunctor _ ⋙ lim.mapHomologicalComplex _ ⋙ Q) := by
  choose f hq hf using resolve F T u hu hi
  let L := (lim (C := ModuleCat.{1} B) (J := J)).mapHomologicalComplex (.up ℤ)
  have h (c : C) : QuasiIso (L.map (f c)) := by
    have : ∀ n, Injective ((T.obj c).X n) := hi c
    exact lim_quasiIso (f c) (isZero_extend_X_neg _) (isZero_extend_X_neg _)
      (roAcyclic_extend_X _ fun n ↦ roAcyclic_cbObj (F.obj c) n)
      (roAcyclic_extend_X _ fun n ↦ roAcyclic_injective _)
  refine ⟨NatIso.ofComponents (fun c ↦ Q.mapIso (fromRoos (F.obj c)) ≪≫
    asIso (Q.map (L.map (f c)))) ?_⟩
  intro c d a
  have : ∀ n, Injective ((T.obj d).X n) := hi d
  have e := map_eq lim _ _ (compare_maps F T u f hf a)
  dsimp only [CategoryTheory.Functor.comp_map, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    asIso_hom, ComplexShape.Embedding.extendFunctor_map]
  rw [← Category.assoc, ← Q.map_comp, fromRoos_natural, Q.map_comp, Category.assoc,
    Category.assoc, ← Q.map_comp, ← L.map_comp, e, L.map_comp, Q.map_comp]

/-- The Roos calculation of the derived limit is natural for complexes equipped with
a functorial injective resolution of the input diagram. -/
private theorem roos_comparison
    (hu : ∀ c, QuasiIso (u.app c)) (hi : ∀ c n, Injective ((T.obj c).X n)) :
    Nonempty (F ⋙ Roos.complexFunctor ⋙ (emb).extendFunctor _ ⋙ Q ≅
      T ⋙ lim.mapHomologicalComplex _ ⋙ (emb).extendFunctor _ ⋙ Q) := by
  obtain ⟨e⟩ := lim_comparison F T u hu hi
  let k : T ⋙ (emb).extendFunctor _ ⋙ lim.mapHomologicalComplex _ ≅
      T ⋙ lim.mapHomologicalComplex _ ⋙ (emb).extendFunctor _ :=
    NatIso.ofComponents (fun c ↦ (mapHomologicalComplexExtendIso lim (T.obj c) emb).symm)
      (fun a ↦ mapHomologicalComplexExtendIso_inv_naturality lim _ (T.map a) emb)
  exact ⟨e ≪≫ Functor.isoWhiskerRight k Q⟩

end Comparison

section SectionComparison
open DerivedCategory
variable {B : Type 1} [CommRing B] {J : Type 1} [Category.{1} J]
    {C : Type*} [Category* C] {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D)
    (P : D ⥤ (J ⥤ ModuleCat.{1} B)) [P.Additive]
    (S : D ⥤ ModuleCat.{1} B) [S.PreservesZeroMorphisms]
    (R : Resolutions D)

local notation "emb" => ComplexShape.embeddingUpNat

private theorem compare_sections (e : S ≅ P ⋙ lim)
    (hu : ∀ c, QuasiIso ((P.mapHomologicalComplex _).map (R.ι.app (F.obj c))))
    (hi : ∀ c n, Injective (P.obj ((R.I.obj (F.obj c)).X n))) :
    Nonempty (F ⋙ R.I ⋙ S.mapHomologicalComplex (.up ℕ) ⋙ (emb).extendFunctor _ ⋙ Q ≅
      F ⋙ P ⋙ Roos.complexFunctor ⋙ (emb).extendFunctor _ ⋙ Q) := by
  let T := F ⋙ R.I ⋙ P.mapHomologicalComplex (.up ℕ)
  let u : (F ⋙ P) ⋙ single₀ _ ⟶ T :=
    Functor.whiskerLeft F ((singleMapHomologicalComplex P (.up ℕ) 0).inv ≫
      Functor.whiskerRight R.ι (P.mapHomologicalComplex _))
  have h (c : C) : QuasiIso (u.app c) := by
    have := hu c
    exact inferInstanceAs (QuasiIso ((singleMapHomologicalComplex P (.up ℕ) 0).inv.app (F.obj c) ≫
      (P.mapHomologicalComplex _).map (R.ι.app (F.obj c))))
  obtain ⟨v⟩ := roos_comparison (F ⋙ P) T u h hi
  exact ⟨Functor.isoWhiskerLeft (F ⋙ R.I) (Functor.isoWhiskerRight
    (Functor.mapHomologicalComplexCompIso e.symm (.up ℕ)).symm
    ((emb).extendFunctor _ ⋙ Q)) ≪≫ v.symm⟩

end SectionComparison

end RoosComparison

section Exactness
open CategoryTheory Limits HomologicalComplex CochainComplex
variable {I : Type 1} [Category.{0} I] {J : Type 1} [Category.{1} J]
    {B : Type 1} [CommRing B]

section Injective

-- The canonical embedding into this product splits for injective diagrams.
private def allMaps (G : I ⥤ ModuleCat.{1} B) : I ⥤ ModuleCat.{1} B where
  obj i := ModuleCat.of B (∀ j : I, (i ⟶ j) → G.obj j)
  map {i k} f := ModuleCat.ofHom
    (X := ModuleCat.of B (∀ j : I, (i ⟶ j) → G.obj j))
    (Y := ModuleCat.of B (∀ j : I, (k ⟶ j) → G.obj j))
    { toFun x j g := x j (f ≫ g)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    funext fun j ↦ funext fun g ↦ congrArg (x j) (Category.id_comp g))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    funext fun j ↦ funext fun h ↦ congrArg (x j) (Category.assoc f g h))

private def embedding (G : I ⥤ ModuleCat.{1} B) : G ⟶ allMaps G where
  app _ := ModuleCat.ofHom (LinearMap.pi fun _ ↦ LinearMap.pi fun f ↦ (G.map f).hom)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    funext fun _ ↦ funext fun g ↦ ConcreteCategory.congr_hom (G.map_comp f g).symm x)

private theorem injective_onto (G : I ⥤ ModuleCat.{1} B) [Injective G] {i k : I}
    (f : i ⟶ k) [Epi f] : Function.Surjective (G.map f) := by
  have hm : Mono (embedding G) := by
    rw [NatTrans.mono_iff_mono_app]
    intro j
    rw [ModuleCat.mono_iff_injective]
    intro x y h
    have e : G.map (𝟙 j) x = G.map (𝟙 j) y := congrArg (fun z : (allMaps G).obj j ↦ z j (𝟙 j)) h
    rw [G.map_id] at e
    exact e
  obtain ⟨r, hr⟩ := Injective.factors (𝟙 G) (embedding G)
  intro x
  let y : (allMaps G).obj i := fun j ↦ Function.extend (fun g : k ⟶ j ↦ f ≫ g)
    (fun g ↦ G.map g x) (fun _ ↦ 0)
  have hy : (allMaps G).map f y = (embedding G).app k x :=
    funext fun j ↦ funext fun g ↦ Function.Injective.extend_apply
      (fun _ _ h ↦ (cancel_epi f).mp h) (fun g ↦ G.map g x) (fun _ ↦ 0) g
  exact ⟨r.app i y, (ConcreteCategory.congr_hom (r.naturality f).symm y).trans
    ((congrArg (r.app k) hy).trans (ConcreteCategory.congr_hom (congr_app hr k) x))⟩

end Injective

section Tower

variable (A : ℕ → J ⥤ I) (s : (n : ℕ) → A (n + 1) ⟶ A n)
    {U V W Z : I ⥤ ModuleCat.{1} B}

private def Covers {T : Type 1} [Category* T] {V W Z : T ⥤ ModuleCat.{1} B}
    (f : V ⟶ W) (g : W ⟶ Z) : Prop :=
  ∀ i (x : W.obj i), g.app i x = 0 → ∃ y, f.app i y = x

private theorem covers_of_exact (S : ShortComplex (I ⥤ ModuleCat.{1} B)) (h : S.Exact) :
    Covers S.f S.g :=
  fun i ↦ (ShortComplex.moduleCat_exact_iff _).mp
    (h.map ((CategoryTheory.evaluation I (ModuleCat.{1} B)).obj i))

-- To lift a cycle, correct the compatibility defects of arbitrary primitives
-- by boundaries, lifting their coefficients recursively through the surjections.
private theorem lift_exact (d : U ⟶ V) (f : V ⟶ W) (g : W ⟶ Z)
    (hdf : d ≫ f = 0) (hd : Covers d f) (hf : Covers f g)
    (ho : ∀ j n, Function.Surjective (U.map ((s n).app j))) :
    Covers ((diagrams A s).map f) ((diagrams A s).map g) := by
  intro j z hz
  let u := fun n ↦ (U.map ((s n).app j)).hom
  let v := fun n ↦ (V.map ((s n).app j)).hom
  let T := fun n ↦ (A n).obj j
  choose x hx using fun n ↦ hf (T n) (z.val n) (congrArg (fun a : families A s Z j ↦ a.val n) hz)
  have he (n : ℕ) : f.app (T n) (v n (x (n + 1)) - x n) = 0 := by
    rw [map_sub, sub_eq_zero]
    refine (ConcreteCategory.congr_hom (f.naturality ((s n).app j)) (x (n + 1))).trans ?_
    exact ((congrArg (W.map ((s n).app j)) (hx (n + 1))).trans (z.property n)).trans (hx n).symm
  choose c hc using fun n ↦ hd (T n) _ (he n)
  choose lift hl using ho j
  let y : ∀ n, U.obj (T n) := Nat.rec (motive := fun n ↦ U.obj (T n)) 0
    (fun n b ↦ lift n (b - c n))
  have hy (n : ℕ) : u n (y (n + 1)) = y n - c n := hl n _
  refine ⟨⟨fun n ↦ x n + d.app (T n) (y n), fun n ↦ ?_⟩, Subtype.ext (funext fun n ↦ ?_)⟩
  · have e : v n (d.app (T (n + 1)) (y (n + 1))) = d.app (T n) (u n (y (n + 1))) :=
      ConcreteCategory.congr_hom (d.naturality ((s n).app j)).symm _
    change v n (x (n + 1) + d.app (T (n + 1)) (y (n + 1))) = x n + d.app (T n) (y n)
    rw [map_add, e, hy, map_sub, hc]
    abel
  · have e : f.app (T n) (d.app (T n) (y n)) = 0 :=
      ConcreteCategory.congr_hom (congr_app hdf (T n)) _
    exact (map_add (f.app (T n)).hom _ _).trans
      ((congrArg₂ (· + ·) (hx n) e).trans (add_zero _))

private instance instDiagramsAdditive : (diagrams A s (R := B)).Additive where
  map_add := by intros; rfl

private theorem lift_initial (f : V ⟶ W) (g : W ⟶ Z)
    (hf : Covers f g) (hm : Mono f) :
    Covers ((diagrams A s).map f) ((diagrams A s).map g) ∧ Mono ((diagrams A s).map f) := by
  have hi i := (ModuleCat.mono_iff_injective (f.app i)).mp ((NatTrans.mono_iff_mono_app f).mp hm i)
  constructor
  · intro j z hz
    choose x hx using fun n ↦ hf ((A n).obj j) (z.val n)
      (congrArg (fun a : families A s Z j ↦ a.val n) hz)
    refine ⟨⟨x, fun n ↦ hi _ ?_⟩, Subtype.ext (funext hx)⟩
    refine (ConcreteCategory.congr_hom (f.naturality ((s n).app j)) (x (n + 1))).trans ?_
    exact ((congrArg (W.map ((s n).app j)) (hx (n + 1))).trans (z.property n)).trans (hx n).symm
  · rw [NatTrans.mono_iff_mono_app]
    intro j
    rw [ModuleCat.mono_iff_injective]
    exact fun x y h ↦ Subtype.ext (funext fun n ↦ hi _
      (congrArg (fun a : families A s W j ↦ a.val n) h))

variable {K L : CochainComplex (I ⥤ ModuleCat.{1} B) ℕ}

private theorem pointwise (u : K ⟶ L) (hK : ∀ n, IsZero (K.X (n + 1))) (h : QuasiIso u) :
    (Covers (u.f 0) (L.d 0 1) ∧ Mono (u.f 0)) ∧
    ∀ n : ℕ, Covers (L.d n (n + 1)) (L.d (n + 1) (n + 2)) := by
  constructor
  · have h₀ : QuasiIsoAt u 0 := inferInstance
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _ (K.shape 0 0 (by simp))
      (show K.d 0 1 = 0 from (hK 0).eq_of_tgt _ _) (L.shape 0 0 (by simp))] at h₀
    exact ⟨covers_of_exact _ h₀.1, h₀.2⟩
  · intro n
    have hn := (quasiIsoAt_iff_exactAt u (n + 1) (ExactAt.of_isZero (hK n))).mp inferInstance
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)] at hn
    exact covers_of_exact _ hn

private theorem diagrams_quasiIso (u : K ⟶ L) (hK : ∀ n, IsZero (K.X (n + 1))) (h : QuasiIso u)
    (hu : ∀ j n, Function.Surjective ((K.X 0).map ((s n).app j)))
    (he : ∀ j n, Epi ((s n).app j)) (hi : ∀ n, Injective (L.X n)) :
    QuasiIso (((diagrams A s).mapHomologicalComplex _).map u) := by
  obtain ⟨⟨ha, hb⟩, hc⟩ := pointwise u hK h
  have ht n := (diagrams A s).map_isZero (hK n)
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _
      ((((diagrams A s).mapHomologicalComplex _).obj K).shape 0 0 (by simp))
      (show (diagrams A s).map (K.d 0 1) = 0 from (ht 0).eq_of_tgt _ _)
      ((((diagrams A s).mapHomologicalComplex _).obj L).shape 0 0 (by simp))]
    obtain ⟨ha', hb'⟩ := lift_initial A s _ _ ha hb
    exact ⟨Roos.shortComplex_exact_of_pointwise _ ha', hb'⟩
  | succ n =>
    apply (quasiIsoAt_iff_exactAt (((diagrams A s).mapHomologicalComplex _).map u)
      (n + 1) (ExactAt.of_isZero (ht n))).mpr
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
    apply Roos.shortComplex_exact_of_pointwise
    cases n with
    | zero =>
      have hzero : u.f 0 ≫ L.d 0 1 = 0 :=
        (u.comm 0 1).trans (by rw [(hK 0).eq_of_tgt (K.d 0 1) 0, Limits.zero_comp])
      exact lift_exact A s _ _ _ hzero ha (hc 0) hu
    | succ n =>
      exact lift_exact A s _ _ _ (L.d_comp_d n (n + 1) (n + 2)) (hc n) (hc (n + 1))
        (fun _ _ ↦ injective_onto _ _)

end Tower

end Exactness

section DeformationSite
open CategoryTheory Limits Opposite NumberField IsDedekindDomain AlgebraicGeometry
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (X : (smoothBSchemes H).FullSubcategory) (B : Type 1) [CommRing B]

section ForgetOrder

private def forgetOrder : (DeformationChart X)ᵒᵖ ⥤ Index X where
  obj u := ⟨⟨u.unop.Y, u.unop.U, u.unop.gen⟩, u.unop.a⟩
  map f := ULift.up (DeformationChartHom.mk f.unop.y f.unop.genMap f.unop.θ le_rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X B}
variable {D : Index X ⥤ ModuleCat.{1} B} {G : (DeformationChart X)ᵒᵖ ⥤ ModuleCat.{1} B}

private def pack (φ : forgetOrder X ⋙ D ⟶ G) :
    D ⟶ diagram (level X) (step X) G where
  app i := ModuleCat.ofHom (X := D.obj i) (Y := ModuleCat.of B (families (level X) (step X) G i))
    { toFun x := ⟨fun n ↦ φ.app ((level X n).obj i) x, fun n ↦ by
        have h : D.map (𝟙 i) ≫ φ.app ((level X n).obj i) =
            φ.app ((level X (n + 1)).obj i) ≫ G.map ((step X n).app i) :=
          φ.naturality ((step X n).app i)
        rw [D.map_id] at h
        exact ConcreteCategory.congr_hom h.symm x⟩
      map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
      map_smul' a _ := Subtype.ext (funext fun n ↦
        map_smul (φ.app ((level X n).obj i)).hom a _) }
  naturality i j f := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    Subtype.ext (funext fun n ↦ ConcreteCategory.congr_hom (φ.naturality ((level X n).map f)) x))

private def orderMap (i : Index X) {n m : ℕ} (h : n ≤ m) :
    (level X m).obj i ⟶ (level X n).obj i :=
  (ConnIndex.chartHom (i.P.idHom.atLevel (show n.succPNat ≤ m.succPNat from Nat.succ_le_succ h))
    (𝟙 i.a)).op

private theorem compatible (i : Index X) (x : families (level X) (step X) G i)
    {n m : ℕ} (h : n ≤ m) : G.map (orderMap i h) (x.val m) = x.val n := by
  induction h with
  | refl =>
    change G.map (𝟙 ((level X n).obj i)) (x.val n) = x.val n
    rw [G.map_id]
    rfl
  | @step m h ih =>
    have e : orderMap i (Nat.le.step h) = (step X m).app i ≫ orderMap i h := by
      apply Quiver.Hom.unop_inj
      exact DeformationChartHom.ext (Category.id_comp _).symm (Category.id_comp _).symm
    rw [e, G.map_comp, ModuleCat.comp_apply, x.property, ih]

private def unpackApp (ψ : D ⟶ diagram (level X) (step X) G) (u : (DeformationChart X)ᵒᵖ) :
    D.obj ((forgetOrder X).obj u) ⟶ G.obj u := by
  rcases u with ⟨⟨Y, U, h, a, ⟨_ | n, hn⟩⟩⟩
  · exact (Nat.lt_irrefl 0 hn).elim
  · exact ModuleCat.ofHom
      (X := D.obj ⟨⟨Y, U, h⟩, a⟩) (Y := G.obj ((level X n).obj ⟨⟨Y, U, h⟩, a⟩))
      { toFun x := (ψ.app ⟨⟨Y, U, h⟩, a⟩ x).val n
        map_add' x y := congrArg (fun z : families (level X) (step X) G ⟨⟨Y, U, h⟩, a⟩ ↦ z.val n)
          (map_add (ψ.app _).hom x y)
        map_smul' r x := congrArg (fun z : families (level X) (step X) G ⟨⟨Y, U, h⟩, a⟩ ↦ z.val n)
          (map_smul (ψ.app _).hom r x) }

private theorem allLevels (u : (DeformationChart X)ᵒᵖ) :
    ∃ i n, u = (level X n).obj i := by
  rcases u with ⟨⟨Y, U, h, a, ⟨_ | n, hn⟩⟩⟩
  · exact (Nat.lt_irrefl 0 hn).elim
  · exact ⟨⟨⟨Y, U, h⟩, a⟩, n, rfl⟩

private def unpack (ψ : D ⟶ diagram (level X) (step X) G) : forgetOrder X ⋙ D ⟶ G where
  app := unpackApp ψ
  naturality u v f := by
    obtain ⟨i, m, rfl⟩ := allLevels u
    obtain ⟨j, n, rfl⟩ := allLevels v
    let b : i ⟶ j := (forgetOrder X).map f
    have h : n ≤ m := Nat.le_of_succ_le_succ f.unop.levelLE
    have e : f = orderMap i h ≫ (level X n).map b := by
      apply Quiver.Hom.unop_inj
      exact DeformationChartHom.ext (Category.comp_id _).symm (Category.id_comp _).symm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (ψ.app j (D.map b x)).val n = G.map f ((ψ.app i x).val m)
    refine (congrArg (fun z : families (level X) (step X) G j ↦ z.val n)
      (ConcreteCategory.congr_hom (ψ.naturality b) x)).trans ?_
    rw [e, G.map_comp, ModuleCat.comp_apply, compatible i (ψ.app i x)]
    rfl

variable (X B)
-- A map into compatible families is exactly a map from the diagram
-- made constant in the order by precomposition.
private def orderAdj :
    (Functor.whiskeringLeft _ _ (ModuleCat.{1} B)).obj (forgetOrder X) ⊣
      diagrams (level X) (step X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun D G ↦
        { toFun := pack
          invFun := unpack
          left_inv := by
            intro φ
            refine NatTrans.ext (funext fun u ↦ ?_)
            obtain ⟨i, n, rfl⟩ := allLevels u
            rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := by
        intro D D' G a b
        refine NatTrans.ext (funext fun u ↦ ?_)
        obtain ⟨i, n, rfl⟩ := allLevels u
        rfl
      homEquiv_naturality_right := by intros; rfl }

end ForgetOrder

private def forgetChart : DeformationSiteObj M X ⥤ DeformationChart X where
  obj o := o.chart
  map f := f.chartHom
  map_id _ := rfl
  map_comp _ _ := rfl

private def chartAdj : forgetChart M X ⊣ wholeChartFunctor M X where
  unit :=
    { app o := ⟨𝟙 o.chart, o.etale.hom, by
        change o.etale.hom ≫ 𝟙 _ = o.etale.hom ≫ deformationChartSchemeMap M (𝟙 o.chart)
        rw [schemeMap_id]
        rfl⟩
      naturality _ _ f := DeformationSiteHom.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm) f.comm }
  counit := 𝟙 _
  left_triangle_components _ := Category.id_comp _
  right_triangle_components y := by
    change _ ≫ (wholeChartFunctor M X).map (𝟙 y) = _
    rw [CategoryTheory.Functor.map_id]
    exact DeformationSiteHom.ext (Category.id_comp _) (Category.id_comp _)

private def tower : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} B) ⥤
    Index X ⥤ ModuleCat.{1} B :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (wholeChartFunctor M X).op ⋙
    diagrams (level X) (step X)

private instance instTowerAdditive : (tower M X B).Additive where
  map_add := by intros; rfl

variable [HasLimitsOfSize.{0, 1} (ModuleCat.{1} B)] in
private def limIso :
    sheafToPresheaf (deformationSiteTopology M X) (ModuleCat.{1} B) ⋙ lim ≅
      tower M X B ⋙ lim :=
  Functor.isoWhiskerLeft _ (Adjunction.rightAdjointUniq constLimAdj
    (constLimAdj.comp ((orderAdj X B).comp (Adjunction.whiskerLeft _ (chartAdj M X).op))))

private theorem injective_tower [HasSheafify (deformationSiteTopology M X) (ModuleCat.{1} B)]
    (I : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} B)) (hi : Injective I) :
    Injective ((tower M X B).obj I) := by
  have h := (sheafificationAdjunction _ _).map_injective I hi
  exact (orderAdj X B).map_injective _ ((Adjunction.whiskerLeft _ (chartAdj M X).op).map_injective _ h)
private theorem step_epi (i : Index X) (n : ℕ) : Epi ((step X n).app i) where
  left_cancellation f g e := by
    apply Quiver.Hom.unop_inj
    have he := congrArg Quiver.Hom.unop e
    exact DeformationChartHom.ext
      ((Category.comp_id _).symm.trans ((congrArg DeformationChartHom.y he).trans
        (Category.comp_id _)))
      ((Category.id_comp _).symm.trans ((congrArg DeformationChartHom.θ he).trans
        (Category.id_comp _)))

variable [HasSheafify (deformationSiteTopology M X) (ModuleCat.{1} B)]
    [HasLimitsOfSize.{0, 1} (ModuleCat.{1} B)]
    (R : Resolutions (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} B)))

/-- Restrict a sheaf to the whole charts at all orders. -/
@[expose] def chartRestriction : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} B) ⥤
    (DeformationChart X)ᵒᵖ ⥤ ModuleCat.{1} B :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (wholeChartFunctor M X).op

private instance instChartRestrictionAdditive : (chartRestriction M X B).Additive where
  map_add := by intros; rfl

private theorem tower_quasiIso (V : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} B))
    (hu : ∀ i n, Function.Surjective (((chartRestriction M X B).obj V).map ((step X n).app i)))
    (hq : ∀ ch, QuasiIso
      ((((CategoryTheory.evaluation _ _).obj (op (wholeChart ch))).mapHomologicalComplex
        (.up ℕ)).map (((sheafToPresheaf _ _).mapHomologicalComplex _).map (R.ι.app V)))) :
    QuasiIso (((tower M X B).mapHomologicalComplex _).map (R.ι.app V)) := by
  let u := ((chartRestriction M X B).mapHomologicalComplex _).map (R.ι.app V)
  have h : QuasiIso u := (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun c ↦ hq c.unop
  refine diagrams_quasiIso (level X) (step X) u ?_ h hu (step_epi X) ?_
  · intro n
    exact (chartRestriction M X B).map_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 V (n + 1) (Nat.succ_ne_zero n))
  · intro n
    exact (Adjunction.whiskerLeft _ (chartAdj M X).op).map_injective _
      ((sheafificationAdjunction _ _).map_injective _ (R.inj V n))

/-- Paper: Complete (III.4.3.5.2), p. 334. If the augmented resolutions are exact on
whole charts and transition maps on the coefficients are onto, derived sections are
calculated by the limit in the order followed by the Roos complex. -/
theorem chart_comparison {C : Type*} [Category* C]
    (F : C ⥤ Sheaf (deformationSiteTopology M X) (ModuleCat.{1} B))
    (hu : ∀ c i n, Function.Surjective
      (((chartRestriction M X B).obj (F.obj c)).map ((step X n).app i)))
    (hq : ∀ c ch, QuasiIso
      ((((CategoryTheory.evaluation _ _).obj (op (wholeChart ch))).mapHomologicalComplex
        (.up ℕ)).map (((sheafToPresheaf _ _).mapHomologicalComplex _).map (R.ι.app (F.obj c))))) :
    Nonempty (F ⋙ R.I ⋙ (sheafToPresheaf _ _ ⋙ lim).mapHomologicalComplex (.up ℕ) ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q ≅
      model (level X) (step X) (F ⋙ chartRestriction M X B)) :=
  compare_sections F (tower M X B) _ R (limIso M X B)
    (fun c ↦ tower_quasiIso M X B R (F.obj c) (hu c) (hq c))
    (fun c n ↦ injective_tower M X B _ (R.inj (F.obj c) n))

end DeformationSite

section AllOrders

open CategoryTheory Limits Opposite NumberField IsDedekindDomain HomologicalComplex
variable {H : Type} [Field H] [NumberField H] (X : (smoothBSchemes H).FullSubcategory)
    {B : Type 1} [CommRing B] [HasLimitsOfSize.{0, 1} (ModuleCat.{1} B)]
    {C : Type*} [Category* C]

/-- Paper: Complete Theorem III.4.3.5.1, p. 335. For a diagram whose order
maps are onto, its derived limit over all charts and orders can be computed
by taking compatible families in the order first, then the Roos complex. -/
theorem order_comparison (G : C ⥤ (DeformationChart X)ᵒᵖ ⥤ ModuleCat.{1} B)
    (hu : ∀ c i n, Function.Surjective ((G.obj c).map ((step X n).app i)))
    (R : Resolutions ((DeformationChart X)ᵒᵖ ⥤ ModuleCat.{1} B)) :
    Nonempty (G ⋙ R.I ⋙ lim.mapHomologicalComplex (.up ℕ) ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q ≅
      model (level X) (step X) G) := by
  let P := diagrams (level X) (step X) (R := B)
  have e : (lim : ((DeformationChart X)ᵒᵖ ⥤ ModuleCat.{1} B) ⥤ _) ≅ P ⋙ lim :=
    Adjunction.rightAdjointUniq constLimAdj (constLimAdj.comp (orderAdj X B))
  refine compare_sections G P _ R e ?_ (fun c n ↦ (orderAdj X B).map_injective _ (R.inj _ n))
  intro c
  exact diagrams_quasiIso (level X) (step X) (R.ι.app (G.obj c))
    (fun n ↦ isZero_single_obj_X (.up ℕ) 0 (G.obj c) (n + 1) (Nat.succ_ne_zero n))
    (R.qi _) (hu c) (step_epi X) (R.inj _)

end AllOrders

end Masullo.ADIII.LTCrystals.ChartLimit
