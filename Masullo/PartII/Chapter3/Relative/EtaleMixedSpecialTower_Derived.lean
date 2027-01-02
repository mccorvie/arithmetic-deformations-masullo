module

public import Masullo.Foundations.PrismaticSite.BaseChange.Scalars
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# Comparison maps of right derived functors

General statements for Complete, Part II, Theorem II.3.5.2.2, proof, p. 189, where two derived limits are
taken successively and the base ring changes. All maps of this file are natural transformations out of a
right derived functor, and they are determined by their composites with the derived units
(`ext_of_unit`).

* `transfer_trans`, `transfer_whisker`: the maps `transfer` compose, and they respect natural
  transformations of the exact functors.
* `restrictDerived`: a derived functor commutes with an exact change of the target. The laws for the
  identity and for two successive changes are `restrictDerived_counit` and `restrictDerived_triangle`.
* `composeDerived`, `exchangeUnit`: for functors `A ⋙ G ≅ B ⋙ H` the map from `RG` of a complex `A L` to
  `RH (RB L)`. It commutes with exact changes of the source (`exchangeUnit_transfer`) and of the target
  (`exchangeUnit_restrict`).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SpecialTower

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.PrismaticSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### Uniqueness -/

section Uniqueness

variable {C E T : Type*} [Category* C] [Category* E] [Category* T] [Abelian C] [Abelian E]
  [EnoughInjectives C]

/-- Two natural transformations to a functor which inverts quasi-isomorphisms agree if they agree after
composition with `u`, where `u` is an epimorphism on complexes of injectives. -/
theorem ext_of_unit {V S H : CochainComplex.Plus C ⥤ T} (u : V ⟶ S)
    (hu : ∀ J : CochainComplex.Plus C, (∀ n, Injective (J.obj.X n)) → Epi (u.app J))
    (hH : (CochainComplex.Plus.quasiIso C).IsInvertedBy H) {s r : S ⟶ H}
    (h : ∀ K, u.app K ≫ s.app K = u.app K ≫ r.app K) : s = r := by
  refine NatTrans.ext (funext fun K => ?_)
  obtain ⟨n, hn⟩ := K.property
  have : K.obj.IsStrictlyGE n := hn
  obtain ⟨I, -, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  have hJ : Epi (u.app J) := hu J fun k => (I.obj.X k).property
  have hm : IsIso (H.map i) := hH i hi
  have hj : s.app J = r.app J := (cancel_epi (u.app J)).mp (h J)
  refine (cancel_mono (H.map i)).mp ?_
  exact (s.naturality i).symm.trans ((congrArg (S.map i ≫ ·) hj).trans (r.naturality i))

/-- A natural transformation between functors which invert quasi-isomorphisms is an isomorphism if it is
one on complexes of injectives. -/
theorem isIso_of_injective {S H : CochainComplex.Plus C ⥤ T} (s : S ⟶ H)
    (hS : (CochainComplex.Plus.quasiIso C).IsInvertedBy S)
    (hH : (CochainComplex.Plus.quasiIso C).IsInvertedBy H)
    (h : ∀ J : CochainComplex.Plus C, (∀ n, Injective (J.obj.X n)) → IsIso (s.app J))
    (K : CochainComplex.Plus C) : IsIso (s.app K) := by
  obtain ⟨n, hn⟩ := K.property
  have : K.obj.IsStrictlyGE n := hn
  obtain ⟨I, -, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  have hJ : IsIso (s.app J) := h J fun k => (I.obj.X k).property
  have hm : IsIso (H.map i) := hH i hi
  have hm' : IsIso (S.map i) := hS i hi
  rw [← isIso_comp_right_iff _ (H.map i), ← s.naturality]
  exact IsIso.comp_isIso' hm' hJ

/-- A functor on the derived category inverts quasi-isomorphisms of complexes. -/
theorem inverts_of_derived (H : DerivedCategory.Plus C ⥤ T) :
    (CochainComplex.Plus.quasiIso C).IsInvertedBy (Plus.Q ⋙ H) := fun _ _ i hi =>
  have := Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso C) i hi
  Functor.map_isIso H (Plus.Q.map i)

/-- The derived unit is an isomorphism on complexes of injectives. -/
theorem unit_isIso_of_injective (F : C ⥤ E) [F.Additive] (J : CochainComplex.Plus C)
    (hJ : ∀ n, Injective (J.obj.X n)) : IsIso (F.rightDerivedFunctorPlusUnit.app J) :=
  acyclicUnit F J fun n =>
    have := hJ n
    Functor.rightAcyclic_of_injective F (J.obj.X n)

end Uniqueness

/-! ### Exact changes of the source -/

section Transfer

variable {C D M E : Type*} [Category* C] [Category* D] [Category* M] [Category* E]
  [Abelian C] [Abelian D] [Abelian M] [Abelian E]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives M]
variable (F : C ⥤ E) (G : D ⥤ E) (H : M ⥤ E) [F.Additive] [G.Additive] [H.Additive]
variable (L L₁ : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [L₁.Additive] [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
variable (L' : D ⥤ M) [L'.Additive] [PreservesFiniteLimits L'] [PreservesFiniteColimits L']

private theorem trans_paste {T : Type*} [Category* T] {a b c d x y : T} {u : a ⟶ b} {t : b ⟶ c}
    {t' : c ⟶ d} {m : a ⟶ x} {v : x ⟶ c} {m' : x ⟶ y} {v' : y ⟶ d} {n : a ⟶ y}
    (h₁ : u ≫ t = m ≫ v) (h₂ : v ≫ t' = m' ≫ v') (h₃ : m ≫ m' = n) : u ≫ t ≫ t' = n ≫ v' := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc, h₃]

/-- The maps `transfer` for two successive exact changes of the source compose. -/
theorem transfer_trans (t : F ⟶ L ⋙ G) (t' : G ⟶ L' ⋙ H) (K : CochainComplex.Plus C) :
    (transfer F G L t).app K ≫ (transfer G H L' t').app (L.mapCochainComplexPlus.obj K) =
      (transfer F H (L ⋙ L') (t ≫ Functor.whiskerLeft L t')).app K := by
  let s : Plus.Q ⋙ F.rightDerivedFunctorPlus ⟶
      (L ⋙ L').mapCochainComplexPlus ⋙ Plus.Q ⋙ H.rightDerivedFunctorPlus :=
    transfer F G L t ≫ Functor.whiskerLeft L.mapCochainComplexPlus (transfer G H L' t')
  refine congrArg (fun a => a.app K) (ext_of_unit (r := transfer F H (L ⋙ L') _) (s := s)
    F.rightDerivedFunctorPlusUnit (fun J hJ => ?_) (transfer_inverts H (L ⋙ L')) fun K => ?_)
  · have := unit_isIso_of_injective F J hJ
    infer_instance
  · refine Eq.trans ?_ (transfer_unit F H (L ⋙ L') _ K).symm
    exact trans_paste (transfer_unit F G L t K) (transfer_unit G H L' t' _) (Plus.Q.map_comp _ _).symm

/-- The maps `transfer` respect natural transformations of the exact functors. -/
theorem transfer_whisker (t : F ⟶ L ⋙ G) (α : L ⟶ L₁) (K : CochainComplex.Plus C) :
    (transfer F G L t).app K ≫
        G.rightDerivedFunctorPlus.map (Plus.Q.map (α.mapCochainComplexPlus.app K)) =
      (transfer F G L₁ (t ≫ Functor.whiskerRight α G)).app K := by
  let s : Plus.Q ⋙ F.rightDerivedFunctorPlus ⟶
      L₁.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus :=
    transfer F G L t ≫ Functor.whiskerRight α.mapCochainComplexPlus
      (Plus.Q ⋙ G.rightDerivedFunctorPlus)
  refine congrArg (fun a => a.app K) (ext_of_unit (r := transfer F G L₁ _) (s := s)
    F.rightDerivedFunctorPlusUnit (fun J hJ => ?_) (transfer_inverts G L₁) fun K => ?_)
  · have := unit_isIso_of_injective F J hJ
    infer_instance
  · refine Eq.trans ?_ (transfer_unit F G L₁ _ K).symm
    exact trans_paste (transfer_unit F G L t K)
      (G.rightDerivedFunctorPlusUnit.naturality (α.mapCochainComplexPlus.app K)).symm
        (Plus.Q.map_comp _ _).symm

/-- The map `transfer` for the identity functor is the identity. -/
theorem transfer_refl (K : CochainComplex.Plus C) :
    (transfer F F (𝟭 C) (𝟙 F)).app K = 𝟙 (F.rightDerivedFunctorPlus.obj (Plus.Q.obj K)) := by
  refine congrArg (fun a => a.app K) (ext_of_unit (H := Plus.Q ⋙ F.rightDerivedFunctorPlus)
    (r := 𝟙 (Plus.Q ⋙ F.rightDerivedFunctorPlus)) (s := transfer F F (𝟭 C) (𝟙 F))
    F.rightDerivedFunctorPlusUnit (fun J hJ => ?_) (transfer_inverts F (𝟭 C)) fun K => ?_)
  · have := unit_isIso_of_injective F J hJ
    infer_instance
  · refine (transfer_unit F F (𝟭 C) (𝟙 F) K).trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine (congrArg (· ≫ F.rightDerivedFunctorPlusUnit.app K) ?_).trans (Category.id_comp _)
    exact (congrArg Plus.Q.map (ObjectProperty.hom_ext _
      (HomologicalComplex.hom_ext _ _ fun _ => rfl))).trans (Plus.Q.map_id _)

end Transfer

/-! ### Exact changes of the target -/

section Lift

variable {C T : Type*} [Category* C] [Category* T] [Abelian C]

/-- A natural transformation of functors on the bounded below derived category, given on complexes. -/
@[expose] def onComplexes {F G : DerivedCategory.Plus C ⥤ T} (τ : Plus.Q ⋙ F ⟶ Plus.Q ⋙ G) :
    F ⟶ G :=
  letI _i₁ : Localization.Lifting Plus.Q (CochainComplex.Plus.quasiIso C) (Plus.Q ⋙ F) F :=
    ⟨Iso.refl _⟩
  letI _i₂ : Localization.Lifting Plus.Q (CochainComplex.Plus.quasiIso C) (Plus.Q ⋙ G) G :=
    ⟨Iso.refl _⟩
  Localization.liftNatTrans Plus.Q (CochainComplex.Plus.quasiIso C) _ _ _ _ τ

/-- On complexes the map `onComplexes τ` is `τ`. -/
theorem onComplexes_app {F G : DerivedCategory.Plus C ⥤ T} (τ : Plus.Q ⋙ F ⟶ Plus.Q ⋙ G)
    (K : CochainComplex.Plus C) : (onComplexes τ).app (Plus.Q.obj K) = τ.app K := by
  let _i₁ : Localization.Lifting Plus.Q (CochainComplex.Plus.quasiIso C) (Plus.Q ⋙ F) F :=
    ⟨Iso.refl _⟩
  let _i₂ : Localization.Lifting Plus.Q (CochainComplex.Plus.quasiIso C) (Plus.Q ⋙ G) G :=
    ⟨Iso.refl _⟩
  refine (Localization.liftNatTrans_app Plus.Q (CochainComplex.Plus.quasiIso C) _ _ _ _ τ K).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Natural transformations of functors on the bounded below derived category agree if they agree on
complexes. -/
theorem ext_onComplexes {F G : DerivedCategory.Plus C ⥤ T} {s r : F ⟶ G}
    (h : ∀ K, s.app (Plus.Q.obj K) = r.app (Plus.Q.obj K)) : s = r :=
  Localization.natTrans_ext Plus.Q (CochainComplex.Plus.quasiIso C) h

end Lift

section Paste

variable {T : Type*} [Category* T]

private theorem inverse_paste {a b c d x y : T} {i : a ⟶ b} {t : a ⟶ c} {t' : b ⟶ d} {j : c ⟶ d}
    {p : a ⟶ x} {p' : b ⟶ y} {k : x ⟶ y} [IsIso t] [IsIso t'] (h₁ : i ≫ t' = t ≫ j)
    (h₂ : i ≫ p' = p ≫ k) : j ≫ inv t' ≫ p' = (inv t ≫ p) ≫ k := by
  rw [← cancel_epi t, ← Category.assoc, ← h₁, Category.assoc, IsIso.hom_inv_id_assoc, h₂,
    Category.assoc, IsIso.hom_inv_id_assoc]

private theorem inverse_unit {a b c d x y : T} {v : a ⟶ b} {t : b ⟶ c} {p : b ⟶ d} {m : a ⟶ x}
    {u : x ⟶ c} {n : a ⟶ y} {w : y ⟶ d} [IsIso t] (h₁ : v ≫ t = m ≫ u) (h₂ : v ≫ p = n ≫ w) :
    m ≫ u ≫ inv t ≫ p = n ≫ w := by
  rw [← Category.assoc, ← h₁, Category.assoc, IsIso.hom_inv_id_assoc, h₂]

private theorem map_three {T' : Type*} [Category* T'] (V : T ⥤ T') {a b c d x : T} {i : a ⟶ b}
    {j : b ⟶ c} {k : c ⟶ d} {p : a ⟶ x} {q : x ⟶ d} (h : i ≫ j ≫ k = p ≫ q) :
    V.map i ≫ V.map j ≫ V.map k = V.map p ≫ V.map q := by
  rw [← V.map_comp, ← V.map_comp, ← V.map_comp, h]

private theorem map_three_back {T' : Type*} [Category* T'] (V : T ⥤ T') {a b c d x : T} {i : a ⟶ b}
    {j : b ⟶ c} {k : c ⟶ d} {p : a ⟶ x} {q : x ⟶ d} (h : p ≫ q = i ≫ j ≫ k) :
    V.map p ≫ V.map q = V.map i ≫ V.map j ≫ V.map k :=
  (map_three V h.symm).symm

private theorem map_three_three {T' : Type*} [Category* T'] (V : T ⥤ T') {a b c d x y : T}
    {i : a ⟶ b} {j : b ⟶ c} {k : c ⟶ d} {p : a ⟶ x} {q : x ⟶ y} {r : y ⟶ d}
    (h : i ≫ j ≫ k = p ≫ q ≫ r) :
    V.map i ≫ V.map j ≫ V.map k = V.map p ≫ V.map q ≫ V.map r :=
  (map_three V h).trans (congrArg (V.map p ≫ ·) (V.map_comp q r))

private theorem cancel_first {a b c : T} {i : a ⟶ b} {j : b ⟶ a} {r : a ⟶ c} (h : i ≫ j = 𝟙 a) :
    i ≫ j ≫ r = r := by
  rw [← Category.assoc, h, Category.id_comp]

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private theorem map_isIso_app {A B : C ⥤ D} [A.Additive] [B.Additive] (t : A ≅ B)
    (K : CochainComplex.Plus C) : IsIso (Plus.Q.map (t.hom.mapCochainComplexPlus.app K)) := by
  have h : IsIso (t.hom.mapCochainComplexPlus.app K).hom :=
    @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n =>
      (NatIso.isIso_app_of_isIso t.hom (K.obj.X n))
  exact Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _
    (@quasiIso_of_isIso _ _ _ _ _ _ _ _ h _ _ :
      QuasiIso (t.hom.mapCochainComplexPlus.app K).hom)

/-- An equality of maps of functors, on complexes in the derived category. -/
private theorem map_app_eq {A B : C ⥤ D} [A.Additive] [B.Additive] {s r : A ⟶ B}
    (h : ∀ M, s.app M = r.app M) (K : CochainComplex.Plus C) :
    Plus.Q.map (s.mapCochainComplexPlus.app K) = Plus.Q.map (r.mapCochainComplexPlus.app K) :=
  congrArg (fun t : A ⟶ B => Plus.Q.map (t.mapCochainComplexPlus.app K))
    (NatTrans.ext (funext h))

end Paste

section Restrict

variable {C D E E' : Type*} [Category* C] [Category* D] [Category* E] [Category* E']
  [Abelian C] [Abelian D] [Abelian E] [Abelian E'] [EnoughInjectives C] [EnoughInjectives D]
variable (F : C ⥤ E) (F' : D ⥤ E') (L : C ⥤ D) (U : E ⥤ E') [F.Additive] [F'.Additive]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
variable (e : F ⋙ U ≅ L ⋙ F')

/-- Let `L` and `U` be exact functors with `F ⋙ U ≅ L ⋙ F'`, such that `L` carries injectives to
`F'`-acyclic objects. The derived functors then commute with `L` and `U`. This is the comparison on
complexes. -/
@[expose] def restrictDerived (ha : ∀ I, Injective I → F'.rightAcyclic (L.obj I)) :
    L.mapCochainComplexPlus ⋙ Plus.Q ⋙ F'.rightDerivedFunctorPlus ⟶
      Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙ U.mapDerivedCategoryPlus where
  app K :=
    haveI := transfer_iso (F ⋙ U) F' L e ha K
    inv ((transfer (F ⋙ U) F' L e.hom).app K) ≫ (postDerived F U).app (Plus.Q.obj K)
  naturality K M i := by
    have hK := transfer_iso (F ⋙ U) F' L e ha K
    have hM := transfer_iso (F ⋙ U) F' L e ha M
    exact inverse_paste ((transfer (F ⋙ U) F' L e.hom).naturality i)
      ((postDerived F U).naturality (Plus.Q.map i))

/-- The comparison `restrictDerived` on complexes `F K`. -/
theorem restrictDerived_unit (ha : ∀ I, Injective I → F'.rightAcyclic (L.obj I))
    (K : CochainComplex.Plus C) :
    Plus.Q.map (e.hom.mapCochainComplexPlus.app K) ≫
        F'.rightDerivedFunctorPlusUnit.app (L.mapCochainComplexPlus.obj K) ≫
          (restrictDerived F F' L U e ha).app K =
      (plusFactors U).inv.app (F.mapCochainComplexPlus.obj K) ≫
        U.mapDerivedCategoryPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  have hK := transfer_iso (F ⋙ U) F' L e ha K
  exact inverse_unit (transfer_unit (F ⋙ U) F' L e.hom K) (postDerived_unit F U K)

/-- The comparison `restrictDerived` on the whole derived category. -/
@[expose] def restrictPlus (ha : ∀ I, Injective I → F'.rightAcyclic (L.obj I)) :
    L.mapDerivedCategoryPlus ⋙ F'.rightDerivedFunctorPlus ⟶
      F.rightDerivedFunctorPlus ⋙ U.mapDerivedCategoryPlus :=
  onComplexes (Functor.whiskerRight (plusFactors L).hom F'.rightDerivedFunctorPlus ≫
    restrictDerived F F' L U e ha)

/-- On complexes `restrictPlus` is `restrictDerived`. -/
theorem restrictPlus_Q (ha : ∀ I, Injective I → F'.rightAcyclic (L.obj I))
    (K : CochainComplex.Plus C) :
    F'.rightDerivedFunctorPlus.map ((plusFactors L).inv.app K) ≫
        (restrictPlus F F' L U e ha).app (Plus.Q.obj K) =
      (restrictDerived F F' L U e ha).app K := by
  refine (congrArg (F'.rightDerivedFunctorPlus.map ((plusFactors L).inv.app K) ≫ ·)
    (onComplexes_app _ K)).trans (cancel_first ?_)
  exact (F'.rightDerivedFunctorPlus.map_comp _ _).symm.trans
    ((congrArg F'.rightDerivedFunctorPlus.map ((plusFactors L).inv_hom_id_app K)).trans
      (F'.rightDerivedFunctorPlus.map_id _))

/-- The source of the formula `restrictDerived_unit`, as a natural transformation. -/
private def restrictSource : (F ⋙ U).mapCochainComplexPlus ⋙ Plus.Q ⟶
    L.mapCochainComplexPlus ⋙ Plus.Q ⋙ F'.rightDerivedFunctorPlus :=
  Functor.whiskerRight e.hom.mapCochainComplexPlus Plus.Q ≫
    Functor.whiskerLeft L.mapCochainComplexPlus F'.rightDerivedFunctorPlusUnit

private theorem restrictSource_epi (ha : ∀ I, Injective I → F'.rightAcyclic (L.obj I))
    (J : CochainComplex.Plus C) (hJ : ∀ n, Injective (J.obj.X n)) :
    Epi ((restrictSource F F' L U e).app J) := by
  have h₁ := map_isIso_app e J
  have h₂ : IsIso (F'.rightDerivedFunctorPlusUnit.app (L.mapCochainComplexPlus.obj J)) :=
    acyclicUnit F' _ fun n => ha _ (hJ n)
  have := IsIso.comp_isIso' h₁ h₂
  exact inferInstanceAs (Epi (Plus.Q.map (e.hom.mapCochainComplexPlus.app J) ≫
    F'.rightDerivedFunctorPlusUnit.app (L.mapCochainComplexPlus.obj J)))

end Restrict

section Counit

variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E] [EnoughInjectives C]
variable (F : C ⥤ E) (L : C ⥤ C) (U : E ⥤ E) [F.Additive]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
variable (e : F ⋙ U ≅ L ⋙ F)

/-- A natural transformation from an exact functor to the identity, on the derived category. -/
@[expose] def derivedCounit (b : U ⟶ 𝟭 E) : U.mapDerivedCategoryPlus ⟶ 𝟭 _ :=
  onComplexes ((plusFactors U).hom ≫ Functor.whiskerRight b.mapCochainComplexPlus Plus.Q)

/-- On complexes `derivedCounit b` is `b` in every degree. -/
theorem derivedCounit_Q (b : U ⟶ 𝟭 E) (K : CochainComplex.Plus E) :
    (plusFactors U).inv.app K ≫ (derivedCounit U b).app (Plus.Q.obj K) =
      Plus.Q.map (b.mapCochainComplexPlus.app K) := by
  exact (congrArg ((plusFactors U).inv.app K ≫ ·) (onComplexes_app _ K)).trans
    (cancel_first ((plusFactors U).inv_hom_id_app K))

private theorem counit_paste {T : Type*} [Category* T] {a b c d x y z : T} {i : a ⟶ b} {u : b ⟶ c}
    {r : c ⟶ d} {k : d ⟶ x} {p : a ⟶ y} {v : y ⟶ d} {k' : y ⟶ z} {v' : z ⟶ x} {l : c ⟶ x}
    {l' : b ⟶ z} {m : a ⟶ z} (h₁ : i ≫ u ≫ r = p ≫ v) (h₂ : v ≫ k = k' ≫ v') (h₃ : p ≫ k' = m)
    (h₄ : u ≫ l = l' ≫ v') (h₅ : i ≫ l' = m) : (i ≫ u) ≫ r ≫ k = (i ≫ u) ≫ l := by
  have e₁ : (i ≫ u) ≫ r ≫ k = (i ≫ u ≫ r) ≫ k := by simp only [Category.assoc]
  rw [e₁, h₁, Category.assoc, h₂, ← Category.assoc, h₃, Category.assoc, h₄, ← Category.assoc, h₅]

/-- The comparison `restrictDerived` for the identity. -/
theorem restrictDerived_counit (ha : ∀ I, Injective I → F.rightAcyclic (L.obj I))
    (b : U ⟶ 𝟭 E) (l : L ⟶ 𝟭 C)
    (w : ∀ M, e.hom.app M ≫ F.map (l.app M) = b.app (F.obj M)) (K : CochainComplex.Plus C) :
    (restrictDerived F F L U e ha).app K ≫
        (derivedCounit U b).app (F.rightDerivedFunctorPlus.obj (Plus.Q.obj K)) =
      F.rightDerivedFunctorPlus.map (Plus.Q.map (l.mapCochainComplexPlus.app K)) := by
  let s : L.mapCochainComplexPlus ⋙ Plus.Q ⋙ F.rightDerivedFunctorPlus ⟶
      Plus.Q ⋙ F.rightDerivedFunctorPlus := restrictDerived F F L U e ha ≫
    Functor.whiskerLeft (Plus.Q ⋙ F.rightDerivedFunctorPlus) (derivedCounit U b)
  let r : L.mapCochainComplexPlus ⋙ Plus.Q ⋙ F.rightDerivedFunctorPlus ⟶
      Plus.Q ⋙ F.rightDerivedFunctorPlus :=
    Functor.whiskerRight l.mapCochainComplexPlus (Plus.Q ⋙ F.rightDerivedFunctorPlus)
  refine congrArg (fun a => a.app K) (ext_of_unit (s := s) (r := r) (restrictSource F F L U e)
    (restrictSource_epi F F L U e ha) (inverts_of_derived _) fun K => ?_)
  refine counit_paste (restrictDerived_unit F F L U e ha K)
    ((derivedCounit U b).naturality (F.rightDerivedFunctorPlusUnit.app K))
    (derivedCounit_Q U b _)
    (F.rightDerivedFunctorPlusUnit.naturality (l.mapCochainComplexPlus.app K)).symm ?_
  refine (Plus.Q.map_comp _ _).symm.trans (congrArg Plus.Q.map ?_)
  exact ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => w (K.obj.X n))

end Counit

section Triangle

variable {C₁ C₂ C₃ E₁ E₂ E₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* E₁] [Category* E₂] [Category* E₃]
  [Abelian C₁] [Abelian C₂] [Abelian C₃] [Abelian E₁] [Abelian E₂] [Abelian E₃]
  [EnoughInjectives C₁] [EnoughInjectives C₂] [EnoughInjectives C₃]
variable (F₁ : C₁ ⥤ E₁) (F₂ : C₂ ⥤ E₂) (F₃ : C₃ ⥤ E₃)
  [F₁.Additive] [F₂.Additive] [F₃.Additive]
variable (L : C₃ ⥤ C₂) (L' : C₂ ⥤ C₁) (L'' : C₃ ⥤ C₁) (U : E₃ ⥤ E₂) (U' : E₂ ⥤ E₁) (U'' : E₃ ⥤ E₁)
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [L'.Additive] [PreservesFiniteLimits L'] [PreservesFiniteColimits L']
  [L''.Additive] [PreservesFiniteLimits L''] [PreservesFiniteColimits L'']
  [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [U'.Additive] [PreservesFiniteLimits U'] [PreservesFiniteColimits U']
  [U''.Additive] [PreservesFiniteLimits U''] [PreservesFiniteColimits U'']
variable (e : F₃ ⋙ U ≅ L ⋙ F₂) (e' : F₂ ⋙ U' ≅ L' ⋙ F₁) (e'' : F₃ ⋙ U'' ≅ L'' ⋙ F₁)

/-- A natural transformation `U ⋙ U' ⟶ U''` of exact functors, on derived categories. -/
@[expose] def derivedComposite (b : U ⋙ U' ⟶ U'') :
    U.mapDerivedCategoryPlus ⋙ U'.mapDerivedCategoryPlus ⟶ U''.mapDerivedCategoryPlus :=
  onComplexes (Functor.whiskerRight (plusFactors U).hom U'.mapDerivedCategoryPlus ≫
    Functor.whiskerLeft U.mapCochainComplexPlus (plusFactors U').hom ≫
      Functor.whiskerRight b.mapCochainComplexPlus Plus.Q ≫ (plusFactors U'').inv)

omit [EnoughInjectives C₁] [EnoughInjectives C₂] [EnoughInjectives C₃] in
/-- On complexes `derivedComposite b` is `b` in every degree. -/
theorem derivedComposite_Q (b : U ⋙ U' ⟶ U'') (X : CochainComplex.Plus E₃) :
    (plusFactors U').inv.app (U.mapCochainComplexPlus.obj X) ≫
        U'.mapDerivedCategoryPlus.map ((plusFactors U).inv.app X) ≫
          (derivedComposite U U' U'' b).app (Plus.Q.obj X) =
      Plus.Q.map (b.mapCochainComplexPlus.app X) ≫ (plusFactors U'').inv.app X := by
  refine (congrArg (fun z => (plusFactors U').inv.app (U.mapCochainComplexPlus.obj X) ≫
    U'.mapDerivedCategoryPlus.map ((plusFactors U).inv.app X) ≫ z) (onComplexes_app _ X)).trans ?_
  refine (congrArg ((plusFactors U').inv.app (U.mapCochainComplexPlus.obj X) ≫ ·)
    (cancel_first ?_)).trans (cancel_first ((plusFactors U').inv_hom_id_app _))
  exact (U'.mapDerivedCategoryPlus.map_comp _ _).symm.trans
    ((congrArg U'.mapDerivedCategoryPlus.map ((plusFactors U).inv_hom_id_app X)).trans
      (U'.mapDerivedCategoryPlus.map_id _))

private theorem triangle_left {T : Type*} [Category* T] {a b c d f g h k m n o p : T}
    {x : a ⟶ b} {y : b ⟶ c} {u : c ⟶ d} {r : d ⟶ f} {r' : f ⟶ g} {t : g ⟶ h}
    {p₁ : b ⟶ k} {v₁ : k ⟶ f} {p₂ : a ⟶ m} {x' : m ⟶ k} {p₃ : m ⟶ n} {v₂ : n ⟶ g}
    {v₃ : o ⟶ h} {t' : n ⟶ o} {z : a ⟶ p} {p₄ : p ⟶ o}
    (h₁ : y ≫ u ≫ r = p₁ ≫ v₁) (h₂ : x ≫ p₁ = p₂ ≫ x') (h₃ : x' ≫ v₁ ≫ r' = p₃ ≫ v₂)
    (h₄ : v₂ ≫ t = t' ≫ v₃) (h₅ : p₂ ≫ p₃ ≫ t' = z ≫ p₄) :
    (x ≫ y ≫ u) ≫ r ≫ r' ≫ t = z ≫ p₄ ≫ v₃ := by
  have e₁ : (x ≫ y ≫ u) ≫ r ≫ r' ≫ t = x ≫ (y ≫ u ≫ r) ≫ r' ≫ t := by
    simp only [Category.assoc]
  have e₂ : p₂ ≫ x' ≫ v₁ ≫ r' ≫ t = p₂ ≫ (x' ≫ v₁ ≫ r') ≫ t := by simp only [Category.assoc]
  have e₃ : p₂ ≫ p₃ ≫ t' ≫ v₃ = (p₂ ≫ p₃ ≫ t') ≫ v₃ := by simp only [Category.assoc]
  rw [e₁, h₁, Category.assoc, ← Category.assoc, h₂, Category.assoc, e₂, h₃, Category.assoc, h₄, e₃,
    h₅, Category.assoc]

private theorem triangle_right {T : Type*} [Category* T] {a b c d f g p o q : T}
    {x : a ⟶ b} {y : b ⟶ c} {u : c ⟶ d} {l : d ⟶ f} {r : f ⟶ g} {l' : c ⟶ q} {u' : q ⟶ f}
    {z : a ⟶ p} {k : p ⟶ q} {p₄ : p ⟶ o} {v₃ : o ⟶ g}
    (h₁ : u ≫ l = l' ≫ u') (h₂ : x ≫ y ≫ l' = z ≫ k) (h₃ : k ≫ u' ≫ r = p₄ ≫ v₃) :
    (x ≫ y ≫ u) ≫ l ≫ r = z ≫ p₄ ≫ v₃ := by
  have e₁ : (x ≫ y ≫ u) ≫ l ≫ r = x ≫ y ≫ (u ≫ l) ≫ r := by simp only [Category.assoc]
  have e₂ : x ≫ y ≫ (l' ≫ u') ≫ r = (x ≫ y ≫ l') ≫ u' ≫ r := by simp only [Category.assoc]
  rw [e₁, h₁, e₂, h₂, Category.assoc, h₃]

private def triangleIso : (F₃ ⋙ U) ⋙ U' ≅ (L ⋙ L') ⋙ F₁ :=
  Functor.isoWhiskerRight e U' ≪≫ Functor.isoWhiskerLeft L e'

private theorem triangleIso_Q (K : CochainComplex.Plus C₃) :
    Plus.Q.map ((triangleIso F₁ F₂ F₃ L L' U U' e e').hom.mapCochainComplexPlus.app K) =
      Plus.Q.map (U'.mapCochainComplexPlus.map (e.hom.mapCochainComplexPlus.app K)) ≫
        Plus.Q.map (e'.hom.mapCochainComplexPlus.app (L.mapCochainComplexPlus.obj K)) :=
  Plus.Q.map_comp (U'.mapCochainComplexPlus.map (e.hom.mapCochainComplexPlus.app K))
    (e'.hom.mapCochainComplexPlus.app (L.mapCochainComplexPlus.obj K))

/-- The comparison `restrictDerived` for two successive changes of the target. The maps `a` and `b`
compare the composites with a third pair of exact functors, and `β` is the map given by `b` on derived
categories. -/
theorem restrictDerived_triangle (ha : ∀ I, Injective I → F₂.rightAcyclic (L.obj I))
    (ha' : ∀ I, Injective I → F₁.rightAcyclic (L'.obj I))
    (ha'' : ∀ I, Injective I → F₁.rightAcyclic (L''.obj I))
    (hc : ∀ I, Injective I → F₁.rightAcyclic (L'.obj (L.obj I)))
    (a : L ⋙ L' ⟶ L'') (b : U ⋙ U' ⟶ U'')
    (w : ∀ M, U'.map (e.hom.app M) ≫ e'.hom.app (L.obj M) ≫ F₁.map (a.app M) =
      b.app (F₃.obj M) ≫ e''.hom.app M)
    (β : U.mapDerivedCategoryPlus ⋙ U'.mapDerivedCategoryPlus ⟶ U''.mapDerivedCategoryPlus)
    (hβ : ∀ X, (plusFactors U').inv.app (U.mapCochainComplexPlus.obj X) ≫
        U'.mapDerivedCategoryPlus.map ((plusFactors U).inv.app X) ≫ β.app (Plus.Q.obj X) =
      Plus.Q.map (b.mapCochainComplexPlus.app X) ≫ (plusFactors U'').inv.app X)
    (K : CochainComplex.Plus C₃) :
    (restrictDerived F₂ F₁ L' U' e' ha').app (L.mapCochainComplexPlus.obj K) ≫
        U'.mapDerivedCategoryPlus.map ((restrictDerived F₃ F₂ L U e ha).app K) ≫
          β.app (F₃.rightDerivedFunctorPlus.obj (Plus.Q.obj K)) =
      F₁.rightDerivedFunctorPlus.map (Plus.Q.map (a.mapCochainComplexPlus.app K)) ≫
        (restrictDerived F₃ F₁ L'' U'' e'' ha'').app K := by
  let s : (L ⋙ L').mapCochainComplexPlus ⋙ Plus.Q ⋙ F₁.rightDerivedFunctorPlus ⟶
      Plus.Q ⋙ F₃.rightDerivedFunctorPlus ⋙ U''.mapDerivedCategoryPlus :=
    Functor.whiskerLeft L.mapCochainComplexPlus (restrictDerived F₂ F₁ L' U' e' ha') ≫
      Functor.whiskerRight (restrictDerived F₃ F₂ L U e ha) U'.mapDerivedCategoryPlus ≫
        Functor.whiskerLeft (Plus.Q ⋙ F₃.rightDerivedFunctorPlus) β
  let r : (L ⋙ L').mapCochainComplexPlus ⋙ Plus.Q ⋙ F₁.rightDerivedFunctorPlus ⟶
      Plus.Q ⋙ F₃.rightDerivedFunctorPlus ⋙ U''.mapDerivedCategoryPlus :=
    Functor.whiskerRight a.mapCochainComplexPlus (Plus.Q ⋙ F₁.rightDerivedFunctorPlus) ≫
      restrictDerived F₃ F₁ L'' U'' e'' ha''
  refine congrArg (fun a => a.app K) (ext_of_unit (s := s) (r := r)
    (restrictSource (F₃ ⋙ U) F₁ (L ⋙ L') U' (triangleIso F₁ F₂ F₃ L L' U U' e e'))
    (restrictSource_epi (F₃ ⋙ U) F₁ (L ⋙ L') U' _ hc)
    (inverts_of_derived (F₃.rightDerivedFunctorPlus ⋙ U''.mapDerivedCategoryPlus)) fun K => ?_)
  let u := F₁.rightDerivedFunctorPlusUnit.app ((L ⋙ L').mapCochainComplexPlus.obj K)
  have hu : (restrictSource (F₃ ⋙ U) F₁ (L ⋙ L') U'
      (triangleIso F₁ F₂ F₃ L L' U U' e e')).app K =
      Plus.Q.map (U'.mapCochainComplexPlus.map (e.hom.mapCochainComplexPlus.app K)) ≫
        Plus.Q.map (e'.hom.mapCochainComplexPlus.app (L.mapCochainComplexPlus.obj K)) ≫ u :=
    (congrArg (· ≫ u) (triangleIso_Q F₁ F₂ F₃ L L' U U' e e' K)).trans (Category.assoc _ _ _)
  refine (congrArg (· ≫ s.app K) hu).trans (Eq.trans ?_ (congrArg (· ≫ r.app K) hu).symm)
  refine (triangle_left (restrictDerived_unit F₂ F₁ L' U' e' ha' (L.mapCochainComplexPlus.obj K))
    ((plusFactors U').inv.naturality (e.hom.mapCochainComplexPlus.app K))
    (map_three U'.mapDerivedCategoryPlus (restrictDerived_unit F₃ F₂ L U e ha K))
    (β.naturality (F₃.rightDerivedFunctorPlusUnit.app K))
    (hβ (F₃.mapCochainComplexPlus.obj K))).trans ?_
  refine (triangle_right
    (F₁.rightDerivedFunctorPlusUnit.naturality (a.mapCochainComplexPlus.app K)).symm ?_
    (restrictDerived_unit F₃ F₁ L'' U'' e'' ha'' K)).symm
  refine map_three Plus.Q (ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_))
  exact w (K.obj.X n)

end Triangle

/-! ### Exchange of derived functors -/

section Compose

variable {C Y E : Type*} [Category* C] [Category* Y] [Category* E]
  [Abelian C] [Abelian Y] [Abelian E] [EnoughInjectives C] [EnoughInjectives Y]
variable (F : C ⥤ E) (B : C ⥤ Y) (H : Y ⥤ E) [F.Additive] [B.Additive] [H.Additive]
variable (t : F ⟶ B ⋙ H)

/-- A natural transformation `F ⟶ B ⋙ H` gives a map from the derived functor of `F` to the composite of
the derived functors of `B` and `H`. -/
@[expose] def composeDerived :
    F.rightDerivedFunctorPlus ⟶ B.rightDerivedFunctorPlus ⋙ H.rightDerivedFunctorPlus :=
  F.rightDerivedFunctorPlus.rightDerivedDesc F.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso C) _
    (Functor.whiskerRight t.mapCochainComplexPlus Plus.Q ≫
      Functor.whiskerLeft B.mapCochainComplexPlus H.rightDerivedFunctorPlusUnit ≫
        Functor.whiskerRight B.rightDerivedFunctorPlusUnit H.rightDerivedFunctorPlus)

/-- The map `composeDerived` on complexes `F K`. -/
theorem composeDerived_unit (K : CochainComplex.Plus C) :
    F.rightDerivedFunctorPlusUnit.app K ≫ (composeDerived F B H t).app (Plus.Q.obj K) =
      Plus.Q.map (t.mapCochainComplexPlus.app K) ≫
        H.rightDerivedFunctorPlusUnit.app (B.mapCochainComplexPlus.obj K) ≫
          H.rightDerivedFunctorPlus.map (B.rightDerivedFunctorPlusUnit.app K) :=
  congrArg (fun t => t.app K)
    (F.rightDerivedFunctorPlus.rightDerived_fac F.rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso C) (B.rightDerivedFunctorPlus ⋙ H.rightDerivedFunctorPlus)
      (Functor.whiskerRight t.mapCochainComplexPlus Plus.Q ≫
        Functor.whiskerLeft B.mapCochainComplexPlus H.rightDerivedFunctorPlusUnit ≫
          Functor.whiskerRight B.rightDerivedFunctorPlusUnit H.rightDerivedFunctorPlus))

private theorem isIso_second {T : Type*} [Category* T] {a b c d f : T} {u : a ⟶ b} {v : b ⟶ c}
    {p : a ⟶ d} {q : d ⟶ f} {r : f ⟶ c} (h : u ≫ v = p ≫ q ≫ r) (h₁ : IsIso u) (h₂ : IsIso p)
    (h₃ : IsIso q) (h₄ : IsIso r) : IsIso v := by
  have : IsIso (u ≫ v) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left u v

/-- The map `composeDerived` of an isomorphism `F ≅ B ⋙ H` is an isomorphism if `B` carries injectives
to `H`-acyclic objects. -/
theorem composeDerived_isIso (e : F ≅ B ⋙ H) (hB : ∀ I, Injective I → H.rightAcyclic (B.obj I))
    (K : CochainComplex.Plus C) : IsIso ((composeDerived F B H e.hom).app (Plus.Q.obj K)) := by
  refine isIso_of_injective (Functor.whiskerLeft Plus.Q (composeDerived F B H e.hom))
    (inverts_of_derived _) (inverts_of_derived _) (fun J hJ => ?_) K
  refine isIso_second (composeDerived_unit F B H e.hom J) (unit_isIso_of_injective F J hJ)
    (map_isIso_app e J) (acyclicUnit H _ fun n => hB _ (hJ n)) ?_
  have := unit_isIso_of_injective B J hJ
  exact Functor.map_isIso H.rightDerivedFunctorPlus _

end Compose

section Exchange

variable {C X Y E : Type*} [Category* C] [Category* X] [Category* Y] [Category* E]
  [Abelian C] [Abelian X] [Abelian Y] [Abelian E]
  [EnoughInjectives C] [EnoughInjectives X] [EnoughInjectives Y]
variable (A : C ⥤ X) (G : X ⥤ E) (B : C ⥤ Y) (H : Y ⥤ E)
  [A.Additive] [G.Additive] [B.Additive] [H.Additive] (e : A ⋙ G ≅ B ⋙ H)

/-- Let `A ⋙ G ≅ B ⋙ H`, and let `A` carry injectives to `G`-acyclic objects. This is the map from the
derived functor of `G` at the complex `A L` to the derived functors of `B` and `H` applied
successively to `L`. It is determined by `exchangeUnit_unit`. -/
@[expose] def exchangeUnit (hA : ∀ I, Injective I → G.rightAcyclic (A.obj I)) :
    A.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus ⟶
      Plus.Q ⋙ B.rightDerivedFunctorPlus ⋙ H.rightDerivedFunctorPlus :=
  haveI (K : CochainComplex.Plus C) :
      IsIso ((Functor.whiskerLeft Plus.Q (composeDerived (A ⋙ G) A G (𝟙 _))).app K) :=
    composeDerived_isIso (A ⋙ G) A G (Iso.refl _) hA K
  haveI := NatIso.isIso_of_isIso_app
    (Functor.whiskerLeft Plus.Q (composeDerived (A ⋙ G) A G (𝟙 _)))
  Functor.whiskerRight A.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus ≫
    inv (Functor.whiskerLeft Plus.Q (composeDerived (A ⋙ G) A G (𝟙 _))) ≫
      Functor.whiskerLeft Plus.Q (composeDerived (A ⋙ G) B H e.hom)

private theorem exchange_cancel {T : Type*} [Category* T] {a b c d f : T} {u : a ⟶ b} {v : b ⟶ c}
    {k : d ⟶ c} {m : d ⟶ f} {w : a ⟶ d} {z : a ⟶ f} [IsIso k] (h₁ : w ≫ k = u ≫ v)
    (h₂ : w ≫ m = z) : u ≫ v ≫ inv k ≫ m = z := by
  rw [← Category.assoc, ← h₁, Category.assoc, IsIso.hom_inv_id_assoc, h₂]

private theorem id_unit (K : CochainComplex.Plus C) :
    Plus.Q.map (NatTrans.mapCochainComplexPlus (𝟙 (A ⋙ G)) |>.app K) = 𝟙 _ :=
  (congrArg Plus.Q.map (ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun _ => rfl))).trans
    (Plus.Q.map_id _)

/-- The map `exchangeUnit` on complexes `G (A L)`. -/
theorem exchangeUnit_unit (hA : ∀ I, Injective I → G.rightAcyclic (A.obj I))
    (L : CochainComplex.Plus C) :
    G.rightDerivedFunctorPlusUnit.app (A.mapCochainComplexPlus.obj L) ≫
        (exchangeUnit A G B H e hA).app L =
      Plus.Q.map (e.hom.mapCochainComplexPlus.app L) ≫
        H.rightDerivedFunctorPlusUnit.app (B.mapCochainComplexPlus.obj L) ≫
          H.rightDerivedFunctorPlus.map (B.rightDerivedFunctorPlusUnit.app L) := by
  let k := Functor.whiskerLeft Plus.Q (composeDerived (A ⋙ G) A G (𝟙 _))
  have hk (K : CochainComplex.Plus C) : IsIso (k.app K) :=
    composeDerived_isIso (A ⋙ G) A G (Iso.refl _) hA K
  have hk' : IsIso k := NatIso.isIso_of_isIso_app k
  have h₀ : (exchangeUnit A G B H e hA).app L =
      G.rightDerivedFunctorPlus.map (A.rightDerivedFunctorPlusUnit.app L) ≫ inv (k.app L) ≫
        (composeDerived (A ⋙ G) B H e.hom).app (Plus.Q.obj L) :=
    congrArg (fun z => G.rightDerivedFunctorPlus.map (A.rightDerivedFunctorPlusUnit.app L) ≫ z ≫
      (composeDerived (A ⋙ G) B H e.hom).app (Plus.Q.obj L)) (NatIso.isIso_inv_app k L)
  refine (congrArg (G.rightDerivedFunctorPlusUnit.app (A.mapCochainComplexPlus.obj L) ≫ ·) h₀).trans ?_
  refine exchange_cancel ?_ (composeDerived_unit (A ⋙ G) B H e.hom L)
  refine (composeDerived_unit (A ⋙ G) A G (𝟙 _) L).trans ?_
  exact (congrArg (· ≫ _) (id_unit A G L)).trans (Category.id_comp _)

/-- The map `exchangeUnit` is an isomorphism if the derived unit of `A` at `L` is an isomorphism. -/
theorem exchangeUnit_isIso (hA : ∀ I, Injective I → G.rightAcyclic (A.obj I))
    (hB : ∀ I, Injective I → H.rightAcyclic (B.obj I)) (L : CochainComplex.Plus C)
    (hL : IsIso (A.rightDerivedFunctorPlusUnit.app L)) :
    IsIso ((exchangeUnit A G B H e hA).app L) := by
  let k := Functor.whiskerLeft Plus.Q (composeDerived (A ⋙ G) A G (𝟙 _))
  have hk (K : CochainComplex.Plus C) : IsIso (k.app K) :=
    composeDerived_isIso (A ⋙ G) A G (Iso.refl _) hA K
  have hk' : IsIso k := NatIso.isIso_of_isIso_app k
  have h₁ : IsIso (G.rightDerivedFunctorPlus.map (A.rightDerivedFunctorPlusUnit.app L)) :=
    Functor.map_isIso G.rightDerivedFunctorPlus _
  have h₂ : IsIso ((inv k).app L) := inferInstance
  have h₃ := composeDerived_isIso (A ⋙ G) B H e hB L
  exact IsIso.comp_isIso' h₁ (IsIso.comp_isIso' h₂ h₃)

private theorem exchange_epi (hA : ∀ I, Injective I → G.rightAcyclic (A.obj I))
    (J : CochainComplex.Plus C) (hJ : ∀ n, Injective (J.obj.X n)) :
    Epi ((Functor.whiskerLeft A.mapCochainComplexPlus G.rightDerivedFunctorPlusUnit).app J) := by
  have : IsIso (G.rightDerivedFunctorPlusUnit.app (A.mapCochainComplexPlus.obj J)) :=
    acyclicUnit G _ fun n => hA _ (hJ n)
  exact inferInstanceAs (Epi (G.rightDerivedFunctorPlusUnit.app (A.mapCochainComplexPlus.obj J)))

end Exchange

section ExchangeSource

variable {C C' X X' Y E : Type*} [Category* C] [Category* C'] [Category* X] [Category* X']
  [Category* Y] [Category* E]
  [Abelian C] [Abelian C'] [Abelian X] [Abelian X'] [Abelian Y] [Abelian E]
  [EnoughInjectives C] [EnoughInjectives C'] [EnoughInjectives X] [EnoughInjectives X']
  [EnoughInjectives Y]
variable (A : C ⥤ X) (G : X ⥤ E) (B : C ⥤ Y) (H : Y ⥤ E)
  [A.Additive] [G.Additive] [B.Additive] [H.Additive] (e : A ⋙ G ≅ B ⋙ H)
variable (A' : C' ⥤ X') (G' : X' ⥤ E) (B' : C' ⥤ Y)
  [A'.Additive] [G'.Additive] [B'.Additive] (e' : A' ⋙ G' ≅ B' ⋙ H)
variable (P : C ⥤ C') (P' : X ⥤ X')
  [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [P'.Additive] [PreservesFiniteLimits P'] [PreservesFiniteColimits P']

private theorem source_left {T : Type*} [Category* T] {a b c d f g h k : T} {u : a ⟶ b} {t : b ⟶ c}
    {m : c ⟶ d} {r : d ⟶ f} {p : a ⟶ g} {u' : g ⟶ c} {m' : g ⟶ h} {u'' : h ⟶ d} {q : h ⟶ k}
    {v : k ⟶ f} (h₁ : u ≫ t = p ≫ u') (h₂ : u' ≫ m = m' ≫ u'') (h₃ : u'' ≫ r = q ≫ v) :
    u ≫ t ≫ m ≫ r = (p ≫ m' ≫ q) ≫ v := by
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc u', h₂, Category.assoc, h₃]
  simp only [Category.assoc]

private theorem source_right {T : Type*} [Category* T] {a b c d f g h k : T} {u : a ⟶ b} {t : b ⟶ c}
    {r : c ⟶ d} {p : a ⟶ f} {v : f ⟶ g} {w : g ⟶ c} {m : g ⟶ h} {w' : h ⟶ d} {m' : f ⟶ k}
    {v' : k ⟶ h} (h₁ : u ≫ t = p ≫ v ≫ w) (h₂ : w ≫ r = m ≫ w') (h₃ : v ≫ m = m' ≫ v') :
    u ≫ t ≫ r = (p ≫ m') ≫ v' ≫ w' := by
  have e₁ : (p ≫ v ≫ w) ≫ r = p ≫ v ≫ w ≫ r := by simp only [Category.assoc]
  have e₂ : p ≫ v ≫ m ≫ w' = p ≫ (v ≫ m) ≫ w' := by simp only [Category.assoc]
  rw [← Category.assoc, h₁, e₁, h₂, e₂, h₃]
  simp only [Category.assoc]

private theorem map_two {T T' : Type*} [Category* T] [Category* T'] (V : T ⥤ T') {a b c x : T}
    {i : a ⟶ b} {j : b ⟶ c} {p : a ⟶ x} {q : x ⟶ c} (h : i ≫ j = p ≫ q) :
    V.map i ≫ V.map j = V.map p ≫ V.map q := by
  rw [← V.map_comp, ← V.map_comp, h]

/-- The map `exchangeUnit` commutes with exact changes of the source. -/
theorem exchangeUnit_transfer (hA : ∀ I, Injective I → G.rightAcyclic (A.obj I))
    (hA' : ∀ I, Injective I → G'.rightAcyclic (A'.obj I))
    (g : G ⟶ P' ⋙ G') (a : A ⋙ P' ⟶ P ⋙ A') (b : B ⟶ P ⋙ B')
    (w : ∀ M, g.app (A.obj M) ≫ G'.map (a.app M) ≫ e'.hom.app (P.obj M) =
      e.hom.app M ≫ H.map (b.app M)) (L : CochainComplex.Plus C) :
    (transfer G G' P' g).app (A.mapCochainComplexPlus.obj L) ≫
        G'.rightDerivedFunctorPlus.map (Plus.Q.map (a.mapCochainComplexPlus.app L)) ≫
          (exchangeUnit A' G' B' H e' hA').app (P.mapCochainComplexPlus.obj L) =
      (exchangeUnit A G B H e hA).app L ≫
        H.rightDerivedFunctorPlus.map ((transfer B B' P b).app L) := by
  let s : A.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus ⟶
      P.mapCochainComplexPlus ⋙ Plus.Q ⋙ B'.rightDerivedFunctorPlus ⋙ H.rightDerivedFunctorPlus :=
    Functor.whiskerLeft A.mapCochainComplexPlus (transfer G G' P' g) ≫
      Functor.whiskerRight a.mapCochainComplexPlus (Plus.Q ⋙ G'.rightDerivedFunctorPlus) ≫
        Functor.whiskerLeft P.mapCochainComplexPlus (exchangeUnit A' G' B' H e' hA')
  let r : A.mapCochainComplexPlus ⋙ Plus.Q ⋙ G.rightDerivedFunctorPlus ⟶
      P.mapCochainComplexPlus ⋙ Plus.Q ⋙ B'.rightDerivedFunctorPlus ⋙ H.rightDerivedFunctorPlus :=
    exchangeUnit A G B H e hA ≫ Functor.whiskerRight (transfer B B' P b) H.rightDerivedFunctorPlus
  have hH : (CochainComplex.Plus.quasiIso C).IsInvertedBy (P.mapCochainComplexPlus ⋙ Plus.Q ⋙
      B'.rightDerivedFunctorPlus ⋙ H.rightDerivedFunctorPlus) := fun _ _ i hi =>
    have := transfer_inverts B' P i hi
    Functor.map_isIso H.rightDerivedFunctorPlus
      ((P.mapCochainComplexPlus ⋙ Plus.Q ⋙ B'.rightDerivedFunctorPlus).map i)
  refine congrArg (fun a => a.app L) (ext_of_unit (s := s) (r := r)
    (Functor.whiskerLeft A.mapCochainComplexPlus G.rightDerivedFunctorPlusUnit)
    (exchange_epi A G hA) hH fun K => ?_)
  refine (source_left (transfer_unit G G' P' g (A.mapCochainComplexPlus.obj K))
    (G'.rightDerivedFunctorPlusUnit.naturality (a.mapCochainComplexPlus.app K)).symm
    (exchangeUnit_unit A' G' B' H e' hA' (P.mapCochainComplexPlus.obj K))).trans ?_
  refine Eq.trans ?_ (source_right (exchangeUnit_unit A G B H e hA K)
    (map_two H.rightDerivedFunctorPlus (transfer_unit B B' P b K))
    (H.rightDerivedFunctorPlusUnit.naturality (b.mapCochainComplexPlus.app K)).symm).symm
  refine congrArg (· ≫ _) ((map_three Plus.Q ?_).trans (Plus.Q.map_comp _ _).symm |>.trans
    (Plus.Q.map_comp _ _))
  exact ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => w (K.obj.X n))

end ExchangeSource

section ExchangeTarget

variable {C C' X X' Y Y' E E' : Type*} [Category* C] [Category* C'] [Category* X] [Category* X']
  [Category* Y] [Category* Y'] [Category* E] [Category* E']
  [Abelian C] [Abelian C'] [Abelian X] [Abelian X'] [Abelian Y] [Abelian Y'] [Abelian E] [Abelian E']
  [EnoughInjectives C] [EnoughInjectives C'] [EnoughInjectives X] [EnoughInjectives X']
  [EnoughInjectives Y] [EnoughInjectives Y']
variable (A : C ⥤ X) (G : X ⥤ E) (B : C ⥤ Y) (H : Y ⥤ E)
  [A.Additive] [G.Additive] [B.Additive] [H.Additive] (e : A ⋙ G ≅ B ⋙ H)
variable (A' : C' ⥤ X') (G' : X' ⥤ E') (B' : C' ⥤ Y') (H' : Y' ⥤ E')
  [A'.Additive] [G'.Additive] [B'.Additive] [H'.Additive] (e' : A' ⋙ G' ≅ B' ⋙ H')
variable (L : C ⥤ C') (V : X ⥤ X') (W : Y ⥤ Y') (U : E ⥤ E')
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
variable (g : G ⋙ U ≅ V ⋙ G') (b : B ⋙ W ≅ L ⋙ B') (c : H ⋙ U ≅ W ⋙ H')

private theorem target_left {T : Type*} [Category* T] {x₀ x₁ x₂ x₃ x₄ y₁ y₂ y₃ z₁ z₂ z₃ : T}
    {i : x₀ ⟶ x₁} {u : x₁ ⟶ x₂} {r : x₂ ⟶ x₃} {k : x₃ ⟶ x₄} {c : x₀ ⟶ y₁} {v : y₁ ⟶ x₃}
    {q : y₁ ⟶ y₂} {n : y₂ ⟶ y₃} {m : y₃ ⟶ x₄} {q' : x₀ ⟶ z₁} {c' : z₁ ⟶ y₂} {j : z₁ ⟶ z₂}
    {n' : z₂ ⟶ z₃} {r' : z₃ ⟶ y₃}
    (h₁ : i ≫ u ≫ r = c ≫ v) (h₂ : v ≫ k = q ≫ n ≫ m) (h₃ : c ≫ q = q' ≫ c')
    (h₄ : j ≫ n' ≫ r' = c' ≫ n) :
    (i ≫ u) ≫ r ≫ k = q' ≫ j ≫ n' ≫ r' ≫ m := by
  have e₁ : (i ≫ u) ≫ r ≫ k = (i ≫ u ≫ r) ≫ k := by simp only [Category.assoc]
  have e₂ : q' ≫ j ≫ n' ≫ r' ≫ m = q' ≫ (j ≫ n' ≫ r') ≫ m := by simp only [Category.assoc]
  rw [e₁, h₁, Category.assoc, h₂, ← Category.assoc, h₃, e₂, h₄]
  simp only [Category.assoc]

private theorem target_right {T : Type*} [Category* T]
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ : T}
    {i : x₀ ⟶ x₁} {u : x₁ ⟶ x₂} {a : x₂ ⟶ x₃} {k : x₃ ⟶ x₄} {r : x₄ ⟶ x₅} {t : x₅ ⟶ x₆}
    {a' : x₁ ⟶ y₁} {u' : y₁ ⟶ x₃} {q : y₁ ⟶ y₂} {n : y₂ ⟶ y₃} {m : y₃ ⟶ x₄}
    {q' : x₀ ⟶ z₁} {j : z₁ ⟶ z₂} {β : z₂ ⟶ y₂} {n' : z₂ ⟶ z₃} {β' : z₃ ⟶ y₃} {c : z₃ ⟶ z₄}
    {m' : z₄ ⟶ x₅} {t' : z₄ ⟶ y₄} {m'' : y₄ ⟶ x₆} {r' : z₃ ⟶ y₄}
    (h₁ : u ≫ a = a' ≫ u') (h₂ : u' ≫ k = q ≫ n ≫ m) (h₃ : i ≫ a' ≫ q = q' ≫ j ≫ β)
    (h₄ : β ≫ n = n' ≫ β') (h₅ : β' ≫ m ≫ r = c ≫ m') (h₆ : m' ≫ t = t' ≫ m'')
    (h₇ : c ≫ t' = r') :
    (i ≫ u) ≫ a ≫ k ≫ r ≫ t = q' ≫ j ≫ n' ≫ r' ≫ m'' := by
  have e₁ : (i ≫ u) ≫ a ≫ k ≫ r ≫ t = i ≫ (u ≫ a) ≫ k ≫ r ≫ t := by simp only [Category.assoc]
  have e₂ : i ≫ (a' ≫ u') ≫ k ≫ r ≫ t = i ≫ a' ≫ (u' ≫ k) ≫ r ≫ t := by
    simp only [Category.assoc]
  have e₃ : i ≫ a' ≫ (q ≫ n ≫ m) ≫ r ≫ t = (i ≫ a' ≫ q) ≫ n ≫ m ≫ r ≫ t := by
    simp only [Category.assoc]
  have e₄ : (q' ≫ j ≫ β) ≫ n ≫ m ≫ r ≫ t = q' ≫ j ≫ (β ≫ n) ≫ m ≫ r ≫ t := by
    simp only [Category.assoc]
  have e₅ : q' ≫ j ≫ (n' ≫ β') ≫ m ≫ r ≫ t = q' ≫ j ≫ n' ≫ (β' ≫ m ≫ r) ≫ t := by
    simp only [Category.assoc]
  rw [e₁, h₁, e₂, h₂, e₃, h₃, e₄, h₄, e₅, h₅, Category.assoc, h₆, ← h₇]
  simp only [Category.assoc]

/-- The map `exchangeUnit` commutes with exact changes of the target. -/
theorem exchangeUnit_restrict (hA : ∀ I, Injective I → Injective (A.obj I))
    (hG : ∀ I, Injective I → G.rightAcyclic (A.obj I))
    (hA' : ∀ I, Injective I → G'.rightAcyclic (A'.obj I))
    (hg : ∀ I, Injective I → G'.rightAcyclic (V.obj I))
    (hb : ∀ I, Injective I → B'.rightAcyclic (L.obj I))
    (hh : ∀ I, Injective I → H'.rightAcyclic (W.obj I))
    (a : A ⋙ V ⟶ L ⋙ A')
    (w : ∀ M, g.hom.app (A.obj M) ≫ G'.map (a.app M) ≫ e'.hom.app (L.obj M) =
      U.map (e.hom.app M) ≫ c.hom.app (B.obj M) ≫ H'.map (b.hom.app M))
    (K : CochainComplex.Plus C) :
    (restrictDerived G G' V U g hg).app (A.mapCochainComplexPlus.obj K) ≫
        U.mapDerivedCategoryPlus.map ((exchangeUnit A G B H e hG).app K) =
      G'.rightDerivedFunctorPlus.map (Plus.Q.map (a.mapCochainComplexPlus.app K)) ≫
        (exchangeUnit A' G' B' H' e' hA').app (L.mapCochainComplexPlus.obj K) ≫
          H'.rightDerivedFunctorPlus.map ((restrictDerived B B' L W b hb).app K) ≫
            (restrictPlus H H' W U c hh).app (B.rightDerivedFunctorPlus.obj (Plus.Q.obj K)) := by
  let s : A.mapCochainComplexPlus ⋙ V.mapCochainComplexPlus ⋙ Plus.Q ⋙ G'.rightDerivedFunctorPlus ⟶
      Plus.Q ⋙ B.rightDerivedFunctorPlus ⋙ H.rightDerivedFunctorPlus ⋙ U.mapDerivedCategoryPlus :=
    Functor.whiskerLeft A.mapCochainComplexPlus (restrictDerived G G' V U g hg) ≫
      Functor.whiskerRight (exchangeUnit A G B H e hG) U.mapDerivedCategoryPlus
  let r : A.mapCochainComplexPlus ⋙ V.mapCochainComplexPlus ⋙ Plus.Q ⋙ G'.rightDerivedFunctorPlus ⟶
      Plus.Q ⋙ B.rightDerivedFunctorPlus ⋙ H.rightDerivedFunctorPlus ⋙ U.mapDerivedCategoryPlus :=
    Functor.whiskerRight a.mapCochainComplexPlus (Plus.Q ⋙ G'.rightDerivedFunctorPlus) ≫
      Functor.whiskerLeft L.mapCochainComplexPlus (exchangeUnit A' G' B' H' e' hA') ≫
        Functor.whiskerRight (restrictDerived B B' L W b hb) H'.rightDerivedFunctorPlus ≫
          Functor.whiskerLeft (Plus.Q ⋙ B.rightDerivedFunctorPlus) (restrictPlus H H' W U c hh)
  refine congrArg (fun a => a.app K) (ext_of_unit (s := s) (r := r)
    (Functor.whiskerLeft A.mapCochainComplexPlus (restrictSource G G' V U g))
    (fun J hJ => restrictSource_epi G G' V U g hg _ fun n => hA _ (hJ n))
    (inverts_of_derived (B.rightDerivedFunctorPlus ⋙ H.rightDerivedFunctorPlus ⋙
      U.mapDerivedCategoryPlus)) fun K => ?_)
  refine (target_left (restrictDerived_unit G G' V U g hg (A.mapCochainComplexPlus.obj K))
    (map_three_back U.mapDerivedCategoryPlus (exchangeUnit_unit A G B H e hG K))
    ((plusFactors U).inv.naturality (e.hom.mapCochainComplexPlus.app K)).symm
    (restrictDerived_unit H H' W U c hh (B.mapCochainComplexPlus.obj K))).trans (Eq.symm ?_)
  refine target_right
    (G'.rightDerivedFunctorPlusUnit.naturality (a.mapCochainComplexPlus.app K)).symm
    (exchangeUnit_unit A' G' B' H' e' hA' (L.mapCochainComplexPlus.obj K))
    (map_three_three Plus.Q ?_)
    (H'.rightDerivedFunctorPlusUnit.naturality (b.hom.mapCochainComplexPlus.app K))
    (map_three H'.rightDerivedFunctorPlus (restrictDerived_unit B B' L W b hb K))
    ((restrictPlus H H' W U c hh).naturality (B.rightDerivedFunctorPlusUnit.app K))
    (restrictPlus_Q H H' W U c hh (B.mapCochainComplexPlus.obj K))
  exact ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => w (K.obj.X n))

end ExchangeTarget

end Masullo.PartII.Chapter3.EtaleMixed.SpecialTower
