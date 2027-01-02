module

public import Masullo.Foundations.PrismaticSite.BaseChange.Scalars
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# Comparison maps of right derived functors and changes of rings

General statements for Complete, Part II, Theorem II.3.5.2.2, p. 188, where the base ring `D_c` changes
with `c`. All maps of this file are natural transformations out of a right derived functor, and they are
determined by their composites with the derived units (`ext_of_unit`).

* `transfer_trans`, `transfer_whisker`, `transfer_refl`: the maps `transfer` compose, and they respect
  natural transformations of the exact functors.
* `restrictDerived`: a derived functor commutes with an exact change of the target. The laws for the
  identity and for two successive changes are `restrictDerived_counit` and `restrictDerived_triangle`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PerfectTower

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

end Masullo.PartII.Chapter3.EtaleMixed.PerfectTower
