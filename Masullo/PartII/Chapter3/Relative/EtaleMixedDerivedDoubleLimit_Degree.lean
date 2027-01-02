module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDerivedDoubleLimit_Successive

/-!
# Diagrams of rings as complexes of modules in degree zero

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15655–15670). The preceding files treat complexes
of diagrams of modules. Here a diagram of rings `D` with a compatible map from one ring `B` gives a
diagram of `B`-modules (`modulesOver`), placed in degree zero.

* `zeroMap`, `zeroChange`: maps of complexes in degree zero, and the change of the category;
* `presentsLimit_zero`, `surjectiveOrders_zero`: a family of maps of diagrams which presents a limit
  also does so for the complexes in degree zero, and the same for surjective transition maps;
* `modulesMap`, `ringFamily`: the maps of `B`-modules underlying maps of diagrams of rings.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram
attribute [local instance] essentiallySmall_orders

/-! ### Complexes in degree zero -/

section Zero

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]

/-- A map of objects as a map of complexes in degree zero. -/
@[expose] def zeroMap {M N : C} (v : M ⟶ N) : inDegreeZero M ⟶ inDegreeZero N :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map v)

/-- Maps of complexes in degree zero compose. -/
theorem zeroMap_comp {M N O : C} (v : M ⟶ N) (w : N ⟶ O) :
    zeroMap v ≫ zeroMap w = zeroMap (v ≫ w) :=
  ObjectProperty.hom_ext _ ((CochainComplex.singleFunctor C 0).map_comp v w).symm

/-- The identity as a map of complexes in degree zero. -/
theorem zeroMap_id (M : C) : zeroMap (𝟙 M) = 𝟙 (inDegreeZero M) :=
  ObjectProperty.hom_ext _ ((CochainComplex.singleFunctor C 0).map_id M)

/-- An isomorphism of objects gives an isomorphism of complexes in degree zero. -/
theorem zeroMap_isIso {M N : C} (v : M ⟶ N) [IsIso v] : IsIso (zeroMap v) :=
  ⟨zeroMap (inv v), (zeroMap_comp _ _).trans ((congrArg zeroMap (IsIso.hom_inv_id v)).trans (zeroMap_id M)),
    (zeroMap_comp _ _).trans ((congrArg zeroMap (IsIso.inv_hom_id v)).trans (zeroMap_id N))⟩

variable (L : C ⥤ E) (U : D ⥤ E) [L.Additive] [U.Additive]

/-- A map `L M → U N` as a map of complexes in degree zero. -/
@[expose] def zeroChange {M : C} {N : D} (v : L.obj M ⟶ U.obj N) :
    L.mapCochainComplexPlus.obj (inDegreeZero M) ⟶ U.mapCochainComplexPlus.obj (inDegreeZero N) :=
  ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app M ≫
    (CochainComplex.singleFunctor E 0).map v ≫
      (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app N)

/-- The map `zeroChange` followed by the identification of degree zero. -/
theorem zeroChange_singleMap {M : C} {N : D} (v : L.obj M ⟶ U.obj N) :
    zeroChange L U v ≫ singleMap U (𝟙 (U.obj N)) = singleMap L v := by
  refine ObjectProperty.hom_ext _ ?_
  have h : (CochainComplex.singleFunctor E 0).map (𝟙 (U.obj N)) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  have h₁ : ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app M ≫
      (CochainComplex.singleFunctor E 0).map v ≫
        (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app N) ≫
      (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).hom.app N ≫
        (CochainComplex.singleFunctor E 0).map (𝟙 (U.obj N)) =
      (HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app M ≫
        (CochainComplex.singleFunctor E 0).map v := by
    rw [h]
    erw [Category.comp_id]
    rw [Category.assoc, Category.assoc]
    erw [Iso.inv_hom_id_app]
    erw [Category.comp_id]
  exact h₁

private theorem paste_degree {a b c d e m : E} (i : a ⟶ b) (j : b ⟶ c) (j' : c ⟶ b) (v : b ⟶ d)
    (k : d ⟶ m) (k' : m ⟶ d) (l : d ⟶ e) (l' : e ⟶ d) (h : j ≫ j' = 𝟙 b) (h₁ : k ≫ k' = 𝟙 d)
    (h₂ : l ≫ l' = 𝟙 d) : ((i ≫ j) ≫ (j' ≫ v ≫ k) ≫ k' ≫ l) ≫ l' = i ≫ v := by
  simp only [Category.assoc]
  rw [h₂, Category.comp_id, h₁, Category.comp_id, ← Category.assoc j, h, Category.id_comp]

/-- The term of degree zero of `zeroChange` is the given map. -/
theorem zeroChange_degree {M : C} {N : D} (v : L.obj M ⟶ U.obj N) :
    (zeroChange L U v).hom.f 0 ≫ U.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom =
      L.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫ v := by
  have h₁ := HomologicalComplex.singleMapHomologicalComplex_hom_app_self (c := .up ℤ) L 0 M
  have h₂ := HomologicalComplex.singleMapHomologicalComplex_inv_app_self (c := .up ℤ) U 0 N
  have h₃ := HomologicalComplex.single_map_f_self (.up ℤ) 0 v
  have h : (zeroChange L U v).hom.f 0 =
      (L.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (L.obj M)).inv) ≫
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (L.obj M)).hom ≫ v ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (U.obj N)).inv) ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (U.obj N)).hom ≫
        U.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv :=
    congrArg₂ (· ≫ ·) h₁ (congrArg₂ (· ≫ ·) h₃ h₂)
  refine (congrArg (· ≫ U.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom) h).trans ?_
  exact paste_degree _ _ _ _ _ _ _ _ (Iso.inv_hom_id _) (Iso.inv_hom_id _)
    ((U.map_comp _ _).symm.trans ((congrArg U.map (Iso.inv_hom_id _)).trans (U.map_id _)))

/-- The term of degree zero of `singleMap` is the given map. -/
theorem singleMap_degree {M : C} {N : E} (v : L.obj M ⟶ N) :
    (singleMap L v).hom.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom =
      L.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫ v := by
  have h₁ := HomologicalComplex.singleMapHomologicalComplex_hom_app_self (c := .up ℤ) L 0 M
  have h₃ := HomologicalComplex.single_map_f_self (.up ℤ) 0 v
  refine (congrArg (· ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom)
    (congrArg₂ (· ≫ ·) h₁ h₃)).trans ?_
  simp only [Category.assoc]
  rw [Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- Outside degree zero the terms of a complex in degree zero vanish. -/
theorem inDegreeZero_isZero (M : C) {q : ℤ} (hq : q ≠ 0) : IsZero ((inDegreeZero M).obj.X q) :=
  HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M q hq

/-- A map of complexes in degree zero is determined by its term of degree zero. -/
theorem eq_zeroMap {M N : C} (f : inDegreeZero M ⟶ inDegreeZero N) (v : M ⟶ N)
    (h : f.hom.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫ v) : f = zeroMap v := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun q => ?_)
  rcases eq_or_ne q 0 with rfl | hq
  · refine (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom).mp (h.trans ?_)
    refine Eq.trans ?_ (congrArg (· ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom)
      (HomologicalComplex.single_map_f_self (.up ℤ) 0 v)).symm
    simp only [Category.assoc]
    rw [Iso.inv_hom_id, Category.comp_id]
  · exact (inDegreeZero_isZero N hq).eq_of_tgt _ _

/-- The term of degree zero of a map to `U N`, after the identification of degree zero. -/
theorem singleMap_degree_comp {N : D} {A : CochainComplex.Plus E}
    (f : A ⟶ U.mapCochainComplexPlus.obj (inDegreeZero N)) {a : E} (i : A.obj.X 0 ⟶ a)
    (v : a ⟶ U.obj N) (h : f.hom.f 0 ≫ U.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom =
      i ≫ v) : (f ≫ singleMap U (𝟙 (U.obj N))).hom.f 0 ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (U.obj N)).hom = i ≫ v := by
  refine Eq.trans ?_ h
  refine (Category.assoc _ _ _).trans (congrArg (f.hom.f 0 ≫ ·) ?_)
  exact (singleMap_degree U (𝟙 (U.obj N))).trans (Category.comp_id _)

end Zero

/-! ### Limits and surjective transition maps in degree zero -/

section Orders

variable {R : Type u} [CommRing R] {K : Type (u + 1)} [Category.{u} K] {P : Type} [SmallCategory P]

private theorem subsingleton_of_isZero {C : Type*} [Category* C] {F : C ⥤ ModuleCat.{u} R}
    (h : IsZero F) (c : C) : Subsingleton (F.obj c) :=
  ModuleCat.subsingleton_of_isZero ((Functor.isZero_iff F).mp h c)

/-- Being presented as a limit is invariant under isomorphisms. -/
theorem PresentsLimit.of_iso {M M' : K ⥤ ModuleCat.{u} R} {E E' : K × P ⥤ ModuleCat.{u} R}
    {t : (constantOrders R K P).obj M ⟶ E} {t' : (constantOrders R K P).obj M' ⟶ E'}
    (h : PresentsLimit t) (m : M' ≅ M) (e : E' ≅ E)
    (w : t' ≫ e.hom = (constantOrders R K P).map m.hom ≫ t) : PresentsLimit t' := by
  intro c
  have hw (p : P) (x : M'.obj c) : (e.hom.app (c, p)).hom ((t'.app (c, p)).hom x) =
      (t.app (c, p)).hom ((m.hom.app c).hom x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w (c, p)) x
  have he (p : P) (x : E'.obj (c, p)) : (e.inv.app (c, p)).hom ((e.hom.app (c, p)).hom x) = x :=
    ConcreteCategory.congr_hom (e.hom_inv_id_app (c, p)) x
  have hm (x : M'.obj c) : (m.inv.app c).hom ((m.hom.app c).hom x) = x :=
    ConcreteCategory.congr_hom (m.hom_inv_id_app c) x
  have hm' (x : M.obj c) : (m.hom.app c).hom ((m.inv.app c).hom x) = x :=
    ConcreteCategory.congr_hom (m.inv_hom_id_app c) x
  refine ⟨fun x y hxy => ?_, fun z hz => ?_⟩
  · have := (h c).1 _ _ fun p => (hw p x).symm.trans ((congrArg _ (hxy p)).trans (hw p y))
    exact (hm x).symm.trans ((congrArg (m.inv.app c).hom this).trans (hm y))
  · obtain ⟨x, hx⟩ := (h c).2 (fun p => (e.hom.app (c, p)).hom (z p)) fun {p q} s =>
      (ConcreteCategory.congr_hom (e.hom.naturality ((𝟙 c, s) : (c, p) ⟶ (c, q))) (z p)).symm.trans
        (congrArg (e.hom.app (c, q)).hom (hz s))
    refine ⟨(m.inv.app c).hom x, fun p => ?_⟩
    have h₁ := (hw p ((m.inv.app c).hom x)).trans ((congrArg (t.app (c, p)).hom (hm' x)).trans (hx p))
    exact (he p _).symm.trans ((congrArg (e.inv.app (c, p)).hom h₁).trans (he p (z p)))

/-- A family of maps of diagrams which presents a limit does so for the complexes in degree zero. -/
theorem presentsLimit_zero {D : Type*} [Category* D] [Abelian D]
    (U : D ⥤ (K × P ⥤ ModuleCat.{u} R)) [U.Additive] {M : K ⥤ ModuleCat.{u} R} {N : D}
    {v : (constantOrders R K P).obj M ⟶ U.obj N} (h : PresentsLimit v) (q : ℤ) :
    PresentsLimit (M := (inDegreeZero M).obj.X q) ((zeroChange (constantOrders R K P) U v).hom.f q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact h.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)
      (U.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N))
      (zeroChange_degree (constantOrders R K P) U v)
  · intro c
    have h₁ := subsingleton_of_isZero (inDegreeZero_isZero M hq) c
    have h₂ (p : P) := subsingleton_of_isZero (U.map_isZero (inDegreeZero_isZero N hq)) (c, p)
    exact ⟨fun x y _ => @Subsingleton.elim _ h₁ x y,
      fun z _ => ⟨0, fun p => @Subsingleton.elim _ (h₂ p) _ _⟩⟩

/-- A family of maps of diagrams which presents a limit does so for the complexes in degree zero. -/
theorem presentsLimit_single {M : K ⥤ ModuleCat.{u} R} {N : K × P ⥤ ModuleCat.{u} R}
    {v : (constantOrders R K P).obj M ⟶ N} (h : PresentsLimit v) (q : ℤ) :
    PresentsLimit (M := (inDegreeZero M).obj.X q) ((singleMap (constantOrders R K P) v).hom.f q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact h.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N) (singleMap_degree (constantOrders R K P) v)
  · intro c
    have h₁ := subsingleton_of_isZero (inDegreeZero_isZero M hq) c
    have h₂ (p : P) := subsingleton_of_isZero (inDegreeZero_isZero N hq) (c, p)
    exact ⟨fun x y _ => @Subsingleton.elim _ h₁ x y,
      fun z _ => ⟨0, fun p => @Subsingleton.elim _ (h₂ p) _ _⟩⟩

private theorem paste_factor {C : Type*} [Category* C] {a b c a' b' c' : C} (f : a ⟶ c) (g : a ⟶ b)
    (h : b ⟶ c) (i : a ⟶ a') (j : b ⟶ b') (k : c ⟶ c') (f' : a' ⟶ c') (g' : a' ⟶ b') (h' : b' ⟶ c')
    (hk : IsIso k) (hf : f ≫ k = i ≫ f') (hg : g ≫ j = i ≫ g') (hh : h ≫ k = j ≫ h') (e : f' = g' ≫ h') :
    f = g ≫ h := by
  rw [← cancel_mono k, hf, e, Category.assoc, hh, ← Category.assoc g, hg, Category.assoc]

/-- A factorization of a family of maps over the two orders through a family over the first order holds
for the complexes in degree zero. -/
theorem factor_zero {M : K ⥤ ModuleCat.{u} R} {N : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R}
    {E : K × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} R} (v : (constantOrders R K (ℕ+ × ℕ+)ᵒᵈ).obj M ⟶ E)
    (v₁ : (constantOrders R K ℕ+ᵒᵈ).obj M ⟶ N)
    (v₂ : (constantOrders R (K × ℕ+ᵒᵈ) ℕ+ᵒᵈ).obj N ⟶ (rowDiagram R K).obj E)
    (h : ∀ i, v.app ((splitOrders K).obj i) = v₁.app i.1 ≫ v₂.app i) (q : ℤ)
    (i : (K × ℕ+ᵒᵈ) × ℕ+ᵒᵈ) :
    ((singleMap (constantOrders R K (ℕ+ × ℕ+)ᵒᵈ) v).hom.f q).app ((splitOrders K).obj i) =
      ((singleMap (constantOrders R K ℕ+ᵒᵈ) v₁).hom.f q).app i.1 ≫
        ((zeroChange (constantOrders R (K × ℕ+ᵒᵈ) ℕ+ᵒᵈ) (rowDiagram R K) v₂).hom.f q).app i := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact paste_factor _ _ _
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom.app i.1.1)
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom.app i.1)
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).hom.app ((splitOrders K).obj i)) _ _ _
      (NatIso.hom_app_isIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 E) _)
      (NatTrans.congr_app (singleMap_degree (constantOrders R K _) v) _)
      (NatTrans.congr_app (singleMap_degree (constantOrders R K _) v₁) _)
      (NatTrans.congr_app (zeroChange_degree (constantOrders R (K × ℕ+ᵒᵈ) _) (rowDiagram R K) v₂) _)
      (h i)
  · exact ((Functor.isZero_iff _).mp (inDegreeZero_isZero E hq) _).eq_of_tgt _ _

/-- A diagram with surjective transition maps, as a complex in degree zero. -/
theorem surjectiveOrders_zero {E : K × P ⥤ ModuleCat.{u} R} (h : SurjectiveOrders E) (q : ℤ) :
    SurjectiveOrders ((inDegreeZero E).obj.X q) := by
  intro c p p' s
  rcases eq_or_ne q 0 with rfl | hq
  · let e : (inDegreeZero E).obj.X 0 ≅ E := HomologicalComplex.singleObjXSelf (.up ℤ) 0 E
    intro y
    obtain ⟨x, hx⟩ := h c s ((e.hom.app (c, p')).hom y)
    refine ⟨(e.inv.app (c, p)).hom x, ?_⟩
    exact (ConcreteCategory.congr_hom (e.inv.naturality ((𝟙 c, s) : (c, p) ⟶ (c, p'))) x).symm.trans
      ((congrArg (e.inv.app (c, p')).hom hx).trans
        (ConcreteCategory.congr_hom (e.hom_inv_id_app (c, p')) y))
  · have h₂ := subsingleton_of_isZero (inDegreeZero_isZero E hq) (c, p')
    exact fun y => ⟨0, @Subsingleton.elim _ h₂ _ _⟩

/-- If the transition maps in both orders are surjective, so are those of each row. -/
theorem SurjectiveOrders.rowDiagram {E : K × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} R}
    (h : SurjectiveOrders E) : SurjectiveOrders ((rowDiagram R K).obj E) :=
  fun c k k' s => h c.1 ((splitOrders K).map ((𝟙 c, s) : (c, k) ⟶ (c, k'))).2

/-- If the transition maps in both orders are surjective, so are those of the diagonal. -/
theorem SurjectiveOrders.diagonal {E : K × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} R}
    (h : SurjectiveOrders E) :
    SurjectiveOrders ((restrictOrders R K SpecialDiagonal.diagonal).obj E) :=
  fun c _ _ s => h c (SpecialDiagonal.diagonal.map s)

end Orders

/-! ### Diagrams of rings as diagrams of modules -/

section Rings

variable {B : Type u} [CommRing B] {I : Type*} [Category* I]

/-- The ring map `B → D i` of a compatible family. -/
@[expose] def scalarsOver {D : I ⥤ CommRingCat.{u}}
    (β : (Functor.const I).obj (CommRingCat.of B) ⟶ D) (i : I) : B →+* D.obj i := (β.app i).hom

/-- A diagram of rings `D` with a compatible map from one ring `B`, as a diagram of `B`-modules. -/
@[expose] def modulesOver {D : I ⥤ CommRingCat.{u}}
    (β : (Functor.const I).obj (CommRingCat.of B) ⟶ D) : I ⥤ ModuleCat.{u} B where
  obj i := @ModuleCat.of B _ (D.obj i) _ (Module.compHom (D.obj i) (scalarsOver β i))
  map {i j} s :=
    letI : Module B (D.obj i) := Module.compHom (D.obj i) (scalarsOver β i)
    letI : Module B (D.obj j) := Module.compHom (D.obj j) (scalarsOver β j)
    ModuleCat.ofHom
      { toFun := (D.map s).hom
        map_add' := map_add _
        map_smul' := fun b x => ((D.map s).hom.map_mul (scalarsOver β i b) x).trans
          (congrArg (· * (D.map s).hom x)
            (ConcreteCategory.congr_hom (β.naturality s).symm b)) }
  map_id i := ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom (D.map_id i) x
  map_comp s t := ConcreteCategory.hom_ext _ _ fun x =>
    ConcreteCategory.congr_hom (D.map_comp s t) x

variable {D E F : I ⥤ CommRingCat.{u}} {β : (Functor.const I).obj (CommRingCat.of B) ⟶ D}
  {γ : (Functor.const I).obj (CommRingCat.of B) ⟶ E}
  {δ : (Functor.const I).obj (CommRingCat.of B) ⟶ F}

/-- The maps of `modulesOver` are those of the diagram of rings. -/
theorem modulesOver_map {i j : I} (s : i ⟶ j) (x : D.obj i) :
    ((modulesOver β).map s).hom x = (D.map s).hom x := by rfl

/-- The scalars of `modulesOver` act through the map from `B`. -/
theorem modulesOver_smul (i : I) (b : B) (x : D.obj i) :
    (b • (show (modulesOver β).obj i from x) : (modulesOver β).obj i) = scalarsOver β i b * x := by rfl

/-- A map of diagrams of rings under `B` as a map of diagrams of `B`-modules. -/
@[expose] def modulesMap (v : D ⟶ E) (h : β ≫ v = γ) : modulesOver β ⟶ modulesOver γ where
  app i :=
    letI : Module B (D.obj i) := Module.compHom (D.obj i) (scalarsOver β i)
    letI : Module B (E.obj i) := Module.compHom (E.obj i) (scalarsOver γ i)
    ModuleCat.ofHom
      { toFun := (v.app i).hom
        map_add' := map_add _
        map_smul' := fun b x => ((v.app i).hom.map_mul (scalarsOver β i b) x).trans
          (congrArg (· * (v.app i).hom x)
            (ConcreteCategory.congr_hom (NatTrans.congr_app h i) b)) }
  naturality _ _ s := ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom (v.naturality s) x)

/-- The map of modules is the map of rings. -/
theorem modulesMap_app (v : D ⟶ E) (h : β ≫ v = γ) (i : I) (x : D.obj i) :
    ((modulesMap v h).app i).hom x = (v.app i).hom x := by rfl

/-- Maps of diagrams of modules underlying maps of diagrams of rings compose. -/
theorem modulesMap_comp (v : D ⟶ E) (h : β ≫ v = γ) (w : E ⟶ F) (h' : γ ≫ w = δ) :
    modulesMap v h ≫ modulesMap w h' =
      modulesMap (v ≫ w) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) h).trans h')) := by rfl

/-- An isomorphism of diagrams of rings gives an isomorphism of diagrams of modules. -/
theorem modulesMap_isIso (v : D ≅ E) (h : β ≫ v.hom = γ) : IsIso (modulesMap v.hom h) :=
  ⟨modulesMap v.inv (by rw [← h, Category.assoc, v.hom_inv_id, Category.comp_id]),
    NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x =>
      ConcreteCategory.congr_hom (v.hom_inv_id_app i) x)),
    NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x =>
      ConcreteCategory.congr_hom (v.inv_hom_id_app i) x))⟩

end Rings

end Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit
