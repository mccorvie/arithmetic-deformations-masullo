module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartClasses_Presheaf
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheafification_Shift

/-!
# Cohomology sheaves as sheafified cohomology of sections

Complete, Theorem II.3.8.3.1, p. 209. Let `K` be a complex of étale sheaves of `S`-modules on the
formal étale site of a formal target. The cohomology sheaf `Hʲ(K)` is the sheafification of the
presheaf `V ↦ Hʲ(RΓ(V, K))`, naturally for morphisms of the derived category and compatibly with
connecting maps. The map on sections over a chart `V` is a map `Hʲ(RΓ(V, K)) ⟶ Hʲ(K)(V)`. It is not
claimed to be an isomorphism.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.HodgeTate
attribute [local instance] HasDerivedCategory.standard

universe u

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)
  (S : Type u) [CommRing S]

section Functor

/-- The map of cohomology presheaves induced by a morphism of the derived category. On a chart `V`
it is `Hʲ` of the induced map of derived sections over `V`. -/
@[expose] def sectionCohomologyMap {K K' : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S))}
    (φ : K ⟶ K') (j : ℕ) :
    sectionCohomology X S K j ⟶ sectionCohomology X S K' j where
  app V := (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (j : ℤ)).map
    ((chartSections X S V.unop).map φ)
  naturality V W r := by
    let H := DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (j : ℤ)
    exact (H.map_comp _ _).symm.trans
      ((congrArg H.map ((chartRestrict X S r.unop).naturality φ).symm).trans (H.map_comp _ _))

theorem sectionCohomologyMap_app {K K' : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S))}
    (φ : K ⟶ K') (j : ℕ) (V : FormalEt X) : (sectionCohomologyMap X S φ j).app (op V) =
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (j : ℤ)).map
        ((chartSections X S V).map φ) := by rfl

/-- The presheaf `V ↦ Hʲ(RΓ(V, K))` as a functor of `K` in the derived category. -/
@[expose] def sectionCohomologyFunctor (j : ℕ) :
    DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S)) ⥤
      (FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} S where
  obj K := sectionCohomology X S K j
  map φ := sectionCohomologyMap X S φ j
  map_id K := NatTrans.ext (funext fun V =>
    ((chartSections X S V.unop) ⋙ DerivedCategory.homologyFunctor _ (j : ℤ)).map_id K)
  map_comp φ ψ := NatTrans.ext (funext fun V =>
    ((chartSections X S V.unop) ⋙ DerivedCategory.homologyFunctor _ (j : ℤ)).map_comp φ ψ)

end Functor

section Evaluation

variable (K : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S)))

/-- The presheaf `V ↦ Hʲ(RΓ(V, K))` is the cohomology of the derived presheaf underlying `K`,
because evaluation at a chart is exact. -/
@[expose] def sectionCohomologyIso (j : ℕ) : sectionCohomology X S K j ≅
    (DerivedCategory.homologyFunctor ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} S) (j : ℤ)).obj
      ((sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor.obj K) :=
  NatIso.ofComponents
    (fun V => (((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} S)).obj
      V).mapDerivedCategoryHomologyIso (j : ℤ)).app
        ((sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor.obj K))
    (fun r => exactHomology_transformation
      ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} S)).map r) (j : ℤ)
        ((sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor.obj K))

theorem sectionCohomologyIso_app (j : ℕ) (V : FormalEt X) :
    (sectionCohomologyIso X S K j).hom.app (op V) =
      (((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)).mapDerivedCategoryHomologyIso
        (j : ℤ)).hom.app
          ((sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor.obj K) := by rfl

variable {K} in
theorem sectionCohomologyIso_natural {K' : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S))}
    (φ : K ⟶ K') (j : ℕ) :
    sectionCohomologyMap X S φ j ≫ (sectionCohomologyIso X S K' j).hom =
      (sectionCohomologyIso X S K j).hom ≫
        (DerivedCategory.homologyFunctor ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} S) (j : ℤ)).map
          ((sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor.map φ) :=
  NatTrans.ext (funext fun V =>
    (((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} S)).obj V).mapDerivedCategoryHomologyIso
      (j : ℤ)).hom.naturality
        ((sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor.map φ))

end Evaluation

section Sheafification

variable (K : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S)))

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The cohomology sheaf `Hʲ(K)` of a complex of étale
sheaves on the full formal étale site is the sheafification of `V ↦ Hʲ(RΓ(V, K))`. -/
@[expose] def sheafifiedCohomology (j : ℕ) :
    (presheafToSheaf (JEt X) (ModuleCat.{u + 1} S)).obj (sectionCohomology X S K j) ≅
      (DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).obj K :=
  (presheafToSheaf (JEt X) (ModuleCat.{u + 1} S)).mapIso (sectionCohomologyIso X S K j) ≪≫
    (reflectHomology (sheafificationAdjunction (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).app K

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The canonical map from the cohomology of derived
sections to the sections of the cohomology sheaf, on all formal étale charts.

Scope: this map is not an isomorphism in general. It becomes one after sheafification. -/
@[expose] def toCohomologySheaf (j : ℕ) : sectionCohomology X S K j ⟶
    (sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).obj
      ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).obj K) :=
  (sectionCohomologyIso X S K j).hom ≫ (underlyingHomology
    (sheafificationAdjunction (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).app K

/-- The canonical map is the sheafification unit followed by the comparison. -/
theorem toCohomologySheaf_eq (j : ℕ) : toCohomologySheaf X S K j =
    (sheafificationAdjunction (JEt X) (ModuleCat.{u + 1} S)).unit.app (sectionCohomology X S K j) ≫
      (sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).map (sheafifiedCohomology X S K j).hom := by
  have h := (sheafificationAdjunction (JEt X) (ModuleCat.{u + 1} S)).unit.naturality
    (sectionCohomologyIso X S K j).hom
  have e := (sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).map_comp
    ((presheafToSheaf (JEt X) (ModuleCat.{u + 1} S)).map (sectionCohomologyIso X S K j).hom)
    ((reflectHomologyHom
      (sheafificationAdjunction (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).app K)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e.symm)))

/-- The comparison of sheaves is the transpose of the canonical map. -/
theorem toCohomologySheaf_transpose (j : ℕ) :
    ((sheafificationAdjunction (JEt X) (ModuleCat.{u + 1} S)).homEquiv _ _).symm
      (toCohomologySheaf X S K j) = (sheafifiedCohomology X S K j).hom := by
  rw [Equiv.symm_apply_eq, Adjunction.homEquiv_unit]
  exact toCohomologySheaf_eq X S K j

variable {K} {K' : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S))} (φ : K ⟶ K')

/-- The canonical map is natural in the derived category. -/
theorem toCohomologySheaf_natural (j : ℕ) :
    sectionCohomologyMap X S φ j ≫ toCohomologySheaf X S K' j =
      toCohomologySheaf X S K j ≫
        (sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).map
          ((DerivedCategory.homologyFunctor
            (Sheaf (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).map φ) := by
  have h₁ := sectionCohomologyIso_natural X S φ j
  have h₂ := (underlyingHomology
    (sheafificationAdjunction (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).naturality φ
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- Naturality on every formal étale chart `V`: the map of cohomology sheaves induced by
`φ : K ⟶ K'` is, on classes of `Hʲ(RΓ(V, K))`, the map induced by `φ` on derived sections. -/
theorem toCohomologySheaf_natural_app (j : ℕ) (V : FormalEt X) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (j : ℤ)).map
        ((chartSections X S V).map φ) ≫ (toCohomologySheaf X S K' j).app (op V) =
      (toCohomologySheaf X S K j).app (op V) ≫
        ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).map
          φ).hom.app (op V) :=
  NatTrans.congr_app (toCohomologySheaf_natural X S φ j) (op V)

/-- The same formula on elements. -/
theorem toCohomologySheaf_natural_apply (j : ℕ) (V : FormalEt X)
    (c : (sectionCohomology X S K j).obj (op V)) :
    (toCohomologySheaf X S K' j).app (op V)
        ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (j : ℤ)).map
          ((chartSections X S V).map φ) c) =
      ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).map
        φ).hom.app (op V)
        ((toCohomologySheaf X S K j).app (op V) c) :=
  ConcreteCategory.congr_hom (toCohomologySheaf_natural_app X S φ j V) c

/-- The comparison of sheaves is natural in the derived category. -/
theorem sheafifiedCohomology_natural (j : ℕ) :
    (presheafToSheaf (JEt X) (ModuleCat.{u + 1} S)).map (sectionCohomologyMap X S φ j) ≫
        (sheafifiedCohomology X S K' j).hom =
      (sheafifiedCohomology X S K j).hom ≫
        (DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).map φ := by
  have h := toCohomologySheaf_natural X S φ j
  rw [← toCohomologySheaf_transpose, ← toCohomologySheaf_transpose,
    ← Adjunction.homEquiv_naturality_left_symm, h, Adjunction.homEquiv_naturality_right_symm]

variable (K) in
/-- The canonical map respects restriction along a map of formal étale charts. -/
theorem toCohomologySheaf_restrict (j : ℕ) {V W : FormalEt X} (r : V ⟶ W) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (j : ℤ)).map
        ((chartRestrict X S r).app K) ≫ (toCohomologySheaf X S K j).app (op V) =
      (toCohomologySheaf X S K j).app (op W) ≫
        ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).obj
          K).obj.map r.op :=
  (toCohomologySheaf X S K j).naturality r.op

/-- The comparison as an isomorphism of functors on the derived category. -/
@[expose] def sheafifiedCohomologyIso (j : ℕ) :
    sectionCohomologyFunctor X S j ⋙ presheafToSheaf (JEt X) (ModuleCat.{u + 1} S) ≅
      DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ) :=
  NatIso.ofComponents (fun K => sheafifiedCohomology X S K j)
    (fun φ => sheafifiedCohomology_natural X S φ j)

end Sheafification

section Universal

variable (K : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S))) (j : ℕ)

/-- Every map from `V ↦ Hʲ(RΓ(V, K))` to a sheaf factors uniquely through `Hʲ(K)`. -/
theorem toCohomologySheaf_factor (G : Sheaf (JEt X) (ModuleCat.{u + 1} S))
    (g : sectionCohomology X S K j ⟶ G.obj) :
    ∃! ψ : (DerivedCategory.homologyFunctor
        (Sheaf (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).obj K ⟶ G,
      toCohomologySheaf X S K j ≫ ψ.hom = g := by
  let a := sheafificationAdjunction (JEt X) (ModuleCat.{u + 1} S)
  have h (ψ : (DerivedCategory.homologyFunctor
      (Sheaf (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).obj K ⟶ G) :
      toCohomologySheaf X S K j ≫ ψ.hom =
        a.homEquiv _ _ ((sheafifiedCohomology X S K j).hom ≫ ψ) := by
    rw [a.homEquiv_naturality_right, ← toCohomologySheaf_transpose, Equiv.apply_symm_apply]
    rfl
  refine ⟨(sheafifiedCohomology X S K j).inv ≫ (a.homEquiv _ _).symm g, ?_, fun ψ hψ => ?_⟩
  · refine (h _).trans ?_
    rw [Iso.hom_inv_id_assoc]
    exact Equiv.apply_symm_apply _ _
  · rw [Iso.eq_inv_comp, Equiv.eq_symm_apply]
    exact (h ψ).symm.trans hψ

/-- Two maps out of the cohomology sheaf agree if they agree on classes of derived sections. -/
theorem toCohomologySheaf_ext {G : Sheaf (JEt X) (ModuleCat.{u + 1} S)}
    {ψ ψ' : (DerivedCategory.homologyFunctor
      (Sheaf (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).obj K ⟶ G}
    (h : toCohomologySheaf X S K j ≫ ψ.hom = toCohomologySheaf X S K j ≫ ψ'.hom) : ψ = ψ' :=
  (toCohomologySheaf_factor X S K j G _).unique h rfl

/-- The canonical map becomes an isomorphism after sheafification. -/
theorem toCohomologySheaf_W : (JEt X).W (toCohomologySheaf X S K j) := by
  rw [toCohomologySheaf_eq]
  exact (JEt X).W.comp_mem _ _ ((JEt X).W_adj_unit_app _ (sectionCohomology X S K j))
    (MorphismProperty.of_isIso _ _)

/-- A section of `Hʲ(K)` over `V` comes locally on `V` from classes of derived sections. -/
theorem toCohomologySheaf_locally_lifts (V : FormalEt X)
    (x : ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).obj
      K).obj.obj (op V)) :
    ∃ T ∈ JEt X V, ∀ ⦃W : FormalEt X⦄ (r : W ⟶ V), T r →
      ∃ c : (sectionCohomology X S K j).obj (op W),
      (toCohomologySheaf X S K j).app (op W) c =
        ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u + 1} S)) (j : ℤ)).obj
          K).obj.map r.op x := by
  have h := ((JEt X).W_iff_isLocallyBijective _).mp (toCohomologySheaf_W X S K j)
  exact ⟨_, h.2.imageSieve_mem x, fun W r hr => hr⟩

/-- A class of derived sections over `V` which vanishes in `Hʲ(K)(V)` vanishes locally on `V`. -/
theorem toCohomologySheaf_locally_zero (V : FormalEt X)
    (c : (sectionCohomology X S K j).obj (op V))
    (hc : (toCohomologySheaf X S K j).app (op V) c = 0) :
    ∃ T ∈ JEt X V, ∀ ⦃W : FormalEt X⦄ (r : W ⟶ V), T r →
      (sectionCohomology X S K j).map r.op c = 0 := by
  have h := ((JEt X).W_iff_isLocallyBijective _).mp (toCohomologySheaf_W X S K j)
  refine ⟨_, h.1.equalizerSieve_mem c 0 (hc.trans (map_zero _).symm), fun W r hr => ?_⟩
  exact hr.trans (map_zero _)

end Universal

section Connecting

/-- Derived sections on a chart commute with shifts. -/
instance chartSectionsShift (V : FormalEt X) : (chartSections X S V).CommShift ℤ :=
  inferInstanceAs (((sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor ⋙
    ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)).mapDerivedCategory).CommShift ℤ)

instance chartSectionsTriangulated (V : FormalEt X) : (chartSections X S V).IsTriangulated :=
  inferInstanceAs (((sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor ⋙
    ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} S)).obj
      (op V)).mapDerivedCategory).IsTriangulated)

instance chartRestrictShift {V W : FormalEt X} (r : V ⟶ W) :
    NatTrans.CommShift (chartRestrict X S r) ℤ :=
  inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft
    (sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor
    (NatTrans.mapDerivedCategory
      ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} S)).map r.op))) ℤ)

variable {K K' : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S))} {s : ℤ}
  (f : ShiftedHom K K' s) (j j' : ℕ)

/-- The map `Hʲ(RΓ(V, K)) ⟶ Hʲ⁺ˢ(RΓ(V, K'))` induced on all charts by a morphism `K ⟶ K'⟦s⟧`. -/
@[expose] def sectionShiftMap (h : s + j = j') :
    sectionCohomology X S K j ⟶ sectionCohomology X S K' j' where
  app V := (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap
    (ShiftedHom.map f (chartSections X S V.unop)) (j : ℤ) (j' : ℤ) h
  naturality V W r := by
    let H := DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) 0
    have e := ShiftedHom.map_naturality f (chartRestrict X S r.unop)
    rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at e
    exact (H.shiftMap_comp' _ _ _ _ h).symm.trans
      ((congrArg (fun t => H.shiftMap t (j : ℤ) j' h) e.symm).trans (H.shiftMap_comp _ _ _ _ h))

theorem sectionShiftMap_app (h : s + j = j') (V : FormalEt X) :
    (sectionShiftMap X S f j j' h).app (op V) =
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap
      (ShiftedHom.map f (chartSections X S V)) (j : ℤ) (j' : ℤ) h := by rfl

private theorem sectionShiftMap_iso (h : s + j = j') :
    sectionShiftMap X S f j j' h ≫ (sectionCohomologyIso X S K' j').hom =
      (sectionCohomologyIso X S K j).hom ≫
        (DerivedCategory.homologyFunctor ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} S) 0).shiftMap
          (ShiftedHom.map f (sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor)
            (j : ℤ) (j' : ℤ) h := by
  refine NatTrans.ext (funext fun V => ?_)
  let E := (evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} S)).obj V
  let R := (sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor
  have e : ShiftedHom.map f (chartSections X S V.unop) =
      ShiftedHom.map (ShiftedHom.map f R) E.mapDerivedCategory :=
    ShiftedHom.comp_map f R E.mapDerivedCategory
  refine (congrArg (fun t => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap t
    (j : ℤ) j' h ≫ (sectionCohomologyIso X S K' j').hom.app V) e).trans ?_
  exact exactHomology_shiftMap E (ShiftedHom.map f R) (j : ℤ) j' h

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The canonical map to cohomology sheaves
respects the maps induced by a morphism `K ⟶ K'⟦s⟧`. For `s = 1` these are the connecting maps. -/
theorem toCohomologySheaf_shiftMap (h : s + j = j') :
    sectionShiftMap X S f j j' h ≫ toCohomologySheaf X S K' j' =
      toCohomologySheaf X S K j ≫ (sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).map
        ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u + 1} S)) 0).shiftMap
          f (j : ℤ) (j' : ℤ) h) := by
  have h₁ := sectionShiftMap_iso X S f j j' h
  have h₂ := underlyingHomology_shiftMap (sheafificationAdjunction (JEt X) (ModuleCat.{u + 1} S))
    f (j : ℤ) (j' : ℤ) h
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

end Connecting

section Triangle

open Pretriangulated

variable (T : Triangle (DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S)))) (j : ℕ)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. On every formal étale chart `V`, the connecting
map of cohomology sheaves of a triangle is computed on classes by the connecting map of the triangle
of derived sections over `V`. -/
theorem toCohomologySheaf_connecting (V : FormalEt X) :
    DerivedCategory.HomologySequence.δ ((chartSections X S V).mapTriangle.obj T)
          (j : ℤ) ((j + 1 : ℕ) : ℤ) (by lia) ≫
        (toCohomologySheaf X S T.obj₁ (j + 1)).app (op V) =
      (toCohomologySheaf X S T.obj₃ j).app (op V) ≫
        (DerivedCategory.HomologySequence.δ T (j : ℤ) ((j + 1 : ℕ) : ℤ) (by lia)).hom.app (op V) :=
  NatTrans.congr_app (toCohomologySheaf_shiftMap X S T.mor₃ j (j + 1) (by lia)) (op V)

end Triangle

section Unit

variable (G : DerivedCategory ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} S)) (j : ℕ)

/-- For the sheafification of a complex of presheaves `G`, the canonical map restricted along the
derived unit is the sheafification map of the presheaf `Hʲ(G)`. -/
theorem toCohomologySheaf_unit :
    (DerivedCategory.homologyFunctor ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} S) (j : ℤ)).map
        ((derivedReflection (sheafificationAdjunction (JEt X) (ModuleCat.{u + 1} S))).unit.app G) ≫
      (sectionCohomologyIso X S _ j).inv ≫ toCohomologySheaf X S _ j =
    (sheafificationAdjunction (JEt X) (ModuleCat.{u + 1} S)).unit.app _ ≫
      (sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).map
        (((presheafToSheaf (JEt X) (ModuleCat.{u + 1} S)).mapDerivedCategoryHomologyIso
          (j : ℤ)).inv.app G) :=
  (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans (underlyingHomology_unit _ (j : ℤ) G)

end Unit

end Masullo.ADIV.PrimeComparison.HodgeTateChart
