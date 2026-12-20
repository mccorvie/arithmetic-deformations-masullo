module

public import Masullo.PartII.Chapter3.Comparisons.UncompletedSiteCompletion
import Masullo.PartII.Chapter3.Completed.SiteSectionsUncompleted_Imports

/-!
# Sections of the completed structure sheaf over an uncompleted base

Paper: Complete Lemma II.3.3.3.1, p. 179, clauses c1, c2 and c5, with the definitions
(II.3.3.2.3) and (II.3.3.3.1).

The base is a normalized global prism with divisors of all orders (`AllOrders.Prism`,
`AllOrders.Normalized`), not assumed `I`-complete, and `X` is smooth over `A₀ = A / I`.

* `principalCompletion`: derived completion `LΛ_{(x)} M = R lim_s cone(x ^ s : M → M)`.
* `completedStructure`, `completedCohomology`: `𝒪_P = LΛ_I 𝒪_fac` on `𝒫_fac(X/A)` and
  `C_A(X) = RΓ(𝒫_fac(X/A), 𝒪_P)`, as printed.
* `reducedLevelFunctor`, `completedChartLevels`, `completedCechDiagram`: the rings
  `B^{m,r}_{U,V,a} = B^a_{U,V,r} / I ^ m`, the limits
  `ℰ^a_{U,V} = lim_{m,r} B^{m,r}_{U,V,a}` and the complexes `Tot(ℰ^•_{U,V})`.
* `derivedSections_concentrated` (c1), `derivedSections_eq_adicSections` (c2) and
  `completedCohomology_iso_derivedLimit` (c5).
* `structure_iso_completedSheaf`, `completedCohomology_iso_completedSiteCohomology`: the link with
  the ordinary limit `completedSheaf` and its cohomology `completedSiteCohomology`.
* `completion_witness`: the affine line over `ℤ[q]` with `I = (q - 1)`.
-/

public section
noncomputable section

namespace Masullo.ADIV.SiteSectionsUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.ADIV.UncompletedSiteCompletion

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u v w

section Principal

variable {R : Type u} [CommRing R] {C : Type w} [Category.{v} C] [Abelian C] [Linear R C]

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The tower `⋯ →(x) M →(x) M →(x) M` of an
object `M` of a linear category. -/
@[expose] def powerTower (x : R) (M : C) : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun _ => M) (fun _ => x • 𝟙 M)

/-- The transition maps of `powerTower` are multiplication by `x`. -/
theorem powerTower_map_succ (x : R) (M : C) (s : ℕ) :
    (powerTower x M).map (homOfLE (s.le_add_right 1)).op = x • 𝟙 M :=
  Functor.ofOpSequence_map_homOfLE_succ _ s

/-- `x` followed by `x ^ s` is `x ^ (s + 1)`, as endomorphisms of `M`. -/
theorem smul_id_comp_pow (x : R) (M : C) (s : ℕ) :
    (x • 𝟙 M) ≫ (x ^ s • 𝟙 M) = (x ^ (s + 1) • 𝟙 M) ≫ 𝟙 M := by
  rw [Category.comp_id, Linear.smul_comp, Category.id_comp, smul_smul, pow_succ']

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The map from the tower `powerTower x M` to the
constant tower on `M`, equal to `x ^ s` at the level `s`. -/
@[expose] def powerTowerMap (x : R) (M : C) : powerTower x M ⟶ (Functor.const ℕᵒᵖ).obj M :=
  NatTrans.ofOpSequence (F := powerTower x M) (G := (Functor.const ℕᵒᵖ).obj M)
    (fun s => x ^ s • 𝟙 M) (fun s =>
      (congrArg (· ≫ (x ^ s • 𝟙 M)) (powerTower_map_succ x M s)).trans (smul_id_comp_pow x M s))

/-- At the level `s` the map `powerTowerMap` is multiplication by `x ^ s`. -/
theorem powerTowerMap_app (x : R) (M : C) (s : ℕ) :
    (powerTowerMap x M).app (op s) = x ^ s • 𝟙 M := by rfl

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The map `powerTowerMap` as a map of complexes
of towers in degree zero. -/
@[expose] def koszulMap (x : R) (M : C) :
    (CochainComplex.singleFunctor (ℕᵒᵖ ⥤ C) 0).obj (powerTower x M) ⟶
      (CochainComplex.singleFunctor (ℕᵒᵖ ⥤ C) 0).obj ((Functor.const ℕᵒᵖ).obj M) :=
  (CochainComplex.singleFunctor (ℕᵒᵖ ⥤ C) 0).map (powerTowerMap x M)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The tower of cones of `x ^ s : M → M`, i.e.
the tower `s ↦ M ⊗ᴸ (R →(x ^ s) R)` with the second copy of `R` in degree `0`. -/
@[expose] def koszulComplex (x : R) (M : C) : CochainComplex (ℕᵒᵖ ⥤ C) ℤ :=
  CochainComplex.mappingCone (koszulMap x M)

/-- The tower of cones vanishes below degree `-1`. -/
instance instIsStrictlyGEKoszul (x : R) (M : C) : (koszulComplex x M).IsStrictlyGE (-1) :=
  CochainComplex.isStrictlyGE_mappingCone (koszulMap x M) 0 0 (-1)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The tower of cones of `x ^ s : M → M` as a
bounded below complex of towers. -/
@[expose] def koszulTower (x : R) (M : C) : CochainComplex.Plus (ℕᵒᵖ ⥤ C) :=
  ⟨koszulComplex x M, -1, inferInstance⟩

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The inclusion of the constant tower `M[0]`
into the tower of cones of `x ^ s`. -/
@[expose] def koszulInclusion (x : R) (M : C) :
    inDegreeZero ((Functor.const ℕᵒᵖ).obj M) ⟶ koszulTower x M :=
  ObjectProperty.homMk (CochainComplex.mappingCone.inr (koszulMap x M))

variable [HasLimitsOfShape ℕᵒᵖ C]

/-- Limits of towers are additive. -/
instance instLimAdditiveTower : (lim : (ℕᵒᵖ ⥤ C) ⥤ C).Additive where
  map_add {F H s t} := by
    refine limit.hom_ext fun j => ?_
    simp only [lim_map, limMap_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]

/-- The identification `F(M)[0] → F(M[0])` for an additive functor `F`. -/
@[expose] def mapDegreeZero {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] (M : C) :
    inDegreeZero (F.obj M) ⟶ F.mapCochainComplexPlus.obj (inDegreeZero M) :=
  ObjectProperty.homMk
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app M)

variable [EnoughInjectives (ℕᵒᵖ ⥤ C)]

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The derived completion
`LΛ_{(x)} M = R lim_s (M ⊗ᴸ (R →(x ^ s) R))` along a principal ideal `(x)` of an object `M` of an
`R`-linear abelian category (Stacks, Tag 091Z, for one generator): the right derived functor of the
limit of towers, applied to the tower of cones of `x ^ s : M → M`. No regularity of `x` is used, so
for `x = 0` it is `M` itself: the transition maps vanish on the copies of `M` in degree `-1`. -/
@[expose] def principalCompletion (x : R) (M : C) : DerivedCategory.Plus C :=
  (lim : (ℕᵒᵖ ⥤ C) ⥤ C).rightDerivedFunctorPlus.obj
    (DerivedCategory.Plus.Q.obj (koszulTower x M))

/-- The diagonal map of `M` into the limit of the constant tower on `M`, in degree zero. -/
@[expose] def constantUnit (M : C) :
    inDegreeZero M ⟶ inDegreeZero ((lim : (ℕᵒᵖ ⥤ C) ⥤ C).obj ((Functor.const ℕᵒᵖ).obj M)) :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map
    (limit.lift ((Functor.const ℕᵒᵖ).obj M) (Cone.mk M (𝟙 _))))

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The canonical map `M[0] → LΛ_{(x)} M`: the
diagonal `M → lim_s M`, followed by `lim → R lim` and by the inclusion of `M[0]` into the cones. -/
@[expose] def principalCompletionUnit (x : R) (M : C) :
    DerivedCategory.Plus.Q.obj (inDegreeZero M) ⟶ principalCompletion x M :=
  DerivedCategory.Plus.Q.map (constantUnit M ≫
      mapDegreeZero (lim : (ℕᵒᵖ ⥤ C) ⥤ C) ((Functor.const ℕᵒᵖ).obj M)) ≫
    (lim : (ℕᵒᵖ ⥤ C) ⥤ C).rightDerivedFunctorPlusUnit.app _ ≫
    (lim : (ℕᵒᵖ ⥤ C) ⥤ C).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (koszulInclusion x M))

end Principal

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}

/-- The ordinary completion `lim_m M / I ^ m M` of an `A`-module, as an `A`-module. -/
@[expose] def adicModule (I : Ideal A) (M : ModuleCat.{u} A) : ModuleCat.{u} A :=
  ModuleCat.of A (AdicCompletion I M)

/-- The canonical map `M → lim_m M / I ^ m M`. -/
@[expose] def toAdicModule (I : Ideal A) (M : ModuleCat.{u} A) : M ⟶ adicModule I M :=
  ModuleCat.ofHom (AdicCompletion.of I M)

/-- Functoriality bookkeeping for a composite ending in a map out of `F.obj W`. -/
private theorem sw326_14_map_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y Z W : C} {T : D} {c : X ⟶ Y} {e : Y ⟶ Z} {d : X ⟶ Z} (h : c ≫ e = d)
    (r : Z ⟶ W) (l : F.obj W ⟶ T) :
    F.map c ≫ F.map (e ≫ r) ≫ l = F.map d ≫ F.map r ≫ l := by
  rw [← h, F.map_comp, F.map_comp, Category.assoc, Category.assoc]

section DerivedTowers
open Pretriangulated
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private def singleMap {X Y : C} (f : X ⟶ Y) : inDegreeZero X ⟶ inDegreeZero Y :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map f)

private def degreeZero (C : Type*) [Category* C] [Abelian C] : C ⥤ DerivedCategory.Plus C :=
  DerivedCategory.Plus.singleFunctor C 0

private theorem single_cancel {X Y : C} (u : X ⟶ Y)
    (h : Function.Injective (fun a : Y ⟶ Y => u ≫ a))
    {Z : DerivedCategory.Plus C} (e : DerivedCategory.Plus.Q.obj (inDegreeZero Y) ≅ Z)
    {g g' : DerivedCategory.Plus.Q.obj (inDegreeZero Y) ⟶ Z}
    (he : DerivedCategory.Plus.Q.map (singleMap u) ≫ g =
      DerivedCategory.Plus.Q.map (singleMap u) ≫ g') : g = g' := by
  let F := DerivedCategory.singleFunctor C 0
  apply (cancel_mono e.inv).mp
  apply DerivedCategory.Plus.ι.map_injective
  obtain ⟨a, ha⟩ := F.map_surjective (X := Y) (Y := Y) (DerivedCategory.Plus.ι.map (g ≫ e.inv))
  obtain ⟨b, hb⟩ := F.map_surjective (X := Y) (Y := Y) (DerivedCategory.Plus.ι.map (g' ≫ e.inv))
  have hab : a = b := by
    apply h
    apply F.map_injective
    dsimp only
    rw [F.map_comp, F.map_comp, ha, hb]
    have h' := congrArg (fun z => z ≫ e.inv) he
    simp only [Category.assoc] at h'
    exact congrArg DerivedCategory.Plus.ι.map h'
  exact ha.symm.trans ((congrArg F.map hab).trans hb)

private theorem liftDist {X Y Z : DerivedCategory.Plus C} (a : X ⟶ Y) (b : Y ⟶ Z)
    {d : Z.obj ⟶ X.obj⟦(1 : ℤ)⟧} (hd : Triangle.mk a.hom b.hom d ∈ distTriang _) :
    ∃ δ, Triangle.mk a b δ ∈ distTriang _ := by
  let I := DerivedCategory.Plus.ι (C := C)
  let δ := I.preimage (d ≫ (I.commShiftIso 1).inv.app X)
  refine ⟨δ, ?_⟩
  change Triangle.mk a.hom b.hom (I.map δ ≫ (I.commShiftIso 1).hom.app X) ∈ distTriang _
  rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  exact hd

private theorem singleDist {S : ShortComplex C} (h : S.ShortExact) :
    ∃ δ, Triangle.mk ((degreeZero C).map S.f) ((degreeZero C).map S.g) δ ∈ distTriang _ :=
  liftDist _ _ (d := h.singleδ) h.singleTriangle_distinguished

private theorem degreeZeroUnit (F : C ⥤ D) [F.Additive] [EnoughInjectives C]
    (X : C) (h : F.rightAcyclic X) :
    IsIso (DerivedCategory.Plus.Q.map (mapDegreeZero F X) ≫
      F.rightDerivedFunctorPlusUnit.app (inDegreeZero X)) := by
  have : IsIso (mapDegreeZero F X) := by
    have : IsIso ((CochainComplex.Plus.ι D).map (mapDegreeZero F X)) :=
      inferInstanceAs (IsIso ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app X))
    exact isIso_of_fully_faithful (CochainComplex.Plus.ι D) _
  have : IsIso (F.rightDerivedFunctorPlusUnit.app (inDegreeZero X)) := by
    apply Masullo.GlobalCris.ADIVComparison.derivedUnit_of_acyclic
    intro n
    by_cases hn : n = 0
    · subst n
      exact h
    · have : Injective ((inDegreeZero X).obj.X n) :=
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X n hn).injective
      exact F.rightAcyclic_of_injective _
  infer_instance

private theorem unit_natural (F : C ⥤ D) [F.Additive] [EnoughInjectives C]
    {X Y : C} (a : X ⟶ Y) :
    DerivedCategory.Plus.Q.map (singleMap (F.map a)) ≫
      DerivedCategory.Plus.Q.map (mapDegreeZero F Y) ≫ F.rightDerivedFunctorPlusUnit.app _ =
    (DerivedCategory.Plus.Q.map (mapDegreeZero F X) ≫ F.rightDerivedFunctorPlusUnit.app _) ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (singleMap a)) := by
  have eq : singleMap (F.map a) ≫ mapDegreeZero F Y =
      mapDegreeZero F X ≫ F.mapCochainComplexPlus.map (singleMap a) := by
    apply (CochainComplex.Plus.ι D).map_injective
    exact (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.naturality a
  rw [← Category.assoc, ← Functor.map_comp, eq, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (DerivedCategory.Plus.Q.map (mapDegreeZero F X) ≫ ·)
    (F.rightDerivedFunctorPlusUnit.naturality (singleMap a))
end DerivedTowers

/- The octahedron for the factorization through the image compares the actual Koszul
cone to the cokernel. Keep the inclusion in the comparison to recover the unit. -/
section ConeComparison
open Pretriangulated
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private theorem factorExact {A B E : C} (m : A ⟶ B) (q : B ⟶ E)
    (hz : m ≫ q = 0) (hc : IsColimit (CokernelCofork.ofπ q hz)) :
    (∃ z, (ShortComplex.mk (kernel.ι m) (kernel.lift q m hz) z).ShortExact) ∧
    (ShortComplex.kernelSequence q).ShortExact := by
  let e := kernel.lift q m hz
  have he : Epi e := ((ShortComplex.mk m q hz).exact_of_g_is_cokernel hc).epi_kernelLift
  have hq : Epi q := epi_of_isColimit_cofork hc
  have hk : kernel.ι m ≫ e = 0 := by
    rw [← cancel_mono (kernel.ι q), Category.assoc, kernel.lift_ι, kernel.condition, zero_comp]
  let S := ShortComplex.mk (kernel.ι m) e hk
  let φ : S ⟶ ShortComplex.kernelSequence m :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι q)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp m).trans (kernel.lift_ι q m hz).symm)
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 (kernel m)))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 A))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι q))
  have hs : S.ShortExact := ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr (ShortComplex.kernelSequence_exact m))
    (inferInstanceAs (Mono (kernel.ι m))) he
  have ht : (ShortComplex.kernelSequence q).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact q) (inferInstanceAs (Mono (kernel.ι q))) hq
  exact ⟨⟨hk, hs⟩, ht⟩

private theorem coneCoker {A B E : C} (m : A ⟶ B) (q : B ⟶ E)
    (hz : m ≫ q = 0) (hc : IsColimit (CokernelCofork.ofπ q hz))
    (F : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D) [F.CommShift ℤ] [F.IsTriangulated]
    (hk : IsZero (F.obj ((degreeZero C).obj (kernel m))))
    {K : DerivedCategory.Plus C} (i : (degreeZero C).obj B ⟶ K)
    (hd : ∃ δ, Triangle.mk ((degreeZero C).map m) i δ ∈ distTriang _) :
    ∃ a : F.obj K ≅ F.obj ((degreeZero C).obj E), F.map i ≫ a.hom = F.map ((degreeZero C).map q) := by
  obtain ⟨⟨_,hs⟩,ht⟩ := factorExact m q hz hc
  obtain ⟨_,ds⟩ := singleDist hs
  obtain ⟨_,dt⟩ := singleDist ht
  obtain ⟨_,hd⟩ := hd
  let I := degreeZero C
  have hfac : I.map (kernel.lift q m hz) ≫ I.map (kernel.ι q) = I.map m :=
    (I.map_comp _ _).symm.trans (congrArg I.map (kernel.lift_ι _ _ _))
  let o := Triangulated.someOctahedron hfac (rot_of_distTriang _ ds) dt hd
  have hz' : IsZero (F.obj ((I.obj (kernel m))⟦(1 : ℤ)⟧)) :=
    ((shiftFunctor _ (1 : ℤ)).map_isZero hk).of_iso ((F.commShiftIso 1).app _)
  have hi : IsIso (F.map o.m₃) :=
    (Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished _ o.mem)).mp hz'
  exact ⟨@asIso _ _ _ _ _ hi, (F.map_comp _ _).symm.trans (congrArg F.map o.comm₃)⟩

variable {R : Type u} [CommRing R] [Linear R C] [HasLimitsOfShape ℕᵒᵖ C]
  [EnoughInjectives (ℕᵒᵖ ⥤ C)]

private theorem principalIso (x : R) (M : C) {T : ℕᵒᵖ ⥤ C}
    (q : (Functor.const ℕᵒᵖ).obj M ⟶ T) (hz : powerTowerMap x M ≫ q = 0)
    (hc : IsColimit (CokernelCofork.ofπ q hz))
    (hk : lim.rightAcyclic (kernel (powerTowerMap x M)))
    (hk0 : IsZero (limit (kernel (powerTowerMap x M)))) (hq : lim.rightAcyclic T) :
    ∃ e : principalCompletion x M ≅ DerivedCategory.Plus.Q.obj (inDegreeZero (limit T)),
      principalCompletionUnit x M ≫ e.hom = DerivedCategory.Plus.Q.map
        (singleMap (limit.lift T (Cone.mk M q))) := by
  let F := lim (C := C) (J := ℕᵒᵖ)
  let L := F.rightDerivedFunctorPlus
  let I := degreeZero (ℕᵒᵖ ⥤ C)
  let K := kernel (powerTowerMap x M)
  have hK : IsZero (L.obj (I.obj K)) := by
    have h := degreeZeroUnit F K hk
    exact ((DerivedCategory.Plus.singleFunctor C 0).map_isZero hk0).of_iso (@asIso _ _ _ _ _ h).symm
  obtain ⟨a,ha⟩ := coneCoker _ q hz hc L hK (DerivedCategory.Plus.Q.map (koszulInclusion x M))
    (liftDist _ _ (d := (DerivedCategory.Q.mapTriangle.obj
      (CochainComplex.mappingCone.triangle (koszulMap x M))).mor₃)
      (DerivedCategory.mappingCone_triangle_distinguished (koszulMap x M)))
  have ht := degreeZeroUnit F T hq
  let b := @asIso _ _ _ _ _ ht
  refine ⟨a ≪≫ b.symm, ?_⟩
  let d := limit.lift ((Functor.const ℕᵒᵖ).obj M) (Cone.mk M (𝟙 _))
  have h : limit.lift T (Cone.mk M q) = d ≫ F.map q := by
    apply limit.hom_ext
    intro n
    simp only [d, F, lim_map, Category.assoc, limMap_π, limit.lift_π, limit.lift_π_assoc,
      NatTrans.id_app]
    exact (Category.id_comp _).symm
  have hd : DerivedCategory.Plus.Q.map (singleMap (limit.lift T (Cone.mk M q))) =
      DerivedCategory.Plus.Q.map (constantUnit M) ≫ DerivedCategory.Plus.Q.map (singleMap (F.map q)) := by
    rw [h]
    exact (degreeZero C).map_comp d (F.map q)
  let t := DerivedCategory.Plus.Q.map (mapDegreeZero F ((Functor.const ℕᵒᵖ).obj M))
  let u := F.rightDerivedFunctorPlusUnit.app (inDegreeZero ((Functor.const ℕᵒᵖ).obj M))
  let v := L.map (DerivedCategory.Plus.Q.map (koszulInclusion x M))
  suffices (DerivedCategory.Plus.Q.map (constantUnit M ≫
      mapDegreeZero F ((Functor.const ℕᵒᵖ).obj M)) ≫ u ≫ v) ≫ a.hom =
      DerivedCategory.Plus.Q.map (singleMap (limit.lift T (Cone.mk M q))) ≫ b.hom from
    (Category.assoc _ a.hom b.inv).symm.trans ((congrArg (· ≫ b.inv) this).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) b.hom_inv_id).trans (Category.comp_id _))))
  have hn : DerivedCategory.Plus.Q.map (singleMap (F.map q)) ≫ b.hom =
      (t ≫ u) ≫ L.map (I.map q) := unit_natural F q
  rw [hd, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  erw [ha, hn]
  exact congrArg (DerivedCategory.Plus.Q.map (constantUnit M) ≫ ·)
    (Category.assoc t u (L.map (I.map q))).symm
end ConeComparison

section Resolution
variable {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
variable {R : Type u} [CommRing R]

private theorem acyclicOfForget (E : C ⥤ ModuleCat.{u} R) [E.Additive] [PreservesFiniteLimits E]
    {M : C} (h : (E ⋙ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).rightAcyclic M) : E.rightAcyclic M := by
  apply (CategoryTheory.rightAcyclic_iff_isZero_rightDerived E M).mpr
  intro k hk
  let P := InjectiveResolution.of M
  let K := (E.mapHomologicalComplex (.up ℕ)).obj P.cocomplex
  have hz := (P.isoRightDerivedObj (E ⋙ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})) k).isZero_iff.mp
    ((CategoryTheory.rightAcyclic_iff_isZero_rightDerived _ _).mp h k hk)
  have h' : IsZero ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj (K.homology k)) :=
    hz.of_iso (ShortComplex.mapHomologyIso (K.sc k) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).symm
  refine (P.isoRightDerivedObj E k).isZero_iff.mpr ?_
  rw [IsZero.iff_id_eq_zero]
  apply (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map_injective
  exact h'.eq_of_src _ _

private theorem quotientExact {M N P : C} (a : M ⟶ N) (q : N ⟶ P) (hz : a ≫ q = 0)
    (hc : IsColimit (CokernelCofork.ofπ q hz))
    (V : C ⥤ ModuleCat.{u} R) [V.Additive] [PreservesFiniteLimits V]
    (hm : (V ⋙ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).rightAcyclic M)
    (hn : (V ⋙ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).rightAcyclic N)
    (hk : (V ⋙ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).rightAcyclic (kernel a)) :
    (V ⋙ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).rightAcyclic P ∧ Function.Surjective (V.map q) ∧
    (∀ x : V.obj N, V.map q x = 0 → ∃ y : V.obj M, V.map a y = x) := by
  let E := V ⋙ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  obtain ⟨⟨z,hs⟩,ht⟩ := factorExact a q hz hc
  have h := (E.rightAcyclic_and_shortExact_map_of_shortExact _ hs).2.1 hk hm
  have g := (E.rightAcyclic_and_shortExact_map_of_shortExact _ ht).2.1 h.1 hn
  refine ⟨g.1, (AddCommGrpCat.epi_iff_surjective _).mp g.2.epi_g, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp g.2.exact x hx
  obtain ⟨w, hw⟩ := (AddCommGrpCat.epi_iff_surjective _).mp h.2.epi_g y
  refine ⟨w, ?_⟩
  have he : E.map (kernel.lift q a hz) ≫ E.map (kernel.ι q) = E.map a :=
    (E.map_comp _ _).symm.trans (congrArg E.map (kernel.lift_ι _ _ _))
  exact (ConcreteCategory.congr_hom he w).symm.trans ((congrArg (E.map (kernel.ι q)) hw).trans hy)

end Resolution

section
/- Adapt the private tower resolution argument of UncompletedSiteCompletion over the
original base. Retain acyclicity of the limit on each chart as well as lim-acyclicity. -/
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
section

/- For a tower of abelian groups, its limit is the kernel of 1 minus the shift
on the product. If this difference is epi degreewise, the short exact sequence
of complexes lets us compare limits by comparing the two product complexes. -/
private def ssu_towerTerms : (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ Discrete ℕ ⥤ AddCommGrpCat.{u} where
  obj F := Discrete.functor fun n ↦ F.obj (op n)
  map f := Discrete.natTrans fun n ↦ f.app (op n.as)

private instance ssu_towerTermsAdditive : ssu_towerTerms.{u}.Additive where
  map_add := rfl

private def ssu_towerProduct : (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u} :=
  ssu_towerTerms ⋙ lim

private instance ssu_towerProductAdditive : ssu_towerProduct.{u}.Additive where
  map_add := by
    intro F G f g
    apply limit.hom_ext
    intro n
    dsimp only [ssu_towerProduct, Functor.comp_map]
    refine Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ _).symm
    simp only [lim_map, limMap_π, Preadditive.comp_add, Functor.map_add, NatTrans.app_add]

private def ssu_towerLimitToProduct :
    (lim (J := ℕᵒᵖ) (C := AddCommGrpCat.{u})) ⟶ ssu_towerProduct.{u} where
  app F := Pi.lift fun n : ℕ ↦ limit.π F (op n)
  naturality F G f := Pi.hom_ext _ _ fun n ↦ by
    change (lim.map f ≫ Pi.lift (fun i : ℕ ↦ limit.π G (op i))) ≫ Pi.π _ n =
      (Pi.lift (fun i : ℕ ↦ limit.π F (op i)) ≫ Limits.Pi.map (fun i : ℕ ↦ f.app (op i))) ≫ Pi.π _ n
    simp only [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Pi.map_π, lim_map, limMap_π]

private def ssu_towerProductDifference : ssu_towerProduct.{u} ⟶ ssu_towerProduct where
  app F := F.towerDifference
  naturality _ _ f := (Functor.towerDifference_naturality f).symm

private def ssu_towerExactSequence (K : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
    ShortComplex (CochainComplex AddCommGrpCat.{u} ℕ) :=
  ShortComplex.mk ((ssu_towerLimitToProduct.{u}.mapHomologicalComplex upN).app K)
    ((ssu_towerProductDifference.mapHomologicalComplex upN).app K) (by
      apply HomologicalComplex.hom_ext
      intro j
      exact (K.X j).lift_π_app_towerDifference (limit.cone _))

private theorem ssu_towerExactSequence_shortExact (K : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (h : ∀ j, Epi (K.X j).towerDifference) : (ssu_towerExactSequence K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  have hk := Functor.isLimitKernelForkOfIsLimit (limit.isLimit (K.X j))
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hk)
    (mono_of_isLimit_fork hk) (h j)

private theorem ssu_towerProduct_quasiIso {K L : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) [QuasiIso f] : QuasiIso ((ssu_towerProduct.mapHomologicalComplex upN).map f) := by
  let T := ssu_towerTerms.{u}
  have hT : QuasiIso ((T.mapHomologicalComplex upN).map f) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).2
    intro n
    exact HomologicalComplex.quasiIso_map_of_preservesHomology f ((evaluation _ _).obj (op n.as))
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    ((T.mapHomologicalComplex upN).map f) lim

private theorem ssu_towerLimit_quasiIso {K L : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) [QuasiIso f] (hK : ∀ j, Epi (K.X j).towerDifference)
    (hL : ∀ j, Epi (L.X j).towerDifference) :
    QuasiIso ((lim.mapHomologicalComplex upN).map f) := by
  let φ : ssu_towerExactSequence K ⟶ ssu_towerExactSequence L :=
    { τ₁ := (lim.mapHomologicalComplex upN).map f
      τ₂ := (ssu_towerProduct.mapHomologicalComplex upN).map f
      τ₃ := (ssu_towerProduct.mapHomologicalComplex upN).map f
      comm₁₂ := (ssu_towerLimitToProduct.{u}.mapHomologicalComplex upN).naturality f
      comm₂₃ := (ssu_towerProductDifference.mapHomologicalComplex upN).naturality f }
  let O := HomologicalComplex.opFunctor AddCommGrpCat.{u} upN
  have hp := ssu_towerProduct_quasiIso f
  apply (HomologicalComplex.quasiIso_opFunctor_map_iff _).1
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ (O.mapShortComplex.map (ShortComplex.opMap φ))
    ((ssu_towerExactSequence_shortExact L hL).op.map_of_exact O)
    ((ssu_towerExactSequence_shortExact K hK).op.map_of_exact O)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)

end

section

private theorem ssu_towerDifference_epi {T : ℕᵒᵖ ⥤ AddCommGrpCat.{u}}
    (h : Function.Surjective (fun x : ∀ n : ℕ, T.obj (op n) ↦
      fun n ↦ x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1)))) :
    Epi T.towerDifference := by
  let M := fun n : ℕ ↦ T.obj (op n)
  let e := Concrete.productEquiv M
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro y
  obtain ⟨x, hx⟩ := h (e y)
  refine ⟨e.symm x, e.injective ?_⟩
  funext n
  rw [Concrete.productEquiv_apply_apply, ← congrFun hx n]
  have hd := ConcreteCategory.congr_hom (T.towerDifference_π n) (e.symm x)
  change Pi.π M n (T.towerDifference (e.symm x)) =
    x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1))
  change Pi.π M n (T.towerDifference (e.symm x)) =
    Pi.π M n (e.symm x) - T.map (homOfLE (Nat.le_succ n)).op
      (Pi.π M (n+1) (e.symm x)) at hd
  have hπ (i : ℕ) : Pi.π M i (e.symm x) = x i := Concrete.productEquiv_symm_apply_π M x i
  rw [hπ n, hπ (n+1)] at hd
  exact hd

-- The left adjoints to evaluation turn a transition into a monomorphism.
-- Extension into an injective diagram supplies a section of the transition.
private theorem ssu_towerInjectiveTransition {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] (I : ℕᵒᵖ ⥤ A) [Injective I] (n : ℕ) :
    IsSplitEpi (I.map (homOfLE (Nat.le_succ n)).op) := by
  let f : op (n+1) ⟶ op n := (homOfLE (Nat.le_succ n)).op
  let M := I.obj (op n)
  let E := fun a : ℕᵒᵖ ↦ (evaluationLeftAdjoint A a).obj M
  let i : E (op n) ⟶ E (op (n+1)) :=
    { app a := Sigma.map' (fun g : op n ⟶ a ↦ f ≫ g) (fun _ ↦ 𝟙 M)
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint, Category.assoc] }
  have (a : ℕᵒᵖ) : Mono (i.app a) :=
    MonoCoprod.mono_map'_of_injective (fun _ ↦ M) (fun g : op n ⟶ a ↦ f ≫ g)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have : Mono i := NatTrans.mono_of_mono_app _
  let j : E (op n) ⟶ I :=
    { app a := Sigma.desc fun g ↦ I.map g
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint] }
  let r := Injective.factorThru j i
  let t := Sigma.ι (fun _ : op (n+1) ⟶ op (n+1) ↦ M) (𝟙 _)
  refine ⟨⟨t ≫ r.app _, (Category.assoc _ _ _).trans
    ((t ≫= (r.naturality f).symm).trans ?_)⟩⟩
  let rn : (∐ fun _ : op (n+1) ⟶ op n ↦ M) ⟶ M := r.app (op n)
  have h := Sigma.ι (fun _ : op n ⟶ op n ↦ M) (𝟙 _) ≫=
    congr_app (Injective.comp_factorThru j i) (op n)
  change Sigma.ι _ (𝟙 (op n)) ≫ Sigma.map' (fun g : op n ⟶ op n ↦ f ≫ g) (fun _ ↦ 𝟙 M) ≫ rn =
    Sigma.ι _ (𝟙 (op n)) ≫ Sigma.desc (fun g : op n ⟶ op n ↦ I.map g) at h
  simp only [Sigma.ι_comp_map'_assoc, Category.comp_id, Category.id_comp, Sigma.ι_comp_desc] at h
  change Sigma.ι _ (𝟙 (op (n+1))) ≫ Sigma.desc (fun g : op (n+1) ⟶ op (n+1) ↦
    Sigma.ι _ (g ≫ f)) ≫ rn = _
  rw [Sigma.ι_comp_desc_assoc, Category.id_comp]
  exact h.trans (I.map_id _)

private theorem ssu_evaluationTower_preservesInjectives {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] [AB4OfSize.{0} A] (n : ℕᵒᵖ) :
    ((evaluation ℕᵒᵖ A).obj n).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint A n).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (j : ℕᵒᵖ) : Mono (((evaluationLeftAdjoint A n).map f).app j) := by
      let D := Discrete (n ⟶ j)
      let g := (Functor.const D).map f
      have : Mono g := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := A)).map g))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight A n)

private def ssu_evaluationTowerResolution {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] [AB4OfSize.{0} A]
    {T : ℕᵒᵖ ⥤ A} (I : InjectiveResolution T) (n : ℕᵒᵖ) :
    InjectiveResolution (T.obj n) := by
  let E := (evaluation ℕᵒᵖ A).obj n
  have := ssu_evaluationTower_preservesInjectives (A := A) n
  refine
    { cocomplex := (E.mapHomologicalComplex upN).obj I.cocomplex
      ι := ((HomologicalComplex.singleMapHomologicalComplex E upN 0).app T).inv ≫
        (E.mapHomologicalComplex upN).map I.ι
      injective := fun j ↦ E.injective_obj_of_injective (I.injective j)
      quasiIso := ?_ }
  have : QuasiIso ((E.mapHomologicalComplex upN).map I.ι) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology I.ι E
  infer_instance

private theorem ssu_mapResolution_quasiIsoAt_zero {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] {X : A} (I : InjectiveResolution X)
    (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T] :
    QuasiIsoAt ((T.mapHomologicalComplex upN).map I.ι) 0 := by
  rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
  · exact (ShortComplex.exact_and_mono_f_iff_f_is_kernel _).mpr
      ⟨KernelFork.mapIsLimit _ I.isLimitKernelFork T⟩
  · exact T.map_zero _ _
  · exact T.map_zero _ _
  · change T.map (I.cocomplex.d 0 0) = 0
    rw [HomologicalComplex.shape _ _ _ (by simp), T.map_zero]

end

section

private theorem ssu_mapResolution_quasiIso {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] {X : A} (I : InjectiveResolution X)
    (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T]
    (h : ∀ j, 0 < j → IsZero (((T.mapHomologicalComplex upN).obj I.cocomplex).homology j)) :
    QuasiIso ((T.mapHomologicalComplex upN).map I.ι) := by
  constructor
  intro j
  rcases j with _ | j
  · exact ssu_mapResolution_quasiIsoAt_zero I T
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    have hz := T.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 X (j+1) (Nat.succ_ne_zero _))
    have hs := ShortComplex.isZero_homology_of_isZero_X₂
      (((T.mapHomologicalComplex upN).obj ((CochainComplex.single₀ _).obj X)).sc (j+1)) hz
    exact isIso_of_source_target_iso_zero _ hs.isoZero (h (j+1) (Nat.succ_pos _)).isoZero

-- Evaluate an injective tower resolution one level at a time. Acyclicity
-- at each level gives a quasi-isomorphism after applying T. Split transitions
-- in the resolution make the product difference epi in every degree.
private theorem ssu_sectionsOfTowerResolution {A : Type*} [Category* A] [Abelian A]
    [HasLimitsOfShape ℕᵒᵖ A]
    [HasCoproducts.{0} A] [AB4OfSize.{0} A]
    (G : ℕᵒᵖ ⥤ A) (I : InjectiveResolution G) (T : A ⥤ AddCommGrpCat.{u})
    [T.Additive] [PreservesFiniteLimits T] [PreservesLimitsOfShape ℕᵒᵖ T]
    (hlim : Epi (G ⋙ T).towerDifference)
    (hH : ∀ n (J : InjectiveResolution (G.obj n)) j, 0 < j →
      IsZero (((T.mapHomologicalComplex upN).obj J.cocomplex).homology j))
    (k : ℕ) (hk : 0 < k) :
    IsZero (((T.mapHomologicalComplex upN).obj ((lim.mapHomologicalComplex upN).obj
      I.cocomplex)).homology k) := by
  let W := (Functor.whiskeringRight ℕᵒᵖ A AddCommGrpCat.{u}).obj T
  let K := (W.mapHomologicalComplex upN).obj ((CochainComplex.single₀ _).obj G)
  let L := (W.mapHomologicalComplex upN).obj I.cocomplex
  let f : K ⟶ L := (W.mapHomologicalComplex upN).map I.ι
  have : QuasiIso f := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).2
    intro n
    let E := (evaluation ℕᵒᵖ A).obj n
    let e := (HomologicalComplex.singleMapHomologicalComplex E upN 0).app G
    let J := ssu_evaluationTowerResolution I n
    have hq := ssu_mapResolution_quasiIso J T (hH n J)
    let U := T.mapHomologicalComplex upN
    have hq' : QuasiIso (U.map e.hom ≫ U.map J.ι) := quasiIso_comp _ _
    rw [← U.map_comp] at hq'
    have he : e.hom ≫ J.ι = (E.mapHomologicalComplex upN).map I.ι :=
      e.hom_inv_id_assoc _
    rw [he] at hq'
    exact hq'
  have hK (j : ℕ) : Epi (K.X j).towerDifference := by
    rcases j with _ | j
    · exact hlim
    · have hz := W.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 G (j+1) (Nat.succ_ne_zero _))
      exact (ssu_towerProduct.map_isZero hz).epi _
  have hL (j : ℕ) : Epi (L.X j).towerDifference := by
    have := I.injective j
    have (n : ℕ) : IsSplitEpi ((L.X j).map (homOfLE (Nat.le_succ n)).op) := by
      have := ssu_towerInjectiveTransition (I.cocomplex.X j) n
      exact inferInstanceAs (IsSplitEpi (T.map ((I.cocomplex.X j).map (homOfLE (Nat.le_succ n)).op)))
    have := (L.X j).isSplitEpi_towerDifference
      (fun n ↦ section_ ((L.X j).map (homOfLE (Nat.le_succ n)).op)) (fun _ ↦ IsSplitEpi.id _)
    infer_instance
  have hf := ssu_towerLimit_quasiIso f hK hL
  have hz := (lim (J := ℕᵒᵖ) (C := AddCommGrpCat.{u})).map_isZero (show IsZero (K.X k) from W.map_isZero
      (HomologicalComplex.isZero_single_obj_X upN 0 G k (Nat.ne_of_gt hk)))
  have hs : IsZero (((lim.mapHomologicalComplex upN).obj K).homology k) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ hz
  let e := preservesLimitNatIso (J := ℕᵒᵖ) T
  let e' := (NatIso.mapHomologicalComplex e upN).app I.cocomplex
  exact (hs.of_iso (asIso (HomologicalComplex.homologyMap
    ((lim.mapHomologicalComplex upN).map f) k)).symm).of_iso
      ((HomologicalComplex.homologyFunctor _ _ k).mapIso e')

end

section
attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf
variable {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C] {R : Type u} [CommRing R]
    {J : GrothendieckTopology C}

-- Vanishing of the presheaf homology implies vanishing after exact sheafification.
private theorem ssu_detect (K : CochainComplex (Sheaf J (ModuleCat.{u} R)) ℕ) (k : ℕ)
    (h : ∀ W : Cᵒᵖ, IsZero (((((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).mapHomologicalComplex
        upN).obj K).homology k)) :
    IsZero (K.homology k) := by
  let F := sheafToPresheaf J (ModuleCat.{u} R)
  let G := presheafToSheaf J (ModuleCat.{u} R)
  let P := (F.mapHomologicalComplex upN).obj K
  have hp : IsZero (P.homology k) := by
    refine (CategoryTheory.Functor.isZero_iff _).mpr (fun W => ?_)
    let E := (evaluation Cᵒᵖ (ModuleCat.{u} R)).obj W ⋙ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
    have hz : IsZero (E.obj (P.homology k)) :=
      (h W).of_iso (ShortComplex.mapHomologyIso (P.sc k) E).symm
    rw [IsZero.iff_id_eq_zero]
    apply (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map_injective
    exact hz.eq_of_src _ _
  let e : F ⋙ G ≅ 𝟭 _ := asIso (sheafificationAdjunction J (ModuleCat.{u} R)).counit
  let u := NatIso.mapHomologicalComplex e upN ≪≫ Functor.mapHomologicalComplexIdIso _ upN
  have hz : IsZero (((G.mapHomologicalComplex upN).obj P).homology k) :=
    (G.map_isZero hp).of_iso (ShortComplex.mapHomologyIso (P.sc k) G)
  exact hz.of_iso ((HomologicalComplex.homologyFunctor _ upN k).mapIso (u.app K)).symm

private theorem ssu_acyclic [EnoughInjectives (ℕᵒᵖ ⥤ (Sheaf J (ModuleCat.{u} R)))]
    (T : ℕᵒᵖ ⥤ (Sheaf J (ModuleCat.{u} R)))
    (hd : ∀ W : Cᵒᵖ, Function.Surjective
      (fun x : ∀ n : ℕ, (T.obj (op n)).obj.obj W => fun n =>
        x n - (T.map (homOfLE (Nat.le_succ n)).op).hom.app W (x (n+1))))
    (ha : ∀ W : Cᵒᵖ, ∀ n, ((sheafToPresheaf J (ModuleCat.{u} R) ⋙ (evaluation _ _).obj W) ⋙
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).rightAcyclic (T.obj n)) :
    lim.rightAcyclic T ∧ ∀ W : Cᵒᵖ, (sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W).rightAcyclic (limit T) := by
  let I := InjectiveResolution.of T
  let E := fun W : Cᵒᵖ => (sheafToPresheaf J (ModuleCat.{u} R) ⋙ (evaluation _ _).obj W) ⋙
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  have : HasCoproducts.{0} (Sheaf J (ModuleCat.{u} R)) := hasCoproducts_shrink.{0, u}
  have : AB4OfSize.{0} (Sheaf J (ModuleCat.{u} R)) := AB4OfSize_shrink.{0, u} _
  have h (W : Cᵒᵖ) (k : ℕ) (hk : 0 < k) :
      IsZero ((((E W).mapHomologicalComplex upN).obj
        ((lim.mapHomologicalComplex upN).obj I.cocomplex)).homology k) := by
    refine ssu_sectionsOfTowerResolution T I (E W)
      (ssu_towerDifference_epi (T := T ⋙ E W) (hd W)) ?_ k hk
    intro n P j hj
    exact (P.isoRightDerivedObj (E W) j).isZero_iff.mp
      ((CategoryTheory.rightAcyclic_iff_isZero_rightDerived (E W) _).mp (ha W n) j hj)
  have hT : lim.rightAcyclic T := by
    apply (CategoryTheory.rightAcyclic_iff_isZero_rightDerived lim T).mpr
    intro k hk
    exact (I.isoRightDerivedObj lim k).isZero_iff.mpr (ssu_detect _ k (fun W => h W k hk))
  refine ⟨hT, fun W => acyclicOfForget _ ?_⟩
  let L := lim (C := Sheaf J (ModuleCat.{u} R)) (J := ℕᵒᵖ)
  have : L.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms constLimAdj
  apply (CategoryTheory.rightAcyclic_iff_isZero_rightDerived (E W) _).mpr
  intro k hk
  let i := Stacks.Cohomology.AffineComparison.rightDerivedCollapseIso L (E W)
    (fun P hP => (E W).rightAcyclic_of_injective (L.obj P)) T hT k
  exact i.isZero_iff.mp ((I.isoRightDerivedObj (L ⋙ E W) k).isZero_iff.mpr (h W k hk))
end

end

section
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
variable {R : Type u} [CommRing R]

private theorem ssu_diff {M : ℕ → Type u} [∀ n, AddCommGroup (M n)]
    (d : ∀ n, M (n+1) → M n) (hd : ∀ n, Function.Surjective (d n)) :
    Function.Surjective (fun x : ∀ n, M n => fun n => x n - d n (x (n+1))) := by
  intro b
  choose s hs using hd
  let x : ∀ n, M n := Nat.rec (motive := M) 0 (fun n a => s n (a - b n))
  refine ⟨x, funext fun n => ?_⟩
  exact (congrArg (x n - ·) (hs n (x n - b n))).trans (sub_sub_cancel _ _)

-- On the kernel tower, the r-th power of the shift is zero. A finite
-- geometric sum therefore inverts 1 minus the shift, even when t = 0.
private theorem ssu_solve (t : R) (M : ModuleCat.{u} R) (r : ℕ)
    (ht : ∀ k : ℕ, ∀ b : M, t ^ k • b = 0 → t ^ r • b = 0)
    (x : ℕ → M) (hx : ∀ s, t ^ s • x s = 0) :
    ∃ y : ℕ → M, (∀ s, t ^ s • y s = 0) ∧ ∀ s, y s - t • y (s+1) = x s := by
  let y (s : ℕ) := ∑ j ∈ Finset.range r, t ^ j • x (s+j)
  have hy (s : ℕ) : t ^ s • y s = 0 := by
    dsimp only [y]
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_smul, ← pow_add, hx]
  refine ⟨y, hy, fun s => ?_⟩
  have hsum := (Finset.sum_range_succ (fun j => t ^ j • x (s+j)) r).symm.trans
    (Finset.sum_range_succ' (fun j => t ^ j • x (s+j)) r)
  rw [ht _ _ (hx _), add_zero, pow_zero, one_smul, add_zero] at hsum
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm (x s)]
  refine hsum.trans (congrArg (· + x s) ?_)
  dsimp only [y]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ', smul_smul, Nat.add_right_comm s 1 j, Nat.add_assoc]

private theorem ssu_points (t : R) (M : ModuleCat.{u} R) (r : ℕ)
    (ht : ∀ k : ℕ, ∀ b : M, t ^ k • b = 0 → t ^ r • b = 0)
    (K : ℕ → ModuleCat.{u} R) (i : ∀ n, K n ⟶ M)
    (a : ℕ → (M ⟶ M)) (ha : ∀ n, ∀ x : M, a n x = t ^ n • x)
    (d : ∀ n, K (n+1) ⟶ K n) (hd : ∀ n, d n ≫ i n = i (n+1) ≫ a 1)
    (hz : ∀ n, i n ≫ a n = 0) (hi : ∀ n, IsLimit (KernelFork.ofι (i n) (hz n))) :
    Function.Surjective (fun x : ∀ n, K n => fun n => x n - d n (x (n+1))) ∧
    ∀ x : ∀ n, K n, (∀ n, d n (x (n+1)) = x n) → ∀ n, x n = 0 := by
  have hin (n : ℕ) := (ModuleCat.mono_iff_injective (i n)).mp (mono_of_isLimit_fork (hi n))
  have hker (n : ℕ) (b : K n) : t ^ n • i n b = 0 :=
    (ha _ _).symm.trans (ConcreteCategory.congr_hom (hz n) b)
  have hstep (n : ℕ) (b : K (n+1)) : i n (d n b) = t • i (n+1) b := by
    exact (ConcreteCategory.congr_hom (hd n) b).trans
      ((ha 1 _).trans (congrArg (· • i (n+1) b) (pow_one t)))
  constructor
  · intro b
    obtain ⟨y, hy, he⟩ := ssu_solve t M r ht (fun n => i n (b n)) (fun n => hker n _)
    have lift (n : ℕ) : ∃ z : K n, i n z = y n :=
      (ShortComplex.moduleCat_exact_iff (ShortComplex.mk (i n) (a n) (hz n))).mp
        (ShortComplex.exact_of_f_is_kernel _ (hi n)) (y n) ((ha n _).trans (hy n))
    choose z h using lift
    refine ⟨z, funext fun n => hin n ?_⟩
    exact (map_sub (i n).hom (z n) (d n (z (n+1)))).trans
      ((congrArg₂ (· - ·) (h n) ((hstep n _).trans (congrArg (t • ·) (h (n+1))))).trans (he n))
  · intro x hx n
    have iter (k : ℕ) : i n (x n) = t ^ k • i (n+k) (x (n+k)) := by
      induction k with
      | zero => rw [pow_zero, one_smul, add_zero]
      | succ k ih =>
        refine ih.trans ?_
        rw [← hx (n+k), hstep, smul_smul, pow_succ, Nat.add_assoc]
    exact hin n (((iter r).trans (ht _ _ (hker _ _))).trans (map_zero (i n).hom).symm)

section
variable {A : Type*} [Category* A] [Abelian A] {O : A}
local notation "Seq" => (Functor.const ℕᵒᵖ : A ⥤ ℕᵒᵖ ⥤ A)
private theorem ssu_at (b : O ⟶ O) (a : ℕ → (O ⟶ O)) (h1 : b = a 1)
    (m : Functor.ofOpSequence (X := fun _ => O) (fun _ => b) ⟶ (Seq).obj O)
    (hm : ∀ n, m.app (op n) = a n)
    (E : A ⥤ ModuleCat.{u} R) [E.Additive] [PreservesFiniteLimits E]
    (t : R) (ha : ∀ n, ∀ x : E.obj O, E.map (a n) x = t ^ n • x)
    (r : ℕ) (ht : ∀ k : ℕ, ∀ b : E.obj O, t ^ k • b = 0 → t ^ r • b = 0) :
    Function.Surjective (fun x : ∀ n : ℕ, E.obj ((kernel m).obj (op n)) => fun n =>
      x n - E.map ((kernel m).map (homOfLE (Nat.le_succ n)).op) (x (n+1))) ∧
    ∀ x : ∀ n : ℕ, E.obj ((kernel m).obj (op n)),
      (∀ n, E.map ((kernel m).map (homOfLE (Nat.le_succ n)).op) (x (n+1)) = x n) →
      ∀ n, x n = 0 := by
  let F := fun n : ℕ => (evaluation ℕᵒᵖ A).obj (op n) ⋙ E
  let i := fun n : ℕ => (F n).map (kernel.ι m)
  have hz (n : ℕ) : i n ≫ (F n).map m = 0 :=
    ((F n).map_comp _ _).symm.trans ((congrArg (F n).map (kernel.condition m)).trans
      ((F n).map_zero _ _))
  refine ssu_points t (E.obj O) r ht (fun n => (F n).obj (kernel m)) i
    (fun n => (F n).map m) ?_ (fun n => E.map ((kernel m).map (homOfLE (Nat.le_succ n)).op))
    ?_ hz (fun n => isLimitForkMapOfIsLimit' (F n) (kernel.condition m) (kernelIsKernel m))
  · intro n x
    exact (congrArg (fun f => E.map f x) (hm n)).trans (ha n x)
  · intro n
    let u : op (n+1) ⟶ op n := (homOfLE (Nat.le_add_right n 1)).op
    let g : (kernel m).obj (op (n+1)) ⟶ O := (kernel.ι m).app (op (n+1))
    let v : (kernel m).obj (op n) ⟶ O := (kernel.ι m).app (op n)
    have step : (Functor.ofOpSequence (X := fun _ => O) (fun _ => b)).map u =
        m.app (op 1) :=
      (Functor.ofOpSequence_map_homOfLE_succ (X := fun _ => O) (fun _ => b) n).trans
        (h1.trans (hm 1).symm)
    have h : (kernel m).map u ≫ v = g ≫ m.app (op 1) :=
      ((kernel.ι m).naturality u).trans (congrArg (fun f : O ⟶ O => g ≫ f) step)
    exact (E.map_comp ((kernel m).map u) v).symm.trans
      ((congrArg E.map h).trans (E.map_comp g (m.app (op 1))))

end
end

section
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

private theorem ssu_limit_zero {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C]
    {R : Type u} [CommRing R] {J : GrothendieckTopology C}
    (T : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{u} R))
    (h : ∀ W : Cᵒᵖ, ∀ x : ∀ n : ℕ, (T.obj (op n)).obj.obj W,
      (∀ n, (T.map (homOfLE (Nat.le_succ n)).op).hom.app W (x (n+1)) = x n) →
      ∀ n, x n = 0) : IsZero (limit T) := by
  rw [IsZero.iff_id_eq_zero]
  apply limit.hom_ext
  intro n
  rw [Category.id_comp, zero_comp]
  refine Sheaf.hom_ext (NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun b => ?_)))
  let E := sheafToPresheaf J (ModuleCat.{u} R) ⋙ (evaluation _ _).obj W
  refine h W (fun i => E.map (limit.π T (op i)) b) (fun i => ?_) n.unop
  let f := (homOfLE (Nat.le_succ i)).op
  exact ConcreteCategory.congr_hom (((E.map_comp (limit.π T (op (i+1))) (T.map f)).symm).trans
    (congrArg E.map (limit.w T f))) b

end

section SheafTower
attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf
variable {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C] {R : Type u} [CommRing R]
    {J : GrothendieckTopology C}
variable [EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{u} R))]
private theorem kernelTower (x : R) (M : Sheaf J (ModuleCat.{u} R))
    (ha : ∀ (W : Cᵒᵖ) (n : ℕ), ((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{u}).rightAcyclic (kernel (x ^ n • 𝟙 M)))
    (hb : ∀ W : Cᵒᵖ, ∃ r : ℕ, ∀ n : ℕ, ∀ y : M.obj.obj W, x ^ n • y = 0 → x ^ r • y = 0) :
    lim.rightAcyclic (kernel (powerTowerMap x M)) ∧ IsZero (limit (kernel (powerTowerMap x M))) := by
  let m := powerTowerMap x M
  let E := fun W : Cᵒᵖ => sheafToPresheaf J (ModuleCat.{u} R) ⋙ (evaluation _ _).obj W
  let a := fun n : ℕ => x ^ n • 𝟙 M
  have hx (W : Cᵒᵖ) :=
    ssu_at (x • 𝟙 M) a (by dsimp only [a]; rw [pow_one]) m
      (fun n => powerTowerMap_app x M n) (E W) x (fun _ _ => rfl) _ (hb W).choose_spec
  refine ⟨(ssu_acyclic _ (fun W => (hx W).1) ?_).1, ssu_limit_zero _ (fun W => (hx W).2)⟩
  intro W n
  let P := (evaluation ℕᵒᵖ (Sheaf J (ModuleCat.{u} R))).obj n
  let T := E W ⋙ forget₂ _ AddCommGrpCat.{u}
  exact T.rightAcyclic.prop_of_iso (PreservesKernel.iso P m).symm (ha W n.unop)

private theorem quotientData (x : R) (M : Sheaf J (ModuleCat.{u} R))
    (ho : ∀ W : Cᵒᵖ, ((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{u}).rightAcyclic M)
    (ha : ∀ (W : Cᵒᵖ) (n : ℕ), ((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{u}).rightAcyclic (kernel (x ^ n • 𝟙 M)))
    (W : Cᵒᵖ) (n : ℕ) :
    let T := cokernel (powerTowerMap x M)
    let E := sheafToPresheaf J (ModuleCat.{u} R) ⋙ (evaluation _ _).obj W
    let p : E.obj M ⟶ E.obj (T.obj (op n)) := E.map ((cokernel.π (powerTowerMap x M)).app (op n))
    (E ⋙ forget₂ _ AddCommGrpCat.{u}).rightAcyclic (T.obj (op n)) ∧
    Function.Surjective p ∧ ∀ y : E.obj M, p y = 0 ↔ ∃ z : E.obj M, x ^ n • z = y := by
  intro T E p
  let m := powerTowerMap x M
  let P := (evaluation ℕᵒᵖ (Sheaf J (ModuleCat.{u} R))).obj (op n)
  let q := P.map (cokernel.π m)
  have hz : (x ^ n • 𝟙 M) ≫ q = 0 :=
    (P.map_comp m (cokernel.π m)).symm.trans
      ((congrArg P.map (cokernel.condition m)).trans (P.map_zero _ _))
  let hc : IsColimit (CokernelCofork.ofπ q hz) :=
    (isColimitMapCoconeCoforkEquiv' P (cokernel.condition m))
      (isColimitOfPreserves P (cokernelIsCokernel m))
  obtain ⟨h,hs,hk⟩ := quotientExact _ q hz hc E (ho W) (ho W) (ha W n)
  refine ⟨h, hs, fun y => ⟨hk y, ?_⟩⟩
  rintro ⟨z, rfl⟩
  exact ConcreteCategory.congr_hom ((E.map_comp (x ^ n • 𝟙 M) q).symm.trans
    ((congrArg E.map hz).trans (E.map_zero _ _))) z

private theorem quotientTowerAcyclic (x : R) (M : Sheaf J (ModuleCat.{u} R))
    (ho : ∀ W : Cᵒᵖ, ((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{u}).rightAcyclic M)
    (ha : ∀ (W : Cᵒᵖ) (n : ℕ), ((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{u}).rightAcyclic (kernel (x ^ n • 𝟙 M))) :
    let T := cokernel (powerTowerMap x M)
    lim.rightAcyclic T ∧ ∀ W : Cᵒᵖ, (sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W).rightAcyclic (limit T) := by
  intro T
  refine ssu_acyclic _ ?_ (fun W n => (quotientData x M ho ha W n.unop).1)
  intro W
  refine ssu_diff (M := fun n => (T.obj (op n)).obj.obj W)
    (fun n => (T.map (homOfLE (Nat.le_succ n)).op).hom.app W) (fun n => ?_)
  let E := sheafToPresheaf J (ModuleCat.{u} R) ⋙ (evaluation _ _).obj W
  let q := cokernel.π (powerTowerMap x M)
  let f := (homOfLE (Nat.le_succ n)).op
  have h : E.map (q.app (op (n+1))) ≫ E.map (T.map f) = E.map (q.app (op n)) :=
    (E.map_comp _ _).symm.trans (congrArg E.map ((q.naturality f).symm.trans (Category.id_comp _)))
  intro y
  obtain ⟨z,hz⟩ := (quotientData x M ho ha W n).2.1 y
  exact ⟨E.map (q.app (op (n+1))) z, (ConcreteCategory.congr_hom h z).trans hz⟩

end SheafTower

section
variable {R : Type*} [CommRing R] (I : Ideal R) (M : ModuleCat R)

-- Precomposition with the completion unit is injective on endomorphisms of completion.
private theorem completion_dense_inj (hI : I.FG) : Function.Injective
    (fun g : ModuleCat.of R (AdicCompletion I M) ⟶ ModuleCat.of R (AdicCompletion I M) =>
      ModuleCat.ofHom (AdicCompletion.of I M) ≫ g) := by
  intro g g' h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply AdicCompletion.ext
  intro n
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I M n z)
  have hz : z - AdicCompletion.of I M m ∈ (I ^ n • ⊤ : Submodule R (AdicCompletion I M)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub,
      AdicCompletion.eval_of, ← hm]
    exact sub_self _
  have he : g.hom (AdicCompletion.of I M m) = g'.hom (AdicCompletion.of I M m) :=
    ConcreteCategory.congr_hom h m
  have hmap (a : ModuleCat.of R (AdicCompletion I M) ⟶ ModuleCat.of R (AdicCompletion I M)) :
      AdicCompletion.eval I M n (a.hom (z - AdicCompletion.of I M m)) = 0 := by
    apply LinearMap.mem_ker.mp
    apply AdicCompletion.pow_smul_top_le_ker_eval
    have hp := Submodule.mem_map_of_mem (f := a.hom) hz
    rw [Submodule.map_smul''] at hp
    exact Submodule.smul_mono le_rfl le_top hp
  have h₁ := hmap g
  have h₂ := hmap g'
  rw [map_sub, map_sub, sub_eq_zero] at h₁ h₂
  exact h₁.trans ((congrArg (AdicCompletion.eval I M n) he).trans h₂.symm)

end

section AdicLimit
open scoped Pointwise
variable {R : Type u} [CommRing R] (I : Ideal R) (M : ModuleCat.{u} R)

private theorem adicLevel {P : ModuleCat.{u} R} (p : M ⟶ P) (n : ℕ)
    (x : R) (hx : I = Ideal.span {x}) (hs : Function.Surjective p)
    (hk : ∀ y : M, p y = 0 ↔ ∃ z : M, x ^ n • z = y) :
    ∃ e : (M ⧸ (I ^ n • ⊤ : Submodule R M)) ≃ₗ[R] P, ∀ y : M, e (Submodule.Quotient.mk y) = p y := by
  have h : (I ^ n • ⊤ : Submodule R M) = LinearMap.ker p.hom := by
    rw [hx, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    ext y
    rw [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_ker]
    simpa only [Submodule.mem_top, true_and] using (hk y).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ h).trans (p.hom.quotKerEquivOfSurjective hs),
    fun y => by
      rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]⟩

private theorem adicLimit {T : ℕᵒᵖ ⥤ ModuleCat.{u} R} {c : Cone T} (hc : IsLimit c)
    (p : M ⟶ c.pt)
    (he : ∀ n : ℕ, ∃ e : (M ⧸ (I ^ n • ⊤ : Submodule R M)) ≃ₗ[R] T.obj (op n),
      ∀ y : M, e (Submodule.Quotient.mk y) = (p ≫ c.π.app (op n)) y) :
    ∃ b : adicModule I M ≅ c.pt, toAdicModule I M ≫ b.hom = p := by
  choose e h using he
  have ht {m n : ℕ} (f : op n ⟶ op m) (z : M ⧸ (I ^ n • ⊤ : Submodule R M)) :
      T.map f (e n z) = e m (AdicCompletion.transitionMap I M (leOfHom f.unop) z) := by
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [h]
    exact (ConcreteCategory.congr_hom (Category.assoc p (c.π.app _) (T.map f) |>.trans
      (congrArg (p ≫ ·) (c.w f))) y).trans (h m y).symm
  let g (n : ℕᵒᵖ) : adicModule I M ⟶ T.obj n :=
    ModuleCat.ofHom ((e n.unop).toLinearMap.comp (AdicCompletion.eval I M n.unop))
  have hg (i j : ℕᵒᵖ) (f : i ⟶ j) : g i ≫ T.map f = g j := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    exact (ht (n := i.unop) (m := j.unop) f (AdicCompletion.eval I M i.unop z)).trans
      (congrArg (e j.unop) (AdicCompletion.transitionMap_comp_eval_apply I M (leOfHom f.unop) z))
  let d : Cone T := ⟨adicModule I M, ⟨g, fun i j f => (Category.id_comp _).trans (hg i j f).symm⟩⟩
  let b := hc.lift d
  have hb (n : ℕ) (z : AdicCompletion I M) : c.π.app (op n) (b z) = e n (z.val n) :=
    ConcreteCategory.congr_hom (hc.fac d (op n)) z
  have hi : IsIso b := by
    apply (ConcreteCategory.isIso_iff_bijective b).mpr
    constructor
    · intro z w hw
      exact AdicCompletion.ext fun n => (e n).injective ((hb n z).symm.trans
        ((congrArg (c.π.app (op n)) hw).trans (hb n w)))
    · intro y
      let a (n : ℕ) := (e n).symm (c.π.app (op n) y)
      have ha (n : ℕ) : e n (a n) = c.π.app (op n) y := (e n).apply_symm_apply _
      have hcompat {m n : ℕ} (hmn : m ≤ n) : AdicCompletion.transitionMap I M hmn (a n) = a m := by
        apply (e m).injective
        rw [← ht (homOfLE hmn).op, ha, ha]
        exact ConcreteCategory.congr_hom (c.w (homOfLE hmn).op) y
      let z : AdicCompletion I M := ⟨a, hcompat⟩
      exact ⟨z, Concrete.isLimit_ext T hc _ _ fun n => (hb n.unop z).trans (ha n.unop)⟩
  refine ⟨asIso b, hc.hom_ext fun n => ?_⟩
  rw [Category.assoc]
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  exact (hb n.unop (AdicCompletion.of I M y)).trans (h n.unop y)
end AdicLimit

section SectionsComparison
variable {R : Type u} [CommRing R] {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]

private theorem compareSections (E : C ⥤ ModuleCat.{u} R) [E.Additive] {M P : C}
    {Y : DerivedCategory.Plus C} (u : DerivedCategory.Plus.Q.obj (inDegreeZero M) ⟶ Y)
    (i : M ⟶ P) (e : Y ≅ DerivedCategory.Plus.Q.obj (inDegreeZero P))
    (he : u ≫ e.hom = DerivedCategory.Plus.Q.map (singleMap i))
    (ha : E.rightAcyclic P) (I : Ideal R) (hI : I.FG)
    (b : adicModule I (E.obj M) ≅ E.obj P) (hb : toAdicModule I (E.obj M) ≫ b.hom = E.map i) :
    ∃! a : DerivedCategory.Plus.Q.obj (inDegreeZero (adicModule I (E.obj M))) ≅
        E.rightDerivedFunctorPlus.obj Y,
      DerivedCategory.Plus.Q.map (singleMap (toAdicModule I (E.obj M))) ≫ a.hom =
        DerivedCategory.Plus.Q.map (mapDegreeZero E M) ≫ E.rightDerivedFunctorPlusUnit.app _ ≫
        E.rightDerivedFunctorPlus.map u := by
  let F := degreeZero (ModuleCat.{u} R)
  let L := E.rightDerivedFunctorPlus
  let t := toAdicModule I (E.obj M)
  let h := degreeZeroUnit E P ha
  let d := @asIso _ _ _ _ _ h
  let j := F.mapIso b ≪≫ d ≪≫ (L.mapIso e).symm
  let s := DerivedCategory.Plus.Q.map (mapDegreeZero E M)
  let v := E.rightDerivedFunctorPlusUnit.app (inDegreeZero M)
  have hs : F.map t ≫ j.hom = s ≫ v ≫ L.map u := by
    have hn : F.map (E.map i) ≫ d.hom =
        (s ≫ v) ≫ L.map (DerivedCategory.Plus.Q.map (singleMap i)) := unit_natural E i
    apply (cancel_mono (L.mapIso e).hom).mp
    have h₁ : j.hom ≫ (L.mapIso e).hom = F.map b.hom ≫ d.hom := by
      exact (Category.assoc _ _ _).trans (congrArg (F.map b.hom ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (d.hom ≫ ·) (L.mapIso e).inv_hom_id).trans
          (Category.comp_id _))))
    have hf : F.map t ≫ F.map b.hom = F.map (E.map i) :=
      (F.map_comp t b.hom).symm.trans (congrArg F.map hb)
    have hl : L.map u ≫ (L.mapIso e).hom = L.map (DerivedCategory.Plus.Q.map (singleMap i)) :=
      (L.map_comp _ _).symm.trans (congrArg L.map he)
    refine (Category.assoc (F.map t) j.hom (L.mapIso e).hom).trans ?_
    refine (congrArg (F.map t ≫ ·) h₁).trans ?_
    refine (Category.assoc (F.map t) (F.map b.hom) d.hom).symm.trans ?_
    refine (congrArg (· ≫ d.hom) hf).trans ?_
    refine hn.trans ((congrArg ((s ≫ v) ≫ ·) hl.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (L.mapIso e).hom) (Category.assoc s v (L.map u)))
  exact ⟨j, hs, fun j' hj' => Iso.ext (single_cancel t (completion_dense_inj I _ hI) j
    (hj'.trans hs.symm))⟩
end SectionsComparison

section Affine
attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf
variable {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C] {R : Type u} [CommRing R]
    {J : GrothendieckTopology C}
variable [EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{u} R))]

private theorem sectionsAdicIso (I : Ideal R) (x : R) (hx : I = Ideal.span {x})
    (M : Sheaf J (ModuleCat.{u} R))
    (ho : ∀ W : Cᵒᵖ, ((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{u}).rightAcyclic M)
    (ha : ∀ (W : Cᵒᵖ) (n : ℕ), ((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{u}).rightAcyclic (kernel (x ^ n • 𝟙 M)))
    (W : Cᵒᵖ) :
    let E := sheafToPresheaf J (ModuleCat.{u} R) ⋙ (evaluation _ _).obj W
    let m := powerTowerMap x M
    let i := limit.lift (cokernel m) (Cone.mk M (cokernel.π m))
    ∃ b : adicModule I (E.obj M) ≅ E.obj (limit (cokernel m)), toAdicModule I (E.obj M) ≫ b.hom = E.map i := by
  intro E m i
  let T := cokernel m
  let q := cokernel.π m
  exact adicLimit I (E.obj M) (isLimitOfPreserves E (limit.isLimit T)) (E.map i)
    (fun n => by
      have eq : E.map i ≫ E.map (limit.π T (op n)) = E.map (q.app (op n)) :=
        (E.map_comp _ _).symm.trans (congrArg E.map (limit.lift_π (Cone.mk M q) (op n)))
      obtain ⟨hs,hk'⟩ := (quotientData x M ho ha W n).2
      obtain ⟨a,ha''⟩ := adicLevel I (E.obj M) (E.map (q.app (op n))) n x hx hs hk'
      exact ⟨a, fun y => (ha'' y).trans (ConcreteCategory.congr_hom eq y).symm⟩)

private theorem affineSections (I : Ideal R) (x : R) (hx : I = Ideal.span {x})
    (M : Sheaf J (ModuleCat.{u} R))
    (ho : ∀ W : Cᵒᵖ, ((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{u}).rightAcyclic M)
    (ha : ∀ (W : Cᵒᵖ) (n : ℕ), ((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{u}).rightAcyclic (kernel (x ^ n • 𝟙 M)))
    (hb : ∀ W : Cᵒᵖ, ∃ r : ℕ, ∀ n : ℕ, ∀ y : M.obj.obj W, x ^ n • y = 0 → x ^ r • y = 0)
    (W : Cᵒᵖ) :
    let E := sheafToPresheaf J (ModuleCat.{u} R) ⋙ (evaluation _ _).obj W
    ∃! a : DerivedCategory.Plus.Q.obj (inDegreeZero (adicModule I (E.obj M))) ≅
        E.rightDerivedFunctorPlus.obj (principalCompletion x M),
      DerivedCategory.Plus.Q.map (singleMap (toAdicModule I (E.obj M))) ≫ a.hom =
        DerivedCategory.Plus.Q.map (mapDegreeZero E M) ≫ E.rightDerivedFunctorPlusUnit.app _ ≫
        E.rightDerivedFunctorPlus.map (principalCompletionUnit x M) := by
  intro E
  let m := powerTowerMap x M
  let T := cokernel m
  let q := cokernel.π m
  let i := limit.lift T (Cone.mk M q)
  obtain ⟨hk,h0⟩ := kernelTower x M ha hb
  obtain ⟨ht,ha'⟩ := quotientTowerAcyclic x M ho ha
  obtain ⟨e, he⟩ := principalIso x M q (cokernel.condition m) (cokernelIsCokernel m) hk h0 ht
  have hI : I.FG := hx.symm ▸ Submodule.fg_span_singleton x
  obtain ⟨b,hb'⟩ := sectionsAdicIso I x hx M ho ha W
  exact compareSections E _ i e he (ha' W) I hI b hb'
end Affine

/- The fixed-order torsion calculation in UncompletedSiteCompletion is private.
Here it is needed for the unextended sheaf, before taking any limits. -/
section ChartBound
open Masullo.ADIV.AllOrders
open TauCeti CategoryTheory CategoryTheory.Limits Crystalline
open scoped TensorProduct Pointwise
variable {A : Type u} [CommRing A] {G : Prism A}

section Reduction
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u}
variable (U : Presentation G R σ) (N : Normalized G) (ch : Choice)
local notation "F" => adams N σ ch U.K

section

/-- The smooth special fibre has local flat coordinates at the equations. -/
private theorem ssu_coordinates {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {σ R : Type u} [Finite σ] [CommRing R] (k : K →+* R) (hk : k.Smooth) (x : σ → R)
    (hsur : Function.Surjective (MvPolynomial.eval₂Hom k x)) :
    HasLocalFlatCoordinates (A := K) (RingHom.ker (MvPolynomial.eval₂Hom k x)) := by
  let := k.toAlgebra
  let e := (Ideal.quotEquivOfEq hK).trans (RingEquiv.quotientBot K)
  let := (k.comp e.toRingHom).toAlgebra
  let : IsScalarTower K (K ⧸ K.ideal) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth (K ⧸ K.ideal) R := (RingHom.Smooth.of_bijective e.bijective).comp hk
  let ev : MvPolynomial σ K →ₐ[K] R := MvPolynomial.aeval x
  exact hasLocalFlatCoordinates_ker_of_smooth (A := K) ev hsur

/-- On coordinate opens use flatness. On the complementary opens the divided
power identity makes each positive integer a unit. -/
private theorem ssu_pd_regular {K : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    [Algebra K B] {J : Ideal B} {hJ : K.ideal.map (algebraMap K B) ≤ J}
    (D : DividedPowerEnvelope K (algebraMap K B) J hJ)
    (hc : HasLocalFlatCoordinates (A := K) J) (hf : Module.Flat ℤ K)
    (n : ℕ) (hn : 0 < n) : IsRegular (n : D.object) := by
  apply isLeftRegular_iff_isRegular.mp
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro z hz
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem (⊥ : Ideal D.object)
    (D.algebraMap.toRingHom '' (flatCoordinateElements (A := K) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top])
  rintro ⟨_, b, hb, rfl⟩
  rcases hb with ⟨c, t, ht, hj⟩ | hb
  · let B' := Localization.Away b
    let D' := dividedPowerEnvelope K (algebraMap K B') (J.map (algebraMap B B'))
      (map_algebraMap_localization_le hJ b)
    let : Algebra D.object D'.object := (envelopeMapOfAlgebra le_rfl D D').toRingHom.toAlgebra
    have := isLocalization_away_envelopeMapOfAlgebra b rfl D D'
    obtain ⟨ht', hr⟩ := exists_ulift_coordinates t ht
    have hflat := flat_structureMap_of_coordinates (t ∘ ULift.down) ht' (by rwa [hr]) D'
    have hf' : (D'.structureMap.toRingHom.comp (algebraMap ℤ K)).Flat :=
      RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr hf) hflat
    have hreg := RingHom.Flat.map_mem_nonZeroDivisors hf'
      (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne' : (n : ℤ) ≠ 0))
    rw [map_natCast, ← isRegular_iff_mem_nonZeroDivisors] at hreg
    have he := congrArg (algebraMap D.object D'.object) hz
    rw [map_mul, map_natCast, map_zero] at he
    have hzero := (isLeftRegular_iff_right_eq_zero_of_mul.mp hreg.left) _ he
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (D.algebraMap.toRingHom b)) D'.object z).mp hzero
    exact ⟨m, hm⟩
  · have hmem := D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hb)
    have hd : (n : D.object) ∣ D.algebraMap.toRingHom b ^ n := by
      rw [← D.object.dividedPowers.factorial_mul_dpow_eq_pow hmem]
      exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (Nat.dvd_factorial hn le_rfl)) _
    obtain ⟨y, hy⟩ := hd
    exact ⟨n, show D.algebraMap.toRingHom b ^ n * z = 0 by
      rw [hy, mul_comm (n : D.object) y, mul_assoc, hz, mul_zero]⟩

include N in
private theorem ssu_special_regular (n : ℕ) (hn : 0 < n) :
    IsRegular (n : U.pdEnvelope.object) := by
  have := U.finite
  have hs : Function.Surjective U.baseEval := fun y =>
    (Algebra.adjoin_range_eq_range_aeval (A ⧸ G.I) U.gen ▸ U.adjoin ▸
      Algebra.mem_top : y ∈ (MvPolynomial.aeval (R := A ⧸ G.I) U.gen).range)
  have hk : (algebraMap (A ⧸ G.I) R).Smooth := RingHom.smooth_algebraMap.mpr U.smooth
  have hc := ssu_coordinates (K := botDPRing (A ⧸ G.I)) rfl
    (algebraMap (A ⧸ G.I) R) hk U.gen hs
  exact ssu_pd_regular (K := botDPRing (A ⧸ G.I))
    (B := MvPolynomial σ (botDPRing (A ⧸ G.I))) U.pdEnvelope hc N.flat n hn

private theorem ssu_weight_regular (ρ : U.Reduction N ch) (r : ℕ) :
    IsRegular (ρ.hom (algebraMap A F (N.b r))) := by
  let f := ρ.hom.comp (algebraMap A F)
  let g := Ideal.Quotient.lift G.I f fun a ha =>
    RingHom.mem_ker.mp (ρ.ker.ge (Ideal.mem_map_of_mem _ ha))
  suffices IsRegular (g (Ideal.Quotient.mk G.I (MixedOrders.weight N.d r))) from this
  rw [MixedOrders.weight_residue N.residue_mixed, MixedOrders.primeWeight, map_prod, map_prod]
  refine IsRegular.prod fun i hi => ?_
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff i).mp (Finset.mem_filter.mp hi).2
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [map_pow, N.residue_primePow ⟨p, hp⟩ a, map_pow, map_natCast]
  exact (ssu_special_regular U N p hp.pos).pow _
local notation "P" => MvPolynomial σ A
local notation "S" => Algebra.algebraMapSubmonoid P N.denoms
local notation "L" => Localization S
private theorem ssu_regular (h : A) (hh : IsLeftRegular h) :
    IsLeftRegular (algebraMap A F h) := by
  have hs := Module.Flat.isSMulRegular_of_isRegular (M := L) (isLeftRegular_iff_isRegular.mp hh)
  have hf : IsSMulRegular F h := fun _ _ hxy => Subtype.ext (hs (congrArg Subtype.val hxy))
  intro x y hxy
  apply hf
  simpa only [Algebra.smul_def] using hxy

private theorem ssu_cancel {B : Type*} [CommRing B] (h b : B) (M : Ideal B) (r : ℕ)
    (hh : IsLeftRegular h) (hr : h ^ r ∈ M)
    (hb : ∀ z : B, b * z ∈ Ideal.span {h} → z ∈ Ideal.span {h})
    (k : ℕ) (x y : B) (e : h ^ k * x = b * y) :
    ∃ w ∈ M, h ^ r * x = b * w := by
  have aux : ∀ (i : ℕ) (z : B), h ^ i * x = b * z → ∃ t, x = b * t := by
    intro i
    induction i with
    | zero =>
      intro z hz
      exact ⟨z, by simpa only [pow_zero, one_mul] using hz⟩
    | succ i ih =>
      intro z hz
      rw [pow_succ', mul_assoc] at hz
      have hd : b * z ∈ Ideal.span {h} :=
        Ideal.mem_span_singleton.mpr ⟨_, hz.symm⟩
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp (hb z hd)
      exact ih u (hh (hz.trans (mul_left_comm b h u)))
  obtain ⟨t, ht⟩ := aux k y e
  exact ⟨h ^ r * t, Ideal.mul_mem_right _ _ hr, by rw [ht, mul_left_comm (h ^ r) b]⟩

private theorem ssu_weighted (h : A) (hh : IsLeftRegular h)
    (hI : G.I = Ideal.span {h}) (r s : ℕ) (x : F)
    (hx : algebraMap A F h ^ s * x ∈ U.weighted N ch r) :
    algebraMap A F h ^ r * x ∈ U.weighted N ch r := by
  obtain ⟨ρ⟩ := exists_reduction_proved U N ch
  have hb (z : F) (hz : algebraMap A F (N.b r) * z ∈ Ideal.span {algebraMap A F h}) :
      z ∈ Ideal.span {algebraMap A F h} := by
    have hk : RingHom.ker ρ.hom = Ideal.span {algebraMap A F h} :=
      ρ.ker.trans (by rw [hI, Ideal.map_span, Set.image_singleton])
    rw [← hk, RingHom.mem_ker] at hz ⊢
    rw [map_mul] at hz
    exact (isLeftRegular_iff_right_eq_zero_of_mul.mp
      (ssu_weight_regular U N ch ρ r).left) _ hz
  have hr : algebraMap A F h ^ r ∈ U.order N ch r := by
    have he : U.eta N ch r (algebraMap A F h) = U.polyJet r (algebraMap A P h) :=
      U.tau_algebraMap N r (algebraMap A P h)
    rw [Presentation.order, RingHom.mem_ker, map_pow, he, ← map_pow, Presentation.polyJet,
      RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr, map_zero]
    exact Ideal.pow_mem_pow (U.base_le_K (Ideal.mem_map_of_mem _
      (hI.symm ▸ Ideal.subset_span rfl))) r
  obtain ⟨y, _, hy⟩ := (mem_weightedKernel_iff _ _ _).mp hx
  obtain ⟨w, hw, he⟩ := ssu_cancel _ _ _ _ (ssu_regular U N ch h hh) hr hb s x y hy.symm
  exact (mem_weightedKernel_iff _ _ _).mpr ⟨w, hw, he.symm⟩

private theorem ssu_level (h : A) (hh : IsLeftRegular h)
    (hI : G.I = Ideal.span {h}) (r : ℕ+) (s : ℕ)
    (x : F ⧸ N.factorialLevel ch U.base_le_K r)
    (hx : algebraMap A (F ⧸ N.factorialLevel ch U.base_le_K r) h ^ s * x = 0) :
    algebraMap A (F ⧸ N.factorialLevel ch U.base_le_K r) h ^ r.val * x = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← Ideal.Quotient.mk_algebraMap, ← map_pow, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, ← U.weighted_eq_factorialLevel] at hx ⊢
  exact ssu_weighted U N ch h hh hI _ _ x hx

end
end Reduction
end ChartBound

section Local
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

private theorem ssu_chart [Smooth f] (C : Chart f) (a : ℕ) (r : ℕ+) (s : ℕ)
    (x : C.Level N k a r) (hx : algebraMap A (C.Level N k a r) (generator N) ^ s * x = 0) :
    algebraMap A (C.Level N k a r) (generator N) ^ r.val * x = 0 := by
  rcases generator_spec N with ⟨hI, hz | hh⟩
  · rw [hz, map_zero, zero_pow r.pos.ne', zero_mul]
  let := (chartScalars f C.U).toAlgebra
  have hgen : Algebra.adjoin (A ⧸ G.I) (Set.range (Subtype.val : C.V → C.U.left.unop)) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact top_unique fun x _ => C.generates x
  let U : AllOrders.Presentation G C.U.left.unop (C.Variables a) :=
    { finite := inferInstanceAs (Finite (Fin (a + 1) × C.V))
      gen := fun i => i.2.val
      adjoin := by
        refine top_unique (hgen.symm.trans_le (Algebra.adjoin_mono ?_))
        rintro _ ⟨v, rfl⟩
        exact ⟨(0, v), rfl⟩
      smooth := etaleAlgebra_smooth f C.U }
  exact ssu_level U N k _ hh hI r s x hx

private theorem ssu_flat {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Flat) (t : A) (k r : ℕ) (hk : ∀ x : A, t ^ k * x = 0 → t ^ r * x = 0)
    (x : B) (hx : f t ^ k * x = 0) : f t ^ r * x = 0 := by
  let := f.toAlgebra
  let : Module.Flat A B := hf
  have he : ∑ _ : Unit, t ^ k • x = 0 := by
    rw [Fintype.sum_unique, Algebra.smul_def, map_pow]
    exact hx
  obtain ⟨m, a, y, ha, hy⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit => t ^ k) (x := fun _ => x) he
  suffices t ^ r • x = 0 by
    rw [Algebra.smul_def, map_pow] at this
    exact this
  have hxsum : x = ∑ j, a () j • y j := ha ()
  rw [hxsum, Finset.smul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_smul, hk _ (by simpa only [Fintype.sum_unique] using hy j), zero_smul]

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. On an affine étale chart of
order `r`, multiplication by `h^r` kills every section killed by a power of `h`. -/
private theorem ssu_chartTorsion [Smooth f] (W : EtaleChart f N k)
    (s : ℕ) (x : W.W.left.unop) (hx : EtaleChart.scalars N k W (generator N) ^ s * x = 0) :
    EtaleChart.scalars N k W (generator N) ^ (OrderDual.ofDual W.index.2).val * x = 0 := by
  have hf : (Spec.preimage W.W.hom).hom.Flat := by
    exact Flat.SpecMap_iff.mp ((Spec.map_preimage W.W.hom).symm ▸
      (Etale.iff_flat_and_formallyUnramified.mp (W.W.prop : Etale W.W.hom)).1)
  exact ssu_flat _ hf _ _ _
    (ssu_chart N k W.index.1.1 W.index.1.2.len (OrderDual.ofDual W.index.2) s) x hx

end Local

section SiteTorsion
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : AllOrders.Normalized G}
  {k : AllOrders.Choice}

private theorem affineBound [Smooth f] (W : (EtaleChart f N k)ᵒᵖ) :
    ∃ r : ℕ, ∀ n : ℕ, ∀ y : (EtaleChart.structureSheaf f N k).obj.obj W,
      generator N ^ n • y = 0 → generator N ^ r • y = 0 := by
  refine ⟨(OrderDual.ofDual W.unop.index.2).val, fun n y hy => ?_⟩
  let z : W.unop.W.left.unop := y
  have hy' : EtaleChart.scalars N k W.unop (generator N ^ n) * z = 0 := hy
  rw [map_pow] at hy'
  suffices EtaleChart.scalars N k W.unop
      (generator N ^ (OrderDual.ofDual W.unop.index.2).val) * z = 0 from this
  rw [map_pow]
  exact ssu_chartTorsion N k W.unop n z hy'
end SiteTorsion

section Site

variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

section
-- Pin the sheafification universe for the essentially small chart site.
attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf

/-- Towers of sheaves of `A`-modules on `𝒫_fac(X/A)` have enough injectives. -/
instance instEnoughInjectivesSheafTower : EnoughInjectives
    (ℕᵒᵖ ⥤ Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A)) :=
  CoefficientReduction.enoughDiagrams
end

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup), Equation (II.3.3.3.1). The completed structure
sheaf `𝒪_P = LΛ_I 𝒪_fac` on the site `𝒫_fac(X/A)`, as an object of `D⁺` of sheaves of `A`-modules:
the derived completion of the uncompleted structure sheaf `𝒪_fac` along `I = (h)`, `h` the generator
of `I` (regular or zero). It is built over the uncompleted base `A` and from `𝒪_fac` itself. That it
is the ordinary limit `lim_m 𝒪_fac / I ^ m` is the theorem `structure_iso_completedSheaf`. -/
@[expose] def completedStructure :
    DerivedCategory.Plus (Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A)) :=
  principalCompletion (generator N) (EtaleChart.structureSheaf f N k)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The canonical map `𝒪_fac[0] → LΛ_I 𝒪_fac =
𝒪_P`. -/
@[expose] def structureCompletionMap :
    DerivedCategory.Plus.Q.obj (structureComplex f N k) ⟶ completedStructure f N k :=
  principalCompletionUnit (generator N) (EtaleChart.structureSheaf f N k)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup), Equation (II.3.3.3.1). The cohomology
`C_A(X) = RΓ(𝒫_fac(X/A), 𝒪_P)` with completed coefficients `𝒪_P = LΛ_I 𝒪_fac`, in `D⁺(A)`. -/
@[expose] def completedCohomology : DerivedCategory.Plus (ModuleCat.{u} A) :=
  (derivedGlobalSections A (EtaleChart.topology f N k)).obj (completedStructure f N k)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The map `C_A^fac(X) → C_A(X)` induced by
`𝒪_fac → 𝒪_P`. -/
@[expose] def cohomologyCompletionMap : siteCohomology f N k ⟶ completedCohomology f N k :=
  (derivedGlobalSections A (EtaleChart.topology f N k)).map (structureCompletionMap f N k)

variable {f N k}

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Sections over an object `W` of the site. Every
object of `EtaleChart f N k` is affine. -/
@[expose] def sectionsOver (W : EtaleChart f N k) :
    Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A) ⥤ ModuleCat.{u} A :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op W)

/-- Sections over `W` are additive. -/
instance instAdditiveSectionsOver (W : EtaleChart f N k) : (sectionsOver W).Additive :=
  inferInstanceAs (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op W)).Additive

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The derived sections `RΓ(W, -)` over an affine
object `W` of the site `𝒫_fac(X/A)`. -/
@[expose] def derivedSectionsOver (W : EtaleChart f N k) :
    DerivedCategory.Plus (Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A)) ⥤
      DerivedCategory.Plus (ModuleCat.{u} A) :=
  (sectionsOver W).rightDerivedFunctorPlus

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The ring `Γ(W, 𝒪_W)` as an `A`-module. -/
@[expose] def ringSections (W : EtaleChart f N k) : ModuleCat.{u} A :=
  (EtaleChart.structureSheaf f N k).obj.obj (op W)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The canonical map
`Γ(W, 𝒪_W)[0] → RΓ(W, 𝒪_fac) → RΓ(W, 𝒪_P)`. -/
@[expose] def sectionsCompletionMap (W : EtaleChart f N k) :
    DerivedCategory.Plus.Q.obj (inDegreeZero (ringSections W)) ⟶
      (derivedSectionsOver W).obj (completedStructure f N k) :=
  DerivedCategory.Plus.Q.map (mapDegreeZero (sectionsOver W) (EtaleChart.structureSheaf f N k)) ≫
    (sectionsOver W).rightDerivedFunctorPlusUnit.app _ ≫
      (derivedSectionsOver W).map (structureCompletionMap f N k)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The module `lim_m Γ(W, 𝒪_W) / I ^ m`. -/
@[expose] def adicSections (W : EtaleChart f N k) : ModuleCat.{u} A :=
  adicModule G.I (ringSections W)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The canonical map
`Γ(W, 𝒪_W)[0] → (lim_m Γ(W, 𝒪_W) / I ^ m)[0]`. -/
@[expose] def toAdicSections (W : EtaleChart f N k) :
    inDegreeZero (ringSections W) ⟶ inDegreeZero (adicSections W) :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).map
    (toAdicModule G.I (ringSections W)))

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. Clause c2 ("given by `lim_m Γ(W, 𝒪_W) / I ^ m`"). Let
`X` be smooth over `A₀ = A / I` and let `W` be any affine object of `𝒫_fac(X/A)`. There is exactly
one isomorphism in `D⁺(A)` between `(lim_m Γ(W, 𝒪_W) / I ^ m)[0]` and the derived sections
`RΓ(W, 𝒪_P)` of `𝒪_P = LΛ_I 𝒪_fac` that is compatible with the canonical maps from
`Γ(W, 𝒪_W)[0]` to both sides. -/
theorem derivedSections_eq_adicSections [Smooth f] (W : EtaleChart f N k) :
    ∃! e : DerivedCategory.Plus.Q.obj (inDegreeZero (adicSections W)) ≅
        (derivedSectionsOver W).obj (completedStructure f N k),
      DerivedCategory.Plus.Q.map (toAdicSections W) ≫ e.hom = sectionsCompletionMap W := by
  exact affineSections G.I (generator N) (generator_spec N).1 (EtaleChart.structureSheaf f N k)
    (fun V => Foundations.ChartSite.structureSheaf_rightAcyclic (levelFunctor f N k) V.unop)
    (fun V n => Foundations.ChartSite.kernel_mul_structureSheaf_rightAcyclic
      (levelFunctor f N k) V.unop (generator N ^ n))
    (fun V => affineBound V) (op W)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. Clause c1 ("concentrated in degree zero"). For `X`
smooth over `A₀` and every affine object `W` of `𝒫_fac(X/A)` the cohomology modules `Hⁱ(RΓ(W, 𝒪_P))`
of `𝒪_P = LΛ_I 𝒪_fac` vanish for `i ≠ 0`. Deduced from clause c2. -/
theorem derivedSections_concentrated [Smooth f] (W : EtaleChart f N k) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) i).obj
      ((derivedSectionsOver W).obj (completedStructure f N k))) := by
  obtain ⟨e, -⟩ := (derivedSections_eq_adicSections W).exists
  refine IsZero.of_iso ?_ ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) i).mapIso
    (e.symm ≪≫ qSingleIso (adicSections W)))
  rcases lt_or_gt_of_ne hi with h | h
  · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i h
  · exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 i h

end Site

/- Restrict the completed-base quotients to the original ring. The unit is
invertible on each cokernel since that sheaf is killed by a power of the
generator. This identifies the ordinary limits compatibly with the unit. -/
section
open Dualizing.PowerTorsionBaseChange
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C]
variable (J : GrothendieckTopology C)
attribute [local instance 2000] instHasSheafifyModule
variable [J.HasSheafCompose (ModuleCat.restrictScalars.{u} (algebraMap R S))]

-- On a sheaf annihilated by a scalar, extension-restriction does not change the sheaf.
private theorem torsion_sheaf_base_unit (a : R) (hflat : Module.Flat R S)
    (hq : Function.Bijective (Ideal.quotientMap ((Ideal.span {a}).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map))
    (M : Sheaf J (ModuleCat.{u} R)) (hm : a • 𝟙 M = 0) :
    IsIso ((extendScalarsSheafAdj.{0} J R S (algebraMap R S)).unit.app M) := by
  let φ := algebraMap R S
  let P := M.obj ⋙ ModuleCat.extendScalars φ
  let t := (Adjunction.whiskerRight Cᵒᵖ (ModuleCat.extendRestrictScalarsAdj.{u} φ)).unit.app M.obj
  have hi : IsIso t := by
    apply (NatTrans.isIso_iff_isIso_app t).mpr
    intro W
    refine extendRestrictScalars_unit_isIso_of_powerTorsion.{u,u,u} R S _ hflat hq
      (M.obj.obj W) ?_
    intro x
    refine ⟨1, by decide, fun r hr => ?_⟩
    rw [pow_one, Ideal.mem_span_singleton] at hr
    obtain ⟨b,rfl⟩ := hr
    rw [mul_smul]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun g : M ⟶ M => g.hom) hm) W)
      (b • x)
  have hp : Presheaf.IsSheaf J P := by
    apply Presheaf.isSheaf_of_isSheaf_comp J P (forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u})
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u})
    have h := (Presheaf.isSheaf_of_iso_iff (asIso t)).mp M.property
    exact Presheaf.isSheaf_comp_of_isSheaf J _ (forget (ModuleCat.{u} R)) h
  have ht : IsIso (toSheafify J P) := isIso_toSheafify J hp
  refine (isIso_iff_of_reflects_iso _ (sheafToPresheaf J (ModuleCat.{u} R))).mp ?_
  show IsIso ((extendScalarsSheafAdj.{0} J R S φ).unit.app M).hom
  rw [extendScalarsSheafAdj_unit_app_val]
  exact inferInstanceAs (IsIso (t ≫ Functor.whiskerRight (toSheafify J P)
    (ModuleCat.restrictScalars φ)))
end

section
variable {R S : Type u} [CommRing R] [CommRing S]
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear R C] [Linear S D]
private theorem ssu_adjScalar {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (a : R) (b : S) (hs : ∀ Y, G.map (b • 𝟙 Y) = a • 𝟙 (G.obj Y)) (X : C) :
    F.map (a • 𝟙 X) = b • 𝟙 (F.obj X) := by
  apply (adj.homEquiv X (F.obj X)).injective
  have hn := adj.homEquiv_naturality_left (a • 𝟙 X) (𝟙 (F.obj X))
  rw [Category.comp_id, Linear.smul_comp, Category.id_comp] at hn
  rw [hn, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hs,
    G.map_id, Linear.comp_smul]

end

section QuotientComparison
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private theorem quotientBaseChange {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    [F.Additive] [PreservesFiniteColimits F] {M : C}
    (a : M ⟶ M) (b : F.obj M ⟶ F.obj M) (hb : F.map a = b)
    (h : IsIso (adj.unit.app (cokernel a))) :
    ∃ e : cokernel a ≅ U.obj (cokernel b),
      cokernel.π a ≫ e.hom = adj.unit.app M ≫ U.map (cokernel.π b) := by
  subst b
  let j := asIso (cokernelComparison a F)
  refine ⟨asIso (adj.unit.app (cokernel a)) ≪≫ U.mapIso j.symm, ?_⟩
  have hj : F.map (cokernel.π a) ≫ j.inv = cokernel.π (F.map a) :=
    (congrArg (· ≫ j.inv) (π_comp_cokernelComparison a F).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) j.hom_inv_id).trans (Category.comp_id _)))
  have hn : cokernel.π a ≫ adj.unit.app (cokernel a) =
      adj.unit.app M ≫ U.map (F.map (cokernel.π a)) := adj.unit.naturality _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.map j.inv) hn).trans
    ((Category.assoc _ _ _).trans (congrArg (adj.unit.app M ≫ ·)
      ((U.map_comp _ _).symm.trans (congrArg U.map hj)))))

private theorem quotientTowerIso {R : Type*} [CommRing R] [Linear R C]
    (x : R) (M : C) {T : ℕᵒᵖ ⥤ C} (c : Cone T) (i : M ⟶ c.pt)
    (h : ∀ n : ℕ, ∃ e : cokernel (x ^ n • 𝟙 M) ≅ T.obj (op n),
      cokernel.π (x ^ n • 𝟙 M) ≫ e.hom = i ≫ c.π.app (op n)) :
    let m := powerTowerMap x M
    ∃ e : cokernel m ≅ T, ∀ n, (cokernel.π m).app n ≫ e.hom.app n = i ≫ c.π.app n := by
  intro m
  let q := cokernel.π m
  let P := fun n => (evaluation ℕᵒᵖ C).obj n
  choose e he using h
  let a (n : ℕᵒᵖ) : (cokernel m).obj n ≅ T.obj n :=
    (asIso (cokernelComparison m (P n))).symm ≪≫ e n.unop
  have ha (n : ℕᵒᵖ) : q.app n ≫ (a n).hom = i ≫ c.π.app n := by
    let j := asIso (cokernelComparison m (P n))
    have hj : cokernel.π (x ^ n.unop • 𝟙 M) ≫ j.hom = q.app n :=
      π_comp_cokernelComparison m (P n)
    exact (congrArg (· ≫ (a n).hom) hj.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (cokernel.π (x ^ n.unop • 𝟙 M) ≫ ·)
        (j.hom_inv_id_assoc (e n.unop).hom)).trans (he n.unop)))
  refine ⟨NatIso.ofComponents a ?_, ha⟩
  intro n k f
  have : Epi (q.app n) := inferInstanceAs (Epi ((P n).map (cokernel.π m)))
  apply (cancel_epi (q.app n)).mp
  have hq : q.app n ≫ (cokernel m).map f = q.app k :=
    (q.naturality f).symm.trans (Category.id_comp _)
  rw [← Category.assoc, hq, ha, ← Category.assoc, ha, Category.assoc, c.w]

private theorem limitConeIso {T T' : ℕᵒᵖ ⥤ C} [HasLimit T] [HasLimit T']
    {M : C} (q : (Functor.const ℕᵒᵖ).obj M ⟶ T) {c : Cone T'} (hc : IsLimit c)
    (i : M ⟶ c.pt) (a : T ≅ T') (ha : ∀ n, q.app n ≫ a.hom.app n = i ≫ c.π.app n) :
    ∃ b : limit T ≅ c.pt, limit.lift T (Cone.mk M q) ≫ b.hom = i := by
  let b := IsLimit.conePointUniqueUpToIso (limit.isLimit T') hc
  refine ⟨HasLimit.isoOfNatIso a ≪≫ b, hc.hom_ext fun n => ?_⟩
  have hb : b.hom ≫ c.π.app n = limit.π T' n :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ _
  rw [Iso.trans_hom, Category.assoc, Category.assoc, hb, HasLimit.isoOfNatIso_hom_π,
    limit.lift_π_assoc]
  exact ha n
end QuotientComparison

section Uniqueness
variable {C : Type*} [Category* C]

private theorem cancelTransport {M P Y : C} {u : M ⟶ P} {v : M ⟶ Y}
    (j : P ≅ Y) (hj : u ≫ j.hom = v) (hu : Function.Injective (fun g : P ⟶ P => u ≫ g)) :
    Function.Injective (fun g : Y ⟶ Y => v ≫ g) := by
  intro a b h
  apply (cancel_epi j.hom).mp
  apply (cancel_mono j.inv).mp
  apply hu
  dsimp only at h ⊢
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, hj, h]

variable [Abelian C]

private theorem uniqueStructure {M P Y : C} {Z : DerivedCategory.Plus C}
    (u : DerivedCategory.Plus.Q.obj (inDegreeZero M) ⟶ Z) (i : M ⟶ P) (v : M ⟶ Y)
    (e : Z ≅ DerivedCategory.Plus.Q.obj (inDegreeZero P))
    (he : u ≫ e.hom = DerivedCategory.Plus.Q.map (singleMap i))
    (b : P ≅ Y) (hb : i ≫ b.hom = v) (hi : Function.Injective (fun g : P ⟶ P => i ≫ g)) :
    ∃! a : Z ≅ DerivedCategory.Plus.Q.obj (inDegreeZero Y),
      u ≫ a.hom = DerivedCategory.Plus.Q.map (singleMap v) := by
  let F := degreeZero C
  let a := e ≪≫ F.mapIso b
  have h : u ≫ a.hom = F.map v :=
    (Category.assoc u e.hom (F.map b.hom)).symm.trans
      ((congrArg (· ≫ F.map b.hom) he).trans
        ((F.map_comp i b.hom).symm.trans (congrArg F.map hb)))
  refine ⟨a, h, fun a' ha' => Iso.ext ?_⟩
  apply (cancel_epi e.inv).mp
  apply single_cancel i hi (F.mapIso b)
  have hc (w : Z ⟶ F.obj Y) :
      DerivedCategory.Plus.Q.map (singleMap i) ≫ e.inv ≫ w = u ≫ w :=
    (congrArg (· ≫ e.inv ≫ w) he.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (u ≫ ·) (e.hom_inv_id_assoc w)))
  exact (hc a'.hom).trans ((ha'.trans h.symm).trans (hc a.hom).symm)
end Uniqueness

section Structure
attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf
variable {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C] {R : Type u} [CommRing R]
    {J : GrothendieckTopology C}
variable [EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{u} R))]

private theorem structureIso (I : Ideal R) (x : R) (hx : I = Ideal.span {x})
    (M : Sheaf J (ModuleCat.{u} R))
    (ho : ∀ W : Cᵒᵖ, ((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{u}).rightAcyclic M)
    (ha : ∀ (W : Cᵒᵖ) (n : ℕ), ((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{u}).rightAcyclic (kernel (x ^ n • 𝟙 M)))
    (hb : ∀ W : Cᵒᵖ, ∃ r : ℕ, ∀ n : ℕ, ∀ y : M.obj.obj W, x ^ n • y = 0 → x ^ r • y = 0)
    {T' : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{u} R)} {c : Cone T'} (hc : IsLimit c)
    (v : M ⟶ c.pt)
    (hv : ∀ n : ℕ, ∃ e : cokernel (x ^ n • 𝟙 M) ≅ T'.obj (op n),
      cokernel.π (x ^ n • 𝟙 M) ≫ e.hom = v ≫ c.π.app (op n)) :
    ∃! a : principalCompletion x M ≅ DerivedCategory.Plus.Q.obj (inDegreeZero c.pt),
      principalCompletionUnit x M ≫ a.hom = DerivedCategory.Plus.Q.map (singleMap v) := by
  let m := powerTowerMap x M
  let T := cokernel m
  let q := cokernel.π m
  let i := limit.lift T (Cone.mk M q)
  obtain ⟨hk,h0⟩ := kernelTower x M ha hb
  obtain ⟨ht,_⟩ := quotientTowerAcyclic x M ho ha
  obtain ⟨e, he⟩ := principalIso x M q (cokernel.condition m) (cokernelIsCokernel m) hk h0 ht
  have hI : I.FG := hx.symm ▸ Submodule.fg_span_singleton x
  obtain ⟨a,ha'⟩ := quotientTowerIso x M c v hv
  obtain ⟨b,hb'⟩ := limitConeIso q hc v a ha'
  refine uniqueStructure _ i v e he b hb' ?_
  intro g g' h
  refine Sheaf.hom_ext (NatTrans.ext (funext fun W => ?_))
  let E := sheafToPresheaf J (ModuleCat.{u} R) ⋙ (evaluation _ _).obj W
  obtain ⟨d,hd⟩ := sectionsAdicIso I x hx M ho ha W
  have hi : Function.Injective (fun a : E.obj (limit T) ⟶ E.obj (limit T) => E.map i ≫ a) :=
    cancelTransport d hd (completion_dense_inj I _ hI)
  exact @hi (E.map g) (E.map g')
    ((E.map_comp i g).symm.trans ((congrArg E.map h).trans (E.map_comp i g')))
end Structure

section BaseCompletion
attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)
local notation "S" => AdicCompletion G.I A
local notation "φ" => algebraMap A S
local notation "h" => generator N
local notation "O" => EtaleChart.structureSheaf f N k
local notation "B" => baseSheaf f N k
local notation "𝒥" => EtaleChart.topology f N k

private theorem ssu_cokerKilled {R : Type*} [CommRing R] {C : Type*} [Category* C]
    [Abelian C] [Linear R C] (a : R) (M : C) :
    a • 𝟙 (cokernel (a • 𝟙 M)) = 0 := by
  rw [← cancel_epi (cokernel.π (a • 𝟙 M)), Linear.comp_smul, Category.comp_id, comp_zero]
  simpa only [Linear.smul_comp, Category.id_comp] using cokernel.condition (a • 𝟙 M)

private theorem ssu_mul (n : ℕ) :
    (extendScalarsSheaf.{0} 𝒥 A S φ).map (h ^ n • 𝟙 O) = hPowMul f N k n B := by
  exact ssu_adjScalar (baseChangeAdj f N k) (h ^ n) (φ h ^ n)
    (fun Y => by rw [← map_pow]; rfl) O

private theorem levelIso (n : ℕ) :
    ∃ e : cokernel (h ^ n • 𝟙 O) ≅ (restrictSheaf f N k).obj (quotientSheaf f N k n),
      cokernel.π (h ^ n • 𝟙 O) ≫ e.hom =
        completionSheafMap f N k ≫ (restrictSheaf f N k).map (completedProjection f N k n) := by
  have := N.noetherian
  have hf := AdicCompletion.flat_of_isNoetherian (R := A) G.I
  have hq : Function.Bijective (Ideal.quotientMap ((Ideal.span {h ^ n}).map φ) φ
      Ideal.le_comap_map) := by
    rw [← Ideal.span_singleton_pow, ← (generator_spec N).1]
    exact quotientMap_pow_bijective_of_flat _
      (AdicCompletion.quotientMap_bijective _ (CompletedSupplements.prismFg_I G)) n
  have hi : IsIso ((baseChangeAdj f N k).unit.app (cokernel (h ^ n • 𝟙 O))) :=
    torsion_sheaf_base_unit 𝒥 _ hf hq _ (ssu_cokerKilled _ _)
  have := (baseChangeAdj f N k).isLeftAdjoint
  have : (extendScalarsSheaf.{0} 𝒥 A S φ).Additive :=
    (baseChangeAdj f N k).left_adjoint_additive
  obtain ⟨e,he⟩ := quotientBaseChange (baseChangeAdj f N k) _ _ (ssu_mul f N k n) hi
  refine ⟨e, he.trans ?_⟩
  let U := restrictSheaf f N k
  have hp : U.map (baseCompletionMap f N k) ≫ U.map (completedProjection f N k n) =
      U.map (quotientProjection f N k n) :=
    (U.map_comp _ _).symm.trans (congrArg U.map (baseCompletionMap_completedProjection f N k n))
  exact (congrArg ((baseChangeAdj f N k).unit.app O ≫ ·) hp.symm).trans (Category.assoc _ _ _).symm

end BaseCompletion

section LimitAlong

variable {I J K M : Type*} [Category* I] [Category* J] [Category* K] [Category* M]
  [HasLimitsOfShape J M] [HasLimitsOfShape (K × J) M]

/-- A natural family of maps `F (i, j) → F' (i, (k, j))` induces maps
`lim_j F (i, j) → lim_{(k, j)} F' (i, (k, j))`, natural in `i`. -/
@[expose] def limitAlong {F : I × J ⥤ M} {F' : I × (K × J) ⥤ M}
    (ν : (𝟭 I).prod (CategoryTheory.Prod.snd K J) ⋙ F ⟶ F') :
    Functor.curry.obj F ⋙ lim ⟶ Functor.curry.obj F' ⋙ lim where
  app i := limit.lift ((Functor.curry.obj F').obj i)
    (Cone.mk (limit ((Functor.curry.obj F).obj i))
      { app := fun j => limit.π ((Functor.curry.obj F).obj i) j.2 ≫ ν.app (i, j)
        naturality := fun j j' g => by
          have h := ν.naturality (X := (i, j)) (Y := (i, j')) (𝟙 i, g)
          have h' := limit.w ((Functor.curry.obj F).obj i) g.2
          dsimp at h h' ⊢
          rw [Category.id_comp, Category.assoc, ← h, ← Category.assoc, h'] })
  naturality i i' g := by
    refine limit.hom_ext fun j => ?_
    have h := ν.naturality (X := (i, j)) (Y := (i', j)) (g, 𝟙 j)
    dsimp at h
    simp [h]

/-- Characterizing lemma for `limitAlong` on the projections of the limits. -/
theorem limitAlong_π {F : I × J ⥤ M} {F' : I × (K × J) ⥤ M}
    (ν : (𝟭 I).prod (CategoryTheory.Prod.snd K J) ⋙ F ⟶ F') (i : I) (j : K × J) :
    (limitAlong ν).app i ≫ limit.π ((Functor.curry.obj F').obj i) j =
      limit.π ((Functor.curry.obj F).obj i) j.2 ≫ ν.app (i, j) :=
  limit.lift_π _ _

end LimitAlong

section Charts

open Masullo.PartII.Chapter2

/-- The quotient `B / I ^ m B` of an `A`-algebra `B`. -/
@[expose] def reduceAlgebra (I : Ideal A) (m : ℕ) (B : CommAlgCat.{u} A) : CommAlgCat.{u} A :=
  CommAlgCat.of A (B ⧸ (I ^ m).map (algebraMap A B))

/-- A map of `A`-algebras sends `I ^ m B` into `I ^ n B'` for `n ≤ m`. -/
theorem map_pow_le_comap (I : Ideal A) {m n : ℕ} (h : n ≤ m) {B B' : CommAlgCat.{u} A}
    (g : B ⟶ B') : (I ^ m).map (algebraMap A B) ≤
      ((I ^ n).map (algebraMap A B')).comap g.hom := by
  refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
  rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes]
  exact Ideal.mem_map_of_mem _ (Ideal.pow_le_pow_right h ha)

/-- The map `B / I ^ m B → B' / I ^ n B'` induced by a map of `A`-algebras, for `n ≤ m`. -/
@[expose] def reduceAlgebraMap (I : Ideal A) {m n : ℕ} (h : n ≤ m) {B B' : CommAlgCat.{u} A}
    (g : B ⟶ B') : reduceAlgebra I m B ⟶ reduceAlgebra I n B' :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _ g.hom (map_pow_le_comap I h g))

/-- Characterizing lemma for `reduceAlgebraMap` on classes. -/
theorem reduceAlgebraMap_mk (I : Ideal A) {m n : ℕ} (h : n ≤ m) {B B' : CommAlgCat.{u} A}
    (g : B ⟶ B') (x : B) : (reduceAlgebraMap I h g).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (g.hom x) := by rfl

variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup), Equation (II.3.3.2.3). The rings
`B^{m,r}_{U,V,a} = B^a_{U,V,r} / I ^ m`, for all `m, r ≥ 1`, functorially in `(U, V)`, `[a]` and the
pair `(m, r)`. Here `B^a_{U,V,r} = F^a_{U,V} / G_r` are the rings of the uncompleted site
(`levelFunctor`). -/
@[expose] def reducedLevelFunctor :
    (Chart f × SimplexCategory) × (ℕ+ᵒᵈ × ℕ+ᵒᵈ) ⥤ CommAlgCat.{u} A where
  obj i := reduceAlgebra G.I (OrderDual.ofDual i.2.1 : ℕ+) ((levelFunctor f N k).obj (i.1, i.2.2))
  map {i j} g := reduceAlgebraMap G.I (PNat.coe_le_coe _ _ |>.mpr (leOfHom g.2.1))
    ((levelFunctor f N k).map (X := (i.1, i.2.2)) (Y := (j.1, j.2.2)) (g.1, g.2.2))
  map_id i := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine (reduceAlgebraMap_mk _ _ _ x).trans (congrArg _ ?_)
    exact ConcreteCategory.congr_hom ((levelFunctor f N k).map_id (i.1, i.2.2)) x
  map_comp {i j l} g h := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine (reduceAlgebraMap_mk _ _ _ x).trans (congrArg _ ?_)
    exact ConcreteCategory.congr_hom ((levelFunctor f N k).map_comp
      (X := (i.1, i.2.2)) (Y := (j.1, j.2.2)) (Z := (l.1, l.2.2)) (g.1, g.2.2) (h.1, h.2.2)) x

/-- The `A`-modules underlying the rings `B^{m,r}_{U,V,a}`. -/
@[expose] def reducedLevelModules :
    (Chart f × SimplexCategory) × (ℕ+ᵒᵈ × ℕ+ᵒᵈ) ⥤ ModuleCat.{u} A :=
  Foundations.ChartSite.levelModules (reducedLevelFunctor f N k)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup), Equation (II.3.3.2.3). The cosimplicial
modules `ℰ^a_{U,V} = lim_{m,r} B^{m,r}_{U,V,a}`, functorially in `(U, V)`. -/
@[expose] def completedChartLevels : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A) :=
  Functor.curry.obj (Functor.curry.obj (reducedLevelModules f N k) ⋙ lim)

/-- The projection `ℰ^a_{U,V} → B^{m,r}_{U,V,a}`. -/
@[expose] def chartProjection (C : Chart f) (a : SimplexCategory) (m r : ℕ+) :
    ((completedChartLevels f N k).obj C).obj a ⟶
      (reducedLevelModules f N k).obj ((C, a), (OrderDual.toDual m, OrderDual.toDual r)) :=
  limit.π ((Functor.curry.obj (reducedLevelModules f N k)).obj (C, a))
    (OrderDual.toDual m, OrderDual.toDual r)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. The diagram of complexes `(U, V) ↦ Tot(ℰ^•_{U,V})`,
placed in nonnegative degrees. `Tot` is the complex of normalized cochains (`normalizedCochains`),
as for the uncompleted charts. -/
@[expose] def completedCechDiagram : CochainComplex.Plus (Chart f ⥤ ModuleCat.{u} A) :=
  ⟨(normalizedCochains (completedChartLevels f N k)).extend ComplexShape.embeddingUpNat,
    0, inferInstance⟩

/-- The quotient maps `B^a_{U,V,r} → B^{m,r}_{U,V,a}`, naturally in all the indices. -/
@[expose] def reductionNat :
    (Functor.prod (𝟭 (Chart f × SimplexCategory)) (CategoryTheory.Prod.snd ℕ+ᵒᵈ ℕ+ᵒᵈ)) ⋙
      levelModules f N k ⟶ reducedLevelModules f N k where
  app i := ModuleCat.ofHom (Ideal.Quotient.mkₐ A ((G.I ^ ((OrderDual.ofDual i.2.1 : ℕ+) : ℕ)).map
    (algebraMap A ((levelFunctor f N k).obj (i.1, i.2.2))))).toLinearMap
  naturality i j g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rfl

/-- The maps `D^a_{U,V} = lim_r B^a_{U,V,r} → lim_{m,r} B^{m,r}_{U,V,a} = ℰ^a_{U,V}`. -/
@[expose] def levelCompletion :
    Functor.curry.obj (levelModules f N k) ⋙ lim ⟶
      Functor.curry.obj (reducedLevelModules f N k) ⋙ lim :=
  limitAlong (reductionNat f N k)

/-- The component at `(m, r)` of `D^a_{U,V} → ℰ^a_{U,V}` is the projection to `B^a_{U,V,r}` followed
by reduction modulo `I ^ m`. -/
theorem levelCompletion_projection (C : Chart f) (a : SimplexCategory) (m r : ℕ+) :
    (levelCompletion f N k).app (C, a) ≫ chartProjection f N k C a m r =
      limit.π ((Functor.curry.obj (levelModules f N k)).obj (C, a)) (OrderDual.toDual r) ≫
        (reductionNat f N k).app ((C, a), (OrderDual.toDual m, OrderDual.toDual r)) :=
  limitAlong_π (reductionNat f N k) (C, a) (OrderDual.toDual m, OrderDual.toDual r)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The map `D^•_{U,V} → ℰ^•_{U,V}` of
cosimplicial modules, functorially in `(U, V)`. -/
@[expose] def completedLevelsMap : completedLevels f N k ⟶ completedChartLevels f N k :=
  Functor.curry.map (levelCompletion f N k)

/-- The differential of `normalizedCochains` is the alternating sum of the cofaces. -/
theorem normalizedCochains_d_apply {D : Type*} [Category* D]
    (F : D ⥤ CosimplicialObject (ModuleCat.{u} A)) (a : ℕ) (C : D)
    (x : Foundations.ChartSite.cosimplicialNormSubmodule (F.obj C) a) :
    (show Foundations.ChartSite.cosimplicialNormSubmodule (F.obj C) (a + 1) from
      (((normalizedCochains F).d a (a + 1)).app C).hom x).val =
      Foundations.ChartSite.cosimplicialCofaceSum (F.obj C) a x.val := by
  dsimp only [normalizedCochains, Foundations.ChartSite.normalizedCochains, CochainComplex.of]
  rw [CochainComplex.of_d]
  rfl

/-- Functoriality of the totalization by normalized cochains. -/
@[expose] def normalizedCochainsMap {D : Type*} [Category* D]
    {F F' : D ⥤ CosimplicialObject (ModuleCat.{u} A)} (φ : F ⟶ F') :
    normalizedCochains F ⟶ normalizedCochains F' where
  f a :=
    { app := fun C => ModuleCat.ofHom (((φ.app C).app (.mk a)).hom.restrict
        (normMap_mem (φ.app C) a))
      naturality := fun C C' g => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g) (.mk a)) x.val)) }
  comm' a b h := by
    obtain rfl : a + 1 = b := h
    refine NatTrans.ext (funext fun C => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext ?_))
    refine (normalizedCochains_d_apply F' a C _).trans ?_
    refine Eq.trans ?_ (congrArg ((φ.app C).app (.mk (a + 1)))
      (normalizedCochains_d_apply F a C x)).symm
    exact (normMap_cofaceSum (φ.app C) a x.val).symm

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The maps `Tot(D^•_{U,V}) → Tot(ℰ^•_{U,V})`,
functorially in `(U, V)`. -/
@[expose] def cechCompletionMap : cechDiagram f N k ⟶ completedCechDiagram f N k :=
  ObjectProperty.homMk (HomologicalComplex.extendMap
    (normalizedCochainsMap (completedLevelsMap f N k)) ComplexShape.embeddingUpNat)

section Comparison

-- The first two factors of the completion unit identify M with the derived
-- limit of its constant tower. The remaining factor is the Koszul inclusion.
private theorem principalTests {R : Type u} [CommRing R] {C : Type*} [Category* C] [Abelian C]
    [Linear R C] [EnoughInjectives C] [HasLimitsOfShape ℕᵒᵖ C] [EnoughInjectives (ℕᵒᵖ ⥤ C)]
    (x : R) (M : C) (ha : lim.rightAcyclic ((Functor.const ℕᵒᵖ).obj M)) :
    CompletionTests x (principalCompletionUnit x M).hom := by
  let F := lim (J := ℕᵒᵖ) (C := C)
  let T := (Functor.const ℕᵒᵖ).obj M
  let d := limit.lift T (Cone.mk M (𝟙 _))
  have hd : IsIso d := ((isLimitConstCone ℕᵒᵖ M).conePointUniqueUpToIso
    (limit.isLimit T)).isIso_hom
  have hc : IsIso (DerivedCategory.Plus.Q.map (constantUnit M)) :=
    inferInstanceAs (IsIso ((DerivedCategory.Plus.singleFunctor C 0).map d))
  let u := DerivedCategory.Plus.Q.map (constantUnit M ≫ mapDegreeZero F T) ≫
    F.rightDerivedFunctorPlusUnit.app (inDegreeZero T)
  have hu : IsIso u := by
    dsimp only [u]
    rw [Functor.map_comp, Category.assoc]
    exact IsIso.comp_isIso' hc (degreeZeroUnit F T ha)
  let v := DerivedCategory.Plus.Q.map (koszulInclusion x M)
  have hv := CompletionTests.tower x M (powerTowerMap x M) (powerTowerMap_app x M) v
    (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (koszulMap x M))).mor₃
    (DerivedCategory.mappingCone_triangle_distinguished (koszulMap x M))
  have he : principalCompletionUnit x M = u ≫ F.rightDerivedFunctorPlus.map v :=
    (Category.assoc _ _ _).symm
  rw [he]
  exact hv.pre (DerivedCategory.Plus.ι.map u) (DerivedCategory.Plus.ι.map_isIso u)

section
attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf
variable {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C]
  {J : GrothendieckTopology C} {R : Type u} [CommRing R]

private theorem sheafTests [EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{u} R))]
    (x : R) (M : Sheaf J (ModuleCat.{u} R))
    (ho : ∀ W : Cᵒᵖ, ((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{u}).rightAcyclic M) :
    CompletionTests x (principalCompletionUnit x M).hom := by
  apply principalTests
  refine (ssu_acyclic _ ?_ (fun W _ => ho W)).1
  intro W
  exact ssu_diff (M := fun _ => M.obj.obj W) (fun _ x => x) (fun _ => Function.surjective_id)

private theorem globalTests (x : R) {P Q : DerivedCategory.Plus (Sheaf J (ModuleCat.{u} R))}
    (i : P ⟶ Q) (h : CompletionTests x i.hom) :
    CompletionTests x ((derivedGlobalSections R J).map i).hom := by
  let F := Functor.const Cᵒᵖ (C := ModuleCat.{u} R) ⋙ presheafToSheaf J _
  have : (sheafToPresheaf J (ModuleCat.{u} R)).Linear R := ⟨fun _ _ => rfl⟩
  have : (presheafToSheaf J (ModuleCat.{u} R)).Linear R := by
    rw [Functor.linear_iff]
    intro X r
    exact ssu_adjScalar (sheafificationAdjunction J _) r r
      (fun Y => by rw [Functor.map_smul, CategoryTheory.Functor.map_id]) X
  have : (Functor.const Cᵒᵖ (C := ModuleCat.{u} R)).Linear R := ⟨fun _ _ => rfl⟩
  let adj : F ⊣ globalSections R J :=
    (constLimAdj (J := Cᵒᵖ) (C := ModuleCat.{u} R)).comp (sheafificationAdjunction J _)
  have : F.Linear R := inferInstanceAs
    ((Functor.const Cᵒᵖ ⋙ presheafToSheaf J (ModuleCat.{u} R)).Linear R)
  exact CompletionTests.map adj x i h

private theorem limitTests (x : R) {P Q : DerivedCategory.Plus (C ⥤ ModuleCat.{u} R)}
    (i : P ⟶ Q) (h : CompletionTests x i.hom) :
    CompletionTests x ((derivedLimit R C).map i).hom := by
  have : (Functor.const C (C := ModuleCat.{u} R)).Linear R := ⟨fun _ _ => rfl⟩
  have : (Functor.const C (C := ModuleCat.{u} R)).Additive := ⟨by intros; rfl⟩
  exact CompletionTests.map (constLimAdj (J := C) (C := ModuleCat.{u} R)) x i h
end

private theorem siteTests :
    CompletionTests (generator N) (cohomologyCompletionMap f N k).hom :=
  globalTests _ (structureCompletionMap f N k)
    (sheafTests _ (EtaleChart.structureSheaf f N k)
      (fun W => Foundations.ChartSite.structureSheaf_rightAcyclic (levelFunctor f N k) W.unop))

private theorem reductionKernel (I : Ideal A) (h : A) (hI : I = Ideal.span {h})
    (B : CommAlgCat.{u} A) (m : ℕ) (z : B) :
    Ideal.Quotient.mk ((I ^ m).map (algebraMap A B)) z = 0 ↔ ∃ w : B, z = h ^ m • w := by
  rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.span_singleton_pow,
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  exact exists_congr fun w => Iff.of_eq
    (congrArg (fun t : B => z = t) (Algebra.smul_def (h ^ m) w)).symm

private theorem chartBound [Smooth f] (C : Chart f) (a : SimplexCategory) (r : ℕ+)
    (z : C.Level N k a.len r) (hz : generator N ^ (r.val + 1) • z = 0) :
    generator N ^ r.val • z = 0 := by
  rw [Algebra.smul_def, map_pow] at hz ⊢
  exact ssu_chart N k C a.len r _ z hz

private theorem levelComparison [Smooth f] (C : Chart f) (a : SimplexCategory) :
    ChartCompletion.LevelComparison (generator N) (((completedLevelsMap f N k).app C).app a) := by
  let D := (Functor.curry.obj (levelModules f N k)).obj (C, a)
  let E := (Functor.curry.obj (reducedLevelModules f N k)).obj (C, a)
  let q := fun m r : ℕ+ =>
    (reductionNat f N k).app ((C, a), (OrderDual.toDual m, OrderDual.toDual r))
  refine ChartCompletion.of_limits (generator N) D E ((levelCompletion f N k).app (C, a)) q
    (levelFunctor_surjectivePrecision f N k C a) ?_ ?_ (chartBound f N k C a) ?_
    (levelCompletion_projection f N k C a)
  · intro m r
    exact Ideal.Quotient.mk_surjective
      (I := (G.I ^ m.val).map (algebraMap A (C.Level N k a.len r)))
  · intro m r z
    exact reductionKernel G.I (generator N) (generator_spec N).1 (C.Level N k a.len r) m.val z
  · intro m r m' r' hm hr z
    rfl

private theorem chartTests [Smooth f] :
    CompletionTests (generator N) ((derivedLimit A (Chart f)).map
      (DerivedCategory.Plus.Q.map (cechCompletionMap f N k))).hom :=
  limitTests _ (DerivedCategory.Plus.Q.map (cechCompletionMap f N k))
    (ChartCompletion.normalized_tests (completedLevelsMap f N k) (generator N)
      (levelComparison f N k) (normalizedCochainsMap (completedLevelsMap f N k)) (fun _ _ => rfl))

end Comparison

/-- Paper: Complete Lemma II.3.3.3.1, p. 179, Equation (II.3.3.3.2). Clause c5, relative form. Let
`X` be smooth over `A₀`. Every identification `e₀` of `C_A^fac(X)` with `R lim_{(U,V)}
Tot(D^•_{U,V})` extends along the completion maps to exactly one isomorphism `C_A(X) ≃ R lim_{(U,V)}
Tot(ℰ^•_{U,V})`. The clause itself, without `e₀` as a hypothesis, is
`completedCohomology_iso_derivedLimit`. -/
theorem completedCohomology_comparison [Smooth f]
    (e₀ : siteCohomology f N k ≅
      (derivedLimit A (Chart f)).obj (DerivedCategory.Plus.Q.obj (cechDiagram f N k))) :
    ∃! e : completedCohomology f N k ≅
        (derivedLimit A (Chart f)).obj
          (DerivedCategory.Plus.Q.obj (completedCechDiagram f N k)),
      cohomologyCompletionMap f N k ≫ e.hom =
        e₀.hom ≫ (derivedLimit A (Chart f)).map
          (DerivedCategory.Plus.Q.map (cechCompletionMap f N k)) := by
  exact CompletionTests.compare (generator N) (cohomologyCompletionMap f N k)
    ((derivedLimit A (Chart f)).map (DerivedCategory.Plus.Q.map (cechCompletionMap f N k)))
    (siteTests f N k) (chartTests f N k) e₀

section
attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 ("In particular `𝒪_P = lim_m 𝒪_fac / I ^ m`"). The
derived completion `𝒪_P = LΛ_I 𝒪_fac` is the ordinary limit `completedSheaf` of the quotient
sheaves, placed in degree zero and regarded as a sheaf of `A`-modules. The isomorphism is the unique
one compatible with the maps from `𝒪_fac[0]`. This links `completedStructure` with the object of
`Masullo.PartII.Chapter3.Comparisons.UncompletedSiteCompletion`. -/
theorem structure_iso_completedSheaf [Smooth f] :
    ∃! e : completedStructure f N k ≅ DerivedCategory.Plus.Q.obj
        (inDegreeZero ((restrictSheaf f N k).obj (completedSheaf f N k))),
      structureCompletionMap f N k ≫ e.hom = DerivedCategory.Plus.Q.map (structureIncl f N k) := by
  have := (baseChangeAdj f N k).isRightAdjoint
  rw [structureIncl_def]
  exact structureIso G.I (generator N) (generator_spec N).1 (EtaleChart.structureSheaf f N k)
    (fun V => Foundations.ChartSite.structureSheaf_rightAcyclic (levelFunctor f N k) V.unop)
    (fun V n => Foundations.ChartSite.kernel_mul_structureSheaf_rightAcyclic
      (levelFunctor f N k) V.unop (generator N ^ n))
    (fun V => affineBound V)
    (isLimitOfPreserves (restrictSheaf f N k) (limit.isLimit (quotientTower f N k)))
    (completionSheafMap f N k) (levelIso f N k)
end

/-- Paper: Complete Lemma II.3.3.3.1, p. 179, Equation (II.3.3.3.2). Clause c5: `C_A(X) ≃ R
lim_{(U,V)} Tot(ℰ^•_{U,V})` with `ℰ^a_{U,V} = lim_{m,r} B^{m,r}_{U,V,a}`, for `X` smooth over `A₀`.
The isomorphism `e` is pinned as follows. The comparison `e₀` is that of Lemma II.2.1.2.1 for
`C_A^fac(X)` (`siteCohomology_iso_derivedLimit`): on ordinary global sections of `𝒪_fac` it is the
restriction `ν` to the rings `B^0_{U,V,r}`. The square formed by `e₀`, `e` and the two completion
maps `C_A^fac(X) → C_A(X)` and `R lim Tot(D^•_{U,V}) → R lim Tot(ℰ^•_{U,V})` commutes, and `e` is
the only isomorphism with this property. Deduced from `completedCohomology_comparison`. -/
theorem completedCohomology_iso_derivedLimit [Smooth f] :
    ∃ (ν : (globalSections A (EtaleChart.topology f N k)).mapCochainComplexPlus.obj
          (structureComplex f N k) ⟶
        (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj (cechDiagram f N k))
      (e₀ : siteCohomology f N k ≅
        (derivedLimit A (Chart f)).obj (DerivedCategory.Plus.Q.obj (cechDiagram f N k)))
      (e : completedCohomology f N k ≅
        (derivedLimit A (Chart f)).obj
          (DerivedCategory.Plus.Q.obj (completedCechDiagram f N k))),
      (∀ (C : Chart f) (r : ℕ+), ν.hom.f 0 ≫ cochainAt N k C r =
          sectionAt N k ((C, .mk 0), OrderDual.toDual r)) ∧
      (globalSections A (EtaleChart.topology f N k)).rightDerivedFunctorPlusUnit.app _ ≫ e₀.hom =
        DerivedCategory.Plus.Q.map ν ≫
          (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _ ∧
      cohomologyCompletionMap f N k ≫ e.hom =
        e₀.hom ≫ (derivedLimit A (Chart f)).map
          (DerivedCategory.Plus.Q.map (cechCompletionMap f N k)) ∧
      ∀ e' : completedCohomology f N k ≅ (derivedLimit A (Chart f)).obj
          (DerivedCategory.Plus.Q.obj (completedCechDiagram f N k)),
        cohomologyCompletionMap f N k ≫ e'.hom =
          e₀.hom ≫ (derivedLimit A (Chart f)).map
            (DerivedCategory.Plus.Q.map (cechCompletionMap f N k)) → e' = e := by
  obtain ⟨ν, e₀, h₁, h₂⟩ := siteCohomology_iso_derivedLimit f N k
  obtain ⟨e, he, hu⟩ := completedCohomology_comparison f N k e₀
  exact ⟨ν, e₀, e, h₁, h₂, he, hu⟩

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The map from `C_A^fac(X)` to the cohomology
`completedSiteCohomology` of the ordinary limit `lim_m 𝒪_fac / I ^ m`, regarded over `A`. -/
@[expose] def limitCompletionMap : siteCohomology f N k ⟶
    (ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion G.I A))).mapDerivedCategoryPlus.obj
      (completedSiteCohomology f N k) :=
  (derivedGlobalSections A (EtaleChart.topology f N k)).map
      (DerivedCategory.Plus.Q.map (structureIncl f N k)) ≫
    (derivedGlobalSections A (EtaleChart.topology f N k)).map
      (restrictSingleIso f N k (completedSheaf f N k)).hom ≫
    (derivedSectionsRestrict f N k).hom.app
      (DerivedCategory.Plus.Q.obj (inDegreeZero (completedSheaf f N k)))

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (consequence). `C_A(X) = RΓ(𝒫_fac(X/A), LΛ_I 𝒪_fac)`
agrees over `A` with `completedSiteCohomology`, compatibly with the maps from `C_A^fac(X)`. Deduced
from `structure_iso_completedSheaf`. -/
theorem completedCohomology_iso_completedSiteCohomology [Smooth f] :
    ∃ t : completedCohomology f N k ≅
        (ModuleCat.restrictScalars.{u}
          (algebraMap A (AdicCompletion G.I A))).mapDerivedCategoryPlus.obj
            (completedSiteCohomology f N k),
      cohomologyCompletionMap f N k ≫ t.hom = limitCompletionMap f N k := by
  obtain ⟨e, he⟩ := (structure_iso_completedSheaf f N k).exists
  refine ⟨(derivedGlobalSections A (EtaleChart.topology f N k)).mapIso
    (e ≪≫ restrictSingleIso f N k (completedSheaf f N k)) ≪≫
      (derivedSectionsRestrict f N k).app _, ?_⟩
  exact sw326_14_map_comp (derivedGlobalSections A (EtaleChart.topology f N k)) he _ _

/-- Paper: Complete Lemma II.3.3.3.1, p. 179, Equation (II.3.3.3.2). Clause c5 for the cohomology
`completedSiteCohomology` of the ordinary limit `lim_m 𝒪_fac / I ^ m`, regarded over `A`: it is
`R lim_{(U,V)} Tot(ℰ^•_{U,V})`, compatibly with the maps from `C_A^fac(X)` and with any given
identification `e₀` of `C_A^fac(X)`. Deduced from `completedCohomology_comparison` and
`completedCohomology_iso_completedSiteCohomology`. -/
theorem completedSiteCohomology_comparison [Smooth f]
    (e₀ : siteCohomology f N k ≅
      (derivedLimit A (Chart f)).obj (DerivedCategory.Plus.Q.obj (cechDiagram f N k))) :
    ∃ e : (ModuleCat.restrictScalars.{u}
          (algebraMap A (AdicCompletion G.I A))).mapDerivedCategoryPlus.obj
            (completedSiteCohomology f N k) ≅
        (derivedLimit A (Chart f)).obj
          (DerivedCategory.Plus.Q.obj (completedCechDiagram f N k)),
      limitCompletionMap f N k ≫ e.hom =
        e₀.hom ≫ (derivedLimit A (Chart f)).map
          (DerivedCategory.Plus.Q.map (cechCompletionMap f N k)) := by
  obtain ⟨e, he⟩ := (completedCohomology_comparison f N k e₀).exists
  obtain ⟨t, ht⟩ := completedCohomology_iso_completedSiteCohomology f N k
  refine ⟨t.symm ≪≫ e, ?_⟩
  rw [← ht, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, he]

end Charts

section Witness

open Polynomial TensorProduct

/-- The jet `q ↦ 1 + ε` of `ℤ[q]` at `q = 1`. -/
private def sw326_14_jet : Polynomial ℤ →+* DualNumber ℚ :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (1 + DualNumber.eps)

private theorem sw326_14_jet_gen :
    sw326_14_jet (Polynomial.X - Polynomial.C 1) = DualNumber.eps := by
  simp [sw326_14_jet]

private theorem sw326_14_jet_fst (a : Polynomial ℤ) :
    (sw326_14_jet a).fst = ((a.eval 1 : ℤ) : ℚ) := by
  have h : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp sw326_14_jet =
      (Int.castRingHom ℚ).comp (Polynomial.evalRingHom 1) := by
    refine Polynomial.ringHom_ext (fun n => ?_) ?_
    · simp [sw326_14_jet]
    · simp [sw326_14_jet]
  exact RingHom.congr_fun h a

private theorem sw326_14_square {x y : DualNumber ℚ} (hx : x.fst = 0) (hy : y.fst = 0) :
    x * y = 0 := by
  ext <;> simp [hx, hy]

variable {G : AllOrders.Prism (Polynomial ℤ)} {X : Scheme.{0}}
  {f : X ⟶ Spec (CommRingCat.of (Polynomial ℤ ⧸ G.I))}

private theorem sw326_14_level_lift {A : Type u} [CommRing A] {G : AllOrders.Prism A}
    (N : AllOrders.Normalized G) (k : AllOrders.Choice) {σ : Type v}
    {K : Ideal (MvPolynomial σ A)} (hi : G.I.map (algebraMap A (MvPolynomial σ A)) ≤ K)
    {T : Type w} [CommRing T] [Algebra ℚ T] (φ : MvPolynomial σ A →+* T) (r : ℕ+)
    (hK : ∀ x ∈ K ^ r.val, φ x = 0) :
    ∃ ψ : (AllOrders.adams N σ k K ⧸ N.factorialLevel k hi r) →+* T, ∀ a : A,
      ψ (algebraMap A _ a) = φ (MvPolynomial.C a) := by
  let χ : ℚ ⊗[ℤ] (MvPolynomial σ A ⧸ K ^ r.val) →ₐ[ℤ] T :=
    Algebra.TensorProduct.lift ((algebraMap ℚ T).toIntAlgHom)
      (Ideal.Quotient.lift (K ^ r.val) φ hK).toIntAlgHom (fun _ _ => Commute.all _ _)
  have hχ (x : MvPolynomial σ A) : χ (AllOrders.rationalJet K r x) = φ x := by
    rw [AllOrders.rationalJet_apply]
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, one_mul]
    rfl
  let η : AllOrders.adams N σ k K →+* T := χ.toRingHom.comp
    ((N.evaluateJet hi r).comp (AllOrders.adams N σ k K).val.toRingHom)
  have hη : ∀ z ∈ N.factorialLevel k hi r, η z = 0 := by
    intro z hz
    rw [AllOrders.Normalized.factorialLevel_def] at hz
    have h := (N.mem_orderIdeal_iff k hi r z).mp (Ideal.mul_le_right hz)
    exact (congrArg χ h).trans (map_zero χ)
  refine ⟨Ideal.Quotient.lift _ η hη, fun a => ?_⟩
  have h₁ : η (algebraMap (MvPolynomial σ A) _ (MvPolynomial.C a)) = φ (MvPolynomial.C a) :=
    (congrArg χ (N.evaluateJet_algebraMap hi r (MvPolynomial.C a))).trans (hχ _)
  exact h₁

private theorem sw326_14_chart_jet (N : AllOrders.Normalized G) (k : AllOrders.Choice)
    (D : Chart f) (ρ : D.U.left.unop →+* ℤ)
    (hρ : ∀ a : Polynomial ℤ, ρ (chartScalars f D.U (Ideal.Quotient.mk G.I a)) = a.eval 1) :
    ∃ ψ : D.Level N k 0 2 →+* DualNumber ℚ, ∀ a : Polynomial ℤ,
      ψ (algebraMap (Polynomial ℤ) (D.Level N k 0 2) a) = sw326_14_jet a := by
  let φ : MvPolynomial (D.Variables 0) (Polynomial ℤ) →+* DualNumber ℚ :=
    MvPolynomial.eval₂Hom sw326_14_jet (fun i => ((ρ i.2.val : ℤ) : DualNumber ℚ))
  have hφ (x) : (φ x).fst = ((ρ (D.evaluation 0 x) : ℤ) : ℚ) := by
    have h : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp φ =
        ((Int.castRingHom ℚ).comp ρ).comp (D.evaluation 0) := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · have h₁ : φ (MvPolynomial.C a) = sw326_14_jet a := MvPolynomial.eval₂Hom_C _ _ _
        have h₂ : D.evaluation 0 (MvPolynomial.C a) =
            chartScalars f D.U (Ideal.Quotient.mk G.I a) := MvPolynomial.eval₂Hom_C _ _ _
        change (φ (MvPolynomial.C a)).fst = ((ρ (D.evaluation 0 (MvPolynomial.C a)) : ℤ) : ℚ)
        rw [h₁, h₂, hρ, sw326_14_jet_fst]
      · have h₁ : φ (MvPolynomial.X i) = ((ρ i.2.val : ℤ) : DualNumber ℚ) :=
          MvPolynomial.eval₂Hom_X' _ _ _
        have h₂ : D.evaluation 0 (MvPolynomial.X i) = i.2.val := MvPolynomial.eval₂Hom_X' _ _ _
        change (φ (MvPolynomial.X i)).fst = ((ρ (D.evaluation 0 (MvPolynomial.X i)) : ℤ) : ℚ)
        rw [h₁, h₂, TrivSqZeroExt.fst_intCast]
    exact RingHom.congr_fun h x
  have hK : ∀ x ∈ D.kernel 0 ^ (2 : ℕ+).val, φ x = 0 := by
    intro x hx
    have hle : D.kernel 0 ^ 2 ≤ RingHom.ker φ := by
      rw [pow_two, Ideal.mul_le]
      intro y hy z hz
      rw [RingHom.mem_ker, map_mul]
      exact sw326_14_square (by rw [hφ, RingHom.mem_ker.mp hy, map_zero, Int.cast_zero])
        (by rw [hφ, RingHom.mem_ker.mp hz, map_zero, Int.cast_zero])
    exact RingHom.mem_ker.mp (hle hx)
  obtain ⟨ψ, hψ⟩ := sw326_14_level_lift N k (D.ideal_le_kernel 0) φ 2 hK
  exact ⟨ψ, fun a => (hψ a).trans (MvPolynomial.eval₂Hom_C _ _ _)⟩

private theorem sw326_14_killed (N : AllOrders.Normalized G) (k : AllOrders.Choice)
    (D : Chart f) (hI : G.I = Ideal.span {Polynomial.X - Polynomial.C 1})
    {ψ : D.Level N k 0 2 →+* DualNumber ℚ}
    (hψ : ∀ a : Polynomial ℤ, ψ (algebraMap (Polynomial ℤ) (D.Level N k 0 2) a) = sw326_14_jet a)
    (z : D.Level N k 0 2)
    (hz : z ∈ (G.I ^ 2 • ⊤ : Submodule (Polynomial ℤ) (D.Level N k 0 2))) : ψ z = 0 := by
  have h2 : ∀ a ∈ G.I ^ 2, sw326_14_jet a = 0 := by
    have hle : G.I ^ 2 ≤ RingHom.ker sw326_14_jet := by
      rw [hI, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
        map_pow, sw326_14_jet_gen, pow_two, DualNumber.eps_mul_eps]
    exact fun a ha => RingHom.mem_ker.mp (hle ha)
  refine Submodule.smul_induction_on (p := fun z => ψ z = 0) hz (fun a ha n _ => ?_)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
  rw [Algebra.smul_def, map_mul, hψ, h2 a ha, zero_mul]

private theorem sw326_14_line {B : Type} [CommRing B] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap B (Polynomial B)))) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
  exact RingHom.smooth_algebraMap.mpr (show Algebra.Smooth B (Polynomial B) from {})

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (non-vacuity). The hypotheses of the clauses hold on
the affine line `X` over `A₀ = ℤ[q] / (q - 1)`, for the uncompleted base `ℤ[q]` with `I = (q - 1) ≠
0` and for either choice of fractions. On the affine object `W = T_i` of order `r = 2` the module
`lim_m Γ(W, 𝒪_W) / I ^ m` is nonzero and is not killed by `I`. -/
theorem completion_witness (k : AllOrders.Choice) :
    ∃ (G : AllOrders.Prism (Polynomial ℤ)) (N : AllOrders.Normalized G),
      G.I = Ideal.span {Polynomial.X - Polynomial.C 1} ∧
      ∃ f : Spec (CommRingCat.of (Polynomial (Polynomial ℤ ⧸ G.I))) ⟶
          Spec (CommRingCat.of (Polynomial ℤ ⧸ G.I)),
        Smooth f ∧ ∃ (W : EtaleChart f N k) (x : ringSections W),
          (Polynomial.X - Polynomial.C 1 : Polynomial ℤ) •
            toAdicModule G.I (ringSections W) x ≠ 0 := by
  obtain ⟨G, hJ, -, ⟨N⟩⟩ := exists_cyclotomicPrism
  have hI : G.I = Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} := by
    rw [← G.J_one, hJ, Polynomial.cyclotomic_one, map_one]
  let B := Polynomial ℤ ⧸ G.I
  let f : Spec (CommRingCat.of (Polynomial B)) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B (Polynomial B)))
  have hf : Smooth f := sw326_14_line
  refine ⟨G, N, hI, f, hf, ?_⟩
  obtain ⟨D, hD⟩ := exists_chart (f := f) (AffineEtale.whole (CommRingCat.of (Polynomial B)))
  have hr : ∀ a ∈ G.I, Polynomial.evalRingHom (1 : ℤ) a = 0 := by
    have hle : G.I ≤ RingHom.ker (Polynomial.evalRingHom (1 : ℤ)) := by
      rw [hI, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp
    exact fun a ha => RingHom.mem_ker.mp (hle ha)
  let ρ₀ : Polynomial B →+* ℤ :=
    (Ideal.Quotient.lift G.I (Polynomial.evalRingHom (1 : ℤ)) hr).comp (Polynomial.evalRingHom 0)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : D.U.left.unop →+* ℤ, ∀ a : Polynomial ℤ,
      ρ (chartScalars f D.U (Ideal.Quotient.mk G.I a)) = a.eval 1 := by
    rw [hD]
    refine ⟨ρ₀, fun a => ?_⟩
    have h : chartScalars f (AffineEtale.whole (CommRingCat.of (Polynomial B))) =
        algebraMap B (Polynomial B) := by
      refine (congrArg (fun g => (Spec.preimage g).hom) (Category.id_comp f)).trans ?_
      exact congrArg CommRingCat.Hom.hom (Spec.preimage_map _)
    refine (congrArg (fun g : B →+* Polynomial B => ρ₀ (g (Ideal.Quotient.mk G.I a))) h).trans ?_
    change Ideal.Quotient.lift G.I (Polynomial.evalRingHom (1 : ℤ)) hr
      (Polynomial.eval 0 (Polynomial.C (Ideal.Quotient.mk G.I a))) = _
    rw [Polynomial.eval_C, Ideal.Quotient.lift_mk, Polynomial.coe_evalRingHom]
  obtain ⟨ψ, hψ⟩ := sw326_14_chart_jet N k D ρ hρ
  let i : Index f := ((D, .mk 0), OrderDual.toDual 2)
  let x : ringSections (EtaleChart.whole N k i) := (1 : D.Level N k 0 2)
  refine ⟨EtaleChart.whole N k i, x, fun h => ?_⟩
  let g : Polynomial ℤ := Polynomial.X - Polynomial.C 1
  have h₁ : AdicCompletion.of G.I (ringSections (EtaleChart.whole N k i)) (g • x) = 0 :=
    ((AdicCompletion.of G.I _).map_smul g x).trans h
  have h₂ : g • x ∈ (G.I ^ 2 • ⊤ :
      Submodule (Polynomial ℤ) (ringSections (EtaleChart.whole N k i))) := by
    refine (Submodule.Quotient.mk_eq_zero _).mp ?_
    exact (AdicCompletion.eval_of G.I _ 2 (g • x)).symm.trans
      ((congrArg (AdicCompletion.eval G.I _ 2) h₁).trans (map_zero _))
  let L : ringSections (EtaleChart.whole N k i) →ₗ[Polynomial ℤ] D.Level N k 0 2 :=
    (EtaleChart.sectionsWhole N k i).hom
  have h₃ : L (g • x) ∈ (G.I ^ 2 • ⊤ : Submodule (Polynomial ℤ) (D.Level N k 0 2)) := by
    have h₄ := Submodule.mem_map_of_mem (f := L) h₂
    rw [Submodule.map_smul''] at h₄
    exact Submodule.smul_mono le_rfl le_top h₄
  have h₅ := sw326_14_killed N k D hI hψ _ h₃
  have hx : L x = (1 : D.Level N k 0 2) := rfl
  rw [map_smul, hx, Algebra.smul_def, mul_one, hψ, sw326_14_jet_gen] at h₅
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h₅)

end Witness

end Masullo.ADIV.SiteSectionsUncompleted
