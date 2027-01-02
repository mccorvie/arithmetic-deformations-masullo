module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentCompletedComparison_Frobenius
public import StacksFrontier.Homology.Tor.DerivedBaseChangeSquareLocalization

/-!
# Frobenius on the Laurent localization

Complete, Theorem II.3.8.4.1 and Equation (II.3.8.4.3), pp. 210–211 (`2:thm:p-etale`,
lines 17454–17524).

The localization maps of a Laurent chart take the Frobenius of the stage prisms to the Frobenius
`L.frob` on the Laurent rings. On underlying complexes of abelian groups we obtain a map from the
completed derived extension of scalars to the complex in the definition of `L.fixedPoints`. It
commutes with Frobenius on both sides.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory TauCeti HomologicalComplex AlgebraicTopology SemilinearBaseChange
open CochainComplex.DerivedExtensionScalars
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

local notation "ι" => ComplexShape.embeddingUpNat
local notation "Fgt(" S ")" => forget₂ (ModuleCat S) AddCommGrpCat

namespace SemilinearBaseChange

section Groups

variable {S : Type u} [CommRing S] {M : CosimplicialObject (ModuleCat.{u} S)}
  {W : CosimplicialObject AddCommGrpCat.{u}}

/-- The map from the underlying groups of the alternating cochains induced by a cosimplicial map of
abelian groups. -/
@[expose] def groupCochains (s : M ⋙ Fgt(S) ⟶ W) :
    ((Fgt(S)).mapHomologicalComplex (.up ℤ)).obj (alternatingCochains M) ⟶
      ((alternatingCofaceMapComplex AddCommGrpCat.{u}).obj W).extend ι :=
  (mapHomologicalComplexExtendIso (Fgt(S)) ((alternatingCofaceMapComplex _).obj M) ι).inv ≫
    extendMap ((Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      (Fgt(S))).hom.app M ≫ (alternatingCofaceMapComplex _).map s) ι

/-- The map on the cochain attached to an element. -/
theorem groupCochains_cochain (s : M ⋙ Fgt(S) ⟶ W) (n : ℕ) (x : M.obj ⦋n⦌) :
    (groupCochains s).f _ (cochain M n x) =
      (((alternatingCofaceMapComplex _).obj W).extendXIso ι (rfl : (ι).f n = (ι).f n)).inv
        (s.app ⦋n⦌ x) := by
  let K := (alternatingCofaceMapComplex _).obj M
  let k := (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      (Fgt(S))).hom.app M ≫ (alternatingCofaceMapComplex _).map s
  let i := mapHomologicalComplexExtendIso (Fgt(S)) K ι
  have h : i.hom ≫ groupCochains s = extendMap k ι := i.hom_inv_id_assoc _
  let r := (((Fgt(S)).mapHomologicalComplex (.up ℕ)).obj K).extendXIso ι (rfl : (ι).f n = (ι).f n)
  let r' := ((alternatingCofaceMapComplex _).obj W).extendXIso ι (rfl : (ι).f n = (ι).f n)
  let c := (Fgt(S)).map (K.extendXIso ι (rfl : (ι).f n = (ι).f n)).inv
  have h₁ : (r.hom ≫ c) ≫ (groupCochains s).f ((ι).f n) = r.hom ≫ k.f n ≫ r'.inv :=
    (congrArg (· ≫ _) (mapHomologicalComplexExtendIso_hom_f (Fgt(S)) K ι rfl)).symm.trans
      ((congrArg (fun f => f.f ((ι).f n)) h).trans (extendMap_f k ι rfl))
  have h₂ := (cancel_epi r.hom).mp ((Category.assoc _ _ _).symm.trans h₁)
  have h₄ : k.f n = s.app ⦋n⦌ := Category.id_comp _
  have h₃ := congrArg (fun f => f.hom x) (h₂.trans (congrArg (· ≫ r'.inv) h₄))
  exact h₃

/-- Maps out of the underlying groups of the alternating cochains are determined by their values on
the elements of the cosimplicial module. -/
theorem groupCochains_hom_ext {Z : CochainComplex AddCommGrpCat.{u} ℤ}
    {f g : ((Fgt(S)).mapHomologicalComplex (.up ℤ)).obj (alternatingCochains M) ⟶ Z}
    (h : ∀ (n : ℕ) (x : M.obj ⦋n⦌), f.f _ (cochain M n x) = g.f _ (cochain M n x)) : f = g := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : ∃ n, (ι).f n = i
  · obtain ⟨n, rfl⟩ := hi
    let e := ((alternatingCofaceMapComplex _).obj M).extendXIso ι (rfl : (ι).f n = (ι).f n)
    apply (cancel_epi ((Fgt(S)).map e.inv)).mp
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext (h n))
  · exact ((Fgt(S)).map_isZero (((alternatingCofaceMapComplex _).obj M).isZero_extend_X ι i
      (fun n hn => hi ⟨n, hn⟩))).eq_of_src _ _

variable {φ : S →+* S}

/-- Restriction of scalars does not change the underlying group. -/
@[expose] def restrictForget (φ : S →+* S) : ModuleCat.restrictScalars φ ⋙ Fgt(S) ≅ Fgt(S) :=
  Iso.refl _

/-- Restriction of scalars does not change the underlying object of the derived category of
abelian groups. -/
@[expose] def derivedForget (φ : S →+* S) :
    (ModuleCat.restrictScalars φ).mapDerivedCategory ⋙ (Fgt(S)).mapDerivedCategory ≅
      (Fgt(S)).mapDerivedCategory :=
  RingTheory.TorIndependence.mapDerivedCategoryCompNatIso _ _ _ (restrictForget φ)

/-- The derived form of `groupCochains`. -/
@[expose] def derivedGroupMap (s : M ⋙ Fgt(S) ⟶ W) :
    (Fgt(S)).mapDerivedCategory.obj (DerivedCategory.Q.obj (alternatingCochains M)) ⟶
      DerivedCategory.Q.obj (((alternatingCofaceMapComplex AddCommGrpCat.{u}).obj W).extend ι) :=
  (Fgt(S)).mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map (groupCochains s)

/-- The square of cochains underlying `derivedGroupMap_square`. -/
theorem groupCochains_square (f : M ⟶ M ⋙ ModuleCat.restrictScalars φ) (s : M ⋙ Fgt(S) ⟶ W)
    (g : W ⟶ W) (h : ∀ (a : SimplexCategory) (x : M.obj a), s.app a (f.app a x) =
      g.app a (s.app a x)) :
    ((Fgt(S)).mapHomologicalComplex (.up ℤ)).map (semilinearCochains φ f) ≫
        (Functor.mapHomologicalComplexCompIso (restrictForget φ) (.up ℤ)).hom.app
            (alternatingCochains M) ≫
          groupCochains s =
      groupCochains s ≫ extendMap ((alternatingCofaceMapComplex _).map g) ι := by
  apply groupCochains_hom_ext
  intro n x
  let r := ((alternatingCofaceMapComplex _).obj W).extendXIso ι (rfl : (ι).f n = (ι).f n)
  have h₁ := congrArg ((groupCochains s).f _) (semilinearCochains_cochain φ f n x)
  have h₂ := (groupCochains_cochain s n (f.app ⦋n⦌ x)).trans (congrArg r.inv (h ⦋n⦌ x))
  have h₃ : r.inv ≫ (extendMap ((alternatingCofaceMapComplex _).map g) ι).f ((ι).f n) =
      g.app ⦋n⦌ ≫ r.inv :=
    (congrArg (r.inv ≫ ·) (extendMap_f _ ι rfl)).trans (r.inv_hom_id_assoc _)
  have h₄ := congrArg (fun k => k.hom (s.app ⦋n⦌ x)) h₃
  have h₅ := congrArg ((extendMap ((alternatingCofaceMapComplex _).map g) ι).f ((ι).f n))
    (groupCochains_cochain s n x)
  exact h₁.trans (h₂.trans (h₄.symm.trans h₅.symm))

/-- If a cosimplicial map of abelian groups intertwines a semilinear map with an endomorphism of the
target, then so does the map in the derived category. -/
theorem derivedGroupMap_square (f : M ⟶ M ⋙ ModuleCat.restrictScalars φ) (s : M ⋙ Fgt(S) ⟶ W)
    (g : W ⟶ W) (h : ∀ (a : SimplexCategory) (x : M.obj a), s.app a (f.app a x) =
      g.app a (s.app a x)) :
    (Fgt(S)).mapDerivedCategory.map (derivedMap φ (semilinearCochains φ f)) ≫
        (derivedForget φ).hom.app _ ≫ derivedGroupMap s =
      derivedGroupMap s ≫
        DerivedCategory.Q.map (extendMap ((alternatingCofaceMapComplex _).map g) ι) := by
  have hs := RingTheory.TorIndependence.mapDerivedCategoryCompNatIso_hom_app_Q _ _ _
    (restrictForget φ) (alternatingCochains M)
  have h₁ := congrArg DerivedCategory.Q.map (groupCochains_square f s g h)
  have h₂ := (Fgt(S)).mapDerivedCategoryFactors.hom.naturality (semilinearCochains φ f)
  have h₃ : (Fgt(S)).mapDerivedCategory.map
        ((ModuleCat.restrictScalars φ).mapDerivedCategoryFactors.inv.app (alternatingCochains M)) ≫
      (Fgt(S)).mapDerivedCategory.map
        ((ModuleCat.restrictScalars φ).mapDerivedCategoryFactors.hom.app (alternatingCochains M)) =
      𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact CategoryTheory.Functor.map_id _ _
  simp only [Functor.map_comp, Functor.comp_map] at h₁ h₂
  dsimp only [derivedMap, derivedForget, derivedGroupMap]
  rw [hs, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h₃, Iso.inv_hom_id_app_assoc, reassoc_of% h₂, h₁]

end Groups

end SemilinearBaseChange

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}

local instance laurentLocalizationPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace LaurentChart

variable {T : PerfectTarget p N B'} {D : MarkedDiagram N V p} (L : LaurentChart T D)

local notation "φT" => PerfectTarget.frobenius T
local notation "m" => Ideal.span {(p.val : B'), T.e}
local notation "hm" => Submodule.fg_span (Set.Finite.insert (p.val : B') (Set.finite_singleton T.e))
local notation "Rng" => forget₂ (CommAlgCat B') CommRingCat
local notation "Grp" => forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
local notation "U(" S ")" => forget₂ (CommAlgCat S) (AlgCat S) ⋙
  forget₂ (AlgCat S) (ModuleCat S)
local notation "Z" => Functor.obj (completionFunctor m hm)
  (Functor.obj (scalarExtension (algebraMap (CompletedBase G p) B')) (affineComplex D.algebras))

/-- The localization maps of a Laurent chart, as a map of cosimplicial rings. -/
@[expose] def localization : L.charts ⋙ Rng ⟶ L.laurent where
  app a := CommRingCat.ofHom (L.loc a)
  naturality _ _ θ := CommRingCat.hom_ext (RingHom.ext fun x => (L.loc_natural θ x).symm)

/-- The Frobenius of the stage prisms, as an endomorphism of the cosimplicial ring. -/
@[expose] def ringFrobenius (hD : D.IsCechAlexander) : L.charts ⋙ Rng ⟶ L.charts ⋙ Rng where
  app a := CommRingCat.ofHom (@DeltaRing.frobenius p.val (L.charts.obj a) _ _ (L.stage a).delta)
  naturality _ _ θ := CommRingCat.hom_ext (RingHom.ext fun x =>
    (L.charts_map_frobenius hD θ x).symm)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The localization maps commute with the Frobenius
of the stage prisms and the Frobenius of the Laurent rings. -/
theorem ringFrobenius_localization (hD : D.IsCechAlexander) :
    L.ringFrobenius hD ≫ L.localization = L.localization ≫ L.frob :=
  NatTrans.ext (funext fun a => CommRingCat.hom_ext (RingHom.ext fun x => (L.frob_loc a x).symm))

/-- The alternating cochains of the Laurent rings. This is the complex in the definition of
`L.fixedPoints`. -/
@[expose] def laurentAbCochains : CochainComplex AddCommGrpCat.{u} ℤ :=
  ((alternatingCofaceMapComplex AddCommGrpCat.{u}).obj (L.laurent ⋙ Grp)).extend ι

/-- The Frobenius of the alternating cochains of the Laurent rings. This is the endomorphism in the
definition of `L.fixedPoints`. -/
@[expose] def laurentAbFrobenius : L.laurentAbCochains ⟶ L.laurentAbCochains :=
  extendMap ((alternatingCofaceMapComplex AddCommGrpCat.{u}).map
    (Functor.whiskerRight L.frob Grp)) ι

/-- The fixed points of a Laurent chart are formed from `laurentAbCochains` and `laurentAbFrobenius`. -/
theorem fixedPoints_eq (r : ℕ) :
    L.fixedPoints r = finiteFixedPoints L.laurentAbCochains L.laurentAbFrobenius (p.val ^ r) := rfl

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The map from the affine complex of the pushouts
to the cochains of the Laurent rings, on underlying complexes of abelian groups. -/
@[expose] def affineLocalization :
    (Fgt(B')).mapDerivedCategory.obj (affineComplex L.charts) ⟶
      DerivedCategory.Q.obj L.laurentAbCochains :=
  derivedGroupMap (M := L.charts ⋙ U(B')) (W := L.laurent ⋙ Grp)
    { app := fun a => AddCommGrpCat.ofHom (L.loc a).toAddMonoidHom
      naturality := fun _ _ θ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
        (L.loc_natural θ x).symm) }

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The localization map takes the semilinear
Frobenius of the affine complex to the Frobenius of the Laurent rings. -/
theorem affineLocalization_frobenius (hD : D.IsCechAlexander) :
    (Fgt(B')).mapDerivedCategory.map (L.affineFrobenius hD) ≫
        (derivedForget φT).hom.app _ ≫ L.affineLocalization =
      L.affineLocalization ≫ DerivedCategory.Q.map L.laurentAbFrobenius :=
  derivedGroupMap_square (L.cosimplicialFrobenius hD) _ (Functor.whiskerRight L.frob Grp)
    fun a x => (L.frob_loc a x).symm

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The map from the completed derived extension of
scalars to the cochains of the Laurent rings, through `completedBaseChange`. -/
@[expose] def completedLocalization :
    (Fgt(B')).mapDerivedCategory.obj Z ⟶ DerivedCategory.Q.obj L.laurentAbCochains :=
  (Fgt(B')).mapDerivedCategory.map L.completedBaseChange ≫ L.affineLocalization

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The map from the completed derived extension of
scalars to the cochains of the Laurent rings takes the semilinear Frobenius induced by the marked
diagram and the perfect prism to the Frobenius of the Laurent rings. -/
theorem completedLocalization_frobenius (hD : D.IsCechAlexander) :
    (Fgt(B')).mapDerivedCategory.map (T.completedDerivedFrobenius D) ≫
        (derivedForget φT).hom.app _ ≫ L.completedLocalization =
      L.completedLocalization ≫ DerivedCategory.Q.map L.laurentAbFrobenius := by
  have h := congrArg (Fgt(B')).mapDerivedCategory.map (L.completedBaseChange_frobenius hD)
  have hn := (derivedForget φT).hom.naturality L.completedBaseChange
  simp only [Functor.map_comp, Functor.comp_map] at h hn
  dsimp only [completedLocalization]
  rw [Category.assoc, ← L.affineLocalization_frobenius hD, ← reassoc_of% h, reassoc_of% hn]

end LaurentChart

end Masullo.ADIV.PrimeComparison
