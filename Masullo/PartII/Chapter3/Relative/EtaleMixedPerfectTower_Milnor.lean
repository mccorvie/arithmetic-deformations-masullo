module

public import Masullo.Foundations.ChartSite.Cohomology
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Masullo.Foundations.PrismaticSite.BaseChange.Scalars
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import StacksFrontier.Algebra.Homology.DerivedCategory.Products
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# The derived limit over the charts of a tower of complexes

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189: "Derived limits commute with the finite
totalizations and with the derived limit over `(W, Q)`". Let `L` be a bounded below complex of diagrams
of modules which is the limit of a tower `L_n` with surjective transition maps, in every degree and at
every chart. Then the derived limits over the charts form a distinguished triangle

`Rlim L → ∏ Rlim L_n → ∏ Rlim L_n → (Rlim L)[1]`

whose first map has the coordinates `Rlim (L → L_n)` and whose second map is the difference of the
identity and of the transition maps (`exists_milnor_triangle`).

* `derived_isLimit_fan`: the right derived functor of a functor which preserves countable products
  preserves countable products of uniformly bounded below complexes.
* `exists_derived_triangle`: the derived functor of a short exact sequence `L → P → P`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PerfectTower

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open Masullo.Foundations.ChartSite

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Products

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [EnoughInjectives C]
variable [HasProductsOfShape ℕ C] [HasExactLimitsOfShape (Discrete ℕ) C]
variable [HasProductsOfShape ℕ D] [HasExactLimitsOfShape (Discrete ℕ) D]
variable (F : C ⥤ D) [F.Additive] [PreservesLimitsOfShape (Discrete ℕ) F]

omit [Abelian C] in
private theorem fan_map {C' E : Type*} [Category* C'] [Category* E] (H : C' ⥤ E)
    [PreservesLimitsOfShape (Discrete ℕ) H] {L : ℕ → C'} {P : C'} {π : ∀ n, P ⟶ L n}
    (h : IsLimit (Fan.mk P π)) : Nonempty (IsLimit (Fan.mk (H.obj P) fun n => H.map (π n))) :=
  ⟨isLimitFanMkObjOfIsLimit H _ _ h⟩

private theorem fan_iso {E : Type*} [Category* E] {L M : ℕ → E} {P P' : E} {π : ∀ n, P ⟶ L n}
    {π' : ∀ n, P' ⟶ M n} (h : IsLimit (Fan.mk P' π')) (i : P ⟶ P') (j : ∀ n, L n ⟶ M n) [IsIso i]
    [∀ n, IsIso (j n)] (w : ∀ n, i ≫ π' n = π n ≫ j n) : Nonempty (IsLimit (Fan.mk P π)) :=
  ⟨Fan.IsLimit.mk _ (fun s => Fan.IsLimit.lift h (fun n => s.proj n ≫ j n) ≫ inv i)
    (fun s n => by
      have e : inv i ≫ π n = π' n ≫ inv (j n) := by
        rw [IsIso.inv_comp_eq, ← Category.assoc, w, Category.assoc, IsIso.hom_inv_id,
          Category.comp_id]
      have e' : Fan.IsLimit.lift h (fun n => s.proj n ≫ j n) ≫ π' n = s.proj n ≫ j n :=
        Fan.IsLimit.fac h _ n
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ?_)
      rw [← Category.assoc, e', Category.assoc, IsIso.hom_inv_id, Category.comp_id])
    (fun s m hm => by
      rw [IsIso.eq_comp_inv]
      refine Fan.IsLimit.hom_ext h _ _ fun n => ?_
      have e' : Fan.IsLimit.lift h (fun n => s.proj n ≫ j n) ≫ π' n = s.proj n ≫ j n :=
        Fan.IsLimit.fac h _ n
      exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (w n)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j n) (hm n)).trans e'.symm))))⟩

private theorem complex_preserves :
    PreservesLimitsOfShape (Discrete ℕ) (F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  HomologicalComplex.preservesLimitsOfShape_of_eval _ fun i =>
    inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ) (HomologicalComplex.eval C _ i ⋙ F))

/-- The product of uniformly bounded below complexes is bounded below. -/
private theorem product_bounded {b : ℤ} {L : ℕ → CochainComplex C ℤ}
    (hL : ∀ n, (L n).IsStrictlyGE b) {P : CochainComplex C ℤ} {π : ∀ n, P ⟶ L n}
    (h : IsLimit (Fan.mk P π)) : P.IsStrictlyGE b := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  obtain ⟨h'⟩ := fan_map (HomologicalComplex.eval C (ComplexShape.up ℤ) i) h
  rw [IsZero.iff_id_eq_zero]
  refine Fan.IsLimit.hom_ext h' _ _ fun n => ?_
  have := hL n
  exact ((L n).isZero_of_isStrictlyGE b i hi).eq_of_tgt _ _

/-- The right derived functor of a functor which preserves countable products preserves countable
products of uniformly bounded below complexes. -/
theorem derived_isLimit_fan (b : ℤ) (L : ℕ → CochainComplex.Plus C)
    (hL : ∀ n, (L n).obj.IsStrictlyGE b) {P : CochainComplex.Plus C} (π : ∀ n, P ⟶ L n)
    (hπ : IsLimit (Fan.mk P.obj fun n => (π n).hom)) :
    Nonempty (IsLimit (Fan.mk (F.rightDerivedFunctorPlus.obj (Plus.Q.obj P)).obj fun n =>
      (F.rightDerivedFunctorPlus.map (Plus.Q.map (π n))).hom)) := by
  choose M hM i hi using fun n => have := hL n
    CochainComplex.Plus.exists_quasiIso_injective (L n) b
  let M' : ℕ → CochainComplex.Plus C := fun n => (InjectiveObject.ι C).mapCochainComplexPlus.obj (M n)
  have hM' : ∀ n, (M' n).obj.IsStrictlyGE b := fun n => by
    have := hM n
    exact inferInstanceAs (CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj (M n).obj) b)
  let hN : IsLimit (Fan.mk (∏ᶜ fun n => (M' n).obj) fun n => Pi.π (fun n => (M' n).obj) n) :=
    productIsProduct _
  let N : CochainComplex.Plus C := ⟨∏ᶜ fun n => (M' n).obj, b, product_bounded hM' hN⟩
  let ρ : ∀ n, N ⟶ M' n := fun n => ObjectProperty.homMk (Pi.π (fun n => (M' n).obj) n)
  let t : P ⟶ N := ObjectProperty.homMk (Pi.lift fun n => (π n).hom ≫ (i n).hom)
  have w (n : ℕ) : t ≫ ρ n = π n ≫ i n := ObjectProperty.hom_ext _ (Pi.lift_comp_π _ _)
  have hQ : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := C)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  have hQ' : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := D)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  have hF := complex_preserves F
  have j (n : ℕ) : IsIso (Plus.Q.map (i n)) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso C) _ (hi n)
  have hij (n : ℕ) : IsIso (DerivedCategory.Q.map (i n).hom) :=
    (ObjectProperty.isIso_hom_iff _).mpr (j n)
  have ht : IsIso (DerivedCategory.Q.map t.hom) := by
    obtain ⟨h₁⟩ := fan_map DerivedCategory.Q hπ
    obtain ⟨h₂⟩ := fan_map DerivedCategory.Q hN
    let e := IsLimit.conePointsIsoOfNatIso h₁ h₂ (Discrete.natIso fun n =>
      asIso (DerivedCategory.Q.map (i n.as).hom))
    have he : e.hom = DerivedCategory.Q.map t.hom := by
      refine Fan.IsLimit.hom_ext h₂ _ _ fun n => ?_
      refine (IsLimit.conePointsIsoOfNatIso_hom_comp h₁ h₂ _ ⟨n⟩).trans ?_
      refine ((DerivedCategory.Q.map_comp _ _).symm.trans
        (congrArg DerivedCategory.Q.map (congrArg (·.hom) (w n)).symm)).trans ?_
      exact DerivedCategory.Q.map_comp _ _
    exact he ▸ inferInstance
  have ht' : IsIso (Plus.Q.map t) := (ObjectProperty.isIso_hom_iff _).mp ht
  have hinj (m : ℤ) : Injective (N.obj.X m) := by
    obtain ⟨h'⟩ := fan_map (HomologicalComplex.eval C (ComplexShape.up ℤ) m) hN
    have (n : ℕ) : Injective ((M' n).obj.X m) := ((M n).obj.X m).property
    have h : Injective (∏ᶜ fun n => (M' n).obj.X m) := inferInstance
    exact Injective.of_iso (h'.conePointUniqueUpToIso (productIsProduct _)).symm h
  have hu (K : CochainComplex.Plus C) (hK : ∀ m, Injective (K.obj.X m)) :
      IsIso (F.rightDerivedFunctorPlusUnit.app K) :=
    Masullo.Foundations.PrismaticSite.acyclicUnit F K fun m =>
      have := hK m
      F.rightAcyclic_of_injective (K.obj.X m)
  have uN := hu N hinj
  have uM (n : ℕ) := hu (M' n) fun m => ((M n).obj.X m).property
  have hRt : IsIso (F.rightDerivedFunctorPlus.map (Plus.Q.map t)) := Functor.map_isIso _ _
  have hRi (n : ℕ) : IsIso (F.rightDerivedFunctorPlus.map (Plus.Q.map (i n))) :=
    Functor.map_isIso _ _
  obtain ⟨h₃⟩ := fan_map (F.mapHomologicalComplex (ComplexShape.up ℤ)) hN
  obtain ⟨h₄⟩ := fan_map DerivedCategory.Q h₃
  let I := F.rightDerivedFunctorPlus.map (Plus.Q.map t) ≫ inv (F.rightDerivedFunctorPlusUnit.app N)
  let J := fun n => F.rightDerivedFunctorPlus.map (Plus.Q.map (i n)) ≫
    inv (F.rightDerivedFunctorPlusUnit.app (M' n))
  have hI : IsIso I.hom := (ObjectProperty.isIso_hom_iff _).mpr inferInstance
  have hJ (n : ℕ) : IsIso (J n).hom := (ObjectProperty.isIso_hom_iff _).mpr inferInstance
  have e (n : ℕ) : I ≫ Plus.Q.map (F.mapCochainComplexPlus.map (ρ n)) =
      F.rightDerivedFunctorPlus.map (Plus.Q.map (π n)) ≫ J n := by
    have a : Plus.Q.map (F.mapCochainComplexPlus.map (ρ n)) ≫
        F.rightDerivedFunctorPlusUnit.app (M' n) = F.rightDerivedFunctorPlusUnit.app N ≫
          F.rightDerivedFunctorPlus.map (Plus.Q.map (ρ n)) :=
      F.rightDerivedFunctorPlusUnit.naturality (ρ n)
    have a' : inv (F.rightDerivedFunctorPlusUnit.app N) ≫
        Plus.Q.map (F.mapCochainComplexPlus.map (ρ n)) =
          F.rightDerivedFunctorPlus.map (Plus.Q.map (ρ n)) ≫
            inv (F.rightDerivedFunctorPlusUnit.app (M' n)) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, a]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) a').trans ?_)
    rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, w, Functor.map_comp,
      Functor.map_comp, Category.assoc]
  exact fan_iso (L := fun n => (F.rightDerivedFunctorPlus.obj (Plus.Q.obj (L n))).obj) h₄ I.hom
    (fun n => (J n).hom) fun n => congrArg (·.hom) (e n)

omit [HasProductsOfShape ℕ C] [HasExactLimitsOfShape (Discrete ℕ) C] [HasProductsOfShape ℕ D]
  [HasExactLimitsOfShape (Discrete ℕ) D] [PreservesLimitsOfShape (Discrete ℕ) F] in
/-- A short exact sequence of bounded below complexes gives a distinguished triangle of derived
functors, with the derived functors of the two given maps. -/
theorem exists_derived_triangle {L P P' : CochainComplex.Plus C} (i : L ⟶ P) (d : P ⟶ P')
    (w : i.hom ≫ d.hom = 0) (h : (ShortComplex.mk i.hom d.hom w).ShortExact) :
    ∃ δ, Triangle.mk (F.rightDerivedFunctorPlus.map (Plus.Q.map i)).hom
      (F.rightDerivedFunctorPlus.map (Plus.Q.map d)).hom δ ∈ distTriang (DerivedCategory D) := by
  have hT := DerivedCategory.triangleOfSES_distinguished h
  let δ' : Plus.Q.obj P' ⟶ (Plus.Q.obj L)⟦(1 : ℤ)⟧ := Plus.ι.preimage
    (DerivedCategory.triangleOfSESδ h ≫ (Plus.ι.commShiftIso (1 : ℤ)).inv.app (Plus.Q.obj L))
  have h' : Triangle.mk (Plus.Q.map i) (Plus.Q.map d) δ' ∈ distTriang (DerivedCategory.Plus C) := by
    rw [← Plus.ι.map_distinguished_iff]
    refine isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · have a : Plus.ι.map δ' = DerivedCategory.triangleOfSESδ h ≫
          (Plus.ι.commShiftIso (1 : ℤ)).inv.app (Plus.Q.obj L) := Plus.ι.map_preimage _
      have b : Plus.ι.map δ' ≫ (Plus.ι.commShiftIso (1 : ℤ)).hom.app (Plus.Q.obj L) =
          DerivedCategory.triangleOfSESδ h := by
        rw [a, Category.assoc, Iso.inv_hom_id_app]
        exact Category.comp_id _
      exact (congrArg (· ≫ _) b).trans ((congrArg (DerivedCategory.triangleOfSESδ h ≫ ·)
        (CategoryTheory.Functor.map_id _ _)).trans ((Category.comp_id _).trans
          (Category.id_comp _).symm))
  exact ⟨_, Plus.ι.map_distinguished _ (F.rightDerivedFunctorPlus.map_distinguished _ h')⟩

end Products

section Triangle

/-- A triangle on a product, read in the coordinates of an isomorphic system. -/
private theorem triangle_of_fan {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {E Q : D} {N : ℕ → D}
    {π : ∀ n, Q ⟶ N n} (a : E ⟶ Q) (d : Q ⟶ Q) (δ : Q ⟶ E⟦(1 : ℤ)⟧)
    (hT : Triangle.mk a d δ ∈ distTriang D) (h : IsLimit (Fan.mk Q π)) (p : ∀ n, E ⟶ N n)
    (q : ∀ n, N (n + 1) ⟶ N n) (ha : ∀ n, a ≫ π n = p n)
    (hd : ∀ n, d ≫ π n = π n - π (n + 1) ≫ q n) (X : ℕ → D) [HasProduct X]
    (t : ∀ n, X (n + 1) ⟶ X n) (e : ∀ n, N n ≅ X n)
    (he : ∀ n, q n ≫ (e n).hom = (e (n + 1)).hom ≫ t n) :
    ∃ δ, Triangle.mk (Pi.lift fun n => p n ≫ (e n).hom)
      (Pi.lift fun n => Pi.π X n - Pi.π X (n + 1) ≫ t n) δ ∈ distTriang D := by
  let ρ : Q ≅ ∏ᶜ X := IsLimit.conePointsIsoOfNatIso h (productIsProduct X)
    (Discrete.natIso fun n => e n.as)
  have hρ (n : ℕ) : ρ.hom ≫ Pi.π X n = π n ≫ (e n).hom :=
    IsLimit.conePointsIsoOfNatIso_hom_comp h (productIsProduct X) _ ⟨n⟩
  refine ⟨ρ.inv ≫ δ, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) ρ.symm ρ.symm ?_ ?_ ?_)⟩
  · change (Pi.lift fun n => p n ≫ (e n).hom) ≫ ρ.inv = 𝟙 E ≫ a
    rw [Iso.comp_inv_eq, Category.id_comp]
    refine Pi.hom_ext _ _ fun n => ?_
    rw [Pi.lift_comp_π, Category.assoc, hρ, ← Category.assoc, ha]
  · change (Pi.lift fun n => Pi.π X n - Pi.π X (n + 1) ≫ t n) ≫ ρ.inv = ρ.inv ≫ d
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    refine Pi.hom_ext _ _ fun n => ?_
    rw [Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub, hρ, Category.assoc, hρ,
      ← Category.assoc, hρ, Category.assoc, ← he, ← Category.assoc d, hd, Preadditive.sub_comp,
      Category.assoc]
  · exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

end Triangle

section Diagrams

private theorem hasLimits_nat (R : Type u) [CommRing R] :
    HasLimitsOfShape (Discrete ℕ) (ModuleCat.{u} R) :=
  (ModuleCat.hasLimitsOfSize.{0, 0, u, u} (R := R)).has_limits_of_shape _

variable {R : Type u} [CommRing R] {K : Type v} [Category.{u} K]

private theorem eval_preserves {C : Type*} [Category* C] [Abelian C] [HasProductsOfShape ℕ C] (m : ℤ) :
    PreservesLimitsOfShape (Discrete ℕ) (HomologicalComplex.eval C (ComplexShape.up ℤ) m) :=
  inferInstance

private theorem diagram_preserves {C : Type*} [Category* C] [HasProductsOfShape ℕ C] (c : K) :
    PreservesLimitsOfShape (Discrete ℕ) ((evaluation K C).obj c) :=
  inferInstance

private theorem diagram_hasLimits :
    HasLimitsOfShape (Discrete ℕ) (K ⥤ ModuleCat.{u} R) :=
  have := hasLimits_nat R
  functorCategoryHasLimitsOfShape

private theorem forget_preserves :
    PreservesLimitsOfShape (Discrete ℕ) (forget (ModuleCat.{u} R)) :=
  (ModuleCat.forget_preservesLimitsOfSize.{0, 0, u, u} (R := R)).preservesLimitsOfShape

private theorem elements {L : ℕ → CochainComplex (K ⥤ ModuleCat.{u} R) ℤ}
    {P : CochainComplex (K ⥤ ModuleCat.{u} R) ℤ} {π : ∀ n, P ⟶ L n} (h : IsLimit (Fan.mk P π))
    (m : ℤ) (c : K) (y : ∀ n, ((L n).X m).obj c) :
    ∃! x : (P.X m).obj c, ∀ n, (((π n).f m).app c).hom x = y n := by
  have : HasLimitsOfShape (Discrete ℕ) (ModuleCat.{u} R) := hasLimits_nat R
  let H : CochainComplex (K ⥤ ModuleCat.{u} R) ℤ ⥤ Type u :=
    (HomologicalComplex.eval _ (ComplexShape.up ℤ) m ⋙ (evaluation K (ModuleCat.{u} R)).obj c) ⋙
      forget (ModuleCat.{u} R)
  have := diagram_hasLimits (R := R) (K := K)
  have p₁ := eval_preserves (C := K ⥤ ModuleCat.{u} R) m
  have p₂ := diagram_preserves (C := ModuleCat.{u} R) c
  have p₃ := forget_preserves (R := R)
  have p : PreservesLimitsOfShape (Discrete ℕ) H := inferInstance
  obtain ⟨h'⟩ := fan_map H h
  let s : Fan fun n => H.obj (L n) := Fan.mk PUnit fun n => TypeCat.ofHom fun _ => y n
  refine ⟨Fan.IsLimit.lift h' s.proj PUnit.unit, fun n =>
    ConcreteCategory.congr_hom (Fan.IsLimit.fac h' s.proj n) PUnit.unit, fun x hx => ?_⟩
  have e : (TypeCat.ofHom fun _ : PUnit => x : PUnit ⟶ H.obj P) = Fan.IsLimit.lift h' s.proj :=
    Fan.IsLimit.hom_ext h' _ _ fun n => (ConcreteCategory.hom_ext _ _ fun _ => hx n).trans
      (Fan.IsLimit.fac h' s.proj n).symm
  exact ConcreteCategory.congr_hom e PUnit.unit

/-- A short complex of complexes of diagrams of modules is exact if it is exact on elements. -/
private theorem shortExact_elements
    (S : ShortComplex (CochainComplex (K ⥤ ModuleCat.{u} R) ℤ))
    (h₁ : ∀ m c x, ((S.f.f m).app c).hom x = 0 → x = 0)
    (h₂ : ∀ m c x, ((S.g.f m).app c).hom x = 0 → ∃ y, ((S.f.f m).app c).hom y = x)
    (h₃ : ∀ m c, Function.Surjective ((S.g.f m).app c).hom) : S.ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact S fun m => ?_
  have h (c : K) : ((S.map (HomologicalComplex.eval _ _ m)).map
      ((evaluation K (ModuleCat.{u} R)).obj c)).ShortExact :=
    ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).mpr fun x hx => h₂ m c x hx)
      ((ModuleCat.mono_iff_injective _).mpr ((injective_iff_map_eq_zero _).mpr (h₁ m c)))
      ((ModuleCat.epi_iff_surjective _).mpr (h₃ m c))
  refine ShortComplex.ShortExact.mk' ?_ ((NatTrans.mono_iff_mono_app _).mpr
    (fun X => (h X).mono_f)) ((NatTrans.epi_iff_epi_app _).mpr (fun X => (h X).epi_g))
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  refine NatTrans.ext (funext fun X => ?_)
  have hz := (ShortComplex.exact_iff_isZero_homology _).mp (h X).exact
  exact (hz.of_iso (ShortComplex.mapHomologyIso _ ((evaluation K _).obj X)).symm).eq_of_src _ _

private theorem exists_difference {T : ℕ → Type*} [∀ n, AddCommGroup (T n)] (q : ∀ n, T (n + 1) → T n)
    (hq : ∀ n, Function.Surjective (q n)) (y : ∀ n, T n) :
    ∃ x : ∀ n, T n, ∀ n, x n - q n (x (n + 1)) = y n := by
  choose r hr using hq
  refine ⟨Nat.rec 0 fun n x => r n (x - y n), fun n => ?_⟩
  exact (congrArg (_ - ·) (hr n _)).trans (sub_sub_cancel _ _)

variable [EssentiallySmall.{u} K]

attribute [local instance 2000] instHasLimitsModule

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189: "Derived limits commute [...] with the derived
limit over `(W, Q)`". Let `L` be a complex of diagrams of modules with compatible maps `p_n` to a tower
`M_n` of complexes of diagrams, all zero below the degree `b`. Suppose that in every degree and at every
chart the elements of `L` are the compatible families of elements of the `M_n`, and that the transition
maps are surjective. Then the derived limits over the charts form a Milnor triangle. Its first map has
the coordinates `Rlim p_n` and its second map is the difference map, read in any system `X_n`
isomorphic to `Rlim M_n`. -/
theorem exists_milnor_triangle {L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
    (M : ℕ → CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) (b : ℤ)
    (hM : ∀ n, (M n).obj.IsStrictlyGE b) (p : ∀ n, L ⟶ M n) (q : ∀ n, M (n + 1) ⟶ M n)
    (hpq : ∀ n, p (n + 1) ≫ q n = p n)
    (hL : ∀ m c (y : ∀ n, ((M n).obj.X m).obj c),
      (∀ n, (((q n).hom.f m).app c).hom (y (n + 1)) = y n) →
        ∃! x : (L.obj.X m).obj c, ∀ n, (((p n).hom.f m).app c).hom x = y n)
    (hq : ∀ n m c, Function.Surjective (((q n).hom.f m).app c).hom)
    (X : ℕ → DerivedCategory (ModuleCat.{u} R)) [HasProduct X] (t : ∀ n, X (n + 1) ⟶ X n)
    (e : ∀ n, ((derivedLimit R K).obj (Plus.Q.obj (M n))).obj ≅ X n)
    (he : ∀ n, ((derivedLimit R K).map (Plus.Q.map (q n))).hom ≫ (e n).hom = (e (n + 1)).hom ≫ t n) :
    ∃ δ, Triangle.mk
      (Pi.lift fun n => ((derivedLimit R K).map (Plus.Q.map (p n))).hom ≫ (e n).hom)
      (Pi.lift fun n => Pi.π X n - Pi.π X (n + 1) ≫ t n) δ ∈
        distTriang (DerivedCategory (ModuleCat.{u} R)) := by
  have h₀ := hasLimits_nat R
  have h₁ := diagram_hasLimits (R := R) (K := K)
  let P' : CochainComplex (K ⥤ ModuleCat.{u} R) ℤ := ∏ᶜ fun n => (M n).obj
  have hP : IsLimit (Fan.mk P' fun n => Pi.π (fun n => (M n).obj) n) := productIsProduct _
  let P : CochainComplex.Plus (K ⥤ ModuleCat.{u} R) := ⟨P', b, product_bounded hM hP⟩
  let π : ∀ n, P ⟶ M n := fun n => ObjectProperty.homMk (Pi.π (fun n => (M n).obj) n)
  let i : L ⟶ P := ObjectProperty.homMk (Pi.lift fun n => (p n).hom)
  let d : P ⟶ P := ObjectProperty.homMk (Pi.lift fun n => (π n).hom - (π (n + 1)).hom ≫ (q n).hom)
  have hi (n : ℕ) : i ≫ π n = p n := ObjectProperty.hom_ext _ (Pi.lift_comp_π _ _)
  have hd (n : ℕ) : d ≫ π n = π n - π (n + 1) ≫ q n :=
    ObjectProperty.hom_ext _ (Pi.lift_comp_π _ _)
  have hi' (n : ℕ) (m : ℤ) (c : K) (x : (L.obj.X m).obj c) :
      (((π n).hom.f m).app c).hom (((i.hom.f m).app c).hom x) = (((p n).hom.f m).app c).hom x :=
    congrArg (fun z : L ⟶ M n => ((z.hom.f m).app c).hom x) (hi n)
  have hd' (n : ℕ) (m : ℤ) (c : K) (x : (P.obj.X m).obj c) :
      (((π n).hom.f m).app c).hom (((d.hom.f m).app c).hom x) = (((π n).hom.f m).app c).hom x -
        (((q n).hom.f m).app c).hom ((((π (n + 1)).hom.f m).app c).hom x) :=
    congrArg (fun z : P ⟶ M n => ((z.hom.f m).app c).hom x) (hd n)
  have hp' (n : ℕ) (m : ℤ) (c : K) (x : (L.obj.X m).obj c) :
      (((q n).hom.f m).app c).hom ((((p (n + 1)).hom.f m).app c).hom x) =
        (((p n).hom.f m).app c).hom x :=
    congrArg (fun z : L ⟶ M n => ((z.hom.f m).app c).hom x) (hpq n)
  have ext (m : ℤ) (c : K) (x y : (P.obj.X m).obj c)
      (h : ∀ n, (((π n).hom.f m).app c).hom x = (((π n).hom.f m).app c).hom y) : x = y :=
    (elements hP m c fun n => (((π n).hom.f m).app c).hom y).unique h fun _ => rfl
  have w : i.hom ≫ d.hom = 0 := by
    refine Fan.IsLimit.hom_ext hP _ _ fun n => ?_
    have a : i ≫ d ≫ π n = 0 := by
      rw [hd, Preadditive.comp_sub, ← Category.assoc, hi, hi, hpq, sub_self]
    exact (Category.assoc _ _ _).trans ((congrArg (·.hom) a).trans zero_comp.symm)
  have hS : (ShortComplex.mk i.hom d.hom w).ShortExact := by
    refine shortExact_elements _ (fun m c x hx => ?_) (fun m c x hx => ?_) fun m c z => ?_
    · refine (hL m c (fun _ => 0) fun n => map_zero _).unique (fun n => ?_) fun n => map_zero _
      exact (hi' n m c x).symm.trans ((congrArg _ hx).trans (map_zero _))
    · obtain ⟨y, hy, -⟩ := hL m c (fun n => (((π n).hom.f m).app c).hom x) fun n =>
        (sub_eq_zero.mp ((hd' n m c x).symm.trans ((congrArg _ hx).trans (map_zero _)))).symm
      exact ⟨y, ext m c _ _ fun n => (hi' n m c y).trans (hy n)⟩
    · obtain ⟨x, hx⟩ := exists_difference (T := fun n => ((M n).obj.X m).obj c)
        (fun n => (((q n).hom.f m).app c).hom) (fun n => hq n m c)
        fun n => (((π n).hom.f m).app c).hom z
      obtain ⟨y, hy, -⟩ := elements hP m c x
      refine ⟨y, ext m c _ _ fun n => (hd' n m c y).trans ?_⟩
      exact (congrArg₂ (fun u v => u - (((q n).hom.f m).app c).hom v) (hy n) (hy (n + 1))).trans
        (hx n)
  have h₂ : PreservesLimitsOfShape (Discrete ℕ) (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R) :=
    (constLimAdj (J := K) (C := ModuleCat.{u} R)).rightAdjoint_preservesLimits.{0, 0
      }.preservesLimitsOfShape
  have h₃ : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{u} R) := inferInstance
  have h₄ : HasExactLimitsOfShape (Discrete ℕ) (K ⥤ ModuleCat.{u} R) := inferInstance
  obtain ⟨δ, hT⟩ := exists_derived_triangle lim i d w hS
  obtain ⟨hF⟩ := derived_isLimit_fan lim b M hM π hP
  let F := derivedLimit R K
  have hFi (n : ℕ) : (F.map (Plus.Q.map i)).hom ≫ (F.map (Plus.Q.map (π n))).hom =
      (F.map (Plus.Q.map (p n))).hom := by
    have a : F.map (Plus.Q.map i) ≫ F.map (Plus.Q.map (π n)) = F.map (Plus.Q.map (p n)) := by
      rw [← Functor.map_comp, ← Functor.map_comp, hi]
    exact congrArg (·.hom) a
  have hFd (n : ℕ) : (F.map (Plus.Q.map d)).hom ≫ (F.map (Plus.Q.map (π n))).hom =
      (F.map (Plus.Q.map (π n))).hom -
        (F.map (Plus.Q.map (π (n + 1)))).hom ≫ (F.map (Plus.Q.map (q n))).hom := by
    have hA : F.Additive := inferInstanceAs
      (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightDerivedFunctorPlus.Additive
    have a : F.map (Plus.Q.map d) ≫ F.map (Plus.Q.map (π n)) = F.map (Plus.Q.map (π n)) -
        F.map (Plus.Q.map (π (n + 1))) ≫ F.map (Plus.Q.map (q n)) := by
      rw [← Functor.map_comp, ← Functor.map_comp, hd, Functor.map_sub, Functor.map_sub,
        Functor.map_comp, Functor.map_comp]
    exact congrArg (·.hom) a
  exact triangle_of_fan (N := fun n => (F.obj (Plus.Q.obj (M n))).obj)
    (π := fun n => (F.map (Plus.Q.map (π n))).hom) _ _ δ hT hF
    (fun n => (F.map (Plus.Q.map (p n))).hom) (fun n => (F.map (Plus.Q.map (q n))).hom)
    hFi hFd X t e he

end Diagrams

end Masullo.PartII.Chapter3.EtaleMixed.PerfectTower
