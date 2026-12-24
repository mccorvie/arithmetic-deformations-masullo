module

public import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Products
import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Cup_Imports

/-! # The Barratt–Eccles product and the crystalline site cup

Use the paired weight evaluation of Appendix A on the two-element level.
The right unit identifies its restriction to the first singleton. We then
compute the derived cup on classes as in the proof of HodgeTateSiteProduct.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.Complete.CrystallineSite CrystallineSite.SiteMultiplication
open PrimePower PrimePower.CosimplicialCup PrimePower.SiteProduct
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.HodgeTateCup
open CochainComplex.DerivedTensor
open DerivedCategory (Q)
open RingTheory.TorProducts External
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section Cycles
variable {R : Type} [CommRing R]
local notation "C" => (CochainComplex (ModuleCat R) ℤ : Type 1)
local notation "H[" i "]" => DerivedCategory.homologyFunctor (ModuleCat R) i
local notation "F[" i "]" => DerivedCategory.homologyFunctorFactors (ModuleCat R) i
local notation "T" => canonicalDerivedTensorProduct R

variable {K L P N : CochainComplex (ModuleCat.{0} R) ℤ} {i j : ℤ}

private def cl (K : C) (i : ℤ) (x : K.cycles i) : H[i].obj (Q.obj K) :=
  F[i].inv.app K (K.homologyπ i x)

private theorem cl_map (a : K ⟶ L) (x : K.cycles i) :
    H[i].map (Q.map a) (cl K i x) = cl L i (cyclesMap a i x) := by
  have h := F[i].inv.naturality a
  dsimp only [Functor.comp_map] at h
  exact ConcreteCategory.congr_hom
    (((congrArg (K.homologyπ i ≫ ·) h.symm).trans (homologyπ_naturality_assoc a i _))) x

private theorem cl_eq (a : K ⟶ L) (x : K.cycles i) (y : L.cycles i)
    (h : a.f i (K.iCycles i x) = L.iCycles i y) :
    H[i].map (Q.map a) (cl K i x) = cl L i y := by
  rw [cl_map]
  apply congrArg (cl L i)
  apply (ModuleCat.mono_iff_injective (L.iCycles i)).mp inferInstance
  exact (ConcreteCategory.congr_hom (cyclesMap_i a i) x).trans h

private theorem pure_map (a : K ⟶ P) (b : L ⟶ N) (x : K.X i) (y : L.X j) :
    (a ⊗ₘ b).f (i+j) (pureTensor K L rfl x y) =
      pureTensor P N rfl (a.f i x) (b.f j y) := by
  have e := ι_mapBifunctorMap a b (curriedTensor (ModuleCat.{0} R)) (.up ℤ) i j (i+j) rfl
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (x ⊗ₜ[R] y)

private theorem cycle_source (x : K.cycles i) :
    ∃ (P : C) (_ : P.IsKProjective) (_ : P.KFlat) (a : P ⟶ K) (z : P.cycles i),
      a.f i (P.iCycles i z) = K.iCycles i x := by
  let M := ModuleCat.of R R
  let P := (CochainComplex.singleFunctor (ModuleCat R) i).obj M
  have : Module.Projective R M := inferInstanceAs (Module.Projective R R)
  have : Projective M := ModuleCat.projective_of_categoryTheory_projective _
  have : ∀ n : ℤ, Projective (P.X n) := fun n => by
    by_cases hn : n = i
    · exact Projective.of_iso (singleObjXIsoOfEq (.up ℤ) i M n hn).symm inferInstance
    · exact (isZero_single_obj_X (.up ℤ) i M n hn).projective
  have : ∀ n : ℤ, Module.Flat R (P.X n) := fun n => by
    by_cases hn : n = i
    · exact Module.Flat.of_linearEquiv (singleObjXIsoOfEq (.up ℤ) i M n hn).toLinearEquiv
    · exact Module.Flat.of_linearEquiv (isZero_single_obj_X (.up ℤ) i M n hn).isoZero.toLinearEquiv
  let z : M ⟶ K.cycles i := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  let a : P ⟶ K := mkHomFromSingle (z ≫ K.iCycles i) (fun k _ => by simp)
  let e := singleObjCyclesSelfIso (.up ℤ) i M
  refine ⟨P, CochainComplex.isKProjective_of_projective P i,
    CochainComplex.KFlat.kFlat_of_flat P i, a, e.inv (1 : R), ?_⟩
  have h : e.inv ≫ P.iCycles i ≫ a.f i = z ≫ K.iCycles i := by
    rw [← Category.assoc, singleObjCyclesSelfIso_inv_iCycles, mkHomFromSingle_f,
      Iso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom h (1 : R)).trans (congrArg (K.iCycles i) (one_smul R x))

variable {X Y : DerivedCategory (ModuleCat.{0} R)}

private theorem cl_lift (x : K.cycles i) (f : Q.obj K ⟶ X) (e : Q.obj P ≅ X)
    (a : K ⟶ P) (ha : Q.map a = f ≫ e.inv) :
    H[i].map e.hom (cl P i (cyclesMap a i x)) = H[i].map f (cl K i x) := by
  rw [← cl_map, ← ModuleCat.comp_apply, ← Functor.map_comp, ha, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem cl_pair {x : K.cycles i} {y : L.cycles j}
    (w : (K ⊗ L).cycles (i+j))
    (hw : (K ⊗ L).iCycles (i+j) w = pureTensor K L rfl (K.iCycles i x) (L.iCycles j y))
    (a : K ⟶ P) (b : L ⟶ N)
    (z : P.cycles i ⊗ N.cycles j ⟶ (P ⊗ N).cycles (i+j))
    (hz : z ≫ (P ⊗ N).iCycles (i+j) =
      (P.iCycles i ⊗ₘ N.iCycles j) ≫ ιTensorObj P N i j (i+j) rfl) :
    H[i+j].map (Q.map (a ⊗ₘ b)) (cl (K ⊗ L) (i+j) w) =
      cl (P ⊗ N) (i+j) (z (cyclesMap a i x ⊗ₜ[R] cyclesMap b j y)) := by
  apply cl_eq
  rw [hw, pure_map, ← ModuleCat.comp_apply z, hz, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul,
    ← ModuleCat.comp_apply (cyclesMap a i), ← ModuleCat.comp_apply (cyclesMap b j),
    cyclesMap_i, cyclesMap_i]
  rfl

-- Compare the representatives of Stacks 068H with two maps from projective
-- complexes. We will use only the free rank-one complexes in single degrees.
private theorem tensor_cl [K.IsKProjective] [L.IsKProjective] (hK : K.KFlat) (hL : L.KFlat)
    (f : Q.obj K ⟶ X) (g : Q.obj L ⟶ Y) (x : K.cycles i) (y : L.cycles j)
    (w : (K ⊗ L).cycles (i+j))
    (hw : (K ⊗ L).iCycles (i+j) w = pureTensor K L rfl (K.iCycles i x) (L.iCycles j y)) :
    (cohomologyTensorProduct X Y i j).map
        (H[i].map f (cl K i x) ⊗ₜ[R] H[j].map g (cl L j y)) =
      H[i+j].map (((T).comparison K L hK hL).inv ≫ tensorMap f g) (cl (K ⊗ L) (i+j) w) := by
  obtain ⟨P, N, hP, hN, e, d, z, hz, hm⟩ := cohomologyTensorProduct_map_cocycles X Y i j
  obtain ⟨a, ha⟩ := TorCrossProduct.exists_lift_of_isKProjective K P (f ≫ e.inv)
  obtain ⟨b, hb⟩ := TorCrossProduct.exists_lift_of_isKProjective L N (g ≫ d.inv)
  let t := tensorMap e.inv d.inv ≫ ((T).comparison P N hP hN).hom
  have ht : (((T).comparison K L hK hL).inv ≫ tensorMap f g) ≫ t = Q.map (a ⊗ₘ b) := by
    dsimp only [t]
    rw [Category.assoc, tensorMap_comp_assoc, ← ha, ← hb, tensorMap, Category.assoc,
      (T).comparison_naturality a b hK hP hL hN, Iso.inv_hom_id_assoc]
    rfl
  apply (ModuleCat.mono_iff_injective (H[i+j].map t)).mp inferInstance
  rw [← ModuleCat.comp_apply (H[i+j].map _) (H[i+j].map t), ← Functor.map_comp, ht, cl_pair w hw a b z hz]
  have he := ConcreteCategory.congr_hom hm (cyclesMap a i x ⊗ₜ[R] cyclesMap b j y)
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at he
  rw [← cl_lift x f e a ha, ← cl_lift y g d b hb]
  apply (ModuleCat.mono_iff_injective (F[i+j].hom.app (P ⊗ N))).mp inferInstance
  unfold cl
  rw [← ModuleCat.comp_apply (F[i+j].inv.app _), Iso.inv_hom_id_app]
  dsimp only [t, tensorMap]
  rw [Category.assoc]
  exact he

private theorem cupH_cycles (B : SimplexCategory ⥤ CommAlgCat.{0} R)
    (x : (A B).cycles i) (y : (A B).cycles j) (z : (A B).cycles (i+j))
    (hz : (awMap B).f (i+j) (pureTensor (A B) (A B) rfl
      ((A B).iCycles i x) ((A B).iCycles j y)) = (A B).iCycles (i+j) z) :
    cupH (cupD B) i j (cl (A B) i x) (cl (A B) j y) = cl (A B) (i+j) z := by
  obtain ⟨P, hP, hPf, a, u, hu⟩ := cycle_source x
  obtain ⟨N, hN, hNf, b, w, hw⟩ := cycle_source y
  obtain ⟨m, hm⟩ := exists_tensorCycles P N i j
  let t := m (u ⊗ₜ[R] w)
  have ht : (P ⊗ N).iCycles (i+j) t =
      pureTensor P N rfl (P.iCycles i u) (N.iCycles j w) :=
    ConcreteCategory.congr_hom hm (u ⊗ₜ[R] w)
  have h : H[i+j].map (Q.map ((a ⊗ₘ b) ≫ awMap B)) (cl (P ⊗ N) (i+j) t) =
      cl (A B) (i+j) z := by
    apply cl_eq
    rw [comp_f, ModuleCat.comp_apply, ht, pure_map, hu, hw, hz]
  change H[i+j].map (cupD B) ((cohomologyTensorProduct _ _ i j).map
    (cl (A B) i x ⊗ₜ[R] cl (A B) j y)) = _
  rw [← cl_eq a u x hu, ← cl_eq b w y hw, tensor_cl hPf hNf _ _ u w t ht,
    ← ModuleCat.comp_apply, ← Functor.map_comp, Category.assoc, cupD_spec B a b hPf hNf,
    Iso.inv_hom_id_assoc, h]

end Cycles

section Comparison
open Masullo.ADI.Scholze.Construction
local notation "pt" => FintypeCat.of (Fin 1)
local notation "two" => FintypeCat.of (Fin 1 ⊕ Fin 1)
local notation "RH" => CommRingCat.of Habiro
local notation "Cx" => CochainComplex (ModuleCat Habiro : Type 1) ℤ
local notation "H[" p "]" => DerivedCategory.homologyFunctor (ModuleCat Habiro) p
local notation "F[" p "]" => DerivedCategory.homologyFunctorFactors (ModuleCat Habiro) p
local notation "RA" => RelativeAlgebra.functor Habiro
local notation "alt" => RelativeAlgebra.toAlternating Habiro

variable (B : SimplexCategory ⥤ CommAlgCat.{0} Habiro)

private theorem faces (p q : ℕ) (x : B.obj ⦋p⦌) (y : B.obj ⦋q⦌) :
    (B.map (AW.front (show p+q=p+q from rfl))).hom x *
      (B.map (AW.back (show p+q=p+q from rfl))).hom y = aw B rfl x y := by
  have f : AW.front (show p+q=p+q from rfl) =
      SimplexCategory.subinterval 0 p (by omega : 0+p ≤ p+q) := by
    ext (k : Fin (p+1)) : 3
    rfl
  have g : AW.back (show p+q=p+q from rfl) =
      SimplexCategory.subinterval p q (le_refl (p+q)) := by
    ext (k : Fin (q+1)) : 3
    apply Fin.ext
    exact Nat.add_comm _ _
  rw [f, g]
  rfl

private theorem moveDegree {K : Cx} (g : K ⟶ A B) {p q n : ℤ} (h : p+q = n)
    (x : (A B).X p) (y : (A B).X q) (z : K.X (p+q))
    (e : g.f n ((K.XIsoOfEq h).hom z) = (awMap B).f n (pureTensor (A B) (A B) h x y)) :
    g.f (p+q) z = (awMap B).f (p+q) (pureTensor (A B) (A B) rfl x y) := by
  subst n
  exact e

private theorem paired :
    let D := (RA).obj B
    let f := (alt).app B
    ∃ g : D.level two ⟶ A B,
      D.rename (I := pt) (J := two) Function.Embedding.inl ≫ g = f ∧
      ∀ (p q : ℕ) (x : (D.level pt).X p) (y : (D.level pt).X q),
        g.f ((p : ℤ)+q) (D.mul pt pt p q x y) =
          (awMap B).f ((p : ℤ)+q) (pureTensor (A B) (A B) rfl (f.f p x) (f.f q y)) := by
  intro D f
  obtain ⟨g, hg, h⟩ := AW.cup_comparison B _ _ (AW.toAlternating_isCup B)
  refine ⟨g, hg, fun p q x y => moveDegree B g (Nat.cast_add p q).symm _ _ _ ?_⟩
  let u := (CosimplicialCup.cochain B p).symm (f.f p x)
  let v := (CosimplicialCup.cochain B q).symm (f.f q y)
  have hu : CosimplicialCup.cochain B p u = f.f p x := LinearEquiv.apply_symm_apply _ _
  have hv : CosimplicialCup.cochain B q v = f.f q y := LinearEquiv.apply_symm_apply _ _
  erw [← hu, ← hv, awMap_pure B (show p+q=p+q from rfl)]
  exact ((CosimplicialCup.cochain B (p+q)).symm_apply_eq).mp ((h p q x y).trans (faces B p q u v))

private theorem cycle_rep (K : Cx) {p : ℤ} (x : K.cycles p) :
    Represents (R := RH) (X := K) (K.homologyπ p x) (K.iCycles p x) :=
  ConcreteCategory.congr_hom (K.homology_π_ι p) x

private theorem paired_class {D : ChainAlgebra RH}
    (f : D.level pt ⟶ A B) (g : D.level two ⟶ A B)
    (hg : D.rename (I := pt) (J := two) Function.Embedding.inl ≫ g = f)
    (p q : ℤ) (a : (D.level pt).homology p) (b : (D.level pt).homology q)
    (h : ∀ (x : (D.level pt).X p) (y : (D.level pt).X q),
      g.f (p+q) (D.mul pt pt p q x y) =
        (awMap B).f (p+q) (pureTensor (A B) (A B) rfl (f.f p x) (f.f q y))) :
    F[p+q].inv.app (A B) (homologyMap f (p+q) (singletonProduct D p q a b)) =
      cupH (cupD B) p q (F[p].inv.app (A B) (homologyMap f p a))
        (F[q].inv.app (A B) (homologyMap f q b)) := by
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective ((D.level pt).homologyπ p)).mp inferInstance a
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective ((D.level pt).homologyπ q)).mp inferInstance b
  let u := cyclesMap f p x
  let v := cyclesMap f q y
  obtain ⟨m, hm⟩ := exists_tensorCycles (A B) (A B) p q
  let t := m (u ⊗ₜ[Habiro] v)
  let z := cyclesMap (awMap B) (p+q) t
  have ht : (A B ⊗ A B).iCycles (p+q) t =
      pureTensor (A B) (A B) rfl ((A B).iCycles p u) ((A B).iCycles q v) :=
    ConcreteCategory.congr_hom hm (u ⊗ₜ[Habiro] v)
  have hz : (awMap B).f (p+q) (pureTensor (A B) (A B) rfl
      ((A B).iCycles p u) ((A B).iCycles q v)) = (A B).iCycles (p+q) z := by
    rw [← ht]
    exact (ConcreteCategory.congr_hom (cyclesMap_i (awMap B) (p+q)) t).symm
  have he := (mul_rep D pt pt p q (cycle_rep _ x) (cycle_rep _ y)).map g
  have hx : f.f p ((D.level pt).iCycles p x) = (A B).iCycles p u :=
    (ConcreteCategory.congr_hom (cyclesMap_i f p) x).symm
  have hy : f.f q ((D.level pt).iCycles q y) = (A B).iCycles q v :=
    (ConcreteCategory.congr_hom (cyclesMap_i f q) y).symm
  erw [h, hx, hy, hz] at he
  have e := he.unique (cycle_rep (A B) z)
  have hs (a : (D.level pt).homology p) (b : (D.level pt).homology q) :
      homologyMap f (p+q) (singletonProduct D p q a b) =
        homologyMap g (p+q) (External.mul D pt pt p q a b) := by
    rw [← hg, homologyMap_comp, ModuleCat.comp_apply, ← singletonInclusion,
      singletonProduct_spec]
  have h₁ := ConcreteCategory.congr_hom (homologyπ_naturality f p) x
  have h₂ := ConcreteCategory.congr_hom (homologyπ_naturality f q) y
  simp only [ModuleCat.comp_apply] at h₁ h₂
  erw [hs, e, h₁, h₂]
  exact (cupH_cycles B u v z hz).symm

private theorem negClass {K : Cx} (f : K ⟶ A B) (hf : QuasiIso f)
    (n : ℕ) (x : K.homology (Int.negSucc n)) : x = 0 := by
  have h := (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp hf (Int.negSucc n))
  apply (ConcreteCategory.bijective_of_isIso (homologyMap f (Int.negSucc n))).injective
  have hz : Subsingleton ((A B).X (Int.negSucc n)) := ModuleCat.isZero_iff_subsingleton.mp
    (((affineCochains Habiro).obj B).isZero_extend_X ComplexShape.embeddingUpNat _ (fun i => by
      rw [ComplexShape.embeddingUpNat_f]
      omega))
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective ((A B).homologyπ (Int.negSucc n))).mp
    inferInstance (homologyMap f (Int.negSucc n) x)
  have h0 : y = 0 := (ModuleCat.mono_iff_injective ((A B).iCycles _)).mp inferInstance
    (Subsingleton.elim _ _)
  rw [← hy, h0, map_zero, map_zero]

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The singleton product for
an arbitrary cosimplicial ℋ-algebra goes to the derived cup. -/
theorem singleton_alternating_cup (p q : ℤ) :
    let D := (RA).obj B
    let f := (alt).app B
    ∀ (x : (D.level pt).homology p) (y : (D.level pt).homology q),
      F[p+q].inv.app (A B) (homologyMap f (p+q) (singletonProduct D p q x y)) =
        cupH (cupD B) p q (F[p].inv.app (A B) (homologyMap f p x))
          (F[q].inv.app (A B) (homologyMap f q y)) := by
  intro D f x y
  have hf := RelativeAlgebra.quasiIso_toAlternating_app Habiro B
  cases p with
  | negSucc p =>
    rw [negClass B f hf p x]
    erw [map_zero (singletonProduct D _ _), LinearMap.zero_apply, map_zero, map_zero,
      map_zero, map_zero, map_zero, LinearMap.zero_apply]
  | ofNat p =>
    cases q with
    | negSucc q =>
      rw [negClass B f hf q y]
      erw [map_zero (singletonProduct D _ _ x), map_zero, map_zero, map_zero, map_zero, map_zero]
    | ofNat q =>
      obtain ⟨g, hg, h⟩ := paired B
      exact paired_class B f g hg _ _ x y (h p q)

end Comparison

/-- The change of coordinates used in the site product comparison is
an isomorphism in every degree. -/
theorem siteRealizedClass_isIso (Y : Descent.smoothSchemes.FullSubcategory) (p : ℤ) :
    IsIso (siteRealizedClass Y p) := by
  let f := (RelativeAlgebra.toAlternating Habiro).app (siteNerve Y)
  have h : IsIso (homologyMap f p) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp
      (RelativeAlgebra.quasiIso_toAlternating_app Habiro (siteNerve Y)) p)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) p
  let F := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Habiro) p
  exact IsIso.comp_isIso' ((singletonBEGraded (siteAlg Y)).iso p).isIso_inv
    (IsIso.comp_isIso' (IsIso.comp_isIso' h (F.app (A (siteNerve Y))).isIso_inv)
      (H.map_isIso (siteCochains Y).hom))

/-- Paper: Complete I.2.1.2.1, pp. 55–56, c4. On crystalline cohomology
the product induced by the Barratt–Eccles binary operation agrees with
the Alexander–Whitney product of the specified site resolution. -/
theorem siteBE_product (Y : Descent.smoothSchemes.FullSubcategory) (p q : ℤ)
    (x : (siteBEAlgebra Y).X.homology p) (y : (siteBEAlgebra Y).X.homology q) :
    siteRealizedClass Y (p+q) ((siteBEAlgebra Y).product p q x y) =
      cupH (μsite Y) p q (siteRealizedClass Y p x) (siteRealizedClass Y q y) :=
  (siteProduct_iff Y p q).mpr (singleton_alternating_cup (siteNerve Y) p q) x y

end Masullo.Complete.EInfinity
