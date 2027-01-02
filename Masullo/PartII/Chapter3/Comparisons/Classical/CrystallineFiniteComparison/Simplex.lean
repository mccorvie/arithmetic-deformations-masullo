module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import Masullo.PartII.Chapter3.Completed.DeRhamComparison_Imports

/-!
The simplex direction of chart descent. The contracting homotopy and the
two edge arguments below are adapted from the private proofs of ADIV §3.2
in Sec3. Here the ring is arbitrary and we retain the whole diagram on
the chart variable, without choosing a target resolution or a cycle.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical

universe u

section
open AlgebraicTopology SimplexCategory
open scoped Simplicial

/-- Adjoin a new least vertex to a simplex. -/
private def addVertex {a b : SimplexCategory} (g : a ⟶ b) : ⦋a.len+1⦌ ⟶ ⦋b.len+1⦌ :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases 0 (fun i => (g.toOrderHom i).succ), by
      intro i j h
      cases i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim (not_lt_of_ge h (Fin.succ_pos i))
        | succ j =>
          exact Fin.succ_le_succ_iff.mpr (g.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h))⟩

private def decalage : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len+1⦌
  map g := addVertex g
  map_id a := by
    ext i : 3
    cases i using Fin.cases <;> rfl
  map_comp g h := by
    ext i : 3
    cases i using Fin.cases <;> rfl

private theorem decalage_delta {n : ℕ} (i : Fin (n+2)) :
    decalage.map (δ i) = δ i.succ := by
  ext j : 3
  cases j using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero i).symm
  | succ j => exact (Fin.succ_succAbove_succ i j).symm

private def skipVertex : 𝟭 SimplexCategory ⟶ decalage where
  app a := δ (0 : Fin (a.len+2))
  naturality {a b} g := by
    ext i : 3
    change (0 : Fin (b.len+2)).succAbove (g.toOrderHom i) =
      (addVertex g).toOrderHom ((0 : Fin (a.len+2)).succAbove i)
    rw [Fin.succAbove_zero, Fin.succAbove_zero]
    rfl

variable {V : Type*} [Category* V] [Abelian V]

/-- Restriction to the old vertices is split in each degree by a codegeneracy.
For an injective cosimplicial object we can choose a natural retraction. -/
private theorem extra_degeneracy (L : SimplexCategory ⥤ V) [Injective L] :
    ∃ s : decalage ⋙ L ⟶ L, Functor.whiskerRight skipVertex L ≫ s = 𝟙 L := by
  let v : L ⟶ decalage ⋙ L := Functor.whiskerRight skipVertex L
  have : Mono v := by
    apply (NatTrans.mono_iff_mono_app' _ _).mpr
    intro a
    apply mono_of_mono_fac (f := L.map (σ (0 : Fin (a.len+1)))) (h := 𝟙 (L.obj a))
    change L.map (δ (Fin.castSucc (0 : Fin (a.len+1)))) ≫ L.map (σ _) = _
    rw [← L.map_comp, δ_comp_σ_self, L.map_id]
  exact ⟨Injective.factorThru (𝟙 L) v, Injective.comp_factorThru _ _⟩

private theorem contraction_quasi {D : Type*} [Category D] [Abelian D]
    (K : CochainComplex D ℕ) (M : D)
    (ε : K.X 0 ⟶ M) (η : M ⟶ K.X 0) (s : ∀ n, K.X (n + 1) ⟶ K.X n)
    (hη : η ≫ K.d 0 1 = 0) (hsplit : η ≫ ε = 𝟙 M)
    (hz : K.d 0 1 ≫ s 0 + ε ≫ η = 𝟙 (K.X 0))
    (hs : ∀ n, K.d (n + 1) (n + 2) ≫ s (n + 1) + s n ≫ K.d n (n + 1) = 𝟙 _) :
    QuasiIso ((CochainComplex.fromSingle₀Equiv K M).symm ⟨η, hη⟩) := by
  let p := (CochainComplex.toSingle₀Equiv K M).symm ε
  let q := (CochainComplex.fromSingle₀Equiv K M).symm ⟨η, hη⟩
  have hp : p.f 0 = ε := CochainComplex.toSingle₀Equiv_symm_apply_f_zero _
  have hq : q.f 0 = η := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have hinv : q ≫ p = 𝟙 _ := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, hp, hq]
    exact hsplit
  let H : Homotopy (𝟙 K) (p ≫ q) :=
    { hom i := match i with
        | 0 => fun _ => 0
        | n + 1 => Pi.single (M := fun j => K.X (n + 1) ⟶ K.X j) n (s n)
      zero i j hij := by
        cases i with
        | zero => rfl
        | succ n =>
          exact Pi.single_eq_of_ne (fun h : j = n => hij (by subst j; rfl)) _
      comm i := by
        cases i with
        | zero =>
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, hp, hq,
            Pi.single_eq_same, add_zero] using hz.symm
        | succ n =>
          have hpn : p.f (n + 1) = 0 := CochainComplex.toSingle₀Equiv_symm_apply_f_succ _ _
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, hpn, zero_comp,
            Pi.single_eq_same, add_zero] using (hs n).symm }
  exact homotopyEquivalences_le_quasiIso _ _ _
    ⟨⟨q, p, Homotopy.ofEq hinv, H.symm⟩, rfl⟩

private theorem alternating_d (L : SimplexCategory ⥤ V) (n : ℕ) :
    ((alternatingCofaceMapComplex V).obj L).d n (n+1) = AlternatingCofaceMapComplex.objD L n := by
  exact CochainComplex.of_d (fun k => L.obj ⦋k⦌) _ n

private theorem alternating_zero (L : SimplexCategory ⥤ V) :
    ((alternatingCofaceMapComplex V).obj L).d 0 1 = L.map (δ (0 : Fin 2)) - L.map (δ (1 : Fin 2)) := by
  erw [alternating_d L 0, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    sub_eq_add_neg]
  rfl

/-- The retraction supplies the contracting homotopy for alternating cofaces.
The component at the new vertex gives the augmentation in degree zero. -/
private theorem cone_quasi (L : SimplexCategory ⥤ V) [Injective L] (M : V)
    (η : M ⟶ L.obj ⦋0⦌) [Mono η]
    (he : η ≫ L.map (δ (0 : Fin 2)) = η ≫ L.map (δ (1 : Fin 2)))
    (h : η ≫ ((alternatingCofaceMapComplex V).obj L).d 0 1 = 0)
    (hl : ∀ s : decalage ⋙ L ⟶ L, ∃ ε : L.obj ⦋0⦌ ⟶ M,
      ε ≫ η = L.map (δ (1 : Fin 2)) ≫ s.app ⦋0⦌) :
    QuasiIso ((CochainComplex.fromSingle₀Equiv ((alternatingCofaceMapComplex V).obj L) M).symm ⟨η, h⟩) := by
  obtain ⟨s, hs⟩ := extra_degeneracy L
  obtain ⟨ε, hε⟩ := hl s
  have hz (n : ℕ) : CosimplicialObject.δ L (0 : Fin (n+2)) ≫ s.app ⦋n⦌ = 𝟙 _ :=
    NatTrans.congr_app hs ⦋n⦌
  have hu (n : ℕ) (i : Fin (n+2)) :
      CosimplicialObject.δ L i.succ ≫ s.app ⦋n+1⦌ = s.app ⦋n⦌ ≫ CosimplicialObject.δ L i := by
    have hn := s.naturality (δ i)
    rw [Functor.comp_map, decalage_delta] at hn
    exact hn
  refine contraction_quasi ((alternatingCofaceMapComplex V).obj L) M ε η (fun n => s.app ⦋n⦌) h ?_ ?_ ?_
  · apply (cancel_mono η).mp
    erw [Category.assoc, hε, ← Category.assoc, ← he, Category.assoc, hz, Category.comp_id, Category.id_comp]
  · erw [alternating_zero L, Preadditive.sub_comp, hz, hε, sub_add_cancel]
    rfl
  · intro n
    erw [alternating_d L (n+1), alternating_d L n]
    let r (k : ℕ) : L.obj ⦋k+1⦌ ⟶ L.obj ⦋k⦌ := s.app ⦋k⦌
    change AlternatingCofaceMapComplex.objD L (n+1) ≫ r (n+1) +
      r n ≫ AlternatingCofaceMapComplex.objD L n = 𝟙 (L.obj ⦋n+1⦌)
    simp only [AlternatingCofaceMapComplex.objD, Preadditive.comp_sum, Preadditive.sum_comp,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    erw [Fin.sum_univ_succ fun i : Fin (n+3) =>
      (-1 : ℤ) ^ i.val • (CosimplicialObject.δ L i ≫ r (n+1))]
    have h₀ : CosimplicialObject.δ L (0 : Fin (n+3)) ≫ r (n+1) = 𝟙 _ := hz _
    have h₁ (i : Fin (n+2)) : CosimplicialObject.δ L i.succ ≫ r (n+1) =
        r n ≫ CosimplicialObject.δ L i := hu _ i
    simp only [Fin.val_zero, pow_zero, one_zsmul, h₀, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, h₁, Finset.sum_neg_distrib]
    abel

private def otherVertex (L : SimplexCategory ⥤ V) :
    (Functor.const _).obj (L.obj ⦋0⦌) ⟶ decalage ⋙ L where
  app n := L.map (SimplexCategory.const _ _ 0)
  naturality {i j} g := by
    erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, ← L.map_comp]
    rfl

private theorem cone_killed {L : SimplexCategory ⥤ V} (c : Cone L) :
    c.π.app ⦋0⦌ ≫ ((alternatingCofaceMapComplex V).obj L).d 0 1 = 0 := by
  erw [alternating_zero, Preadditive.comp_sub, c.w, c.w, sub_self]

private theorem cone_edge {L : SimplexCategory ⥤ V} [Injective L] (c : Cone L) (hc : IsLimit c) :
    QuasiIso ((CochainComplex.fromSingle₀Equiv ((alternatingCofaceMapComplex V).obj L) c.pt).symm
      ⟨_, cone_killed c⟩) := by
  have : Mono (c.π.app ⦋0⦌) := by
    constructor
    intro Z a b e
    apply hc.hom_ext
    intro n
    rw [← c.w (SimplexCategory.const ⦋0⦌ n 0), ← Category.assoc, e, Category.assoc]
  apply cone_quasi L _ _ (by rw [c.w, c.w])
  intro s
  let d : Cone L := ⟨L.obj ⦋0⦌, otherVertex L ≫ s⟩
  refine ⟨hc.lift d, (hc.fac d ⦋0⦌).trans ?_⟩
  change L.map (SimplexCategory.const _ _ 0) ≫ _ = _
  erw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = δ (1 : Fin 2) from SimplexCategory.Hom.ext_zero_left _ _]
  rfl

variable {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]
local notation "V₀" => ModuleCat R
local notation "p₁" => CategoryTheory.Prod.fst C SimplexCategory
local notation "L₁" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R)) p₁

private def simplexObject (D : C × SimplexCategory ⥤ V₀) :=
  (Functor.curry.obj D).flip

private def simplexCone (D : C × SimplexCategory ⥤ V₀) : Cone (simplexObject D) where
  pt := (p₁).ran.obj D
  π :=
    { app n := Functor.whiskerLeft (CategoryTheory.Prod.sectL C n) ((p₁).ranCounit.app D)
      naturality := by
        intro i j g
        refine NatTrans.ext (funext fun c => ?_)
        have h := ((p₁).ranCounit.app D).naturality (CategoryTheory.Prod.mkHom (𝟙 c) g)
        change ((p₁).ran.obj D).map (𝟙 c) ≫ _ = _ at h
        erw [CategoryTheory.Functor.map_id, Category.id_comp] at h
        erw [Functor.const_obj_map, Category.id_comp]
        exact h }

private def coneMap {D : C × SimplexCategory ⥤ V₀} (s : Cone (simplexObject D)) :
    (L₁).obj s.pt ⟶ D where
  app i := (s.π.app i.2).app i.1
  naturality {i j} g := by
    have h := NatTrans.congr_app (s.w g.2) j.1
    change s.pt.map g.1 ≫ _ = _ ≫ _
    erw [← h, NatTrans.comp_app, ← Category.assoc, (s.π.app i.2).naturality, Category.assoc]
    change _ ≫ D.map (CategoryTheory.Prod.mkHom g.1 (𝟙 i.2)) ≫
      D.map (CategoryTheory.Prod.mkHom (𝟙 j.1) g.2) = _
    rw [← D.map_comp]
    congr 2
    exact Prod.ext (Category.comp_id _) (Category.id_comp _)

/-- A right Kan extension along the first projection is the limit over
simplices in the category of diagrams on the first factor. -/
private def simplexLimit (D : C × SimplexCategory ⥤ V₀) : IsLimit (simplexCone D) where
  lift s := ((p₁).ranAdjunction V₀).homEquiv _ _ (coneMap s)
  fac s n := by
    let d := (p₁).ranAdjunction V₀
    have h := (d.homEquiv _ _).symm_apply_apply (coneMap s)
    rw [Adjunction.homEquiv_counit, show d.counit = _ from (p₁).ranAdjunction_counit _] at h
    exact NatTrans.ext (funext fun c => NatTrans.congr_app h (c,n))
  uniq s m h := by
    let d := (p₁).ranAdjunction V₀
    apply (d.homEquiv _ _).symm.injective
    erw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, show d.counit = _ from (p₁).ranAdjunction_counit _]
    exact NatTrans.ext (funext fun i => NatTrans.congr_app (h i.2) i.1)

private theorem simplex_injective (D : C × SimplexCategory ⥤ V₀) [Injective D] :
    Injective (simplexObject D) :=
  (Functor.currying.symm.trans Functor.flipping).functor.injective_obj D

open Preadditive HomologicalComplex₂
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] AffineCris.cochainSigns

/-- The signs for the total differential are those of the edge criteria
in GB §5, with resolution degree first. -/
private theorem edge_d [HasCountableCoproducts V] (B : HomologicalComplex₂ V upN upN)
    (p q n : ℕ) (h : p + q = n) (h₁ : p + 1 + q = n + 1) (h₂ : p + (q + 1) = n + 1) :
    B.ιTotal upN p q n h ≫ (B.total upN).d n (n+1) =
      (B.d p (p+1)).f q ≫ B.ιTotal upN (p+1) q (n+1) h₁ +
        ComplexShape.ε₂ upN upN upN (p, q) •
          ((B.X p).d q (q+1) ≫ B.ιTotal upN p (q+1) (n+1) h₂) := by
  rw [HomologicalComplex₂.total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel p (p+1) from rfl) q (n+1) h₁,
    B.d₂_eq upN p (show (upN).Rel q (q+1) from rfl) (n+1) h₂]
  exact congrArg (fun x ↦ x + _) (one_smul ℤˣ _)

private def edge_map [HasCountableCoproducts V] (G : CochainComplex V ℕ)
    (B : HomologicalComplex₂ V upN upN)
    (f : ((CochainComplex.single₀ V).mapHomologicalComplex upN).obj G ⟶ B)
    (hf : ∀ p, QuasiIso (f.f p)) :
    {t : G ⟶ B.total upN // QuasiIso t} := by
  let k (p : ℕ) := (f.f p).f 0
  have hh (p : ℕ) : k p ≫ (B.d p (p+1)).f 0 = G.d p (p+1) ≫ k (p+1) := by
    have h := congrArg (fun g => g.f 0) (f.comm p (p+1))
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
    erw [CochainComplex.single₀_map_f_zero] at h
    exact h
  have hv (p : ℕ) : k p ≫ (B.X p).d 0 1 = 0 := by
    have h := (f.f p).comm 0 1
    erw [HomologicalComplex.single_obj_d, zero_comp] at h
    exact h
  let t : G ⟶ B.total upN :=
    CochainComplex.ofHom (fun p => k p ≫ B.ιTotal upN p 0 p rfl) (fun p => by
      symm
      rw [Category.assoc, edge_d B p 0 p rfl rfl (by omega), comp_add, ← Category.assoc (k p),
        hh, Category.assoc, Linear.comp_units_smul, ← Category.assoc (k p), hv, zero_comp,
        smul_zero, add_zero])
  exact ⟨t, AffineCris.quasiIso_of_rowEdge G f hf t (fun p => rfl)⟩

/-- The ordinary alternating coface complex, retaining the chart variable. -/
@[expose] public def simplexComplex :
    (C × SimplexCategory ⥤ ModuleCat.{u} R) ⥤ CochainComplex (C ⥤ ModuleCat.{u} R) ℕ :=
  Functor.curry ⋙ Functor.flipping.functor ⋙ alternatingCofaceMapComplex _

private instance simplexComplex_zero : (simplexComplex (C := C) (R := R)).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext n : 1
    rfl

private def simplexAug (D : C × SimplexCategory ⥤ ModuleCat.{u} R) :
    (CochainComplex.single₀ _).obj ((p₁).ran.obj D) ⟶ simplexComplex.obj D :=
  (CochainComplex.fromSingle₀Equiv (simplexComplex.obj D) _).symm ⟨_, cone_killed (simplexCone D)⟩

private theorem simplexAug_zero (D : C × SimplexCategory ⥤ ModuleCat.{u} R) :
    (simplexAug D).f 0 = (simplexCone D).π.app ⦋0⦌ :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private theorem simplexAug_quasi (D : C × SimplexCategory ⥤ ModuleCat.{u} R) [Injective D] :
    QuasiIso (simplexAug D) := by
  have := simplex_injective D
  exact cone_edge (simplexCone D) (simplexLimit D)

private def edgeFamily {G : CochainComplex V ℕ} {B : HomologicalComplex₂ V upN upN}
    (l : ∀ n, (CochainComplex.single₀ _).obj (G.X n) ⟶ B.X n)
    (h : ∀ p q, (l p).f 0 ≫ (B.d p q).f 0 = G.d p q ≫ (l q).f 0) :
    ((CochainComplex.single₀ V).mapHomologicalComplex upN).obj G ⟶ B where
  f := l
  comm' p q _ := by
    apply HomologicalComplex.from_single_hom_ext
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero]
    exact h p q

local notation "dB" => Functor.mapHomologicalComplex simplexComplex upN
local notation "ranC" => Functor.mapHomologicalComplex (Functor.ran p₁) upN

/-- The edge from the limit of an injective resolution is a quasi-isomorphism
by the contraction of the augmented coface complexes. -/
private def simplex_left (J : CochainComplex (C × SimplexCategory ⥤ ModuleCat.{u} R) ℕ)
    [∀ n, Injective (J.X n)] :
    let B : HomologicalComplex₂ (C ⥤ ModuleCat.{u} R) upN upN := (dB).obj J
    {t : (ranC).obj J ⟶ B.total upN // QuasiIso t} := by
  intro B
  let l : ∀ n, (CochainComplex.single₀ _).obj (((ranC).obj J).X n) ⟶ B.X n :=
    fun n => simplexAug (J.X n)
  have h (p q : ℕ) : (l p).f 0 ≫ (B.d p q).f 0 = ((ranC).obj J).d p q ≫ (l q).f 0 := by
    dsimp only [l]
    erw [simplexAug_zero, simplexAug_zero]
    apply NatTrans.ext
    funext i
    exact (NatTrans.congr_app ((p₁).ranCounit.naturality (J.d p q)) (i,⦋0⦌)).symm
  exact edge_map _ B (edgeFamily l h) (fun n => simplexAug_quasi (J.X n))

private def atSimplex (n : ℕ) :
    (C × SimplexCategory ⥤ ModuleCat.{u} R) ⥤ C ⥤ ModuleCat.{u} R :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.sectL C ⦋n⦌)

private instance atSimplex_additive (n : ℕ) : (atSimplex (C := C) (R := R) n).Additive := by
  unfold atSimplex
  infer_instance

/-- The other edge is a quasi-isomorphism since evaluation at a simplex
is exact. The two inclusions at degree zero have the same target summand. -/
private def simplex_right {D : C × SimplexCategory ⥤ ModuleCat.{u} R}
    (J : InjectiveResolution D) :
    let B : HomologicalComplex₂ (C ⥤ ModuleCat.{u} R) upN upN := (dB).obj J.cocomplex
    {t : simplexComplex.obj D ⟶ B.total upN // QuasiIso t} := by
  intro B
  let G := simplexComplex.obj D
  let l (n : ℕ) : (CochainComplex.single₀ _).obj (G.X n) ⟶ B.flip.X n :=
    (HomologicalComplex.singleMapHomologicalComplex (atSimplex n) upN 0).inv.app D ≫
      ((atSimplex n).mapHomologicalComplex _).map J.ι
  have hl (n : ℕ) : (l n).f 0 = (atSimplex n).map (J.ι.f 0) := by
    dsimp only [l]
    erw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Category.assoc, Functor.mapHomologicalComplex_map_f]
    simp
    erw [Category.id_comp, Category.id_comp]
  have h (p q : ℕ) : (l p).f 0 ≫ (B.flip.d p q).f 0 = G.d p q ≫ (l q).f 0 := by
    erw [hl, hl]
    exact (simplexComplex.map (J.ι.f 0)).comm p q
  have hq (n : ℕ) : QuasiIso (l n) := by
    have : (atSimplex (C := C) (R := R) n).PreservesHomology := by
      unfold atSimplex
      infer_instance
    exact quasiIso_comp
      ((HomologicalComplex.singleMapHomologicalComplex (atSimplex n) upN 0).inv.app D)
      (((atSimplex n).mapHomologicalComplex _).map J.ι)
  let k (q : ℕ) := (l q).f 0
  have hv (q : ℕ) : k q ≫ (B.d 0 1).f q = 0 := by
    have e := (l q).comm 0 1
    erw [HomologicalComplex.single_obj_d, zero_comp] at e
    exact e
  let t : G ⟶ B.total upN :=
    CochainComplex.ofHom (fun q => k q ≫ B.ιTotal upN 0 q q (Nat.zero_add _)) (fun q => by
      symm
      have hs : ComplexShape.ε₂ upN upN upN (0, q) = 1 := pow_zero (-1 : ℤˣ)
      rw [Category.assoc, edge_d B 0 q q (Nat.zero_add _) (by omega) (Nat.zero_add _),
        hs, one_smul, comp_add, ← Category.assoc (k q), hv, zero_comp, zero_add,
        ← Category.assoc (k q)]
      exact (congrArg (· ≫ _) (h q (q+1))).trans (Category.assoc _ _ _))
  exact ⟨t, AffineCris.quasiIso_of_columnEdge G (edgeFamily (B := B.flip) l h) hq t
    (fun _ => rfl)⟩



/-- Alternating cofaces compute the derived right Kan extension along
the chart projection. Both maps land in the same first-quadrant total complex. -/
public def simplexResolution {D : C × SimplexCategory ⥤ ModuleCat.{u} R}
    (J : InjectiveResolution D) :
    Σ T : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ,
      {a : (ranC).obj J.cocomplex ⟶ T // QuasiIso a} ×
      {b : simplexComplex.obj D ⟶ T // QuasiIso b} :=
  ⟨_, simplex_left J.cocomplex, simplex_right J⟩

/-- Both edge maps into the total complex are natural in morphisms of
injective resolutions, including the underlying diagram morphism. -/
public theorem simplexResolution_natural {D E : C × SimplexCategory ⥤ ModuleCat.{u} R}
    {J : InjectiveResolution D} {K : InjectiveResolution E} {f : D ⟶ E}
    (x : InjectiveResolution.Hom J K f) :
    ∃ w : (simplexResolution J).1 ⟶ (simplexResolution K).1,
      (simplexResolution J).2.1.val ≫ w = (ranC).map x.hom ≫ (simplexResolution K).2.1.val ∧
      (simplexResolution J).2.2.val ≫ w = simplexComplex.map f ≫ (simplexResolution K).2.2.val := by
  let A : HomologicalComplex₂ (C ⥤ ModuleCat.{u} R) upN upN := (dB).obj J.cocomplex
  let B : HomologicalComplex₂ (C ⥤ ModuleCat.{u} R) upN upN := (dB).obj K.cocomplex
  let u : A ⟶ B := (dB).map x.hom
  refine ⟨HomologicalComplex₂.total.map u upN, ?_, ?_⟩
  · ext n : 1
    change ((simplexAug (J.cocomplex.X n)).f 0 ≫ A.ιTotal upN n 0 n rfl) ≫
      (HomologicalComplex₂.total.map u upN).f n =
        (p₁).ran.map (x.hom.f n) ≫ (simplexAug (K.cocomplex.X n)).f 0 ≫ B.ιTotal upN n 0 n rfl
    rw [Category.assoc, HomologicalComplex₂.ιTotal_map, ← Category.assoc, ← Category.assoc,
      simplexAug_zero, simplexAug_zero]
    congr 1
    apply NatTrans.ext
    funext i
    exact (NatTrans.congr_app ((p₁).ranCounit.naturality (x.hom.f n)) (i,⦋0⦌)).symm
  · ext n : 1
    change ((atSimplex n).map (J.ι.f 0) ≫ A.ιTotal upN 0 n n (Nat.zero_add _)) ≫
      (HomologicalComplex₂.total.map u upN).f n =
        (atSimplex n).map f ≫ (atSimplex n).map (K.ι.f 0) ≫ B.ιTotal upN 0 n n (Nat.zero_add _)
    erw [Category.assoc, HomologicalComplex₂.ιTotal_map, ← Category.assoc, ← Category.assoc]
    congr 1
    exact congrArg (atSimplex n).map x.ι_f_zero_comp_hom_f_zero

/-- Paper: Complete, II.3.8.2.1, pp. 208–209. The resolution total is a coproduct
on each diagonal. In these coordinates the two comparison maps enter at (n,0)
and (0,n), respectively. The coefficient degree controls the coface sign. -/
public theorem simplexResolution_summands {D : C × SimplexCategory ⥤ ModuleCat.{u} R}
    (J : InjectiveResolution D) :
    let T := (simplexResolution J).1
    ∃ ι : ∀ (p q n : ℕ), p + q = n → ((simplexComplex.obj (J.cocomplex.X p)).X q ⟶ T.X n),
      (∀ (n : ℕ) (A : C ⥤ ModuleCat.{u} R)
        (f : ∀ (p q : ℕ), p + q = n → ((simplexComplex.obj (J.cocomplex.X p)).X q ⟶ A)),
          ∃! g : T.X n ⟶ A, ∀ p q h, ι p q n h ≫ g = f p q h) ∧
      (∀ (p q n : ℕ) (h : p + q = n) (h₁ : p + 1 + q = n + 1) (h₂ : p + (q + 1) = n + 1),
        ι p q n h ≫ T.d n (n+1) =
          (simplexComplex.map (J.cocomplex.d p (p+1))).f q ≫ ι (p+1) q (n+1) h₁ +
          (-1 : ℤˣ)^p • ((simplexComplex.obj (J.cocomplex.X p)).d q (q+1) ≫ ι p (q+1) (n+1) h₂)) ∧
      (∀ n, (simplexResolution J).2.1.val.f n =
        (simplexComplex.map ((p₁).ranCounit.app (J.cocomplex.X n))).f 0 ≫ ι n 0 n rfl) ∧
      (∀ n, (simplexResolution J).2.2.val.f n =
        (simplexComplex.map (J.ι.f 0)).f n ≫ ι 0 n n (Nat.zero_add n)) := by
  let B : HomologicalComplex₂ (C ⥤ ModuleCat.{u} R) upN upN := (dB).obj J.cocomplex
  refine ⟨fun p q n h => B.ιTotal upN p q n h, ?_, ?_, ?_, fun _ => rfl⟩
  · intro n A f
    refine ⟨B.totalDesc (c₁₂ := upN) (i₁₂ := n) f, ?_, ?_⟩
    · exact fun p q h => B.ι_totalDesc (c₁₂ := upN) (i₁₂ := n) f p q h
    · intro g hg
      apply HomologicalComplex₂.total.hom_ext (K := B) (c₁₂ := upN) (i₁₂ := n)
      exact fun p q h => (hg p q h).trans (B.ι_totalDesc (c₁₂ := upN) (i₁₂ := n) f p q h).symm
  · intro p q n h h₁ h₂
    exact edge_d B p q n h h₁ h₂
  · intro n
    change (simplexAug (J.cocomplex.X n)).f 0 ≫ B.ιTotal upN n 0 n rfl = _
    erw [simplexAug_zero]
    rfl

end

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
