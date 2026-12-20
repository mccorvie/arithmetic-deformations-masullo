module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Extension
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Masullo.GeneralBases.Sec5
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow

/-!
# The derived simplex limit with naturality in the input

Use the extra degeneracy and the two edges of the double complex as in
`Foundations.ChartSite.NaturalComparison`. Here the coefficient category is
itself a diagram category. We keep the unnormalized Čech–Alexander complex
and compare the two edge maps for an arbitrary lift between resolutions.

The first-vertex construction adapts the shifted cosimplicial argument of
`Completed.DeRhamComparison` to diagram categories. It needs the derivative
only in positive simplex degrees, so one can construct it by change of scalars
using the other vertices.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Alternating
open CategoryTheory Limits Opposite
attribute [local instance] HasDerivedCategory.standard

local notation "upN" => ComplexShape.up ℕ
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

open Preadditive HomologicalComplex₂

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

private def edgeFamily {G : CochainComplex V ℕ} {B : HomologicalComplex₂ V upN upN}
    (l : ∀ n, (CochainComplex.single₀ _).obj (G.X n) ⟶ B.X n)
    (h : ∀ p q, (l p).f 0 ≫ (B.d p q).f 0 = G.d p q ≫ (l q).f 0) :
    ((CochainComplex.single₀ V).mapHomologicalComplex upN).obj G ⟶ B where
  f := l
  comm' p q _ := by
    apply HomologicalComplex.from_single_hom_ext
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero]
    exact h p q

variable [HasCountableCoproducts V]
private instance altZero : (alternatingCofaceMapComplex V).PreservesZeroMorphisms where
  map_zero _ _ := by ext n : 1; rfl

local notation "alt" => alternatingCofaceMapComplex V
local notation "dB" => Functor.mapHomologicalComplex (alt) upN

private def tot : CochainComplex (SimplexCategory ⥤ V) ℕ ⥤ CochainComplex V ℕ where
  obj K := total ((dB).obj K) upN
  map f := total.map ((dB).map f) upN
  map_id K := by rw [CategoryTheory.Functor.map_id, total.map_id]
  map_comp f g := by rw [Functor.map_comp, total.map_comp]

private def incl (K : CochainComplex (SimplexCategory ⥤ V) ℕ) (p q n : ℕ) (h : p+q=n) :
    (K.X p).obj ⦋q⦌ ⟶ (tot.obj K).X n :=
  ιTotal ((dB).obj K) upN p q n h

private theorem incl_map {K L : CochainComplex (SimplexCategory ⥤ V) ℕ} (f : K ⟶ L)
    (p q n : ℕ) (h : p+q=n) :
    incl K p q n h ≫ (tot.map f).f n = (f.f p).app ⦋q⦌ ≫ incl L p q n h :=
  ιTotal_map _ _ ((dB).map f) upN p q n h

private theorem left [HasLimitsOfShape SimplexCategory V]
    [(lim (J := SimplexCategory) (C := V)).Additive]
    (K : CochainComplex (SimplexCategory ⥤ V) ℕ) [∀ n, Injective (K.X n)] :
    ∃ t : (lim.mapHomologicalComplex upN).obj K ⟶ tot.obj K, QuasiIso t ∧
      ∀ n, t.f n = limit.π (K.X n) ⦋0⦌ ≫ incl K n 0 n rfl := by
  let B : HomologicalComplex₂ V upN upN := (dB).obj K
  let G := (lim.mapHomologicalComplex upN).obj K
  let l : ∀ n, (CochainComplex.single₀ V).obj (G.X n) ⟶ B.X n := fun n =>
    (CochainComplex.fromSingle₀Equiv ((alt).obj (K.X n)) _).symm
      ⟨_, cone_killed (limit.cone (K.X n))⟩
  have hl (n) : (l n).f 0 = limit.π (K.X n) ⦋0⦌ :=
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have h (p q : ℕ) : (l p).f 0 ≫ (B.d p q).f 0 = G.d p q ≫ (l q).f 0 := by
    rw [hl, hl]
    exact (limit.map_π (K.d p q) _).symm
  let t := edge_map G B (edgeFamily l h) (fun n => cone_edge _ (limit.isLimit (K.X n)))
  exact ⟨t.val, t.property, fun n => congrArg (· ≫ incl K n 0 n rfl) (hl n)⟩

private theorem right {X : SimplexCategory ⥤ V} {K : CochainComplex (SimplexCategory ⥤ V) ℕ}
    (i : (CochainComplex.single₀ _).obj X ⟶ K) [QuasiIso i] :
    ∃ t : (alt).obj X ⟶ tot.obj K, QuasiIso t ∧
      ∀ n, t.f n = (i.f 0).app ⦋n⦌ ≫ incl K 0 n n (Nat.zero_add _) := by
  let B : HomologicalComplex₂ V upN upN := (dB).obj K
  let G := (alt).obj X
  let ev (n : ℕ) := (evaluation SimplexCategory V).obj ⦋n⦌
  let l (n : ℕ) : (CochainComplex.single₀ _).obj (G.X n) ⟶ B.flip.X n :=
    (HomologicalComplex.singleMapHomologicalComplex (ev n) upN 0).inv.app X ≫
      ((ev n).mapHomologicalComplex _).map i
  have hl (n : ℕ) : (l n).f 0 = (ev n).map (i.f 0) := by
    dsimp only [l]
    erw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Category.assoc, Functor.mapHomologicalComplex_map_f]
    simp
    erw [Category.id_comp, Category.id_comp]
  have h (p q : ℕ) : (l p).f 0 ≫ (B.flip.d p q).f 0 = G.d p q ≫ (l q).f 0 := by
    erw [hl, hl]
    exact ((alt).map (i.f 0)).comm p q
  have hq (n : ℕ) : QuasiIso (l n) := by
    have : (ev n).PreservesHomology := by dsimp only [ev]; infer_instance
    exact quasiIso_comp
      ((HomologicalComplex.singleMapHomologicalComplex (ev n) upN 0).inv.app X)
      (((ev n).mapHomologicalComplex _).map i)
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
    (fun _ => rfl), fun n => congrArg (· ≫ incl K 0 n n (Nat.zero_add _)) (hl n)⟩


variable [HasLimitsOfShape SimplexCategory V]
  [EnoughInjectives (SimplexCategory ⥤ V)]

/-- Natural identification of the derived limit in the simplex direction
with the alternating coface complex. -/
public theorem comparison [(lim (J := SimplexCategory) (C := V)).Additive] :
    Nonempty (DerivedCategory.Plus.singleFunctor (SimplexCategory ⥤ V) 0 ⋙
      (lim (J := SimplexCategory) (C := V)).rightDerivedFunctorPlus ≅
      alternatingCofaceMapComplex V ⋙ Extension.localize V) := by
  let I := fun X : SimplexCategory ⥤ V => injectiveResolution X
  choose l hl al using fun X : SimplexCategory ⥤ V => left (I X).cocomplex
  choose r hr ar using fun X : SimplexCategory ⥤ V => right (I X).ι
  refine Extension.compare lim (alt) tot l r hl hr ?_ ?_
  · intro X Y f g _
    apply HomologicalComplex.hom_ext
    intro n
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, al, al, Category.assoc, incl_map, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (limit.map_π (g.f n) ⦋0⦌)
  · intro X Y f g h
    have h₀ : (I X).ι.f 0 ≫ g.f 0 = f ≫ (I Y).ι.f 0 := by
      have v := congrArg (fun u => u.f 0) h
      erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] at v
      exact v
    apply HomologicalComplex.hom_ext
    intro n
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ar, ar, Category.assoc, incl_map, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (NatTrans.congr_app h₀.symm ⦋n⦌)

end


section FirstSlot
open HomologicalComplex HomologicalComplex₂ AlgebraicTopology SimplexCategory Preadditive
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
variable {V : Type*} [Category* V] [Abelian V]

private theorem shifted_face (L : SimplexCategory ⥤ V) {n : ℕ} (i : Fin (n+2)) :
    (decalage ⋙ L).map (δ i) = L.map (δ i.succ) :=
  congrArg L.map (decalage_delta i)

/-- The augmented alternating complex with one distinguished vertex contracts
by merging the first two vertices. No injectivity hypothesis is needed. -/
private theorem shifted_quasi (L : SimplexCategory ⥤ V) :
    let K := (alternatingCofaceMapComplex V).obj (decalage ⋙ L)
    let η := L.map (δ (1 : Fin 2))
    ∃ t : (CochainComplex.single₀ V).obj (L.obj ⦋0⦌) ⟶ K, QuasiIso t ∧ t.f 0 = η := by
  intro K η
  let ε := L.map (σ (0 : Fin 1))
  let M := decalage ⋙ L
  let s (n : ℕ) : M.obj ⦋n+1⦌ ⟶ M.obj ⦋n⦌ := L.map (σ (0 : Fin (n+2)))
  have hη : η ≫ K.d 0 1 = 0 := by
    erw [alternating_zero, comp_sub, shifted_face L (0 : Fin 2), shifted_face L (1 : Fin 2),
       ← L.map_comp, ← L.map_comp, δ_comp_δ_self (i := (1 : Fin 2)), sub_self]
  refine ⟨_, contraction_quasi K _ ε η s hη ?_ ?_ ?_, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _⟩
  · erw [← L.map_comp, δ_comp_σ_succ (i := (0 : Fin 1)), L.map_id]
  · erw [alternating_zero, sub_comp, shifted_face L (0 : Fin 2), shifted_face L (1 : Fin 2),
       ← L.map_comp, ← L.map_comp, δ_comp_σ_succ,
      δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := 0) (by decide),
      L.map_comp, L.map_id, sub_add_cancel]
    rfl
  intro n
  have h₀ : CosimplicialObject.δ M (0 : Fin (n+3)) ≫ s (n+1) = 𝟙 _ := by
    erw [CosimplicialObject.δ, shifted_face L (0 : Fin (n+3)), ← L.map_comp, δ_comp_σ_succ, L.map_id]
    rfl
  have h₁ (i : Fin (n+2)) : CosimplicialObject.δ M i.succ ≫ s (n+1) =
      s n ≫ CosimplicialObject.δ M i := by
    erw [CosimplicialObject.δ, CosimplicialObject.δ, shifted_face L i.succ,
      shifted_face L i, ← L.map_comp, ← L.map_comp,
      δ_comp_σ_of_gt (i := i.succ) (j := 0) (show (0 : Fin (n+2)).castSucc < i.succ from Fin.succ_pos i)]
    rfl
  erw [alternating_d M (n+1), alternating_d M n]
  change AlternatingCofaceMapComplex.objD M (n+1) ≫ s (n+1) +
    s n ≫ AlternatingCofaceMapComplex.objD M n = 𝟙 (M.obj ⦋n+1⦌)
  simp only [AlternatingCofaceMapComplex.objD, comp_sum, sum_comp, comp_zsmul, zsmul_comp]
  erw [Fin.sum_univ_succ fun i : Fin (n+3) =>
    (-1 : ℤ) ^ i.val • (CosimplicialObject.δ M i ≫ s (n+1))]
  simp only [Fin.val_zero, pow_zero, one_zsmul, h₀, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, h₁, Finset.sum_neg_distrib]
  abel

/-- A differential in the first slot need only commute with cofaces
inserting a vertex after that slot. The first coface inserts a constant. -/
public structure SlotDifferential (L : ℕ → SimplexCategory ⥤ V) where
  d (p n : ℕ) : (L p).obj ⦋n⦌ ⟶ (L (p+1)).obj ⦋n⦌
  sq (p n : ℕ) : d p n ≫ d (p+1) n = 0
  comm (p n : ℕ) (i : Fin (n+1)) :
    (L p).map (δ i.succ) ≫ d p (n+1) = d p n ≫ (L (p+1)).map (δ i.succ)
  constant (n : ℕ) : (L 0).map (δ (0 : Fin (n+2))) ≫ d 0 (n+1) = 0

namespace SlotDifferential

variable {L : ℕ → SimplexCategory ⥤ V}

@[expose] public def forms (D : SlotDifferential L) (n : ℕ) : CochainComplex V ℕ :=
  CochainComplex.of (fun p => (L p).obj ⦋n⦌) (fun p => D.d p n) (fun p => D.sq p n)

private def row (p : ℕ) : CochainComplex V ℕ :=
  (alternatingCofaceMapComplex V).obj (decalage ⋙ L p)

private theorem commute_alternating (P Q : SimplexCategory ⥤ V) (n : ℕ)
    (a : P.obj ⦋n⦌ ⟶ Q.obj ⦋n⦌) (b : P.obj ⦋n+1⦌ ⟶ Q.obj ⦋n+1⦌)
    (h : ∀ i : Fin (n+2), P.map (δ i) ≫ b = a ≫ Q.map (δ i)) :
    ((alternatingCofaceMapComplex V).obj P).d n (n+1) ≫ b =
      a ≫ ((alternatingCofaceMapComplex V).obj Q).d n (n+1) := by
  erw [alternating_d, alternating_d]
  change AlternatingCofaceMapComplex.objD P n ≫ b = a ≫ AlternatingCofaceMapComplex.objD Q n
  simp only [AlternatingCofaceMapComplex.objD, sum_comp, comp_sum, zsmul_comp, comp_zsmul,
    CosimplicialObject.δ, h]

private def step (D : SlotDifferential L) (p : ℕ) : row (L := L) p ⟶ row (L := L) (p+1) :=
  CochainComplex.ofHom (fun n => D.d p (n+1)) fun n => by
    apply commute_alternating (decalage ⋙ L p) (decalage ⋙ L (p+1)) n
    intro i
    erw [shifted_face (L p) i, shifted_face (L (p+1)) i]
    exact D.comm p (n+1) i

private def bicomplex (D : SlotDifferential L) : HomologicalComplex₂ V upN upN :=
  CochainComplex.of (row (L := L)) D.step fun p => by
    ext n : 1
    exact D.sq p (n+1)

private theorem bicomplex_d (D : SlotDifferential L) (p : ℕ) :
    D.bicomplex.d p (p+1) = D.step p := CochainComplex.of_d _ _ _

private def edgeUnit (D : SlotDifferential L) (n : ℕ) : (CochainComplex.single₀ V).obj ((L 0).obj ⦋n⦌) ⟶ D.bicomplex.flip.X n :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨(L 0).map (δ (0 : Fin (n+2))), by
    erw [flip_X_d, D.bicomplex_d 0]
    exact D.constant n⟩

public theorem forms_d (D : SlotDifferential L) (n p : ℕ) :
    (D.forms n).d p (p+1) = D.d p n :=
  CochainComplex.of_d (fun k => (L k).obj ⦋n⦌) (fun k => D.d k n) p

private theorem unit_zero (D : SlotDifferential L) (n : ℕ) :
    (D.edgeUnit n).f 0 = (L 0).map (δ (0 : Fin (n+2))) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

variable [HasCountableCoproducts V]

private theorem forms_edge (D : SlotDifferential L) :
    ∃ a : D.forms 0 ⟶ D.bicomplex.total upN, QuasiIso a := by
  choose l hl he using fun p => shifted_quasi (L p)
  have hc (p q : ℕ) : (l p).f 0 ≫ (D.bicomplex.d p q).f 0 = (D.forms 0).d p q ≫ (l q).f 0 := by
    by_cases h : (upN).Rel p q
    · change p+1 = q at h
      subst q
      erw [he, he, D.bicomplex_d, D.forms_d]
      exact D.comm p 0 0
    · erw [D.bicomplex.shape p q h, (D.forms 0).shape p q h, zero_f, comp_zero, zero_comp]
      rfl
  obtain ⟨a, ha⟩ := edge_map (D.forms 0) D.bicomplex (edgeFamily l hc) hl
  exact ⟨a, ha⟩

private theorem coface_edge (D : SlotDifferential L) (hq : ∀ n, QuasiIso (D.edgeUnit n)) :
    let G := (alternatingCofaceMapComplex V).obj (L 0)
    ∃ b : G ⟶ D.bicomplex.total upN, QuasiIso b ∧
      b.f 0 = (L 0).map (δ (0 : Fin 2)) ≫ D.bicomplex.ιTotal upN 0 0 0 rfl := by
  intro G
  let B := D.bicomplex
  have h (p q : ℕ) : (D.edgeUnit p).f 0 ≫ (B.flip.d p q).f 0 = G.d p q ≫ (D.edgeUnit q).f 0 := by
    by_cases hp : (upN).Rel p q
    · change p+1 = q at hp
      subst q
      erw [D.unit_zero, D.unit_zero]
      symm
      apply commute_alternating (L 0) (decalage ⋙ L 0) p
      intro i
      erw [shifted_face (L 0) i, ← (L 0).map_comp, ← (L 0).map_comp, δ_comp_δ (Fin.zero_le i)]
      rfl
    · erw [B.flip.shape p q hp, G.shape p q hp, zero_f, comp_zero, zero_comp]
      rfl
  let k (q : ℕ) : G.X q ⟶ (B.X 0).X q := (D.edgeUnit q).f 0
  have hv (q : ℕ) : k q ≫ (B.d 0 1).f q = 0 := by
    have e := (D.edgeUnit q).comm 0 1
    erw [single_obj_d, zero_comp] at e
    exact e
  let t : G ⟶ B.total upN :=
    CochainComplex.ofHom (fun q => k q ≫ B.ιTotal upN 0 q q (Nat.zero_add _)) (fun q => by
      symm
      have hs : ComplexShape.ε₂ upN upN upN (0, q) = 1 := pow_zero (-1 : ℤˣ)
      rw [Category.assoc, edge_d B 0 q q (Nat.zero_add _) (by omega) (Nat.zero_add _),
        hs, one_smul, comp_add, ← Category.assoc (k q), hv, zero_comp, zero_add,
        ← Category.assoc (k q)]
      exact (congrArg (· ≫ _) (h q (q+1))).trans (Category.assoc _ _ _))
  exact ⟨t, AffineCris.quasiIso_of_columnEdge G (edgeFamily (B := B.flip) D.edgeUnit h) hq t
    (fun _ => rfl), congrArg (· ≫ _) (D.unit_zero 0)⟩


/-- Include the constants into the complex in the first vertex. -/
@[expose] public def constants (D : SlotDifferential L) (n : ℕ) :
    (CochainComplex.single₀ V).obj ((L 0).obj ⦋n⦌) ⟶ D.forms (n+1) :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨(L 0).map (δ (0 : Fin (n+2))), by
    erw [D.forms_d]
    exact D.constant n⟩

public theorem constants_zero (D : SlotDifferential L) (n : ℕ) :
    (D.constants n).f 0 = (L 0).map (δ (0 : Fin (n+2))) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private def column (D : SlotDifferential L) (n : ℕ) :
    D.bicomplex.flip.X n ≅ D.forms (n+1) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j h
    change i+1 = j at h
    subst j
    erw [flip_X_d, D.bicomplex_d, D.forms_d, Category.id_comp, Category.comp_id]
    rfl)

/-- Compute the alternating complex by the differential in vertex zero.
The inclusion of constants must be a quasi-isomorphism only when another
vertex is present. This construction takes place in the diagram category. -/
public theorem span (D : SlotDifferential L) (hq : ∀ n, QuasiIso (D.constants n)) :
    ∃ (Z : CochainComplex V ℕ)
      (a : (alternatingCofaceMapComplex V).obj (L 0) ⟶ Z) (b : D.forms 0 ⟶ Z),
      QuasiIso a ∧ QuasiIso b := by
  have h (n : ℕ) : QuasiIso (D.edgeUnit n) := by
    have e : D.edgeUnit n ≫ (D.column n).hom = D.constants n := by
      apply HomologicalComplex.hom_ext
      rintro (_ | n)
      · erw [comp_f, unit_zero]
        exact Category.comp_id _
      · exact (isZero_single_obj_X upN 0 _ _ (Nat.succ_ne_zero n)).eq_of_src _ _
    exact (quasiIso_iff_comp_right _ (D.column n).hom).mp (e.symm ▸ hq n)
  obtain ⟨u, hu, _⟩ := D.coface_edge h
  obtain ⟨v, hv⟩ := D.forms_edge
  exact ⟨_, u, v, hu, hv⟩
end SlotDifferential
end FirstSlot


section Descent
open SimplexCategory
open scoped Simplicial
variable {V : Type*} [Category* V] [Abelian V]
variable {L : ℕ → SimplexCategory ⥤ V}

/-- Derivatives in the first vertex can be specified just in positive
simplex degrees, where another vertex trivializes the coefficients. -/
public structure Positive (L : ℕ → SimplexCategory ⥤ V) where
  d (p n : ℕ) : (L p).obj ⦋n+1⦌ ⟶ (L (p+1)).obj ⦋n+1⦌
  sq (p n : ℕ) : d p n ≫ d (p+1) n = 0
  comm (p n : ℕ) (i : Fin (n+2)) :
    (L p).map (δ i.succ) ≫ d p (n+1) = d p n ≫ (L (p+1)).map (δ i.succ)
  constant (n : ℕ) : (L 0).map (δ (0 : Fin (n+2))) ≫ d 0 n = 0

namespace Positive
variable (D : Positive L)

/-- Use the other face to read the connection in simplex degree zero. -/
@[expose] public def first (p : ℕ) :
    (L p).obj ⦋0⦌ ⟶ (L (p+1)).obj ⦋0⦌ :=
  (L p).map (δ (1 : Fin 2)) ≫ D.d p 0 ≫ (L (p+1)).map (σ (0 : Fin 1))

private theorem face (p : ℕ) :
    (L p).map (δ (1 : Fin 2)) ≫ D.d p 0 =
      D.first p ≫ (L (p+1)).map (δ (1 : Fin 2)) := by
  let a := (L p).map (δ (1 : Fin 2)) ≫ D.d p 0
  have eq : a ≫ (L (p+1)).map (δ (1 : Fin 3)) =
      a ≫ (L (p+1)).map (δ (2 : Fin 3)) := by
    dsimp only [a]
    erw [Category.assoc, Category.assoc, ← D.comm p 0 0, ← D.comm p 0 1,
      ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      δ_comp_δ_self (i := (1 : Fin 2))]
  have t := congrArg (· ≫ (L (p+1)).map (σ (0 : Fin 2))) eq
  rw [Category.assoc a, Category.assoc a, ← Functor.map_comp, ← Functor.map_comp] at t
  erw [δ_comp_σ_succ (i := (0 : Fin 2)), δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := 0) (by decide),
    (L (p+1)).map_id, Category.comp_id, Functor.map_comp] at t
  exact t.trans (by simp only [a, first, Category.assoc])

private theorem square (p : ℕ) : D.first p ≫ D.first (p+1) = 0 := by
  change D.first p ≫ (L (p+1)).map (δ (1 : Fin 2)) ≫ D.d (p+1) 0 ≫ _ = 0
  rw [← Category.assoc, ← D.face p, Category.assoc, ← Category.assoc (D.d p 0), D.sq,
    Limits.zero_comp, Limits.comp_zero]

/-- Descend the differential to every simplex degree. -/
@[expose] public def extend : SlotDifferential L where
  d p
    | 0 => D.first p
    | n+1 => D.d p n
  sq p n := by cases n with
    | zero => exact D.square p
    | succ n => exact D.sq p n
  comm p n i := by cases n with
    | zero => have : i = 0 := (by omega); subst i; exact D.face p
    | succ n => exact D.comm p n i
  constant n := D.constant n
end Positive
end Descent

end Masullo.ADIV.UncompletedCoefficientComparison.Alternating
