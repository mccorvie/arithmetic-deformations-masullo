module

public import Masullo.Foundations.PrismaticSite.QCrystallineNerve
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
public import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
import Masullo.Foundations.ChartSite.NormalizedLimit_Imports

/-!
# Normalized cochains and the derived limit over the simplex category

Complete Theorem I.3.5.3.1, p. 102, lines 7923–7954. For the additive comparison
of Čech–Alexander nerves we use the two edges of the first-quadrant total as
in `ChartSite.NaturalComparison`. Here the index is just Δ, raised to the
universe of the site. We retain the arrows of the actual cosimplicial diagram.
-/

noncomputable section

namespace Masullo.Foundations.ChartSite

open CategoryTheory Limits AlgebraicTopology
open Masullo.Foundations.PrismaticSite
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

local notation "upN" => ComplexShape.up ℕ
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)
local notation "upΔ" => (AsSmall.up : SimplexCategory ⥤ Δ₁)
local notation "downΔ" => (AsSmall.down : Δ₁ ⥤ SimplexCategory)
local notation "emb" => ComplexShape.embeddingUpNat

namespace NormalizedLimit

/-! ### The two edges

The contraction and the total differential below specialize the private
SimplexEdges construction of NaturalComparison. The limit edge uses the
cone on the *raised* category, whiskered by the equivalence Δ ≌ Δ₁. -/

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
    apply +allowSynthFailures NatTrans.mono_of_mono_app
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

private def readΔ (V : Type*) [Category* V] : (Δ₁ ⥤ V) ⥤ SimplexCategory ⥤ V :=
  (AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse

private instance readEquiv : (readΔ V).IsEquivalence :=
  inferInstanceAs ((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft (E := V)).inverse.IsEquivalence

private instance readAdd : (readΔ V).Additive := by
  change ((Functor.whiskeringLeft _ _ V).obj upΔ).Additive
  infer_instance

private theorem left [HasLimitsOfShape Δ₁ V] [(lim (J := Δ₁) (C := V)).Additive]
    (K : CochainComplex (Δ₁ ⥤ V) ℕ) [∀ n, Injective (K.X n)] :
    ∃ t : (lim.mapHomologicalComplex upN).obj K ⟶
      tot.obj (((readΔ V).mapHomologicalComplex upN).obj K), QuasiIso t ∧
      ∀ n, t.f n = limit.π (K.X n) ((upΔ).obj ⦋0⦌) ≫
        incl (((readΔ V).mapHomologicalComplex upN).obj K) n 0 n rfl := by
  let T := ((readΔ V).mapHomologicalComplex upN).obj K
  let B : HomologicalComplex₂ V upN upN := (dB).obj T
  let G := (lim.mapHomologicalComplex upN).obj K
  let c (n : ℕ) : Cone (T.X n) := (limit.cone (K.X n)).whisker upΔ
  let l : ∀ n, (CochainComplex.single₀ V).obj (G.X n) ⟶ B.X n := fun n =>
    (CochainComplex.fromSingle₀Equiv ((alt).obj (T.X n)) _).symm
      ⟨_, cone_killed (c n)⟩
  have hl (n) : (l n).f 0 = limit.π (K.X n) ((upΔ).obj ⦋0⦌) :=
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have h (p q : ℕ) : (l p).f 0 ≫ (B.d p q).f 0 = G.d p q ≫ (l q).f 0 := by
    rw [hl, hl]
    exact (limit.map_π (K.d p q) _).symm
  have hi (n : ℕ) : Injective (T.X n) :=
    inferInstanceAs (Injective ((readΔ V).obj (K.X n)))
  let t := edge_map G B (edgeFamily l h) (fun n =>
    cone_edge (c n) ((limit.isLimit (K.X n)).whiskerEquivalence AsSmall.equiv))
  exact ⟨t.val, t.property, fun n => congrArg (· ≫ incl T n 0 n rfl) (hl n)⟩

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

end

section
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  (F : B ⥤ E) [F.Additive] {X : B} (I : InjectiveResolution X)

private def aug : (CochainComplex.single₀ E).obj (F.obj X) ⟶
    (F.mapHomologicalComplex upN).obj I.cocomplex :=
  (HomologicalComplex.singleMapHomologicalComplex F upN 0).inv.app X ≫
    (F.mapHomologicalComplex upN).map I.ι

private theorem aug_zero : (aug F I).f 0 = F.map (I.ι.f 0) := by
  dsimp only [aug]
  erw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Category.assoc, Functor.mapHomologicalComplex_map_f]
  simp

private theorem aug_quasi [F.PreservesHomology] : QuasiIso (aug F I) := by
  dsimp only [aug]
  infer_instance

end

/-! ### Deriving an additive functor on an ordinary injective resolution -/

section
open DerivedCategory

variable (B : Type*) [Category* B] [Abelian B]

/-- Extend a nonnegative complex by zero, then localize. -/
@[expose] public def positive : CochainComplex B ℕ ⥤ DerivedCategory B :=
  (emb).extendFunctor B ⋙ Q

variable {B} {E : Type*} [Category* E] [Abelian E]

private def qi {K L : CochainComplex B ℕ} (f : K ⟶ L) (hf : QuasiIso f) :
    (positive B).obj K ≅ (positive B).obj L := by
  have : QuasiIso (HomologicalComplex.extendMap f emb) :=
    (HomologicalComplex.quasiIso_extendMap_iff f emb).mpr hf
  have := (isIso_Q_map_iff_quasiIso B (HomologicalComplex.extendMap f emb)).mpr this
  exact @asIso _ _ _ _ ((positive B).map f) this

private theorem qi_hom {K L : CochainComplex B ℕ} (f : K ⟶ L) (hf : QuasiIso f) :
    (qi f hf).hom = (positive B).map f := rfl

private def pos (K : CochainComplex B ℕ) : CochainComplex.Plus B :=
  ⟨K.extend emb, 0, inferInstance⟩

private def posMap {K L : CochainComplex B ℕ} (f : K ⟶ L) : pos K ⟶ pos L :=
  ObjectProperty.homMk (HomologicalComplex.extendMap f emb)

variable [EnoughInjectives B] (F : B ⥤ E) [F.Additive]

private def derived : CochainComplex.Plus B ⥤ DerivedCategory E :=
  Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙ Plus.ι

private def unit (K : CochainComplex B ℕ) :
    (positive E).obj ((F.mapHomologicalComplex upN).obj K) ⟶ (derived F).obj (pos K) :=
  Q.map (F.mapExtendIso K emb).inv ≫ Plus.ι.map (F.rightDerivedFunctorPlusUnit.app (pos K))

private theorem unit_natural {K L : CochainComplex B ℕ} (f : K ⟶ L) :
    (positive E).map ((F.mapHomologicalComplex upN).map f) ≫ unit F L =
      unit F K ≫ (derived F).map (posMap f) := by
  have e := F.mapExtendIso_hom_naturality f emb
  have en := congrArg (Plus.ι.map) (F.rightDerivedFunctorPlusUnit.naturality (posMap f))
  rw [Functor.map_comp, Functor.map_comp] at en
  have h : HomologicalComplex.extendMap ((F.mapHomologicalComplex upN).map f) emb ≫
      (F.mapExtendIso L emb).inv =
      (F.mapExtendIso K emb).inv ≫
        (F.mapHomologicalComplex _).map (HomologicalComplex.extendMap f emb) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  dsimp only [unit]
  erw [← Category.assoc, ← Q.map_comp, h, Q.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) en

private theorem inj_unit (K : CochainComplex.Plus B) (hK : ∀ n, Injective (K.obj.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  let L : CochainComplex (InjectiveObject B) ℤ :=
    HomologicalComplex.liftObjectProperty _ K.obj hK
  obtain ⟨n, hn⟩ := K.property
  have hL : L.IsStrictlyGE n := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact hn
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι B).mapCochainComplexPlus.obj ⟨L, n, hL⟩)))

variable {X Y : B} (I : InjectiveResolution X) (J : InjectiveResolution Y)

private def resolve : inDegreeZero X ⟶ pos I.cocomplex := ObjectProperty.homMk I.ι'

private instance resolve_iso : IsIso ((derived F).map (resolve I)) := by
  have : IsIso (Plus.Q.map (resolve I)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ (show QuasiIso I.ι' by infer_instance)
  exact Plus.ι.map_isIso (F.rightDerivedFunctorPlus.map (Plus.Q.map (resolve I)))

private instance unit_iso : IsIso (unit F I.cocomplex) := by
  have := inj_unit F (pos I.cocomplex) (fun n => inferInstanceAs (Injective (I.cochainComplex.X n)))
  unfold unit
  exact IsIso.comp_isIso' (Q.map_isIso (F.mapExtendIso I.cocomplex emb).inv)
    (Plus.ι.map_isIso (F.rightDerivedFunctorPlusUnit.app (pos I.cocomplex)))

private def model :
    (positive E).obj ((F.mapHomologicalComplex upN).obj I.cocomplex) ≅
      (derived F).obj (inDegreeZero X) :=
  asIso (unit F I.cocomplex) ≪≫ (asIso ((derived F).map (resolve I))).symm

private theorem model_fac :
    (model F I).hom ≫ (derived F).map (resolve I) = unit F I.cocomplex := by
  simp only [model, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

private def atZero (f : X ⟶ Y) : inDegreeZero X ⟶ inDegreeZero Y :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor B 0).map f)

private theorem model_natural (f : X ⟶ Y) :
    (positive E).map ((F.mapHomologicalComplex upN).map (InjectiveResolution.desc f J I)) ≫
        (model F J).hom = (model F I).hom ≫ (derived F).map (atZero f) := by
  let g : I.Hom J f := ⟨InjectiveResolution.desc f J I, by
    rw [CochainComplex.single₀_map_f_zero, InjectiveResolution.desc_commutes_zero]⟩
  have h : resolve I ≫ posMap (InjectiveResolution.desc f J I) =
      atZero f ≫ resolve J := by
    apply ObjectProperty.hom_ext
    exact g.ι'_comp_hom'
  apply (cancel_mono ((derived F).map (resolve J))).mp
  rw [Category.assoc, model_fac, Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp,
    ← Category.assoc (model F I).hom, model_fac, unit_natural]

/-- The derived unit on a module, expressed using a nonnegative single complex. -/
private def fromOrdinary (X : B) :
    (positive E).obj ((CochainComplex.single₀ E).obj (F.obj X)) ⟶
      (derived F).obj (inDegreeZero X) :=
  (positive E).map ((HomologicalComplex.singleMapHomologicalComplex F upN 0).inv.app X) ≫
    unit F ((CochainComplex.single₀ B).obj X) ≫
      (derived F).map (ObjectProperty.homMk
        (HomologicalComplex.extendSingleIso emb X 0 0 rfl).hom)

private theorem aug_model :
    (positive E).map (aug F I) ≫ (model F I).hom = fromOrdinary F X := by
  let a : pos ((CochainComplex.single₀ B).obj X) ⟶ inDegreeZero X :=
    ObjectProperty.homMk (HomologicalComplex.extendSingleIso emb X 0 0 rfl).hom
  have e : a ≫ resolve I = posMap I.ι := by
    apply ObjectProperty.hom_ext
    exact Iso.hom_inv_id_assoc (HomologicalComplex.extendSingleIso emb X 0 0 rfl) _
  apply (cancel_mono ((derived F).map (resolve I))).mp
  dsimp only [aug, fromOrdinary]
  erw [Category.assoc, model_fac, (positive E).map_comp, Category.assoc, unit_natural,
    Category.assoc _ _ ((derived F).map (resolve I)),
    Category.assoc (unit F _), ← (derived F).map_comp a, e]

end

/-! ### Projection of the total complex to cosimplicial degree zero -/

section
open Preadditive HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns
variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
  (K : CochainComplex (SimplexCategory ⥤ V) ℕ)

local notation "bic" => Functor.obj (Functor.mapHomologicalComplex (alternatingCofaceMapComplex V) upN) K

private def projTerm (n : ℕ) : (tot.obj K).X n ⟶ (K.X n).obj ⦋0⦌ :=
  totalDesc (bic) (c₁₂ := upN) (fun p q h =>
    if hq : q = 0 then eqToHom (by
      change p + q = n at h
      subst q
      subst n
      rfl) else 0)

private theorem incl_proj (n : ℕ) : incl K n 0 n rfl ≫ projTerm K n = 𝟙 _ := by
  dsimp only [incl, projTerm]
  erw [ι_totalDesc, dite_eq_left rfl]
  rfl

private theorem incl_proj_succ (p q n : ℕ) (h : p+(q+1)=n) :
    incl K p (q+1) n h ≫ projTerm K n = 0 := by
  dsimp only [incl, projTerm]
  erw [ι_totalDesc, dite_eq_right (Nat.succ_ne_zero q)]
  rfl

private def proj : tot.obj K ⟶
    (((evaluation _ V).obj ⦋0⦌).mapHomologicalComplex upN).obj K :=
  CochainComplex.ofHom (projTerm K) (fun n => by
    apply total.hom_ext (K := bic) (c₁₂ := upN)
    intro p q h
    change p + q = n at h
    subst n
    erw [← Category.assoc, ← Category.assoc, edge_d _ p q (p+q) rfl (by omega) (by omega),
      add_comp, Linear.units_smul_comp, Category.assoc, Category.assoc]
    erw [incl_proj_succ, comp_zero, smul_zero, add_zero]
    cases q with
    | zero => erw [incl_proj, incl_proj, Category.comp_id, Category.id_comp]; rfl
    | succ q => erw [incl_proj_succ, incl_proj_succ, zero_comp, comp_zero])

end

section
open HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
  [HasLimitsOfShape Δ₁ V] [(lim (J := Δ₁) (C := V)).Additive]
  {X Y : Δ₁ ⥤ V} (I : InjectiveResolution X) (J : InjectiveResolution Y)

local notation "ev₀" => Functor.obj (evaluation Δ₁ V) (Functor.obj (upΔ) ⦋0⦌)
local notation "alt" => alternatingCofaceMapComplex V
local notation "readC" => Functor.mapHomologicalComplex (readΔ V) upN
local notation "limC" => Functor.mapHomologicalComplex (lim (J := Δ₁) (C := V)) upN

private def rightEdge : (alt).obj ((readΔ V).obj X) ⟶
    tot.obj ((readC).obj I.cocomplex) := by
  have := aug_quasi (readΔ V) I
  exact (right (aug (readΔ V) I)).choose

private theorem rightEdge_quasi : QuasiIso (rightEdge I) := by
  have := aug_quasi (readΔ V) I
  exact (right (aug (readΔ V) I)).choose_spec.1

private theorem rightEdge_f (n : ℕ) :
    (rightEdge I).f n = (I.ι.f 0).app ((upΔ).obj ⦋n⦌) ≫
      incl ((readC).obj I.cocomplex) 0 n n (Nat.zero_add n) := by
  have := aug_quasi (readΔ V) I
  refine ((right (aug (readΔ V) I)).choose_spec.2 n).trans ?_
  rw [aug_zero]
  rfl

private def leftEdge := (left I.cocomplex).choose

private theorem leftEdge_f (n : ℕ) :
    (leftEdge I).f n = limit.π (I.cocomplex.X n) ((upΔ).obj ⦋0⦌) ≫
      incl ((readC).obj I.cocomplex) n 0 n rfl :=
  (left I.cocomplex).choose_spec.2 n

private theorem left_natural (g : I.cocomplex ⟶ J.cocomplex) :
    (limC).map g ≫ leftEdge J = leftEdge I ≫ tot.map ((readC).map g) := by
  ext n : 1
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, leftEdge_f, leftEdge_f,
    Category.assoc, incl_map, ← Category.assoc, ← Category.assoc, Functor.mapHomologicalComplex_map_f]
  exact congrArg (· ≫ _) (limit.map_π (g.f n) ((upΔ).obj ⦋0⦌))

private theorem right_natural (f : X ⟶ Y) :
    (alt).map ((readΔ V).map f) ≫ rightEdge J =
      rightEdge I ≫ tot.map ((readC).map (InjectiveResolution.desc f J I)) := by
  ext n : 1
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, rightEdge_f, rightEdge_f,
    Category.assoc, incl_map, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (congr_app (InjectiveResolution.desc_commutes_zero f J I).symm
    ((upΔ).obj ⦋n⦌))

private def edges :
    (positive V).obj ((alt).obj ((readΔ V).obj X)) ≅
      (positive V).obj ((limC).obj I.cocomplex) :=
  qi (rightEdge I) (rightEdge_quasi I) ≪≫
    (qi (leftEdge I) (left I.cocomplex).choose_spec.1).symm

private theorem edges_fac :
    (edges I).hom ≫ (positive V).map (leftEdge I) = (positive V).map (rightEdge I) :=
  by
    dsimp only [edges, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, ← qi_hom (leftEdge I) (left I.cocomplex).choose_spec.1,
      Iso.inv_hom_id, Category.comp_id, qi_hom]

private theorem edges_natural (f : X ⟶ Y) :
    (positive V).map ((alt).map ((readΔ V).map f)) ≫ (edges J).hom =
      (edges I).hom ≫ (positive V).map ((limC).map (InjectiveResolution.desc f J I)) := by
  have : IsIso ((positive V).map (leftEdge J)) :=
    (qi (leftEdge J) (left J.cocomplex).choose_spec.1).isIso_hom
  apply (cancel_mono ((positive V).map (leftEdge J))).mp
  rw [Category.assoc, edges_fac, ← Functor.map_comp, right_natural I J, Category.assoc,
    ← Functor.map_comp, left_natural I J, Functor.map_comp, Functor.map_comp,
    ← Category.assoc, edges_fac]

private def πZero : (lim (J := Δ₁) (C := V)) ⟶ ev₀ where
  app M := limit.π M ((upΔ).obj ⦋0⦌)
  naturality _ _ f := limit.map_π f _

private def altProjection (L : SimplexCategory ⥤ V) :
    (alt).obj L ⟶ (CochainComplex.single₀ V).obj (L.obj ⦋0⦌) :=
  (CochainComplex.toSingle₀Equiv _ _).symm (𝟙 _)

private theorem left_proj :
    leftEdge I ≫ proj ((readC).obj I.cocomplex) =
      (πZero.mapHomologicalComplex upN).app I.cocomplex := by
  ext n : 1
  erw [HomologicalComplex.comp_f, leftEdge_f, Category.assoc,
    show (proj _).f n = projTerm _ n from rfl, incl_proj, Category.comp_id]
  rfl

private theorem right_proj :
    rightEdge I ≫ proj ((readC).obj I.cocomplex) =
      altProjection ((readΔ V).obj X) ≫ aug (ev₀) I := by
  ext n : 1
  erw [HomologicalComplex.comp_f, rightEdge_f, Category.assoc,
    show (proj _).f n = projTerm _ n from rfl, HomologicalComplex.comp_f]
  cases n with
  | zero =>
    erw [incl_proj, Category.comp_id, aug_zero]
    dsimp only [altProjection]
    erw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero, Category.id_comp]
    rfl
  | succ n =>
    dsimp only [altProjection]
    erw [incl_proj_succ, comp_zero, CochainComplex.toSingle₀Equiv_symm_apply_f_succ, zero_comp]

private theorem edges_projection :
    (edges I).hom ≫ (positive V).map ((πZero.mapHomologicalComplex upN).app I.cocomplex) =
      (positive V).map (altProjection ((readΔ V).obj X)) ≫ (positive V).map (aug (ev₀) I) := by
  erw [← left_proj I, Functor.map_comp, ← Category.assoc, edges_fac, ← Functor.map_comp,
    right_proj, Functor.map_comp]

private theorem edges_augmentation {T : V} (a : T ⟶ limit X)
    (m : (CochainComplex.single₀ V).obj T ⟶ (alt).obj ((readΔ V).obj X))
    (hm : m.f 0 = a ≫ limit.π X ((upΔ).obj ⦋0⦌)) :
    (positive V).map m ≫ (edges I).hom =
      (positive V).map ((CochainComplex.single₀ V).map a) ≫ (positive V).map (aug lim I) := by
  have e : m ≫ rightEdge I =
      (CochainComplex.single₀ V).map a ≫ aug lim I ≫ leftEdge I := by
    apply HomologicalComplex.from_single_hom_ext
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      hm, rightEdge_f, leftEdge_f, aug_zero, CochainComplex.single₀_map_f_zero,
      Category.assoc, ← Category.assoc (lim.map _), lim_map, limMap_π, Category.assoc]
    rfl
  have : IsIso ((positive V).map (leftEdge I)) :=
    (qi (leftEdge I) (left I.cocomplex).choose_spec.1).isIso_hom
  apply (cancel_mono ((positive V).map (leftEdge I))).mp
  rw [Category.assoc, edges_fac, ← Functor.map_comp, e, Category.assoc, Functor.map_comp,
    Functor.map_comp]

end

/-! ### The canonical restriction

Derive the natural transformation from the limit to evaluation. The
derived unit for evaluation is invertible since evaluation is exact. -/

section
open DerivedCategory HomologicalComplex
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  {F G : B ⥤ E} [F.Additive] [G.Additive] (t : F ⟶ G)

private theorem extend_naturality (K : CochainComplex B ℕ) :
    (t.mapHomologicalComplex _).app (K.extend emb) ≫ (G.mapExtendIso K emb).hom =
      (F.mapExtendIso K emb).hom ≫ extendMap ((t.mapHomologicalComplex upN).app K) emb := by
  apply HomologicalComplex.hom_ext
  rintro (n | n)
  · apply (cancel_mono (((G.mapHomologicalComplex upN).obj K).extendXIso emb
      (i := n) rfl).hom).mp
    erw [comp_f, comp_f, Category.assoc, G.mapExtendIso_hom_f_comp_extendXIso K emb (i := n) rfl,
      Category.assoc, extendMap_f_comp_extendXIso _ emb (i := n) rfl,
      ← Category.assoc, F.mapExtendIso_hom_f_comp_extendXIso K emb (i := n) rfl]
    exact (t.naturality (K.extendXIso emb (i := n) rfl).hom).symm
  · exact (F.map_isZero (K.isZero_extend_X emb (.negSucc n)
      (fun i => by simp only [ComplexShape.embeddingUpNat_f]; omega))).eq_of_src _ _

variable [EnoughInjectives B]

private def derivedMap : derived F ⟶ derived G :=
  Functor.whiskerLeft Plus.Q (Functor.whiskerRight t.rightDerivedFunctorPlus Plus.ι)

private theorem unit_map (K : CochainComplex B ℕ) :
    unit F K ≫ (derivedMap t).app (pos K) =
      (positive E).map ((t.mapHomologicalComplex upN).app K) ≫ unit G K := by
  have e := congrArg Plus.ι.map (t.rightDerivedFunctorPlus_fac_app (pos K))
  rw [Functor.map_comp, Functor.map_comp] at e
  have h : (F.mapExtendIso K emb).inv ≫ (t.mapHomologicalComplex _).app (K.extend emb) =
      extendMap ((t.mapHomologicalComplex upN).app K) emb ≫ (G.mapExtendIso K emb).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← extend_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  dsimp only [unit]
  erw [Category.assoc, e, ← Category.assoc, ← Q.map_comp, h, Q.map_comp, Category.assoc]
  rfl

private theorem model_map {X : B} (I : InjectiveResolution X) :
    (model F I).hom ≫ (derivedMap t).app (inDegreeZero X) =
      (positive E).map ((t.mapHomologicalComplex upN).app I.cocomplex) ≫ (model G I).hom := by
  apply (cancel_mono ((derived G).map (resolve I))).mp
  rw [Category.assoc, ← (derivedMap t).naturality, ← Category.assoc, model_fac, unit_map,
    Category.assoc, model_fac]

private def exactUnit (H : B ⥤ E) [H.Additive] [H.PreservesHomology] (X : B) :
    (positive E).obj ((CochainComplex.single₀ E).obj (H.obj X)) ≅
      (derived H).obj (inDegreeZero X) := by
  have := aug_quasi H (injectiveResolution X)
  have h : IsIso (fromOrdinary H X) := by
    rw [← aug_model H (injectiveResolution X)]
    exact IsIso.comp_isIso' (qi _ this).isIso_hom (model H _).isIso_hom
  exact asIso (fromOrdinary H X)

end

section
variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
  [HasLimitsOfShape Δ₁ V] [(lim (J := Δ₁) (C := V)).Additive]
  [EnoughInjectives (Δ₁ ⥤ V)] (X Y : Δ₁ ⥤ V)
local notation "ev₀" => Functor.obj (evaluation Δ₁ V) (Functor.obj (upΔ) ⦋0⦌)
local notation "alt" => alternatingCofaceMapComplex V

private def compare :
    (positive V).obj ((alt).obj ((readΔ V).obj X)) ≅ (derived lim).obj (inDegreeZero X) :=
  edges (injectiveResolution X) ≪≫ model lim (injectiveResolution X)

private theorem compare_natural (f : X ⟶ Y) :
    (positive V).map ((alt).map ((readΔ V).map f)) ≫ (compare Y).hom =
      (compare X).hom ≫ (derived lim).map (atZero f) := by
  dsimp only [compare, Iso.trans_hom]
  rw [← Category.assoc, edges_natural (injectiveResolution X), Category.assoc, model_natural,
    Category.assoc]

private def restrictZero : (derived lim).obj (inDegreeZero X) ⟶
    (positive V).obj ((CochainComplex.single₀ V).obj ((ev₀).obj X)) :=
  (derivedMap πZero).app (inDegreeZero X) ≫ (exactUnit (ev₀) X).inv

private theorem compare_restrict :
    (compare X).hom ≫ restrictZero X =
      (positive V).map (altProjection ((readΔ V).obj X)) := by
  apply (cancel_mono (exactUnit (ev₀) X).hom).mp
  dsimp only [compare, Iso.trans_hom, restrictZero]
  erw [Category.assoc _ _ (exactUnit (ev₀) X).hom, Category.assoc _ (exactUnit (ev₀) X).inv,
    Iso.inv_hom_id, Category.comp_id, Category.assoc _ (model lim _).hom, model_map,
    ← Category.assoc, edges_projection, Category.assoc, aug_model]
  rfl

private theorem compare_augmentation {T : V} (a : T ⟶ limit X)
    (m : (CochainComplex.single₀ V).obj T ⟶ (alt).obj ((readΔ V).obj X))
    (hm : m.f 0 = a ≫ limit.π X ((upΔ).obj ⦋0⦌)) :
    (positive V).map m ≫ (compare X).hom =
      (positive V).map ((CochainComplex.single₀ V).map a) ≫ fromOrdinary lim X := by
  dsimp only [compare, Iso.trans_hom]
  rw [← Category.assoc, edges_augmentation _ a m hm, Category.assoc, aug_model]

end

/-! ### The joint kernels

Use the same submodules as `normalizedCochains`, with the differential
written as the restriction of `objD`. This makes the result usable directly
with the period nerve's coefficient functor. -/

section
open DoldKan Opposite
variable {A : Type} [CommRing A]
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
variable (X : CosimplicialObject (ModuleCat.{0} A))
private def project (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem project_d (n : ℕ) :
    project X n ≫ AlternatingCofaceMapComplex.objD X n =
      AlternatingCofaceMapComplex.objD X n ≫ project X (n+1) := by
  have hp := (PInfty (X := X.op)).comm (n+1) n
  rw [AlternatingFaceMapComplex.obj_d_eq] at hp
  rw [AlternatingCofaceMapComplex.d_eq_unop_d]
  exact congrArg Quiver.Hom.unop hp.symm

private theorem project_mem (n : ℕ) (x : X.obj ⦋n⦌) :
    project X n x ∈ cosimplicialNormSubmodule X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (mem_cosimplicialNormSubmodule_succ X n _).mpr
    intro i
    have e : project X (n+1) ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom e x

private theorem project_fixed (n : ℕ) (x : cosimplicialNormSubmodule X n) :
    project X n x.val = x.val := by
  let a : ModuleCat.of A (cosimplicialNormSubmodule X n) ⟶ X.obj ⦋n⦌ :=
    ModuleCat.ofHom (cosimplicialNormSubmodule X n).subtype
  have hv : DegeneraciesVanish (X := X.op) (n := n) a.op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).2
      intro i
      have hz : a ≫ X.σ i = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun y => (mem_cosimplicialNormSubmodule_succ X n y.val).mp y.property i)
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp hv
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  have ee : a ≫ project X n = a := congrArg Quiver.Hom.unop he
  exact ConcreteCategory.congr_hom ee x

private def unopIso : (Alt).obj X ≅ ((alternatingFaceMapComplex _).obj X.op).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i+1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change (((alternatingFaceMapComplex _).obj X.op).d (i+1) i).unop =
      (AlternatingCofaceMapComplex.obj X).d i (i+1)
    refine (congrArg Quiver.Hom.unop (AlternatingFaceMapComplex.obj_d_eq X.op i)).trans ?_
    exact (AlternatingCofaceMapComplex.d_eq_unop_d X i).symm.trans
      (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i).symm)

private theorem coface_eq (n : ℕ) : cosimplicialCofaceSum X n =
    (AlternatingCofaceMapComplex.objD X n).hom := by
  simp only [cosimplicialCofaceSum, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, CosimplicialObject.δ]

/-- The alternating cofaces restricted to the joint kernel. -/
@[expose] public def normD (n : ℕ) :
    ModuleCat.of A (cosimplicialNormSubmodule X n) ⟶
      ModuleCat.of A (cosimplicialNormSubmodule X (n+1)) :=
  ModuleCat.ofHom ((AlternatingCofaceMapComplex.objD X n).hom.restrict (by
    rw [← coface_eq]
    exact cofaceSum_mem X n))

private theorem normD_apply (n : ℕ) (x : cosimplicialNormSubmodule X n) :
    (normD X n x).val = cosimplicialCofaceSum X n x.val := by
  rw [coface_eq]
  rfl

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The normalized complex
of an individual cosimplicial module. -/
@[expose] public def normComplex : CochainComplex (ModuleCat.{0} A) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of A (cosimplicialNormSubmodule X n)) (normD X)
    (fun n => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
      change (normD X (n+1) (normD X n x)).val = 0
      rw [normD_apply, normD_apply, cofaceSum_cofaceSum])))

private theorem norm_d (n : ℕ) :
    (normComplex X).d n (n+1) = normD X n := CochainComplex.of_d _ (normD X) n

/-- Evaluation of the chart-site normalization agrees with the individual
normalized complex by the identity on every joint kernel. -/
@[expose] public def normalizedCochainsEval {D : Type*} [Category* D]
    (F : D ⥤ CosimplicialObject (ModuleCat.{0} A)) (c : D) :
    (((evaluation D _).obj c).mapHomologicalComplex upN).obj (normalizedCochains F) ≅
      normComplex (F.obj c) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro n m h
    obtain rfl : n + 1 = m := h
    erw [Category.id_comp, Category.comp_id, norm_d, Functor.mapHomologicalComplex_obj_d]
    dsimp only [normalizedCochains]
    rw [CochainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (normD_apply _ n x)))

/-- The inclusion into all cochains. -/
@[expose] public def inclusion : normComplex X ⟶ (Alt).obj X :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (cosimplicialNormSubmodule X n).subtype)
    (fun n => by rw [alternating_d, norm_d]; rfl)

private def retractNorm : (Alt).obj X ⟶ normComplex X :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom
    ((project X n).hom.codRestrict _ (project_mem X n))) fun n => by
      rw [alternating_d, norm_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (project_d X n).symm x))

private def normEquiv : HomotopyEquiv (normComplex X) ((Alt).obj X) where
  hom := inclusion X
  inv := retractNorm X
  homotopyHomInvId := Homotopy.ofEq (by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (project_fixed X n x)))
  homotopyInvHomId := by
    let e := unopIso X
    let H := (((homotopyPInftyToId X.op).unop).compLeft e.hom).compRight e.inv
    refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
    · ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    · ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The dual Dold–Kan homotopy identifies normalized and alternating cochains. -/
public theorem inclusion_quasiIso : QuasiIso (inclusion X) := (normEquiv X).quasiIso_hom

variable {X} {Y : CosimplicialObject (ModuleCat.{0} A)}

/-- The map on the joint kernels induced by a cosimplicial module map. -/
@[expose] public def normMap (f : X ⟶ Y) : normComplex X ⟶ normComplex Y :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom ((f.app ⦋n⦌).hom.restrict (normMap_mem f n)))
    (fun n => by
      rw [norm_d, norm_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
      have e := normMap_cofaceSum f n x.val
      rw [coface_eq, coface_eq] at e
      exact e)

public theorem inclusion_natural (f : X ⟶ Y) :
    normMap f ≫ inclusion Y = inclusion X ≫ (Alt).map f := by
  ext n : 1
  rfl

end

/-! ### Moving coefficients through the comparison -/

section
open DerivedCategory
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  (F : B ⥤ E) [F.Additive]

local notation "altB" => alternatingCofaceMapComplex B
local notation "altE" => alternatingCofaceMapComplex E
local notation "FC" => Functor.mapHomologicalComplex F upN

private theorem map_cofaces (X : SimplexCategory ⥤ B) (n : ℕ) :
    F.map (AlternatingCofaceMapComplex.objD X n) =
      AlternatingCofaceMapComplex.objD (X ⋙ F) n := by
  simp only [AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
  rfl

private def changeAlt (X : SimplexCategory ⥤ B) :
    (FC).obj ((altB).obj X) ≅ (altE).obj (X ⋙ F) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro n m h
    obtain rfl : n + 1 = m := h
    erw [Category.id_comp, Category.comp_id, Functor.mapHomologicalComplex_obj_d,
      alternating_d, alternating_d]
    exact (map_cofaces F X n).symm)

private theorem changeAlt_natural {X Y : SimplexCategory ⥤ B} (f : X ⟶ Y) :
    (FC).map ((altB).map f) ≫ (changeAlt F Y).hom =
      (changeAlt F X).hom ≫ (altE).map (Functor.whiskerRight f F) := by
  ext n : 1
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private def changeSingle (T : B) :
    (FC).obj ((CochainComplex.single₀ B).obj T) ≅ (CochainComplex.single₀ E).obj (F.obj T) :=
  (HomologicalComplex.singleMapHomologicalComplex F upN 0).app T

private theorem changeSingle_zero (T : B) : (changeSingle F T).hom.f 0 = 𝟙 _ := by
  dsimp only [changeSingle, Iso.app_hom]
  erw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  simp

private theorem changeAlt_proj (X : SimplexCategory ⥤ B) :
    (changeAlt F X).hom ≫ altProjection (X ⋙ F) =
      (FC).map (altProjection X) ≫ (changeSingle F (X.obj ⦋0⦌)).hom := by
  apply HomologicalComplex.to_single_hom_ext
  dsimp only [altProjection]
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, changeSingle_zero,
    Functor.mapHomologicalComplex_map_f, CochainComplex.toSingle₀Equiv_symm_apply_f_zero,
    CochainComplex.toSingle₀Equiv_symm_apply_f_zero, F.map_id, Category.id_comp]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private def changePos (K : CochainComplex B ℕ) :
    F.mapDerivedCategory.obj ((positive B).obj K) ≅ (positive E).obj ((FC).obj K) :=
  F.mapDerivedCategoryFactors.app (K.extend emb) ≪≫ Q.mapIso (F.mapExtendIso K emb)

private theorem changePos_natural {K L : CochainComplex B ℕ} (f : K ⟶ L) :
    F.mapDerivedCategory.map ((positive B).map f) ≫ (changePos F L).hom =
      (changePos F K).hom ≫ (positive E).map ((FC).map f) := by
  dsimp only [changePos, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  erw [← Category.assoc, Functor.mapDerivedCategoryFactors_hom_naturality, Category.assoc,
    ← Q.map_comp, F.mapExtendIso_hom_naturality, Q.map_comp, Category.assoc]
  rfl

end

section
variable {W : Type} [CommRing W]

/-- The module lift and the change of coefficient ring used by `nerveTotal`. -/
@[expose] public def raise (W : Type) [CommRing W] :
    ModuleCat.{0} W ⥤ ModuleCat.{1} (ULift.{1} W) :=
  ModuleCat.uliftFunctor.{1,0} W ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := W)).toRingHom

private def lower (W : Type) [CommRing W] :
    ModuleCat.{1} (ULift.{1} W) ⥤ ModuleCat.{1} W :=
  ModuleCat.restrictScalars (ULift.ringEquiv (R := W)).symm.toRingHom

private instance raiseAdd : (raise W).Additive := by unfold raise; infer_instance
private instance lowerAdd : (lower W).Additive := by unfold lower; infer_instance
private instance lowerLim : PreservesFiniteLimits (lower W) := by unfold lower; infer_instance
private instance lowerColim : PreservesFiniteColimits (lower W) := by unfold lower; infer_instance

private def move (K : CochainComplex (ModuleCat.{0} W) ℕ) :
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.obj ((positive _).obj K) ≅
      (lower W).mapDerivedCategory.obj
        ((positive _).obj (((raise W).mapHomologicalComplex upN).obj K)) :=
  changePos (ModuleCat.uliftFunctor.{1,0} W) K ≪≫
    (changePos (lower W) (((raise W).mapHomologicalComplex upN).obj K)).symm

private theorem across {C : Type*} [Category* C] {A B D E M N : C}
    {f : A ⟶ B} {g : D ⟶ E} {h : M ⟶ N} (i : A ≅ M) (j : B ≅ N) (k : D ≅ M) (l : E ≅ N)
    (hf : f ≫ j.hom = i.hom ≫ h) (hg : g ≫ l.hom = k.hom ≫ h) :
    f ≫ (j ≪≫ l.symm).hom = (i ≪≫ k.symm).hom ≫ g := by
  apply (cancel_mono l.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    hg, Iso.inv_hom_id_assoc, hf]

private theorem move_natural {K L : CochainComplex (ModuleCat.{0} W) ℕ} (f : K ⟶ L) :
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map ((positive _).map f) ≫ (move L).hom =
      (move K).hom ≫ (lower W).mapDerivedCategory.map
        ((positive _).map (((raise W).mapHomologicalComplex upN).map f)) := by
  exact across (changePos (ModuleCat.uliftFunctor.{1,0} W) K)
    (changePos (ModuleCat.uliftFunctor.{1,0} W) L)
    (changePos (lower W) (((raise W).mapHomologicalComplex upN).obj K))
    (changePos (lower W) (((raise W).mapHomologicalComplex upN).obj L))
    (changePos_natural _ f) (changePos_natural (lower W)
      (((raise W).mapHomologicalComplex upN).map f))

/-- Realize the small complex in the universe of the site. -/
@[expose] public def liftComplex (W : Type) [CommRing W] :
    CochainComplex (ModuleCat.{0} W) ℕ ⥤ DerivedCategory (ModuleCat.{1} W) :=
  positive _ ⋙ (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory

private def back (W : Type) [CommRing W] :=
  positive _ ⋙ (lower W).mapDerivedCategory

local notation "RC" => Functor.mapHomologicalComplex (raise W) upN
variable {K L : CochainComplex (ModuleCat.{0} W) ℕ}
  {T S : CochainComplex (ModuleCat.{1} (ULift.{1} W)) ℕ}

private def pass (e : (RC).obj K ≅ T) : (liftComplex W).obj K ≅ (back W).obj T :=
  move K ≪≫ (back W).mapIso e

private theorem compose_squares {C : Type*} [Category* C] {A B D E M N : C}
    {f : A ⟶ B} {g : D ⟶ E} {h : M ⟶ N} {i : A ⟶ D} {j : B ⟶ E} {k : D ⟶ M} {l : E ⟶ N}
    (hf : f ≫ j = i ≫ g) (hg : g ≫ l = k ≫ h) :
    f ≫ j ≫ l = (i ≫ k) ≫ h := by
  rw [← Category.assoc, hf, Category.assoc, hg, Category.assoc]

private theorem pass_natural (e : (RC).obj K ≅ T) (d : (RC).obj L ≅ S) (f : K ⟶ L)
    (g : T ⟶ S) (h : (RC).map f ≫ d.hom = e.hom ≫ g) :
    (liftComplex W).map f ≫ (pass d).hom = (pass e).hom ≫ (back W).map g := by
  have a : (liftComplex W).map f ≫ (move L).hom =
      (move K).hom ≫ (back W).map ((RC).map f) := move_natural f
  have b := congrArg (back W).map h
  rw [Functor.map_comp, Functor.map_comp] at b
  exact compose_squares a b

/-- Pull the lifted coefficient diagram back to the site's copy of Δ. -/
@[expose] public def raised (M : SimplexCategory ⥤ ModuleCat.{0} W) :
    Δ₁ ⥤ ModuleCat.{1} (ULift.{1} W) := downΔ ⋙ M ⋙ raise W

/-- The actual coefficient map in the universe of the site. -/
@[expose] public def raiseMap {M N : SimplexCategory ⥤ ModuleCat.{0} W} (f : M ⟶ N) :
    raised M ⟶ raised N := Functor.whiskerLeft downΔ (Functor.whiskerRight f (raise W))

private def alternatingLimit (M : SimplexCategory ⥤ ModuleCat.{0} W) :
    (liftComplex W).obj ((alternatingCofaceMapComplex _).obj M) ≅
      (lower W).mapDerivedCategory.obj ((derived lim).obj (inDegreeZero (raised M))) :=
  pass (changeAlt (raise W) M) ≪≫ (lower W).mapDerivedCategory.mapIso (compare (raised M))

private theorem alternatingLimit_natural {M N : SimplexCategory ⥤ ModuleCat.{0} W} (f : M ⟶ N) :
    (liftComplex W).map ((alternatingCofaceMapComplex _).map f) ≫ (alternatingLimit N).hom =
      (alternatingLimit M).hom ≫ (lower W).mapDerivedCategory.map
        ((derived lim).map (atZero (raiseMap f))) := by
  have h := pass_natural _ _ _ _ (changeAlt_natural (raise W) f)
  have k := congrArg (lower W).mapDerivedCategory.map
    (compare_natural _ _ (raiseMap f))
  rw [Functor.map_comp, Functor.map_comp] at k
  exact compose_squares h k

end

end NormalizedLimit

open NormalizedLimit

section
variable {W : Type} [CommRing W]
  (X : SimplexCategory ⥤ CommAlgCat.{0} W)
  {Y : SimplexCategory ⥤ CommAlgCat.{0} W}

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Forget to modules, normalize,
extend from ℕ to ℤ, localize, and lift modules to the universe of the site. -/
@[expose] public def liftNormalized : DerivedCategory (ModuleCat.{1} W) :=
  (liftComplex W).obj (normComplex (levelModules X))

variable {X}

/-- A morphism of cosimplicial algebras on underlying modules. -/
@[expose] public def nerveModulesMap (f : X ⟶ Y) : levelModules X ⟶ levelModules Y :=
  Functor.whiskerRight f (forget₂ (CommAlgCat.{0} W) (AlgCat.{0} W) ⋙
    forget₂ (AlgCat.{0} W) (ModuleCat.{0} W))

/-- Apply the actual algebra map on every joint kernel. -/
@[expose] public def liftNormalizedMap (f : X ⟶ Y) : liftNormalized X ⟶ liftNormalized Y :=
  (liftComplex W).map (normMap (nerveModulesMap f))

/-- Apply the right derived limit to the given map of diagrams in degree zero. -/
@[expose] public def nerveTotalMap (f : X ⟶ Y) : nerveTotal X ⟶ nerveTotal Y :=
  (lowerSections W).map (lim.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
    (ObjectProperty.homMk (X := inDegreeZero (raised (levelModules X)))
      (Y := inDegreeZero (raised (levelModules Y)))
      ((CochainComplex.singleFunctor _ 0).map (raiseMap (nerveModulesMap f))))))

private def toAlternating (M : SimplexCategory ⥤ ModuleCat.{0} W) :
    (liftComplex W).obj (normComplex M) ≅
      (liftComplex W).obj ((alternatingCofaceMapComplex _).obj M) :=
  (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.mapIso
    (qi (inclusion M) (inclusion_quasiIso M))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Additive identification of the
lifted normalized cochains with the right derived limit of the same nerve. -/
public def normalizationLimit (X : SimplexCategory ⥤ CommAlgCat.{0} W) :
    liftNormalized X ≅ nerveTotal X :=
  toAlternating (levelModules X) ≪≫ alternatingLimit (levelModules X)

/-- Natural for every morphism of cosimplicial algebras, including substitutions
which are not invertible. -/
public theorem normalizationLimit_natural (f : X ⟶ Y) :
    liftNormalizedMap f ≫ (normalizationLimit Y).hom =
      (normalizationLimit X).hom ≫ nerveTotalMap f := by
  have h := congrArg (liftComplex W).map (inclusion_natural (nerveModulesMap f))
  rw [Functor.map_comp, Functor.map_comp] at h
  exact compose_squares h (alternatingLimit_natural (nerveModulesMap f))

/-- Lifted normalization as a functor on the category of nerves. -/
@[expose] public def liftNormalizedFunctor (W : Type) [CommRing W] :
    (SimplexCategory ⥤ CommAlgCat.{0} W) ⥤ DerivedCategory (ModuleCat.{1} W) where
  obj := liftNormalized
  map := liftNormalizedMap
  map_id X := by
    have h : normMap (nerveModulesMap (𝟙 X)) = 𝟙 _ := by ext n : 1; rfl
    exact (congrArg (liftComplex W).map h).trans ((liftComplex W).map_id _)
  map_comp f g := by
    have h : normMap (nerveModulesMap (f ≫ g)) =
        normMap (nerveModulesMap f) ≫ normMap (nerveModulesMap g) := by ext n : 1; rfl
    exact (congrArg (liftComplex W).map h).trans ((liftComplex W).map_comp _ _)

/-- Derived limit on actual maps of algebra nerves, in the site universe. -/
@[expose] public def nerveTotalFunctor (W : Type) [CommRing W] :
    (SimplexCategory ⥤ CommAlgCat.{0} W) ⥤ DerivedCategory (ModuleCat.{1} W) where
  obj := nerveTotal
  map := nerveTotalMap
  map_id X := by
    have h : liftNormalizedMap (𝟙 X) = 𝟙 _ := (liftNormalizedFunctor W).map_id X
    apply (cancel_epi (normalizationLimit X).hom).mp
    rw [← normalizationLimit_natural, h, Category.id_comp, Category.comp_id]
  map_comp {X Y Z} f g := by
    have h : liftNormalizedMap (f ≫ g) = liftNormalizedMap f ≫ liftNormalizedMap g :=
      (liftNormalizedFunctor W).map_comp f g
    apply (cancel_epi (normalizationLimit X).hom).mp
    rw [← normalizationLimit_natural, h, Category.assoc, normalizationLimit_natural,
      ← Category.assoc, normalizationLimit_natural, Category.assoc]

/-- The comparison packaged for whiskering and composition with diagram isomorphisms. -/
@[expose] public def normalizationLimitIso (W : Type) [CommRing W] :
    liftNormalizedFunctor W ≅ nerveTotalFunctor W :=
  NatIso.ofComponents normalizationLimit (fun f => normalizationLimit_natural f)

end

/-! ### Degree zero and augmented nerves -/

namespace NormalizedLimit
section
variable {W : Type} [CommRing W] {M : SimplexCategory ⥤ ModuleCat.{0} W}
local notation "alt" => alternatingCofaceMapComplex (ModuleCat W)

/-- The normalized projection forgets the degree-zero membership proof. -/
public def projectZero (M : SimplexCategory ⥤ ModuleCat.{0} W) :
    normComplex M ⟶ (CochainComplex.single₀ _).obj (M.obj ⦋0⦌) :=
  inclusion M ≫ altProjection M

public theorem projectZero_f :
    (projectZero M).f 0 = ModuleCat.ofHom (cosimplicialNormSubmodule M 0).subtype := by
  dsimp only [projectZero, altProjection]
  erw [HomologicalComplex.comp_f, CochainComplex.toSingle₀Equiv_symm_apply_f_zero,
    Category.comp_id]
  rfl

/-- A cone gives an augmentation since the two cofaces agree on its vertex. -/
public def augment (c : Cone M) : (CochainComplex.single₀ _).obj c.pt ⟶ normComplex M :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom ((c.π.app ⦋0⦌).hom.codRestrict (cosimplicialNormSubmodule M 0)
      (fun _ => Submodule.mem_top)), by
        rw [norm_d]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
        have h := cone_killed c
        rw [alternating_d] at h
        exact ConcreteCategory.congr_hom h x⟩

public theorem augment_f (c : Cone M) :
    (augment c).f 0 ≫ (inclusion M).f 0 = c.π.app ⦋0⦌ := by
  dsimp only [augment]
  erw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  rfl

/-- The same cone over the raised diagram. -/
@[expose] public def raisedCone (c : Cone M) : Cone (raised M) :=
  ((raise W).mapCone c).whisker downΔ

private def raisedAug (c : Cone M) :
    (CochainComplex.single₀ _).obj ((raise W).obj c.pt) ⟶
      (alternatingCofaceMapComplex _).obj (M ⋙ raise W) :=
  (changeSingle (raise W) c.pt).inv ≫
    ((raise W).mapHomologicalComplex upN).map (augment c ≫ inclusion M) ≫
      (changeAlt (raise W) M).hom

private theorem raisedAug_comm (c : Cone M) :
    ((raise W).mapHomologicalComplex upN).map (augment c ≫ inclusion M) ≫
        (changeAlt (raise W) M).hom =
      (changeSingle (raise W) c.pt).hom ≫ raisedAug c :=
  (Iso.hom_inv_id_assoc _ _).symm

private theorem raisedAug_zero (c : Cone M) :
    (raisedAug c).f 0 = limit.lift (raised M) (raisedCone c) ≫
      limit.π (raised M) ((upΔ).obj ⦋0⦌) := by
  have e : (changeSingle (raise W) c.pt).inv.f 0 = 𝟙 _ := by
    dsimp only [changeSingle, Iso.app_inv]
    erw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
    simp
  unfold raisedAug
  rw [limit.lift_π, HomologicalComplex.comp_f, e, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, HomologicalComplex.comp_f, augment_f]
  exact (Category.id_comp _).trans (Category.comp_id _)

private def fromCone (c : Cone M) :
    (liftComplex W).obj ((CochainComplex.single₀ _).obj c.pt) ⟶
      (lower W).mapDerivedCategory.obj ((derived lim).obj (inDegreeZero (raised M))) :=
  (pass (changeSingle (raise W) c.pt)).hom ≫
    (lower W).mapDerivedCategory.map
      ((positive _).map ((CochainComplex.single₀ _).map (limit.lift (raised M) (raisedCone c))) ≫
        fromOrdinary lim (raised M))

private theorem alternatingLimit_augment (c : Cone M) :
    (liftComplex W).map (augment c ≫ inclusion M) ≫ (alternatingLimit M).hom =
      fromCone c := by
  have a := pass_natural _ _ _ _ (raisedAug_comm c)
  have b := congrArg (lower W).mapDerivedCategory.map
    (compare_augmentation (raised M) (limit.lift (raised M) (raisedCone c))
      (raisedAug c) (raisedAug_zero c))
  rw [Functor.map_comp] at b
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) a).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) b)))

private def toVertex (M : SimplexCategory ⥤ ModuleCat.{0} W) :
    (lower W).mapDerivedCategory.obj ((derived lim).obj (inDegreeZero (raised M))) ⟶
      (liftComplex W).obj ((CochainComplex.single₀ _).obj (M.obj ⦋0⦌)) :=
  (lower W).mapDerivedCategory.map (restrictZero (raised M)) ≫
    (pass (changeSingle (raise W) (M.obj ⦋0⦌))).inv

private theorem alternatingLimit_restrict (M : SimplexCategory ⥤ ModuleCat.{0} W) :
    (alternatingLimit M).hom ≫ toVertex M = (liftComplex W).map (altProjection M) := by
  have a := pass_natural _ _ _ _ (changeAlt_proj (raise W) M).symm
  have b := congrArg (lower W).mapDerivedCategory.map (compare_restrict (raised M))
  rw [Functor.map_comp] at b
  apply (cancel_mono (pass (changeSingle (raise W) (M.obj ⦋0⦌))).hom).mp
  unfold toVertex
  erw [Category.assoc _ _ (pass _).hom, Category.assoc _ (pass _).inv, Iso.inv_hom_id,
    Category.comp_id, a]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) b)

end

section GenericComparison

/-- Restrict a raised cosimplicial diagram back to `SimplexCategory`. -/
@[expose] public def genericReadΔ (V : Type*) [Category* V] : (Δ₁ ⥤ V) ⥤ SimplexCategory ⥤ V :=
  (AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse

/-- The right-derived functor on bounded-below complexes composed into `DerivedCategory`. -/
@[expose] public def genericDerived {B E : Type*} [Category* B] [Category* E]
    [Abelian B] [Abelian E] [EnoughInjectives B] (F : B ⥤ E) [F.Additive] :
    CochainComplex.Plus B ⥤ DerivedCategory E :=
  DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι

/-- Degree-zero morphism of bounded-below complexes. -/
@[expose] public def genericAtZero {B : Type*} [Category* B] [Abelian B]
    {X Y : B} (f : X ⟶ Y) : inDegreeZero X ⟶ inDegreeZero Y :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor B 0).map f)

/-- Derived unit from an ordinary functor value in degree zero. -/
public def genericFromOrdinary {B E : Type*} [Category* B] [Category* E]
    [Abelian B] [Abelian E] [EnoughInjectives B] (F : B ⥤ E) [F.Additive] (X : B) :
    (positive E).obj ((CochainComplex.single₀ E).obj (F.obj X)) ⟶
      (genericDerived F).obj (inDegreeZero X) :=
  fromOrdinary F X

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
  [HasLimitsOfShape Δ₁ V] [(lim (J := Δ₁) (C := V)).Additive]
  [EnoughInjectives (Δ₁ ⥤ V)]

/-- Projection from the alternating coface complex to cosimplicial degree zero. -/
@[expose] public def genericAltProjection (L : SimplexCategory ⥤ V) :
    (alternatingCofaceMapComplex V).obj L ⟶ (CochainComplex.single₀ V).obj (L.obj ⦋0⦌) :=
  (CochainComplex.toSingle₀Equiv _ _).symm (𝟙 _)

/-- Derived projection from the derived limit over `Δ₁` to cosimplicial degree zero. -/
public def genericRestrictZero (X : Δ₁ ⥤ V) :
    (genericDerived (lim (J := Δ₁) (C := V))).obj (inDegreeZero X) ⟶
      (positive V).obj ((CochainComplex.single₀ V).obj
        (((evaluation Δ₁ V).obj ((upΔ).obj ⦋0⦌)).obj X)) :=
  restrictZero X

/-- Generic abelian-category comparison between alternating cofaces and the derived limit
over the raised simplex category `Δ₁`. -/
public def genericCompare (X : Δ₁ ⥤ V) :
    (positive V).obj ((alternatingCofaceMapComplex V).obj ((genericReadΔ V).obj X)) ≅
      (genericDerived (lim (J := Δ₁) (C := V))).obj (inDegreeZero X) :=
  compare X

/-- Naturality of `genericCompare` in morphisms of `Δ₁`-indexed diagrams. -/
public theorem genericCompare_natural {X Y : Δ₁ ⥤ V} (f : X ⟶ Y) :
    (positive V).map ((alternatingCofaceMapComplex V).map ((genericReadΔ V).map f)) ≫
        (genericCompare Y).hom =
      (genericCompare X).hom ≫
        (genericDerived (lim (J := Δ₁) (C := V))).map (genericAtZero f) :=
  compare_natural X Y f

/-- Compatibility of `genericCompare` with projection to cosimplicial degree zero. -/
public theorem genericCompare_restrict (X : Δ₁ ⥤ V) :
    (genericCompare X).hom ≫ genericRestrictZero X =
      (positive V).map (genericAltProjection ((genericReadΔ V).obj X)) :=
  compare_restrict X

/-- Compatibility of `genericCompare` with any cone augmentation into degree zero. -/
public theorem genericCompare_augmentation (X : Δ₁ ⥤ V) {T : V} (a : T ⟶ limit X)
    (m : (CochainComplex.single₀ V).obj T ⟶
      (alternatingCofaceMapComplex V).obj ((genericReadΔ V).obj X))
    (hm : m.f 0 = a ≫ limit.π X ((upΔ).obj ⦋0⦌)) :
    (positive V).map m ≫ (genericCompare X).hom =
      (positive V).map ((CochainComplex.single₀ V).map a) ≫
        genericFromOrdinary (lim (J := Δ₁) (C := V)) X :=
  compare_augmentation X a m hm

/-- Nonnegative cochain complex viewed in `CochainComplex.Plus`. -/
@[expose] public def genericPos {B : Type*} [Category* B] [Abelian B]
    (K : CochainComplex B ℕ) : CochainComplex.Plus B :=
  ⟨K.extend emb, 0, inferInstance⟩

/-- Morphism of bounded-below complexes induced by a nonnegative cochain map. -/
@[expose] public def genericPosMap {B : Type*} [Category* B] [Abelian B]
    {K L : CochainComplex B ℕ} (f : K ⟶ L) : genericPos K ⟶ genericPos L :=
  ObjectProperty.homMk (HomologicalComplex.extendMap f emb)

/-- Canonical resolution arrow from `inDegreeZero X` to `genericPos I.cocomplex`. -/
@[expose] public def genericResolve {B : Type*} [Category* B] [Abelian B]
    {X : B} (I : InjectiveResolution X) : inDegreeZero X ⟶ genericPos I.cocomplex :=
  ObjectProperty.homMk I.ι'

/-- Derived-functor unit on a nonnegative complex. -/
public def genericUnit {B E : Type*} [Category* B] [Category* E]
    [Abelian B] [Abelian E] [EnoughInjectives B] (F : B ⥤ E) [F.Additive]
    (K : CochainComplex B ℕ) :
    (positive E).obj ((F.mapHomologicalComplex upN).obj K) ⟶
      (genericDerived F).obj (genericPos K) :=
  unit F K

/-- Exact formula for `genericUnit` in terms of `mapExtendIso` and `rightDerivedFunctorPlusUnit`. -/
public theorem genericUnit_eq {B E : Type*} [Category* B] [Category* E]
    [Abelian B] [Abelian E] [EnoughInjectives B] (F : B ⥤ E) [F.Additive]
    (K : CochainComplex B ℕ) :
    genericUnit F K =
      DerivedCategory.Q.map (F.mapExtendIso K emb).inv ≫
        DerivedCategory.Plus.ι.map (F.rightDerivedFunctorPlusUnit.app (genericPos K)) := by
  rfl

/-- Naturality of `genericUnit` in nonnegative cochain maps. -/
public theorem genericUnit_natural {B E : Type*} [Category* B] [Category* E]
    [Abelian B] [Abelian E] [EnoughInjectives B] (F : B ⥤ E) [F.Additive]
    {K L : CochainComplex B ℕ} (f : K ⟶ L) :
    (positive E).map ((F.mapHomologicalComplex upN).map f) ≫ genericUnit F L =
      genericUnit F K ≫ (genericDerived F).map (genericPosMap f) :=
  unit_natural F f

/-- Computation of `(genericDerived F).obj (inDegreeZero X)` using any injective resolution `I`. -/
public def genericModel {B E : Type*} [Category* B] [Category* E]
    [Abelian B] [Abelian E] [EnoughInjectives B] (F : B ⥤ E) [F.Additive]
    {X : B} (I : InjectiveResolution X) :
    (positive E).obj ((F.mapHomologicalComplex upN).obj I.cocomplex) ≅
      (genericDerived F).obj (inDegreeZero X) :=
  model F I

/-- Defining factorization of `genericModel` through `genericResolve` and `genericUnit`. -/
public theorem genericModel_fac {B E : Type*} [Category* B] [Category* E]
    [Abelian B] [Abelian E] [EnoughInjectives B] (F : B ⥤ E) [F.Additive]
    {X : B} (I : InjectiveResolution X) :
    (genericModel F I).hom ≫ (genericDerived F).map (genericResolve I) =
      genericUnit F I.cocomplex :=
  model_fac F I

/-- Naturality of `genericModel` for any lifting morphism between injective resolutions. -/
public theorem genericModel_natural {B E : Type*} [Category* B] [Category* E]
    [Abelian B] [Abelian E] [EnoughInjectives B] (F : B ⥤ E) [F.Additive]
    {X Y : B} (I : InjectiveResolution X) (J : InjectiveResolution Y) (f : X ⟶ Y) :
    (positive E).map ((F.mapHomologicalComplex upN).map (InjectiveResolution.desc f J I)) ≫
        (genericModel F J).hom =
      (genericModel F I).hom ≫ (genericDerived F).map (genericAtZero f) :=
  model_natural F I J f

/-- Total complex of the cosimplicial-by-cochain bicomplex attached to a complex of cosimplicial objects. -/
public def genericTot (K : CochainComplex (SimplexCategory ⥤ V) ℕ) : CochainComplex V ℕ :=
  tot.obj K

/-- Summand inclusion of bidegree `(p, q)` into degree `n = p + q` of `genericTot K`. -/
public def genericTotIncl (K : CochainComplex (SimplexCategory ⥤ V) ℕ) (p q n : ℕ)
    (h : p + q = n) :
    ((alternatingCofaceMapComplex V).obj (K.X p)).X q ⟶ (genericTot K).X n :=
  incl K p q n h

/-- Right-edge quasi-isomorphism from alternating cofaces into the total complex of an injective resolution. -/
public def genericRightEdge {X : Δ₁ ⥤ V} (I : InjectiveResolution X) :
    (alternatingCofaceMapComplex V).obj ((genericReadΔ V).obj X) ⟶
      genericTot ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse).mapHomologicalComplex upN).obj I.cocomplex) :=
  rightEdge I

/-- Component formula for `genericRightEdge` in degree `n`. -/
public theorem genericRightEdge_f {X : Δ₁ ⥤ V} (I : InjectiveResolution X) (n : ℕ) :
    (genericRightEdge I).f n =
      (I.ι.f 0).app ((upΔ).obj ⦋n⦌) ≫
        genericTotIncl ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse).mapHomologicalComplex upN).obj I.cocomplex) 0 n n
          (Nat.zero_add n) :=
  rightEdge_f I n

/-- `genericRightEdge I` is a quasi-isomorphism. -/
public theorem genericRightEdge_quasiIso {X : Δ₁ ⥤ V} (I : InjectiveResolution X) :
    QuasiIso (genericRightEdge I) :=
  rightEdge_quasi I

/-- Left-edge quasi-isomorphism from the degreewise limit of an injective resolution into its total complex. -/
public def genericLeftEdge {X : Δ₁ ⥤ V} (I : InjectiveResolution X) :
    ((lim (J := Δ₁) (C := V)).mapHomologicalComplex upN).obj I.cocomplex ⟶
      genericTot ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse).mapHomologicalComplex upN).obj I.cocomplex) :=
  leftEdge I

/-- Component formula for `genericLeftEdge` in degree `n`. -/
public theorem genericLeftEdge_f {X : Δ₁ ⥤ V} (I : InjectiveResolution X) (n : ℕ) :
    (genericLeftEdge I).f n =
      limit.π (I.cocomplex.X n) ((upΔ).obj ⦋0⦌) ≫
        genericTotIncl ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse).mapHomologicalComplex upN).obj I.cocomplex) n 0 n rfl :=
  leftEdge_f I n

/-- `genericLeftEdge I` is a quasi-isomorphism. -/
public theorem genericLeftEdge_quasiIso {X : Δ₁ ⥤ V} (I : InjectiveResolution X) :
    QuasiIso (genericLeftEdge I) :=
  (left I.cocomplex).choose_spec.1

/-- Totalization zigzag isomorphism for an arbitrary injective resolution `I` of `X`. -/
public def genericEdges {X : Δ₁ ⥤ V} (I : InjectiveResolution X) :
    (positive V).obj ((alternatingCofaceMapComplex V).obj ((genericReadΔ V).obj X)) ≅
      (positive V).obj (((lim (J := Δ₁) (C := V)).mapHomologicalComplex upN).obj I.cocomplex) :=
  edges I

/-- Defining factorization of `genericEdges I` through `genericLeftEdge I` and `genericRightEdge I`. -/
public theorem genericEdges_fac {X : Δ₁ ⥤ V} (I : InjectiveResolution X) :
    (genericEdges I).hom ≫ (positive V).map (genericLeftEdge I) =
      (positive V).map (genericRightEdge I) :=
  edges_fac I

/-- Computation of `genericCompare X` via any chosen injective resolution `I` of `X`. -/
public theorem genericCompare_eq_of_resolution {X : Δ₁ ⥤ V} (I : InjectiveResolution X) :
    (genericCompare X).hom =
      (genericEdges I).hom ≫ (genericModel (lim (J := Δ₁) (C := V)) I).hom := by
  have he := edges_natural I (injectiveResolution X) (𝟙 X)
  have hm := model_natural (lim (J := Δ₁) (C := V)) I (injectiveResolution X) (𝟙 X)
  have hat : atZero (𝟙 X) = 𝟙 (inDegreeZero X) := by
    apply ObjectProperty.hom_ext
    exact (CochainComplex.singleFunctor (Δ₁ ⥤ V) 0).map_id X
  have h1 : (positive V).map ((alternatingCofaceMapComplex V).map ((readΔ V).map (𝟙 X))) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have h2 : (derived (lim (J := Δ₁) (C := V))).map (atZero (𝟙 X)) = 𝟙 _ := by
    rw [hat, CategoryTheory.Functor.map_id]
  rw [h1, Category.id_comp] at he
  rw [h2, Category.comp_id] at hm
  change (edges (injectiveResolution X)).hom ≫ (model (lim (J := Δ₁) (C := V)) (injectiveResolution X)).hom =
    (edges I).hom ≫ (model (lim (J := Δ₁) (C := V)) I).hom
  rw [he, Category.assoc, hm]

/-- Exact functor commuting with `positive` via `mapDerivedCategoryFactors` and `mapExtendIso`. -/
@[expose] public def genericChangePos {B E : Type*} [Category* B] [Category* E]
    [Abelian B] [Abelian E] (F : B ⥤ E) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (K : CochainComplex B ℕ) :
    F.mapDerivedCategory.obj ((positive B).obj K) ≅
      (positive E).obj ((F.mapHomologicalComplex upN).obj K) :=
  F.mapDerivedCategoryFactors.app (K.extend emb) ≪≫ DerivedCategory.Q.mapIso (F.mapExtendIso K emb)

/-- Additive functor commuting with `alternatingCofaceMapComplex` by componentwise identities. -/
public def genericChangeAlt {B E : Type*} [Category* B] [Category* E]
    [Abelian B] [Abelian E] (F : B ⥤ E) [F.Additive] (X : SimplexCategory ⥤ B) :
    (F.mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex B).obj X) ≅
      (alternatingCofaceMapComplex E).obj (X ⋙ F) :=
  changeAlt F X

/-- Component formula for `genericChangeAlt`: identity in every degree `n`. -/
public theorem genericChangeAlt_hom_f {B E : Type*} [Category* B] [Category* E]
    [Abelian B] [Abelian E] (F : B ⥤ E) [F.Additive] (X : SimplexCategory ⥤ B) (n : ℕ) :
    (genericChangeAlt F X).hom.f n = 𝟙 _ := by
  rfl

/-- Compatibility isomorphism carrying lifted alternating cochains into scalar lowering applied to `genericCompare`. -/
public def genericPassAlt (W : Type) [CommRing W] (M : SimplexCategory ⥤ ModuleCat.{0} W) :
    (liftComplex W).obj ((alternatingCofaceMapComplex (ModuleCat.{0} W)).obj M) ≅
      (ModuleCat.restrictScalars (ULift.ringEquiv (R := W)).symm.toRingHom).mapDerivedCategory.obj
        ((positive (ModuleCat.{1} (ULift.{1} W))).obj
          ((alternatingCofaceMapComplex (ModuleCat.{1} (ULift.{1} W))).obj
            ((genericReadΔ (ModuleCat.{1} (ULift.{1} W))).obj (raised M)))) :=
  pass (changeAlt (raise W) M)

/-- Explicit formula for `genericPassAlt` in terms of `genericChangePos` and `genericChangeAlt`. -/
public theorem genericPassAlt_eq (W : Type) [CommRing W] (M : SimplexCategory ⥤ ModuleCat.{0} W) :
    (genericPassAlt W M).hom =
      (genericChangePos (ModuleCat.uliftFunctor.{1,0} W)
          ((alternatingCofaceMapComplex (ModuleCat.{0} W)).obj M)).hom ≫
        (genericChangePos (ModuleCat.restrictScalars (ULift.ringEquiv (R := W)).symm.toRingHom)
          (((ModuleCat.uliftFunctor.{1,0} W ⋙
              ModuleCat.restrictScalars (ULift.ringEquiv (R := W)).toRingHom).mapHomologicalComplex upN).obj
            ((alternatingCofaceMapComplex (ModuleCat.{0} W)).obj M))).inv ≫
        (ModuleCat.restrictScalars (ULift.ringEquiv (R := W)).symm.toRingHom).mapDerivedCategory.map
          ((positive (ModuleCat.{1} (ULift.{1} W))).map
            (genericChangeAlt
              (ModuleCat.uliftFunctor.{1,0} W ⋙
                ModuleCat.restrictScalars (ULift.ringEquiv (R := W)).toRingHom) M).hom) := by
  exact Category.assoc _ _ _

end GenericComparison

end NormalizedLimit

section
variable {W : Type} [CommRing W] (X : SimplexCategory ⥤ CommAlgCat.{0} W)

/-- Explicit decomposition of `normalizationLimit X` through `inclusion`, `genericPassAlt`,
and `genericCompare (raised (levelModules X))`. -/
public theorem normalizationLimit_hom_eq :
    (normalizationLimit X).hom =
      (liftComplex W).map (inclusion (levelModules X)) ≫
        (genericPassAlt W (levelModules X)).hom ≫
        (ModuleCat.restrictScalars (ULift.ringEquiv (R := W)).symm.toRingHom).mapDerivedCategory.map
          (genericCompare (raised (levelModules X))).hom := by
  rfl

/-- The map into normalized cochains from any augmentation of the underlying
cosimplicial modules. In particular this applies to every algebra cone. -/
@[expose] public def normalizedAugmentation (c : Cone (levelModules X)) :
    (liftComplex W).obj ((CochainComplex.single₀ _).obj c.pt) ⟶ liftNormalized X :=
  (liftComplex W).map (augment c)

/-- The ordinary cone followed by the unit from the limit to the derived limit,
with the same universe and coefficient changes as in `nerveTotal`. -/
public def nerveAugmentation (c : Cone (levelModules X)) :
    (liftComplex W).obj ((CochainComplex.single₀ _).obj c.pt) ⟶ nerveTotal X :=
  fromCone c

/-- The comparison preserves the specified augmentation, for every cone. -/
public theorem normalizationLimit_augmentation (c : Cone (levelModules X)) :
    normalizedAugmentation X c ≫ (normalizationLimit X).hom = nerveAugmentation X c := by
  have h := alternatingLimit_augment c
  rw [Functor.map_comp, Category.assoc] at h
  exact h

/-- Projection to the underlying module of the zeroth algebra. -/
@[expose] public def normalizedRestriction : liftNormalized X ⟶
    (liftComplex W).obj ((CochainComplex.single₀ _).obj ((levelModules X).obj ⦋0⦌)) :=
  (liftComplex W).map (projectZero (levelModules X))

/-- The right derived map of the ordinary limit projection to [0], followed by
the identification of derived evaluation with evaluation. -/
public def nerveRestriction : nerveTotal X ⟶
    (liftComplex W).obj ((CochainComplex.single₀ _).obj ((levelModules X).obj ⦋0⦌)) :=
  toVertex (levelModules X)

/-- Projection on cochains is restriction of the derived sections cone. -/
public theorem normalizationLimit_restrict :
    (normalizationLimit X).hom ≫ nerveRestriction X = normalizedRestriction X := by
  have h := alternatingLimit_restrict (levelModules X)
  exact (Category.assoc _ _ _).trans ((congrArg ((liftComplex W).map
    (inclusion (levelModules X)) ≫ ·) h).trans ((liftComplex W).map_comp _ _).symm)

/-- Restricting the derived augmentation recovers the original vertex of the cone. -/
public theorem nerveAugmentation_restrict (c : Cone (levelModules X)) :
    nerveAugmentation X c ≫ nerveRestriction X =
      (liftComplex W).map ((CochainComplex.single₀ _).map (c.π.app ⦋0⦌)) := by
  rw [← normalizationLimit_augmentation, Category.assoc, normalizationLimit_restrict]
  unfold normalizedAugmentation normalizedRestriction
  erw [← Functor.map_comp]
  apply congrArg (liftComplex W).map
  apply HomologicalComplex.from_single_hom_ext
  change (augment c).f 0 ≫ (projectZero (levelModules X)).f 0 = c.π.app ⦋0⦌
  rw [projectZero_f]
  exact augment_f c

end

/-! ### The summands and differential of `genericTot`

Additive characterizations (task 2464). Degree `n` of `genericTot K` is the
coproduct of the summands of bidegree `(p, q)` with `p + q = n`, and the
differential on a summand is the horizontal differential plus the vertical one
with sign `(-1)^p`. -/

namespace NormalizedLimit
section GenericTotal

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
  [HasLimitsOfShape Δ₁ V] [(lim (J := Δ₁) (C := V)).Additive]
  [EnoughInjectives (Δ₁ ⥤ V)]

attribute [local instance] AffineCris.cochainSigns

/-- The summand inclusions of a degree of `genericTot K` form a coproduct cofan. -/
public theorem genericTot_isColimit (K : CochainComplex (SimplexCategory ⥤ V) ℕ) (n : ℕ) :
    Nonempty (IsColimit (Cofan.mk ((genericTot K).X n)
      (fun a : {a : ℕ × ℕ // a.1 + a.2 = n} => genericTotIncl K a.1.1 a.1.2 n a.2))) :=
  ⟨HomologicalComplex₂.toGradedObject
    (((alternatingCofaceMapComplex V).mapHomologicalComplex upN).obj K) |>.isColimitCofanMapObj
      (ComplexShape.π upN upN upN) n⟩

/-- The differential of `genericTot K` on the summand of bidegree `(p, q)`. -/
public theorem genericTotIncl_d (K : CochainComplex (SimplexCategory ⥤ V) ℕ) (p q n : ℕ)
    (h : p + q = n) :
    genericTotIncl K p q n h ≫ (genericTot K).d n (n+1) =
      ((alternatingCofaceMapComplex V).map (K.d p (p+1))).f q ≫
          genericTotIncl K (p+1) q (n+1) (by omega) +
        ((-1 : ℤˣ) ^ p) • (((alternatingCofaceMapComplex V).obj (K.X p)).d q (q+1) ≫
          genericTotIncl K p (q+1) (n+1) (by omega)) :=
  edge_d (((alternatingCofaceMapComplex V).mapHomologicalComplex upN).obj K) p q n h _ _

end GenericTotal
end NormalizedLimit

end Masullo.Foundations.ChartSite
