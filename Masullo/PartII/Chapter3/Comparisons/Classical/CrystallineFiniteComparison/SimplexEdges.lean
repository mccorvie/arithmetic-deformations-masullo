module

public import Masullo.GeneralBases.Sec5
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Strict edges for the product calculation in Complete II.3.8.2.1, pp. 208–209.
The coefficient category is independent of the size of the chart category.
Both maps retain the entire diagram on charts. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite.SimplexEdges

open CategoryTheory Limits AlgebraicTopology SimplexCategory Preadditive
open HomologicalComplex HomologicalComplex₂
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
local notation "N" => ComplexShape.up ℕ
local notation "E" => ComplexShape.embeddingUpNat

section
variable {B : Type*} [Category* B] [Abelian B] [HasCountableCoproducts B]

/-- On the summand indexed by coefficient degree q and simplex degree n,
the sign of the coface differential is (-1)^q. -/
theorem summand_d (T : HomologicalComplex₂ B N N)
    (q n k : ℕ) (h : q + n = k) (hq : q + 1 + n = k + 1) (hn : q + (n + 1) = k + 1) :
    T.ιTotal N q n k h ≫ (T.total N).d k (k+1) =
      (T.d q (q+1)).f n ≫ T.ιTotal N (q+1) n (k+1) hq +
        (-1 : ℤˣ)^q • ((T.X q).d n (n+1) ≫ T.ιTotal N q (n+1) (k+1) hn) := by
  rw [HomologicalComplex₂.total_d, comp_add, T.ι_D₁, T.ι_D₂,
    T.d₁_eq N (show (N).Rel q (q+1) from rfl) n (k+1) hq,
    T.d₂_eq N q (show (N).Rel n (n+1) from rfl) (k+1) hn]
  exact congrArg (fun x ↦ x + _) (one_smul ℤˣ _)

end

variable {I : Type*} [Category* I] {A : Type*} [Category* A] [Abelian A]
local notation "P" => I × SimplexCategory
local notation "p₁" => CategoryTheory.Prod.fst I SimplexCategory
local notation:max "mc" H:arg => Functor.mapHomologicalComplex H N
local notation "pull" => Functor.obj (Functor.whiskeringLeft _ _ A) p₁

/-- Alternating cofaces with the chart variable retained. -/
@[expose] def alt : (I × SimplexCategory ⥤ A) ⥤ CochainComplex (I ⥤ A) ℕ :=
  Functor.curry ⋙ Functor.flipping.functor ⋙ alternatingCofaceMapComplex _

instance altZero : (alt (I := I) (A := A)).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext n : 1
    rfl

/-- Apply alternating cofaces separately in every coefficient degree. -/
@[expose] def bicomplex (V : CochainComplex (I × SimplexCategory ⥤ A) ℕ) :
    HomologicalComplex₂ (I ⥤ A) N N := (mc alt).obj V

variable [HasCountableCoproducts (I ⥤ A)]

/-- Totalization with coefficient degree first. -/
@[expose] def L : CochainComplex (I × SimplexCategory ⥤ A) ℕ ⥤ CochainComplex (I ⥤ A) ℕ :=
  mc alt ⋙ totalFunctor _ N N N

variable {D D₁ : I × SimplexCategory ⥤ A} {V W : CochainComplex (I × SimplexCategory ⥤ A) ℕ}
    {X Y : CochainComplex (I ⥤ A) ℕ}

theorem ι_L_map (f : V ⟶ W) (q n k : ℕ) (h : q + n = k) :
    (bicomplex V).ιTotal N q n k h ≫ (L.map f).f k =
      (alt.map (f.f q)).f n ≫ (bicomplex W).ιTotal N q n k h :=
  ιTotal_map _ _ ((mc alt).map f) N q n k h

section
variable (e : (CochainComplex.single₀ _).obj D ⟶ V)

private theorem aug_d (n : ℕ) :
    (alt.map (e.f 0)).f n ≫ ((bicomplex V).d 0 1).f n = 0 := by
  have h := e.comm 0 1
  erw [single_obj_d, zero_comp] at h
  change _ ≫ (alt.map (V.d 0 1)).f n = _
  rw [← HomologicalComplex.comp_f, ← Functor.map_comp, h, Functor.map_zero, zero_f]
  rfl

/-- The coefficient augmentation enters at bidegree (0,n). -/
@[expose] def j : alt.obj D ⟶ L.obj V :=
  CochainComplex.ofHom
    (fun n => (alt.map (e.f 0)).f n ≫ (bicomplex V).ιTotal N 0 n n (Nat.zero_add _))
    (fun n => by
      symm
      erw [Category.assoc, summand_d _ 0 n n (Nat.zero_add _) (by omega) (Nat.zero_add _),
        pow_zero, one_smul, comp_add, ← Category.assoc, aug_d, zero_comp, zero_add,
        ← Category.assoc]
      exact (congrArg (· ≫ _) ((alt.map (e.f 0)).comm n (n+1))).trans (Category.assoc _ _ _))

theorem j_f (n : ℕ) : (j e).f n =
    (alt.map (e.f 0)).f n ≫ (bicomplex V).ιTotal N 0 n n (Nat.zero_add _) := rfl

theorem j_zero (i : I) : ((j e).f 0).app i =
    (e.f 0).app (i, ⦋0⦌) ≫ ((bicomplex V).ιTotal N 0 0 0 rfl).app i := rfl

theorem j_natural (b : (CochainComplex.single₀ _).obj D₁ ⟶ W)
    (f : V ⟶ W) (g : D ⟶ D₁) (h : e.f 0 ≫ f.f 0 = g ≫ b.f 0) :
    j e ≫ L.map f = alt.map g ≫ j b := by
  ext n : 1
  erw [comp_f, comp_f, j_f, j_f, Category.assoc, ι_L_map, ← Category.assoc,
    ← Category.assoc, ← comp_f, ← comp_f, ← Functor.map_comp, ← Functor.map_comp, h]

private def atLevel (n : ℕ) : (I × SimplexCategory ⥤ A) ⥤ I ⥤ A :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.sectL I ⦋n⦌)

private instance atLevelAdd (n : ℕ) : (atLevel (I := I) (A := A) n).Additive := by
  unfold atLevel
  infer_instance

private def column (n : ℕ) :
    (CochainComplex.single₀ _).obj ((alt.obj D).X n) ⟶ (bicomplex V).flip.X n :=
  (singleMapHomologicalComplex (atLevel n) N 0).inv.app D ≫ (mc (atLevel n)).map e

private theorem column_zero (n : ℕ) : (column e n).f 0 = (alt.map (e.f 0)).f n := by
  dsimp only [column]
  erw [comp_f, singleMapHomologicalComplex_inv_app_self,
    Category.assoc, Functor.mapHomologicalComplex_map_f]
  simp
  erw [Category.id_comp, Category.id_comp]

private def columns :
    (mc (CochainComplex.single₀ _)).obj (alt.obj D) ⟶ (bicomplex V).flip where
  f := column e
  comm' p q _ := by
    apply from_single_hom_ext
    rw [comp_f, comp_f]
    erw [CochainComplex.single₀_map_f_zero, column_zero, column_zero]
    exact (alt.map (e.f 0)).comm p q

/-- The fixed-simplex columns detect the augmentation quasi-isomorphism. -/
theorem j_quasiIso (he : QuasiIso e) : QuasiIso (j e) := by
  refine AffineCris.quasiIso_of_columnEdge (alt.obj D) (columns e) ?_ _ ?_
  · intro n
    have : (atLevel (I := I) (A := A) n).PreservesHomology := by
      unfold atLevel
      infer_instance
    exact quasiIso_comp ((singleMapHomologicalComplex (atLevel n) N 0).inv.app D)
      ((mc (atLevel n)).map e)
  · intro n
    rw [j_f, ← column_zero]
    rfl

theorem j_quasiIso_of_evaluation
    (he : ∀ t, QuasiIso ((mc ((evaluation P A).obj t)).map e)) : QuasiIso (j e) :=
  j_quasiIso e ((quasiIso_iff_evaluation e).mpr he)

end

section
variable (s : ((Functor.whiskeringLeft _ _ A).obj
  (CategoryTheory.Prod.fst I SimplexCategory) |>.mapHomologicalComplex (.up ℕ)).obj X ⟶ V)

private theorem vertex_killed (q : ℕ) :
    (alt.map (s.f q)).f 0 ≫ ((bicomplex V).X q).d 0 1 = 0 := by
  let F := (Functor.curry.obj (V.X q)).flip
  let η : X.X q ⟶ F.obj ⦋0⦌ := (alt.map (s.f q)).f 0
  have w (i : Fin 2) : η ≫ F.map (δ i) = (alt.map (s.f q)).f 1 := by
    refine NatTrans.ext (funext fun t => ?_)
    have h := (s.f q).naturality (CategoryTheory.Prod.mkHom (𝟙 t) (δ i))
    change (X.X q).map (𝟙 t) ≫ _ = _ at h
    rw [(X.X q).map_id, Category.id_comp] at h
    exact h.symm
  have hd : ((alternatingCofaceMapComplex _).obj F).d 0 1 =
      F.map (δ (0 : Fin 2)) - F.map (δ (1 : Fin 2)) := by
    have hd : ((alternatingCofaceMapComplex _).obj F).d 0 1 =
        AlternatingCofaceMapComplex.objD F 0 := CochainComplex.of_d (fun k => F.obj ⦋k⦌) _ 0
    erw [hd, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
      sub_eq_add_neg]
    rfl
  change η ≫ ((alternatingCofaceMapComplex _).obj F).d 0 1 = 0
  erw [hd, comp_sub, w, w, sub_self]

/-- A cone constant in the simplex direction enters at (q,0).
In particular one may take X to be constant on the charts as well. -/
@[expose] def a : X ⟶ L.obj V :=
  CochainComplex.ofHom
    (fun q => (alt.map (s.f q)).f 0 ≫ (bicomplex V).ιTotal N q 0 q rfl)
    (fun q => by
      symm
      erw [Category.assoc, summand_d _ q 0 q rfl rfl (by omega), comp_add,
        Linear.comp_units_smul, ← Category.assoc (alt.map (s.f q) |>.f 0)
          ((bicomplex V).X q |>.d 0 1), vertex_killed, zero_comp, Units.smul_def, zsmul_zero, add_zero,
        ← Category.assoc]
      have h := congrArg (fun x => (alt.map x).f 0) (s.comm q (q+1))
      simp only [Functor.map_comp, comp_f] at h
      exact (congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

theorem a_f (q : ℕ) : (a s).f q =
    (alt.map (s.f q)).f 0 ≫ (bicomplex V).ιTotal N q 0 q rfl := rfl

theorem a_zero (i : I) : ((a s).f 0).app i =
    (s.f 0).app (i, ⦋0⦌) ≫ ((bicomplex V).ιTotal N 0 0 0 rfl).app i := rfl

theorem a_natural (t : (mc pull).obj Y ⟶ W)
    (f : V ⟶ W) (g : X ⟶ Y) (h : s ≫ f = (mc pull).map g ≫ t) :
    a s ≫ L.map f = g ≫ a t := by
  ext q : 1
  erw [comp_f, comp_f, a_f, a_f, Category.assoc, ι_L_map, ← Category.assoc, ← Category.assoc]
  have k := congrArg (fun x => (alt.map (x.f q)).f 0) h
  simp only [comp_f, Functor.map_comp] at k
  exact congrArg (· ≫ _) k

end

/-- The coefficient edge in integer degrees. -/
@[expose] def jInt (e : (CochainComplex.single₀ _).obj D ⟶ V) :
    (alt.obj D).extend E ⟶ (L.obj V).extend E := extendMap (j e) E

theorem jInt_quasiIso (e : (CochainComplex.single₀ _).obj D ⟶ V) (he : QuasiIso e) :
    QuasiIso (jInt e) := (quasiIso_extendMap_iff _ E).mpr (j_quasiIso e he)

/-- The cone edge in integer degrees. -/
@[expose] def aInt (s : (mc pull).obj X ⟶ V) :
    X.extend E ⟶ (L.obj V).extend E := extendMap (a s) E

/-- Constant diagram of complexes, in the complexes-of-diagrams convention. -/
@[expose] def constant (J : Type*) [Category* J] (Z : CochainComplex A ℕ) :
    CochainComplex (J ⥤ A) ℕ :=
  letI : (Functor.const J (C := A)).Additive := ⟨by intros; rfl⟩
  (mc (Functor.const J)).obj Z

/-- Specialization to a strict cone on the whole product diagram. -/
@[expose] def coneEdge {Z : CochainComplex A ℕ} (s : constant P Z ⟶ V) :
    constant I Z ⟶ L.obj V := a (X := constant I Z) s

theorem jInt_natural (e : (CochainComplex.single₀ _).obj D ⟶ V)
    (b : (CochainComplex.single₀ _).obj D₁ ⟶ W)
    (f : V ⟶ W) (g : D ⟶ D₁) (h : e.f 0 ≫ f.f 0 = g ≫ b.f 0) :
    jInt e ≫ extendMap (L.map f) E = extendMap (alt.map g) E ≫ jInt b := by
  rw [jInt, jInt, ← extendMap_comp, ← extendMap_comp, j_natural e b f g h]

theorem aInt_natural (s : (mc pull).obj X ⟶ V) (t : (mc pull).obj Y ⟶ W)
    (f : V ⟶ W) (g : X ⟶ Y) (h : s ≫ f = (mc pull).map g ≫ t) :
    aInt s ≫ extendMap (L.map f) E = extendMap g E ≫ aInt t := by
  rw [aInt, aInt, ← extendMap_comp, ← extendMap_comp, a_natural s t f g h]

/-- Two compatible resolutions give a quasi-isomorphism on totals. -/
theorem L_map_quasiIso (e : (CochainComplex.single₀ _).obj D ⟶ V)
    (b : (CochainComplex.single₀ _).obj D ⟶ W) (f : V ⟶ W)
    (he : QuasiIso e) (hb : QuasiIso b) (h : e.f 0 ≫ f.f 0 = b.f 0) :
    QuasiIso (L.map f) := by
  have := j_quasiIso e he
  rw [← quasiIso_iff_comp_left (j e), j_natural e b f (𝟙 D) (by rw [Category.id_comp, h]),
    alt.map_id, Category.id_comp]
  exact j_quasiIso b hb

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite.SimplexEdges
