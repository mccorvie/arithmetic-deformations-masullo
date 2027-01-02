module

public import Masullo.GeneralBases.Sec5
public import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import StacksFrontier.Algebra.Homology.TotalComplexQuasiIso

/-! # Projection onto form degree zero in a first-quadrant total complex

The extension by zero and coproduct arguments below are adapted from
`Masullo/GeneralBases/Sec6c.lean`, lines 110–307 and 340–353. We keep the
outer index for forms and the inner index for the Čech complex. Thus the
Čech differential on the retained summand has sign +1.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.HorizontalTotal

open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ

section
variable {V : Type*} [Category* V] [Abelian V]
private theorem total_ι_d [HasCountableCoproducts V] (B : HomologicalComplex₂ V upN upN)
    (p q n : ℕ) (h : p + q = n) (h₁ : p + 1 + q = n + 1) (h₂ : p + (q + 1) = n + 1) :
    B.ιTotal upN p q n h ≫ (B.total upN).d n (n+1) =
      (B.d p (p+1)).f q ≫ B.ιTotal upN (p+1) q (n+1) h₁ +
        ComplexShape.ε₂ upN upN upN (p, q) •
          ((B.X p).d q (q+1) ≫ B.ιTotal upN p (q+1) (n+1) h₂) := by
  rw [HomologicalComplex₂.total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel p (p+1) from rfl) q (n+1) h₁,
    B.d₂_eq upN p (show (upN).Rel q (q+1) from rfl) (n+1) h₂]
  exact congrArg (fun x ↦ x + _) (one_smul ℤˣ _)

end
section

open HomologicalComplex StacksDraft.TotalComplexQuasiIso

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]

local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat
local notation "innerExt" => Functor.mapHomologicalComplex (ComplexShape.embeddingUpNat.extendFunctor V) upN

variable (V) in
private def extendBicomplex :
    HomologicalComplex₂ V upN upN ⥤ HomologicalComplex₂ V upZ upZ :=
  innerExt ⋙ ComplexShape.embeddingUpNat.extendFunctor (CochainComplex V ℤ)

variable (B : HomologicalComplex₂ V upN upN)

private def columnIso (p : ℕ) :
    ((extendBicomplex V).obj B).X (p : ℤ) ≅ (B.X p).extend emb :=
  ((innerExt).obj B).extendXIso emb (i := p) rfl

private def entryIso (p q : ℕ) :
    (((extendBicomplex V).obj B).X (p : ℤ)).X (q : ℤ) ≅ (B.X p).X q :=
  (eval V upZ (q : ℤ)).mapIso (columnIso B p) ≪≫ (B.X p).extendXIso emb (i := q) rfl

private theorem zero_outer_neg (p : ℤ) (hp : p < 0) : IsZero (((extendBicomplex V).obj B).X p) :=
  ((innerExt).obj B).isZero_extend_X emb p (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)

private theorem zero_inner_neg (p q : ℤ) (hq : q < 0) : IsZero ((((extendBicomplex V).obj B).X p).X q) := by
  cases p with
  | negSucc k => exact (eval V upZ q).map_isZero (zero_outer_neg B _ (by omega))
  | ofNat k =>
    apply IsZero.of_iso _ ((eval V upZ q).mapIso (columnIso B k))
    exact (B.X k).isZero_extend_X emb q (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)

private theorem cast_row_d (p p' q : ℕ) :
    (entryIso B p q).inv ≫ (((extendBicomplex V).obj B).d (p : ℤ) (p' : ℤ)).f (q : ℤ) =
      (B.d p p').f q ≫ (entryIso B p' q).inv := by
  have hd : ((extendBicomplex V).obj B).d (p : ℤ) (p' : ℤ) =
      (columnIso B p).hom ≫ extendMap (B.d p p') emb ≫ (columnIso B p').inv :=
    extend_d_eq ((innerExt).obj B) emb (i := p) (j := p') rfl rfl
  rw [hd, comp_f, comp_f, extendMap_f _ emb (i := q) (i' := (q : ℤ)) rfl]
  simp only [entryIso, Iso.trans_inv, Category.assoc]
  simp only [Functor.mapIso_inv, eval_map, ← comp_f_assoc, Iso.inv_hom_id, id_f,
    Category.id_comp, Iso.inv_hom_id_assoc]

private theorem cast_col_d (p q q' : ℕ) :
    (entryIso B p q).inv ≫ (((extendBicomplex V).obj B).X (p : ℤ)).d (q : ℤ) (q' : ℤ) =
      (B.X p).d q q' ≫ (entryIso B p q').inv := by
  change ((_ ≫ (columnIso B p).inv.f (q : ℤ)) ≫ _) = _
  rw [Category.assoc, (columnIso B p).inv.comm,
    extend_d_eq (B.X p) emb (i := q) (j := q') (i' := (q : ℤ)) (j' := (q' : ℤ)) rfl rfl]
  simp only [entryIso, Iso.trans_inv, Functor.mapIso_inv, eval_map, Category.assoc, Iso.inv_hom_id_assoc]

private def totalCast (n : ℕ) : (B.total upN).X n ⟶ (((extendBicomplex V).obj B).total upZ).X (n : ℤ) :=
  B.totalDesc fun p q (h : p + q = n) ↦ (entryIso B p q).inv ≫
    ((extendBicomplex V).obj B).ιTotal upZ p q n (by change (p : ℤ) + q = n; exact_mod_cast h)

@[reassoc] private theorem ι_totalCast (p q n : ℕ) (h : p + q = n) :
    B.ιTotal upN p q n h ≫ totalCast B n = (entryIso B p q).inv ≫
      ((extendBicomplex V).obj B).ιTotal upZ p q n (by change (p : ℤ) + q = n; exact_mod_cast h) :=
  B.ι_totalDesc _ _ _ h

private def castSummand (n : ℕ) (p q : ℤ) (h : p + q = (n : ℤ)) :
    (((extendBicomplex V).obj B).X p).X q ⟶ (B.total upN).X n :=
  match p, q, h with
  | .ofNat i, .ofNat j, hij => (entryIso B i j).hom ≫ B.ιTotal upN i j n (by
      change (i : ℤ) + j = n at hij
      exact_mod_cast hij)
  | .negSucc _, _, _ | .ofNat _, .negSucc _, _ => 0

private def totalCastIso (n : ℕ) : (B.total upN).X n ≅ (((extendBicomplex V).obj B).total upZ).X (n : ℤ) where
  hom := totalCast B n
  inv := ((extendBicomplex V).obj B).totalDesc (castSummand B n)
  hom_inv_id := by
    apply total.hom_ext
    intro p q h
    simp only [ι_totalCast_assoc, ι_totalDesc, castSummand, Iso.inv_hom_id_assoc, Category.comp_id]
  inv_hom_id := by
    apply total.hom_ext
    intro p q h
    cases p with
    | negSucc i => exact ((eval V upZ q).map_isZero (zero_outer_neg B _ (by omega))).eq_of_src _ _
    | ofNat i =>
      cases q with
      | negSucc j => exact (zero_inner_neg B _ _ (by omega)).eq_of_src _ _
      | ofNat j =>
        simp only [ι_totalDesc_assoc, castSummand, Category.assoc, ι_totalCast,
          Iso.hom_inv_id_assoc, Category.comp_id]
        rfl

private theorem cast_total_comm (n : ℕ) : totalCast B n ≫
    (((extendBicomplex V).obj B).total upZ).d (n : ℤ) (↑(n+1 : ℕ)) =
      (B.total upN).d n (n+1) ≫ totalCast B (n+1) := by
  let Z := (extendBicomplex V).obj B
  apply total.hom_ext
  intro p q (h : p + q = n)
  have hz₁ : (p + 1 : ℕ) + q = n + 1 := by omega
  have hz₂ : p + (q + 1) = n + 1 := by omega
  have he : ComplexShape.ε₂ upZ upZ upZ ((p : ℤ), (q : ℤ)) = ComplexShape.ε₂ upN upN upN (p,q) := by
    apply Units.ext
    exact Int.coe_negOnePow_natCast p
  rw [ι_totalCast_assoc, ← Category.assoc (B.ιTotal ..), total_ι_d B p q n h hz₁ hz₂]
  rw [total_d, comp_add, Z.ι_D₁, Z.ι_D₂,
    Z.d₁_eq upZ (show (upZ).Rel (p : ℤ) (↑(p+1 : ℕ)) from rfl) (q : ℤ) _
      (show (↑(p+1 : ℕ) : ℤ) + q = ↑(n+1 : ℕ) by exact_mod_cast hz₁),
    Z.d₂_eq upZ (p : ℤ) (show (upZ).Rel (q : ℤ) (↑(q+1 : ℕ)) from rfl) _
      (show (p : ℤ) + ↑(q+1 : ℕ) = ↑(n+1 : ℕ) by exact_mod_cast hz₂), he]
  simp only [show ComplexShape.ε₁ upZ upZ upZ ((p : ℤ),(q : ℤ)) = 1 from rfl,
    one_smul, comp_add, add_comp, Linear.comp_units_smul, Linear.units_smul_comp,
    Category.assoc, ι_totalCast]
  rw [← Category.assoc, cast_row_d, Category.assoc, ← Category.assoc (entryIso B p q).inv,
    cast_col_d, Category.assoc]

private def extendedTotalIsoX : ∀ i : ℤ, ((B.total upN).extend emb).X i ≅
    (((extendBicomplex V).obj B).total upZ).X i
  | .ofNat n => (B.total upN).extendXIso emb (i := n) rfl ≪≫ totalCastIso B n
  | .negSucc k => IsZero.iso
      ((B.total upN).isZero_extend_X emb _ (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega))
      (isZero_total_X _ 0 (zero_inner_neg B) (zero_outer_neg B) _ (by omega))

private def extendedTotalIso : (B.total upN).extend emb ≅ ((extendBicomplex V).obj B).total upZ :=
  HomologicalComplex.Hom.isoOfComponents (extendedTotalIsoX B) (by
    rintro (n | k) j rfl
    · change (_ ≫ totalCast B n) ≫ _ = _ ≫ _ ≫ totalCast B (n+1)
      erw [Category.assoc, cast_total_comm B n, extend_d_eq (B.total upN) emb (i := n) (j := n+1)
        (i' := (n : ℤ)) (j' := (↑(n+1 : ℕ))) rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · exact ((B.total upN).isZero_extend_X emb _ (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)).eq_of_src _ _)

variable {B} {D : HomologicalComplex₂ V upN upN} (f : B ⟶ D)

private theorem column_naturality (p : ℕ) :
    ((extendBicomplex V).map f).f (p : ℤ) =
      (columnIso B p).hom ≫ extendMap (f.f p) emb ≫ (columnIso D p).inv :=
  extendMap_f ((innerExt).map f) emb (i := p) rfl

@[reassoc] private theorem entry_naturality (p q : ℕ) :
    (entryIso B p q).inv ≫ (((extendBicomplex V).map f).f (p : ℤ)).f (q : ℤ) =
      (f.f p).f q ≫ (entryIso D p q).inv := by
  rw [column_naturality, comp_f, comp_f, extendMap_f _ emb (i := q) (i' := (q : ℤ)) rfl]
  simp only [entryIso, Iso.trans_inv, Category.assoc, Functor.mapIso_inv, eval_map,
    ← comp_f_assoc, Iso.inv_hom_id, id_f, Category.id_comp, Iso.inv_hom_id_assoc]

private theorem totalCast_naturality (n : ℕ) :
    (total.map f upN).f n ≫ totalCast D n =
      totalCast B n ≫ (total.map ((extendBicomplex V).map f) upZ).f (n : ℤ) := by
  apply total.hom_ext
  intro p q h
  simp only [ιTotal_map_assoc, ι_totalCast, ι_totalCast_assoc, ιTotal_map,
    entry_naturality_assoc]

private theorem extendedTotal_naturality :
    extendMap (total.map f upN) emb ≫ (extendedTotalIso D).hom =
      (extendedTotalIso B).hom ≫ total.map ((extendBicomplex V).map f) upZ := by
  apply HomologicalComplex.hom_ext
  rintro (n | k)
  · change (extendMap _ emb).f (n : ℤ) ≫ _ ≫ totalCast D n =
      (_ ≫ totalCast B n) ≫ _
    rw [extendMap_f _ emb (i := n) (i' := (n : ℤ)) rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, totalCast_naturality]
    rfl
  · exact ((B.total upN).isZero_extend_X emb _ (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)).eq_of_src _ _

/-- Extend by zero along both axes and use the bounded comparison on integer-indexed complexes. -/
private theorem total_quasiIso_of_columns (hf : ∀ p, QuasiIso (f.f p)) : QuasiIso (total.map f upN) := by
  have h (p : ℤ) : QuasiIso (((extendBicomplex V).map f).f p) := by
    cases p with
    | ofNat n =>
      change QuasiIso (((extendBicomplex V).map f).f (n : ℤ))
      rw [column_naturality f n]
      have := (quasiIso_extendMap_iff (f.f n) emb).2 (hf n)
      exact quasiIso_comp _ _
    | negSucc k =>
      have := isIso_of_isZero_of_isZero (((extendBicomplex V).map f).f (.negSucc k))
        (zero_outer_neg B (.negSucc k) (by omega)) (zero_outer_neg D (.negSucc k) (by omega))
      infer_instance
  have ht := quasiIso_total_map ((extendBicomplex V).map f) 0
    (zero_inner_neg B) (zero_outer_neg B) (zero_inner_neg D) (zero_outer_neg D) h
  apply (quasiIso_extendMap_iff _ emb).1
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (extendedTotalIso B)
    (extendedTotalIso D) (extendedTotal_naturality f).symm)).2 ht

end
section

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]

/-- Only the distinguished summand contributes to this coproduct. -/
private theorem iso_summand_of_zero {J : Type*} {X : J → V} {c : Cofan X} (hc : IsColimit c)
    (i : J) (hz : ∀ j, j ≠ i → IsZero (X j)) : IsIso (c.inj i) := by
  classical
  let r (j : J) : X j ⟶ X i := if e : j = i then eqToHom (congrArg X e) else 0
  refine ⟨Cofan.IsColimit.desc hc r, ?_, ?_⟩
  · simp only [Cofan.IsColimit.fac, r, dite_true, eqToHom_refl]
  · apply Cofan.IsColimit.hom_ext hc
    intro j
    by_cases e : j = i
    · subst j
      rw [← Category.assoc, Cofan.IsColimit.fac, Category.comp_id]
      simp only [r, dite_true, eqToHom_refl, Category.id_comp]
    · exact (hz j e).eq_of_src _ _

local notation "singleCol" => CochainComplex.single₀ (CochainComplex V ℕ)

variable (G : CochainComplex V ℕ)

private def inclusion : G ⟶ total ((singleCol).obj G) upN :=
  CochainComplex.ofHom (fun q ↦ ιTotal ((singleCol).obj G) upN 0 q q (Nat.zero_add q))
    (fun q ↦ by
      symm
      rw [total_ι_d _ 0 q q (Nat.zero_add q) (by omega) (Nat.zero_add _),
        show ComplexShape.ε₂ upN upN upN (0, q) = 1 from rfl, one_smul]
      have hd : ((singleCol).obj G).d 0 1 = 0 :=
        HomologicalComplex.single_obj_d upN 0 G 0 1
      rw [hd, HomologicalComplex.zero_f, zero_comp, zero_add]
      rfl)

private theorem inclusion_iso : IsIso (inclusion G) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  let B : HomologicalComplex₂ V upN upN := (singleCol).obj G
  change IsIso (B.ιTotal upN 0 n n _)
  apply iso_summand_of_zero (B.toGradedObject.isColimitCofanMapObj _ n)
  rintro ⟨⟨p,q⟩,h⟩ hne
  apply (HomologicalComplex.eval V upN q).map_isZero
  apply HomologicalComplex.isZero_single_obj_X
  rintro rfl
  exact hne (Subtype.ext (Prod.ext rfl ((Nat.zero_add q).symm.trans h)))

attribute [local instance] inclusion_iso

variable {G} {B : HomologicalComplex₂ V upN upN} (e : B.X 0 ⟶ G)

/-- The edge map induced by evaluation in outer degree zero. -/
def edge (B : HomologicalComplex₂ V upN upN) (e : B.X 0 ⟶ G) :
    B.total upN ⟶ G :=
  total.map ((CochainComplex.toSingle₀Equiv B G).symm e) upN ≫ inv (inclusion G)

/-- The retained summand maps by the given evaluation. -/
theorem edge_zero (q : ℕ) :
    B.ιTotal upN 0 q q (Nat.zero_add q) ≫ (edge B e).f q = e.f q := by
  have h : (inclusion G).f q ≫ (inv (inclusion G)).f q = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, IsIso.hom_inv_id, HomologicalComplex.id_f]
  unfold edge
  rw [HomologicalComplex.comp_f, ιTotal_map_assoc, CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
  exact (congrArg (e.f q ≫ ·) h).trans (Category.comp_id _)

/-- Evaluation kills each summand of positive outer degree. -/
theorem edge_succ (p q n : ℕ) (h : p + 1 + q = n) :
    B.ιTotal upN (p+1) q n h ≫ (edge B e).f n = 0 := by
  unfold edge
  rw [HomologicalComplex.comp_f, ιTotal_map_assoc, CochainComplex.toSingle₀Equiv_symm_apply_f_succ,
    HomologicalComplex.zero_f, zero_comp]

/-- The edge map is determined by its restrictions to the summands. -/
theorem edge_apply (t : B.total upN ⟶ G) :
    t = edge B e ↔
      (∀ q, B.ιTotal upN 0 q q (Nat.zero_add q) ≫ t.f q = e.f q) ∧
      (∀ p q n (h : p + 1 + q = n), B.ιTotal upN (p+1) q n h ≫ t.f n = 0) := by
  constructor
  · rintro rfl
    exact ⟨edge_zero e, edge_succ e⟩
  · rintro ⟨h₀, hs⟩
    apply HomologicalComplex.hom_ext
    intro n
    apply total.hom_ext
    rintro (_ | p) q (hn : _ + q = n)
    · cases (show q = n from (Nat.zero_add q).symm.trans hn)
      rw [h₀, edge_zero]
    · rw [hs, edge_succ]

/-- Naturality for arbitrary maps of double complexes commuting with evaluation. -/
theorem edge_natural {D : HomologicalComplex₂ V upN upN} {L : CochainComplex V ℕ}
    (d : D.X 0 ⟶ L) (f : B ⟶ D) (g : G ⟶ L) (h : f.f 0 ≫ d = e ≫ g) :
    total.map f upN ≫ edge D d = edge B e ≫ g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply total.hom_ext
  rintro (_ | p) q (hn : _ + q = n)
  · cases (show q = n from (Nat.zero_add q).symm.trans hn)
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ιTotal_map_assoc, edge_zero,
      ← Category.assoc, edge_zero]
    exact congrArg (fun t ↦ HomologicalComplex.Hom.f t n) h
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ιTotal_map_assoc, edge_succ,
      comp_zero, ← Category.assoc, edge_succ, zero_comp]

/-- Acyclicity of every positive column makes evaluation a quasi-isomorphism
on totals whenever the degree-zero column is identified with the target. -/
theorem edge_quasiIso [IsIso e] (h : ∀ k, (B.X (k+1)).Acyclic) :
    QuasiIso (edge B e) := by
  let f := (CochainComplex.toSingle₀Equiv B G).symm e
  have hf : QuasiIso (total.map f upN) := by
    apply total_quasiIso_of_columns
    rintro (_ | k)
    · dsimp only [f]
      rw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
      infer_instance
    · constructor
      intro q
      apply (quasiIsoAt_iff_exactAt _ q (h k q)).mpr
      apply HomologicalComplex.ExactAt.of_isZero
      exact (HomologicalComplex.eval V upN q).map_isZero
        (HomologicalComplex.isZero_single_obj_X upN 0 G (k+1) (Nat.succ_ne_zero k))
  exact quasiIso_comp (total.map f upN) (inv (inclusion G))

end

end Masullo.PartII.Chapter3.EtaleMixed.HorizontalTotal
