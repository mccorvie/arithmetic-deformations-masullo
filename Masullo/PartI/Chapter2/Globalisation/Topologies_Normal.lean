module

public import Masullo.PartI.Chapter2.Globalisation.Topologies_Power
import Masullo.PartI.Chapter2.Globalisation.Topologies_Normal_Imports

/-! # Integral normal charts and their relabellings (Complete I.2.3.3.1, p. 65)

The ordinary chart and its vertexwise power cover are both functorial
in the labels. The comparison goes from the former to the latter, so
it commutes even with noninjective relabellings.
-/

noncomputable section
namespace Masullo.Complete.Globalisation.Normal

open CategoryTheory Limits AlgebraicTopology MvPolynomial
open Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Affine PowerDescent PowerDescent.NormalCone
open ToricPresentation (blockIndex)
open scoped TensorProduct Simplicial

local notation "S" => Polynomial ℤ
local notation "K" => FractionRing (Polynomial ℤ)
local notation "SmoothZ" => smoothRings.FullSubcategory
variable (p n : ℕ) [Fact p.Prime] [NeZero n]
local notation "U" => (completeBase p n)
local notation "L" => (U ⧸ Ideal.span {algebraMap S U (cycl n)})
local notation "π" => Ideal.Quotient.mk (Ideal.span {algebraMap S U (cycl n)})
local notation "D[" A "," V "]" => chart U A V (algebraMap S K (cycl n))
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat U : Type 1)
local notation "Red" => Functor.mapHomologicalComplex (ModuleCat.extendScalars π) (ComplexShape.up ℕ)

variable {A B : SmoothZ} (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)

section Labels

/-- Change the labels in each block, keeping the vertices fixed. -/
@[expose] public def labels (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) :
    Fin ((j+1)*V.val.card) → Fin ((j+1)*W.val.card) :=
  fun t => finProdFinEquiv ((finProdFinEquiv.symm t).1, labelMap f V W hw (finProdFinEquiv.symm t).2)

private theorem relations_eq (j : ℕ) :
    relations A V j = RingHom.ker (aeval (R := ℤ) (blockValue A V j)) := by
  have h := block_kernel A V ℤ j
  have idmap : MvPolynomial.map (algebraMap ℤ ℤ) =
      RingHom.id (MvPolynomial (Fin ((j+1)*V.val.card)) ℤ) := RingHom.ext fun x => MvPolynomial.map_id x
  rw [idmap, Ideal.map_id] at h
  rw [← h]
  let u := Algebra.TensorProduct.lid ℤ A.obj
  have he : u.toAlgHom.comp
      (aeval (R := ℤ) (fun i => (1 : ℤ) ⊗ₜ[ℤ] blockValue A V j i)) =
      aeval (R := ℤ) (blockValue A V j) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.lid_tmul, Algebra.smul_def, map_one, one_mul]
  rw [← he]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_eq_zero_iff _ u.injective]

private theorem relations_rename (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) {x} (hx : x ∈ relations A V j) :
    rename (labels f V W hw j) x ∈ relations B W j := by
  have he : (aeval (R := ℤ) (blockValue B W j)).comp (rename (labels f V W hw j)) =
      f.hom.hom.toIntAlgHom.comp (aeval (R := ℤ) (blockValue A V j)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, rename_X, aeval_X, blockValue, labels, labelMap,
      Equiv.symm_apply_apply]
    rfl
  rw [relations_eq, RingHom.mem_ker] at hx ⊢
  rw [← AlgHom.comp_apply, he, AlgHom.comp_apply, hx, map_zero]

end Labels

/-- The normal chart, optionally pulled back along a vertexwise power map. -/
@[expose] public def nerve (e : Option ℕ) (A : SmoothZ) (V : generatingSets A.obj) :
    PolynomialNerve U K V.val.card :=
  match e with
  | none => D[A,V]
  | some m => (D[A,V]).upstairs m

variable (e : Option ℕ)

/-- Relabellings preserve the divided relations, also on power covers. -/
private theorem rename_mem (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) (x)
    (hx : x ∈ (nerve p n e A V).ring j) :
    rename (labels f V W hw j) x ∈ (nerve p n e B W).ring j := by
  let φ := (rename (labels f V W hw j) (R := K)).restrictScalars U
  suffices (nerve p n e A V).ring j ≤ ((nerve p n e B W).ring j).comap φ from this hx
  cases e with
  | none =>
    apply Algebra.adjoin_le
    rintro _ (⟨i, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨_, (rename_X (labels f V W hw j) i).symm⟩)
    · refine Algebra.subset_adjoin (Or.inr ⟨_, relations_rename f V W hw j hy, ?_⟩)
      change divided _ (rename _ y) = rename (labels f V W hw j) (divided _ y)
      rw [divided, divided, map_rename, map_mul, rename_C]
  | some m =>
    simp only [nerve, upstairs_ring]
    apply Algebra.adjoin_le
    rintro _ (⟨i, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨_, (rename_X (labels f V W hw j) i).symm⟩)
    · refine Algebra.subset_adjoin (Or.inr ⟨_, relations_rename f V W hw j hy, ?_⟩)
      change expand m (divided _ (rename _ y)) = rename (labels f V W hw j) (expand m (divided _ y))
      rw [rename_expand, divided, divided, map_rename, map_mul (rename _), rename_C]

/-- The label map on the normal algebras. -/
public def renameRing (e : Option ℕ) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) :
    (nerve p n e A V).ring j →ₐ[U] (nerve p n e B W).ring j :=
  (((rename (labels f V W hw j)).restrictScalars U).comp
    ((nerve p n e A V).ring j).val).codRestrict _ (fun x => rename_mem p n f V W e hw j _ x.property)

/-- On the ambient polynomial rings this just changes labels. -/
public theorem renameRing_val (e : Option ℕ) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ)
    (x : (nerve p n e A V).ring j) :
    (renameRing p n f V W e hw j x).val = rename (labels f V W hw j) x.val := by rfl

/-- The map commutes with all vertex substitutions. -/
public def renameCosimplicial (e : Option ℕ) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    (nerve p n e A V).modules ⟶ (nerve p n e B W).modules where
  app a := ModuleCat.ofHom (renameRing p n f V W e hw a.len).toLinearMap
  naturality a b g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (nerve p n e A V).ring a.len at x
    apply Subtype.ext
    change (renameRing p n f V W e hw _ ((nerve p n e A V).subst g.toOrderHom x)).val =
      ((nerve p n e B W).subst g.toOrderHom (renameRing p n f V W e hw _ x)).val
    erw [renameRing_val, PolynomialNerve.subst_val, PolynomialNerve.subst_val, renameRing_val,
      rename_rename, rename_rename]
    congr 2
    funext i
    simp only [Function.comp_apply, labels, blockIndex, Equiv.symm_apply_apply]

private theorem rename_id :
    renameCosimplicial p n (𝟙 A) V V e (fun _ hx => hx) = 𝟙 _ := by
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (nerve p n e A V).ring a.len at x
  apply Subtype.ext
  have h : labels (𝟙 A) V V (fun _ hx => hx) a.len = id := by
    funext i
    have hi (t : Fin V.val.card) : labelMap (𝟙 A) V V (fun _ hx => hx) t = t :=
      V.val.equivFin.apply_symm_apply t
    simp only [labels, hi, Equiv.apply_symm_apply, Prod.mk.eta, id_eq]
  change (renameRing p n (𝟙 A) V V e _ _ x).val = x.val
  erw [renameRing_val, h, rename_id_apply]

private theorem rename_comp {C : SmoothZ} (g : B ⟶ C) (Z : generatingSets C.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (hz : ∀ x ∈ W.val, g.hom.hom x ∈ Z.val) :
    renameCosimplicial p n (f ≫ g) V Z e (fun x hx => hz _ (hw x hx)) =
      renameCosimplicial p n f V W e hw ≫ renameCosimplicial p n g W Z e hz := by
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (nerve p n e A V).ring a.len at x
  apply Subtype.ext
  change (renameRing p n (f ≫ g) V Z e _ _ x).val =
    (renameRing p n g W Z e hz _ (renameRing p n f V W e hw _ x)).val
  erw [renameRing_val, renameRing_val, renameRing_val, rename_rename]
  congr 2
  funext i
  simp only [Function.comp_apply, labels, labelMap, Equiv.symm_apply_apply]
  rfl

/-- The reduced alternating cochain complex of a single chart. -/
@[expose] public def model (e : Option ℕ) (A : SmoothZ) (V : generatingSets A.obj) :=
  (Red).obj ((Alt).obj (nerve p n e A V).modules)

/-- Apply a label map in all cochain degrees. -/
public def changeLabels (e : Option ℕ) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    model p n e A V ⟶ model p n e B W :=
  (Red).map ((Alt).map (renameCosimplicial p n f V W e hw))

/-- The filtered diagram as the set of labels increases. -/
@[expose] public def system (e : Option ℕ) (A : SmoothZ) :
    generatingSets A.obj ⥤ CochainComplex (ModuleCat.{0} L) ℕ where
  obj V := model p n e A V
  map {V W} i := changeLabels p n (𝟙 A) V W e (fun _ hx => leOfHom i hx)
  map_id V := by
    erw [changeLabels, rename_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp {V W Z} i j := by
    erw [changeLabels, changeLabels, changeLabels, ← Functor.map_comp, ← Functor.map_comp,
      ← rename_comp]
    rfl

/-- The map to the power cover, still a quasi-isomorphism after reduction. -/
public def liftPower (A : SmoothZ) (V : generatingSets A.obj) :
    model p n none A V ⟶ model p n (some n) A V :=
  (Red).map ((D[A,V]).descent n).hom

private theorem descent_apply (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (j : ℕ) (x : (D[A,V]).ring j) :
    (show ((D[B,W]).upstairs n).ring j from
        (((D[B,W]).descent n).hom.f j).hom (renameRing p n f V W none hw j x)) =
      renameRing p n f V W (some n) hw j ((((D[A,V]).descent n).hom.f j).hom x) := by
  have h := (D[B,W]).descent_hom n j (renameRing p n f V W none hw j x)
  refine h.trans ?_
  apply Subtype.ext
  exact (power_val _ n _).trans
    ((congrArg (expand n) (renameRing_val p n f V W none hw j x)).trans
      ((rename_expand n (labels f V W hw j) x.val).symm.trans
        ((congrArg (rename (labels f V W hw j)) (((congrArg Subtype.val
          ((D[A,V]).descent_hom n j x)).trans (power_val _ n x)).symm)).trans
          (renameRing_val p n f V W (some n) hw j _).symm)))

private theorem descent_natural (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    (Alt).map (renameCosimplicial p n f V W none hw) ≫ ((D[B,W]).descent n).hom =
      ((D[A,V]).descent n).hom ≫ (Alt).map (renameCosimplicial p n f V W (some n) hw) := by
  apply HomologicalComplex.Hom.ext
  funext j
  exact ModuleCat.hom_ext (LinearMap.ext (fun x => descent_apply p n f V W hw j x))

/-- Power substitution respects all changes of labels. -/
public theorem liftPower_natural (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    changeLabels p n f V W none hw ≫ liftPower p n B W =
      liftPower p n A V ≫ changeLabels p n f V W (some n) hw :=
  ((Red).map_comp _ _).symm.trans ((congrArg (Red).map
    (descent_natural p n f V W hw)).trans ((Red).map_comp _ _))

/-- The natural map between the two systems of cochain complexes. -/
@[expose] public def comparison (A : SmoothZ) :
    system p n none A ⟶ system p n (some n) A where
  app V := liftPower p n A V
  naturality _ _ i := by exact liftPower_natural p n (𝟙 A) _ _ (fun _ hx => leOfHom i hx)

/-- Pullback along the power cover is a homotopy equivalence before taking
the colimit and hence a quasi-isomorphism at every finite stage. -/
public theorem comparison_quasiIso (A : SmoothZ) (V : generatingSets A.obj) :
    QuasiIso ((comparison p n A).app V) :=
  (D[A,V]).quasiIso_baseChange n π


section Pure

open scoped ChangeOfRings
variable (A : SmoothZ) (V : generatingSets A.obj) (j : ℕ)

/-- A pure tensor in the reduction of the normal chart. -/
@[expose] public def pureTensor (z : L) (x : (nerve p n e A V).ring j) :
    (model p n e A V).X j := z ⊗ₜ[U] x

/-- The cochain differential alternates the block substitutions. -/
public theorem differential (z : L) (x : (nerve p n e A V).ring j) :
    (model p n e A V).d j (j+1) (pureTensor p n e A V j z x) =
      ∑ i : Fin (j+2), (-1 : ℤ) ^ i.val • pureTensor p n e A V (j+1) z
        ((nerve p n e A V).subst (SimplexCategory.δ i).toOrderHom x) := by
  let F := ModuleCat.extendScalars.{0,0,0} π
  have : F.Additive := (ModuleCat.extendRestrictScalarsAdj.{0} π).left_adjoint_additive
  let X := (nerve p n e A V).modules
  have hd : ((Alt).obj X).d j (j+1) = AlternatingCofaceMapComplex.objD X j :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) j
  change (F.map (((Alt).obj X).d j (j+1))).hom _ = _
  erw [hd, AlternatingCofaceMapComplex.objD, CategoryTheory.Functor.map_sum]
  have ht (i : Fin (j+2)) : F.map ((-1 : ℤ)^i.val • X.δ i) = (-1 : ℤ)^i.val • F.map (X.δ i) :=
    CategoryTheory.Functor.map_zsmul F
  erw [Finset.sum_congr rfl (fun i _ => ht i), ModuleCat.hom_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    erw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
    rfl

end Pure

/-- After reduction the coefficient of a pure tensor is unchanged. -/
public theorem changeLabels_pure (e : Option ℕ) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (j : ℕ) (z : L) (x : (nerve p n e A V).ring j) :
    (changeLabels p n f V W e hw).f j (pureTensor p n e A V j z x) =
      pureTensor p n e B W j z (renameRing p n f V W e hw j x) := by rfl

end Masullo.Complete.Globalisation.Normal
