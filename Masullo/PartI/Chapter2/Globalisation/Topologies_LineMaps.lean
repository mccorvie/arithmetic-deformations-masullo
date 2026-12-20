module

import Masullo.PartI.Chapter2.Globalisation.Topologies_LineCoordinateRings
public import Masullo.PartI.Chapter2.Globalisation.Topologies_LineNormalBar
public import Masullo.PartI.Chapter2.Globalisation.Topologies_LineFibreTerms
public import Mathlib.Algebra.Polynomial.Laurent

/-! # Naturality of the two line charts

Complete Proposition I.2.3.3.2, pp. 66–67. The coordinate isomorphisms
commute with vertex selection and with both chart restrictions. -/

public section

noncomputable section
namespace Masullo.Complete.Globalisation.LineDescent
open CategoryTheory AlgebraicTopology HomologicalComplex
open Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Hab.PowerDescent Masullo.ADII.Hab.PowerDescent.NormalCone
open Masullo.ADII.Hab.PowerDescent.NormalCone.LineCone
open MvPolynomial
open scoped TensorProduct Simplicial

section Generators
variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {σ : Type}

/-- An algebra homomorphism on a polynomial ring with an enlarged coefficient
ring is determined by the coefficients and the indeterminates. -/
private theorem mvPolyExt {f g : MvPolynomial σ R →ₐ[k] S}
    (hC : ∀ r, f (C r) = g (C r)) (hX : ∀ i, f (X i) = g (X i)) : f = g := by
  apply AlgHom.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C r => exact hC r
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha => simp only [map_mul, ha, hX]

private theorem polynomialExt {f g : MvPolynomial σ (Polynomial k) →ₐ[k] S}
    (hC : f (C Polynomial.X) = g (C Polynomial.X)) (hX : ∀ i, f (X i) = g (X i)) : f = g := by
  apply mvPolyExt _ hX
  have he : f.comp (IsScalarTower.toAlgHom k (Polynomial k) (MvPolynomial σ (Polynomial k))) =
      g.comp (IsScalarTower.toAlgHom k (Polynomial k) (MvPolynomial σ (Polynomial k))) :=
    Polynomial.algHom_ext hC
  exact fun r => DFunLike.congr_fun he r

private theorem laurentExt {f g : LaurentPolynomial k →ₐ[k] S}
    (h₁ : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1))
    (h₂ : f (LaurentPolynomial.T (-1)) = g (LaurentPolynomial.T (-1))) : f = g := by
  have ht (j : ℤ) : f (LaurentPolynomial.T j) = g (LaurentPolynomial.T j) := by
    cases j with
    | ofNat j =>
      rw [show Int.ofNat j = (j : ℤ) * 1 by rw [mul_one]; rfl, ← LaurentPolynomial.T_pow, map_pow, map_pow, h₁]
    | negSucc j =>
      rw [show Int.negSucc j = ((j+1 : ℕ) : ℤ) * (-1) by omega,
        ← LaurentPolynomial.T_pow, map_pow, map_pow, h₂]
  apply AlgHom.ext
  intro p
  induction p using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T j a => simp only [map_mul, LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, ht]

private theorem normalExt {σ τ : Type}
    {f g : MvPolynomial σ (MvPolynomial τ (LaurentPolynomial k)) →ₐ[k] S}
    (h₁ : f (C (C (LaurentPolynomial.T 1))) = g (C (C (LaurentPolynomial.T 1))))
    (h₂ : f (C (C (LaurentPolynomial.T (-1)))) = g (C (C (LaurentPolynomial.T (-1)))))
    (hI : ∀ i, f (C (X i)) = g (C (X i))) (hN : ∀ j, f (X j) = g (X j)) : f = g := by
  apply mvPolyExt _ hN
  let I := IsScalarTower.toAlgHom k (MvPolynomial τ (LaurentPolynomial k)) (MvPolynomial σ (MvPolynomial τ (LaurentPolynomial k)))
  let J := IsScalarTower.toAlgHom k (LaurentPolynomial k) (MvPolynomial τ (LaurentPolynomial k))
  have h : (f.comp I).comp J = (g.comp I).comp J := laurentExt h₁ h₂
  have he : f.comp I = g.comp I := mvPolyExt (fun r => DFunLike.congr_fun h r) hI
  exact fun p => DFunLike.congr_fun he p

/-- An equality on coordinates after an algebra isomorphism is an equality
on the original ring. -/
private theorem eqOfPrecomp {P Q S : Type} [CommRing P] [CommRing Q] [CommRing S]
    [Algebra k P] [Algebra k Q] [Algebra k S] (e : P ≃ₐ[k] Q) {f g : P →ₐ[k] S}
    (h : f.comp e.symm.toAlgHom = g.comp e.symm.toAlgHom) : f = g := by
  apply AlgHom.ext
  intro z
  obtain ⟨p, rfl⟩ := e.symm.surjective z
  exact DFunLike.congr_fun h p

end Generators

section Edges
variable {P R B : Type} [CommRing P] [CommRing R] [CommRing B] {n : ℕ}

private theorem edgeImageMap (E : Fin (n+1) → Fin (n+1) → B)
    (hself : ∀ p, E p p = 0) (hadd : ∀ p q r, E p q + E q r = E p r)
    (g : MvPolynomial (Fin n) R →+* B) (h : ∀ a : Fin n, E a.castSucc a.succ = g (X a))
    (p q : Fin (n+1)) : E p q = g (Bar.edge R p q) := by
  have h0 (q : Fin (n+1)) : E 0 q = g (Bar.edge R 0 q) := by
    induction q using Fin.induction with
    | zero => rw [hself, Bar.edge_self, map_zero]
    | succ a ih => rw [← hadd 0 a.castSucc a.succ, ih, h, ← Bar.edge_adjacent R a, ← map_add, Bar.edge_trans]
  apply add_left_cancel (a := g (Bar.edge R 0 p))
  rw [← h0 p, hadd, h0, h0, ← map_add, Bar.edge_trans]

private theorem edgeImageOfAddEquiv {Q : Type} [AddCommGroup Q] (e : Q ≃+ B)
    (E : Fin (n+1) → Fin (n+1) → Q) (hself : ∀ p, E p p = 0)
    (hadd : ∀ p q r, E p q + E q r = E p r) (g : MvPolynomial (Fin n) R →+* B)
    (h : ∀ a : Fin n, e (E a.castSucc a.succ) = g (X a)) (p q : Fin (n+1)) : e (E p q) = g (Bar.edge R p q) :=
  edgeImageMap (fun p q => e (E p q)) (fun p => by rw [hself, map_zero])
    (fun p q r => by rw [← map_add, hadd]) g h p q

end Edges
section Presentations
variable (prime m : ℕ) [Fact prime.Prime] [NeZero m]
local notation "U" => (completeBase prime m)
local notation "L" => (ResidueRing prime m)
variable (k : Type) [CommRing k] [Algebra (ResidueRing prime m) k]
local notation "s" => (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (cycl m))
variable (A : smoothRings.FullSubcategory) (V : generatingSets A.obj)
local notation "D" => (chart U A V s)
local notation "F[" n "]" => (k ⊗[L] (L ⊗[U] (PolynomialNerve.ring D n)))

/-- The singleton polynomial label and its smooth coefficient coordinate. -/
structure PolynomialPresentation where
  idx : Fin V.val.card
  unique : ∀ i, i = idx
  base : (L ⊗[ℤ] A.obj) ≃ₐ[L] Polynomial L
  label_eq : base (Masullo.ADII.Hab.TangentNerve.label L A V idx) = Polynomial.X

/-- The two inverse labels, with the respective base coordinates and their
integral inverse relation. -/
structure LaurentPresentation where
  pos : Fin V.val.card
  neg : Fin V.val.card
  distinct : pos ≠ neg
  cover : ∀ i, i = pos ∨ i = neg
  base : (L ⊗[ℤ] A.obj) ≃ₐ[L] LaurentPolynomial L
  label_pos : base (Masullo.ADII.Hab.TangentNerve.label L A V pos) = LaurentPolynomial.T 1
  label_neg : base (Masullo.ADII.Hab.TangentNerve.label L A V neg) = LaurentPolynomial.T (-1)
  inverse : (V.val.equivFin.symm pos).val * (V.val.equivFin.symm neg).val = 1

variable {prime m A V} (P : PolynomialPresentation prime m A V) (T : LaurentPresentation prime m A V)

private def polyEquiv (n : ℕ) : F[n] ≃ₐ[k] MvPolynomial (Fin n) (Polynomial k) :=
  polynomialSpecialEquiv prime m A V k P.idx P.unique P.base P.label_eq n

private def torusEquiv (n : ℕ) : F[n] ≃ₐ[k] MvPolynomial (Fin (n+1)) (MvPolynomial (Fin n) (LaurentPolynomial k)) :=
  torusSpecialEquiv prime m A V k T.pos T.neg T.distinct T.cover T.base T.label_pos T.label_neg n

private theorem polyLabel {n : ℕ} (p : Fin (n+1)) :
    polyEquiv k P n (doublePure prime m k (rawLabel prime A V m p P.idx)) = C Polynomial.X :=
  polynomialSpecialEquiv_label prime m A V (k := k) P.idx P.unique P.base P.label_eq p

private theorem polyEdge {n : ℕ} (p q : Fin (n+1)) :
    polyEquiv k P n (doublePure prime m k (rawEdge prime A V m p q P.idx)) = Bar.edge (Polynomial k) p q := by
  refine edgeImageOfAddEquiv (polyEquiv k P n).toAddEquiv
    (fun p q => doublePure prime m k (rawEdge prime A V m p q P.idx)) ?_ ?_ (RingHom.id _) ?_ p q
  · intro p
    rw [rawEdge_self, doublePure_zero]
  · intro p q r
    rw [← doublePure_add, rawEdge_add]
  · intro a
    exact polynomialSpecialEquiv_edge prime m A V (k := k) P.idx P.unique P.base P.label_eq a

private theorem torusLabel {n : ℕ} (p : Fin (n+1)) (j : Fin V.val.card) (r : ℤ)
    (hj : T.base (Masullo.ADII.Hab.TangentNerve.label L A V j) = LaurentPolynomial.T r) :
    torusEquiv k T n (doublePure prime m k (rawLabel prime A V m p j)) = C (C (LaurentPolynomial.T r)) :=
  torusSpecialEquiv_label prime m A V (k := k) T.pos T.neg T.distinct T.cover T.base T.label_pos T.label_neg p j r hj

private theorem torusEdge {n : ℕ} (p q : Fin (n+1)) :
    torusEquiv k T n (doublePure prime m k (rawEdge prime A V m p q T.pos)) = C (Bar.edge (LaurentPolynomial k) p q) := by
  refine edgeImageOfAddEquiv (torusEquiv k T n).toAddEquiv
    (fun p q => doublePure prime m k (rawEdge prime A V m p q T.pos)) ?_ ?_ C ?_ p q
  · intro p
    rw [rawEdge_self, doublePure_zero]
  · intro p q r
    rw [← doublePure_add, rawEdge_add]
  · intro a
    exact torusSpecialEquiv_edge prime m A V (k := k) T.pos T.neg T.distinct T.cover T.base T.label_pos T.label_neg a

private theorem torusNormal {n : ℕ} (p : Fin (n+1)) :
    torusEquiv k T n (doublePure prime m k (rawNormal prime A V m p T.pos T.neg T.inverse)) = X p :=
  torusSpecialEquiv_normal prime m A V (k := k) T.pos T.neg T.distinct T.cover T.base T.label_pos T.label_neg p T.inverse

private theorem torusInverseEdge (h2 : (2 : k) = 0) {n : ℕ} (a : Fin n) :
    torusEquiv k T n (doublePure prime m k (rawEdge prime A V m a.castSucc a.succ T.neg)) =
      C (C (LaurentPolynomial.T (-2) : LaurentPolynomial k) * X a) + X a.succ - X a.castSucc :=
  torusSpecialEquiv_inverse_edge prime m A V (k := k) T.pos T.neg T.distinct T.cover T.base T.label_pos T.label_neg h2 a

private def substDouble {n j : ℕ} (α : Fin (n+1) → Fin (j+1)) : F[n] →ₐ[k] F[j] :=
  doubleMap prime m k (B := (D).ring n) (C := (D).ring j) ((D).subst α)

private theorem substDouble_pure {n j : ℕ} (α : Fin (n+1) → Fin (j+1)) (z : (D).ring n) :
    substDouble (A := A) (V := V) k α (doublePure prime m k z) = doublePure prime m k ((D).subst α z) :=
  doubleMap_pure prime m k ((D).subst α) z

/-- The singleton coordinate equivalence commutes with all vertex selections. -/
private theorem polySelect {n j : ℕ} (α : Fin (n+1) → Fin (j+1)) :
    (polyEquiv k P j).toAlgHom.comp (substDouble (A := A) (V := V) k α) =
      ((Bar.select (Polynomial k) α).restrictScalars k).comp (polyEquiv k P n).toAlgHom := by
  let a := polyEquiv k P n
  let b := polyEquiv k P j
  let φ := b.toAlgHom.comp (substDouble (A := A) (V := V) k α)
  let ψ := (Bar.select (Polynomial k) α).restrictScalars k
  apply eqOfPrecomp a
  have e : ((ψ.comp a.toAlgHom).comp a.symm.toAlgHom) = ψ := by
    rw [AlgHom.comp_assoc, AlgEquiv.comp_symm, AlgHom.comp_id]
  change φ.comp a.symm.toAlgHom = (ψ.comp a.toAlgHom).comp a.symm.toAlgHom
  rw [e]
  apply polynomialExt
  · change b (substDouble (A := A) (V := V) k α (a.symm (C Polynomial.X))) = Bar.select (Polynomial k) α (C Polynomial.X)
    have h : a.symm (C Polynomial.X) = doublePure prime m k (rawLabel prime A V m (0 : Fin (n+1)) P.idx) := by
      rw [← polyLabel k P (0 : Fin (n+1))]
      exact a.symm_apply_apply _
    rw [h, substDouble_pure, subst_rawLabel, polyLabel, Bar.select_C]
  · intro i
    change b (substDouble (A := A) (V := V) k α (a.symm (X i))) = Bar.select (Polynomial k) α (X i)
    have h : a.symm (X i) = doublePure prime m k (rawEdge prime A V m i.castSucc i.succ P.idx) := by
      have h' := polynomialSpecialEquiv_edge prime m A V (k := k) P.idx P.unique P.base P.label_eq i
      exact (a.symm_apply_eq).mpr h'.symm
    rw [h, substDouble_pure, subst_rawEdge, polyEdge, Bar.select_X]

/-- The inverse-pair coordinate equivalence also commutes with vertex selections. -/
private theorem torusSelect {n j : ℕ} (α : Fin (n+1) → Fin (j+1)) :
    (torusEquiv k T j).toAlgHom.comp (substDouble (A := A) (V := V) k α) =
      (Bar.normalSelect (k := k) (LaurentPolynomial k) α).comp (torusEquiv k T n).toAlgHom := by
  let a := torusEquiv k T n
  let b := torusEquiv k T j
  let φ := b.toAlgHom.comp (substDouble (A := A) (V := V) k α)
  let ψ := Bar.normalSelect (k := k) (LaurentPolynomial k) α
  apply eqOfPrecomp a
  have e : ((ψ.comp a.toAlgHom).comp a.symm.toAlgHom) = ψ := by
    rw [AlgHom.comp_assoc, AlgEquiv.comp_symm, AlgHom.comp_id]
  change φ.comp a.symm.toAlgHom = (ψ.comp a.toAlgHom).comp a.symm.toAlgHom
  rw [e]
  have hbase (i : Fin V.val.card) (r : ℤ) (hi : T.base (Masullo.ADII.Hab.TangentNerve.label L A V i) = LaurentPolynomial.T r) :
      (φ.comp a.symm.toAlgHom) (C (C (LaurentPolynomial.T r))) = ψ (C (C (LaurentPolynomial.T r))) := by
    change b (substDouble (A := A) (V := V) k α (a.symm (C (C (LaurentPolynomial.T r))))) =
      Bar.normalSelect (k := k) (LaurentPolynomial k) α (C (C (LaurentPolynomial.T r)))
    have h : a.symm (C (C (LaurentPolynomial.T r))) = doublePure prime m k (rawLabel prime A V m (0 : Fin (n+1)) i) :=
      a.symm_apply_eq.mpr (torusLabel k T 0 i r hi).symm
    rw [h, substDouble_pure, subst_rawLabel, torusLabel k T _ _ _ hi, Bar.normalSelect_C, Bar.select_C]
  apply normalExt (hbase T.pos 1 T.label_pos) (hbase T.neg (-1) T.label_neg)
  · intro i
    change b (substDouble (A := A) (V := V) k α (a.symm (C (X i)))) =
      Bar.normalSelect (k := k) (LaurentPolynomial k) α (C (X i))
    have h : a.symm (C (X i)) = doublePure prime m k (rawEdge prime A V m i.castSucc i.succ T.pos) :=
      a.symm_apply_eq.mpr (torusSpecialEquiv_edge prime m A V (k := k) T.pos T.neg T.distinct T.cover T.base T.label_pos T.label_neg i).symm
    rw [h, substDouble_pure, subst_rawEdge, torusEdge, Bar.normalSelect_C, Bar.select_X]
  · intro i
    change b (substDouble (A := A) (V := V) k α (a.symm (X i))) =
      Bar.normalSelect (k := k) (LaurentPolynomial k) α (X i)
    have h : a.symm (X i) = doublePure prime m k (rawNormal prime A V m i T.pos T.neg T.inverse) :=
      a.symm_apply_eq.mpr (torusNormal k T i).symm
    rw [h, substDouble_pure, subst_rawNormal, torusNormal, Bar.normalSelect_X]

end Presentations

section Relabel
open Masullo.ADII ToricPresentation
variable (prime m : ℕ) [Fact prime.Prime] [NeZero m]
local notation "U" => (completeBase prime m)
local notation "L" => (ResidueRing prime m)
local notation "s" => (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (cycl m))
variable {A B : smoothRings.FullSubcategory} (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)


private theorem renameRawLabel (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) {n : ℕ} (p : Fin (n+1)) (i : Fin V.val.card) :
    Normal.renameRing prime m f V W none hw n (rawLabel prime A V m p i) =
      rawLabel prime B W m p (labelMap f V W hw i) := by
  apply Subtype.ext
  erw [Normal.renameRing_val]
  change rename (Normal.labels f V W hw n) (X (finProdFinEquiv (p,i))) = X (finProdFinEquiv (p,labelMap f V W hw i))
  rw [rename_X, Normal.labels, Equiv.symm_apply_apply]

private theorem renameRawEdge (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) {n : ℕ} (p q : Fin (n+1)) (i : Fin V.val.card) :
    Normal.renameRing prime m f V W none hw n (rawEdge prime A V m p q i) =
      rawEdge prime B W m p q (labelMap f V W hw i) := by
  apply Subtype.ext
  erw [Normal.renameRing_val]
  change rename (Normal.labels f V W hw n) (divided s (X (finProdFinEquiv (q,i)) - X (finProdFinEquiv (p,i)))) =
    divided s (X (finProdFinEquiv (q,labelMap f V W hw i)) - X (finProdFinEquiv (p,labelMap f V W hw i)))
  rw [divided, divided, map_mul, rename_C, ← map_rename, map_sub, rename_X, rename_X]
  simp only [Normal.labels, Equiv.symm_apply_apply]

variable (k : Type) [CommRing k] [Algebra (ResidueRing prime m) k]
variable (P : PolynomialPresentation prime m A V) (T : LaurentPresentation prime m B W)

private def renameDouble (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (n : ℕ) :
    (k ⊗[L] (L ⊗[U] ((chart U A V s).ring n))) →ₐ[k]
      (k ⊗[L] (L ⊗[U] ((chart U B W s).ring n))) :=
  doubleMap prime m k (Normal.renameRing prime m f V W none hw n)

private theorem renameDouble_pure (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (n : ℕ) (z : (chart U A V s).ring n) :
    renameDouble prime m f V W k hw n (doublePure prime m k z) =
      doublePure prime m k (Normal.renameRing prime m f V W none hw n z) :=
  doubleMap_pure prime m k (Normal.renameRing prime m f V W none hw n) z

private theorem leftRestriction (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (h : labelMap f V W hw P.idx = T.pos) (n : ℕ) :
    (torusEquiv k T n).toAlgHom.comp (renameDouble prime m f V W k hw n) =
      (Bar.mixed (k := k) (R := Polynomial k) (Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial k)) (LaurentPolynomial.T 0) n n id (fun _ => false)).comp
        (polyEquiv k P n).toAlgHom := by
  let a := polyEquiv k P n
  let b := torusEquiv k T n
  let φ := b.toAlgHom.comp (renameDouble prime m f V W k hw n)
  let ψ := Bar.mixed (k := k) (R := Polynomial k) (Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial k)) (LaurentPolynomial.T 0) n n id (fun _ => false)
  apply eqOfPrecomp a
  have e : ((ψ.comp a.toAlgHom).comp a.symm.toAlgHom) = ψ := by rw [AlgHom.comp_assoc, AlgEquiv.comp_symm, AlgHom.comp_id]
  change φ.comp a.symm.toAlgHom = (ψ.comp a.toAlgHom).comp a.symm.toAlgHom
  rw [e]
  apply polynomialExt
  · change b (renameDouble prime m f V W k hw n (a.symm (C Polynomial.X))) = ψ (C Polynomial.X)
    have hp : a.symm (C Polynomial.X) = doublePure prime m k (rawLabel prime A V m (0 : Fin (n+1)) P.idx) :=
      a.symm_apply_eq.mpr (polyLabel k P 0).symm
    rw [hp, renameDouble_pure, renameRawLabel, h]
    change torusEquiv k T n (doublePure prime m k (rawLabel prime B W m 0 T.pos)) = _
    rw [torusLabel k T _ _ _ T.label_pos]
    simp only [ψ, Bar.mixed_C, Polynomial.aeval_X]
  · intro i
    change b (renameDouble prime m f V W k hw n (a.symm (X i))) = ψ (X i)
    have hp : a.symm (X i) = doublePure prime m k (rawEdge prime A V m i.castSucc i.succ P.idx) :=
      a.symm_apply_eq.mpr (polynomialSpecialEquiv_edge prime m A V (k := k) P.idx P.unique P.base P.label_eq i).symm
    rw [hp, renameDouble_pure, renameRawEdge, h]
    have he := torusSpecialEquiv_edge prime m B W (k := k) T.pos T.neg T.distinct T.cover T.base T.label_pos T.label_neg i
    change torusEquiv k T n (doublePure prime m k (rawEdge prime B W m i.castSucc i.succ T.pos)) = _
    refine he.trans ?_
    -- Zero normal offsets are the ordinary pullback.
    simp only [ψ, Bar.mixed_false_X, LaurentPolynomial.T_zero, map_one, one_mul]

private theorem rightRestriction (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (h : labelMap f V W hw P.idx = T.neg) (h2 : (2 : k) = 0) (n : ℕ) :
    (torusEquiv k T n).toAlgHom.comp (renameDouble prime m f V W k hw n) =
      (Bar.mixed (k := k) (R := Polynomial k) (Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial k)) (LaurentPolynomial.T (-2)) n n id (fun _ => true)).comp
        (polyEquiv k P n).toAlgHom := by
  let a := polyEquiv k P n
  let b := torusEquiv k T n
  let φ := b.toAlgHom.comp (renameDouble prime m f V W k hw n)
  let ψ := Bar.mixed (k := k) (R := Polynomial k) (Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial k)) (LaurentPolynomial.T (-2)) n n id (fun _ => true)
  apply eqOfPrecomp a
  have e : ((ψ.comp a.toAlgHom).comp a.symm.toAlgHom) = ψ := by rw [AlgHom.comp_assoc, AlgEquiv.comp_symm, AlgHom.comp_id]
  change φ.comp a.symm.toAlgHom = (ψ.comp a.toAlgHom).comp a.symm.toAlgHom
  rw [e]
  apply polynomialExt
  · change b (renameDouble prime m f V W k hw n (a.symm (C Polynomial.X))) = ψ (C Polynomial.X)
    have hp : a.symm (C Polynomial.X) = doublePure prime m k (rawLabel prime A V m (0 : Fin (n+1)) P.idx) :=
      a.symm_apply_eq.mpr (polyLabel k P 0).symm
    rw [hp, renameDouble_pure, renameRawLabel, h]
    change torusEquiv k T n (doublePure prime m k (rawLabel prime B W m 0 T.neg)) = _
    rw [torusLabel k T _ _ _ T.label_neg]
    simp only [ψ, Bar.mixed_C, Polynomial.aeval_X]
  · intro i
    change b (renameDouble prime m f V W k hw n (a.symm (X i))) = ψ (X i)
    have hp : a.symm (X i) = doublePure prime m k (rawEdge prime A V m i.castSucc i.succ P.idx) :=
      a.symm_apply_eq.mpr (polynomialSpecialEquiv_edge prime m A V (k := k) P.idx P.unique P.base P.label_eq i).symm
    rw [hp, renameDouble_pure, renameRawEdge, h]
    change torusEquiv k T n (doublePure prime m k (rawEdge prime B W m i.castSucc i.succ T.neg)) = _
    rw [torusInverseEdge k T h2]
    simp only [ψ, Bar.mixed_true_X]

end Relabel


section Squares
variable {C D : Type*} [Category C] [Category D]

private theorem isoTrans_square {X X' X'' Y Y' Y'' : C}
    (x : X ⟶ Y) (y : X' ⟶ Y') (z : X'' ⟶ Y'')
    (e : X ≅ X') (e' : Y ≅ Y') (d : X' ≅ X'') (d' : Y' ≅ Y'')
    (h₁ : x ≫ e'.hom = e.hom ≫ y) (h₂ : y ≫ d'.hom = d.hom ≫ z) :
    x ≫ (e' ≪≫ d').hom = (e ≪≫ d).hom ≫ z := by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]

private theorem mapIso_square (F : C ⥤ D) {X X' Y Y' : C}
    (x : X ⟶ Y) (y : X' ⟶ Y') (e : X ≅ X') (e' : Y ≅ Y')
    (h : x ≫ e'.hom = e.hom ≫ y) :
    F.map x ≫ (F.mapIso e').hom = (F.mapIso e).hom ≫ F.map y := by
  rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp, h]

end Squares

section Diagrams
open Masullo.ADII ToricPresentation
variable (prime m : ℕ) [Fact prime.Prime] [NeZero m]
local notation "L" => ResidueRing prime m
variable (k : Type) [CommRing k] [Algebra (ResidueRing prime m) k]
variable {A B : smoothRings.FullSubcategory} {V : generatingSets A.obj} {W : generatingSets B.obj}
variable (P : PolynomialPresentation prime m A V) (T : LaurentPresentation prime m B W)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat k)

private theorem polynomialTerm_square {a b : SimplexCategory} (θ : a ⟶ b) :
    ModuleCat.ofHom (substDouble (prime := prime) (m := m) (A := A) (V := V) k θ.toOrderHom).toLinearMap ≫
      (polyEquiv k P b.len).toLinearEquiv.toModuleIso.hom =
    (polyEquiv k P a.len).toLinearEquiv.toModuleIso.hom ≫ (Bar.diagram k (Polynomial k)).map θ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact DFunLike.congr_fun (polySelect k P θ.toOrderHom) z

private theorem laurentTerm_square {a b : SimplexCategory} (θ : a ⟶ b) :
    ModuleCat.ofHom (substDouble (prime := prime) (m := m) (A := B) (V := W) k θ.toOrderHom).toLinearMap ≫
      (torusEquiv k T b.len).toLinearEquiv.toModuleIso.hom =
    (torusEquiv k T a.len).toLinearEquiv.toModuleIso.hom ≫ (Bar.normalDiagram (k := k) (LaurentPolynomial k)).map θ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact DFunLike.congr_fun (torusSelect k T θ.toOrderHom) z

private def polynomialDiagramIso : fibreDiagram prime m k A V ≅ Bar.diagram k (Polynomial k) :=
  NatIso.ofComponents (fun a => fibreTermIso prime m k A V a ≪≫ (polyEquiv k P a.len).toLinearEquiv.toModuleIso) (fun θ =>
    isoTrans_square _ _ _ _ _ _ _ (fibreTermIso_natural prime m k A V θ) (polynomialTerm_square prime m k P θ))

private def laurentDiagramIso : fibreDiagram prime m k B W ≅ Bar.normalDiagram (k := k) (LaurentPolynomial k) :=
  NatIso.ofComponents (fun a => fibreTermIso prime m k B W a ≪≫ (torusEquiv k T a.len).toLinearEquiv.toModuleIso) (fun θ =>
    isoTrans_square _ _ _ _ _ _ _ (fibreTermIso_natural prime m k B W θ) (laurentTerm_square prime m k T θ))

/-- The finite singleton chart is the polynomial bar complex. -/
def polynomialComplexIso : stageFibre prime m k A V ≅ (Alt).obj (Bar.diagram k (Polynomial k)) :=
  fibreComplexIso prime m k A V ≪≫ (Alt).mapIso (polynomialDiagramIso prime m k P)

/-- The finite inverse-pair chart is the polynomial bar complex with one normal
coordinate per vertex. -/
def laurentComplexIso : stageFibre prime m k B W ≅ (Alt).obj (Bar.normalDiagram (k := k) (LaurentPolynomial k)) :=
  fibreComplexIso prime m k B W ≪≫ (Alt).mapIso (laurentDiagramIso prime m k T)

variable (f : A ⟶ B)

private theorem leftTerm_square (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (h : labelMap f V W hw P.idx = T.pos) (a : SimplexCategory) :
    ModuleCat.ofHom (renameDouble prime m f V W k hw a.len).toLinearMap ≫
      (torusEquiv k T a.len).toLinearEquiv.toModuleIso.hom =
    (polyEquiv k P a.len).toLinearEquiv.toModuleIso.hom ≫
      (Bar.along (Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial k)) (LaurentPolynomial.T 0) false).app a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  refine (DFunLike.congr_fun (leftRestriction prime m f V W k P T hw h a.len) z).trans ?_
  exact (Bar.along_apply (Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial k))
    (LaurentPolynomial.T 0) false a.len (polyEquiv k P a.len z)).symm

private theorem rightTerm_square (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (h : labelMap f V W hw P.idx = T.neg) (h2 : (2 : k) = 0) (a : SimplexCategory) :
    ModuleCat.ofHom (renameDouble prime m f V W k hw a.len).toLinearMap ≫
      (torusEquiv k T a.len).toLinearEquiv.toModuleIso.hom =
    (polyEquiv k P a.len).toLinearEquiv.toModuleIso.hom ≫
      (Bar.along (Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial k)) (LaurentPolynomial.T (-2)) true).app a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  refine (DFunLike.congr_fun (rightRestriction prime m f V W k P T hw h h2 a.len) z).trans ?_
  exact (Bar.along_apply (Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial k))
    (LaurentPolynomial.T (-2)) true a.len (polyEquiv k P a.len z)).symm

private theorem leftDiagram_natural (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (h : labelMap f V W hw P.idx = T.pos) :
    fibreNatMap prime m k A V W f hw ≫ (laurentDiagramIso prime m k T).hom =
      (polynomialDiagramIso prime m k P).hom ≫
        Bar.along (Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial k)) (LaurentPolynomial.T 0) false := by
  apply NatTrans.ext
  funext a
  let t := Bar.along (k := k) (R := Polynomial k) (Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial k)) (LaurentPolynomial.T 0) false
  have h₁ := fibreTermIso_relabel prime m k A V (f := f) (W := W) hw a
  have h₂ := leftTerm_square prime m k P T f hw h a
  exact isoTrans_square ((fibreNatMap prime m k A V W f hw).app a)
    (ModuleCat.ofHom (renameDouble prime m f V W k hw a.len).toLinearMap) (t.app a)
    (fibreTermIso prime m k A V a) (fibreTermIso prime m k B W a)
    (polyEquiv k P a.len).toLinearEquiv.toModuleIso (torusEquiv k T a.len).toLinearEquiv.toModuleIso h₁ h₂

private theorem rightDiagram_natural (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (h : labelMap f V W hw P.idx = T.neg) (h2 : (2 : k) = 0) :
    fibreNatMap prime m k A V W f hw ≫ (laurentDiagramIso prime m k T).hom =
      (polynomialDiagramIso prime m k P).hom ≫
        Bar.along (Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial k)) (LaurentPolynomial.T (-2)) true := by
  apply NatTrans.ext
  funext a
  let t := Bar.along (k := k) (R := Polynomial k) (Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial k)) (LaurentPolynomial.T (-2)) true
  have h₁ := fibreTermIso_relabel prime m k A V (f := f) (W := W) hw a
  have h₂ := rightTerm_square prime m k P T f hw h h2 a
  exact isoTrans_square ((fibreNatMap prime m k A V W f hw).app a)
    (ModuleCat.ofHom (renameDouble prime m f V W k hw a.len).toLinearMap) (t.app a)
    (fibreTermIso prime m k A V a) (fibreTermIso prime m k B W a)
    (polyEquiv k P a.len).toLinearEquiv.toModuleIso (torusEquiv k T a.len).toLinearEquiv.toModuleIso h₁ h₂

/-- The first chart restriction uses the positive label, with zero normal shift. -/
theorem polynomialComplexIso_left (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (h : labelMap f V W hw P.idx = T.pos) :
    stageFibreMap prime m k A V W f hw ≫ (laurentComplexIso prime m k T).hom =
      (polynomialComplexIso prime m k P).hom ≫ (Alt).map
        (Bar.along (Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial k)) (LaurentPolynomial.T 0) false) := by
  let t := Bar.along (k := k) (R := Polynomial k) (Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial k)) (LaurentPolynomial.T 0) false
  let u := fibreNatMap prime m k A V W f hw
  let e := polynomialDiagramIso prime m k P
  let d := laurentDiagramIso prime m k T
  have h₁ := fibreComplexIso_natural prime m k A V (f := f) (W := W) hw
  have h₂ := mapIso_square (Alt) u t e d (leftDiagram_natural prime m k P T f hw h)
  exact isoTrans_square (stageFibreMap prime m k A V W f hw) ((Alt).map u) ((Alt).map t)
    (fibreComplexIso prime m k A V) (fibreComplexIso prime m k B W) ((Alt).mapIso e) ((Alt).mapIso d) h₁ h₂

/-- In characteristic two the inverse chart restriction uses T⁻² times the
successive tangent increments, shifted by the free normal vertices. -/
theorem polynomialComplexIso_right (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (h : labelMap f V W hw P.idx = T.neg) (h2 : (2 : k) = 0) :
    stageFibreMap prime m k A V W f hw ≫ (laurentComplexIso prime m k T).hom =
      (polynomialComplexIso prime m k P).hom ≫ (Alt).map
        (Bar.along (Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial k)) (LaurentPolynomial.T (-2)) true) := by
  let t := Bar.along (k := k) (R := Polynomial k) (Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial k)) (LaurentPolynomial.T (-2)) true
  let u := fibreNatMap prime m k A V W f hw
  let e := polynomialDiagramIso prime m k P
  let d := laurentDiagramIso prime m k T
  have h₁ := fibreComplexIso_natural prime m k A V (f := f) (W := W) hw
  have h₂ := mapIso_square (Alt) u t e d (rightDiagram_natural prime m k P T f hw h h2)
  exact isoTrans_square (stageFibreMap prime m k A V W f hw) ((Alt).map u) ((Alt).map t)
    (fibreComplexIso prime m k A V) (fibreComplexIso prime m k B W) ((Alt).mapIso e) ((Alt).mapIso d) h₁ h₂

end Diagrams

end Masullo.Complete.Globalisation.LineDescent
