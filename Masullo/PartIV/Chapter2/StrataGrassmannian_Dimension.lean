module

public import Masullo.PartIV.Chapter2.StrataGrassmannian_Windows
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Topology.KrullDimension
import Masullo.PartIV.Chapter2.StrataGrassmannian_Dimension_Imports

/-! Complete IV.2.4.1, pp. 418–419. Dimension from field points and translated fibres. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas.SmithAux

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

universe u

section FieldPoints

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

-- Apply a linear retraction to the equality of the two tensor inclusions.
open Algebra.TensorProduct in
private theorem surj_of_field_epi (F L : Type u) [Field F] [Field L] [Algebra F L]
    (h : ∀ (R : Type u) [CommRing R] [Algebra F R] (f g : L →ₐ[F] R), f = g) :
    Function.Surjective (algebraMap F L) := by
  obtain ⟨p,hp⟩ := (Algebra.linearMap F L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F L).injective)
  have hp1 : p 1 = 1 := by
    simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, map_one, LinearMap.id_apply]
      using LinearMap.congr_fun hp 1
  intro a
  have h₁ : a ⊗ₜ[F] (1 : L) = 1 ⊗ₜ[F] a :=
    DFunLike.congr_fun (h (L ⊗[F] L) includeLeft includeRight) a
  have e := congrArg (fun z => TensorProduct.rid F L (p.lTensor L z)) h₁
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hp1, map_one, one_mul,
    Algebra.smul_def, mul_one] at e
  exact ⟨_, e.symm⟩

-- A tuple which distinguishes all ring maps generates the extension as a field.
private theorem trdeg_bound (k : Type u) [Field k] [Algebra k K]
    {ι : Type} [Fintype ι] (x : ι → K)
    (h : ∀ (R : Type u) [CommRing R] (f g : K →+* R),
      f.comp (algebraMap k K) = g.comp (algebraMap k K) →
      (∀ i, f (x i) = g (x i)) → f = g) :
    Cardinal.toENat (Algebra.trdeg k K) ≤ Fintype.card ι := by
  let F := IntermediateField.adjoin k (Set.range x)
  have hs : Function.Surjective (algebraMap F K) := by
    apply surj_of_field_epi
    intro R _ _ f g
    have he (a : F) : f (a : K) = g (a : K) :=
      (f.commutes a).trans (g.commutes a).symm
    exact AlgHom.toRingHom_injective (h R f.toRingHom g.toRingHom
      (RingHom.ext fun a => he (algebraMap k F a))
      (fun i => he ⟨_,IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩))
  have halg : Algebra.IsAlgebraic F K := by
    refine ⟨fun a => ?_⟩
    obtain ⟨a,rfl⟩ := hs a
    exact (isIntegral_algebraMap).isAlgebraic
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  have hc : Cardinal.mk (Set.range x) ≤ (Fintype.card ι : Cardinal.{u}) := by
    simpa only [Cardinal.lift_id, Cardinal.lift_uzero, Cardinal.mk_fintype,
      Cardinal.lift_natCast] using Cardinal.mk_range_le_lift (f := x)
  simpa using Cardinal.toENat.monotone'
    ((Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)).trans hc)

open scoped nonZeroDivisors in
private theorem generic_array (k : Type u) [Field k] (ι : Type) [Fintype ι] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (x : ι → L),
      Cardinal.toENat (Algebra.trdeg k L) = Fintype.card ι ∧
      Function.Injective (MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] L) ∧
      ∀ (R : Type u) [CommRing R] (f g : L →+* R),
        f.comp (algebraMap k L) = g.comp (algebraMap k L) →
        (∀ i, f (x i) = g (x i)) → f = g := by
  let P := MvPolynomial ι k
  let L := FractionRing P
  let v := algebraMap P L
  let x : ι → L := fun i => v (MvPolynomial.X i)
  have hx : (MvPolynomial.aeval x : P →ₐ[k] L) = IsScalarTower.toAlgHom k P L :=
    MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ _
  have he (R : Type u) [CommRing R] (f g : L →+* R)
      (hc : f.comp (algebraMap k L) = g.comp (algebraMap k L))
      (h : ∀ i, f (x i) = g (x i)) : f = g := by
    refine IsLocalization.ringHom_ext P⁰ (MvPolynomial.ringHom_ext (fun a => ?_) h)
    rw [IsScalarTower.algebraMap_eq k P L] at hc
    exact DFunLike.congr_fun hc a
  refine ⟨L,inferInstance,inferInstance,x,le_antisymm (trdeg_bound k x he) ?_,?_,he⟩
  · have h := Cardinal.toENat.monotone' (trdeg_le_of_injective
      (IsScalarTower.toAlgHom k P L) (IsFractionRing.injective P L))
    simpa [P, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype] using h
  · rw [hx]
    exact IsFractionRing.injective P L

end FieldPoints

section Dimension

variable {k : Type u} [Field k] {X : Scheme.{u}}

-- Evaluate the structure map at a point via the affine adjunction.
private theorem residue_base (π : X ⟶ Spec (.of k)) (x : X) :
    X.fromSpecResidueField x ≫ π =
      Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.Γevaluation x) := by
  rw [← cancel_mono (Spec (.of k)).isoSpec.hom]
  change _ ≫ (Spec _).toSpecΓ = _ ≫ (Spec _).toSpecΓ
  conv_lhs => rw [Category.assoc, Scheme.toSpecΓ_naturality]
  simp only [Scheme.fromSpecResidueField, Category.assoc, Scheme.fromSpecStalk_toSpecΓ_assoc,
    ← Spec.map_comp]
  rw [← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Spec.map_inj, Iso.hom_inv_id_assoc]
  rfl

-- Along a strict chain of irreducible closed subsets the transcendence degrees
-- at their generic points strictly increase.
attribute [local instance] specializationOrder in
private theorem dim_bound (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (d : WithBot ℕ∞)
    (h : ∀ (K : Type u) [Field K] [Algebra k K] (a : Spec (.of K) ⟶ X),
      a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k K)) → Mono a →
      (Cardinal.toENat (Algebra.trdeg k K) : WithBot ℕ∞) ≤ d) :
    topologicalKrullDim X ≤ d := by
  let (x : X) : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.Γevaluation x).hom.toAlgebra
  let t (x : X) := Cardinal.toENat (Algebra.trdeg k (X.residueField x))
  have hs : StrictMono t := by
    intro x y hxy
    have hl := trdeg_residueField_lt_of_specialization k X π hxy.le (Ne.symm hxy.ne)
    have hu := finTrdeg_iff_trdeg.mp (residueField_finTrdeg k π y)
    exact Cardinal.toENat_strictMonoOn (hl.trans hu).le hu.le hl
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints,
    Order.krullDim_eq_iSup_height]
  refine iSup_le fun x => ?_
  have hh := Order.height_le_height_apply_of_strictMono t hs x
  rw [Order.height_enat] at hh
  exact (WithBot.coe_le_coe.mpr hh).trans
    (h _ (X.fromSpecResidueField x) (by
      rw [residue_base, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]) inferInstance)

-- Every field point descends to its residue field, of degree bounded by dimension.
private theorem field_factor (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    {K : Type u} [Field K] (a : Spec (.of K) ⟶ X) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (b : Spec (.of F) ⟶ X)
      (f : F →+* K), b ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k F)) ∧
        Mono b ∧ Spec.map (CommRingCat.ofHom f) ≫ b = a ∧
        (Cardinal.toENat (Algebra.trdeg k F) : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  let x := a (IsLocalRing.closedPoint K)
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.Γevaluation x).hom.toAlgebra
  have hb : X.fromSpecResidueField x ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap k (X.residueField x))) := by
    rw [residue_base, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  let g := Scheme.descResidueField (Scheme.stalkClosedPointTo a)
  have hg : Spec.map g ≫ X.fromSpecResidueField x = a :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X a
  refine ⟨X.residueField x,inferInstance,inferInstance,X.fromSpecResidueField x,g.hom,hb,
    inferInstanceAs (Mono (X.fromSpecResidueField x)),?_,?_⟩
  · rw [CommRingCat.ofHom_hom]
    exact hg
  refine le_trans ?_ (topologicalKrullDimAt_le_topologicalKrullDim x)
  rw [topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X π x]
  exact le_add_of_nonneg_right ringKrullDim_nonneg_of_nontrivial

end Dimension

section PrincipalFibres

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- Over a monomorphic field point, coordinates on the fibre form a principal
open. Two affine pullbacks agree precisely when the coefficients and coordinates agree. -/
@[expose] def PrincipalFibres (ι : Type)
    (p : ∀ (L : Type u) [Field L], (Spec (.of L) ⟶ X) → (Spec (.of L) ⟶ Y)) : Prop :=
  ∀ (K : Type u) [Field K] (b : Spec (.of K) ⟶ Y), Mono b →
    ∃ D : MvPolynomial ι K, D ≠ 0 ∧
      ∀ (L : Type u) [Field L] [Algebra K L],
        ∃ e : {v : ι → L // IsUnit (MvPolynomial.aeval v D)} ≃
          {a : Spec (.of L) ⟶ X // p L a = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ b},
          ∀ v (R : Type u) [CommRing R] (f g : L →+* R),
            Spec.map (CommRingCat.ofHom f) ≫ (e v).val =
              Spec.map (CommRingCat.ofHom g) ≫ (e v).val ↔
            f.comp (algebraMap K L) = g.comp (algebraMap K L) ∧
              ∀ i, f (v.val i) = g (v.val i)

private theorem large_point (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType π] (d : ℕ)
    (hd : topologicalKrullDim Y = d) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (b : Spec (.of K) ⟶ Y),
      b ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k K)) ∧ Mono b ∧
      d ≤ Cardinal.toENat (Algebra.trdeg k K) := by
  by_contra! h
  cases d with
  | zero =>
    have hu := dim_bound π ⊥ fun K _ _ b hb hm => (not_lt_of_ge (show (0 : ℕ∞) ≤ _ from bot_le)
      (h K _ _ b hb hm)).elim
    rw [hd,← WithBot.coe_natCast] at hu
    exact WithBot.not_coe_le_bot _ hu
  | succ d =>
    have hu := dim_bound π (d : WithBot ℕ∞) (by
      intro K _ _ b hb hm
      rw [← WithBot.coe_natCast,WithBot.coe_le_coe,← ENat.lt_add_one_iff (ENat.natCast_ne_top d)]
      simpa only [Nat.cast_succ] using h K _ _ b hb hm)
    rw [hd,← WithBot.coe_natCast,← WithBot.coe_natCast,WithBot.coe_le_coe,Nat.cast_le] at hu
    exact Nat.not_succ_le_self _ hu

private theorem point_bound (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    {L : Type u} [Field L] [Algebra k L] (a : Spec (.of L) ⟶ X)
    (ha : a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (hm : ∀ (R : Type u) [CommRing R] (f g : L →+* R),
      Spec.map (CommRingCat.ofHom f) ≫ a = Spec.map (CommRingCat.ofHom g) ≫ a → f = g) :
    (Cardinal.toENat (Algebra.trdeg k L) : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  obtain ⟨K,_,_,b,i,hb,_,hi,hl⟩ := field_factor π a
  have hc : i.comp (algebraMap k K) = algebraMap k L := by
    rw [← hi, Category.assoc, hb, ← Spec.map_comp, Spec.map_inj] at ha
    exact congrArg CommRingCat.Hom.hom ha
  let : Algebra K L := i.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' hc.symm
  have h := trdeg_bound K (fun _ : Fin 0 => (0 : L)) (by
    intro R _ f g he _
    apply hm
    rw [← hi, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun q => Spec.map (CommRingCat.ofHom q) ≫ b) he)
  rw [Fintype.card_fin,Nat.cast_zero] at h
  rwa [← trdeg_add_eq k K,map_add,le_antisymm h bot_le,add_zero]

/-- Dimension of a family whose fibres are nonempty principal opens in a
fixed affine space. The dimension is computed by generic field points. -/
theorem dimension_of_principal_fibres (π : X ⟶ Spec (.of k)) (ρ : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType π] [LocallyOfFiniteType ρ] (d : ℕ) (hd : topologicalKrullDim Y = d)
    (ι : Type) [Fintype ι]
    (p : ∀ (L : Type u) [Field L], (Spec (.of L) ⟶ X) → (Spec (.of L) ⟶ Y))
    (hp : ∀ (L : Type u) [Field L] a, p L a ≫ ρ = a ≫ π)
    (hc : PrincipalFibres ι p) :
    topologicalKrullDim X = ((d + Fintype.card ι : ℕ) : WithBot ℕ∞) := by
  apply le_antisymm
  · apply dim_bound π
    intro L _ _ a ha hm
    obtain ⟨K,_,_,b,i,hb,hmono,hi,hl⟩ := field_factor ρ (p L a)
    have he : i.comp (algebraMap k K) = algebraMap k L := by
      have h := (hp L a).trans ha
      rw [← hi, Category.assoc,hb, ← Spec.map_comp,Spec.map_inj] at h
      exact congrArg CommRingCat.Hom.hom h
    let : Algebra K L := i.toAlgebra
    have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' he.symm
    obtain ⟨D,_,h⟩ := hc K b hmono
    obtain ⟨e,he⟩ := h L
    obtain ⟨v,hv⟩ := e.surjective ⟨a,hi.symm⟩
    have ht := trdeg_bound K v.val (by
      intro R _ f g hfg hv'
      have h' := (he v R f g).mpr ⟨hfg,hv'⟩
      rw [hv] at h'
      change Spec.map _ ≫ a = Spec.map _ ≫ a at h'
      rw [cancel_mono, Spec.map_inj] at h'
      exact congrArg CommRingCat.Hom.hom h')
    rw [hd,← WithBot.coe_natCast,WithBot.coe_le_coe] at hl
    rw [← trdeg_add_eq k K,map_add,← WithBot.coe_natCast,WithBot.coe_le_coe,Nat.cast_add]
    exact add_le_add hl ht
  · obtain ⟨K,_,_,b,hb,hmono,hk⟩ := large_point ρ d hd
    obtain ⟨D,hD,h⟩ := hc K b hmono
    obtain ⟨L,_,_,x,ht,hi,hx⟩ := generic_array K ι
    let : Algebra k L := Algebra.compHom L (algebraMap k K)
    have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨e,he⟩ := h L
    let v : {v : ι → L // IsUnit (MvPolynomial.aeval v D)} :=
      ⟨x,isUnit_iff_ne_zero.mpr fun h0 => hD (hi (h0.trans (map_zero _).symm))⟩
    have ha : (e v).val ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
      rw [← hp,(e v).property, Category.assoc,hb, ← Spec.map_comp,← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq]
    refine le_trans ?_ (point_bound π _ ha ?_)
    · rw [← trdeg_add_eq k K,map_add,ht,← WithBot.coe_natCast,WithBot.coe_le_coe,Nat.cast_add]
      exact add_le_add hk le_rfl
    · intro R _ f g hfg
      exact hx R f g ((he v R f g).mp hfg).1 ((he v R f g).mp hfg).2

end PrincipalFibres

section Jets

variable {r m : ℕ}

local notation "Ix" => Fin r × Fin r × Fin (m+1)

private theorem jet_congr {K R : Type u} [CommRing K] [CommRing R]
    {f g : K →+* R} {x : jetOpen K r m} (h : ∀ a, f (x.val a) = g (x.val a)) :
    jetMap f x = jetMap g x := by
  apply Subtype.ext
  funext a
  rw [jetMap_val, jetMap_val, h]

-- Nonemptiness on the coordinate subspace ensures the restricted determinant
-- remains nonzero at the generic point.
private theorem generic_jet (k : Type u) [Field k] (s : Finset Ix) (y : jetOpen k r m)
    (hy : ∀ a ∈ s, y.val a = 0) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (z : jetOpen L r m),
      Cardinal.toENat (Algebra.trdeg k L) = (sᶜ : Finset Ix).card ∧
      (∀ a ∈ s, z.val a = 0) ∧
      ∀ (R : Type u) [CommRing R] (f g : L →+* R),
        f.comp (algebraMap k L) = g.comp (algebraMap k L) → jetMap f z = jetMap g z → f = g := by
  obtain ⟨L,_,_,x,hd,hinj,he⟩ := generic_array k ↥(sᶜ : Finset Ix)
  let P := MvPolynomial ↥(sᶜ : Finset Ix) k
  let Z (a : Ix) : P := if h : a ∈ sᶜ then MvPolynomial.X ⟨a,h⟩ else 0
  let M : Matrix (Fin r) (Fin r) P := Matrix.of fun i j => Z (i,j,0)
  let u : P →ₐ[k] k := MvPolynomial.aeval fun a => y.val a.val
  have hu (a : Ix) : u (Z a) = y.val a := by
    by_cases h : a ∈ sᶜ
    · rw [show Z a = MvPolynomial.X ⟨a,h⟩ from dite_eq_left h]
      exact MvPolynomial.aeval_X _ _
    · rw [show Z a = 0 from dite_eq_right h, map_zero, hy a (by simpa using h)]
  have hn : M.det ≠ 0 := by
    have hm : M.map u = Matrix.of (fun i j : Fin r => y.val (i,j,0)) :=
      Matrix.ext fun i j => hu (i,j,0)
    intro e
    apply y.property.ne_zero
    rw [← hm, ← show u M.det = (M.map u).det from u.map_det M, e, map_zero]
  let v : P →ₐ[k] L := MvPolynomial.aeval x
  have hv : IsUnit (M.map v).det := by
    rw [← show v M.det = (M.map v).det from v.map_det M, isUnit_iff_ne_zero]
    exact fun h => hn (hinj (h.trans (map_zero v).symm))
  let z : jetOpen L r m := ⟨fun i => v (Z i),hv⟩
  refine ⟨L,_,_,z,by simpa only [Fintype.card_coe] using hd,?_,?_⟩
  · intro a ha
    change v (Z a) = 0
    rw [show Z a = 0 from dite_eq_right (by simpa using ha), map_zero]
  · intro R _ f g h e
    apply he R f g h
    intro i
    have hi := congrArg (fun t : jetOpen R r m => t.val i.val) e
    have hvx : z.val i = x i := by
      change v (Z i) = x i
      rw [show Z i = MvPolynomial.X i from dite_eq_left i.property]
      exact MvPolynomial.aeval_X _ _
    rw [jetMap_val, jetMap_val, hvx] at hi
    exact hi

variable {k : Type u} [Field k] {X : Scheme.{u}}

private theorem hom_comp_eq {K L R : Type u} [CommRing K] [CommRing L] [CommRing R]
    (f g : L →+* R) (e : K →+* L) (a : Spec (.of K) ⟶ X) [Mono a]
    (h : Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom e) ≫ a =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom e) ≫ a) :
    f.comp e = g.comp e := by
  rw [← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp,
    Spec.map_inj] at h
  exact congrArg CommRingCat.Hom.hom h

private theorem jet_tower_bound {K L : Type u} [Field K] [Field L]
    [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (s : Finset Ix) (hd : Cardinal.toENat (Algebra.trdeg K L) = (sᶜ : Finset Ix).card)
    (h : Cardinal.toENat (Algebra.trdeg k L) ≤ Fintype.card Ix) :
    Cardinal.toENat (Algebra.trdeg k K) ≤ s.card := by
  rw [← trdeg_add_eq k K, map_add, hd, ← s.card_add_card_compl, Nat.cast_add] at h
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h

-- Over a residue field, translate a generic point of the coordinate subspace
-- back into the fibre. Its coefficients also determine the base point.
private theorem jet_upper (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π] (s : Finset Ix)
    (q : ∀ (R : Type u) [CommRing R] [Algebra k R], jetOpen R r m → (Spec (.of R) ⟶ X))
    (hn : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) x, q S (jetMap f.toRingHom x) =
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ q R x)
    (hs : ∀ (K : Type u) [Field K] [Algebra k K] (a : Spec (.of K) ⟶ X),
      a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k K)) → ∃ x, q K x = a)
    (t : ∀ (R : Type u) [CommRing R], jetOpen R r m → jetOpen R r m → jetOpen R r m)
    (hb : ∀ (R : Type u) [CommRing R] x, Function.Bijective (t R x))
    (ht : ∀ (R S : Type u) [CommRing R] [CommRing S] (f : R →+* S) x y,
      jetMap f (t R x y) = t S (jetMap f x) (jetMap f y))
    (hf : ∀ (R : Type u) [CommRing R] [Algebra k R] x y,
      q R x = q R y ↔ ∀ a ∈ s, (t R x y).val a = 0) :
    topologicalKrullDim X ≤ (s.card : WithBot ℕ∞) := by
  apply dim_bound π
  intro K _ _ a ha hmono
  obtain ⟨x,hx⟩ := hs K a ha
  obtain ⟨L,_,_,z,hd,hz,he⟩ := generic_jet K s (t K x x) ((hf K x x).mp rfl)
  let : Algebra k L := Algebra.compHom L (algebraMap k K)
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := IsScalarTower.toAlgHom k K L
  let x' := jetMap e.toRingHom x
  obtain ⟨y,hy⟩ := (hb L x').surjective z
  have hq : q L y = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ a := by
    rw [← hx, ← hn, eq_comm, hf]
    exact hy.symm ▸ hz
  rw [← WithBot.coe_natCast]
  apply WithBot.coe_le_coe.mpr
  apply jet_tower_bound s hd
  apply trdeg_bound k y.val
  intro R _ f g hc h
  let : Algebra k R := (g.comp (algebraMap k L)).toAlgebra
  let f' : L →ₐ[k] R := { f with commutes' := DFunLike.congr_fun hc }
  let g' : L →ₐ[k] R := { g with commutes' := fun _ => rfl }
  have ey : jetMap f y = jetMap g y := jet_congr h
  have ec : f.comp e.toRingHom = g.comp e.toRingHom := by
    apply hom_comp_eq f g e.toRingHom a
    rw [← hq]
    exact (hn L R f' y).symm.trans ((congrArg (q R) ey).trans (hn L R g' y))
  apply he R f g ec
  have ex : jetMap f x' = jetMap g x' :=
    jet_congr fun i => by rw [jetMap_val]; exact DFunLike.congr_fun ec _
  rw [← hy, ht, ht, ex, ey]

-- Conversely translate the generic jet by a lift of its image over the residue
-- field. Only the coordinates outside the cut can contribute transcendence degree.
private theorem jet_lower (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π] (s : Finset Ix)
    (q : ∀ (R : Type u) [CommRing R] [Algebra k R], jetOpen R r m → (Spec (.of R) ⟶ X))
    (hp : ∀ (R : Type u) [CommRing R] [Algebra k R] x,
      q R x ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (hn : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) x, q S (jetMap f.toRingHom x) =
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ q R x)
    (hs : ∀ (K : Type u) [Field K] [Algebra k K] (a : Spec (.of K) ⟶ X),
      a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k K)) → ∃ x, q K x = a)
    (t : ∀ (R : Type u) [CommRing R], jetOpen R r m → jetOpen R r m → jetOpen R r m)
    (hb : ∀ (R : Type u) [CommRing R] x, Function.Bijective (t R x))
    (ht : ∀ (R S : Type u) [CommRing R] [CommRing S] (f : R →+* S) x y,
      jetMap f (t R x y) = t S (jetMap f x) (jetMap f y))
    (hf : ∀ (R : Type u) [CommRing R] [Algebra k R] x y,
      q R x = q R y ↔ ∀ a ∈ s, (t R x y).val a = 0) :
    (s.card : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  obtain ⟨L,_,_,y,hd,_,he⟩ := generic_jet k (∅ : Finset Ix)
    (jetPoint m 1) (fun a ha => (Finset.notMem_empty _ ha).elim)
  obtain ⟨K,_,_,a,i,ha,_,hi,hl⟩ := field_factor π (q L y)
  have hc : i.comp (algebraMap k K) = algebraMap k L := by
    have hh := hp L y
    rw [← hi, Category.assoc, ha, ← Spec.map_comp, Spec.map_inj] at hh
    exact congrArg CommRingCat.Hom.hom hh
  let : Algebra K L := i.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' hc.symm
  let e := IsScalarTower.toAlgHom k K L
  obtain ⟨x,hx⟩ := hs K a ha
  let x' := jetMap e.toRingHom x
  have hz : ∀ a ∈ s, (t L x' y).val a = 0 := by
    apply (hf L x' y).mp
    rw [show x' = jetMap e.toRingHom x from rfl, hn, hx]
    exact hi
  have htr : Cardinal.toENat (Algebra.trdeg K L) ≤ (sᶜ : Finset Ix).card := by
    rw [← Fintype.card_coe]
    apply trdeg_bound K (fun i : ↥(sᶜ : Finset Ix) => (t L x' y).val i)
    intro R _ f g hfg h
    have ex : jetMap f x' = jetMap g x' :=
      jet_congr fun i => by rw [jetMap_val]; exact DFunLike.congr_fun hfg _
    have hty : jetMap f (t L x' y) = jetMap g (t L x' y) := by
      apply jet_congr
      intro j
      by_cases hj : j ∈ s
      · rw [hz j hj, map_zero, map_zero]
      · exact h ⟨j, Finset.mem_compl.mpr hj⟩
    rw [ht, ht, ex] at hty
    exact he R f g (by rw [← hc]; exact congrArg (·.comp (algebraMap k K)) hfg)
      ((hb R _).injective hty)
  rw [← trdeg_add_eq k K, map_add, Finset.compl_empty, Finset.card_univ,
    ← s.card_add_card_compl, Nat.cast_add] at hd
  refine le_trans ?_ hl
  rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
  apply (ENat.add_le_add_iff_right (ENat.natCast_ne_top (sᶜ : Finset Ix).card)).mp
  rw [← hd]
  exact add_le_add le_rfl htr

/-- Paper: Complete Proposition IV.2.4.1.1, pp. 418–419. Count the coordinates
cut out in a translated fibre by comparing transcendence degrees. -/
theorem dimension_of_jet_fibres (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (_qc : QuasiCompact π) (s : Finset Ix)
    (q : ∀ (R : Type u) [CommRing R] [Algebra k R], jetOpen R r m → (Spec (.of R) ⟶ X))
    (hp : ∀ (R : Type u) [CommRing R] [Algebra k R] x,
      q R x ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (hn : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) x, q S (jetMap f.toRingHom x) =
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ q R x)
    (hs : ∀ (K : Type u) [Field K] [Algebra k K] (a : Spec (.of K) ⟶ X),
      a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k K)) → ∃ x, q K x = a)
    (t : ∀ (R : Type u) [CommRing R], jetOpen R r m → jetOpen R r m → jetOpen R r m)
    (hb : ∀ (R : Type u) [CommRing R] x, Function.Bijective (t R x))
    (ht : ∀ (R S : Type u) [CommRing R] [CommRing S] (f : R →+* S) x y,
      jetMap f (t R x y) = t S (jetMap f x) (jetMap f y))
    (hf : ∀ (R : Type u) [CommRing R] [Algebra k R] x y,
      q R x = q R y ↔ ∀ a ∈ s, (t R x y).val a = 0) :
    topologicalKrullDim X = (s.card : WithBot ℕ∞) :=
  le_antisymm (jet_upper π s q hn hs t hb ht hf) (jet_lower π s q hp hn hs t hb ht hf)

end Jets

end Masullo.PartIV.Shtukas.SmithAux
