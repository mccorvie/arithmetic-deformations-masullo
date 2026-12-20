module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Fractions
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Product_Imports

/-! Complete (II.3.1.1.4), p. 173. To check multiplication on generators,
pass the normalized product through the two Bockstein relations and then localize. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison

open CategoryTheory Limits ADIV
open ADII.Hab (decalageCycles bocksteinRel mem_decalageCycles_iff)
open scoped TensorProduct ChangeOfRings
variable {A : Type} [CommRing A] {G : ADIV.AllOrders.Prism A}

section
variable (B : CosimplicialObject (CommAlgCat.{0} A))
local notation "X" => Functor.obj (cochains A) B
local notation "Y" => Functor.obj (cochainsNat A) B

private def termEquiv (i : ℕ) : (X).X i ≅ (Y).X i :=
  (Y).extendXIso ComplexShape.embeddingUpNat (i := i) rfl

private theorem term_d (i : ℕ) (x : (X).X i) :
    (termEquiv B (i+1)).hom ((X).d i (↑(i+1 : ℕ) : ℤ) x) =
      (Y).d i (i+1) ((termEquiv B i).hom x) := by
  have e : (X).d i (↑(i+1 : ℕ) : ℤ) ≫ (termEquiv B (i+1)).hom =
      (termEquiv B i).hom ≫ (Y).d i (i+1) := by
    dsimp only [termEquiv]
    erw [(Y).extend_d_eq ComplexShape.embeddingUpNat (i := i) (j := i+1)
      (i' := i) (j' := ↑(i+1 : ℕ)) rfl rfl, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  exact ConcreteCategory.congr_hom e x

/-- The value of the differential is the alternating sum of all cofaces. -/
theorem cochainValue_step (i : ℕ) (x : (X).X i) :
    cochainValue B (i+1) ((X).d i (↑(i+1 : ℕ) : ℤ) x) =
      ∑ j : Fin (i+2), (-1 : ℤ)^j.val •
        (B.map (SimplexCategory.δ j)).hom (cochainValue B i x) := by
  refine (congrArg Subtype.val (term_d B i x)).trans ?_
  refine (Chapter2.normalizedCochains_d (underlyingModule A) B i ((termEquiv B i).hom x)).trans ?_
  simp only [ADIII.cosimplicialCofaceSum, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

private def product {i j l : ℕ} (h : i+j = l) :
    (X).X i →ₗ[A] (X).X j →ₗ[A] (X).X l :=
  let f : (Y).X i →ₗ[A] (Y).X j →ₗ[A] (Y).X l :=
    Chapter2.normalizedFrontBack (𝟭 _) B h
  ((f.comp (termEquiv B i).hom.hom).compl₂ (termEquiv B j).hom.hom).compr₂ (termEquiv B l).inv.hom

private theorem term_product {i j l : ℕ} (h : i+j = l) (x : (X).X i) (y : (X).X j) :
    (termEquiv B l).hom (product B h x y) =
      Chapter2.normalizedFrontBack (𝟭 _) B h ((termEquiv B i).hom x) ((termEquiv B j).hom y) :=
  ModuleCat.hom_inv_apply (termEquiv B l) _

private theorem product_d {i j l : ℕ} (h : i+j = l) (x : (X).X i) (y : (X).X j) :
    (X).d l (↑(l+1 : ℕ) : ℤ) (product B h x y) =
      product B (show i+1+j = l+1 by omega) ((X).d i (↑(i+1 : ℕ) : ℤ) x) y +
      (-1 : ℤ)^i • product B (show i+(j+1) = l+1 by omega) x
        ((X).d j (↑(j+1 : ℕ) : ℤ) y) := by
  apply (termEquiv B (l+1)).toLinearEquiv.injective
  change (termEquiv B (l+1)).hom _ = (termEquiv B (l+1)).hom _
  rw [term_d, term_product, map_add, map_zsmul, term_product, term_product, term_d, term_d]
  exact Chapter2.normalizedFrontBack_leibniz (𝟭 _) B h _ _

private theorem product_value (i j : ℕ) (x : (X).X i) (y : (X).X j) :
    cochainValue B (i+j) (product B rfl x y) =
      (B.map (front i j)).hom (cochainValue B i x) *
      (B.map (back i j)).hom (cochainValue B j y) := by
  have h₁ : front i j = SimplexCategory.subinterval 0 i (by omega : 0+i ≤ i+j) := by ext v; rfl
  have h₂ : back i j = SimplexCategory.subinterval i j le_rfl := by
    ext v
    exact Nat.add_comm i v.val
  rw [h₁, h₂]
  exact congrArg Subtype.val (term_product B rfl x y)

variable (t : A)
local notation "Z" => decalageCycles t (X)
local notation "R" => bocksteinRel t (X)

private theorem divisible (i : ℕ) (x : Z (i : ℤ)) :
    ∃ w, (X).d i (↑(i+1 : ℕ) : ℤ) x.val = t • w := by
  rw [Nat.cast_succ]
  obtain ⟨w, hw⟩ := (mem_decalageCycles_iff _ _ _ _).mp x.property
  exact ⟨w, hw.symm⟩

private theorem product_mem (i j : ℕ) (x : Z (i : ℤ)) (y : Z (j : ℤ)) :
    product B (i := i) (j := j) rfl x.val y.val ∈ Z (↑(i+j : ℕ) : ℤ) := by
  obtain ⟨w, hw⟩ := divisible B t i x
  obtain ⟨v, hv⟩ := divisible B t j y
  have e := product_d B (i := i) (j := j) rfl x.val y.val
  rw [hw, hv, map_smul, LinearMap.smul_apply, map_smul, smul_comm ((-1 : ℤ)^i) t,
    ← smul_add] at e
  apply (mem_decalageCycles_iff _ _ _ _).mpr
  rw [← Nat.cast_succ]
  exact ⟨_, e.symm⟩

/-- Normalized cup on cochains whose differential is divisible by the divisor. -/
def cycleProduct (i j : ℕ) :
    Z (i : ℤ) →ₗ[A] Z (j : ℤ) →ₗ[A] Z (↑(i+j : ℕ) : ℤ) :=
  LinearMap.mk₂ A (fun x y => ⟨_, product_mem B t i j x y⟩)
    (fun x y z => Subtype.ext (by simp only [Submodule.coe_add, map_add, LinearMap.add_apply]))
    (fun a x y => Subtype.ext (by simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply]))
    (fun x y z => Subtype.ext (by simp only [Submodule.coe_add, map_add]))
    (fun a x y => Subtype.ext (by simp only [Submodule.coe_smul, map_smul]))

/-- The cup on representatives is the front and back product. -/
theorem cycleProduct_value (i j : ℕ) (x : Z (i : ℤ)) (y : Z (j : ℤ)) :
    cochainValue B (i+j) (cycleProduct B t i j x y).val =
      (B.map (front i j)).hom (cochainValue B i x.val) *
      (B.map (back i j)).hom (cochainValue B j y.val) :=
  product_value B i j x.val y.val

private theorem relation (i : ℕ) (x : Z (i : ℤ)) (hx : x ∈ R (i : ℤ)) :
    ∃ w, ∃ y : (X).X ((i : ℤ)-1), t • w + (X).d ((i : ℤ)-1) i y = x.val := by
  have hd : ⨆ j, LinearMap.range ((X).d j i).hom =
      LinearMap.range ((X).d ((i : ℤ)-1) i).hom := by
    refine le_antisymm (iSup_le fun j => ?_)
      (le_iSup (fun j => LinearMap.range ((X).d j i).hom) _)
    by_cases hj : j + 1 = (i : ℤ)
    · obtain rfl : j = (i : ℤ) - 1 := by omega
      exact le_rfl
    · rw [(X).shape j i hj]
      rintro _ ⟨a, rfl⟩
      exact Submodule.zero_mem _
  rw [bocksteinRel, hd, Submodule.mem_comap, Submodule.mem_sup] at hx
  obtain ⟨_, ⟨w, rfl⟩, _, ⟨y, rfl⟩, hx⟩ := hx
  exact ⟨w, y, hx⟩

private theorem relation_zero (x : Z ((0 : ℕ) : ℤ)) (hx : x ∈ R ((0 : ℕ) : ℤ)) :
    ∃ w, t • w = x.val := by
  obtain ⟨w, y, hw⟩ := relation B t 0 x hx
  have h : IsZero ((X).X ((↑(0 : ℕ) : ℤ)-1)) :=
    (Y).isZero_extend_X ComplexShape.embeddingUpNat _ (fun i hi => by
      rw [ComplexShape.embeddingUpNat_f] at hi
      omega)
  have := ModuleCat.subsingleton_of_isZero h
  rw [Subsingleton.elim y 0, map_zero, add_zero] at hw
  exact ⟨w, hw⟩

private theorem relation_succ (i : ℕ) (x : Z (↑(i+1 : ℕ) : ℤ)) (hx : x ∈ R (↑(i+1 : ℕ) : ℤ)) :
    ∃ w, ∃ y : (X).X i, t • w + (X).d i (↑(i+1 : ℕ) : ℤ) y = x.val := by
  have h := relation B t (i+1) x hx
  rwa [show (↑(i+1 : ℕ) : ℤ) - 1 = i by omega] at h

private theorem mem_relation {i : ℕ} {j : ℤ} (x : Z (i : ℤ))
    (w : (X).X i) (y : (X).X j) (e : t • w + (X).d j i y = x.val) : x ∈ R (i : ℤ) := by
  apply Submodule.mem_comap.mpr
  refine Submodule.mem_sup.mpr ⟨_, ⟨w, rfl⟩, _, ?_, e⟩
  exact (le_iSup (fun k => LinearMap.range ((X).d k i).hom) j) ⟨y, rfl⟩

private theorem cycleProduct_left (i j : ℕ) (y : Z (j : ℤ)) :
    R (i : ℤ) ≤ (R (↑(i+j : ℕ) : ℤ)).comap (cycleProduct B t i j |>.flip y) := by
  intro x hx
  apply Submodule.mem_comap.mpr
  cases i with
  | zero =>
    obtain ⟨w, hw⟩ := relation_zero B t x hx
    refine mem_relation B t (i := 0+j) _ (product B (i := 0) (j := j) rfl w y.val)
      (j := 0) 0 ?_
    rw [map_zero, add_zero]
    exact (by rw [← LinearMap.smul_apply, ← map_smul, hw]; rfl)
  | succ i =>
    obtain ⟨w, u, hu⟩ := relation_succ B t i x hx
    obtain ⟨v, hv⟩ := divisible B t j y
    have e := product_d B (i := i) (j := j) rfl u y.val
    rw [hv, map_smul, smul_comm ((-1 : ℤ)^i) t] at e
    have eq : i+j+1 = i.succ+j := by omega
    have aux {l : ℕ} (h : i+j+1 = l) (h₁ : i.succ+j = l) (h₂ : i+(j+1) = l) :
        t • (product B h₁ w y.val - (-1 : ℤ)^i • product B h₂ u v) +
          (X).d (↑(i+j : ℕ) : ℤ) l (product B rfl u y.val) = product B h₁ x.val y.val := by
      subst l
      rw [e, ← hu, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_sub]
      abel
    exact mem_relation B t (i := i.succ+j) _ _ _ (aux eq rfl (by omega))

private theorem cycleProduct_right (i j : ℕ) (x : Z (i : ℤ)) :
    R (j : ℤ) ≤ (R (↑(i+j : ℕ) : ℤ)).comap (cycleProduct B t i j x) := by
  intro y hy
  apply Submodule.mem_comap.mpr
  cases j with
  | zero =>
    obtain ⟨v, hv⟩ := relation_zero B t y hy
    refine mem_relation B t (i := i+0) _ (product B (i := i) (j := 0) rfl x.val v)
      (j := 0) 0 ?_
    rw [map_zero, add_zero (t • _), ← map_smul, hv]
    rfl
  | succ j =>
    obtain ⟨v, u, hu⟩ := relation_succ B t j y hy
    obtain ⟨w, hw⟩ := divisible B t i x
    have e := product_d B (i := i) (j := j) rfl x.val u
    rw [hw, map_smul, LinearMap.smul_apply] at e
    let s := (-1 : ℤ)^i
    have ss : s * s = 1 := by rw [show s = (-1 : ℤ)^i from rfl, ← mul_pow, neg_mul_neg,
      one_mul, one_pow]
    refine mem_relation B t (i := i+j.succ) _
      (product B (i := i) (j := j+1) rfl x.val v -
        s • product B (show i+1+j = i+(j+1) by omega) w u)
      (j := ↑(i+j : ℕ)) (s • product B rfl x.val u) ?_
    change _ = product B (i := i) (j := j+1) rfl x.val y.val
    rw [← hu, map_add, map_smul (product B (i := i) (j := j+1) rfl x.val) t, map_zsmul]
    erw [e, smul_add, smul_smul, ss, one_smul,
      smul_sub, smul_comm t s]
    abel

end
section
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    (N : AllOrders.Normalized G) (B : CosimplicialObject (CommAlgCat.{0} A))
local notation "D" => Coeff n M
local notation "t" => AllOrders.Normalized.d N (Subtype.val n)
local notation "X" => Functor.obj (cochains A) B
local notation "Z" => decalageCycles t (X)
local notation "R" => bocksteinRel t (X)
local notation "H[" i "]" => Functor.obj (cohomology n M i) B

private theorem classIso (hB : ∀ i, IsSMulRegular ((X).X i) t) (i : ℕ) :
    ∃ e : (ModuleCat.extendScalars (toCoeff n M)).obj
        ((ADII.Hab.bockstein t (X) hB).X i) ≅ H[i],
      ∀ x : Z (i : ℤ), e.hom ((1 : D) ⊗ₜ[A,toCoeff n M] (Submodule.Quotient.mk x)) =
          cocycleClass n M N B i x := by
  obtain ⟨e, he⟩ := ADII.Hab.bockstein_flat_specialization _ _ hB (toCoeff n M)
    (flat_factor n M N) i
  refine ⟨e, fun x => ?_⟩
  obtain ⟨z, hz, hπ⟩ := he x
  have hz' : z = cocycle n M N B i x := by
    apply (ModuleCat.mono_iff_injective (((fibre n M).obj B).iCycles i)).mp inferInstance
    exact hz.trans (iCycles_cocycle n M N B i x).symm
  subst z
  exact hπ

private theorem induce (hB : ∀ i, IsSMulRegular ((X).X i) t) (i j : ℕ)
    (f : Z (i : ℤ) →ₗ[A] Z (j : ℤ)) (hf : R (i : ℤ) ≤ (R (j : ℤ)).comap f) :
    ∃ g : ↥(H[i]) →ₗ[D] ↥(H[j]), ∀ x, g (cocycleClass n M N B i x) = cocycleClass n M N B j (f x) := by
  obtain ⟨e, he⟩ := classIso n M N B hB i
  obtain ⟨b, hb⟩ := classIso n M N B hB j
  let W := ADII.Hab.bockstein t (X) hB
  let v : W.X i ⟶ W.X j := ModuleCat.ofHom ((R i).mapQ (R j) f hf)
  let w := (ModuleCat.extendScalars (toCoeff n M)).map v
  refine ⟨(e.inv ≫ w ≫ b.hom).hom, fun x => ?_⟩
  rw [← he]
  exact (congrArg (w ≫ b.hom) (ModuleCat.inv_hom_apply e _)).trans (hb (f x))

/-- Fixing the left representative induces a linear operation on fibre cohomology. -/
theorem cup_right (hB : ∀ i, IsSMulRegular ((X).X i) t) (i j : ℕ) (x : Z (i : ℤ)) :
    ∃ g : ↥(H[j]) →ₗ[D] ↥(H[i+j]), ∀ y, g (cocycleClass n M N B j y) =
      cocycleClass n M N B (i+j) (cycleProduct B t i j x y) :=
  induce n M N B hB j (i+j) _ (cycleProduct_right B t i j x)

/-- Fixing the right representative induces a linear operation on fibre cohomology. -/
theorem cup_left (hB : ∀ i, IsSMulRegular ((X).X i) t) (i j : ℕ) (y : Z (j : ℤ)) :
    ∃ g : ↥(H[i]) →ₗ[D] ↥(H[i+j]), ∀ x, g (cocycleClass n M N B i x) =
      cocycleClass n M N B (i+j) (cycleProduct B t i j x y) := by
    obtain ⟨f, hf⟩ := induce n M N B hB i (i+j) ((cycleProduct B t i j).flip y)
      (cycleProduct_left B t i j y)
    refine ⟨f, fun x => (hf x).trans ?_⟩
    rw [LinearMap.flip_apply]

end

section
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    (N : AllOrders.Normalized G) (k : AllOrders.Choice) (P : Pair G)
local notation "D" => Coeff n M
local notation "A₀" => A ⧸ G.I
local notation "F" => fractionNerve N k P
local notation "X" => Functor.obj (cochains A) (F)
local notation "t" => AllOrders.Normalized.d N (Subtype.val n)
local notation "Z[" i "]" => decalageCycles t (X) (↑(i : ℕ) : ℤ)
local notation "O[" i "]" => HomologicalComplex.X (Functor.obj (forms n M) (Pair.alg P)) i
local notation "H[" i "]" => Functor.obj (cohomology n M i) (F)
local notation "c[" i "]" => cocycleClass n M N (F) i

/-- A differential expression in polynomial functions together with its concrete
representative. Products use front and back faces, and the differential divides
the cochain differential by the divisor. -/
inductive Symbol : ∀ i : ℕ, ↥(O[i]) → ↥(Z[i]) → Prop
  | function (f : MvPolynomial (Fin 1 × P.V.val) A) (x : Z[0])
      (hx : cochainValue (F) 0 x.val = algebraMap _
        (AllOrders.adams N _ k (presentation P.alg P.V 0).K)
        (AllOrders.polyPsi G _ n.val n.ne_zero f)) :
      Symbol 0 (functionForm n M P.alg (1 ⊗ₜ[A₀] (presentation P.alg P.V 0).eval f)) x
  | differential {i : ℕ} {ω : ↥(O[i])} {x : Z[i]} (hx : Symbol i ω x) (y : Z[i+1])
      (hy : t • y.val = (X).d i (↑(i+1 : ℕ) : ℤ) x.val) :
      Symbol (i+1) (((forms n M).obj P.alg).d i (i+1) ω) y
  | wedge {i j : ℕ} {ω : ↥(O[i])} {η : ↥(O[j])} {ζ : ↥(O[i+j])} {x : Z[i]} {y : Z[j]}
      (hx : Symbol i ω x) (hy : Symbol j η y) (hz : IsWedge n M P.alg ω η ζ) :
      Symbol (i+j) ζ (cycleProduct (F) t i j x y)

end

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
