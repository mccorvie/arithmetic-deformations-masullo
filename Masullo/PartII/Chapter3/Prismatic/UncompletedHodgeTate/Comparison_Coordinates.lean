module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Tangent
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Fibre
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Nerve
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Coordinates_Imports

/-! Complete Lemma II.3.1.2.1, p. 174. The calculation in tangent coordinates
reduces to the labels and their divided first differences. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
open CategoryTheory AlgebraicTopology ADII.Hab ADII.Hab.TangentNerve
open scoped TensorProduct
section
variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] {d : ℕ} (v : Fin d → M)
local notation "T" => tangent B v
local notation "Funcs[" i "]" => SymmetricAlgebra B
  (Module.Dual B ((Fin ((i)+1) → Fin d → B) ⧸ diagonal (tangent B v) i))

/-- Additive combinations of coefficient times coordinate differences in edge order. -/
inductive CoordinateProduct : ∀ i : ℕ, (⋀[B]^i M) → Funcs[i] → Prop where
| zero (i : ℕ) : CoordinateProduct i 0 0
| term (i : ℕ) (b : B) (j : Fin i → Fin d) :
    CoordinateProduct i (b • exteriorPower.ιMulti B i (v ∘ j))
      (symbol (T) b (fun k => LinearMap.proj (j k)))
| add {i} {ω η : ⋀[B]^i M} {x y : Funcs[i]}
    (hx : CoordinateProduct i ω x) (hy : CoordinateProduct i η y) : CoordinateProduct i (ω+η) (x+y)
| scale {i} (c : ℤ) {ω : ⋀[B]^i M} {x : Funcs[i]} (hx : CoordinateProduct i ω x) :
    CoordinateProduct i (c • ω) (c • x)

variable [Algebra ℚ B] [Module.Finite B M] [Module.Projective B M]

private theorem CoordinateProduct.represents (hv : Submodule.span B (Set.range v) = ⊤)
    {i : ℕ} {ω : ⋀[B]^i M} {x : Funcs[i]}
    (hx : CoordinateProduct v i ω x) : Represents hv i x ω := by
  induction hx with
  | zero =>
    refine ⟨Submodule.zero_mem _, ?_⟩
    exact (congrArg (formEquiv hv i) (map_zero (functionBoundaries (T) i).mkQ)).trans (map_zero (formEquiv hv i))
  | term b j => exact represents_symbol hv b j
  | @add ω η x y _ _ hx hy =>
    obtain ⟨hx, rfl⟩ := hx
    obtain ⟨hy, rfl⟩ := hy
    refine ⟨Submodule.add_mem _ hx hy, ?_⟩
    rw [← map_add, ← map_add]
    rfl
  | @scale c ω x _ hx =>
    obtain ⟨hx, rfl⟩ := hx
    let z : functionCycles (T) i := ⟨x,hx⟩
    refine ⟨(c • z).property, ?_⟩
    exact (congrArg (formEquiv hv i)
      (map_zsmul (functionBoundaries (T) i).mkQ c z)).trans
        (map_zsmul (formEquiv hv i) c ((functionBoundaries (T) i).mkQ z))

private theorem symbol_product (hv : Submodule.span B (Set.range v) = ⊤)
    {i j : ℕ} (a b : B) (k : Fin i → Fin d) (l : Fin j → Fin d) :
    reindex (T) (front i j).toOrderHom (symbol (T) a (fun m => LinearMap.proj (k m))) *
      reindex (T) (back i j).toOrderHom (symbol (T) b (fun m => LinearMap.proj (l m))) =
    symbol (T) (a*b) (fun m => LinearMap.proj (Fin.append k l m)) := by
  obtain ⟨p, hp⟩ := tangent_split hv
  let := projective_quotient p hp (i+j)
  apply value_ext
  intro z
  obtain ⟨y, rfl⟩ := (diagonal (T) (i+j)).mkQ_surjective z
  rw [map_mul, value_reindex, value_reindex, select_mk, select_mk, value_symbol, value_symbol,
    value_symbol, Fin.prod_univ_add, mul_mul_mul_comm]
  congr 2
  · refine Finset.prod_congr rfl fun m _ => ?_
    rw [Fin.append_left]
    rfl
  · refine Finset.prod_congr rfl fun m _ => ?_
    rw [Fin.append_right]
    simp only [diff, LinearMap.proj_apply, Function.comp_apply, Pi.sub_apply]
    congr 2

private theorem form_product {i j : ℕ} (a b : B) (k : Fin i → Fin d) (l : Fin j → Fin d) :
    (a • exteriorPower.ιMulti B i (v ∘ k)).val * (b • exteriorPower.ιMulti B j (v ∘ l)).val =
      ((a*b) • exteriorPower.ιMulti B (i+j) (v ∘ Fin.append k l)).val := by
  rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower, smul_mul_assoc, mul_smul_comm, smul_smul,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]
  have e : Fin.append (v ∘ k) (v ∘ l) = v ∘ Fin.append k l := by
    funext t
    cases t using Fin.addCases <;> simp
  rw [e]

private theorem coord_term_right (hv : Submodule.span B (Set.range v) = ⊤)
    {i j : ℕ} (a : B) (k : Fin i → Fin d)
    {η : ⋀[B]^j M} {y : Funcs[j]} (hy : CoordinateProduct v j η y) :
    CoordinateProduct v (i+j) (exteriorPower.wedgeMul i j
      (a • exteriorPower.ιMulti B i (v ∘ k)) η)
      (reindex (T) (front i j).toOrderHom (symbol (T) a (fun m => LinearMap.proj (k m))) *
        reindex (T) (back i j).toOrderHom y) := by
  induction hy with
  | zero =>
    rw [map_zero, map_zero, mul_zero]
    exact .zero _
  | term b l =>
    have h := form_product v a b k l
    rw [← exteriorPower.wedgeMul_apply_coe] at h
    rw [Subtype.ext h, symbol_product v hv]
    exact .term _ _ _
  | add _ _ h h' =>
    rw [map_add, map_add, mul_add]
    exact .add h h'
  | scale c _ h =>
    rw [map_zsmul, map_zsmul, mul_smul_comm]
    exact .scale c h

private theorem CoordinateProduct.cup (hv : Submodule.span B (Set.range v) = ⊤)
    {i j : ℕ} {ω : ⋀[B]^i M} {η : ⋀[B]^j M}
    {x : Funcs[i]} {y : Funcs[j]} (hx : CoordinateProduct v i ω x)
    (hy : CoordinateProduct v j η y) :
    CoordinateProduct v (i+j) (exteriorPower.wedgeMul i j ω η)
      (reindex (T) (front i j).toOrderHom x * reindex (T) (back i j).toOrderHom y) := by
  induction hx with
  | zero =>
    rw [LinearMap.map_zero₂, map_zero, zero_mul]
    exact .zero _
  | term a k => exact coord_term_right v hv a k hy
  | add _ _ h h' =>
    rw [LinearMap.map_add₂, map_add, add_mul]
    exact .add h h'
  | @scale c w z _ h =>
    have he := map_zsmul ((exteriorPower.wedgeMul i j).flip η) c w
    rw [LinearMap.flip_apply, LinearMap.flip_apply] at he
    rw [he, map_zsmul, smul_mul_assoc]
    exact .scale c h

end

section
open ADII.Hab.PowerDescent KaehlerDifferential
open scoped Simplicial ChangeOfRings
variable {D B V K : Type} [CommRing D] [CommRing B] [CommRing V] [CommRing K]
  [Algebra D B] [Algebra V K] {d : ℕ} (Z : PolynomialNerve V K d)
  (v : Fin d → Ω[B⁄D]) (g : V →+* D) (t : V)
local notation "O" => deRhamComplex D B
local notation "T" => tangent B v
local notation "Funcs[" i "]" => SymmetricAlgebra B
  (Module.Dual B ((Fin ((i)+1) → Fin d → B) ⧸ diagonal (tangent B v) i))

variable (C :
    TangentChart (R := D) (B := B) (PolynomialNerve.modules Z ⋙ ModuleCat.extendScalars g) v)

/-- Evaluate an integral polynomial in the coordinates after base change. -/
@[expose] def onIntegral (i : ℕ) : Z.ring i →+ Funcs[i] :=
  (C.coord i).toLinearMap.toAddMonoidHom.comp
    ((ModuleCat.extendRestrictScalarsAdj g).unit.app (Z.modules.obj ⦋i⦌)).hom.toAddMonoidHom

private theorem onIntegral_subst {i j : ℕ} (a : ⦋i⦌ ⟶ ⦋j⦌) (x : Z.ring i) :
    onIntegral Z v g C j (Z.subst a.toOrderHom x) =
      reindex (T) a.toOrderHom (onIntegral Z v g C i x) :=
  C.naturality a ((1 : D) ⊗ₜ[V,g] x)

private def rings : CosimplicialObject (CommAlgCat.{0} V) where
  obj a := CommAlgCat.of V (Z.ring a.len)
  map f := CommAlgCat.ofHom (Z.subst f.toOrderHom)
  map_id a := by
    apply CommAlgCat.hom_ext
    exact AlgHom.ext fun x => ConcreteCategory.congr_hom (Z.modules.map_id a) x
  map_comp f h := by
    apply CommAlgCat.hom_ext
    exact AlgHom.ext fun x => ConcreteCategory.congr_hom (Z.modules.map_comp f h) x

local notation "W" => Functor.obj Chapter2.algebraCochains (rings Z)
local notation "P[" i "]" => CoordinateProduct v i
local notation "f[" i "]" => onIntegral Z v g C i

/-- Alternating coboundary on the polynomial chart. -/
@[expose] def chartStep (i : ℕ) (x : Z.ring i) : Z.ring (i+1) :=
  ∑ j : Fin (i+2), (-1 : ℤ)^j.val • Z.subst (SimplexCategory.δ j).toOrderHom x

private theorem alt_value {R : Type} [CommRing R] (X : CosimplicialObject (ModuleCat.{0} R)) (i : ℕ)
    (x : X.obj ⦋i⦌) : (AlternatingCofaceMapComplex.objD X i).hom x =
      ∑ j : Fin (i+2), (-1 : ℤ)^j.val • X.δ j x := by
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

private theorem chartStep_eq (i : ℕ) (x : Z.ring i) : chartStep Z i x = (W).d i (i+1) x := by
  let X := Z.modules
  have e := CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i
  refine Eq.trans ?_ (ConcreteCategory.congr_hom e x).symm
  exact (alt_value X i x).symm

/-- A chart representative and its divided differential are sums of products
of consecutive differences, giving the prescribed exterior forms. -/
def FirstOrder (i : ℕ) (ω : (O).X i) (x : Z.ring i) : Prop :=
  P[i] ω (f[i] x) ∧ ∃ y : Z.ring (i+1), t • y = chartStep Z i x ∧
    P[i+1] ((O).d i (i+1) ω) (f[i+1] y)

/-- Division of the coboundary gives the derivative, whose next derivative vanishes. -/
theorem FirstOrder.differential (ht : IsUnit (algebraMap V K t))
    {i : ℕ} {ω : (O).X i} {x : Z.ring i} (h : FirstOrder Z v g t C i ω x)
    {y : Z.ring (i+1)} (hy : t • y = chartStep Z i x) :
    FirstOrder Z v g t C (i+1) ((O).d i (i+1) ω) y := by
  obtain ⟨_, z, hz, he⟩ := h
  have reg (j : ℕ) : IsSMulRegular (Z.ring j) t := by
    have hu : IsUnit (algebraMap V (MvPolynomial (Fin ((j+1)*d)) K) t) := by
      rw [IsScalarTower.algebraMap_apply V K]
      exact ht.map _
    intro a b hab
    apply Subtype.ext
    apply hu.mul_left_cancel
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    exact congrArg Subtype.val hab
  obtain rfl : y = z := reg _ (hy.trans hz.symm)
  refine ⟨he, 0, ?_, ?_⟩
  · rw [smul_zero]
    apply reg (i+2)
    have hy' : t • y = (W).d i (i+1) x := hy.trans (chartStep_eq Z i x)
    beta_reduce
    rw [smul_zero, chartStep_eq]
    exact ((map_smul ((W).d (i+1) (i+2)).hom t (show (W).X (i+1) from y)).symm.trans
      ((congrArg ((W).d (i+1) (i+2)) hy').trans
        (ConcreteCategory.congr_hom ((W).d_comp_d i (i+1) (i+2)) x))).symm
  · have hd : (O).d (i+1) (i+2) ((O).d i (i+1) ω) = 0 :=
      ConcreteCategory.congr_hom ((O).d_comp_d i (i+1) (i+2)) ω
    rw [hd, map_zero]
    exact .zero _

variable [Algebra ℚ B] [Module.Finite B Ω[B⁄D]] [Module.Projective B Ω[B⁄D]]

private theorem coord_wedge
    (hv : Submodule.span B (Set.range v) = ⊤)
    (hm : ∀ (i : ℕ) (x y : Z.ring i), f[i] (x*y) = f[i] x * f[i] y)
    {i j n : ℕ} (h : i+j = n)
    {ω : (O).X i} {η : (O).X j} {x : Z.ring i} {y : Z.ring j}
    (hx : P[i] ω (f[i] x)) (hy : P[j] η (f[j] y)) :
    P[n] (Chapter2.wedgeForms (B := D) B h ω η) (f[n] (Chapter2.frontBack (rings Z) h x y)) := by
  subst n
  have h₁ : front i j = SimplexCategory.subinterval 0 i (by omega : 0+i ≤ i+j) := by ext w; rfl
  have h₂ : back i j = SimplexCategory.subinterval i j le_rfl := by
    ext w
    exact Nat.add_comm i w.val
  erw [Chapter2.frontBack_apply, ← h₁, ← h₂]
  change P[i+j] _ (f[i+j] (Z.subst (front i j).toOrderHom x * Z.subst (back i j).toOrderHom y))
  rw [hm, onIntegral_subst, onIntegral_subst]
  exact CoordinateProduct.cup v hv hx hy

/-- The two graded Leibniz identities preserve the coordinate calculation under products. -/
theorem FirstOrder.wedge
    (hv : Submodule.span B (Set.range v) = ⊤)
    (hm : ∀ (i : ℕ) (x y : Z.ring i), f[i] (x*y) = f[i] x * f[i] y)
    {i j : ℕ} {ω : (O).X i} {η : (O).X j} {ζ : (O).X (i+j)}
    {x : Z.ring i} {y : Z.ring j} (hx : FirstOrder Z v g t C i ω x)
    (hy : FirstOrder Z v g t C j η y) (hz : ζ.val = ω.val * η.val) :
    FirstOrder Z v g t C (i+j) ζ
      (Z.subst (front i j).toOrderHom x * Z.subst (back i j).toOrderHom y) := by
  obtain ⟨hx, x', hx', hx''⟩ := hx
  obtain ⟨hy, y', hy', hy''⟩ := hy
  have hζ : ζ = Chapter2.wedgeForms (B := D) B rfl ω η := Subtype.ext hz
  subst ζ
  have hm' : Z.subst (front i j).toOrderHom x * Z.subst (back i j).toOrderHom y =
      Chapter2.frontBack (rings Z) rfl x y := by
    have h₁ : front i j = SimplexCategory.subinterval 0 i (by omega : 0+i ≤ i+j) := by ext w; rfl
    have h₂ : back i j = SimplexCategory.subinterval i j le_rfl := by
      ext w
      exact Nat.add_comm i w.val
    erw [Chapter2.frontBack_apply, ← h₁, ← h₂]
    rfl
  rw [hm']
  let h₁ : i+1+j = i+j+1 := by omega
  let h₂ : i+(j+1) = i+j+1 := rfl
  let a := Chapter2.frontBack (rings Z) h₁ x' y
  let b := Chapter2.frontBack (rings Z) h₂ x y'
  refine ⟨coord_wedge Z v g C hv hm rfl hx hy, a + (-1 : ℤ)^i • b, ?_, ?_⟩
  · have he : t • x' = (W).d i (i+1) x := hx'.trans (chartStep_eq _ _ _)
    have he' : t • y' = (W).d j (j+1) y := hy'.trans (chartStep_eq _ _ _)
    erw [chartStep_eq, Chapter2.frontBack_leibniz, ← he, ← he', Chapter2.frontBack_smul_left,
      Chapter2.frontBack_smul_right, smul_add]
    exact congrArg (t • a + ·)
      (map_zsmul (LinearMap.lsmul V (Z.ring (i+j+1)) t) ((-1 : ℤ)^i) b)
  · erw [map_add, map_zsmul]
    have h := Chapter2.wedgeForms_leibniz (CommAlgCat.of D B) (i := i) (j := j) rfl ω η
    erw [h]
    exact .add (coord_wedge Z v g C hv hm h₁ hx'' hy)
      (.scale _ (coord_wedge Z v g C hv hm h₂ hx hy''))

/-- The coordinate calculation is additive. -/
theorem FirstOrder.add {i : ℕ} {ω η : (O).X i} {x y : Z.ring i}
    (hx : FirstOrder Z v g t C i ω x) (hy : FirstOrder Z v g t C i η y) :
    FirstOrder Z v g t C i (ω+η) (x+y) := by
  obtain ⟨hx, x', hx', hx''⟩ := hx
  obtain ⟨hy, y', hy', hy''⟩ := hy
  refine ⟨?_, x'+y', ?_, ?_⟩
  · rw [map_add]
    exact .add hx hy
  · rw [smul_add, hx', hy', chartStep_eq, chartStep_eq, chartStep_eq]
    exact (map_add ((W).d i (i+1)).hom (show (W).X i from x) y).symm
  · rw [map_add, map_add]
    exact .add hx'' hy''

local notation "b₀[" a "]" => HSMul.hSMul a
  (exteriorPower.ιMulti B 0 (Fin.elim0 : Fin 0 → Ω[B⁄D]))

private theorem constant_d (a : B) :
    (O).d 0 1 b₀[a] = exteriorPower.ιMulti B 1 (fun _ => KaehlerDifferential.D D B a) := by
  have h := deRhamComplex_d_smul_ιMulti_D (A := D) 0 (fun _ : Fin 1 => a)
  have he : (fun _ : Fin 0 => KaehlerDifferential.D D B a) = Fin.elim0 := Subsingleton.elim _ _
  change (O).d 0 1 (a • exteriorPower.ιMulti B 0 (fun _ => KaehlerDifferential.D D B a)) = _
    at h
  rwa [he] at h

private theorem constant_coord (a : B) : P[0] b₀[a] (algebraMap B _ a) := by
  have h := CoordinateProduct.term (v := v) 0 a Fin.elim0
  have he : v ∘ (Fin.elim0 : Fin 0 → Fin d) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [he, symbol, Finset.univ_eq_empty, Finset.prod_empty, mul_one] using h

/-- Scalars give constant polynomials and have zero differential. -/
theorem FirstOrder.scalar (a : V) (hu : f[0] 1 = 1) :
    FirstOrder Z v g t C 0 b₀[algebraMap D B (g a)] (algebraMap V (Z.ring 0) a) := by
  refine ⟨?_, 0, ?_, ?_⟩
  · have he : f[0] (algebraMap V (Z.ring 0) a) =
        algebraMap B _ (algebraMap D B (g a)) := by
      rw [Algebra.algebraMap_eq_smul_one]
      let η := (ModuleCat.extendRestrictScalarsAdj g).unit.app (Z.modules.obj ⦋0⦌)
      have h : f[0] (a • (1 : Z.ring 0)) = g a • f[0] 1 :=
        (congrArg (C.coord 0) (map_smul η.hom a (show Z.modules.obj ⦋0⦌ from (1 : Z.ring 0)))).trans
          (map_smul (C.coord 0) (g a) _)
      rw [h, hu, Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply]
    rw [he]
    exact constant_coord v _
  · rw [smul_zero, chartStep, Fin.sum_univ_two, AlgHom.commutes, AlgHom.commutes,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, one_smul, add_neg_cancel]
  · rw [map_zero, constant_d, Derivation.map_algebraMap]
    have he : exteriorPower.ιMulti B 1 (fun _ => (0 : Ω[B⁄D])) = 0 :=
      (exteriorPower.ιMulti B 1).map_coord_zero 0 rfl
    rw [he]
    exact .zero _

/-- The variable and its divided first difference determine the calculus on a label. -/
theorem FirstOrder.label (a : B) (j : Fin d) (hj : v j = KaehlerDifferential.D D B a)
    {x : Z.ring 0} (hx : f[0] x = algebraMap B _ a)
    (z : Z.ring 1) (hz : t • z = chartStep Z 0 x)
    (hc : f[1] z = coordinate (T) (0 : Fin 1) (LinearMap.proj j)) :
    FirstOrder Z v g t C 0 b₀[a] x := by
  refine ⟨hx.symm ▸ constant_coord v a, z, hz, ?_⟩
  rw [constant_d, ← hj, hc]
  have h := CoordinateProduct.term (v := v) 1 (1 : B) (fun _ => j)
  simpa only [Function.comp_def, one_smul, symbol, map_one, one_mul, Fin.prod_univ_one] using h

/-- Products of functions are calculated at a single vertex. -/
theorem FirstOrder.mul (hv : Submodule.span B (Set.range v) = ⊤)
    (hm : ∀ (i : ℕ) (x y : Z.ring i), f[i] (x*y) = f[i] x * f[i] y)
    {a b : B} {x y : Z.ring 0} (hx : FirstOrder Z v g t C 0 b₀[a] x)
    (hy : FirstOrder Z v g t C 0 b₀[b] y) :
    FirstOrder Z v g t C 0 b₀[a*b] (x*y) := by
  have h : (b₀[a*b]).val = (b₀[a]).val * (b₀[b]).val := by
    simp only [Submodule.coe_smul_of_tower, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_zero_apply, mul_smul_comm, smul_smul, mul_one]
    rw [mul_comm a b]
  have e (m : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 0) (u : Z.ring 0) :
      Z.subst m.toOrderHom u = u := by
    have hm : m = 𝟙 _ := by ext j; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) (m.toOrderHom j) j)
    rw [hm]
    exact ConcreteCategory.congr_hom (Z.modules.map_id _) u
  have h' := FirstOrder.wedge Z v g t C hv hm (i := 0) (j := 0) (ζ := b₀[a*b]) hx hy h
  rw [e, e] at h'
  exact h'

/-- Extend the calculation on the labels to arbitrary polynomials. -/
theorem FirstOrder.polynomial (hv : Submodule.span B (Set.range v) = ⊤)
    (hm : ∀ (i : ℕ) (x y : Z.ring i), f[i] (x*y) = f[i] x * f[i] y) (hu : f[0] 1 = 1)
    {A σ : Type} [CommRing A] (a : A →+* V) (b : σ → B) (y : σ → Z.ring 0)
    (hy : ∀ j, FirstOrder Z v g t C 0 b₀[b j] (y j)) (p : MvPolynomial σ A) :
    FirstOrder Z v g t C 0 b₀[MvPolynomial.eval₂Hom ((algebraMap D B).comp (g.comp a)) b p]
      (MvPolynomial.eval₂Hom ((algebraMap V (Z.ring 0)).comp a) y p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
    exact FirstOrder.scalar Z v g t C (a c) hu
  | add x y hx hy =>
    rw [map_add, map_add, add_smul]
    exact FirstOrder.add Z v g t C hx hy
  | mul_X x j hx =>
    rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    exact FirstOrder.mul Z v g t C hv hm hx (hy j)

/-- A first-order calculation determines the represented exterior form. -/
theorem FirstOrder.represents (hv : Submodule.span B (Set.range v) = ⊤) {i : ℕ} {ω : (O).X i} {x : Z.ring i}
    (hx : FirstOrder Z v g t C i ω x) :
    Represents hv i (C.coord i ((1 : D) ⊗ₜ[V,g] x)) ω :=
  CoordinateProduct.represents v hv hx.1

end

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
