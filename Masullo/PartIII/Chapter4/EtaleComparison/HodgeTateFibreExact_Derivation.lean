module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibreExact_Cups

/-! In the reduced Adams presentation the divided boundary of a vertex
depends in cohomology only on its reduction. The Leibniz identity therefore
gives a derivation on the chart itself. -/

noncomputable section
namespace Masullo.ADIII.HTCups
open CategoryTheory HomologicalComplex SimplexCategory
open Masullo.ADII.Scholze Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.HodgeTateCup
open scoped Simplicial TensorProduct ChangeOfRings KaehlerDifferential

variable {O T S : Type} [CommRing O] [CommRing T] [CommRing S] [Algebra O T]
variable (f : S →+* O) (E : CosimplicialObject (CommAlgCat.{0} S))
  (Y : CosimplicialObject (CommAlgCat.{0} T))
local notation "J" => ModuleCat.restrictScalars (algebraMap O T)
local notation "K" => (Functor.obj (affineCochains T) Y)
local notation "H" k:arg => ModuleCat.carrier (homology K k)
local notation "L" => (htChartAlternatingComplex (O := O) Y)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "hf" => ComplexShape.embeddingUpNat_f

/-- A multiplicative reduction of the diagram with the induced comparison
on cochains. Only multiplicativity before passing to cohomology is required. -/
public structure Reduction where
  cmp : Y ⋙ RelativeAlgebra.underlying T ⋙ J ≅
    E ⋙ RelativeAlgebra.underlying S ⋙ ModuleCat.extendScalars f
  ρ : ∀ n : ℕ, E.obj ⦋n⦌ →+* Y.obj ⦋n⦌
  read : ∀ (n : ℕ) x, cmp.hom.app ⦋n⦌ (ρ n x) = (1 : O) ⊗ₜ[S,f] x

variable {f E Y} (d : Reduction f E Y)

private theorem Reduction.naturality {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : E.obj ⦋m⦌) :
    d.ρ n (E.map θ x) = Y.map θ (d.ρ m x) := by
  apply (ModuleCat.mono_iff_injective (d.cmp.hom.app ⦋n⦌)).mp inferInstance
  rw [d.read]
  have he := ConcreteCategory.congr_hom (d.cmp.hom.naturality θ) (d.ρ m x)
  change d.cmp.hom.app ⦋n⦌ (Y.map θ (d.ρ m x)) =
    (ModuleCat.extendScalars f).map ((E ⋙ RelativeAlgebra.underlying S).map θ)
      (d.cmp.hom.app ⦋m⦌ (d.ρ m x)) at he
  rw [d.read] at he
  refine Eq.trans ?_ he.symm
  exact (ModuleCat.ExtendScalars.map_tmul f ((E ⋙ RelativeAlgebra.underlying S).map θ) 1 x).symm

private theorem Reduction.diff (n : ℕ) (x : E.obj ⦋n⦌) :
    diagonalDifferential Y n (d.ρ n x) = d.ρ (n+1) (diagonalDifferential E n x) := by
  rw [diagonalDifferential_apply, diagonalDifferential_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg ((-1 : ℤ)^i.val • ·) (d.naturality (δ i) x).symm

private theorem Reduction.word (n : ℕ) (a : E.obj ⦋0⦌) (x : Fin n → E.obj ⦋1⦌)
    (s : T) (ha : d.ρ 0 a = algebraMap T (Y.obj ⦋0⦌) s) :
    d.ρ n (E.map (subinterval 0 0 (by omega : 0+0 ≤ n)) a * edges E n x) =
      s • edges Y n (fun k => d.ρ 1 (x k)) := by
  rw [map_mul, d.naturality, ha, Algebra.smul_def]
  erw [AlgHom.commutes]
  rw [edges, edges, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun k _ => d.naturality _ _

section
variable (C : CochainComplex (ModuleCat.{0} S) ℕ)
local notation "A" => (Functor.obj (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℤ)) (HomologicalComplex.extend C emb))

/-- Extend the comparison of reduced terms to the integer-indexed complexes. -/
public def Reduction.comparison (d : Reduction f E Y) (hC : C = (affineCochains S).obj E) : L ≅ A :=
  htChartAlternatingIso f (E ⋙ RelativeAlgebra.underlying S) C Y d.cmp hC

private theorem Reduction.cochain (hC : C = (affineCochains S).obj E)
    (n : ℕ) (x : (C.extend emb).X (n : ℤ)) :
    (Reduction.comparison C d hC).hom.f (n : ℤ) (((K).extendXIso emb (hf n)).inv
      (d.ρ n ((htAlternatingTermIso (E ⋙ RelativeAlgebra.underlying S) C hC n).hom x))) =
    (1 : O) ⊗ₜ[S,f] x := by
  let r := htAlternatingTermIso (E ⋙ RelativeAlgebra.underlying S) C hC n
  apply (ModuleCat.mono_iff_injective ((ModuleCat.extendScalars f).map r.hom)).mp inferInstance
  refine (htChartAlternatingIso_read f (E ⋙ RelativeAlgebra.underlying S) C Y d.cmp hC n
    (d.ρ n (r.hom x))).trans ?_
  exact (d.read n (r.hom x)).trans (ModuleCat.ExtendScalars.map_tmul f r.hom 1 x).symm

private theorem Reduction.class_cycle (hC : C = (affineCochains S).obj E)
    (n : ℕ) (x : (C.extend emb).X (n : ℤ)) (a : H n)
    (ha : (K).homologyι n a = project Y n
      (d.ρ n ((htAlternatingTermIso (E ⋙ RelativeAlgebra.underlying S) C hC n).hom x))) :
    ∃ z : (A).cycles (n : ℤ), (A).iCycles (n : ℤ) z = (1 : O) ⊗ₜ[S,f] x ∧
      (A).homologyπ (n : ℤ) z =
        (classIso (O := O) Y n ≪≫ homologyMapIso (Reduction.comparison C d hC) (n : ℤ)).hom a := by
  obtain ⟨b,hb,hb'⟩ := classIso_cycle (O := O) Y n _ a ha
  let p := Reduction.comparison C d hC
  refine ⟨cyclesMap p.hom (n : ℤ) b, ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (cyclesMap_i p.hom (n : ℤ)) b).trans ?_
    rw [ModuleCat.comp_apply, hb]
    exact d.cochain C hC n x
  · refine (ConcreteCategory.congr_hom (homologyπ_naturality p.hom (n : ℤ)) b).symm.trans ?_
    rw [ModuleCat.comp_apply, hb']
    rfl

/-- Transport the degree-zero Bockstein to the chart. Its representative
formula for the extended complex then holds on the original cosimplicial terms. -/
private theorem Reduction.beta (d : Reduction f E Y) (hC : C = (affineCochains S).obj E)
    (t : S) (β : (A).homology 0 ⟶ (A).homology 1)
    (hβ : ∀ (x : (C.extend emb).X 0) (y : (C.extend emb).X 1), (C.extend emb).d 0 1 x = t • y →
      ∀ (z : (A).cycles 0) (z' : (A).cycles 1), (A).iCycles 0 z = (1 : O) ⊗ₜ[S,f] x →
        (A).iCycles 1 z' = (1 : O) ⊗ₜ[S,f] y → β ((A).homologyπ 0 z) = (A).homologyπ 1 z')
    (hd : ∀ x : (C.extend emb).X 0,
      (htAlternatingTermIso (E ⋙ RelativeAlgebra.underlying S) C hC 1).hom ((C.extend emb).d 0 1 x) =
        diagonalDifferential E 0 ((htAlternatingTermIso (E ⋙ RelativeAlgebra.underlying S) C hC 0).hom x)) :
    ∃ F : (J).obj ((K).homology 0) ⟶ (J).obj ((K).homology 1),
      ∀ (x : E.obj ⦋0⦌) (y : E.obj ⦋1⦌), diagonalDifferential E 0 x = t • y →
        ∀ (a : H 0) (b : H 1), (K).homologyι 0 a = project Y 0 (d.ρ 0 x) →
          (K).homologyι 1 b = project Y 1 (d.ρ 1 y) → F a = b := by
  let r := htAlternatingTermIso (E ⋙ RelativeAlgebra.underlying S) C hC
  let e (n : ℕ) := classIso (O := O) Y n ≪≫ homologyMapIso (Reduction.comparison C d hC) (n : ℤ)
  refine ⟨(e 0).hom ≫ β ≫ (e 1).inv, ?_⟩
  intro x y hxy a b ha hb
  have hr (n : ℕ) (v : E.obj ⦋n⦌) : (r n).hom ((r n).inv v) = v :=
    ConcreteCategory.congr_hom (r n).inv_hom_id v
  have hxy' : (C.extend emb).d 0 1 ((r 0).inv x) = t • (r 1).inv y := by
    apply (ModuleCat.mono_iff_injective (r 1).hom).mp inferInstance
    rw [map_smul, hr]
    refine (hd _).trans ?_
    erw [hr]
    exact hxy
  obtain ⟨z,hz,hz'⟩ := d.class_cycle C hC 0 ((r 0).inv x) a (by erw [hr]; exact ha)
  obtain ⟨u,hu,hu'⟩ := d.class_cycle C hC 1 ((r 1).inv y) b (by erw [hr]; exact hb)
  have h := hβ _ _ hxy' z u hz hu
  change (e 1).inv (β ((e 0).hom a)) = b
  change (A).homologyπ 0 z = (e 0).hom a at hz'
  change (A).homologyπ 1 u = (e 1).hom b at hu'
  rw [← hz', h, hu']
  exact ConcreteCategory.congr_hom (e 1).hom_inv_id b
end

private theorem leibniz_of_span {R N : Type} [AddCommGroup N] [Module O N] [Module T N]
    [IsScalarTower O T N] (coord : R → T) (hs : Submodule.span O (Set.range coord) = ⊤)
    (D : T →ₗ[O] N)
    (h : ∀ i j, D (coord i * coord j) = coord i • D (coord j) + coord j • D (coord i)) :
    ∀ a b, D (a * b) = a • D b + b • D a := by
  have step {x : T} {s : Set T} (hx : x ∈ Submodule.span O s) (y : T)
      (hy : ∀ z ∈ s, D (z * y) = z • D y + y • D z) :
      D (x * y) = x • D y + y • D x := by
    induction hx using Submodule.span_induction with
    | mem z hz => exact hy z hz
    | zero => rw [zero_mul, map_zero, zero_smul, smul_zero, add_zero]
    | add u v _ _ hu hv =>
      rw [add_mul, map_add, hu, hv, add_smul, map_add, smul_add, add_add_add_comm]
    | smul c z _ hz =>
      rw [smul_mul_assoc, map_smul, hz, smul_add, smul_assoc, map_smul, smul_comm c y]
  have hall (x : T) : x ∈ Submodule.span O (Set.range coord) := hs.symm ▸ Submodule.mem_top
  intro a b
  apply step (hall a)
  rintro _ ⟨i,rfl⟩
  rw [mul_comm, add_comm]
  apply step (hall b)
  rintro _ ⟨j,rfl⟩
  exact h j i

private theorem product_diff (x x' : E.obj ⦋0⦌) (y y' : E.obj ⦋1⦌) (t : S)
    (h : diagonalDifferential E 0 x = t • y) (h' : diagonalDifferential E 0 x' = t • y') :
    diagonalDifferential E 0 (x * x') =
      t • (E.map (δ 0) x * y' + E.map (δ 1) x' * y) := by
  have he (a : E.obj ⦋0⦌) : diagonalDifferential E 0 a = E.map (δ 0) a - E.map (δ 1) a := by
    simp [diagonalDifferential_apply, Fin.sum_univ_two, sub_eq_add_neg]
  rw [he, smul_add, ← mul_smul_comm, ← mul_smul_comm, ← h, ← h', he, he]
  change (E.map _).hom (x * x') - (E.map _).hom (x * x') = _
  rw [map_mul, map_mul]
  ring

private theorem Reduction.edge_class (t : S) (ht : IsSMulRegular (E.obj ⦋2⦌) t)
    (x : E.obj ⦋0⦌) (y : E.obj ⦋1⦌) (h : diagonalDifferential E 0 x = t • y) :
    ∃ a : H 1, (K).homologyι 1 a = project Y 1 (d.ρ 1 y) := by
  apply (homology_iff Y 1 _).mpr
  have hy : diagonalDifferential E 1 y = 0 := by
    apply ht
    dsimp only
    rw [← diagonalDifferential_smul, ← h, diagonalDifferential_square, smul_zero]
  rw [d.diff, hy, map_zero]

/-- Paper: Complete III.4.4.1.1, p. 338. The divided differences of the
vertex lifts give a single linear map on Kähler differentials, since their
classes come from an additive Bockstein and satisfy the product rule. -/
private theorem Reduction.differentials {R : Type} (d : Reduction f E Y)
    (t : S) (ht : IsSMulRegular (E.obj ⦋2⦌) t)
    (F : (J).obj ((K).homology 0) ⟶ (J).obj ((K).homology 1))
    (hF : ∀ (x : E.obj ⦋0⦌) (y : E.obj ⦋1⦌), diagonalDifferential E 0 x = t • y →
        ∀ (a : H 0) (b : H 1), (K).homologyι 0 a = project Y 0 (d.ρ 0 x) →
          (K).homologyι 1 b = project Y 1 (d.ρ 1 y) → F a = b)
    (coord : R → T) (hs : Submodule.span O (Set.range coord) = ⊤)
    (v : R → E.obj ⦋0⦌) (b : R → E.obj ⦋1⦌)
    (hb : ∀ r, diagonalDifferential E 0 (v r) = t • b r)
    (hv : ∀ r, d.ρ 0 (v r) = algebraMap T (Y.obj ⦋0⦌) (coord r)) :
    ∃ D : Ω[T⁄O] →ₗ[T] H 1, ∀ r, (K).homologyι 1 (D (KaehlerDifferential.D O T (coord r))) =
      project Y 1 (d.ρ 1 (b r)) := by
  obtain ⟨a,ha⟩ := unit_exists Y
  let := Module.restrictScalars O T (H 0)
  let := Module.restrictScalars O T (H 1)
  let := IsScalarTower.restrictScalars O T (H 0)
  let := IsScalarTower.restrictScalars O T (H 1)
  let F₀ : (H 0) →ₗ[O] H 1 := F.hom
  let D : T →ₗ[O] H 1 := F₀.comp ((LinearMap.id : T →ₗ[O] T).smulRight a)
  have hD (x : E.obj ⦋0⦌) (y : E.obj ⦋1⦌) (s : T) (h : diagonalDifferential E 0 x = t • y)
      (hx : d.ρ 0 x = algebraMap T (Y.obj ⦋0⦌) s) :
      (K).homologyι 1 (D s) = project Y 1 (d.ρ 1 y) := by
    obtain ⟨c,hc⟩ := d.edge_class t ht x y h
    have hs' : (K).homologyι 0 (s • a) = project Y 0 (d.ρ 0 x) := by
      rw [map_smul, ha, ← map_smul, hx, Algebra.smul_def, mul_one]
    have hd : D s = c := hF x y h (s • a) c hs' hc
    rw [hd, hc]
  have hd (i : R) := hD _ _ _ (hb i) (hv i)
  have hleib : ∀ s t, D (s*t) = s • D t + t • D s := by
    apply leibniz_of_span coord hs
    intro i j
    apply (ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance
    have hmul : d.ρ 0 (v i * v j) = algebraMap T (Y.obj ⦋0⦌) (coord i * coord j) := by
      rw [map_mul, map_mul, hv, hv]
    rw [map_add, map_smul, map_smul, hd, hd,
      hD _ _ _ (product_diff _ _ _ _ t (hb i) (hb j)) hmul, map_add (d.ρ 1),
      map_mul, map_mul, d.naturality, d.naturality, hv, hv]
    erw [AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, ← Algebra.smul_def,
      map_add, map_smul, map_smul]
  refine ⟨(Derivation.mk' D hleib).liftKaehlerDifferential, fun i => ?_⟩
  rw [Derivation.liftKaehlerDifferential_comp_D]
  exact hd i

section
variable (C : CochainComplex (ModuleCat.{0} S) ℕ)
local notation "A" => (Functor.obj (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℤ)) (HomologicalComplex.extend C emb))
variable (X : CosimplicialObject (CommAlgCat.{0} O))
  (η : X ⋙ htAlgebraBaseChange O T ⟶ Y)
local notation "N" => (Functor.obj (RelativeAlgebra.cochains O) X)
local notation "B₀" => (Functor.obj
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (algebraMap O T)) (ComplexShape.up ℤ))
    (HomologicalComplex.extend N emb))
local notation "q" => htChartAlternatingMap X η
local notation "res" k:arg => (ShortComplex.mapHomologyIso (HomologicalComplex.sc B₀ (k : ℤ)) J)
local notation "inc" => (NatTrans.app (RelativeTotal.inclusion O) (Functor.obj (RelativeAlgebra.modules O) X))

local notation "r" h:arg k:arg => htAlternatingTermIso (E ⋙ RelativeAlgebra.underlying S) C h k

/-- Paper: Complete III.4.4.1.1, p. 338. The Bockstein on degree zero and
the primitive comparison on a frame determine the classes of all words of
divided boundaries. The coefficient is an arbitrary lift at vertex zero. -/
public theorem Reduction.cup_classes {R : Type} {l : ℕ}
    (d : Reduction f E Y) (hC : C = (affineCochains S).obj E)
    (t : S) (β : (A).homology 0 ⟶ (A).homology 1)
    (hβ : ∀ (x : (C.extend emb).X 0) (y : (C.extend emb).X 1), (C.extend emb).d 0 1 x = t • y →
      ∀ (z : (A).cycles 0) (z' : (A).cycles 1), (A).iCycles 0 z = (1 : O) ⊗ₜ[S,f] x →
        (A).iCycles 1 z' = (1 : O) ⊗ₜ[S,f] y → β ((A).homologyπ 0 z) = (A).homologyπ 1 z')
    (hd : ∀ x : (C.extend emb).X 0,
      (htAlternatingTermIso (E ⋙ RelativeAlgebra.underlying S) C hC 1).hom ((C.extend emb).d 0 1 x) =
        diagonalDifferential E 0 ((htAlternatingTermIso (E ⋙ RelativeAlgebra.underlying S) C hC 0).hom x))
    (ht : IsSMulRegular ((C.extend emb).X 2) t)
    (coord : R → T) (hs : Submodule.span O (Set.range coord) = ⊤)
    (v : R → (C.extend emb).X 0) (b : R → (C.extend emb).X 1)
    (hb : ∀ i, (C.extend emb).d 0 1 (v i) = t • b i)
    (hv : ∀ i, d.ρ 0 ((r hC 0).hom (v i)) = algebraMap T (Y.obj ⦋0⦌) (coord i))
    (hq : QuasiIso q)
    (basis : Module.Basis (Fin l) T Ω[T⁄O]) (h2 : ∀ x : (⋀[T]^2 Ω[T⁄O]), x + x = 0 → x = 0)
    (frame : Fin l → R) (hframe : ∀ i, basis i = KaehlerDifferential.D O T (coord (frame i)))
    (u : Fin l → X.obj ⦋1⦌)
    (hu : ∀ i, d.ρ 1 ((r hC 1).hom (b (frame i))) =
      (η.app ⦋1⦌).hom ((1 : T) ⊗ₜ[O] u i))
    (e : ∀ n : ℕ, (⋀[T]^n Ω[T⁄O]) ≃ₗ[T] (B₀).homology (n : ℤ))
    (he : ∀ (n : ℕ) (I : Fin n ↪o Fin l), ∃ (x : (N).X n) (a : (B₀).cycles (n : ℤ)),
        (inc).f n x = edges X n (u ∘ I) ∧
        (B₀).iCycles (n : ℤ) a = (1 : T) ⊗ₜ[O,algebraMap O T]
          ((N).extendXIso emb (hf n)).inv x ∧
        e n (exteriorPower.ιMulti T n (basis ∘ I)) = (B₀).homologyπ (n : ℤ) a)
    (n : ℕ) (s : T) (a : (C.extend emb).X 0)
    (ha : d.ρ 0 ((r hC 0).hom a) = algebraMap T (Y.obj ⦋0⦌) s)
    (xs : Fin n → R) (x : (C.extend emb).X (n : ℤ))
    (hx : (r hC n).hom x = E.map (subinterval 0 0 (by omega : 0+0 ≤ n)) ((r hC 0).hom a) *
      edges E n (fun k => (r hC 1).hom (b (xs k)))) :
    ∃ z : (A).cycles (n : ℤ), (A).iCycles (n : ℤ) z = (1 : O) ⊗ₜ[S,f] x ∧
      homologyMap (Reduction.comparison C d hC).inv (n : ℤ) ((A).homologyπ (n : ℤ) z) =
        homologyMap q (n : ℤ) ((res n).inv (e n (s • exteriorPower.ιMulti T n
          (fun k => KaehlerDifferential.D O T (coord (xs k)))))) := by
  obtain ⟨F,hF⟩ := Reduction.beta C d hC t β hβ hd
  have ht' : IsSMulRegular (E.obj ⦋2⦌) t := by
    intro x y h
    apply (ModuleCat.mono_iff_injective (r hC 2).inv).mp inferInstance
    apply ht
    dsimp only
    erw [← map_smul, ← map_smul]
    exact congrArg (r hC 2).inv h
  have hb' (i : R) : diagonalDifferential E 0 ((r hC 0).hom (v i)) =
      t • (r hC 1).hom (b i) := by
    refine (hd (v i)).symm.trans ?_
    rw [hb, map_smul]
  obtain ⟨D,hD⟩ := d.differentials t ht' F hF coord hs
    (fun i => (r hC 0).hom (v i)) (fun i => (r hC 1).hom (b i)) hb' hv
  have hD' (i : Fin l) : (K).homologyι 1 (D (basis i)) =
      project Y 1 ((η.app ⦋1⦌).hom ((1 : T) ⊗ₜ[O] u i)) := by
    rw [hframe, hD, hu]
  obtain ⟨z,hz,hz'⟩ := chart_products Y X η hq basis h2 u e he D hD' n s
    (fun k => KaehlerDifferential.D O T (coord (xs k)))
    (fun k => d.ρ 1 ((r hC 1).hom (b (xs k)))) (fun k => hD (xs k))
  apply forward_cycle
  refine ⟨z, ?_, hz'⟩
  have he' := (congrArg (d.ρ n) hx).trans
    (d.word n _ (fun k => (r hC 1).hom (b (xs k))) s ha)
  rw [hz, ← he']
  exact d.cochain C hC n x

end
end Masullo.ADIII.HTCups
