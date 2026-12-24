module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.LocalFibreNaturality
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.CosimplicialCup
public import StacksFrontier.Homology.Tor.Products
public import StacksFrontier.LinearAlgebra.ExteriorPower.Wedge
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.HodgeTateMultiplicative_Imports

/-!
# Products on the localized Hodge–Tate comparison and the Adams stages

Complete, Theorem I.3.1.4.1 and Proposition I.3.1.5.1, pp. 79–82.

`stage_mul` transports the scalar-extended cup along the two completion units.
`localCup` is obtained by applying cohomology to the product on the derived
fibre. To compare it with the wedge, first compute on lifted cycles, then
identify the symbols of `local_hodgeTate_natural` with `htNat` on labelled
forms. Bilinearity gives `ht_mul` after localization.
-/

public section
noncomputable section

namespace Masullo.ADII.Hab.PrimePower

open CategoryTheory MonoidalCategory HomologicalComplex Masullo.ADII.Affine
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
open CosimplicialCup
open scoped TensorProduct ChangeOfRings Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "DT[" R "," X "," Y "]" =>
  Functor.obj (Functor.obj (DerivedTensorProduct.tensor (canonicalDerivedTensorProduct R)) X) Y

section Products

variable {R : Type} [CommRing R] {X Y X' Y' : DerivedCategory (ModuleCat.{0} R)}

/-- The derived cup square, with both products specified. -/
@[expose] def PreservesCup (f : X ⟶ Y) (μ : DT[R,X,X] ⟶ X) (ν : DT[R,Y,Y] ⟶ Y) : Prop :=
  μ ≫ f = tensorMap f f ≫ ν

/-- Transport a derived product along the specified isomorphism. -/
@[expose] def transportCup (u : X ⟶ X') (hu : IsIso u) (μ : DT[R,X,X] ⟶ X) :
    DT[R,X',X'] ⟶ X' :=
  inv (tensorMap u u) ≫ μ ≫ u

/-- The isomorphism used for transport preserves the product. -/
theorem preservesCup_transport (u : X ⟶ X') (hu : IsIso u) (μ : DT[R,X,X] ⟶ X) :
    PreservesCup u μ (transportCup u hu μ) :=
  (IsIso.hom_inv_id_assoc _ _).symm

private theorem transport_square {f : X ⟶ Y} {g : X' ⟶ Y'}
    {μ : DT[R,X,X] ⟶ X} {ν : DT[R,Y,Y] ⟶ Y}
    {u : X ⟶ X'} {v : Y ⟶ Y'} (hu : IsIso u) (hv : IsIso v)
    (hf : PreservesCup f μ ν) (h : u ≫ g = f ≫ v) :
    PreservesCup g (transportCup u hu μ) (transportCup v hv ν) := by
  have h₁ := preservesCup_transport u hu μ
  have h₂ := preservesCup_transport v hv ν
  unfold PreservesCup at *
  apply (cancel_epi (tensorMap u u)).mp
  rw [← Category.assoc, ← h₁, Category.assoc, h, ← Category.assoc, hf, Category.assoc, h₂,
    tensorMap_comp_assoc, tensorMap_comp_assoc, h]

end Products

section Stages

local notation "G[" p "," n "," s "]" =>
  (TotalDerivedExtensionScalars.functor (CosimplicialCup.scalarExtension (localStagePoint p n s)))

private theorem stage_nerve_mul (p : Nat.Primes) (n s : ℕ) [NeZero n]
    (ν : Enlargement) (A : SmoothZ) :
    PreservesCup (G[p,n,s].map (Q.map ((Original.extended ν).app A)))
      (scalarCup (localStagePoint p n s) (common habiroData A))
      (scalarCup (localStagePoint p n s) (common (enlargedData ν) A)) := by
  rw [Original.extended, Functor.whiskerRight_app, Original.comparison_app]
  exact scalarCup_map (localStagePoint p n s) (Limits.colimMap (Original.stagesArrow ν A))

/-- Paper: Complete Proposition I.3.1.5.1, pp. 81–82, (I.3.1.5.3).
The two comparison maps preserve the derived products for either enlargement.
On the second line both products use the fixed cyclotomic completion units. -/
theorem stage_mul (p : Nat.Primes) (b s n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (hs : 1 ≤ s) (ν : Enlargement) (A : SmoothZ) :
    let f := Q.map ((Original.extended ν).app A)
    let G := G[p,n,s]
    let μ := scalarCup (localStagePoint p n s) (common habiroData A)
    let μ' := scalarCup (localStagePoint p n s) (common (enlargedData ν) A)
    let u := G.map (cyclotomicCompletionUnit.app (derivedTotal habiroData A))
    let v := G.map (cyclotomicCompletionUnit.app (derivedTotal (enlargedData ν) A))
    let h := (stage_derived p b s n hn hs ν A).2.2
    PreservesCup (G.map f) μ μ' ∧
      PreservesCup (G.map (cyclotomicCompletionFunctor.map f))
        (transportCup u h.1 μ) (transportCup v h.2 μ') := by
  intro f G μ μ' u v h
  have hf := stage_nerve_mul p n s ν A
  refine ⟨hf, transport_square h.1 h.2 hf ?_⟩
  exact (G.map_comp _ _).symm.trans
    ((congrArg G.map (cyclotomicCompletionUnit.naturality f).symm).trans (G.map_comp _ _))

end Stages

section CycleClasses

open RingTheory.TorProducts

variable {R : Type} [CommRing R]
local notation "C" => (CochainComplex (ModuleCat R) ℤ : Type 1)
local notation "H[" i "]" => DerivedCategory.homologyFunctor (ModuleCat R) i
local notation "F[" i "]" => DerivedCategory.homologyFunctorFactors (ModuleCat R) i
local notation "T" => canonicalDerivedTensorProduct R

variable {K L P N : CochainComplex (ModuleCat.{0} R) ℤ} {i j : ℤ}

private def cl (K : C) (i : ℤ) (x : K.cycles i) : H[i].obj (Q.obj K) :=
  F[i].inv.app K (K.homologyπ i x)

private theorem cl_map (a : K ⟶ L) (x : K.cycles i) :
    H[i].map (Q.map a) (cl K i x) = cl L i (cyclesMap a i x) := by
  have h := F[i].inv.naturality a
  dsimp only [Functor.comp_map] at h
  exact ConcreteCategory.congr_hom
    (((congrArg (K.homologyπ i ≫ ·) h.symm).trans (homologyπ_naturality_assoc a i _))) x

private theorem cl_eq (a : K ⟶ L) (x : K.cycles i) (y : L.cycles i)
    (h : a.f i (K.iCycles i x) = L.iCycles i y) :
    H[i].map (Q.map a) (cl K i x) = cl L i y := by
  rw [cl_map]
  apply congrArg (cl L i)
  apply (ModuleCat.mono_iff_injective (L.iCycles i)).mp inferInstance
  exact (ConcreteCategory.congr_hom (cyclesMap_i a i) x).trans h

private theorem pure_map (a : K ⟶ P) (b : L ⟶ N) (x : K.X i) (y : L.X j) :
    (a ⊗ₘ b).f (i+j) (pureTensor K L rfl x y) =
      pureTensor P N rfl (a.f i x) (b.f j y) := by
  have e := ι_mapBifunctorMap a b (curriedTensor (ModuleCat.{0} R)) (.up ℤ) i j (i+j) rfl
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (x ⊗ₜ[R] y)

private theorem cycle_source (x : K.cycles i) :
    ∃ (P : C) (_ : P.IsKProjective) (_ : P.KFlat) (a : P ⟶ K) (z : P.cycles i),
      a.f i (P.iCycles i z) = K.iCycles i x := by
  let M := ModuleCat.of R R
  let P := (CochainComplex.singleFunctor (ModuleCat R) i).obj M
  have : Module.Projective R M := inferInstanceAs (Module.Projective R R)
  have : Projective M := ModuleCat.projective_of_categoryTheory_projective _
  have : ∀ n : ℤ, Projective (P.X n) := fun n => by
    by_cases hn : n = i
    · exact Projective.of_iso (singleObjXIsoOfEq (.up ℤ) i M n hn).symm inferInstance
    · exact (isZero_single_obj_X (.up ℤ) i M n hn).projective
  have : ∀ n : ℤ, Module.Flat R (P.X n) := fun n => by
    by_cases hn : n = i
    · exact Module.Flat.of_linearEquiv (singleObjXIsoOfEq (.up ℤ) i M n hn).toLinearEquiv
    · exact Module.Flat.of_linearEquiv (isZero_single_obj_X (.up ℤ) i M n hn).isoZero.toLinearEquiv
  let z : M ⟶ K.cycles i := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  let a : P ⟶ K := mkHomFromSingle (z ≫ K.iCycles i) (fun k _ => by simp)
  let e := singleObjCyclesSelfIso (.up ℤ) i M
  refine ⟨P, CochainComplex.isKProjective_of_projective P i,
    CochainComplex.KFlat.kFlat_of_flat P i, a, e.inv (1 : R), ?_⟩
  have h : e.inv ≫ P.iCycles i ≫ a.f i = z ≫ K.iCycles i := by
    rw [← Category.assoc, singleObjCyclesSelfIso_inv_iCycles, mkHomFromSingle_f,
      Iso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom h (1 : R)).trans (congrArg (K.iCycles i) (one_smul R x))

variable {X Y : DerivedCategory (ModuleCat.{0} R)}

private theorem cl_lift (x : K.cycles i) (f : Q.obj K ⟶ X) (e : Q.obj P ≅ X)
    (a : K ⟶ P) (ha : Q.map a = f ≫ e.inv) :
    H[i].map e.hom (cl P i (cyclesMap a i x)) = H[i].map f (cl K i x) := by
  rw [← cl_map, ← ModuleCat.comp_apply, ← Functor.map_comp, ha, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem cl_pair {x : K.cycles i} {y : L.cycles j}
    (w : (K ⊗ L).cycles (i+j))
    (hw : (K ⊗ L).iCycles (i+j) w = pureTensor K L rfl (K.iCycles i x) (L.iCycles j y))
    (a : K ⟶ P) (b : L ⟶ N)
    (z : P.cycles i ⊗ N.cycles j ⟶ (P ⊗ N).cycles (i+j))
    (hz : z ≫ (P ⊗ N).iCycles (i+j) =
      (P.iCycles i ⊗ₘ N.iCycles j) ≫ ιTensorObj P N i j (i+j) rfl) :
    H[i+j].map (Q.map (a ⊗ₘ b)) (cl (K ⊗ L) (i+j) w) =
      cl (P ⊗ N) (i+j) (z (cyclesMap a i x ⊗ₜ[R] cyclesMap b j y)) := by
  apply cl_eq
  rw [hw, pure_map, ← ModuleCat.comp_apply z, hz, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul,
    ← ModuleCat.comp_apply (cyclesMap a i), ← ModuleCat.comp_apply (cyclesMap b j),
    cyclesMap_i, cyclesMap_i]
  rfl

-- Compare the representatives of Stacks 068H with two maps from projective
-- complexes. We will use only the free rank-one complexes in single degrees.
private theorem tensor_cl [K.IsKProjective] [L.IsKProjective] (hK : K.KFlat) (hL : L.KFlat)
    (f : Q.obj K ⟶ X) (g : Q.obj L ⟶ Y) (x : K.cycles i) (y : L.cycles j)
    (w : (K ⊗ L).cycles (i+j))
    (hw : (K ⊗ L).iCycles (i+j) w = pureTensor K L rfl (K.iCycles i x) (L.iCycles j y)) :
    (cohomologyTensorProduct X Y i j).map
        (H[i].map f (cl K i x) ⊗ₜ[R] H[j].map g (cl L j y)) =
      H[i+j].map (((T).comparison K L hK hL).inv ≫ tensorMap f g) (cl (K ⊗ L) (i+j) w) := by
  obtain ⟨P, N, hP, hN, e, d, z, hz, hm⟩ := cohomologyTensorProduct_map_cocycles X Y i j
  obtain ⟨a, ha⟩ := TorCrossProduct.exists_lift_of_isKProjective K P (f ≫ e.inv)
  obtain ⟨b, hb⟩ := TorCrossProduct.exists_lift_of_isKProjective L N (g ≫ d.inv)
  let t := tensorMap e.inv d.inv ≫ ((T).comparison P N hP hN).hom
  have ht : (((T).comparison K L hK hL).inv ≫ tensorMap f g) ≫ t = Q.map (a ⊗ₘ b) := by
    dsimp only [t]
    rw [Category.assoc, tensorMap_comp_assoc, ← ha, ← hb, tensorMap, Category.assoc,
      (T).comparison_naturality a b hK hP hL hN, Iso.inv_hom_id_assoc]
    rfl
  apply (ModuleCat.mono_iff_injective (H[i+j].map t)).mp inferInstance
  rw [← ModuleCat.comp_apply (H[i+j].map _) (H[i+j].map t), ← Functor.map_comp, ht, cl_pair w hw a b z hz]
  have he := ConcreteCategory.congr_hom hm (cyclesMap a i x ⊗ₜ[R] cyclesMap b j y)
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at he
  rw [← cl_lift x f e a ha, ← cl_lift y g d b hb]
  apply (ModuleCat.mono_iff_injective (F[i+j].hom.app (P ⊗ N))).mp inferInstance
  unfold cl
  rw [← ModuleCat.comp_apply (F[i+j].inv.app _), Iso.inv_hom_id_app]
  dsimp only [t, tensorMap]
  rw [Category.assoc]
  exact he

/-- The multiplication on cohomology induced by a derived multiplication,
using the canonical product of classes of Stacks, Tag 068H. -/
@[expose] def cupH (μ : DT[R,X,X] ⟶ X) (i j : ℤ) :
    H[i].obj X →ₗ[R] H[j].obj X →ₗ[R] H[i+j].obj X :=
  TensorProduct.curry ((cohomologyTensorProduct X X i j).map ≫ H[i+j].map μ).hom

private theorem cupH_cycles (B : SimplexCategory ⥤ CommAlgCat.{0} R)
    (v : Q.obj (A B) ⟶ X) (μ : DT[R,X,X] ⟶ X) (hv : PreservesCup v (cupD B) μ)
    (x : (A B).cycles i) (y : (A B).cycles j) (z : (A B).cycles (i+j))
    (hz : (awMap B).f (i+j) (pureTensor (A B) (A B) rfl
      ((A B).iCycles i x) ((A B).iCycles j y)) = (A B).iCycles (i+j) z) :
    cupH μ i j (H[i].map v (cl (A B) i x)) (H[j].map v (cl (A B) j y)) =
      H[i+j].map v (cl (A B) (i+j) z) := by
  obtain ⟨P, hP, hPf, a, u, hu⟩ := cycle_source x
  obtain ⟨N, hN, hNf, b, w, hw⟩ := cycle_source y
  obtain ⟨m, hm⟩ := exists_tensorCycles P N i j
  let t := m (u ⊗ₜ[R] w)
  have ht : (P ⊗ N).iCycles (i+j) t =
      pureTensor P N rfl (P.iCycles i u) (N.iCycles j w) :=
    ConcreteCategory.congr_hom hm (u ⊗ₜ[R] w)
  have h : H[i+j].map (Q.map ((a ⊗ₘ b) ≫ awMap B)) (cl (P ⊗ N) (i+j) t) =
      cl (A B) (i+j) z := by
    apply cl_eq
    rw [comp_f, ModuleCat.comp_apply, ht, pure_map, hu, hw, hz]
  change H[i+j].map μ ((cohomologyTensorProduct X X i j).map
    (H[i].map v (cl (A B) i x) ⊗ₜ[R] H[j].map v (cl (A B) j y))) = _
  rw [← cl_eq a u x hu, ← cl_eq b w y hw, ← ModuleCat.comp_apply (H[i].map _),
    ← ModuleCat.comp_apply (H[j].map _), ← Functor.map_comp, ← Functor.map_comp,
    tensor_cl hPf hNf _ _ u w t ht, ← ModuleCat.comp_apply, ← Functor.map_comp]
  unfold PreservesCup at hv
  rw [Category.assoc, ← tensorMap_comp, Category.assoc, ← hv,
    ← Category.assoc (tensorMap _ _), cupD_spec B a b hPf hNf,
    Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, ModuleCat.comp_apply, h]

end CycleClasses

section ScalarCycles

open Masullo.ADIV.PrimeComparison.HodgeTateCup

variable {R S : Type} [CommRing R] [CommRing S]
variable (f : R →+* S) (B : SimplexCategory ⥤ CommAlgCat.{0} R)
local notation "E" => extensionOfScalarsCochain f
local notation "Bₛ" => (B ⋙ extendAlgebras f)
local notation "H[" i "]" => DerivedCategory.homologyFunctor (ModuleCat S) (i : ℤ)

private theorem cl_scalar {X : DerivedCategory (ModuleCat.{0} S)}
    (e : Q.obj ((E).obj (A B)) ⟶ X) (i : ℤ) (x : ((E).obj (A B)).cycles i) :
    H[i].map (Q.map (scalarIso f B).inv ≫ e)
        (cl (A Bₛ) i (cyclesMap (scalarIso f B).hom i x)) =
      H[i].map e (cl ((E).obj (A B)) i x) := by
  rw [← cl_map, ← ModuleCat.comp_apply, ← Functor.map_comp, ← Category.assoc,
    ← Q.map_comp, Iso.hom_inv_id, Q.map_id, Category.id_comp]

private theorem scalar_cycle_cochain (i : ℕ) (x : ((E).obj (A B)).cycles i)
    (u : B.obj ⦋i⦌) (hx : ((E).obj (A B)).iCycles i x = (1 : S) ⊗ₜ[R,f] cochain B i u) :
    (A Bₛ).iCycles i (cyclesMap (scalarIso f B).hom i x) =
      cochain Bₛ i ((1 : S) ⊗ₜ[R,f] u) := by
  rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply, hx]
  exact scalarIso_tmul f B i 1 u

private theorem scalar_cycle_cup {X : DerivedCategory (ModuleCat.{0} S)}
    (e : Q.obj ((E).obj (A B)) ⟶ X) (μ : DT[S,X,X] ⟶ X)
    (he : PreservesCup (Q.map (scalarIso f B).inv ≫ e) (cupD Bₛ) μ)
    (i j : ℕ) (x : ((E).obj (A B)).cycles i) (y : ((E).obj (A B)).cycles j)
    (z : ((E).obj (A B)).cycles (↑(i+j : ℕ) : ℤ))
    (u : B.obj ⦋i⦌) (v : B.obj ⦋j⦌)
    (hx : ((E).obj (A B)).iCycles i x = (1 : S) ⊗ₜ[R,f] cochain B i u)
    (hy : ((E).obj (A B)).iCycles j y = (1 : S) ⊗ₜ[R,f] cochain B j v)
    (hz : ((E).obj (A B)).iCycles (↑(i+j : ℕ) : ℤ) z =
      (1 : S) ⊗ₜ[R,f] cochain B (i+j) (aw B (rfl : i+j = i+j) u v)) :
    cupH μ i j (H[i].map e (cl ((E).obj (A B)) i x))
      (H[j].map e (cl ((E).obj (A B)) j y)) =
      H[(i+j : ℕ)].map e (cl ((E).obj (A B)) (↑(i+j : ℕ) : ℤ) z) := by
  rw [← cl_scalar f B e _ x, ← cl_scalar f B e _ y, ← cl_scalar f B e _ z]
  apply cupH_cycles Bₛ _ _ he
  erw [scalar_cycle_cochain f B i x u hx, scalar_cycle_cochain f B j y v hy,
    scalar_cycle_cochain f B (i+j) z _ hz, awMap_scalar_pure f B (rfl : i+j = i+j), one_mul]

end ScalarCycles

local notation "O[" p "," n "]" => localCycl p n
local notation "B[" A "]" => common habiroData A
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "GO[" p "," n "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (localPoint p n)) (ComplexShape.up ℤ))
local notation "K[" p "," n "," A "]" => (Functor.obj GO[p,n] E[A])
local notation "X[" p "," n "," A "]" =>
  localFibre p n (Functor.obj habiroCohomology A)
local notation "H[" p "," n "," A "," i "]" =>
  (Functor.obj (DerivedCategory.homologyFunctor (ModuleCat O[p,n]) (Int.ofNat i)) X[p,n,A] :
    ModuleCat O[p,n])

section Local

variable {p : Nat.Primes} {n : ℕ} [NeZero n]

/-- Paper: Complete Theorem I.3.1.4.1, pp. 79–80. The comparison from the
alternating cochains of the specialized diagram to the derived fibre. -/
@[expose] def localCupIso (hn : 1 < n) (A : SmoothZ) :
    Q.obj (CosimplicialCup.A (B[A] ⋙ extendAlgebras (localPoint p n))) ≅ X[p,n,A] :=
  Q.mapIso (scalarIso (localPoint p n) B[A]).symm ≪≫ (localNerveIso p n hn).app A

/-- Paper: Complete Theorem I.3.1.4.1, p. 79. The derived multiplication on
the fibre, transported from the Alexander–Whitney product of the nerve. -/
@[expose] def localCupD (p : Nat.Primes) (hn : 1 < n) (A : SmoothZ) :
    DT[O[p,n],X[p,n,A],X[p,n,A]] ⟶ X[p,n,A] :=
  transportCup (localCupIso (p := p) hn A).hom inferInstance
    (cupD (B[A] ⋙ extendAlgebras (localPoint p n)))

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. After derived base change the
completion unit carries the scalar extension of the original product to
the product computed on the specialized nerve. -/
theorem localCupD_completion (p : Nat.Primes) (hn : 1 < n) (A : SmoothZ) :
    PreservesCup ((localFibreFunctor p n).map (habiroCohomologyUnit.app A))
      (scalarCup (localPoint p n) B[A]) (localCupD p hn A) := by
  let f := localPoint p n
  let e := localCupIso (p := p) hn A
  have h : toScalar f B[A] ≫ e.hom =
      (localFibreFunctor p n).map (habiroCohomologyUnit.app A) := by
    change (scalarComparison f (CosimplicialCup.A B[A]) ≫ Q.map (scalarIso f B[A]).hom) ≫
      Q.map (scalarIso f B[A]).inv ≫ (localNerveIso p n hn).hom.app A = _
    erw [Category.assoc, ← Category.assoc (Q.map (scalarIso f B[A]).hom), ← Q.map_comp,
      Iso.hom_inv_id, Q.map_id, Category.id_comp]
    exact localNerveIso_comparison p n hn A
  have he := preservesCup_transport e.hom inferInstance (cupD (B[A] ⋙ extendAlgebras f))
  unfold PreservesCup at he ⊢
  erw [← h, ← Category.assoc, scalarCup_toScalar f B[A], Category.assoc, he, tensorMap_comp_assoc]
  rfl

/-- Paper: Complete Theorem I.3.1.4.1, p. 79, (I.3.1.4.3).
The product on the cohomology of the localized derived fibre. -/
@[expose] def localCup (p : Nat.Primes) (hn : 1 < n) (A : SmoothZ) (i j : ℕ) :
    H[p,n,A,i] →ₗ[O[p,n]] H[p,n,A,j] →ₗ[O[p,n]] H[p,n,A,i+j] :=
  cupH (localCupD p hn A) i j

end Local

local notation "L[" p "," n "," i "]" =>
  _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) (-(i : ℤ))
local notation "Ω[" p "," n "," A "," i "]" =>
  (HomologicalComplex.X (deRhamComplexOver O[p,n] A) i : ModuleCat O[p,n])

section Twists

private theorem twist_basis (p : Nat.Primes) (n : ℕ) [NeZero n] (i : ℕ) :
    ∃ e : (L[p,n,i] : Type) ≃ₗ[O[p,n]] O[p,n], e (twistGenerator p n i) = 1 := by
  let O := localCycl p n
  cases i with
  | zero => exact ⟨LinearEquiv.refl O O, rfl⟩
  | succ i =>
    let b := (conormalLine_basis p n).choose.dualBasis
    let e := b.equivFun.trans (LinearEquiv.funUnique Unit O O)
    have h : e (conormalDual p n) = 1 := by
      have he : conormalDual p n = b () :=
        congrFun (Module.Basis.coe_dualBasis (conormalLine_basis p n).choose).symm ()
      rw [he]
      change b.equivFun (b ()) () = 1
      simp
    refine ⟨(PiTensorProduct.congr (fun _ : Fin (i+1) => e)).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin (i+1)) O).toLinearEquiv, ?_⟩
    change PiTensorProduct.constantBaseRingEquiv (Fin (i+1)) O
      (PiTensorProduct.congr (fun _ : Fin (i+1) => e)
        (PiTensorProduct.tprod O (fun _ => conormalDual p n))) = 1
    rw [PiTensorProduct.congr_tprod, PiTensorProduct.constantBaseRingEquiv_tprod]
    simp only [h, Finset.prod_const_one]

variable (p : Nat.Primes) (n : ℕ) [NeZero n] (A : SmoothZ)

/-- The value of the twisted differential forms functor on the smooth algebra. -/
@[expose] def twistedFormsAt (i : ℕ) : ModuleCat.{0} O[p,n] := (twistedForms p n i).obj A

/-- Trivialize the twist by the dual power of the conormal generator. -/
def untwist (i : ℕ) : twistedFormsAt p n A i ≃ₗ[O[p,n]] Ω[p,n,A,i] :=
  (TensorProduct.congr (LinearEquiv.refl O[p,n] Ω[p,n,A,i])
    (twist_basis p n i).choose).trans (TensorProduct.rid _ _)

/-- The inverse trivialization inserts exactly the dual basis power. -/
theorem untwist_symm (i : ℕ) (x : Ω[p,n,A,i]) :
    (untwist p n A i).symm x = x ⊗ₜ[O[p,n]] twistGenerator p n i := by
  apply (untwist p n A i).symm_apply_eq.mpr
  change x = TensorProduct.rid O[p,n] Ω[p,n,A,i]
    (TensorProduct.congr (LinearEquiv.refl O[p,n] Ω[p,n,A,i]) (twist_basis p n i).choose
      (x ⊗ₜ[O[p,n]] twistGenerator p n i))
  rw [TensorProduct.congr_tmul, TensorProduct.rid_tmul, LinearEquiv.refl_apply,
    (twist_basis p n i).choose_spec, one_smul]

/-- Paper: Complete Theorem I.3.1.4.1, p. 79. Wedge in the exterior algebra
and multiply the two dual powers of the conormal basis. -/
@[expose] def wedgeTwist (i j : ℕ) :
    twistedFormsAt p n A i →ₗ[O[p,n]] twistedFormsAt p n A j →ₗ[O[p,n]]
      twistedFormsAt p n A (i+j) :=
  let T := O[p,n] ⊗[ℤ] A.obj
  let m := (exteriorPower.wedgeMul (R := T) (M := KaehlerDifferential O[p,n] T) i j).restrictScalars₁₂
    O[p,n] O[p,n]
  (m.compl₁₂ (untwist p n A i).toLinearMap (untwist p n A j).toLinearMap).compr₂
    (untwist p n A (i+j)).symm.toLinearMap

/-- In the conormal basis the twisted wedge is the ordinary exterior product. -/
theorem wedgeTwist_generator (i j : ℕ) (x : Ω[p,n,A,i]) (y : Ω[p,n,A,j]) :
    wedgeTwist p n A i j (x ⊗ₜ[O[p,n]] twistGenerator p n i)
      (y ⊗ₜ[O[p,n]] twistGenerator p n j) =
    exteriorPower.wedgeMul i j x y ⊗ₜ[O[p,n]] twistGenerator p n (i+j) := by
  erw [← untwist_symm p n A i x, ← untwist_symm p n A j y, ← untwist_symm p n A (i+j)]
  change (untwist p n A (i+j)).symm (exteriorPower.wedgeMul i j
    (untwist p n A i ((untwist p n A i).symm x))
    (untwist p n A j ((untwist p n A j).symm y))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end Twists

open Masullo.ADIV.PrimeComparison.HodgeTateCup

local notation "J[" A "," m "]" => HomologicalComplex.extendXIso (totalComplex habiroData A)
  upN (i := m) (i' := Int.ofNat m) rfl
local notation "τ[" hn "," p "," n "," A "," i "]" =>
  NatTrans.app (Iso.hom (localNerveHomologyIso p n hn (Int.ofNat i))) A

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. On classes lifted from integral
cochains the localized cup is represented by the front and back face product. -/
theorem localCup_cycles (p : Nat.Primes) {n : ℕ} [NeZero n] (hn : 1 < n)
    (A : SmoothZ) (i j : ℕ)
    (x : K[p,n,A].cycles i) (y : K[p,n,A].cycles j)
    (z : K[p,n,A].cycles (Int.ofNat (i+j))) (u : E[A].X i) (v : E[A].X j)
    (hx : K[p,n,A].iCycles i x = (1 : O[p,n]) ⊗ₜ[Habiro,localPoint p n] u)
    (hy : K[p,n,A].iCycles j y = (1 : O[p,n]) ⊗ₜ[Habiro,localPoint p n] v)
    (hz : K[p,n,A].iCycles (Int.ofNat (i+j)) z =
      (1 : O[p,n]) ⊗ₜ[Habiro,localPoint p n] (J[A,i+j]).inv
        (aw B[A] (rfl : i+j = i+j) ((J[A,i]).hom u) ((J[A,j]).hom v))) :
    localCup p hn A i j
      (τ[hn,p,n,A,i] (K[p,n,A].homologyπ i x)) (τ[hn,p,n,A,j] (K[p,n,A].homologyπ j y)) =
      τ[hn,p,n,A,i+j] (K[p,n,A].homologyπ (Int.ofNat (i+j)) z) := by
  have h (m : ℕ) (w : E[A].X m) : cochain B[A] m ((J[A,m]).hom w) = w :=
    (J[A,m]).toLinearEquiv.symm_apply_apply w
  refine scalar_cycle_cup (localPoint p n) B[A] ((localNerveIso p n hn).hom.app A)
    (localCupD p hn A) (preservesCup_transport (localCupIso (p := p) hn A).hom
      inferInstance _) i j x y z ((J[A,i]).hom u) ((J[A,j]).hom v) ?_ ?_ hz
  · rw [h]; exact hx
  · rw [h]; exact hy

/-- Paper: Complete Theorem I.3.1.4.1, p. 79. The degreewise component of the
natural Hodge–Tate comparison (I.3.1.4.3). -/
@[expose] def ht {p : Nat.Primes} {n : ℕ} [NeZero n] (hn : n = p.val)
    (A : SmoothZ) (i : ℕ) : twistedFormsAt p n A i ≃ₗ[O[p,n]] H[p,n,A,i] :=
  ((htNat hn i).app A).toLinearEquiv

section Descent

local notation "t[" n "]" => algebraMap (Polynomial ℤ) Habiro (cycl n)
local notation "Z[" n "," A "," i "]" => decalageCycles t[n] E[A] (Int.ofNat i)
local notation "Rel[" n "," A "," i "]" => bocksteinRel t[n] E[A] (Int.ofNat i)
local notation "W[" p "," n "," A "," i "]" =>
  (Functor.obj (ModuleCat.extendScalars (localPoint p n))
    (ModuleCat.of Habiro (Z[n,A,i] ⧸ Rel[n,A,i])) : ModuleCat O[p,n])

variable {p : Nat.Primes} {n : ℕ} [NeZero n] {A : SmoothZ}

private def liftedClass (p : Nat.Primes) (n : ℕ) [NeZero n] (A : SmoothZ) (i : ℕ)
    (x : Z[n,A,i]) : W[p,n,A,i] :=
  (1 : O[p,n]) ⊗ₜ[Habiro,localPoint p n] (Submodule.Quotient.mk (p := Rel[n,A,i]) x)

private theorem labels_cover (A : SmoothZ) (m : ℕ) (a : Fin (m+1) → A.obj) :
    ∃ (V : generatingSets A.obj) (j : Fin (m+1) → Fin V.val.card),
      (fun k => (V.val.equivFin.symm (j k)).val) = a := by
  classical
  obtain ⟨V⟩ := (generatingSets_filtered A).nonempty
  let U : generatingSets A.obj := ⟨V.val ∪ Finset.univ.image a,
    top_unique (V.property.symm.trans_le (Algebra.adjoin_mono Finset.subset_union_left))⟩
  have h (k : Fin (m+1)) : a k ∈ U.val :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ _))
  exact ⟨U, fun k => U.val.equivFin ⟨a k, h k⟩, funext fun k =>
    congrArg Subtype.val (U.val.equivFin.symm_apply_apply _)⟩

private theorem symbol_unique (hn : n = p.val) (i : ℕ)
    (V : generatingSets A.obj) (j : Fin (i+1) → Fin V.val.card)
    {x y : H[p,n,A,i]} (hx : IsLocalSymbol hn i A V j x) (hy : IsLocalSymbol hn i A V j y) :
    x = y := by
  obtain ⟨u, z, hu, hz, rfl⟩ := hx
  obtain ⟨v, w, hv, hw, rfl⟩ := hy
  have h : u = v := funext fun k =>
    fractional_regular ((stage A V).blocks i) (hn ▸ p.property.one_lt)
      (isCyclOrQInt_cycl n) ((hu k).trans (hv k).symm)
  subst v
  have he := (ModuleCat.mono_iff_injective (K[p,n,A].iCycles i)).mp
    inferInstance (hz.trans hw.symm)
  rw [he]

-- Equality on labelled elementary forms determines any linear map out of the twist.
private theorem twisted_ext (p : Nat.Primes) (n : ℕ) [NeZero n] (A : SmoothZ) (i : ℕ)
    {M : Type} [AddCommGroup M] [Module O[p,n] M]
    (f g : twistedFormsAt p n A i →ₗ[O[p,n]] M)
    (h : ∀ (V : generatingSets A.obj) (j : Fin (i+1) → Fin V.val.card),
      let a := fun k => (V.val.equivFin.symm (j k)).val
      let α := Symbols.form O[p,n] A i (a 0) (fun k => a k.succ)
      f (α ⊗ₜ[O[p,n]] twistGenerator p n i) = g (α ⊗ₜ[O[p,n]] twistGenerator p n i)) :
    f = g := by
  let e := (untwist p n A i).symm
  have he : f.comp e.toLinearMap = g.comp e.toLinearMap := by
    apply Symbols.form_ext (A := A) (m := i)
    intro a x
    obtain ⟨V, j, hj⟩ := labels_cover A i (Fin.cons a x)
    have h' := h V j
    dsimp only at h'
    change f ((untwist p n A i).symm _) = g ((untwist p n A i).symm _)
    rw [untwist_symm]
    have h0 := congrFun hj 0
    have hs := fun k => congrFun hj (Fin.succ k)
    simp only [h0, hs, Fin.cons_zero, Fin.cons_succ] at h'
    exact h'
  exact LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    exact DFunLike.congr_fun he y

-- The two comparison isomorphisms can be chosen simultaneously. In particular,
-- the choice made in htNat and the comparison used in SymbolProducts agree on
-- every lifted cycle, even though their definitions use independent choices.
private theorem lifted_models (hn : n = p.val) (A : SmoothZ) :
    ∃ e : ∀ i : ℕ, W[p,n,A,i] ≃ₗ[O[p,n]] twistedFormsAt p n A i,
      let s := fun (i : ℕ) (x : Z[n,A,i]) => e i (liftedClass p n A i x)
      (∀ (i : ℕ) (x : Z[n,A,i]), ∃ z : K[p,n,A].cycles i,
        K[p,n,A].iCycles i z = (1 : O[p,n]) ⊗ₜ[Habiro,localPoint p n] x.val ∧
        ht hn A i (s i x) =
          τ[hn ▸ p.property.one_lt,p,n,A,i] (K[p,n,A].homologyπ i z)) ∧
      ∀ (i j : ℕ) (x : Z[n,A,i]) (y : Z[n,A,j]), ∃ z : Z[n,A,i+j],
        z.val = (J[A,i+j]).inv (aw B[A] (rfl : i+j = i+j)
          ((J[A,i]).hom x.val) ((J[A,j]).hom y.val)) ∧
        s (i+j) z = wedgeTwist p n A i j (s i x) (s j y) := by
  obtain ⟨D, ω, θ, ρ, -, hρ, -, hmul, hlabels, -⟩ := local_hodgeTate_natural p n hn
  let φ (i : ℕ) : W[p,n,A,i] ≃ₗ[O[p,n]] Ω[p,n,A,i] :=
    (((HomologicalComplex.eval _ _ (i : ℤ)).mapIso (θ A).symm) ≪≫
      (D.obj A).extendXIso upN (i := i) (i' := i) rfl ≪≫
      (HomologicalComplex.eval _ _ i).mapIso (ω A)).toLinearEquiv
  let e (i : ℕ) := (φ i).trans (untwist p n A i).symm
  let τ (i : ℕ) := (localNerveHomologyIso p n (hn ▸ p.property.one_lt) i).app A
  let ψ (i : ℕ) : W[p,n,A,i] ≃ₗ[O[p,n]] H[p,n,A,i] :=
    (ρ A i ≪≫ τ i).toLinearEquiv
  refine ⟨e, ?_, ?_⟩
  · intro i x
    have he : (ht hn A i).toLinearMap = ((e i).symm.trans (ψ i)).toLinearMap := by
      apply twisted_ext
      intro V j a α
      apply symbol_unique hn i V j (htNat_labels hn i A V j)
      obtain ⟨u, w, hu, hw, hθ⟩ := hlabels A V i j
      obtain ⟨z, hz, hclass⟩ := hρ A i w
      refine ⟨u, z, hu, hz.trans (by rw [hw]), ?_⟩
      have hw' : (φ i).symm α = liftedClass p n A i w := hθ
      change ψ i ((φ i).symm (untwist p n A i (α ⊗ₜ[O[p,n]] twistGenerator p n i))) =
        (τ i).hom _
      erw [← untwist_symm p n A i α, LinearEquiv.apply_symm_apply, hw']
      exact congrArg (τ i).hom hclass
    obtain ⟨z, hz, hclass⟩ := hρ A i x
    refine ⟨z, hz, ?_⟩
    exact (DFunLike.congr_fun he _).trans
      ((congrArg (ψ i) ((e i).symm_apply_apply _)).trans (congrArg (τ i).hom hclass))
  · intro i j x y
    obtain ⟨z, hz, hφ⟩ := hmul A i j x y
    refine ⟨z, ?_, ?_⟩
    · have hl : SimplexCategory.mkHom
          (Fin.castLEOrderEmb (Nat.succ_le_succ (Nat.le_add_right i j))).toOrderHom =
          SimplexCategory.subinterval 0 i (by omega : 0+i ≤ i+j) := by
        ext v : 3
        rfl
      have hr : SimplexCategory.mkHom (Fin.natAddOrderEmb i (m := j+1)).toOrderHom =
          SimplexCategory.subinterval i j le_rfl := by
        ext v : 3
        apply Fin.ext
        change i + v.val = v.val + i
        omega
      rw [hz, hl, hr]
      rfl
    · have hw : φ (i+j) (liftedClass p n A (i+j) z) =
          exteriorPower.wedgeMul i j (φ i (liftedClass p n A i x)) (φ j (liftedClass p n A j y)) :=
        Subtype.ext hφ
      dsimp only [e, LinearEquiv.trans_apply]
      erw [hw, untwist_symm p n A (i+j), untwist_symm p n A i, untwist_symm p n A j]
      exact (wedgeTwist_generator p n A i j _ _).symm

-- After the flat localization the lifted classes generate over O. The
-- projection from the integral cycles to the Bockstein quotient is surjective.
private theorem lifted_ext (i : ℕ) (e : W[p,n,A,i] ≃ₗ[O[p,n]] twistedFormsAt p n A i)
    {M : Type} [AddCommGroup M] [Module O[p,n] M]
    (f g : twistedFormsAt p n A i →ₗ[O[p,n]] M)
    (h : ∀ x : Z[n,A,i], f (e (liftedClass p n A i x)) = g (e (liftedClass p n A i x))) :
    f = g := by
  let u : W[p,n,A,i] ⟶ ModuleCat.of O[p,n] M := ConcreteCategory.ofHom (f.comp e.toLinearMap)
  let v : W[p,n,A,i] ⟶ ModuleCat.of O[p,n] M := ConcreteCategory.ofHom (g.comp e.toLinearMap)
  have he : u = v := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Rel[n,A,i] q
    exact h x
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact ConcreteCategory.congr_hom he y

/-- Paper: Complete Theorem I.3.1.4.1, pp. 79–80, (I.3.1.4.3).
The natural Hodge–Tate isomorphism takes the twisted wedge to the cup product
on the localized derived fibre, in every pair of nonnegative degrees. -/
theorem ht_mul (hn : n = p.val) (A : SmoothZ) (i j : ℕ)
    (x : twistedFormsAt p n A i) (y : twistedFormsAt p n A j) :
    ht hn A (i+j) (wedgeTwist p n A i j x y) =
      localCup p (hn ▸ p.property.one_lt) A i j (ht hn A i x) (ht hn A j y) := by
  let f := (wedgeTwist p n A i j).compr₂ (ht hn A (i+j)).toLinearMap
  let g := (localCup p (hn ▸ p.property.one_lt) A i j).compl₁₂
    (ht hn A i).toLinearMap (ht hn A j).toLinearMap
  suffices h : f = g from DFunLike.congr_fun (DFunLike.congr_fun h x) y
  obtain ⟨e, hclass, hmul⟩ := lifted_models hn A
  apply lifted_ext i (e i)
  intro a
  apply lifted_ext j (e j)
  intro b
  let s := fun (m : ℕ) (w : Z[n,A,m]) => e m (liftedClass p n A m w)
  change ht hn A (i+j) (wedgeTwist p n A i j (s i a) (s j b)) =
    localCup p _ A i j (ht hn A i (s i a)) (ht hn A j (s j b))
  obtain ⟨c, hc, he⟩ := hmul i j a b
  obtain ⟨u, hu, ha⟩ := hclass i a
  obtain ⟨v, hv, hb⟩ := hclass j b
  obtain ⟨w, hw, h⟩ := hclass (i+j) c
  rw [← he, h, ha, hb]
  exact (localCup_cycles p (hn ▸ p.property.one_lt) A i j u v w a.val b.val hu hv
    (hw.trans (by rw [hc]))).symm

end Descent

end Masullo.ADII.Hab.PrimePower
