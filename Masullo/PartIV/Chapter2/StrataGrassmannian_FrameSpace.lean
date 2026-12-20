module

public import Masullo.PartIV.Chapter2.StrataGrassmannian_Frames
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Topology.KrullDimension
import Masullo.PartIV.Chapter2.StrataGrassmannian_FrameSpace_Imports

/-! Complete IV.2.4.1, pp. 418–419. Descent, determinant charts and the dimension of the frame space. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.SmithAux.FrameSpace

open CategoryTheory AlgebraicGeometry Module MvPolynomial
open scoped TensorProduct

universe u

attribute [local instance] strataLaurentScalarTower

local notation "Lat" R:max r:max => Submodule (PowerSeries R) (Fin r → LaurentSeries R)
local notation "Ix" m:max r:max => Fin m × Fin r

section ModuleDescent

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

private theorem loc_eq (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (N : s → Type u) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M →ₗ[R] N i) [∀ i, IsLocalizedModule (.powers i.val) (f i)]
    {x y : M} (h : ∀ i, f i x = f i y) : x = y := by
  have he : x - y ∈ (⊥ : Submodule R M) := by
    apply Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hs
    intro i
    obtain ⟨⟨_,n,rfl⟩,hn⟩ := IsLocalizedModule.exists_of_eq (S := .powers i.val) (h i)
    refine ⟨n,(Submodule.mem_bot R).mpr ?_⟩
    rw [smul_sub,sub_eq_zero]
    exact hn
  exact sub_eq_zero.mp ((Submodule.mem_bot R).mp he)

-- Clear a denominator for the section over one chart, then a common power
-- for the overlap identities. The scaled family lies in the diagonal image.
private theorem loc_glue (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (N : s → Type u) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M →ₗ[R] N i) [∀ i, IsLocalizedModule (.powers i.val) (f i)]
    (x : ∀ i, N i)
    (h : ∀ (i j : s) (y : M) (r : R), f i y = r • x i →
      ∃ n : ℕ, i.val^n • f j y = i.val^n • (r • x j)) :
    ∃ y, ∀ i, f i y = x i := by
  have he : x ∈ LinearMap.range (LinearMap.pi f) := by
    apply Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hs
    intro i
    obtain ⟨⟨y,_,n,rfl⟩,hy⟩ := IsLocalizedModule.surj (.powers i.val) (f i) (x i)
    choose m hm using fun j => h i j y (i.val^n) hy.symm
    obtain ⟨l,hl⟩ := Finite.exists_le m
    refine ⟨l+n,i.val^l • y,?_⟩
    rw [map_smul,pow_add,mul_smul]
    funext j
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (hl j)
    change i.val^l • f j y = i.val^l • (i.val^n • x j)
    rw [hd,add_comm,pow_add,mul_smul,mul_smul,hm]
  obtain ⟨y,hy⟩ := he
  exact ⟨y,congrFun hy⟩

-- A candidate basis can be tested on the same cover as the columns.
private theorem reflect_bijective {ι : Type} [Fintype ι]
    (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (N : s → Type u) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M →ₗ[R] N i) [∀ i, IsLocalizedModule (.powers i.val) (f i)]
    (g : (ι → R) →ₗ[R] M)
    (l : ∀ i : s, (ι → Localization.Away i.val) →ₗ[R] N i)
    (hl : ∀ i, Function.Bijective (l i))
    (he : ∀ i x, l i (fun t => algebraMap R _ (x t)) = f i (g x)) : Function.Bijective g := by
  let a (i : s) := LinearMap.pi fun t : ι =>
    (Algebra.linearMap R (Localization.Away i.val)).comp (LinearMap.proj t)
  have ha (i : s) : IsLocalizedModule (.powers i.val) (a i) :=
    (isLocalizedModule_iff_isBaseChange _ (Localization.Away i.val) _).mpr
      (IsBaseChange.pi (M := fun _ : ι => R) (M' := fun _ => Localization.Away i.val)
        (fun _ => Algebra.linearMap R _) (fun _ => IsBaseChange.linearMap R _))
  refine bijective_of_isLocalized_span _ hs (fun i => ι → Localization.Away i.val) a N f g ?_
  intro i
  have e : IsLocalizedModule.map (.powers i.val) (a i) (f i) g = l i := by
    apply IsLocalizedModule.linearMap_ext (.powers i.val) (a i) (f i)
    ext x
    rw [LinearMap.comp_apply,IsLocalizedModule.map_apply]
    exact (he i x).symm
  rw [e]
  exact hl i

private theorem preserve_bijective {ι : Type} [Fintype ι]
    {S : Type u} [CommRing S] [Algebra R S] {N : Type u}
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (f : M →ₗ[R] N) (hf : IsBaseChange S f)
    (g : (ι → R) →ₗ[R] M) (hg : Function.Bijective g)
    (l : (ι → S) →ₗ[S] N)
    (he : ∀ x, l (fun t => algebraMap R S (x t)) = f (g x)) : Function.Bijective l := by
  let a := LinearMap.pi fun t : ι => (Algebra.linearMap R S).comp (LinearMap.proj t)
  have ha : IsBaseChange S a := IsBaseChange.pi (M := fun _ : ι => R) (M' := fun _ => S)
    (fun _ => Algebra.linearMap R S) (fun _ => IsBaseChange.linearMap R S)
  let e := (ha.equiv.symm.trans ((LinearEquiv.ofBijective g hg).baseChange R S _ _)).trans hf.equiv
  have h : l = e.toLinearMap := by
    apply ha.algHom_ext
    intro x
    rw [show l (a x) = f (g x) from he x]
    change f (g x) = e (a x)
    dsimp only [e,LinearEquiv.trans_apply]
    rw [ha.equiv_symm_apply,LinearEquiv.baseChange_tmul,hf.equiv_tmul,one_smul]
    rfl
  rw [h]
  exact e.bijective

end ModuleDescent
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {r m : ℕ}
  {P : ∀ R : Type u, [CommRing R] → Lat R r → Prop}

/-- Scalar extension of the truncated columns in a family. -/
private structure Extension (m : ℕ) (P : ∀ R : Type u, [CommRing R] → Lat R r → Prop) : Prop where
  tensor (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (U : Lat R r) (V : Lat S r)
    (h : V = extendLattice (algebraMap R S) U) (hu : P R U) (hv : P S V) :
    ∃ e : (S ⊗[R] columns m U) ≃ₗ[S] columns m V,
      ∀ x, e (1 ⊗ₜ[R] x) = mapColumns m (algebraMap R S) h x

variable {U : Lat R r} {V : Lat S r} {W : Lat T r}

private theorem map_smul (m : ℕ) (f : R →+* S) (h : V = extendLattice f U)
    (a : R) (x : columns m U) :
    mapColumns m f h (a • x) = f a • mapColumns m f h x := by
  rw [← IsScalarTower.algebraMap_smul (PowerSeries R) a x, (mapColumns m f h).map_smulₛₗ,
    PowerSeries.algebraMap_eq, PowerSeries.map_C, PowerSeries.C_eq_algebraMap,
    IsScalarTower.algebraMap_smul (PowerSeries S) _ (mapColumns m f h x)]

private def linear (m : ℕ) [Algebra R S] (h : V = extendLattice (algebraMap R S) U) :
    let _ := Module.compHom (columns m V) (algebraMap R S)
    columns m U →ₗ[R] columns m V :=
  let _ := Module.compHom (columns m V) (algebraMap R S)
  { toFun := mapColumns m (algebraMap R S) h
    map_add' := (mapColumns m _ h).map_add
    map_smul' := map_smul m _ h }

private theorem localized (E : Extension m P) [Algebra R S] (x : R)
    [IsLocalization.Away x S] (h : V = extendLattice (algebraMap R S) U)
    (hu : P R U) (hv : P S V) :
    let _ := Module.compHom (columns m V) (algebraMap R S)
    IsLocalizedModule (.powers x) (linear m h) := by
  let _ := Module.compHom (columns m V) (algebraMap R S)
  have := IsScalarTower.of_compHom R S (columns m V)
  obtain ⟨e,he⟩ := E.tensor R S U V h hu hv
  exact (isLocalizedModule_iff_isBaseChange _ S _).mpr (.of_equiv e he)

private def combination (m : ℕ) (q : Fin r → columns m U) :=
  Fintype.linearCombination R (fun i : Ix m r =>
    (PowerSeries.X ^ i.1.val : PowerSeries R) • q i.2)

private theorem combination_map (m : ℕ) (f : R →+* S) (h : V = extendLattice f U)
    (q : Fin r → columns m U) (v : Ix m r → R) :
    combination m (fun j => mapColumns m f h (q j)) (fun i => f (v i)) =
      mapColumns m f h (combination m q v) := by
  rw [combination,combination,Fintype.linearCombination_apply,Fintype.linearCombination_apply,
    map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,(mapColumns m f h).map_smulₛₗ,map_pow,PowerSeries.map_X]

private theorem push_valid (E : Extension m P) (f : R →+* S)
    (h : V = extendLattice f U) (hu : P R U) (hv : P S V) (x : frameTuples m U) :
    Function.Bijective (combination m (fun j => mapColumns m f h (x.val j))) := by
  let : Algebra R S := f.toAlgebra
  let _ := Module.compHom (columns m V) (algebraMap R S)
  have := IsScalarTower.of_compHom R S (columns m V)
  obtain ⟨e,he⟩ := E.tensor R S U V h hu hv
  exact preserve_bijective (linear m (S := S) h) (IsBaseChange.of_equiv e he)
    (combination m x.val) x.property _ (combination_map m f h x.val)

private theorem col_congr {f g : R →+* S} (e : f = g) (h : V = extendLattice f U)
    (k : V = extendLattice g U) (q : columns m U) :
    mapColumns m f h q = mapColumns m g k q := by subst g; rfl

private theorem local_compare {B : Type u} [CommRing B] {J : Lat B r}
    (a : R →+* S) (b : R →+* T) (f : S →+* B) (g : T →+* B)
    (e : f.comp a = g.comp b)
    (ha : V = extendLattice a U) (hb : W = extendLattice b U)
    (hf : J = extendLattice f V) (hg : J = extendLattice g W)
    (hj : J = extendLattice (f.comp a) U)
    (x : columns m V) (y : columns m W) (h : mapColumns m f hf x = mapColumns m g hg y)
    (z : columns m U) (t : R) (hz : mapColumns m a ha z = a t • x) :
    mapColumns m g hg (mapColumns m b hb z) = mapColumns m g hg (b t • y) := by
  have h' : J = extendLattice (g.comp b) U := e ▸ hj
  rw [mapColumns_comp m b g hb hg h',col_congr e.symm h' hj,
    ← mapColumns_comp m a f ha hf hj,hz,map_smul,map_smul,h]
  exact congrArg (· • mapColumns m g hg y) (DFunLike.congr_fun e t)

-- Compare the two restrictions after inverting t on the second chart.
private theorem local_power (E : Extension m P) (a : R →+* S) [Algebra R T] (t : R)
    (ha : V = extendLattice a U) (hb : W = extendLattice (algebraMap R T) U)
    (hw : P T W) (x : columns m V) (y : columns m W)
    (ht : ∀ (B : Type u) [CommRing B] (g : R →+* B), IsUnit (g t) →
      ∃ f : S →+* B, f.comp a = g)
    (h : ∀ (B : Type u) [CommRing B] (f : S →+* B) (g : T →+* B),
      f.comp a = g.comp (algebraMap R T) → ∃ J : Lat B r, P B J ∧
        J = extendLattice (f.comp a) U ∧ ∃ (hf : J = extendLattice f V)
          (hg : J = extendLattice g W), mapColumns m f hf x = mapColumns m g hg y)
    (z : columns m U) (c : R) (hz : mapColumns m a ha z = a c • x) :
    ∃ n : ℕ, (algebraMap R T (t^n)) • mapColumns m (algebraMap R T) hb z =
      (algebraMap R T (t^n)) • (algebraMap R T c • y) := by
  let b := algebraMap R T
  let g := algebraMap T (Localization.Away (b t))
  have hu : IsUnit ((g.comp b) t) := IsLocalization.Away.algebraMap_isUnit (b t)
  obtain ⟨f,e⟩ := ht _ _ hu
  obtain ⟨J,hj,hJU,hf,hg,hxy⟩ := h _ f g e
  let _ := Module.compHom (columns m J) g
  have := localized E (b t) hg hw hj
  have he : linear m hg (mapColumns m b hb z) = linear m hg (b c • y) :=
    local_compare a b f g e ha hb hf hg hJU x y hxy z c hz
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalizedModule.eq_iff_exists (.powers (b t)) (linear m hg)).mp he
  exact ⟨n,by rw [map_pow]; exact hn⟩

private theorem tuples_eq (E : Extension m P) (hu : P R U)
    (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (V : ∀ i : s, Lat (Localization.Away i.val) r) (hv : ∀ i, P _ (V i))
    (h : ∀ i, V i = extendLattice (algebraMap R _) U) (x y : frameTuples m U)
    (he : ∀ i j, mapColumns m _ (h i) (x.val j) = mapColumns m _ (h i) (y.val j)) : x = y := by
  let _ (i : s) := Module.compHom (columns m (V i)) (algebraMap R (Localization.Away i.val))
  have hi (i : s) := localized E i.val (h i) hu (hv i)
  apply Subtype.ext
  funext j
  exact loc_eq s hs (fun i => columns m (V i)) (fun i => linear m (h i)) (fun i => he i j)

private theorem tuples_glue (E : Extension m P) (hu : P R U)
    (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (V : ∀ i : s, Lat (Localization.Away i.val) r) (hv : ∀ i, P _ (V i))
    (h : ∀ i, V i = extendLattice (algebraMap R _) U) (x : ∀ i, frameTuples m (V i))
    (he : ∀ (i j : s) (B : Type u) [CommRing B] (f : Localization.Away i.val →+* B)
      (g : Localization.Away j.val →+* B), f.comp (algebraMap R _) = g.comp (algebraMap R _) →
        ∃ J : Lat B r, P B J ∧ J = extendLattice (f.comp (algebraMap R _)) U ∧
          ∃ (hf : J = extendLattice f (V i)) (hg : J = extendLattice g (V j)),
          ∀ l, mapColumns m f hf ((x i).val l) = mapColumns m g hg ((x j).val l)) :
    ∃ y : frameTuples m U, ∀ i l, mapColumns m _ (h i) (y.val l) = (x i).val l := by
  let _ (i : s) := Module.compHom (columns m (V i)) (algebraMap R (Localization.Away i.val))
  have hi (i : s) := localized E i.val (h i) hu (hv i)
  have ht (i : s) := IsScalarTower.of_compHom R (Localization.Away i.val) (columns m (V i))
  let f (i : s) := linear m (h i)
  have hglue (l : Fin r) : ∃ z : columns m U, ∀ i, f i z = (x i).val l := by
    apply loc_glue s hs (fun i => columns m (V i)) f
    intro i j z t hz
    refine local_power E _ i.val (h i) (h j) (hv j) _ _ ?_ ?_ z t hz
    · intro B _ g hg
      exact ⟨IsLocalization.Away.lift i.val hg,RingHom.ext fun r =>
        IsLocalization.Away.lift_eq _ hg r⟩
    · intro B _ p q hpq
      obtain ⟨J,hj,hu,hp,hq,hx⟩ := he i j B p q hpq
      exact ⟨J,hj,hu,hp,hq,hx l⟩
  choose y hy using hglue
  refine ⟨⟨y,?_⟩,fun i l => hy l i⟩
  refine reflect_bijective s hs (fun i => columns m (V i)) f (combination m y)
    (fun i => (combination m (x i).val).restrictScalars R) (fun i => (x i).property) ?_
  intro i v
  have e : (x i).val = fun j => mapColumns m _ (h i) (y j) := funext fun j => (hy j i).symm
  rw [e]
  exact combination_map m _ (h i) y v

private structure Data (Y : Scheme.{u}) (m : ℕ)
    (P : ∀ R : Type u, [CommRing R] → Lat R r → Prop) where
  W (R : CommRingCat.{u}) : (Spec R ⟶ Y) → {U : Lat R r // P R U}
  nat (R S : CommRingCat.{u}) (f : R ⟶ S) (a : Spec R ⟶ Y) :
    (W S (Spec.map f ≫ a)).val = extendLattice f.hom (W R a).val
  E : Extension m P

namespace Data

variable {Y : Scheme.{u}} (D : Data Y m P)

private theorem change_base {R S : CommRingCat.{u}} (f : R ⟶ S) {a : Spec R ⟶ Y}
    {b : Spec S ⟶ Y} (e : b = Spec.map f ≫ a) :
    (D.W S b).val = extendLattice f.hom (D.W R a).val := by
  subst b
  exact D.nat R S f a

private theorem change_spec {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R) (a : Spec R ⟶ Y) :
    (D.W S (f ≫ a)).val = extendLattice (Spec.preimage f).hom (D.W R a).val :=
  D.change_base _ (by rw [Spec.map_preimage])

local notation "Obj" R:max => Σ a : Spec R ⟶ Y, frameTuples m (Subtype.val (Data.W D R a))

private def move {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R) (x : Obj R) : Obj S :=
  ⟨f ≫ x.1,⟨fun j => mapColumns m _ (D.change_spec f x.1) (x.2.val j),
    push_valid D.E _ _ (D.W R x.1).property (D.W S _).property x.2⟩⟩

private theorem move_iff {R S : CommRingCat.{u}} (f : R ⟶ S) (x : Obj R) (y : Obj S)
    (e : y.1 = Spec.map f ≫ x.1) (h : (D.W S y.1).val = extendLattice f.hom (D.W R x.1).val) :
    D.move (Spec.map f) x = y ↔
      ∀ j, mapColumns m f.hom h (x.2.val j) = y.2.val j := by
  rcases y with ⟨b,y⟩
  change b = _ at e
  subst b
  have he := congrArg CommRingCat.Hom.hom (Spec.preimage_map f)
  let z : frameTuples m (D.W S (Spec.map f ≫ x.1)).val := (D.move (Spec.map f) x).2
  have hz (j) : z.val j = mapColumns m f.hom h (x.2.val j) := col_congr he _ _ _
  change (⟨Spec.map f ≫ x.1,z⟩ : Obj S) = ⟨Spec.map f ≫ x.1,y⟩ ↔ _
  rw [Sigma.mk.injEq,and_iff_right rfl,heq_eq_eq]
  exact ⟨fun eq j => (hz j).symm.trans (congrArg (fun w => w.val j) eq),
    fun eq => Subtype.ext (funext fun j => (hz j).trans (eq j))⟩

private def tests : Tests.{u} where
  obj R := Obj R
  map := D.move
  ident x := by
    rw [← Spec.map_id]
    have e : x.1 = Spec.map (𝟙 _) ≫ x.1 := by rw [Spec.map_id,Category.id_comp]
    rw [D.move_iff _ x x e (D.change_base _ e)]
    exact fun j => mapColumns_id _ _ _
  comp f g x := by
    obtain ⟨f,rfl⟩ := Spec.map_surjective f
    obtain ⟨g,rfl⟩ := Spec.map_surjective g
    rw [← Spec.map_comp]
    have e : (D.move (Spec.map g) (D.move (Spec.map f) x)).1 = Spec.map (f ≫ g) ≫ x.1 := by
      rw [Spec.map_comp,Category.assoc]
      rfl
    rw [D.move_iff _ _ _ e (D.change_base _ e)]
    intro j
    have hf := (D.move_iff f x (D.move (Spec.map f) x) rfl (D.nat _ _ _ _)).mp rfl j
    have hg := (D.move_iff g (D.move (Spec.map f) x) (D.move (Spec.map g) (D.move (Spec.map f) x)) rfl (D.nat _ _ _ _)).mp rfl j
    rw [← hg,← hf]
    exact (mapColumns_comp _ _ _ _ _ (D.change_base _ e) _).symm

private def family : Family D.tests Y where
  base _ x := x.1
  natural _ _ := rfl

private theorem separated {A : CommRingCat.{u}} (s : Finset A) (hs : Ideal.span (s : Set A) = ⊤)
    (x y : Obj A) (h : ∀ i : s, D.move (basicMap i.val) x = D.move (basicMap i.val) y) :
    x = y := by
  obtain ⟨a,x⟩ := x
  obtain ⟨b,y⟩ := y
  have e : a = b := Charts.basic_ext s hs fun i => congrArg Sigma.fst (h i)
  subst b
  congr 1
  refine tuples_eq D.E (D.W A a).property s hs
    (fun i => (D.W _ (basicMap i.val ≫ a)).val) (fun i => (D.W _ (basicMap i.val ≫ a)).property)
    (fun i => D.nat _ _ (CommRingCat.ofHom (algebraMap A (Localization.Away i.val))) a) x y ?_
  intro i j
  let f := CommRingCat.ofHom (algebraMap A (Localization.Away i.val))
  let z := D.move (basicMap i.val) ⟨a,y⟩
  exact ((D.move_iff f ⟨a,x⟩ z rfl (D.nat _ _ f a)).mp (h i) j).trans
    ((D.move_iff f ⟨a,y⟩ z rfl (D.nat _ _ f a)).mp rfl j).symm

private theorem descent : D.tests.Descent where
  sep := D.separated
  glue s hs x h := by
    rename_i A
    obtain ⟨a,ha⟩ := Charts.basic_glue s hs (fun i => (x i).1)
      (fun i j S f g he => congrArg Sigma.fst (h i j S f g he))
    let c (i : s) := CommRingCat.ofHom (algebraMap A (Localization.Away i.val))
    have hn (i : s) : (D.W _ (x i).1).val = extendLattice (c i).hom (D.W A a).val :=
      D.change_base (c i) (ha i).symm
    obtain ⟨q,hq⟩ := tuples_glue D.E (D.W A a).property s hs (fun i => (D.W _ (x i).1).val)
      (fun i => (D.W _ (x i).1).property) hn (fun i => (x i).2) (by
        intro i j B _ f g e
        let l := CommRingCat.ofHom f
        let r := CommRingCat.ofHom g
        have he : Spec.map l ≫ basicMap i.val = Spec.map r ≫ basicMap j.val := by
          dsimp only [basicMap,l,r]
          rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,e]
        let z := D.move (Spec.map l) (x i)
        have hz : D.move (Spec.map r) (x j) = z := (h i j (.of B) _ _ he).symm
        have h₁ : z.1 = Spec.map l ≫ (x i).1 := rfl
        have h₂ : z.1 = Spec.map r ≫ (x j).1 := congrArg Sigma.fst hz.symm
        have h₃ : z.1 = Spec.map (c i ≫ l) ≫ a := by
          rw [h₁,← ha i,Spec.map_comp,Category.assoc]; rfl
        refine ⟨_,(D.W _ z.1).property,D.change_base _ h₃,
          D.change_base _ h₁,D.change_base _ h₂,fun t => ?_⟩
        exact ((D.move_iff l (x i) z h₁ (D.change_base _ h₁)).mp rfl t).trans
          ((D.move_iff r (x j) z h₂ (D.change_base _ h₂)).mp hz t).symm)
    exact ⟨⟨a,q⟩,fun i => (D.move_iff (c i) ⟨a,q⟩ (x i) (ha i).symm (hn i)).mpr (hq i)⟩

private def fromCoords (b : Basis (Ix m r) R (columns m U)) (v : Fin r × (Ix m r) → R)
    (j : Fin r) := b.equivFun.symm (fun i => v (j,i))

private theorem coords_left (b : Basis (Ix m r) R (columns m U)) (v : Fin r × (Ix m r) → R) :
    (fun a : Fin r × (Ix m r) => b.repr (fromCoords b v a.1) a.2) = v := by
  funext a
  exact congrFun (b.equivFun.apply_symm_apply (fun i => v (a.1,i))) a.2

private theorem coords_right (b : Basis (Ix m r) R (columns m U)) (q : Fin r → columns m U) :
    fromCoords b (fun a => b.repr (q a.1) a.2) = q :=
  funext fun j => b.equivFun.symm_apply_apply (q j)

private theorem coords_map (f : R →+* S) (h : V = extendLattice f U)
    (b : Basis (Ix m r) R (columns m U)) (c : Basis (Ix m r) S (columns m V))
    (hc : ∀ i, c i = mapColumns m f h (b i)) (v : Fin r × (Ix m r) → R) (j : Fin r) :
    mapColumns m f h (fromCoords b v j) = fromCoords c (f ∘ v) j := by
  simp only [fromCoords,Basis.equivFun_symm_apply,map_sum,map_smul,hc,Function.comp_apply]

-- Coordinates in the induced basis give a principal chart over this affine.
private theorem chart {A : CommRingCat.{u}} (a : Spec A ⟶ Y)
    (hc : HasFrameCharts r m P) (b : Basis (Ix m r) A (columns m (D.W A a).val)) :
    Nonempty (D.family.Chart a (Fin r × (Ix m r))) := by
  obtain ⟨d,hd⟩ := hc A _ (D.W A a).property b
  let L (S : CommRingCat.{u}) (f : A ⟶ S) := (D.W S (Spec.map f ≫ a)).val
  have ht (S : CommRingCat.{u}) (f : A ⟶ S) :
      ∃ c : Basis (Ix m r) S (columns m (L S f)),
        (∀ i, c i = mapColumns m f.hom (D.nat _ _ f a) (b i)) ∧
        ∀ q : Fin r → columns m (L S f), Function.Bijective (combination m q) ↔
          IsUnit (eval₂Hom f.hom (fun z : Fin r × (Ix m r) => c.repr (q z.1) z.2) d) := by
    let : Algebra A S := f.hom.toAlgebra
    exact hd S _ (D.nat _ _ f a) (D.W S _).property
  choose c hmap htest using ht
  let q (S : CommRingCat.{u}) (f : A ⟶ S) (v : Fin r × (Ix m r) → S)
      (h : IsUnit (eval₂Hom f.hom v d)) : frameTuples m (L S f) :=
    ⟨fromCoords (c S f) v,(htest S f _).mpr (by rw [coords_left]; exact h)⟩
  let u (S : CommRingCat.{u}) (f : A ⟶ S) v h : Obj S := ⟨Spec.map f ≫ a,q S f v h⟩
  refine ⟨⟨d,u,fun _ _ _ _ => rfl,?_,?_,?_⟩⟩
  · intro S f v w hv hw e
    have h : q S f v hv = q S f w hw := eq_of_heq (Sigma.mk.inj e).2
    have hu : fromCoords (c S f) v = fromCoords (c S f) w := congrArg Subtype.val h
    exact (coords_left _ v).symm.trans ((congrArg (fun z => fun i : Fin r × (Ix m r) =>
      (c S f).repr (z i.1) i.2) hu).trans (coords_left _ w))
  · rintro S f ⟨z,y⟩ h
    change z = Spec.map f ≫ a at h
    subst z
    refine ⟨_,(htest S f y.val).mp y.property,?_⟩
    exact congrArg (fun w => (⟨Spec.map f ≫ a,w⟩ : Obj S)) (Subtype.ext (coords_right _ y.val))
  · intro S T f g v hv hw
    have e : Spec.map (f ≫ g) ≫ a = Spec.map g ≫ Spec.map f ≫ a := by
      rw [Spec.map_comp,Category.assoc]
    apply Eq.symm
    apply (D.move_iff g (u S f v hv) (u T _ _ hw) e (D.change_base _ e)).mpr
    refine coords_map g.hom (D.change_base _ e) (c S f) (c T (f ≫ g)) ?_ v
    intro i
    rw [hmap,hmap]
    exact (mapColumns_comp m f.hom g.hom _ _ (D.nat _ _ (f ≫ g) a) _).symm

private theorem free_chart {A : CommRingCat.{u}} (a : Spec A ⟶ Y)
    (hc : HasFrameCharts r m P)
    (hr : ∀ (R : Type u) [CommRing R] (U : Lat R r), P R U →
      Module.Finite R (columns m U) ∧ Module.Projective R (columns m U) ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (columns m U) p = m*r)
    (x : PrimeSpectrum A) [Module.Free A (columns m (D.W A a).val)] :
    Nonempty (D.family.Chart a (Fin r × (Ix m r))) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact isEmptyElim x
  obtain ⟨hf,_,h⟩ := hr A _ (D.W A a).property
  have hn := h x
  rw [Module.rankAtStalk_eq_finrank_of_free] at hn
  have e : Fintype.card (Fin (finrank A (columns m (D.W A a).val))) =
      Fintype.card (Ix m r) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    exact hn
  exact D.chart a hc ((Module.finBasis A _).reindex (Fintype.equivOfCardEq e))

private theorem chart_at (hc : HasFrameCharts r m P)
    (hr : ∀ (R : Type u) [CommRing R] (U : Lat R r), P R U →
      Module.Finite R (columns m U) ∧ Module.Projective R (columns m U) ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (columns m U) p = m*r)
    (y : Y) : ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ Y),
      IsOpenImmersion a ∧ y ∈ Set.range a ∧ Nonempty (D.family.Chart a (Fin r × (Ix m r))) := by
  let i := Y.affineOpenCover.idx y
  let A := Y.affineOpenCover.X i
  let a : Spec A ⟶ Y := Y.affineOpenCover.f i
  obtain ⟨x,hx⟩ : y ∈ Set.range a := Y.affineOpenCover.covers y
  let p : PrimeSpectrum A := x
  let M := columns m (D.W A a).val
  obtain ⟨hf,hp,hrk⟩ := hr A _ (D.W A a).property
  obtain ⟨t,ht,hfree⟩ := Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant M p.asIdeal
    (fun q _ => (hrk _).trans (hrk _).symm)
  let B := CommRingCat.of (Localization.Away t)
  let f : A ⟶ B := CommRingCat.ofHom (algebraMap A _)
  let b := Spec.map f ≫ a
  have hx' : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away t))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ t]
    exact ht
  obtain ⟨z,hz⟩ := hx'
  have hmap : Spec.map f z = x := hz
  have : IsOpenImmersion a := Y.affineOpenCover.map_prop i
  have : IsOpenImmersion (Spec.map f) := basicMap_open (R := A) t
  refine ⟨B,b,inferInstanceAs (IsOpenImmersion (Spec.map f ≫ a)),
    ⟨z,(congrArg a hmap).trans hx⟩,?_⟩
  obtain ⟨e,_⟩ := D.E.tensor A (Localization.Away t) _ _ (D.nat A B f a)
    (D.W A a).property (D.W B b).property
  have : Module.Free B (columns m (D.W B b).val) := Module.Free.of_equiv
    ((LocalizedModule.isBaseChange (.powers t) M).equiv.symm.trans e)
  exact D.free_chart b hc hr z

private theorem data_rep {k : Type u} [Field k] (ρ : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType ρ] [QuasiCompact ρ]
    (d : ℕ) (hd : topologicalKrullDim Y = d) (hc : HasFrameCharts r m P)
    (hr : ∀ (R : Type u) [CommRing R] (U : Lat R r), P R U →
      Module.Finite R (columns m U) ∧ Module.Projective R (columns m U) ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (columns m U) p = m*r)
    (hne : ∀ (K : Type u) [Field K] (U : Lat K r), P K U → Nonempty (frameTuples m U)) :
    ∃ (Z : Scheme.{u}) (π : Z ⟶ Spec (.of k)) (e : ∀ R, (Obj R) ≃ (Spec R ⟶ Z)),
      LocallyOfFiniteType π ∧ QuasiCompact π ∧
      topologicalKrullDim Z = ((d + m*r^2 : ℕ) : WithBot ℕ∞) ∧
      (∀ R x, e R x ≫ π = x.1 ≫ ρ) ∧
      ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) x y,
        e S y = Spec.map f ≫ e R x ↔ ∃ h : (D.W S y.1).val =
          extendLattice f.hom (D.W R x.1).val, y.1 = Spec.map f ≫ x.1 ∧
            ∀ j, mapColumns m f.hom h (x.2.val j) = y.2.val j := by
  obtain ⟨Z,π,e,hft,hqc,hz,hb,hm⟩ := D.family.represent ρ d hd (Fin r × (Ix m r)) D.descent
    (D.chart_at hc hr) (fun K _ a =>
      ⟨D.free_chart a hc hr (IsLocalRing.closedPoint K),
       ⟨⟨a,(hne K _ (D.W _ a).property).some⟩,rfl⟩⟩)
  have hc' : Fintype.card (Fin r × (Ix m r)) = m*r^2 := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,pow_two,
      mul_comm r (m*r),mul_assoc]
  rw [hc'] at hz
  refine ⟨Z,π,e,hft,hqc,hz,hb,?_⟩
  intro R S f x y
  have hmap : e S (D.move (Spec.map f) x) = Spec.map f ≫ e R x := hm _ _ _ _
  have hiff : e S y = Spec.map f ≫ e R x ↔ D.move (Spec.map f) x = y :=
    ⟨fun h => (e _).injective (hmap.trans h.symm),fun h => (congrArg (e S) h.symm).trans hmap⟩
  refine hiff.trans ?_
  constructor
  · intro h
    have h' : y.1 = Spec.map f ≫ x.1 := congrArg Sigma.fst h.symm
    exact ⟨D.change_base _ h',h',(D.move_iff _ _ _ h' _).mp h⟩
  · rintro ⟨h,h',he⟩
    exact (D.move_iff _ _ _ h' h).mpr he

end Data

section Transfer

variable {k : Type u} [Field k] {Y Z : Scheme.{u}}

private def transport (m : ℕ) {U U' : Lat R r} (h : U = U') :
    frameTuples m U ≃ frameTuples m U' := Equiv.cast (congrArg (frameTuples m) h)

-- Transfer naturality through the change from absolute to relative test points.
private theorem transport_iff {U U' : Lat R r} {V V' : Lat S r}
    (f : R →+* S) (h : U = U') (h' : V = V') (x : frameTuples m U) (y : frameTuples m V)
    (Q : Prop) (he : Q ↔ V = extendLattice f U) :
    (∃ e : V' = extendLattice f U', Q ∧ ∀ j,
      mapColumns m f e ((transport m h x).val j) = (transport m h' y).val j) ↔
    ∃ e : V = extendLattice f U, ∀ j, mapColumns m f e (x.val j) = y.val j := by
  subst U' V'
  exact ⟨fun ⟨e,_,hg⟩ => ⟨e,hg⟩,fun ⟨e,hg⟩ => ⟨e,he.mpr e,hg⟩⟩

private def reorder (ρ : Y ⟶ Spec (.of k))
    (W : ∀ R : CommRingCat.{u}, (Spec R ⟶ Y) → Lat R r)
    (pt : ∀ (R : Type u) [CommRing R] [Algebra k R], {U : Lat R r // P R U} ≃ {a : Spec (.of R) ⟶ Y // a ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap k R))})
    (hw : ∀ (R : Type u) [CommRing R] [Algebra k R] x, W (.of R) (pt R x).val = x.val)
    (m : ℕ) (R : Type u) [CommRing R] [Algebra k R] :
    (Σ x : {U : Lat R r // P R U}, frameTuples m x.val) ≃
      {y : Σ a : Spec (.of R) ⟶ Y, frameTuples m (W (.of R) a) //
        y.1 ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap k R))} :=
  let e : (Σ x : {U : Lat R r // P R U}, frameTuples m x.val) ≃
      (Σ a : {a : Spec (.of R) ⟶ Y // a ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap k R))}, frameTuples m (W (.of R) a.val)) :=
    Equiv.sigmaCongr (pt R) (fun x => transport m (hw R x).symm)
  e.trans
    ⟨fun z => ⟨⟨z.1.val,z.2⟩,z.1.property⟩,fun z => ⟨⟨z.val.1,z.property⟩,z.val.2⟩,
      fun _ => rfl,fun _ => rfl⟩

private theorem transfer (ρ : Y ⟶ Spec (.of k)) (π : Z ⟶ Spec (.of k))
    (W : ∀ R : CommRingCat.{u}, (Spec R ⟶ Y) → Lat R r)
    (pt : ∀ (R : Type u) [CommRing R] [Algebra k R], {U : Lat R r // P R U} ≃ {a : Spec (.of R) ⟶ Y // a ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap k R))})
    (hw : ∀ (R : Type u) [CommRing R] [Algebra k R] x, W (.of R) (pt R x).val = x.val)
    (hn : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) x y,
      (pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (pt R x).val ↔
        y.val = extendLattice f.toRingHom x.val)
    (e : ∀ R, (Σ a : Spec R ⟶ Y, frameTuples m (W R a)) ≃ (Spec R ⟶ Z))
    (hb : ∀ R x, e R x ≫ π = x.1 ≫ ρ)
    (hm : ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) x y,
        e S y = Spec.map f ≫ e R x ↔ ∃ h : W S y.1 =
          extendLattice f.hom (W R x.1), y.1 = Spec.map f ≫ x.1 ∧
            ∀ j, mapColumns m f.hom h (x.2.val j) = y.2.val j) :
    ∃ q : ∀ (R : Type u) [CommRing R] [Algebra k R],
      (Σ x : {U : Lat R r // P R U}, frameTuples m x.val) ≃ {a : Spec (.of R) ⟶ Z // a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k R))},
      ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
        (f : R →ₐ[k] S) x y,
        (q S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (q R x).val ↔
          ∃ h : y.1.val = extendLattice f.toRingHom x.1.val,
            ∀ j, mapColumns m f.toRingHom h (x.2.val j) = y.2.val j := by
  let q (R : Type u) [CommRing R] [Algebra k R] :=
    (reorder ρ W pt hw m R).trans (Equiv.subtypeEquiv (q := fun a => a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k R))) (e _) (fun x =>
      show x.1 ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap k R)) ↔
        e _ x ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k R)) by rw [hb]))
  refine ⟨q,?_⟩
  intro R S _ _ _ _ f x y
  exact (hm (.of R) (.of S) (CommRingCat.ofHom f.toRingHom)
    (reorder ρ W pt hw m R x).val (reorder ρ W pt hw m S y).val).trans
      (transport_iff f.toRingHom (hw R x.1).symm (hw S y.1).symm x.2 y.2 _ (hn R S f x.1 y.1))

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. The relative frame space of
a natural lattice functor. Descent handles arbitrary affine tests, including
those without a single basis of the column module. -/
public theorem represent (ρ : Y ⟶ Spec (.of k)) [LocallyOfFiniteType ρ] [QuasiCompact ρ]
    (P : ∀ R : Type u, [CommRing R] → Lat R r → Prop)
    (pt : ∀ (R : Type u) [CommRing R] [Algebra k R], {U : Lat R r // P R U} ≃
      {a : Spec (.of R) ⟶ Y // a ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap k R))})
    (d m : ℕ) (hd : topologicalKrullDim Y = d)
    (hn : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) x y,
      (pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (pt R x).val ↔
        y.val = extendLattice f.toRingHom x.val)
    (hrank : ∀ (R : Type u) [CommRing R] [Algebra k R] (U : Lat R r), P R U →
      Module.Finite R (columns m U) ∧ Module.Projective R (columns m U) ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (columns m U) p = m*r)
    (hbc : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      [Algebra R S] [IsScalarTower k R S] (U : Lat R r) (V : Lat S r)
      (h : V = extendLattice (algebraMap R S) U), P R U → P S V →
        ∃ e : (S ⊗[R] columns m U) ≃ₗ[S] columns m V,
          ∀ x, e (1 ⊗ₜ[R] x) = mapColumns m (algebraMap R S) h x)
    (hcharts : HasFrameCharts r m P)
    (hne : ∀ (K : Type u) [Field K] [Algebra k K] (U : Lat K r), P K U →
      Nonempty (frameTuples m U)) :
    ∃ (Z : Scheme.{u}) (π : Z ⟶ Spec (.of k))
      (q : ∀ (R : Type u) [CommRing R] [Algebra k R],
        (Σ x : {U : Lat R r // P R U}, frameTuples m x.val) ≃
          {a : Spec (.of R) ⟶ Z // a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k R))}),
      LocallyOfFiniteType π ∧ QuasiCompact π ∧
      topologicalKrullDim Z = ((d + m*r^2 : ℕ) : WithBot ℕ∞) ∧
      ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
        (f : R →ₐ[k] S) x y,
        (q S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (q R x).val ↔
          ∃ h : y.1.val = extendLattice f.toRingHom x.1.val,
            ∀ j, mapColumns m f.toRingHom h (x.2.val j) = y.2.val j := by
  let W (R : CommRingCat.{u}) (a : Spec R ⟶ Y) :=
    let _ : Algebra k R := (Spec.preimage (a ≫ ρ)).hom.toAlgebra
    (pt R).symm ⟨a,by
      rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]⟩
  have hw (R : CommRingCat.{u}) [h : Algebra k R] (a : Spec R ⟶ Y)
      (ha : a ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap k R))) :
      (pt R (W R a)).val = a := by
    have e : (Spec.preimage (a ≫ ρ)).hom.toAlgebra = h := by
      rw [ha, Spec.preimage_map, CommRingCat.hom_ofHom, toAlgebra_algebraMap]
    subst h
    let _ : Algebra k R := (Spec.preimage (a ≫ ρ)).hom.toAlgebra
    exact congrArg Subtype.val ((pt R).apply_symm_apply ⟨a,ha⟩)
  have hnat (R S : CommRingCat.{u}) (f : R ⟶ S) (a : Spec R ⟶ Y) :
      (W S (Spec.map f ≫ a)).val =
      extendLattice f.hom (W R a).val := by
    obtain ⟨g,hg⟩ := Spec.map_surjective (a ≫ ρ)
    let _ : Algebra k R := g.hom.toAlgebra
    let _ : Algebra k S := (f.hom.comp g.hom).toAlgebra
    let u : R →ₐ[k] S := { f.hom with commutes' := fun _ => rfl }
    apply (hn R S u (W R a) (W S (Spec.map f ≫ a))).mp
    rw [hw S, hw R, show CommRingCat.ofHom u.toRingHom = f from CommRingCat.ofHom_hom f]
    · rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, hg]
    · rw [Category.assoc, ← hg, ← Spec.map_comp, RingHom.algebraMap_toAlgebra,
        CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom]
  -- Record the existence of the base algebra, since the functor above ranges
  -- over all morphisms of affine schemes.
  let Q (R : Type u) [CommRing R] (U : Lat R r) := P R U ∧ Nonempty (Algebra k R)
  have hE : Extension m Q := by
    constructor
    intro R S _ _ _ U V h hu hv
    let _ := hu.2.some
    let _ : Algebra k S := Algebra.compHom S (algebraMap k R)
    have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact hbc R S U V h hu.1 hv.1
  let D : Data Y m Q :=
    ⟨fun R a => ⟨(W R a).val,(W R a).property,⟨(Spec.preimage (a ≫ ρ)).hom.toAlgebra⟩⟩,hnat,hE⟩
  have hc : HasFrameCharts r m Q := by
    intro R _ U hu b
    obtain ⟨d,h⟩ := hcharts R U hu.1 b
    exact ⟨d,fun S _ _ V e hv => h S V e hv.1⟩
  obtain ⟨Z,π,e,hft,hqc,hz,hb,hm⟩ := D.data_rep ρ d hd hc (by
    intro R _ U hu
    let _ := hu.2.some
    exact hrank R U hu.1) (by
    intro K _ U hu
    let _ := hu.2.some
    exact hne K U hu.1)
  have hw' (R : Type u) [CommRing R] [Algebra k R] (x : {U : Lat R r // P R U}) :
      (W (.of R) (pt R x).val).val = x.val :=
    congrArg Subtype.val ((pt R).injective (Subtype.ext (hw _ _ (pt R x).property)))
  obtain ⟨q,hq⟩ := transfer ρ π (fun R a => (W R a).val) pt hw' hn e hb hm
  exact ⟨Z,π,q,hft,hqc,hz,hq⟩

end Transfer

end Masullo.PartIV.Shtukas.SmithAux.FrameSpace
