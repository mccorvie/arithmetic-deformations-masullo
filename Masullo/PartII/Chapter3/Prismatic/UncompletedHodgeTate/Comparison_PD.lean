module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Reduction
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Product
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_PD_Imports

/-! Complete Theorem II.3.1.3.1, pp. 175–176. The special fibre of the
normalized complex is calculated by the divided power envelopes. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
open CategoryTheory Limits AlgebraicTopology Masullo.ADIV.AllOrders HomologicalComplex

variable {A : Type} [CommRing A] {G : Prism A}

section
variable (N : Normalized G) (k : Choice) (P : Pair G)

local instance pdScalars (i : ℕ) : Algebra (A ⧸ G.I) (presentation P.alg P.V i).pdEnvelope.object :=
  (presentation P.alg P.V i).pdEnvelope.structureMap.toRingHom.toAlgebra

private def pdVertex (a : SimplexCategory) : ModuleCat.{0} (A ⧸ G.I) :=
  ModuleCat.of (A ⧸ G.I) (presentation P.alg P.V a.len).pdEnvelope.object

private def pdSub {a b : SimplexCategory} (f : a ⟶ b) :
    Substitution (presentation P.alg P.V a.len) (presentation P.alg P.V b.len) :=
  Substitution.rename (AlgHom.id _ _) (Pair.substitute (𝟙 P) f) (fun _ => rfl)

private def pdArrow {a b : SimplexCategory} (f : a ⟶ b) : pdVertex P a ⟶ pdVertex P b :=
  ModuleCat.ofHom (pdSub P f).pdHom.toLinearMap

private def reduceAt (a : SimplexCategory) : (presentation P.alg P.V a.len).Reduction N k :=
  (exists_reduction_proved _ N k).some

local notation "Y" => Functor.comp (Functor.obj (underlyingModule A) (fractionNerve N k P))
  (ModuleCat.extendScalars (Ideal.Quotient.mk (Prism.I G)))

private def pdTermIso (a : SimplexCategory) : (Y).obj a ≅ pdVertex P a :=
  ((reduceAt N k P a).tensorEquiv N k).toLinearEquiv.toModuleIso

private theorem pdTerm_natural {a b : SimplexCategory} (f : a ⟶ b) :
    (Y).map f ≫ (pdTermIso N k P b).hom = (pdTermIso N k P a).hom ≫ pdArrow P f :=
  (pdSub P f).tensorEquiv_natural N k (reduceAt N k P a) (reduceAt N k P b)

private def pdDiagram (N : Normalized G) (P : Pair G) :
    CosimplicialObject (ModuleCat.{0} (A ⧸ G.I)) where
  obj := pdVertex P
  map f := pdArrow P f
  map_id a := by
    rw [← cancel_epi (pdTermIso N .primePower P a).hom, ← pdTerm_natural, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  map_comp {a b c} f g := by
    rw [← cancel_epi (pdTermIso N .primePower P a).hom, ← pdTerm_natural, Functor.map_comp,
      Category.assoc, pdTerm_natural, ← Category.assoc, pdTerm_natural, Category.assoc]

private def pdIso : Y ≅ pdDiagram N P :=
  NatIso.ofComponents (pdTermIso N k P) (fun f => pdTerm_natural N k P f)

end

section
variable {D : Type} [CommRing D] (f : A →+* D) (t : D)

private def restrictHomology (K : CochainComplex (ModuleCat.{0} A) ℤ) (i : ℤ) :
    (((ModuleCat.extendScalars f ⋙ residue t).mapHomologicalComplex (.up ℤ)).obj
      K).homology i ≅
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {t}))).obj
      ((((ModuleCat.extendScalars ((Ideal.Quotient.mk (Ideal.span {t})).comp f)).mapHomologicalComplex
        (.up ℤ)).obj K).homology i) := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  let F := ModuleCat.restrictScalars.{0} q
  let Y := ((ModuleCat.extendScalars f ⋙ ModuleCat.extendScalars q).mapHomologicalComplex
    (.up ℤ)).obj K
  let b := (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f q).symm
    (.up ℤ)).app K
  exact ((ShortComplex.RightHomologyData.canonical (Y.sc i)).map F).homologyIso ≪≫ F.mapIso (homologyMapIso b i)

open scoped TensorProduct ChangeOfRings Simplicial

private theorem restrict_value (K : CochainComplex (ModuleCat.{0} A) ℤ) (i : ℤ)
    (x : K.X i) :
    let q := Ideal.Quotient.mk (Ideal.span {t})
    let L := ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj K
    let W := ((ModuleCat.extendScalars (q.comp f)).mapHomologicalComplex (.up ℤ)).obj K
    ∀ y : L.homology i, Represented L i ((1 : D) ⊗ₜ[A,f] x) y →
      Represented W i ((1 : D ⧸ Ideal.span {t}) ⊗ₜ[A,q.comp f] x)
        ((restrictHomology f t K i).hom (homologyMap (reductionMap t L) i y)) := by
  intro q L W y h
  let F := ModuleCat.restrictScalars.{0} q
  let Y := ((ModuleCat.extendScalars q).mapHomologicalComplex (.up ℤ)).obj L
  let T := (F.mapHomologicalComplex (.up ℤ)).obj Y
  let a := (ShortComplex.RightHomologyData.canonical (Y.sc i)).map F
  let b : Y ≅ W := (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f q).symm
    (.up ℤ)).app K
  let z := homologyMap (reductionMap t L) i y
  let u : Y.X i := (1 : D ⧸ Ideal.span {t}) ⊗ₜ[D,q] ((1 : D) ⊗ₜ[A,f] x)
  have hv : Represented Y i u (a.homologyIso.hom z) :=
    (ConcreteCategory.congr_hom
      (ShortComplex.RightHomologyData.homologyIso_hom_comp_ι _ a) z).trans
        ((congrArg a.opcyclesIso.hom (h.map (reductionMap t L))).trans
          (ConcreteCategory.congr_hom a.pOpcycles_comp_opcyclesIso_hom u))
  have he : b.hom.f i u = (1 : D ⧸ Ideal.span {t}) ⊗ₜ[A,q.comp f] x := by
    let e := (ModuleCat.extendScalarsComp f q).app (K.X i)
    exact (congrArg e.inv (ModuleCat.extendScalarsComp_hom_app_one_tmul f q (K.X i) x).symm).trans
      (ModuleCat.inv_hom_apply e _)
  have he' := hv.map b.hom
  rw [he] at he'
  exact he'

end

section
variable (N : Normalized G) (k : Choice) (p : Nat.Primes)
  (M : Submonoid (A ⧸ G.J (primeOrder p).val)) (h : A) (P : Pair G)

local notation "n" => primeOrder p
local notation "D" => Coeff (primeOrder p) M
local notation "t" => toCoeff (primeOrder p) M h
local notation "q" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton t))

private def pdBase (hI : G.I = Ideal.span {h}) : (A ⧸ G.I) →+* (D ⧸ Ideal.span {t}) :=
  Ideal.Quotient.lift G.I ((q).comp (toCoeff n M)) (by
    intro x hx
    rw [hI, Ideal.mem_span_singleton] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (map_dvd (toCoeff n M) hx)))

/-- The alternating cohomology of the divided power envelopes over the closed fibre. -/
def pdModel (hI : G.I = Ideal.span {h}) (i : ℕ) : ModuleCat.{0} D :=
  let Z := (alternatingCofaceMapComplex (ModuleCat (A ⧸ G.I))).obj (pdDiagram N P)
  let W := ((ModuleCat.extendScalars (pdBase p M h hI)).mapHomologicalComplex (.up ℕ)).obj Z
  (ModuleCat.restrictScalars q).obj (W.homology i)

/-- Paper: Complete Theorem II.3.1.3.1, pp. 175–176. Reduction of the uncompleted
fraction complex to the divided power diagram, for either algebra of fractions. -/
def pdComparison (hI : G.I = Ideal.span {h}) (i : ℕ) :
    let L := (fibre n M).obj (fractionNerve N k P)
    (((residue t).mapHomologicalComplex (.up ℤ)).obj L).homology i ≅
      pdModel N p M h P hI i :=
  restrictHomology (toCoeff n M) t ((cochains A).obj (fractionNerve N k P)) i ≪≫
    (ModuleCat.restrictScalars q).mapIso
      (fibreVia (fractionNerve N k P) ((q).comp (toCoeff n M)) (Ideal.Quotient.mk G.I)
        (pdBase p M h hI) rfl _ (pdIso N k P) i)

open scoped TensorProduct ChangeOfRings Simplicial
attribute [local instance] pdScalars
local notation "S" => A ⧸ G.I
local notation "T" => D ⧸ Ideal.span {t}
local notation "F" => fractionNerve N k P
local notation "W" => Functor.obj (alternatingCofaceMapComplex (ModuleCat (A ⧸ G.I))) (pdDiagram N P)

private def pdValue (i : ℕ) : (F).obj ⦋i⦌ →+* (presentation P.alg P.V i).pdEnvelope.object :=
  (reduceAt N k P ⦋i⦌).hom

private theorem pdValue_class (hI : G.I = Ideal.span {h}) (i : ℕ)
    (x : ADII.Hab.decalageCycles (N.d (primeOrder p).val) ((cochains A).obj (F)) (i : ℤ)) :
    let L := (fibre n M).obj (F)
    let g := pdBase p M h hI
    let Y := ((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℕ)).obj (W)
    Represented Y i ((1 : T) ⊗ₜ[S,g] pdValue N k P i (cochainValue (F) i x.val))
      ((pdComparison N k p M h P hI i).hom
        (homologyMap (reductionMap t L) i (cocycleClass n M N (F) i x))) := by
  intro L g Y
  let a := pdIso N k P
  let y := cocycleClass n M N (F) i x
  have hr := restrict_value (toCoeff n M) t ((cochains A).obj (F)) i x.val y
    (represented_cocycle n M N (F) i x)
  have he := fibreVia_value (F) ((q).comp (toCoeff n M)) (Ideal.Quotient.mk G.I)
    g rfl (pdDiagram N P) a i x.val _ hr
  have hv : a.hom.app ⦋i⦌ ((1 : S) ⊗ₜ[A,Ideal.Quotient.mk G.I] cochainValue (F) i x.val) =
      pdValue N k P i (cochainValue (F) i x.val) :=
    (reduceAt N k P ⦋i⦌).tensorEquiv_one_tmul N k _
  rw [hv] at he
  exact he

private theorem pdValue_map {i j : ℕ} (f : ⦋i⦌ ⟶ ⦋j⦌) (x : (F).obj ⦋i⦌) :
    pdValue N k P j (((F).map f).hom x) =
      (pdDiagram N P).map f (pdValue N k P i x) :=
  (pdSub P f).pdMap_comp_reduction N k (reduceAt N k P ⦋i⦌) (reduceAt N k P ⦋j⦌) x

private theorem alt_val {R : Type} [CommRing R] (X : CosimplicialObject (ModuleCat.{0} R))
    (i : ℕ) (x : X.obj ⦋i⦌) :
    ((alternatingCofaceMapComplex (ModuleCat R)).obj X).d i (i+1) x =
      ∑ j : Fin (i+2), (-1 : ℤ)^j.val • X.δ j x := by
  change (AlternatingCofaceMapComplex.obj X).d i (i+1) x = _
  rw [show (AlternatingCofaceMapComplex.obj X).d i (i+1) =
    AlternatingCofaceMapComplex.objD X i from
      CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i]
  change (AlternatingCofaceMapComplex.objD X i).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

private theorem pdValue_d (i : ℕ) (x : ((cochains A).obj (F)).X (i : ℤ)) :
    pdValue N k P (i+1) (cochainValue (F) (i+1)
      (((cochains A).obj (F)).d i (↑(i+1 : ℕ) : ℤ) x)) =
      (W).d i (i+1) (pdValue N k P i (cochainValue (F) i x)) := by
  rw [cochainValue_step, map_sum]
  refine Eq.trans ?_ (alt_val (pdDiagram N P) i _).symm
  exact Finset.sum_congr rfl fun j _ => (map_zsmul _ _ _).trans
    (congrArg ((-1 : ℤ)^j.val • ·) (pdValue_map N k P (SimplexCategory.δ j) _))


private theorem pdValue_scalar (i : ℕ) (x : (F).obj ⦋i⦌) :
    pdValue N k P i (N.d (primeOrder p).val • x) = (p.val : S) • pdValue N k P i x := by
  have hd : Ideal.Quotient.mk G.I (N.d (primeOrder p).val) = (p.val : S) := by
    simpa only [zero_add, pow_one, primeOrder_val] using N.residue_primePow p 0
  rw [Algebra.smul_def, map_mul, ← hd, Algebra.smul_def]
  exact congrArg (· * pdValue N k P i x) ((reduceAt N k P ⦋i⦌).hom_algebraMap N k _)

end

section

-- A quotient of a localization is again a localization of the corresponding
-- quotient. Surjectivity lets us use any presentation of the quotient.
private theorem flat_quotient {R B D : Type} [CommRing R] [CommRing B] [CommRing D]
    [Algebra R D] (M : Submonoid R) [IsLocalization M D] (h : R)
    (u : R →+* B) (hu : Function.Surjective u) (hz : u h = 0)
    (f : B →+* D ⧸ Ideal.span {algebraMap R D h})
    (hf : ∀ x, f (u x) = Ideal.Quotient.mk _ (algebraMap R D x)) : f.Flat := by
  let J := Ideal.span {algebraMap R D h}
  let q := Ideal.Quotient.mk J
  let := f.toAlgebra
  suffices IsLocalization (M.map u) (D ⧸ J) from
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (M.map u))
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, hy, rfl⟩
    change IsUnit (f (u y))
    rw [hf]
    exact (IsLocalization.map_units D (⟨y, hy⟩ : M)).map q
  · intro x
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj M w
    refine ⟨⟨u a, ⟨u b, b, b.property, rfl⟩⟩, ?_⟩
    change q w * f (u b) = f (u a)
    rw [hf, hf]
    exact (map_mul q w _).symm.trans (congrArg q he)
  · intro x y
    obtain ⟨a,rfl⟩ := hu x
    obtain ⟨b,rfl⟩ := hu y
    change f (u a) = f (u b) → _
    rw [hf, hf]
    intro hab
    have hm : algebraMap R D (a-b) ∈ (Ideal.span {h}).map (algebraMap R D) := by
      rw [Ideal.map_span, Set.image_singleton, map_sub]
      exact Ideal.Quotient.eq.mp hab
    obtain ⟨s, hs, hs'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M D _ _).mp hm
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hs'
    refine ⟨⟨u s, s, hs, rfl⟩, ?_⟩
    change u s * u a = u s * u b
    rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← map_mul, hc, map_mul, hz, zero_mul]

open scoped TensorProduct ChangeOfRings

private theorem flat_represented {B T : Type} [CommRing B] [CommRing T]
    (g : B →+* T) (hg : g.Flat) (Y : CochainComplex (ModuleCat.{0} B) ℕ) (i : ℕ) :
    let F := ModuleCat.extendScalars g
    let Z := (F.mapHomologicalComplex (.up ℕ)).obj Y
    ∃ e : F.obj (Y.homology i) ≅ Z.homology i, ∀ x y, Represented Y i x y →
      Represented Z i ((1 : T) ⊗ₜ[B,g] x) (e.hom ((1 : T) ⊗ₜ[B,g] y)) := by
  intro F Z
  have : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  let a := (ShortComplex.RightHomologyData.canonical (Y.sc i)).map F
  refine ⟨a.homologyIso.symm, fun x y hy => ?_⟩
  apply a.opcyclesIso.toLinearEquiv.injective
  let z := (1 : T) ⊗ₜ[B,g] y
  let w := (1 : T) ⊗ₜ[B,g] x
  have h₁ : a.opcyclesIso.hom (Z.homologyι i (a.homologyIso.inv z)) = F.map (Y.homologyι i) z := by
    have h := ConcreteCategory.congr_hom
      (ShortComplex.RightHomologyData.homologyIso_hom_comp_ι _ a) (a.homologyIso.inv z)
    exact h.symm.trans (congrArg (F.map (Y.homologyι i)) (ModuleCat.hom_inv_apply a.homologyIso z))
  have h₂ : a.opcyclesIso.hom (Z.pOpcycles i w) = F.map (Y.pOpcycles i) w :=
    ConcreteCategory.congr_hom a.pOpcycles_comp_opcyclesIso_hom w
  exact h₁.trans (((ModuleCat.ExtendScalars.map_tmul g (Y.homologyι i) 1 y).trans
    (congrArg ((ModuleCat.extendRestrictScalarsAdj g).unit.app (Y.opcycles i)) hy)).trans
      ((ModuleCat.ExtendScalars.map_tmul g (Y.pOpcycles i) 1 x).symm.trans h₂.symm))

private theorem flat_represented_comp {R B T : Type} [CommRing R] [CommRing B] [CommRing T]
    (f : R →+* B) (g : B →+* T) (hg : g.Flat)
    (K : CochainComplex (ModuleCat.{0} R) ℕ) (i : ℕ) :
    let Y := ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℕ)).obj K
    let X := ((ModuleCat.extendScalars (g.comp f)).mapHomologicalComplex (.up ℕ)).obj K
    ∃ e : (ModuleCat.extendScalars g).obj (Y.homology i) ≅ X.homology i,
      ∀ (x : K.X i) y, Represented Y i ((1 : B) ⊗ₜ[R,f] x) y →
        Represented X i ((1 : T) ⊗ₜ[R,g.comp f] x) (e.hom ((1 : T) ⊗ₜ[B,g] y)) := by
  intro Y X
  let Z := ((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℕ)).obj Y
  let d : Z ≅ X := (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm
    (.up ℕ)).app K
  obtain ⟨b,hb⟩ := flat_represented g hg Y i
  refine ⟨b ≪≫ homologyMapIso d i, fun x y hy => ?_⟩
  have h := (hb _ _ hy).map d.hom
  have he : d.hom.f i ((1 : T) ⊗ₜ[B,g] ((1 : B) ⊗ₜ[R,f] x)) = (1 : T) ⊗ₜ[R,g.comp f] x := by
    let e := (ModuleCat.extendScalarsComp f g).app (K.X i)
    exact (congrArg e.inv (ModuleCat.extendScalarsComp_hom_app_one_tmul f g (K.X i) x).symm).trans
      (ModuleCat.inv_hom_apply e _)
  rw [he] at h
  exact h

end

section
open Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimeComparison.HodgeTateCup
open scoped Simplicial TensorProduct ChangeOfRings
attribute [local instance] pdScalars

variable (N : Normalized G) (p : Nat.Primes) (P : Pair G)
local notation "S" => A ⧸ G.I
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation "k₀" => S ⧸ Iₚ
local notation "π₀" => Ideal.Quotient.mk Iₚ
local notation "W" => Functor.obj (alternatingCofaceMapComplex (ModuleCat (A ⧸ G.I))) (pdDiagram N P)
local notation "PD" n:arg => Crystalline.DividedPowerEnvelope.object (Presentation.pdEnvelope (presentation P.alg P.V n))

private def pdAlgebras : CosimplicialObject (CommAlgCat.{0} S) where
  obj a := CommAlgCat.of S (PD a.len)
  map f := CommAlgCat.ofHom (pdSub P f).pdHom
  map_id a := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    exact ConcreteCategory.congr_hom ((pdDiagram N P).map_id a) x)
  map_comp f g := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    exact ConcreteCategory.congr_hom ((pdDiagram N P).map_comp f g) x)

local notation "D" => pdAlgebras N P
local notation "E" => D ⋙ cartierFibre Iₚ
local notation "K" => Functor.obj (affineCochains k₀) E
local notation "Y" => Functor.obj (Functor.mapHomologicalComplex (ModuleCat.extendScalars π₀) (ComplexShape.up ℕ)) W
local notation "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap S (PD n)) Iₚ)

private theorem pd_algebra_regular (a : SimplexCategory) :
    IsSMulRegular ((D).obj a) (p.val : S) := by
  have : Module.Flat ℤ (PD a.len) := (Masullo.ADIV.AllOrders.PrimeReduction.presentation_flat
    (presentation P.alg P.V a.len) N).1
  have h := Module.Flat.isSMulRegular_of_isRegular (M := PD a.len)
    (IsRegular.of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero))
  have hr : IsSMulRegular (PD a.len) (p.val : S) := by
    intro x y hxy
    apply h
    change (p.val : ℤ) • x = (p.val : ℤ) • y
    rw [natCast_zsmul, natCast_zsmul, nsmul_eq_mul, nsmul_eq_mul]
    simpa only [Algebra.smul_def, map_natCast] using hxy
  exact hr

private theorem pd_differential (i : ℕ) (x : PD i) :
    diagonalDifferential D i x = (W).d i (i+1) x := by
  exact (diagonalDifferential_apply D i x).trans ((alt_val (pdDiagram N P) i x).symm)

private theorem pd_front_back (i j : ℕ) (x : PD i) (y : PD j) :
    aw D (rfl : i+j = i+j) x y =
      (pdSub P (front i j)).pdMap x * (pdSub P (back i j)).pdMap y := by
  have h₁ : front i j = SimplexCategory.subinterval 0 i (by omega : 0+i ≤ i+j) :=
    by ext v; rfl
  have h₂ : back i j = SimplexCategory.subinterval i j le_rfl := by
    ext v
    exact Nat.add_comm i v.val
  change ((D).map (SimplexCategory.subinterval 0 i _)).hom x *
    ((D).map (SimplexCategory.subinterval i j _)).hom y = _
  rw [← h₁, ← h₂]
  rfl

private def quotientCochainIso {B : Type} [CommRing B] (I : Ideal B)
    (F : CosimplicialObject (CommAlgCat.{0} B)) :
    ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex (.up ℕ)).obj
      ((affineCochains B).obj F) ≅
    (affineCochains (B ⧸ I)).obj (F ⋙ cartierFibre I) := by
  let q := Ideal.Quotient.mk I
  let L := (affineCochains (B ⧸ I)).obj (F ⋙ cartierFibre I)
  let V := (affineCochains B).obj F
  let e (i : ℕ) := Algebra.TensorProduct.quotIdealMapEquivQuotTensor (F.obj ⦋i⦌) I
  refine Hom.isoOfComponents (fun i => (e i).symm.toLinearEquiv.toModuleIso) ?_
  intro i j hij
  obtain rfl : i+1 = j := hij
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change L.d i (i+1) ((e i).symm ((1 : B ⧸ I) ⊗ₜ[B,q] x)) =
    (e (i+1)).symm (((ModuleCat.extendScalars q).map (V.d i (i+1))) ((1 : B ⧸ I) ⊗ₜ[B,q] x))
  rw [ModuleCat.ExtendScalars.map_tmul]
  have h (i : ℕ) (z : F.obj ⦋i⦌) :
      (e i).symm ((1 : B ⧸ I) ⊗ₜ[B,q] z) = Ideal.Quotient.mk _ z :=
    (e i).symm_apply_eq.mpr (Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk _ _ _).symm
  exact (congrArg (L.d i (i+1)) (h i x)).trans
    ((cartierFibre_d_mk I F i x).trans
      ((congrArg (Ideal.Quotient.mk (I.map (algebraMap B (F.obj ⦋i+1⦌))))
        (affineCochains_d_apply F i x).symm).trans
        (h (i+1) (V.d i (i+1) x)).symm))

private theorem quotientCochainIso_inv_mk {B : Type} [CommRing B] (I : Ideal B)
    (F : CosimplicialObject (CommAlgCat.{0} B)) (i : ℕ) (x : F.obj ⦋i⦌) :
    (quotientCochainIso I F).inv.f i (Ideal.Quotient.mk _ x) =
      (1 : B ⧸ I) ⊗ₜ[B,Ideal.Quotient.mk I] x := by
  exact Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk (F.obj ⦋i⦌) I x

private def pdQuotientIso : Y ≅ K := quotientCochainIso Iₚ D

private theorem pdQuotientIso_inv_mk (i : ℕ) (x : PD i) :
    (pdQuotientIso N p P).inv.f i ((red i) x) = (1 : k₀) ⊗ₜ[S,π₀] x :=
  quotientCochainIso_inv_mk Iₚ D i x

private theorem pdQuotientIso_rep (i : ℕ) (x : PD i) (c : (K).homology i)
    (h : (K).homologyι i c = fibreProjection Iₚ D i x) :
    Represented Y i ((1 : k₀) ⊗ₜ[S,π₀] x)
      ((homologyMapIso (pdQuotientIso N p P).symm i).hom c) := by
  have hr : Represented K i ((red i) x) c := h.trans (fibreProjection_apply Iₚ D i x)
  have ht := hr.map (pdQuotientIso N p P).inv
  exact (pdQuotientIso_inv_mk N p P i x) ▸ ht

end

section
open Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimeComparison.HodgeTateCup
open scoped Simplicial

variable {T : Type} [CommRing T] (E : CosimplicialObject (CommAlgCat.{0} T))
local notation "K" => Functor.obj (affineCochains T) E
local notation "H" i:arg => ModuleCat.carrier (HomologicalComplex.homology K i)

-- The two endpoint evaluations agree on a zero-cocycle.
private theorem pd_cup_central_zero (n : ℕ) (a : H 0) (b : H n) :
    cup E (Nat.zero_add n) a b = cup E (Nat.add_zero n) b a := by
  obtain ⟨x,hx⟩ := representative E 0 a
  obtain ⟨y,hy⟩ := representative E n b
  have h := (homology_iff E 0 x).mp ⟨a,hx⟩
  have hface : (E.map (SimplexCategory.δ (0 : Fin 2))).hom x =
      (E.map (SimplexCategory.δ (1 : Fin 2))).hom x := by
    rw [diagonalDifferential_apply, Fin.sum_univ_two] at h
    simpa only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
      neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero] using h
  let θ : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe 0 (Fin.last n) (Fin.zero_le _)
  have l : SimplexCategory.δ (1 : Fin 2) ≫ θ =
      SimplexCategory.subinterval 0 0 (Nat.zero_le n) := by
    ext v : 3
    fin_cases v
    rfl
  have r : SimplexCategory.δ (0 : Fin 2) ≫ θ =
      SimplexCategory.subinterval n 0 (Nat.add_zero n).le := by
    ext v : 3
    fin_cases v
    apply Fin.ext
    change n = 0 + n
    exact (Nat.zero_add n).symm
  have hid : SimplexCategory.subinterval 0 n (Nat.zero_add n).le = 𝟙 ⦋n⦌ := by
    ext v : 3
    exact Fin.ext rfl
  have he : (E.map (SimplexCategory.subinterval 0 0 (Nat.zero_le n))).hom x =
      (E.map (SimplexCategory.subinterval n 0 (Nat.add_zero n).le)).hom x := by
    rw [← l, ← r, Functor.map_comp, Functor.map_comp]
    exact congrArg (E.map θ).hom hface.symm
  apply (ModuleCat.mono_iff_injective ((K).homologyι n)).mp inferInstance
  rw [cup_apply E _ _ _ x y hx hy, cup_apply E _ _ _ y x hy hx]
  unfold aw
  rw [hid, he]
  exact congrArg (project E n) (mul_comm _ _)

private theorem pd_cup_unit (u : H 0) (hu : (K).homologyι 0 u = project E 0 1)
    (n : ℕ) (a : H n) : cup E (Nat.zero_add n) u a = a := by
  obtain ⟨x,hx⟩ := representative E n a
  apply (ModuleCat.mono_iff_injective ((K).homologyι n)).mp inferInstance
  rw [cup_apply E _ _ _ 1 x hu hx, hx, aw, map_one, one_mul]
  have hid : SimplexCategory.subinterval 0 n (Nat.zero_add n).le = 𝟙 ⦋n⦌ := by
    ext v : 3
    exact Fin.ext rfl
  rw [hid, CategoryTheory.Functor.map_id]
  rfl

private theorem pd_weighted_cup (i j : ℕ) (a b : H 0) (x : H i) (y : H j) :
    cup E (rfl : i+j = i+j) (cup E (Nat.zero_add i) a x) (cup E (Nat.zero_add j) b y) =
      cup E (Nat.zero_add (i+j)) (cup E (rfl : 0+0 = 0) a b)
        (cup E (rfl : i+j = i+j) x y) := by
  rw [cup_assoc E (Nat.zero_add i) rfl rfl,
    ← cup_assoc E (Nat.add_zero i) (Nat.zero_add j) rfl,
    ← pd_cup_central_zero E i b x,
    cup_assoc E (Nat.zero_add i) rfl rfl,
    ← cup_assoc E (rfl : 0+0 = 0) (Nat.zero_add (i+j)) (Nat.zero_add (i+j))]

end

section
open Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimeComparison.HodgeTateCup
open Crystalline
open scoped Simplicial
attribute [local instance] pdScalars

private theorem pd_pow_congr {B T : Type} [CommRing B] [CommRing T] {J : Ideal B}
    (γ : DividedPowers J) (l : ℕ) (hl : l.Prime) (q : B →+* T)
    (hq : (l : T) = 0) (x y : B) (h : x-y ∈ J) :
    q (x^l) = q (y^l) := by
  have hf : (l.factorial : T) = 0 := by
    obtain ⟨m, hm⟩ := Nat.dvd_factorial hl.pos le_rfl
    rw [hm, Nat.cast_mul, hq, zero_mul]
  have hz : q (x-y) ^ l = 0 := by
    rw [← map_pow, ← γ.factorial_mul_dpow_eq_pow h, map_mul, map_natCast, hf, zero_mul]
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hl (q (x-y)) (q y)
  rw [← map_add, sub_add_cancel, hz, hq, zero_add, zero_mul, zero_mul, zero_mul, add_zero] at hu
  simpa only [map_pow] using hu

variable (N : Normalized G) (p : Nat.Primes) (P : Pair G)
local notation "S" => A ⧸ G.I
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation "D" => pdAlgebras N P
local notation "E" => D ⋙ cartierFibre Iₚ
local notation "K" => Functor.obj (affineCochains (S ⧸ Iₚ)) E
local notation "PD" i:arg => Crystalline.DividedPowerEnvelope.object (Presentation.pdEnvelope (presentation P.alg P.V i))
local notation "U" i:arg => presentation P.alg P.V i
local notation "Pol" i:arg => MvPolynomial (Fin (i+1) × P.V.val) S
local notation:max "inc" i:arg => IdealPair.Hom.toRingHom (Crystalline.DividedPowerEnvelope.algebraMap (Presentation.pdEnvelope (U i)))
local notation:max "red" i:arg => Ideal.Quotient.mk (Ideal.map (algebraMap S (PD i)) Iₚ)

private theorem pd_power_eq (i : ℕ) (g h : Pol i)
    (he : (U i).baseEval g = (U i).baseEval h) :
    (red i) ((inc i) g ^ p.val) = (red i) ((inc i) h ^ p.val) := by
  have hm : (inc i) g - (inc i) h ∈ (U i).pdEnvelope.object.ideal := by
    erw [← map_sub]
    apply (U i).pdEnvelope.algebraMap.ideal_comp
    apply Ideal.mem_map_of_mem
    exact RingHom.mem_ker.mpr (by erw [map_sub, he, sub_self])
  have hp : (p.val : PD i ⧸ Ideal.map (algebraMap S (PD i)) Iₚ) = 0 := by
    refine (map_natCast (red i) _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact Ideal.mem_span_singleton_self _
  exact pd_pow_congr (U i).pdEnvelope.object.dividedPowers p.val p.property (red i) hp _ _ hm

private theorem pd_sub_eval {i j : ℕ} (f : ⦋i⦌ ⟶ ⦋j⦌) (g : Pol i) :
    (U j).baseEval ((pdSub P f).reducedHom g) = (U i).baseEval g := by
  obtain ⟨a, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective g
  erw [Substitution.reducedHom_map, Presentation.baseEval_map, Presentation.baseEval_map]
  exact Pair.eval_substitute (𝟙 P) f a

private theorem pd_power_coface (i j : ℕ) (f : ⦋i⦌ ⟶ ⦋j⦌) (g : Pol i) :
    ((D).map f).hom ((inc i) g ^ p.val) =
      (inc j) ((pdSub P f).reducedHom g) ^ p.val := by
  change (pdSub P f).pdMap ((inc i) g ^ p.val) = _
  erw [map_pow]
  exact congrArg (· ^ p.val) (RingHom.congr_fun (pdSub P f).pdMap_comp_algebraMap g)

private theorem pd_power_cofaces_eq (g : Pol 0) :
    (red 1) (((D).map (SimplexCategory.δ (0 : Fin 2))).hom ((inc 0) g ^ p.val)) =
      (red 1) (((D).map (SimplexCategory.δ (1 : Fin 2))).hom ((inc 0) g ^ p.val)) := by
  have h := pd_power_eq p P 1 ((pdSub P (SimplexCategory.δ (0 : Fin 2))).reducedHom g)
    ((pdSub P (SimplexCategory.δ (1 : Fin 2))).reducedHom g)
    ((pd_sub_eval P _ g).trans (pd_sub_eval P _ g).symm)
  exact (congrArg (red 1) (pd_power_coface N p P 0 1 (SimplexCategory.δ 0) g)).trans
    (h.trans (congrArg (red 1) (pd_power_coface N p P 0 1 (SimplexCategory.δ 1) g)).symm)

private theorem pd_power_closed (g : Pol 0) :
    (red 1) (diagonalDifferential D 0 ((inc 0) g ^ p.val)) = 0 := by
  let x := (inc 0) g ^ p.val
  let a := ((D).map (SimplexCategory.δ (0 : Fin 2))).hom x
  let b := ((D).map (SimplexCategory.δ (1 : Fin 2))).hom x
  have h : diagonalDifferential D 0 x = a - b := by
    erw [diagonalDifferential_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
      ← sub_eq_add_neg]
    rfl
  exact (congrArg (red 1) h).trans ((map_sub (red 1) a b).trans
    (sub_eq_zero.mpr (pd_power_cofaces_eq N p P g)))

private theorem pd_power_class (g : Pol 0) :
    ∃ c : (K).homology 0, (K).homologyι 0 c = fibreProjection Iₚ D 0 ((inc 0) g ^ p.val) := by
  obtain ⟨c,hc⟩ := (mem_fibreHomology_iff Iₚ D 0 ((inc 0) g ^ p.val)).mpr
    (pd_power_closed N p P g)
  exact ⟨c, hc.trans (fibreProjection_apply Iₚ D 0 _).symm⟩

/-- A p-th power class is independent of the polynomial representing
the function, since the difference belongs to the PD ideal. -/
private theorem pd_functions_exist :
    ∃ α : P.alg.obj → (K).homology 0, ∀ g : Pol 0,
      (K).homologyι 0 (α ((U 0).baseEval g)) = fibreProjection Iₚ D 0 ((inc 0) g ^ p.val) := by
  have hs : Function.Surjective ((U 0).baseEval) := by
    intro z
    obtain ⟨g,hg⟩ := (U 0).eval_surjective z
    exact ⟨_, ((U 0).baseEval_map g).trans hg⟩
  choose c hc using pd_power_class N p P
  refine ⟨fun b => c (hs b).choose, fun g => ?_⟩
  refine (hc _).trans ?_
  erw [fibreProjection_apply, fibreProjection_apply]
  exact congrArg ((K).pOpcycles 0) (pd_power_eq p P 0 _ _ (hs ((U 0).baseEval g)).choose_spec)

private def pdFunctionValue : P.alg.obj → (K).homology 0 :=
  (pd_functions_exist N p P).choose

private theorem pdFunctionValue_spec (g : Pol 0) :
    (K).homologyι 0 (pdFunctionValue N p P ((U 0).baseEval g)) =
      fibreProjection Iₚ D 0 ((inc 0) g ^ p.val) :=
  (pd_functions_exist N p P).choose_spec g

end

section
open Masullo.ADIV.PrimeComparison
open scoped Simplicial TensorProduct ChangeOfRings
attribute [local instance] pdScalars Presentation.pdLimitAlgebra

-- Reduction of a factorial tower at a regular integer is computed
-- before taking the inverse limit.
private theorem factorial_completion_quotient {B T : Type} [CommRing B] [CommRing T]
    [Algebra B T] (F : System T) [Algebra B F.limit] (a : B) (g : T →ₐ[B] F.limit)
    (hg : g.toRingHom = F.of) (hr : IsLeftRegular (algebraMap B T a))
    (hs : F.Shrinks (algebraMap B T a)) :
    IsIso ((cartierFibre (Ideal.span {a})).map (CommAlgCat.ofHom g)) := by
  let I := Ideal.span {a}
  let t := algebraMap B T a
  let e := Ideal.quotEquivOfEq (show I.map (algebraMap B T) = Ideal.span {t} by
    rw [Ideal.map_span, Set.image_singleton])
  let f := Ideal.quotEquivOfEq (show I.map (algebraMap B F.limit) = Ideal.span {F.of t} by
    rw [Ideal.map_span, Set.image_singleton, ← g.commutes a, ← hg]
    rfl)
  let c := F.reduce t
  have hc : Function.Bijective c :=
    ⟨F.reduce_injective t hs, F.reduce_surjective t hr hs⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have he : ∀ x : T ⧸ I.map (algebraMap B T),
      ((cartierFibre I).map (CommAlgCat.ofHom g)).hom x = f.symm (c (e x)) := by
    intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [cartierFibre_map_mk, Ideal.quotEquivOfEq_mk]
    change _ = f.symm (Ideal.Quotient.mk _ (F.of z))
    exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hg z)
  have h := f.symm.bijective.comp (hc.comp e.bijective)
  refine ⟨fun x y hxy => h.1 ((he x).symm.trans (hxy.trans (he y))), ?_⟩
  intro y
  obtain ⟨x,hx⟩ := h.2 y
  exact ⟨x,(he x).trans hx⟩

private theorem degree_one_degeneracy_zero {B : Type} [CommRing B]
    (E : CosimplicialObject (CommAlgCat.{0} B)) (a : B)
    (ha : IsSMulRegular (E.obj ⦋0⦌) a) (x : E.obj ⦋0⦌) (y : E.obj ⦋1⦌)
    (hy : diagonalDifferential E 0 x = a • y) :
    (E.map (SimplexCategory.σ (0 : Fin 1))).hom y = 0 := by
  let σ := SimplexCategory.σ (0 : Fin 1)
  apply ha
  have h := congrArg (E.map σ).hom hy
  rw [diagonalDifferential_apply, Fin.sum_univ_two] at h
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
    neg_one_zsmul, map_add, map_neg] at h
  have he₀ : E.map (SimplexCategory.δ (0 : Fin 2)) ≫ E.map σ = 𝟙 _ := by
    rw [← Functor.map_comp, show SimplexCategory.δ (0 : Fin 2) ≫ σ = 𝟙 ⦋0⦌ from
      SimplexCategory.δ_comp_σ_self (i := (0 : Fin 1)), E.map_id]
  have he₁ : E.map (SimplexCategory.δ (1 : Fin 2)) ≫ E.map σ = 𝟙 _ := by
    rw [← Functor.map_comp, show SimplexCategory.δ (1 : Fin 2) ≫ σ = 𝟙 ⦋0⦌ from
      SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 1)), E.map_id]
  have h₀ : (E.map σ).hom ((E.map (SimplexCategory.δ (0 : Fin 2))).hom x) = x :=
    ConcreteCategory.congr_hom he₀ x
  have h₁ : (E.map σ).hom ((E.map (SimplexCategory.δ (1 : Fin 2))).hom x) = x :=
    ConcreteCategory.congr_hom he₁ x
  rw [h₀, h₁, add_neg_cancel] at h
  have hs := (E.map σ).hom.toLinearMap.map_smul a y
  exact (hs.symm.trans h.symm).trans (smul_zero a).symm

variable (N : Normalized G) (p : Nat.Primes) (P : Pair G)
local notation "S" => A ⧸ G.I
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation "D" => pdAlgebras N P
local notation "K" => Functor.obj (affineCochains (S ⧸ Iₚ)) (D ⋙ cartierFibre Iₚ)
local notation "U" i:arg => presentation P.alg P.V i
local notation "PD" i:arg => Crystalline.DividedPowerEnvelope.object (Presentation.pdEnvelope (U i))

private def pdCompletedPresentation : Chapter2.Presentation S where
  R := ⟨P.alg.obj,P.alg.property⟩
  V := P.V.val
  generates := by
    intro x
    obtain ⟨g,hg⟩ := (U 0).eval_surjective x
    refine ⟨MvPolynomial.rename Prod.snd (MvPolynomial.map (Ideal.Quotient.mk G.I) g), ?_⟩
    exact (MvPolynomial.eval₂Hom_rename _ _ _ _).trans ((U 0).baseEval_map g |>.trans hg)

local notation "V" => pdCompletedPresentation P
local notation "F" => Chapter2.FactorialNerve.diagram G
local notation "C" => Functor.obj F V
local notation "T" a:arg => Chapter2.FactorialNerve.term (G := G) V a

private def pdCompletionTerm (a : SimplexCategory) :
    (D).obj a ⟶ T a := by
  refine CommAlgCat.ofHom { (U a.len).pdLevels.of with commutes' := ?_ }
  intro s
  rfl

private theorem pdCompletionTerm_natural {a b : SimplexCategory} (f : a ⟶ b) :
    (D).map f ≫ pdCompletionTerm N P b =
      pdCompletionTerm N P a ≫ CommAlgCat.ofHom
        (Chapter2.FactorialNerve.substitution (G := G) (𝟙 V) f).pdLimitMap := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (U b.len).pdLevels.of ((pdSub P f).pdMap x) =
    (pdSub P f).pdLimitMap ((U a.len).pdLevels.of x)
  exact ((U a.len).pdLevels.map_of (U b.len).pdLevels (pdSub P f).pdMap id monotone_id
    (fun n => pd_le (pdSub P f).pdMap_isDPMorphism n) x).symm

private def pdCompletion : D ⟶ C where
  app a := pdCompletionTerm N P a ≫ (Chapter2.FactorialNerve.coord (G := G) V a).inv
  naturality {a b} f := by
    have h := Chapter2.FactorialNerve.coord_map (G := G) (𝟙 V) f
    rw [(F).map_id, NatTrans.id_app, Category.id_comp] at h
    apply (cancel_mono (Chapter2.FactorialNerve.coord (G := G) V b).hom).mp
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h, Category.assoc,
      ← Category.assoc (Chapter2.FactorialNerve.coord (G := G) V a).inv,
      Iso.inv_hom_id, Category.id_comp, pdCompletionTerm_natural]

include N in
private theorem pdCompletionTerm_regular (a : SimplexCategory) :
    IsSMulRegular (T a) (p.val : S) := by
  let R := PD a.len
  have hflat : Module.Flat ℤ R := (PrimeReduction.presentation_flat (U a.len) N).1
  have hreg : IsLeftRegular (p.val : R) := isLeftRegular_natCast.mpr fun _ _ hxy =>
    (Module.Flat.isSMulRegular_of_isRegular (M := R)
      (IsRegular.of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero)))
      (by simpa only [natCast_zsmul] using hxy)
  let sys : System R := ⟨(U a.len).pdEnvelope.object.dividedPowers.pdFiltration,
    (U a.len).pdEnvelope.object.dividedPowers.pdFiltration_antitone⟩
  have h := sys.factorial.regular (p.val : R) hreg (sys.factorial_shrinks p.val p.property.pos)
  rw [map_natCast] at h
  have hr : IsLeftRegular (p.val : (U a.len).pdLevels.limit) := h
  let := (U a.len).pdLimitAlgebra
  have hsmul : IsSMulRegular ((U a.len).pdLevels.limit) (p.val : S) := by
    intro x y hxy
    apply hr
    simpa only [Algebra.smul_def, map_natCast] using hxy
  exact hsmul

include N in
private theorem pdCompletion_regular (a : SimplexCategory) :
    IsSMulRegular ((C).obj a) (p.val : S) := by
  let e := CommAlgCat.algEquivOfIso (Chapter2.FactorialNerve.coord (G := G) V a)
  exact (e.toLinearEquiv.isSMulRegular_congr _).mpr (pdCompletionTerm_regular N p P a)

include N in
private theorem pdCompletionTerm_reduced_iso (a : SimplexCategory) :
    IsIso ((cartierFibre Iₚ).map (pdCompletionTerm N P a)) := by
  let R := PD a.len
  have hflat : Module.Flat ℤ R := (PrimeReduction.presentation_flat (U a.len) N).1
  have hreg : IsLeftRegular (p.val : R) := isLeftRegular_natCast.mpr fun _ _ hxy =>
    (Module.Flat.isSMulRegular_of_isRegular (M := R)
      (IsRegular.of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero)))
      (by simpa only [natCast_zsmul] using hxy)
  let sys : System R := ⟨(U a.len).pdEnvelope.object.dividedPowers.pdFiltration,
    (U a.len).pdEnvelope.object.dividedPowers.pdFiltration_antitone⟩
  let := (U a.len).pdLimitAlgebra
  let g : R →ₐ[S] (U a.len).pdLevels.limit := (pdCompletionTerm N P a).hom
  exact factorial_completion_quotient (U a.len).pdLevels (p.val : S) g rfl
    (by rw [map_natCast]; exact hreg)
    (by rw [map_natCast]; exact sys.factorial_shrinks p.val p.property.pos)

private theorem pdCompletion_reduced_iso :
    IsIso (Functor.whiskerRight (pdCompletion N P) (cartierFibre Iₚ)) := by
  have h (a : SimplexCategory) :
      IsIso ((Functor.whiskerRight (pdCompletion N P) (cartierFibre Iₚ)).app a) := by
    have := pdCompletionTerm_reduced_iso N p P a
    change IsIso ((cartierFibre Iₚ).map (pdCompletionTerm N P a ≫
      (Chapter2.FactorialNerve.coord (G := G) V a).inv))
    rw [Functor.map_comp]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

local notation "k₀" => S ⧸ Iₚ
local notation "q" => Ideal.Quotient.mk Iₚ
local notation "Ω" => KaehlerDifferential.deRhamComplex S P.alg.obj
local notation "Ext" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℕ)
local notation "L" => Functor.obj Ext Ω

private theorem deRham_prime_regular {B R : Type} [CommRing B] [CommRing R]
    [Algebra B R] [Algebra.Smooth B R] [Module.Flat ℤ B] (p : Nat.Primes) (i : ℕ) :
    IsSMulRegular ((KaehlerDifferential.deRhamComplex B R).X i) (p.val : B) := by
  have hp : IsLeftRegular (p.val : B) := isLeftRegular_natCast.mpr fun _ _ hxy =>
    (Module.Flat.isSMulRegular_of_isRegular (M := B)
      (IsRegular.of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero)))
      (by simpa only [natCast_zsmul] using hxy)
  have : Module.Projective R (⋀[R]^i (KaehlerDifferential B R)) :=
    exteriorPower.instProjective i
  have : Module.Flat R (⋀[R]^i (KaehlerDifferential B R)) := Module.Flat.of_projective
  have : Module.Flat B (⋀[R]^i (KaehlerDifferential B R)) := Module.Flat.trans B R _
  have h : IsSMulRegular (⋀[R]^i (KaehlerDifferential B R)) (p.val : B) :=
    Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp hp)
  exact h

-- Use the scalar reduction comparison on the integral extension by zero.
private theorem quasiIso_mod_of_regular {B : Type} [CommRing B] (t : B)
    {X₀ X₁ : CochainComplex (ModuleCat.{0} B) ℕ} (g : X₀ ⟶ X₁) [QuasiIso g]
    (hK : ∀ n, IsSMulRegular (X₀.X n) t) (hL : ∀ n, IsSMulRegular (X₁.X n) t) :
    QuasiIso (((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {t}))).mapHomologicalComplex
      (.up ℕ)).map g) := by
  let emb := ComplexShape.embeddingUpNat
  let ext := ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {t}))
  have reg (X : CochainComplex (ModuleCat.{0} B) ℕ)
      (h : ∀ n, IsSMulRegular (X.X n) t) (i : ℤ) :
      IsSMulRegular ((X.extend emb).X i) t := by
    by_cases hi : ∃ n, emb.f n = i
    · obtain ⟨n,hn⟩ := hi
      exact ((X.extendXIso emb hn).toLinearEquiv.isSMulRegular_congr _).mpr (h n)
    · have : Subsingleton ((X.extend emb).X i) := ModuleCat.isZero_iff_subsingleton.mp
        (X.isZero_extend_X emb i (fun n e => hi ⟨n,e⟩))
      exact fun _ _ _ => Subsingleton.elim _ _
  have := (quasiIso_extendMap_iff g emb).mpr inferInstance
  have h := quasiIso_extendScalars_of_regular (Ideal.span {t}) t rfl
    (extendMap g emb) (reg X₀ hK) (reg X₁ hL)
  let e := fun X => mapHomologicalComplexExtendIso ext X emb
  exact (quasiIso_extendMap_iff _ emb).mp
    ((quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e X₀).symm (e X₁).symm
      (mapHomologicalComplexExtendIso_inv_naturality ext X₀ g emb).symm)).mp h)

include N in
private theorem pdToForms_completed_quasi :
    QuasiIso ((Ext).map (Chapter2.FactorialNerve.toForms (G := G) V)) := by
  have : QuasiIso (Chapter2.FactorialNerve.toForms (G := G) V) :=
    Chapter2.FactorialNerve.toForms_quasiIso V
  have : Module.Flat ℤ S := N.flat
  have : Algebra.Smooth S P.alg.obj := P.alg.property
  exact quasiIso_mod_of_regular (p.val : S) (Chapter2.FactorialNerve.toForms (G := G) V)
    (fun i => pdCompletion_regular N p P ⦋i⦌)
    (fun i => deRham_prime_regular (B := S) (R := P.alg.obj) p i)

private def pdToForms : K ⟶ L :=
  (affineCochains k₀).map (Functor.whiskerRight (pdCompletion N P) (cartierFibre Iₚ)) ≫
    (quotientCochainIso Iₚ C).inv ≫
      (Ext).map (Chapter2.FactorialNerve.toForms (G := G) V)

/-- Paper: Complete Theorem II.3.1.3.1, p. 175 (crystalline comparison step).
The integral PD diagonal modulo p has the same cohomology as the reduced
ordinary de Rham complex, using the factorial-completed comparison from
Theorem II.2.3.2.1. -/
private theorem pdToForms_quasi : QuasiIso (pdToForms N p P) := by
  have := pdCompletion_reduced_iso N p P
  have := pdToForms_completed_quasi N p P
  have h₁ : IsIso ((affineCochains k₀).map
      (Functor.whiskerRight (pdCompletion N P) (cartierFibre Iₚ))) := inferInstance
  unfold pdToForms
  exact quasiIso_comp _ _ (hφ := inferInstance)
    (hφ' := quasiIso_comp _ _ (hφ := inferInstance) (hφ' := pdToForms_completed_quasi N p P))

private def pdIntegralForms : (affineCochains S).obj D ⟶ Ω :=
  (affineCochains S).map (pdCompletion N P) ≫ Chapter2.FactorialNerve.toForms (G := G) V

private theorem pdToForms_mk (i : ℕ) (x : PD i) :
    (pdToForms N p P).f i (Ideal.Quotient.mk _ x) =
      (1 : k₀) ⊗ₜ[S,q] (pdIntegralForms N P).f i x := by
  let y := ((pdCompletion N P).app ⦋i⦌).hom x
  have h₁ : ((Functor.whiskerRight (pdCompletion N P) (cartierFibre Iₚ)).app ⦋i⦌).hom
      (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y := cartierFibre_map_mk _ _ _
  have h₂ := quotientCochainIso_inv_mk Iₚ C i y
  have h₃ := ModuleCat.ExtendScalars.map_tmul q
    ((Chapter2.FactorialNerve.toForms (G := G) V).f i) 1 y
  exact (congrArg (((Ext).map (Chapter2.FactorialNerve.toForms (G := G) V)).f i)
    ((congrArg ((quotientCochainIso Iₚ C).inv.f i) h₁).trans h₂)).trans h₃


open Masullo.ADIV.PrimeComparison.HodgeTateCup
open Chapter2.FactorialNerve
open KaehlerDifferential

private theorem pdCoordinates_of (i : ℕ) (x : PD i) :
    coordinates V i (((pdCompletion N P).app ⦋i⦌).hom x) = (U i).pdLevels.of x :=
  ConcreteCategory.congr_hom (coord (G := G) V ⦋i⦌).inv_hom_id ((U i).pdLevels.of x)

private theorem pdIntegralForms_function (g : MvPolynomial (Fin 1 × P.V.val) S) :
    (pdIntegralForms N P).f 0 ((U 0).pdEnvelope.algebraMap.toRingHom g) =
      (U 0).baseEval g • exteriorPower.ιMulti P.alg.obj 0 Fin.elim0 := by
  let e := exteriorPower.zeroEquiv P.alg.obj (KaehlerDifferential S P.alg.obj)
  let x := (U 0).pdEnvelope.algebraMap.toRingHom g
  let y := ((pdCompletion N P).app ⦋0⦌).hom x
  apply e.injective
  change e ((toForms V).f 0 y) = e _
  have h := pdCoordinates_of N P 0 x
  have hrep : Represents V ((U 0).pdLevels.of x) g := rfl
  have haug := aug_apply V ((U 0).pdLevels.of x) g hrep
  refine (congrArg e (toForms_apply V 0 y)).trans ?_
  refine (congrArg (fun z => e (value V 0 z)) h).trans ?_
  refine (value_zero V _).trans (haug.trans ?_)
  symm
  erw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  rfl

private theorem pdIntegralForms_d (i : ℕ) (x : PD i) :
    (pdIntegralForms N P).f (i+1) (diagonalDifferential D i x) =
      (Ω).d i (i+1) ((pdIntegralForms N P).f i x) := by
  exact (congrArg ((pdIntegralForms N P).f (i+1))
    (affineCochains_d_apply D i x).symm).trans
      (ConcreteCategory.congr_hom ((pdIntegralForms N P).comm i (i+1)) x).symm

-- The ordered map is multiplicative on normalized front factors.
private theorem pdIntegralForms_product {i j n : ℕ} (h : i+j = n) (x : PD i) (y : PD j)
    (hx : IsNormal V i (coordinates V i (((pdCompletion N P).app ⦋i⦌).hom x))) :
    (pdIntegralForms N P).f n (aw D h x y) =
      Chapter2.wedgeForms P.alg.obj h ((pdIntegralForms N P).f i x)
        ((pdIntegralForms N P).f j y) := by
  subst n
  let α := pdCompletion N P
  let x' := (α.app ⦋i⦌).hom x
  let y' := (α.app ⦋j⦌).hom y
  change (toForms V).f (i+j) ((α.app ⦋i+j⦌).hom (aw D rfl x y)) = _
  exact (congrArg ((toForms V).f (i+j)) (aw_natural D α rfl x y)).trans
    (toForms_mul V i j x' y' hx)

private theorem pdIntegralForms_beta_normal (x : PD 0) (y : PD 1)
    (hy : diagonalDifferential D 0 x = (p.val : S) • y) :
    IsNormal V 1 (coordinates V 1 (((pdCompletion N P).app ⦋1⦌).hom y)) := by
  let σ := SimplexCategory.σ (0 : Fin 1)
  have h : ((D).map σ).hom y = 0 :=
    degree_one_degeneracy_zero D (p.val : S) (pd_algebra_regular N p P ⦋0⦌) x y hy
  let α := pdCompletion N P
  rw [IsNormal]
  intro j
  obtain rfl : j = 0 := Fin.eq_zero j
  have hn : ((C).map σ).hom ((α.app ⦋1⦌).hom y) = 0 :=
    (ConcreteCategory.congr_hom (α.naturality σ) y).symm.trans
      ((congrArg (α.app ⦋0⦌).hom h).trans (map_zero _))
  exact (simplex_coord V σ ((α.app ⦋1⦌).hom y)).symm.trans
    ((congrArg (coordinates V 0) hn).trans (map_zero _))


private theorem deRham_d_power {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]
    (l : ℕ) (b : Q) :
    (deRhamComplex B Q).d 0 1
      (b^l • exteriorPower.ιMulti Q 0 Fin.elim0) =
      (l : B) • exteriorPower.ιMulti Q 1 (fun _ => b^(l-1) • KaehlerDifferential.D B Q b) := by
  have h := deRhamComplex_d_smul_ιMulti_D (A := B) 0 (fun _ : Fin 1 => b^l)
  have he : (fun i : Fin 0 => KaehlerDifferential.D B Q ((fun _ : Fin 1 => b^l) i.succ)) =
      Fin.elim0 := Subsingleton.elim _ _
  rw [he] at h
  refine h.trans ?_
  simp only [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul Q, AlternatingMap.map_smul_univ,
    Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  exact (congrArg (fun z : Q => z • (b^(l-1) • exteriorPower.ιMulti Q 1
    (fun _ => KaehlerDifferential.D B Q b)))
      (map_natCast (algebraMap B Q) l).symm).trans (algebraMap_smul Q (l : B) _)

local notation "θ" => pdFunctionValue N p P
local notation:max "β" i:arg => fibreBockstein Iₚ D (p.val : S) rfl (pd_algebra_regular N p P) i
local notation:max "proj" i:arg => fibreProjection Iₚ D i
local notation "Alg" => P.alg.obj
local notation "E" => D ⋙ cartierFibre Iₚ

private theorem pdFunction_integral (b : Alg) :
    ∃ x : PD 0, (K).homologyι 0 ((θ) b) = proj 0 x ∧
      (pdIntegralForms N P).f 0 x = b^p.val • exteriorPower.ιMulti Alg 0 Fin.elim0 := by
  obtain ⟨g,hg⟩ := (U 0).eval_surjective b
  let f := MvPolynomial.map (Ideal.Quotient.mk G.I) g
  have hf : (U 0).baseEval f = b := ((U 0).baseEval_map g).trans hg
  let x := (U 0).pdEnvelope.algebraMap.toRingHom f ^ p.val
  refine ⟨x, ?_, ?_⟩
  · rw [← hf]
    exact pdFunctionValue_spec N p P f
  · have h := pdIntegralForms_function N P (f^p.val)
    have h₁ : (U 0).pdEnvelope.algebraMap.toRingHom (f^p.val) = x := map_pow _ _ _
    have h₂ : (U 0).baseEval (f^p.val) = b^p.val :=
      (map_pow _ _ _).trans (congrArg (· ^ p.val) hf)
    rw [h₁, h₂] at h
    exact h

private theorem pdBeta_integral (b : Alg) :
    ∃ y : PD 1, (K).homologyι 1 ((β 0) ((θ) b)) = proj 1 y ∧
      IsNormal V 1 (coordinates V 1 (((pdCompletion N P).app ⦋1⦌).hom y)) ∧
      (pdIntegralForms N P).f 1 y =
        exteriorPower.ιMulti Alg 1 (fun _ => b^(p.val-1) • KaehlerDifferential.D S Alg b) := by
  obtain ⟨x,hx,hf⟩ := pdFunction_integral N p P b
  obtain ⟨y,hy,_,hc⟩ := fibreBockstein_mod_square Iₚ D (p.val : S) rfl
    (pd_algebra_regular N p P) 0 ((θ) b) x hx
  refine ⟨y,hc,pdIntegralForms_beta_normal N p P x y hy,?_⟩
  have hd := pdIntegralForms_d N P 0 x
  erw [hy, map_smul, hf] at hd
  have : Module.Flat ℤ S := N.flat
  have : Algebra.Smooth S Alg := P.alg.property
  exact deRham_prime_regular (B := S) (R := Alg) p 1
    (hd.trans (deRham_d_power (B := S) p.val b))

private theorem pdSymbol_integral (i : ℕ) (v : Fin i → Alg) :
    ∃ x : PD i, (K).homologyι i (products E ((θ) 1) i (fun k => (β 0) ((θ) (v k)))) =
      proj i x ∧ (pdIntegralForms N P).f i x =
        exteriorPower.ιMulti Alg i (fun k => v k ^ (p.val-1) • KaehlerDifferential.D S Alg (v k)) := by
  induction i with
  | zero =>
    obtain ⟨x,hx,hf⟩ := pdFunction_integral N p P 1
    refine ⟨x,hx,?_⟩
    exact hf.trans ((congrArg (fun z : Alg => z • exteriorPower.ιMulti Alg 0 Fin.elim0)
      (one_pow p.val)).trans ((one_smul _ _).trans
        (congrArg (exteriorPower.ιMulti Alg 0) (Subsingleton.elim _ _))))
  | succ i ih =>
    obtain ⟨x,hx,hxn,hxf⟩ := pdBeta_integral N p P (v 0)
    obtain ⟨y,hy,hyf⟩ := ih (Fin.tail v)
    let h : 1+i = i+1 := Nat.add_comm 1 i
    refine ⟨aw D h x y, ?_, ?_⟩
    · rw [products_succ]
      exact fibre_cup_apply Iₚ D h _ _ _ _ hx hy
    · rw [pdIntegralForms_product N P h x y hxn, hxf, hyf]
      apply Subtype.ext
      change (exteriorPower.degCongr h (exteriorPower.wedgeMul 1 i _ _)).val = _
      rw [exteriorPower.coe_degCongr, exteriorPower.wedgeMul_apply_coe]
      simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
        ExteriorAlgebra.ιMulti_zero_apply, mul_one, Fin.tail_def, Matrix.vecTail]
      rfl

private theorem pdOrdered_integral (i : ℕ) (b : Alg) (v : Fin i → Alg) :
    ∃ x : PD i, (K).homologyι i (cup E (Nat.zero_add i) ((θ) b)
      (products E ((θ) 1) i (fun k => (β 0) ((θ) (v k))))) = proj i x ∧
      (pdIntegralForms N P).f i x = b^p.val •
        exteriorPower.ιMulti Alg i (fun k => v k ^ (p.val-1) • KaehlerDifferential.D S Alg (v k)) := by
  obtain ⟨x,hx,hxf⟩ := pdFunction_integral N p P b
  obtain ⟨y,hy,hyf⟩ := pdSymbol_integral N p P i v
  refine ⟨aw D (Nat.zero_add i) x y,
    fibre_cup_apply Iₚ D (Nat.zero_add i) _ _ _ _ hx hy, ?_⟩
  rw [pdIntegralForms_product N P (Nat.zero_add i) x y trivial, hxf, hyf]
  apply Subtype.ext
  change (exteriorPower.degCongr (Nat.zero_add i) (exteriorPower.wedgeMul 0 i _ _)).val = _
  erw [exteriorPower.coe_degCongr, exteriorPower.wedgeMul_apply_coe, Submodule.coe_smul,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply, smul_mul_assoc, one_mul]
  rfl

/-- The reduced crystalline comparison carries the product of the
Frobenius function class and the ordered Bocksteins to the corresponding
classical Cartier wedge. -/
private theorem pdToForms_ordered (i : ℕ) (b : Alg) (v : Fin i → Alg) :
    Represented L i ((1 : k₀) ⊗ₜ[S,q] (b^p.val •
      exteriorPower.ιMulti Alg i (fun k => v k ^ (p.val-1) • KaehlerDifferential.D S Alg (v k))))
      (homologyMap (pdToForms N p P) i (cup E (Nat.zero_add i) ((θ) b)
        (products E ((θ) 1) i (fun k => (β 0) ((θ) (v k)))))) := by
  obtain ⟨x,hx,hxf⟩ := pdOrdered_integral N p P i b v
  have h : Represented K i (Ideal.Quotient.mk _ x) _ :=
    hx.trans (fibreProjection_apply Iₚ D i x)
  have h' := h.map (pdToForms N p P)
  erw [pdToForms_mk N p P i x, hxf] at h'
  exact h'


end

section
open scoped TensorProduct ChangeOfRings
open KaehlerDifferential
attribute [local instance] pdScalars
variable (N : Normalized G) (p : Nat.Primes) (P : Pair G)
local notation "S" => A ⧸ G.I
local notation "W" => Functor.obj (alternatingCofaceMapComplex (ModuleCat (A ⧸ G.I))) (pdDiagram N P)
local notation "Ω₀" => deRhamComplex (A ⧸ G.I) P.alg.obj
local notation "U₀" => presentation P.alg P.V 0

/-- Representatives of inverse Cartier in the integral PD envelopes.
Functions are arbitrary lifts of p-th powers. A differential is represented
by the alternating differential divided by p, and multiplication by cup. -/
private inductive PDExpression : ∀ i : ℕ, ↥((Ω₀).X i) →
    (presentation P.alg P.V i).pdEnvelope.object → Prop where
| function : ∀ (g : MvPolynomial (Fin 1 × P.V.val) S) (x : (U₀).pdEnvelope.object)
      (_hx : (p.val : (U₀).pdEnvelope.object) ∣ x - (U₀).pdEnvelope.algebraMap.toRingHom g ^ p.val),
      PDExpression 0 ((U₀).baseEval g • exteriorPower.ιMulti P.alg.obj 0 Fin.elim0) x
| differential : ∀ {i : ℕ} {ω : (Ω₀).X i} {x : (presentation P.alg P.V i).pdEnvelope.object} (_hx : PDExpression i ω x)
      (y : (presentation P.alg P.V (i+1)).pdEnvelope.object)
      (_hy : (p.val : S) • y = (W).d i (i+1) x),
      PDExpression (i+1) ((Ω₀).d i (i+1) ω) y
| wedge : ∀ {i j : ℕ} {ω : (Ω₀).X i} {η : (Ω₀).X j} {ζ : (Ω₀).X (i+j)}
      {x : (presentation P.alg P.V i).pdEnvelope.object} {y : (presentation P.alg P.V j).pdEnvelope.object}
      (_hx : PDExpression i ω x) (_hy : PDExpression j η y) (_hz : ζ.val = ω.val * η.val),
      PDExpression (i+j) ζ ((pdSub P (front i j)).pdMap x * (pdSub P (back i j)).pdMap y)

private theorem adams_pow {T : Type} [CommRing T] (f : A →+* T) (hp : (p.val : T) = 0)
    (a : A) : f (G.psi p.val p.property.ne_zero a) = f a ^ p.val := by
  rw [Prism.psi_apply, ADIV.adams_eq_pow_add_delta _ G.special, map_add, map_mul, map_pow,
    map_natCast, hp, zero_mul, add_zero]

private theorem poly_adams_pow {σ T : Type} [CommRing T] (f : MvPolynomial σ A →+* T)
    (hp : (p.val : T) = 0) (a : MvPolynomial σ A) :
    f (polyPsi G σ p.val p.property.ne_zero a) = f a ^ p.val := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, polyPsi_C]
    exact adams_pow (G := G) p (f.comp (algebraMap A _)) hp c
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := exists_add_pow_prime_eq p.property (f a) (f b)
    rw [map_add, map_add, ha, hb, map_add, hu, hp, zero_mul, zero_mul, zero_mul, add_zero]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha, polyPsi_X, map_pow, map_mul, mul_pow]

private theorem pd_function (k : Choice) (f : MvPolynomial (Fin 1 × P.V.val) A) :
    PDExpression N p P 0 ((U₀).eval f • exteriorPower.ιMulti P.alg.obj 0 Fin.elim0)
      (pdValue N k P 0 (algebraMap _ (adams N _ k (U₀).K)
        (polyPsi G _ p.val p.property.ne_zero f))) := by
  rw [← (U₀).baseEval_map f]
  apply PDExpression.function
  change _ ∣ (reduceAt N k P (.mk 0)).hom _ - _
  rw [(reduceAt N k P (.mk 0)).base]
  let q := Ideal.Quotient.mk (Ideal.span {(p.val : (U₀).pdEnvelope.object)})
  let a := (U₀).pdEnvelope.algebraMap.toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk G.I))
  have hp : (p.val : (U₀).pdEnvelope.object ⧸ Ideal.span {(p.val : (U₀).pdEnvelope.object)}) = 0 :=
    (map_natCast q p.val).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, map_pow, sub_eq_zero]
  exact poly_adams_pow (G := G) p (q.comp a) hp f

variable (k : Choice) (M : Submonoid (A ⧸ G.J (primeOrder p).val))
local notation "n" => primeOrder p
local notation "D₀" => Coeff (primeOrder p) M
local notation "F" => fractionNerve N k P
local notation "O" => Functor.obj (forms (primeOrder p) M) (Pair.alg P)
local notation "f" => adamsResidue (primeOrder p) M

private theorem pd_expressions :
    ∃ a : ∀ i, (ModuleCat.extendScalars f).obj ((Ω₀).X i) ≅ (O).X i,
      ∀ i ω x, Symbol n M N k P i ω x →
        ∃ w : (Ω₀).X i, (a i).hom ((1 : D₀) ⊗ₜ[S,f] w) = ω ∧
          PDExpression N p P i w (pdValue N k P i (cochainValue (F) i x.val)) := by
  obtain ⟨a, ha, hw, hd⟩ := form_change (L := P.alg.obj) (U := D₀ ⊗[S] P.alg.obj)
    (adamsResidue n M) AlgEquiv.refl
  refine ⟨a, ?_⟩
  intro i ω x hx
  induction hx with
  | function g x hx =>
    rw [hx]
    exact ⟨_, ha ((U₀).eval g), pd_function N p P k g⟩
  | @differential i ω x hx y hy ih =>
    obtain ⟨v, rfl, hv⟩ := ih
    refine ⟨_, hd i v, .differential hv _ ?_⟩
    rw [← pdValue_scalar N k p P, ← map_smul, hy, pdValue_d]
  | @wedge i j ω η ζ x y hx hy hz ih ih' =>
    obtain ⟨v, rfl, hv⟩ := ih
    obtain ⟨w, rfl, hw'⟩ := ih'
    let z : (Ω₀).X (i+j) := ⟨v.val * w.val, SetLike.mul_mem_graded v.property w.property⟩
    refine ⟨z, Subtype.ext ((hw i j v w z rfl).trans hz.symm), ?_⟩
    rw [cycleProduct_value, map_mul, pdValue_map, pdValue_map]
    exact .wedge hv hw' rfl

local notation "k₀" => S ⧸ Ideal.span (Singleton.singleton ((p : ℕ) : S))
local notation "π₀" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton ((p : ℕ) : S)))

private def residueFrob : S →+* k₀ where
  toFun x := (π₀ x) ^ p.val
  map_one' := by rw [map_one, one_pow]
  map_mul' x y := by rw [map_mul, mul_pow]
  map_zero' := by rw [map_zero, zero_pow p.property.ne_zero]
  map_add' x y := by
    obtain ⟨u,hu⟩ := exists_add_pow_prime_eq p.property (π₀ x) (π₀ y)
    have hp : (p.val : k₀) = 0 := (map_natCast (π₀) _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    rw [map_add, hu, hp, zero_mul, zero_mul, zero_mul, add_zero]

end

section
open Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimeComparison.HodgeTateCup
open scoped Simplicial TensorProduct ChangeOfRings
open KaehlerDifferential Crystalline
attribute [local instance] pdScalars

variable (N : Normalized G) (p : Nat.Primes) (P : Pair G)
local notation "S" => A ⧸ G.I
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation "k₀" => S ⧸ Iₚ
local notation "D" => pdAlgebras N P
local notation "E" => D ⋙ cartierFibre Iₚ
local notation "K" => Functor.obj (affineCochains k₀) E
local notation "H" n:arg => ModuleCat.carrier (HomologicalComplex.homology K n)
local notation "Ω" => deRhamComplex S P.alg.obj
local notation "r" => residueFrob (G := G) p
local notation "L" => P.alg.obj
local notation "U₀" => presentation P.alg P.V 0
local notation:max "β" n:arg => fibreBockstein Iₚ D (p.val : S) rfl (pd_algebra_regular N p P) n
local notation:max "proj" n:arg => fibreProjection Iₚ D n

private def pdWord (i : ℕ) (b : L) (v : Fin i → L) : (Ω).X i :=
  b • exteriorPower.ιMulti L i (fun k => KaehlerDifferential.D S L (v k))

private theorem pdWord_d (i : ℕ) (b : L) (v : Fin i → L) :
    (Ω).d i (i+1) (pdWord P i b v) = pdWord P (i+1) 1 (Fin.cons b v) := by
  have h := KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := S) i (Fin.cons b v)
  simpa only [pdWord, Fin.cons_zero, Fin.cons_succ, one_smul] using h

private theorem pdWord_wedge (i j : ℕ) (b c : L) (v : Fin i → L) (w : Fin j → L) :
    exteriorPower.wedge L (KaehlerDifferential S L) i j (pdWord P i b v) (pdWord P j c w) =
      pdWord P (i+j) (b*c) (Fin.append v w) := by
  erw [pdWord, pdWord, pdWord, LinearMap.map_smul₂, map_smul, smul_smul,
    exteriorPower.wedge_ιMulti]
  congr 1
  apply congrArg (exteriorPower.ιMulti L (i+j))
  funext k
  cases k using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]

private abbrev CartierIsos := ∀ i : ℕ, (ModuleCat.extendScalars r).obj ((Ω).X i) ≅ HomologicalComplex.homology K i

private def pdClass (e : CartierIsos N p P) (i : ℕ) :
    (Ω).X i →ₛₗ[r] H i where
  toFun w := (e i).hom ((1 : k₀) ⊗ₜ[S,r] w)
  map_add' x y := by
    let η := (ModuleCat.extendRestrictScalarsAdj r).unit.app ((Ω).X i)
    exact (congrArg (e i).hom (η.hom.map_add x y)).trans ((e i).hom.hom.map_add _ _)
  map_smul' s x := by
    let η := (ModuleCat.extendRestrictScalarsAdj r).unit.app ((Ω).X i)
    exact (congrArg (e i).hom (η.hom.map_smul s x)).trans
      ((e i).hom.hom.map_smul (r s) (η x))

local notation "θ" => pdFunctionValue N p P
local notation:max "a" e:arg => pdClass N p P e
local notation:max "symbol" n:arg v:arg =>
  products E ((θ) 1) n (fun k => (β 0) ((θ) (v k)))

/-- Paper: Complete Theorem II.3.1.3.1, p. 175, equation (II.3.1.3.2).
The ordered-wedge Cartier calculation transported from ordinary de Rham
cohomology to the integral PD diagonal modulo p. -/
private theorem pd_cartier_ordered :
    ∃ e : CartierIsos N p P, ∀ i (b : L) (v : Fin i → L),
      (a e) i (pdWord P i b v) =
        cup E (Nat.zero_add i) ((θ) b) (symbol i v) := by
  have : Algebra.Smooth S L := P.alg.property
  let Y := ((ModuleCat.extendScalars (Ideal.Quotient.mk Iₚ)).mapHomologicalComplex
    (.up ℕ)).obj Ω
  have hc (i : ℕ) : ∃ c : (ModuleCat.extendScalars r).obj ((Ω).X i) ≅ Y.homology i,
      ∀ (b : L) (v : Fin i → L),
        Represented Y i ((1 : k₀) ⊗ₜ[S,Ideal.Quotient.mk Iₚ]
          (b^p.val • exteriorPower.ιMulti L i (fun k =>
            v k ^ (p.val-1) • KaehlerDifferential.D S L (v k))))
          (c.hom ((1 : k₀) ⊗ₜ[S,r] pdWord P i b v)) :=
    ordinaryCartierOrdered p r (fun _ => rfl) i
  choose e he using hc
  have := pdToForms_quasi N p P
  let h (i : ℕ) : (K).homology i ≅ Y.homology i := asIso (homologyMap (pdToForms N p P) i)
  refine ⟨fun i => e i ≪≫ (h i).symm, fun i b v => ?_⟩
  change (h i).inv ((e i).hom ((1 : k₀) ⊗ₜ[S,r] pdWord P i b v)) = _
  apply (h i).toLinearEquiv.injective
  change (h i).hom ((h i).inv ((e i).hom ((1 : k₀) ⊗ₜ[S,r] pdWord P i b v))) =
    homologyMap (pdToForms N p P) i _
  refine (ModuleCat.hom_inv_apply (h i) _).trans ?_
  apply (ModuleCat.mono_iff_injective (Y.homologyι i)).mp inferInstance
  exact (he i b v).trans (pdToForms_ordered N p P i b v).symm

private theorem pdFunction_unit :
    (K).homologyι 0 ((θ) 1) = project E 0 1 := by
  have h := pdFunctionValue_spec N p P 1
  erw [map_one, map_one, one_pow, fibreProjection_apply, map_one] at h
  exact h

private theorem pdFunction_mul (b c : L) :
    (θ) (b*c) = cup E (rfl : 0+0 = 0) ((θ) b) ((θ) c) := by
  have hs : Function.Surjective ((U₀).baseEval) := by
    intro z
    obtain ⟨g,hg⟩ := (U₀).eval_surjective z
    exact ⟨_, ((U₀).baseEval_map g).trans hg⟩
  obtain ⟨g, rfl⟩ := hs b
  obtain ⟨h, rfl⟩ := hs c
  apply (ModuleCat.mono_iff_injective ((K).homologyι 0)).mp inferInstance
  erw [← map_mul, pdFunctionValue_spec, fibre_cup_apply Iₚ D rfl _ _ _ _
    (pdFunctionValue_spec N p P g) (pdFunctionValue_spec N p P h), map_mul, mul_pow]
  congr 1
  symm
  unfold aw
  have hid : SimplexCategory.subinterval 0 0 (by decide : 0+0 ≤ 0) = 𝟙 ⦋0⦌ := by
    ext v : 3
    exact Fin.ext rfl
  rw [hid, CategoryTheory.Functor.map_id]
  rfl

private theorem pdFunction_beta_unit : (β 0) ((θ) 1) = 0 := by
  have h := pdFunctionValue_spec N p P 1
  erw [map_one, map_one, one_pow] at h
  apply (ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance
  rw [fibreBockstein_apply Iₚ D (p.val : S) rfl (pd_algebra_regular N p P) 0 _ 1 0 h,
    map_zero, map_zero]
  rw [diagonalDifferential_apply, Fin.sum_univ_two, map_one, map_one]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    add_neg_cancel, smul_zero]

private theorem pdSymbol_beta (i : ℕ) (v : Fin i → L) :
    (β i) (symbol i v) = 0 := by
  induction i with
  | zero =>
    exact pdFunction_beta_unit N p P
  | succ i ih =>
    erw [products_succ, bockstein_leibniz, fibreBockstein_square, map_zero,
      LinearMap.zero_apply]
    have h := ih (Fin.tail v)
    change (β i) (products E ((θ) 1) i (Fin.tail (fun k => (β 0) ((θ) (v k))))) = 0 at h
    rw [h, map_zero, smul_zero, add_zero]

private theorem pdClass_zero (e : CartierIsos N p P)
    (hw : ∀ i (b : L) (v : Fin i → L), (a e) i (pdWord P i b v) =
      cup E (Nat.zero_add i) ((θ) b) (symbol i v))
    (b : L) :
    (a e) 0 (pdWord P 0 b Fin.elim0) = (θ) b := by
  have h := hw 0 b Fin.elim0
  rw [products_zero, pd_cup_central_zero E 0,
    pd_cup_unit E _ (pdFunction_unit N p P)] at h
  exact h

private theorem pdClass_d (e : CartierIsos N p P)
    (hw : ∀ i (b : L) (v : Fin i → L), (a e) i (pdWord P i b v) =
      cup E (Nat.zero_add i) ((θ) b) (symbol i v))
    (i : ℕ) (w : (Ω).X i) :
    (a e) (i+1) ((Ω).d i (i+1) w) = (β i) ((a e) i w) := by
  have h : ((a e) (i+1)).comp ((Ω).d i (i+1)).hom =
      (β i).comp ((a e) i) := by
    apply LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := S)
      (KaehlerDifferential.D S L) (span_range_derivation S L) i)
    rintro _ ⟨v,rfl⟩
    change (a e) (i+1) ((Ω).d i (i+1) (pdWord P i (v 0) (Fin.tail v))) =
      (β i) ((a e) i (pdWord P i (v 0) (Fin.tail v)))
    rw [pdWord_d, hw, pd_cup_unit E _ (pdFunction_unit N p P),
      hw, bockstein_leibniz, pdSymbol_beta N p P, map_zero, smul_zero, add_zero,
      products_succ]
    rfl
  exact DFunLike.congr_fun h w

private theorem pdClass_wedge_word (e : CartierIsos N p P)
    (hw : ∀ i (b : L) (v : Fin i → L), (a e) i (pdWord P i b v) =
      cup E (Nat.zero_add i) ((θ) b) (symbol i v))
    (i j : ℕ) (b c : L) (v : Fin i → L) (w : Fin j → L) :
    (a e) (i+j) (exteriorPower.wedge L (KaehlerDifferential S L) i j
      (pdWord P i b v) (pdWord P j c w)) =
      cup E (rfl : i+j = i+j) ((a e) i (pdWord P i b v)) ((a e) j (pdWord P j c w)) := by
  rw [pdWord_wedge, hw, hw, hw, pdFunction_mul N p P, pd_weighted_cup]
  apply congrArg (cup E (Nat.zero_add (i+j)) (cup E (rfl : 0+0 = 0) ((θ) b) ((θ) c)))
  have h := products_split E ((θ) 1) (rfl : i+j = i+j)
    (pd_cup_unit E _ (pdFunction_unit N p P) j)
    (fun k => (β 0) ((θ) (Fin.append v w k)))
  have hl : (fun k : Fin i => (β 0) ((θ) (Fin.append v w ⟨k.val, by omega⟩))) =
      fun k => (β 0) ((θ) (v k)) := by
    funext k
    exact congrArg (fun l => (β 0) ((θ) l)) (Fin.append_left v w k)
  have hr : (fun k : Fin j => (β 0) ((θ) (Fin.append v w ⟨i+k.val, by omega⟩))) =
      fun k => (β 0) ((θ) (w k)) := by
    funext k
    exact congrArg (fun l => (β 0) ((θ) l)) (Fin.append_right v w k)
  rw [hl, hr] at h
  exact h

private theorem pdClass_wedge (e : CartierIsos N p P)
    (hw : ∀ i (b : L) (v : Fin i → L), (a e) i (pdWord P i b v) =
      cup E (Nat.zero_add i) ((θ) b) (symbol i v))
    (i j : ℕ) (w : (Ω).X i) (v : (Ω).X j) :
    (a e) (i+j) (exteriorPower.wedge L (KaehlerDifferential S L) i j w v) =
      cup E (rfl : i+j = i+j) ((a e) i w) ((a e) j v) := by
  let m := (exteriorPower.wedge L (KaehlerDifferential S L) i j).restrictScalars₁₂ S S
  let c := cup E (rfl : i+j = i+j)
  have h (u : (Ω).X i) :
      ((a e) (i+j)).comp (m u) = (c ((a e) i u)).comp ((a e) j) := by
    have h' (b : L) (z : Fin j → L) :
        ((a e) (i+j)).comp (m.flip (pdWord P j b z)) =
          (c.flip ((a e) j (pdWord P j b z))).comp ((a e) i) := by
      apply LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := S)
        (KaehlerDifferential.D S L) (span_range_derivation S L) i)
      rintro _ ⟨t,rfl⟩
      exact pdClass_wedge_word N p P e hw i j (t 0) b (Fin.tail t) z
    apply LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := S)
      (KaehlerDifferential.D S L) (span_range_derivation S L) j)
    rintro _ ⟨t,rfl⟩
    exact DFunLike.congr_fun (h' (t 0) (Fin.tail t)) u
  exact DFunLike.congr_fun (h w) v

/-- The ordered-wedge formula determines the representatives of every
PD expression, by compatibility with the differential and wedge product. -/
private theorem pdClass_expression (e : CartierIsos N p P)
    (hw : ∀ i (b : L) (v : Fin i → L), (a e) i (pdWord P i b v) =
      cup E (Nat.zero_add i) ((θ) b) (symbol i v))
    (i : ℕ) (w : (Ω).X i) (z : (presentation P.alg P.V i).pdEnvelope.object)
    (h : PDExpression N p P i w z) :
    (K).homologyι i ((a e) i w) = proj i z := by
  induction h with
  | function g x hx =>
    change (K).homologyι 0 ((a e) 0 (pdWord P 0 ((U₀).baseEval g) Fin.elim0)) = proj 0 x
    erw [pdClass_zero N p P e hw, pdFunctionValue_spec, fibreProjection_apply, fibreProjection_apply]
    apply congrArg ((K).pOpcycles 0)
    symm
    apply Ideal.Quotient.eq.mpr
    erw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact Ideal.mem_span_singleton.mpr hx
  | @differential i w x hx y hy ih =>
    erw [pdClass_d N p P e hw]
    exact fibreBockstein_apply Iₚ D (p.val : S) rfl (pd_algebra_regular N p P) i _ x y ih
      ((pd_differential N P i x).trans hy.symm)
  | @wedge i j w v u x y hx hy hz ih ih' =>
    have h : u = exteriorPower.wedge L (KaehlerDifferential S L) i j w v :=
      Subtype.ext hz
    erw [h, pdClass_wedge N p P e hw, fibre_cup_apply Iₚ D rfl _ _ x y ih ih']
    exact congrArg (proj (i+j)) (pd_front_back N P i j x y)

end

section
open scoped TensorProduct ChangeOfRings
open KaehlerDifferential
attribute [local instance] pdScalars
variable (N : Normalized G) (p : Nat.Primes) (P : Pair G)
local notation "S" => A ⧸ G.I
local notation "W" => Functor.obj (alternatingCofaceMapComplex (ModuleCat (A ⧸ G.I))) (pdDiagram N P)
local notation "Ω₀" => deRhamComplex (A ⧸ G.I) P.alg.obj
local notation "U₀" => presentation P.alg P.V 0
local notation "k₀" => S ⧸ Ideal.span (Singleton.singleton ((p : ℕ) : S))
local notation "π₀" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton ((p : ℕ) : S)))
variable (M : Submonoid (A ⧸ G.J (primeOrder p).val))
local notation "n" => primeOrder p
local notation "D₀" => Coeff (primeOrder p) M
local notation "f" => adamsResidue (primeOrder p) M

/-- Paper: Complete Theorem II.3.1.3.1, pp. 175–176, equation (II.3.1.3.2).
Inverse Cartier for the divided power diagonal of a smooth presentation over
the single base A₀/p. The source is extended along Frobenius. The class formula
uses integral lifts of p-th powers, division of differentials by p and cups. -/
private theorem pd_cartier (i : ℕ) :
    let Y := ((ModuleCat.extendScalars π₀).mapHomologicalComplex (.up ℕ)).obj (W)
    ∃ e : (ModuleCat.extendScalars (residueFrob (G := G) p)).obj ((Ω₀).X i) ≅ Y.homology i, ∀ w z,
      PDExpression N p P i w z →
      Represented Y i ((1 : k₀) ⊗ₜ[S,π₀] z)
        (e.hom ((1 : k₀) ⊗ₜ[S,residueFrob (G := G) p] w)) := by
  intro Y
  obtain ⟨e,hw⟩ := pd_cartier_ordered N p P
  refine ⟨e i ≪≫ homologyMapIso (pdQuotientIso N p P).symm i, fun w z hz => ?_⟩
  exact pdQuotientIso_rep N p P i z _ (pdClass_expression N p P e hw i w z hz)

private theorem pd_cartier_local {T : Type} [CommRing T] (g r : S →+* T)
    (l : k₀ →+* T) (hl : l.Flat) (hg : l.comp π₀ = g)
    (hr : ∀ s, r s = g s ^ p.val) (i : ℕ) :
    let Y := ((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℕ)).obj (W)
    ∃ e : (ModuleCat.extendScalars r).obj ((Ω₀).X i) ≅ Y.homology i, ∀ w z,
      PDExpression N p P i w z →
      Represented Y i ((1 : T) ⊗ₜ[S,g] z) (e.hom ((1 : T) ⊗ₜ[S,r] w)) := by
  subst g
  have hr' : r = l.comp (residueFrob (G := G) p) := by
    apply RingHom.ext
    intro s
    exact (hr s).trans (map_pow l (π₀ s) _).symm
  subst r
  intro Y
  let r₀ := residueFrob (G := G) p
  obtain ⟨e,he⟩ := pd_cartier N p P i
  obtain ⟨b,hb⟩ := flat_represented_comp (π₀) l hl (W) i
  let a := (ModuleCat.extendScalarsComp r₀ l).app ((Ω₀).X i)
  refine ⟨a ≪≫ (ModuleCat.extendScalars l).mapIso e ≪≫ b, ?_⟩
  intro w z hz
  have hw := ModuleCat.extendScalarsComp_hom_app_one_tmul r₀ l ((Ω₀).X i) w
  have h := ModuleCat.ExtendScalars.map_tmul l e.hom 1 ((1 : k₀) ⊗ₜ[S,r₀] w)
  change Represented Y i _ (b.hom ((ModuleCat.extendScalars l).map e.hom
    (a.hom ((1 : T) ⊗ₜ[S,l.comp r₀] w))))
  erw [hw, h]
  exact hb z _ (he w z hz)

variable (u : A)
local notation "t" => toCoeff (primeOrder p) M u
local notation "T₀" => D₀ ⧸ Ideal.span {t}
local notation "q" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton t))

include N in
private theorem closed_prime (hI : G.I = Ideal.span {u}) : (p.val : T₀) = 0 := by
  let g := pdBase p M u hI
  have hd : Ideal.Quotient.mk G.I (N.d p.val) = (p.val : S) := by
    simpa only [zero_add, pow_one] using N.residue_primePow p 0
  rw [← map_natCast g, ← hd]
  exact (congrArg q (toCoeff_d n M N)).trans (map_zero _)

include N in
private theorem closed_localization (hI : G.I = Ideal.span {u}) (hp : (p.val : T₀) = 0) :
    ∃ l : k₀ →+* T₀, l.Flat ∧ l.comp π₀ = pdBase p M u hI := by
  let g := pdBase p M u hI
  have hd : Ideal.Quotient.mk G.I (N.d p.val) = (p.val : S) := by
    simpa only [zero_add, pow_one] using N.residue_primePow p 0
  let l := Ideal.Quotient.lift (Ideal.span {(p.val : S)}) g
    ((Ideal.span_singleton_le_iff_mem (RingHom.ker g)).mpr (RingHom.mem_ker.mpr ((map_natCast g _).trans hp)))
  let a := (π₀).comp (Ideal.Quotient.mk G.I)
  have hk : G.J (primeOrder p).val ≤ RingHom.ker a := by
    rw [← N.generates _ (primeOrder p).property, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change π₀ (Ideal.Quotient.mk G.I (N.d p.val)) = 0
    rw [hd]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let b := Ideal.Quotient.lift (G.J (primeOrder p).val) a hk
  have hb : Function.Surjective b := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ z,rfl⟩
  refine ⟨l, ?_, rfl⟩
  refine flat_quotient M (Ideal.Quotient.mk _ u) b hb ?_ l ?_
  · change π₀ (Ideal.Quotient.mk G.I u) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show u ∈ G.I by
      rw [hI]; exact Ideal.mem_span_singleton_self _), map_zero]
  · intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

private theorem closed_frobenius (hI : G.I = Ideal.span {u}) (hp : (p.val : T₀) = 0)
    (s : S) : (q).comp (f) s = pdBase p M u hI s ^ p.val := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective s
  exact adams_pow (G := G) p ((q).comp (toCoeff n M)) hp a

end

section
open scoped ChangeOfRings TensorProduct
variable (N : Normalized G) (k : Choice) (p : Nat.Primes)
  (M : Submonoid (A ⧸ G.J (primeOrder p).val)) (h : A) (P : Pair G)
local notation "n" => primeOrder p
local notation "S" => A ⧸ G.I
local notation "D" => Coeff (primeOrder p) M
local notation "t" => toCoeff (primeOrder p) M h
local notation "T" => D ⧸ Ideal.span {t}
local notation "q" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton t))

/-- Paper: Complete Theorem II.3.1.3.1, pp. 175–176. In one degree of one
presentation, inverse Cartier on the divided power diagram takes a differential
expression in functions to its Adams representative reduced modulo the base
ideal. The formula is only required on the explicit representatives. -/
theorem cartier_symbols
    (hI : G.I = Ideal.span {h}) (i : ℕ) :
    let L := (fibre n M).obj (fractionNerve N k P)
    ∃ e : (residue t).obj (((forms n M).obj P.alg).X i) ≅ pdModel N p M h P hI i,
      ∀ ω x, Symbol n M N k P i ω x →
        e.hom ((residueUnit t).app _ ω) =
          (pdComparison N k p M h P hI i).hom (homologyMap (reductionMap t L) i
            (cocycleClass n M N (fractionNerve N k P) i x)) := by
  let g := pdBase p M h hI
  let r := (q).comp (adamsResidue n M)
  let X := KaehlerDifferential.deRhamComplex (A ⧸ G.I) P.alg.obj
  let W := (alternatingCofaceMapComplex (ModuleCat (A ⧸ G.I))).obj (pdDiagram N P)
  let Y := ((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℕ)).obj W
  have hp := closed_prime N p M h hI
  obtain ⟨l,hl,hl'⟩ := closed_localization N p M h hI hp
  obtain ⟨e, he⟩ := pd_cartier_local N p P g r l hl hl' (closed_frobenius p M h hI hp) i
  obtain ⟨a, ha⟩ := pd_expressions N p P k M
  let c := (ModuleCat.extendScalarsComp (adamsResidue n M) q).app (X.X i)
  let b := c ≪≫ (ModuleCat.extendScalars q).mapIso (a i)
  refine ⟨(ModuleCat.restrictScalars q).mapIso (b.symm ≪≫ e), ?_⟩
  intro ω x hx
  obtain ⟨w, rfl, hw⟩ := ha i ω x hx
  let u := (1 : T) ⊗ₜ[S,r] w
  have hv : b.hom u = (1 : T) ⊗ₜ[D,q] ((a i).hom ((1 : D) ⊗ₜ[S,adamsResidue n M] w)) :=
    congrArg ((ModuleCat.extendScalars q).map (a i).hom)
      (ModuleCat.extendScalarsComp_hom_app_one_tmul (adamsResidue n M) q (X.X i) w)
  refine (congrArg e.hom ((congrArg b.inv hv.symm).trans (ModuleCat.inv_hom_apply b u))).trans ?_
  apply (ModuleCat.mono_iff_injective (Y.homologyι i)).mp inferInstance
  exact (he w _ hw).trans (pdValue_class N k p M h P hI i x).symm

end

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
