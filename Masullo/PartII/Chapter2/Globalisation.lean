module

public import Masullo.PartII.Chapter2.Globalisation.Cohomologies
public import Masullo.PartII.Chapter2.Globalisation.Classical
public import Masullo.PartII.Chapter2.Globalisation.GlobalMaps
public import Masullo.PartII.Chapter2.Globalisation.Restriction
public import StacksFrontier.Homology.Perfect.Defs
import Masullo.PartII.Chapter2.Globalisation_Imports
import StacksFrontier.Homology.Perfect.Regular
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.RingTheory.Regular.Category
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements
import StacksFrontier.Homology.KFlat.Resolution
import StacksFrontier.RingTheory.Flat.Prod
import Masullo.PartII.Chapter3.PrimeBase.UniversalEnvelope
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Generators

/-! # Globalisation and the crystalline comparison

Complete, Part II, §II.2.3 'Globalisation and the crystalline comparison', pp. 164–168.

The base is the unified uncompleted all-orders base `Masullo.ADIV.AllOrders` of Part II, Chapter 1
(`AllOrders.Prism`, `AllOrders.Normalized`, `AllOrders.Choice`) and the site of
`Masullo.PartII.Chapter2.UncompletedSite`; nothing is redefined. The new objects are in the
submodules:

* `Globalisation.Cohomologies`: the affine complex `R ↦ C_{H_A}(R)` as the left Kan extension of
  `cechDiagram`, its étale and Zariski hypersheafifications, `C_A^et(X)` (`etaleCohomology`) and
  `C_A^Zar(X)` (`zariskiCohomology`), and the first arrow `chartToAffineNat` of (II.2.3.2.1);
* `Globalisation.GlobalMaps`: the two canonical maps `facToEt : C_A^fac(X) → C_A^et(X)` and
  `zarToEt : C_A^Zar(X) → C_A^et(X)`, before any reduction;
* `Globalisation.Classical`: `RΓ((X/A₀)_cris, 𝒪_cris)` over `(A₀, 0)`, as an object of `D⁺(A₀)`
  (`crystallineModules`) and after forgetting scalars (`crystallineCohomology`),
  `RΓ(X_Zar, Ω^•_{X/A₀})` (`zariskiDeRhamCohomology`) and the reduction `⊗^L_A A₀`;
* `Globalisation.Functoriality`: naturality on all smooth affine `A₀`-schemes, products and the
  diagonal in Theorem II.2.3.2.1 (`fac_classical_natural`), on the diagrams of `SmoothDiagram`,
  `CrystallineDiagram` and `Forms` with the cochain products of `Products` and `CupProducts`;
* `Globalisation.Restriction`: these diagrams restrict to `affineComplex` on the étale site of `X`.

This file states the three numbered results and the two examples of the section, with a joint
witness for the hypotheses of each group of statements.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial

attribute [local instance] HasDerivedCategory.standard

universe u

/-- Paper: Complete §II.2.3.1, p. 165. The ring `S` as a module over `R[X]`, with `X` acting as
the element `a` and `R` acting through `φ`: the evaluation module. The modules `ℚ[0]`, `ℤ[0]` and
`𝔽₁₆` of the examples of §II.2.3 are of this form. -/
@[expose] def evalModule {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (a : S) :
    ModuleCat.{u} R[X] :=
  letI : Algebra R[X] S := (Polynomial.eval₂RingHom φ a).toAlgebra
  ModuleCat.of R[X] S

/-- Characterizing lemma for `evalModule`: its underlying type is `S`; the polynomial `p` acts on
it by multiplication by `p(a) = Polynomial.eval₂ φ a p`, since the module structure is the one of
the algebra `(Polynomial.eval₂RingHom φ a).toAlgebra`. -/
theorem evalModule_carrier {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (a : S) :
    (evalModule φ a : Type u) = S := by rfl

/-- Characterizing lemma for `evalModule`: the polynomial `p` acts on `x` by multiplication by
`p(a)`, the coefficients being mapped by `φ`. -/
theorem evalModule_smul {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (a : S)
    (p : R[X]) (x : S) :
    (show S from p • (show evalModule φ a from x)) = Polynomial.eval₂ φ a p * x := by rfl

section
open scoped nonZeroDivisors Pointwise
open ADIV.AllOrders
variable {A : Type} [CommRing A] {G : Prism A} (N : Normalized G) (k : Choice)
variable {σ : Type} [IsEmpty σ]
local notation "B" => MvPolynomial σ A
local notation "L" => Localization (Algebra.algebraMapSubmonoid B N.denoms)
local notation "Lp" p => Localization (Algebra.algebraMapSubmonoid B (N.primeDenoms p))

private theorem gl351_coeff : Function.Bijective (algebraMap A B) := by
  let e := MvPolynomial.isEmptyAlgEquiv A σ
  have h : algebraMap A B = e.symm.toRingEquiv.toRingHom :=
    RingHom.ext fun a => (e.symm.commutes a).symm
  rw [h]
  exact e.symm.bijective

-- In zero variables the prism axiom on the image of I clears each denominator.
private theorem gl351_adams {K : Ideal B}
    (hK : ∀ a, algebraMap A B a ∈ K → a ∈ G.I) :
    adams N σ k K ≤ (⊥ : Subalgebra B L) := by
  have hd (n : ℕ) (hn : 1 < n) (x : B) (hx : x ∈ K) :
      algebraMap A B (N.d n) ∣ polyPsi G σ n (Nat.ne_zero_of_lt hn) x := by
    obtain ⟨a, rfl⟩ := (gl351_coeff (A := A) (σ := σ)).2 x
    rw [polyPsi_C]
    apply _root_.map_dvd
    apply Ideal.mem_span_singleton.mp
    rw [N.generates n hn]
    exact G.map_I_le n hn (Ideal.mem_map_of_mem _ (hK a hx))
  have hp (p : Nat.Primes) : primeFractions N σ p K ≤ (⊥ : Subalgebra B (Lp p)) := by
    refine sInf_le ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy⟩ := hd p.val p.property.one_lt x hx
      refine Algebra.mem_bot.mpr ⟨y, ?_⟩
      have hu := IsLocalization.map_units (Lp p)
        (⟨_, primeDenom_mem N σ p⟩ : Algebra.algebraMapSubmonoid B (N.primeDenoms p))
      apply hu.mul_right_inj.mp
      rw [mul_primeFraction, hy, map_mul]
    · intro z hz
      obtain ⟨x, rfl⟩ := Algebra.mem_bot.mp hz
      have : Fact p.val.Prime := ⟨p.property⟩
      obtain ⟨_, _, hδ, hh⟩ := PrimeReduction.localizedDelta_spec N σ p
      obtain ⟨y, hy⟩ := hh x
      exact Algebra.mem_bot.mpr ⟨y, hy.symm.trans (hδ _)⟩
  have hf : fractions N σ K ≤ (⊥ : Subalgebra B L) := by
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨p, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨z, rfl⟩ := Algebra.mem_bot.mp (hp p hy)
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ _
  cases k with
  | primePower => exact hf
  | all =>
    apply Algebra.adjoin_le
    refine Set.union_subset hf ?_
    rintro _ ⟨n, hn, x, hx, rfl⟩
    obtain ⟨y, hy⟩ := hd n hn.1 x hx
    rw [psiNat_of_ne _ _ (Nat.ne_zero_of_lt hn.1), hy, map_mul, ← mul_assoc,
      ← IsScalarTower.algebraMap_apply, (mixed_isUnit N σ n hn).val_inv_mul, one_mul]
    exact Subalgebra.algebraMap_mem _ _

private theorem gl351_bijective {K : Ideal B}
    (hK : ∀ a, algebraMap A B a ∈ K → a ∈ G.I) :
    Function.Bijective (algebraMap A (adams N σ k K)) := by
  have := N.torsionFree
  have hreg : N.denoms ≤ nonZeroDivisors A := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ (⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩)
    · refine mem_nonZeroDivisors_iff_left.mpr fun x hx => ?_
      exact (IsAddTorsionFree.zsmul_eq_zero_iff_right hm).mp
        (by simpa only [zsmul_eq_mul] using hx)
    · exact (isLeftRegular_iff_isRegular.mp (N.regular n hn)).mem_nonZeroDivisors
  have hi : Function.Injective (algebraMap B L) := by
    apply IsLocalization.injective (M := Algebra.algebraMapSubmonoid B N.denoms)
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    obtain ⟨b, rfl⟩ := (gl351_coeff (A := A) (σ := σ)).2 x
    rw [← map_mul, ← map_zero (algebraMap A B)] at hx
    rw [mem_nonZeroDivisors_iff_left.mp (hreg ha) b (gl351_coeff.1 hx), map_zero]
  rw [IsScalarTower.algebraMap_eq A B (adams N σ k K)]
  have h : Function.Injective (algebraMap B (adams N σ k K)) :=
    fun _ _ e => hi (congrArg Subtype.val e)
  have hs : Function.Surjective (algebraMap B (adams N σ k K)) := by
    intro x
    obtain ⟨y, hy⟩ := Algebra.mem_bot.mp (gl351_adams N k hK x.property)
    exact ⟨y, Subtype.ext hy⟩
  have hf : Function.Bijective (algebraMap B (adams N σ k K)) := ⟨h, hs⟩
  exact hf.comp (gl351_coeff (A := A) (σ := σ))
end

section
open ADIV ADIV.AllOrders
variable {A : Type u} [CommRing A]
-- The tower of the site indexes S.level n by n + 1. Adapted from the
-- family comparison in UncompletedSiteAffine, which imports this file.
private def gl351_cone {B : Type u} [CommRing B] [Algebra A B]
    (S : Masullo.System B) (D : ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)
    (e : ∀ n : ℕ, (B ⧸ S.level n) ≃ₗ[A] D.obj (OrderDual.toDual n.succPNat))
    (he : ∀ (m n : ℕ) (g : OrderDual.toDual m.succPNat ⟶ OrderDual.toDual n.succPNat)
      (x : B), D.map g (e m (Ideal.Quotient.mk _ x)) = e n (Ideal.Quotient.mk _ x)) :
    Cone D := by
  let _ := FactorialLimit.limitAlgebra S A
  let M := ModuleCat.of A S.limit
  let p (n : ℕ) : M ⟶ D.obj (OrderDual.toDual n.succPNat) :=
    ModuleCat.ofHom ((e n).toLinearMap.comp
      ({ toFun := fun x : S.limit => x.val n
         map_add' := fun _ _ => rfl
         map_smul' := by
           intro a x
           rw [Algebra.smul_def, Algebra.smul_def]
           rfl } : S.limit →ₗ[A] B ⧸ S.level n))
  let π (r : ℕ+ᵒᵈ) : M ⟶ D.obj r := by
    rcases r with ⟨_ | n, hn⟩
    · exact False.elim (Nat.lt_irrefl _ hn)
    · exact p n
  exact ⟨M, {
    app := π
    naturality := by
      rintro ⟨_ | m, hm⟩ ⟨_ | n, hn⟩ g <;> try exact False.elim (Nat.lt_irrefl _ (by assumption))
      erw [Category.id_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : S.limit) => ?_)
      change e n (x.val n) = D.map g (e m (x.val m))
      have h : n ≤ m := Nat.le_of_succ_le_succ (leOfHom g)
      rw [← S.compat x h]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val m)
      rw [← hy, Ideal.Quotient.factor_mk]
      exact (he m n g y).symm }⟩

private theorem gl351_limit_iso {B : Type u} [CommRing B] [Algebra A B]
    (S : Masullo.System B) (D : ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)
    (e : ∀ n : ℕ, (B ⧸ S.level n) ≃ₗ[A] D.obj (OrderDual.toDual n.succPNat))
    (he : ∀ (m n : ℕ) (g : OrderDual.toDual m.succPNat ⟶ OrderDual.toDual n.succPNat)
      (x : B), D.map g (e m (Ideal.Quotient.mk _ x)) = e n (Ideal.Quotient.mk _ x)) :
    letI := FactorialLimit.limitAlgebra S A
    Nonempty (ModuleCat.of A S.limit ≅ limit D) := by
  let _ := FactorialLimit.limitAlgebra S A
  let c := gl351_cone S D e he
  have hl : Nonempty (IsLimit ((forget (ModuleCat.{u} A)).mapCone c)) := by
    apply (Types.isLimit_iff _).mpr
    intro y hy
    let z (n : ℕ) := (e n).symm (y (OrderDual.toDual n.succPNat))
    have hz (n : ℕ) : e n (z n) = y (OrderDual.toDual n.succPNat) :=
      (e n).apply_symm_apply _
    have h (n : ℕ) : S.step n (z (n + 1)) = z n := by
      let g : OrderDual.toDual (n+1).succPNat ⟶ OrderDual.toDual n.succPNat :=
        homOfLE (show OrderDual.toDual (n+1).succPNat ≤ OrderDual.toDual n.succPNat from Nat.le_succ (n+1))
      apply (e n).injective
      rw [hz, ← hy g, ← hz (n+1)]
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (z (n+1))
      rw [← hx]
      exact (he _ _ g x).symm
    let x : S.limit := ⟨z, TauCeti.mem_ringTowerLimit.mpr h⟩
    refine ⟨x, ?_, ?_⟩
    · rintro ⟨_ | n, hn⟩
      · exact False.elim (Nat.lt_irrefl _ hn)
      · exact hz n
    · intro x' hx'
      exact Subtype.ext (funext fun n => (e n).injective
        ((hx' (OrderDual.toDual n.succPNat)).trans (hz n).symm))
  let l := isLimitOfReflects (forget (ModuleCat.{u} A)) hl.some
  exact ⟨l.conePointUniqueUpToIso (limit.isLimit D)⟩

variable {G : Prism A} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (N : Normalized G) (k : Choice) (C : Chart f)

private theorem gl351_level [Smooth f] (a : SimplexCategory)
    (P : ADIV.AllOrders.Presentation G (etaleAlgebra f C.U) (C.Variables a.len))
    (hp : P.gen = fun i => i.2.val) :
    letI := FactorialLimit.limitAlgebra (P.system N k) A
    Nonempty (ModuleCat.of A (P.system N k).limit ≅ ((completedLevels f N k).obj C).obj a) := by
  cases P with
  | mk finite gen adjoin smooth =>
    dsimp only at hp
    subst gen
    let P : ADIV.AllOrders.Presentation G (etaleAlgebra f C.U) (C.Variables a.len) :=
      ⟨finite, fun i => i.2.val, adjoin, smooth⟩
    let S := P.system N k
    let e (n : ℕ) := (Ideal.quotientEquivAlgOfEq A
      (P.weighted_eq_factorialLevel N k n.succPNat)).toLinearEquiv
    refine gl351_limit_iso S ((Functor.curry.obj (levelModules f N k)).obj (C, a)) e ?_
    intro m n g x
    have eq : N.adamsMap k (Chart.substitute (𝟙 C) (𝟙 a))
        (Chart.kernel_substitute (𝟙 C) (𝟙 a)) x = x := by
      apply Subtype.ext
      exact RingHom.congr_fun (Normalized.renameLocalization_id (N := N)
        (σ := C.Variables a.len)) x.val
    exact congrArg (Ideal.Quotient.mk _) eq

private theorem gl351_end [IsEmpty C.V] {a : SimplexCategory} (θ : a ⟶ a) :
    ((completedLevels f N k).obj C).map θ = 𝟙 _ := by
  let D := Functor.curry.obj (levelModules f N k)
  have h : D.map (𝟙 C, θ) = 𝟙 (D.obj (C, a)) := by
    refine NatTrans.ext (funext fun r => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective
      (show ADIV.AllOrders.adams N (C.Variables a.len) k (C.kernel a.len) ⧸
        N.factorialLevel k (C.ideal_le_kernel a.len) (OrderDual.ofDual r) from x)
    have hg : Chart.substitute (𝟙 C) θ = id := by
      funext i
      exact isEmptyElim i.2
    refine (Chart.levelMap_mk N k (𝟙 C) θ (le_refl _) x).trans ?_
    refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
    rw [Normalized.adamsMap_val, hg, Normalized.renameLocalization_id]
    rfl
  exact (congrArg lim.map h).trans (lim.map_id _)

end

section
open Foundations.ChartSite (mem_cosimplicialNormSubmodule_succ)
variable {A : Type} [CommRing A]

private theorem gl351_norm {J : Type 1} [Category.{0} J]
    (F : J ⥤ CosimplicialObject (ModuleCat.{0} A)) (C : J)
    (he : ∀ {a : SimplexCategory} (θ : a ⟶ a), (F.obj C).map θ = 𝟙 _) :
    Nonempty ((((evaluation J _).obj C).mapHomologicalComplex (.up ℕ)).obj
      (normalizedCochains F) ≅ (CochainComplex.single₀ _).obj ((F.obj C).obj (.mk 0))) := by
  let K := (((evaluation J _).obj C).mapHomologicalComplex (.up ℕ)).obj (normalizedCochains F)
  let M := F.obj C
  let e : K.X 0 ≅ M.obj (.mk 0) := (Submodule.topEquiv (R := A) (M := M.obj (.mk 0))).toModuleIso
  let p := (CochainComplex.toSingle₀Equiv K _).symm e.hom
  have hp (n : ℕ) : IsIso (p.f n) := by
    cases n with
    | zero =>
      dsimp only [p]
      rw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
      exact e.isIso_hom
    | succ n =>
      have hinj : Function.Injective (M.map (SimplexCategory.σ (0 : Fin (n + 1)))) := by
        have h : M.map (SimplexCategory.σ (0 : Fin (n + 1))) ≫
            M.map (SimplexCategory.δ (0 : Fin (n + 2))) = 𝟙 _ :=
          (M.map_comp _ _).symm.trans (he _)
        exact Function.LeftInverse.injective (fun x => ConcreteCategory.congr_hom h x)
      have hz : IsZero (K.X (n + 1)) := by
        apply ModuleCat.isZero_iff_subsingleton.mpr
        refine ⟨fun x y => Subtype.ext (hinj ?_)⟩
        exact ((mem_cosimplicialNormSubmodule_succ M n _).mp x.property 0).trans
          ((mem_cosimplicialNormSubmodule_succ M n _).mp y.property 0).symm
      exact isIso_of_source_target_iso_zero _ hz.isoZero
        (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 _ _ (Nat.succ_ne_zero n)).isoZero
  have : IsIso p := HomologicalComplex.Hom.isIso_of_components _
  exact ⟨asIso p⟩

private theorem gl351_initial {J : Type 1} [Category.{0} J] [EssentiallySmall.{0} J]
    (K : CochainComplex (J ⥤ ModuleCat.{0} A) ℕ) (C : J) (hc : IsInitial C)
    (M : ModuleCat.{0} A)
    (e : (((evaluation J _).obj C).mapHomologicalComplex (.up ℕ)).obj K ≅
      (CochainComplex.single₀ _).obj M) :
    Nonempty (DerivedCategory.Plus.ι.obj ((derivedLimit A J).obj
      (DerivedCategory.Plus.Q.obj ⟨K.extend ComplexShape.embeddingUpNat, 0, inferInstance⟩)) ≅
        (DerivedCategory.singleFunctor _ 0).obj M) := by
  let T := lim (J := J) (C := ModuleCat.{0} A)
  let E := (evaluation J (ModuleCat.{0} A)).obj C
  let p : T ⟶ E := { app := fun D => limit.π D C,
                      naturality := fun _ _ g => limMap_π g C }
  have : IsIso p := (NatTrans.isIso_iff_isIso_app p).mpr (fun D => isIso_π_of_isInitial hc D)
  let a := asIso p
  let i := ComplexShape.embeddingUpNat
  let P : CochainComplex.Plus (J ⥤ ModuleCat.{0} A) := ⟨K.extend i, 0, inferInstance⟩
  have hq : QuasiIso (toInjectiveModel P).hom := (exists_injectiveModel P).choose_spec.choose_spec
  let v := (E.mapHomologicalComplex (.up ℤ)).map (toInjectiveModel P).hom
  have : QuasiIso v := HomologicalComplex.quasiIso_map_of_preservesHomology _ E
  let b := (NatIso.mapHomologicalComplex a (.up ℤ)).app (injectiveModel P).obj
  refine ⟨DerivedCategory.Plus.ι.mapIso (derivedByModel T P) ≪≫ DerivedCategory.Q.mapIso b ≪≫
    (asIso (DerivedCategory.Q.map v)).symm ≪≫ DerivedCategory.Q.mapIso ?_⟩
  exact (HomologicalComplex.mapHomologicalComplexExtendIso E K i).symm ≪≫
    (i.extendFunctor _).mapIso e ≪≫ HomologicalComplex.extendSingleIso i M 0 0 rfl

end

section
open MonoidalCategory CochainComplex.DerivedTensor
open scoped Pointwise
variable {R : Type} [CommRing R]

-- As for the regular reduction in Part I, Chapter 3, compute the scalar on a K-flat model.
private theorem gl351_tensor_smul (P Q : CochainComplex (ModuleCat.{0} R) ℤ) (c : R) :
    HomologicalComplex.tensorHom (𝟙 P) (c • 𝟙 Q) = c • 𝟙 (tensorObj P Q) := by
  ext1 n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  simp only [curriedTensor_obj_obj, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
    HomologicalComplex.smul_f_apply, curriedTensor_obj_map, MonoidalLinear.whiskerLeft_smul,
    whiskerLeft_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  exact (Category.comp_id _).symm

/-- Compute the action on the second factor `R[0]` using a K-flat representative
of the first factor, as in the quotient triangles of §10.1. -/
private theorem gl351_scalar (K : DerivedCategory (ModuleCat.{0} R)) (c : R) :
    let U := (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)
    let F := (canonicalDerivedTensorProductFunctor R).obj K
    F.map (c • 𝟙 U) = c • 𝟙 (F.obj U) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative K
  let T := canonicalDerivedTensorProduct R
  let I := 𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ)
  have hI : I.KFlat := CochainComplex.KFlatHomotopyTensor.kFlat_unit
  let U := DerivedCategory.Q.obj I
  have h : (T.tensor.obj (DerivedCategory.Q.obj P)).map (c • 𝟙 U) =
      c • 𝟙 ((T.tensor.obj (DerivedCategory.Q.obj P)).obj U) := by
    have hn := T.comparison_naturality (𝟙 P) (c • 𝟙 I) hP hP hI hI
    rw [← cancel_mono (T.comparison P I hP hI).hom]
    simpa only [gl351_tensor_smul, Functor.map_smul, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] using hn
  change (T.tensor.obj K).map (c • 𝟙 U) = c • 𝟙 ((T.tensor.obj K).obj U)
  rw [← cancel_epi ((T.tensor.mapIso e).app U).hom]
  dsimp only [Iso.app_hom, Functor.mapIso_hom]
  rw [← (T.tensor.map e.hom).naturality, h, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

private theorem gl351_reduce {B : Type} [CommRing B] [Algebra R B] (c : R)
    (hc : IsLeftRegular c) (hb : IsSMulRegular B c) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{0} R) 0
    Nonempty (((canonicalDerivedTensorProduct R).tensor.obj (S.obj (ModuleCat.of R B))).obj
        (S.obj (ModuleCat.of R (R ⧸ Ideal.span {c}))) ≅
      S.obj (ModuleCat.of R (B ⧸ Ideal.span {algebraMap R B c}))) := by
  intro S
  let K := S.obj (ModuleCat.of R B)
  let T := canonicalDerivedTensorProduct R
  let F := T.tensor.obj K
  let := T.commShift_right K
  let := T.exact_right K
  have hspan : Ideal.span {c} = c • (⊤ : Submodule R R) :=
    (Ideal.mul_top _).symm.trans (Submodule.ideal_span_singleton_smul c ⊤)
  rw [hspan]
  have hR := IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R R) hc
  let J := Ideal.span {algebraMap R B c}
  let π : ModuleCat.of R B ⟶ ModuleCat.of R (B ⧸ J) :=
    ModuleCat.ofHom (Ideal.Quotient.mkₐ R J).toLinearMap
  have hπ (x : B) : π x = 0 ↔ ∃ y : B, c • y = x := by
    simp only [Algebra.smul_def]
    exact Ideal.Quotient.eq_zero_iff_mem.trans (Ideal.mem_span_singleton.trans
      ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩)
  let W := ShortComplex.mk (c • 𝟙 (ModuleCat.of R B)) π (by
    ext x
    exact (hπ _).mpr ⟨x, rfl⟩)
  have hW : W.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr hb)
      ((ModuleCat.epi_iff_surjective _).mpr Ideal.Quotient.mk_surjective)
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => (hπ x).mp hx
  have h₁ := F.map_distinguished _ hR.singleTriangle_distinguished
  have h₂ := hW.singleTriangle_distinguished
  let e := derivedTensorProductRightUnitorIso K
  refine ⟨(Pretriangulated.Triangle.π₃ (C := DerivedCategory (ModuleCat.{0} R))).mapIso
    (Pretriangulated.isoTriangleOfIso₁₂ _ _ h₁ h₂ e e ?_)⟩
  change F.map (S.map (c • 𝟙 (ModuleCat.of R R))) ≫ e.hom =
    e.hom ≫ S.map (c • 𝟙 (ModuleCat.of R B))
  rw [S.map_smul, S.map_id, S.map_smul, S.map_id]
  exact (congrArg (· ≫ e.hom) (gl351_scalar K c)).trans
    (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])

end

section
open ADIV ADIV.AllOrders
variable {A : Type} [CommRing A] {G : Prism A} (N : Normalized G) (k : Choice)

-- A quotient of the factorial completion at an Adams divisor, when the
-- empty presentation has no extra fractions.
private theorem gl351_quot {B : Type} [CommRing B] [Algebra A B] (T : Masullo.System B)
    (c : A) (hb : Function.Bijective (algebraMap A B))
    (h : Function.Bijective (quotientLimitMap T (algebraMap A B c))) :
    letI := FactorialLimit.limitAlgebra T A
    Nonempty (ModuleCat.of A (A ⧸ Ideal.span {c}) ≅
      ModuleCat.of A (T.limit ⧸ Ideal.span {algebraMap A T.limit c})) := by
  let _ := FactorialLimit.limitAlgebra T A
  let e := RingEquiv.ofBijective (algebraMap A B) hb
  let a := Ideal.quotientEquiv (Ideal.span {c}) (Ideal.span {algebraMap A B c}) e
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  let b := RingEquiv.ofBijective _ h
  let d : (A ⧸ Ideal.span {c}) ≃+* (T.limit ⧸ Ideal.span {algebraMap A T.limit c}) :=
    a.trans b
  let u : (A ⧸ Ideal.span {c}) ≃ₐ[A] (T.limit ⧸ Ideal.span {algebraMap A T.limit c}) :=
    AlgEquiv.ofCommutes d (fun _ => rfl)
  exact ⟨u.toLinearEquiv.toModuleIso⟩

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f] (C : Chart f)

private theorem gl351_site_single (ht : IsTerminal C.U) (he : C.V = ∅) :
    Nonempty (DerivedCategory.Plus.ι.obj (siteCohomology f N k) ≅
      (DerivedCategory.singleFunctor _ 0).obj (((completedLevels f N k).obj C).obj (.mk 0))) := by
  have hem (v : C.U.left.unop) : v ∉ C.V := by rw [he]; exact Finset.notMem_empty _
  have : IsEmpty C.V := ⟨fun v => hem _ v.property⟩
  have hc : IsInitial C :=
    IsInitial.ofUniqueHom (fun D => ⟨ht.from D.U, fun _ h => (hem _ h).elim⟩)
      (fun _ _ => Chart.Hom.ext (ht.hom_ext _ _))
  let F := completedLevels f N k
  obtain ⟨e⟩ := gl351_norm F C (fun θ => gl351_end N k C θ)
  obtain ⟨a⟩ := gl351_initial (normalizedCochains F) C hc _ e
  exact ⟨DerivedCategory.Plus.ι.mapIso ((comparison_natural N k).choose f) ≪≫ a⟩

private theorem gl351_point (ht : IsTerminal C.U) (he : C.V = ∅)
    (hi : Function.Injective (chartScalars f C.U)) :
    Nonempty ((derivedReduceBy (G.J 2)).obj (siteCohomology f N k) ≅
      (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A (A ⧸ G.J 2))) := by
  have hem (v : C.U.left.unop) : v ∉ C.V := by rw [he]; exact Finset.notMem_empty _
  have : IsEmpty (C.Variables 0) := ⟨fun i => hem _ i.2.property⟩
  let _ := (chartScalars f C.U).toAlgebra
  let P : ADIV.AllOrders.Presentation G (etaleAlgebra f C.U) (C.Variables 0) :=
    { finite := inferInstance
      gen := fun i => i.2.val
      adjoin := by
        refine (Algebra.adjoin_range_eq_range_aeval (A ⧸ G.I)
          (fun i : C.Variables 0 => (i.2.val : etaleAlgebra f C.U))).trans
            ((AlgHom.range_eq_top _).mpr ?_)
        intro y
        obtain ⟨x, hx⟩ := C.generates y
        refine ⟨MvPolynomial.rename (fun v : C.V => ((0, v) : C.Variables 0)) x, ?_⟩
        exact (MvPolynomial.eval₂Hom_rename (chartScalars f C.U)
          (fun v : C.V => ((0, v) : C.Variables 0)) (fun i => i.2.val) x).trans hx
      smooth := etaleAlgebra_smooth f C.U }
  let B := adams N (C.Variables 0) k P.K
  have hb : Function.Bijective (algebraMap A B) := by
    apply gl351_bijective
    intro a ha
    rw [ADIV.AllOrders.Presentation.K, RingHom.mem_ker, ADIV.AllOrders.Presentation.eval,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, RingHom.comp_apply] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hi (ha.trans (map_zero _).symm))
  let T := P.system N k
  let _ := FactorialLimit.limitAlgebra T A
  let c := N.d 2 ^ 1
  have hh : G.J 2 = Ideal.span {c} := by simp only [c, pow_one, N.generates 2 (by decide)]
  have hr : IsSMulRegular T.limit c := P.cartier_regular N k 2 1 (by decide) (by decide)
  obtain ⟨a⟩ := gl351_site_single N k C ht he
  obtain ⟨b⟩ := gl351_level N k C (.mk 0) P rfl
  obtain ⟨d⟩ := gl351_reduce c ((N.regular 2 (by decide)).pow 1) hr
  obtain ⟨q⟩ := gl351_quot T c hb (P.cartier_bijective N k 2 1 (by decide) (by decide))
  rw [hh]
  let S := DerivedCategory.singleFunctor (ModuleCat.{0} A) 0
  let F := (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct A).tensor.flip.obj
    (S.obj (ModuleCat.of A (A ⧸ Ideal.span {c})))
  exact ⟨F.mapIso (a ≪≫ S.mapIso b.symm) ≪≫ d ≪≫ S.mapIso q.symm⟩

end

section
open ADIV.AllOrders
variable {R : Type} [CommRing R]

private theorem gl351_eval_module (x : R) :
    Nonempty (ModuleCat.of R[X] (R[X] ⧸ Ideal.span {X - C x}) ≅
      evalModule (RingHom.id R) x) := by
  let _ : Algebra R[X] R := (Polynomial.eval₂RingHom (RingHom.id R) x).toAlgebra
  let e : (R[X] ⧸ Ideal.span {X - C x}) ≃ₐ[R[X]] R :=
    AlgEquiv.ofCommutes (quotientSpanXSubCAlgEquiv x).toRingEquiv
      (fun p => quotientSpanXSubCAlgEquiv_mk x p)
  exact ⟨e.toLinearEquiv.toModuleIso⟩

private theorem gl351_poly_point [Subsingleton (R →+* R)]
    {G : Prism R[X]} (N : Normalized G) (k : Choice)
    (f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (R[X] ⧸ G.I)))
    (x y : R) (hx : G.I = Ideal.span {X - C x}) (hy : G.J 2 = Ideal.span {X - C y}) :
    Nonempty ((derivedReduceBy (G.J 2)).obj (siteCohomology f N k) ≅
      (DerivedCategory.singleFunctor _ 0).obj (evalModule (RingHom.id R) y)) := by
  let U := AffineEtale.whole (CommRingCat.of R)
  have ht : IsTerminal U := by
    have : IsIso U.hom := inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of R))))
    refine IsTerminal.ofUniqueHom (fun V =>
      MorphismProperty.CostructuredArrow.homMk (Spec.preimage V.hom).op trivial
        ((Category.comp_id _).trans (Spec.map_preimage _))) ?_
    intro V m
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Quiver.Hom.unop_inj
    apply Spec.map_injective
    apply (cancel_mono U.hom).mp
    exact (Foundations.ChartSite.EtaleChart.affineEtale_w m).trans
      ((Category.comp_id _).trans (Spec.map_preimage _)).symm
  let e := (Ideal.quotEquivOfEq hx).trans (quotientSpanXSubCAlgEquiv x).toRingEquiv
  have he : chartScalars f U = e.toRingHom := by
    have h : (chartScalars f U).comp e.symm.toRingHom = RingHom.id R :=
      @Subsingleton.elim (R →+* R) _ _ _
    exact RingHom.ext fun z => (congrArg (chartScalars f U) (e.symm_apply_apply z).symm).trans
      (RingHom.congr_fun h (e z))
  have hf : f = Spec.map e.toCommRingCatIso.hom := by
    have m := chartScalars_map f U
    rw [he] at m
    exact (Category.id_comp f).symm.trans m.symm
  have : Smooth f := by rw [hf]; infer_instance
  have hgen : Function.Surjective (MvPolynomial.eval₂Hom (chartScalars f U)
      (Subtype.val : (∅ : Finset U.left.unop) → U.left.unop)) := by
    intro z
    exact ⟨MvPolynomial.C (e.symm z), by rw [MvPolynomial.eval₂Hom_C, he]; exact e.apply_symm_apply z⟩
  obtain ⟨a⟩ := gl351_point N k (⟨U, ∅, hgen⟩ : Chart f) ht rfl
    (by rw [he]; exact e.injective)
  have d : Nonempty (ModuleCat.of R[X] (R[X] ⧸ G.J 2) ≅ evalModule (RingHom.id R) y) := by
    rw [hy]
    exact gl351_eval_module y
  exact ⟨a ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso d.some⟩

end

/-! ### Example II.2.3.1.1 -/

section Overlap

open ADIV.AllOrders

/-- Paper: Complete Example II.2.3.1.1, p. 165 (the data of Example II.1.3.1.2, `2:eg:overlap`).
The normalized global prism `A = ℚ[h]`, `I = (h)`: every `φ_ℓ = ψ^ℓ` acts by `h ↦ h u`, `u = 1 - h`,
the generators are `d_ℓ = ℓ u`, `d_{ℓ^{a+1}} = φ_ℓ^a(d_ℓ)` at the prime powers and `d_n = 1` at
the mixed orders. -/
structure OverlapData (G : Prism ℚ[X]) (N : Normalized G) : Prop where
  ideal : G.I = Ideal.span {X}
  psi_prime (p : Nat.Primes) : G.psi p.val p.property.ne_zero X = X * (1 - X)
  d_prime (p : Nat.Primes) : N.d p.val = (p.val : ℚ[X]) * (1 - X)
  d_primePow (p : Nat.Primes) (a : ℕ) :
    N.d (p.val ^ (a + 1)) = (G.psi p.val p.property.ne_zero)^[a] (N.d p.val)
  d_mixed (n : ℕ) (hn : ADIV.MixedOrders.IsMixed n) : N.d n = 1

section

local notation "P" => ℚ[X]
local notation "I₀" => Ideal.span {(X : P)}

private def gl341_phi : P →+* P := (aeval (X * (1 - X) : P)).toRingHom

private theorem gl341_phi_X : gl341_phi X = X * (1 - X) := aeval_X _

private def gl341_iter : ℕ → P →+* P
  | 0 => RingHom.id P
  | a + 1 => (gl341_iter a).comp gl341_phi

private theorem gl341_iter_apply (a : ℕ) (x : P) :
    gl341_iter a x = gl341_phi^[a] x := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih => exact ih (gl341_phi x)

private theorem gl341_iter_C (a : ℕ) (r : ℚ) : gl341_iter a (C r) = C r := by
  rw [gl341_iter_apply]
  exact Function.iterate_fixed (f := gl341_phi) (x := C r) (aeval_C _ _) a

private theorem gl341_iter_dvd (a : ℕ) : X ∣ gl341_iter a X := by
  induction a with
  | zero => exact dvd_refl _
  | succ a ih =>
    rw [gl341_iter, RingHom.comp_apply, gl341_phi_X, map_mul]
    exact dvd_mul_of_dvd_left ih _

/-- Extend the family to index zero by projection onto the constants. -/
private def gl341_psi (n : ℕ) : P →+* P :=
  if n = 0 then C.comp (evalRingHom 0) else gl341_iter n.primeFactorsList.length

private theorem gl341_psi_mul (n m : ℕ) (x : P) :
    gl341_psi n (gl341_psi m x) = gl341_psi (n * m) x := by
  by_cases hn : n = 0
  · subst n
    rw [zero_mul, gl341_psi, ite_eq_left rfl, gl341_psi]
    split
    · simp
    · have h (a : ℕ) : (evalRingHom (0 : ℚ)).comp (gl341_iter a) = evalRingHom 0 := by
        apply Polynomial.ringHom_ext
        · intro r
          rw [RingHom.comp_apply, gl341_iter_C]
        · obtain ⟨y, hy⟩ := gl341_iter_dvd a
          rw [RingHom.comp_apply, hy, map_mul]
          simp
      exact congrArg C (RingHom.congr_fun (h _) x)
  by_cases hm : m = 0
  · subst m
    rw [mul_zero, gl341_psi, ite_eq_right hn, gl341_psi, ite_eq_left rfl, RingHom.comp_apply,
      gl341_iter_C]
  rw [gl341_psi, ite_eq_right hn, gl341_psi, ite_eq_right hm, gl341_psi, ite_eq_right (mul_ne_zero hn hm),
    (Nat.perm_primeFactorsList_mul hn hm).length_eq, List.length_append,
    gl341_iter_apply, gl341_iter_apply, gl341_iter_apply, Function.iterate_add_apply]

private theorem gl341_psi_pow (p : Nat.Primes) (a : ℕ) :
    gl341_psi (p.val ^ a) = gl341_iter a := by
  rw [gl341_psi, ite_eq_right (pow_ne_zero a p.property.ne_zero), p.property.primeFactorsList_pow,
    List.length_replicate]

private theorem gl341_psi_prime (p : Nat.Primes) : gl341_psi p.val = gl341_phi := by
  rw [gl341_psi, ite_eq_right p.property.ne_zero, Nat.primeFactorsList_prime p.property]
  exact RingHom.ext fun _ => rfl

private theorem gl341_unit (p : Nat.Primes) : IsUnit (p.val : P) := by
  rw [← C_eq_natCast, isUnit_C]
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)

private def gl341_d (n : ℕ) : P :=
  if IsPrimePow n then
    gl341_iter (n.primeFactorsList.length - 1) ((n.minFac : P) * (1 - X))
  else 1

private theorem gl341_d_pow (p : Nat.Primes) (a : ℕ) :
    gl341_d (p.val ^ (a + 1)) = gl341_iter a ((p.val : P) * (1 - X)) := by
  rw [gl341_d, ite_eq_left ((isPrimePow_nat_iff _).mpr ⟨_, _, p.property, a.succ_pos, rfl⟩),
    p.property.primeFactorsList_pow, List.length_replicate, Nat.add_sub_cancel,
    p.property.pow_minFac a.succ_ne_zero]

private theorem gl341_d_prime (p : Nat.Primes) : gl341_d p.val = (p.val : P) * (1 - X) := by
  simpa only [Nat.zero_add, pow_one, gl341_iter, RingHom.id_apply] using gl341_d_pow p 0

private theorem gl341_residue (p : Nat.Primes) (a : ℕ) :
    Ideal.Quotient.mk I₀ (gl341_d (p.val ^ (a + 1))) = (p.val : P ⧸ I₀) := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (gl341_iter_dvd a))
  rw [gl341_d_pow, map_mul, map_sub, map_one, map_natCast, map_mul, map_sub, map_one,
    h, sub_zero, mul_one, map_natCast]

private theorem gl341_d_ne (n : ℕ) : gl341_d n ≠ 0 := by
  by_cases hn : IsPrimePow n
  · obtain ⟨q, a, hq, ha, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    let p : Nat.Primes := ⟨q, hq⟩
    have : Nontrivial (P ⧸ I₀) := by
      rw [← sub_zero (X : P), ← C_0]
      exact (quotientSpanXSubCAlgEquiv (0 : ℚ)).symm.injective.nontrivial
    intro h
    have e := gl341_residue p a
    rw [h, map_zero] at e
    exact ((gl341_unit p).map (Ideal.Quotient.mk I₀)).ne_zero
      ((map_natCast _ _).trans e.symm)
  rw [gl341_d, ite_eq_right hn]
  exact one_ne_zero

private theorem gl341_map_dvd (n : ℕ) : gl341_d n ∣ gl341_psi n X := by
  by_cases hn : IsPrimePow n
  · obtain ⟨q, a, hq, ha, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    let p : Nat.Primes := ⟨q, hq⟩
    rw [gl341_d_pow p a, gl341_psi_pow p, gl341_iter, RingHom.comp_apply, gl341_phi_X]
    exact map_dvd _ (mul_dvd_mul (gl341_unit p).dvd (dvd_refl _))
  rw [gl341_d, ite_eq_right hn]
  exact one_dvd _

private theorem gl341_prime_mem (p : Nat.Primes) :
    (p.val : P) ∈ Ideal.span {gl341_d p.val} ⊔
      (Ideal.span {gl341_d p.val}).map (gl341_psi p.val) := by
  have h : (p.val : P) = X * gl341_d p.val + gl341_psi p.val (gl341_d p.val) := by
    rw [gl341_d_prime, gl341_psi_prime, map_mul, map_natCast, map_sub, map_one, gl341_phi_X]
    ring
  exact h.symm ▸ add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ X
    (Ideal.mem_span_singleton_self _))) (Ideal.mem_sup_right
      (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)))

private theorem gl341_prism :
    ∃ G : Prism P, G.I = I₀ ∧ (∀ n, 1 < n → G.J n = Ideal.span {gl341_d n}) ∧
      ∀ n hn, G.psi n hn = gl341_psi n := by
  obtain ⟨Λ, hs, hΛ⟩ := ADIV.specialLambda_of_frobenius_lifts gl341_psi
    (fun x => by rw [gl341_psi, ite_eq_right one_ne_zero, Nat.primeFactorsList_one]; rfl)
    gl341_psi_mul (fun p _ => (gl341_unit p).dvd)
  have hψ (n : ℕ) (hn : n ≠ 0) : hs.adamsRingHom hn = gl341_psi n := by
    exact RingHom.ext fun x => by rw [hs.coe_adamsRingHom, hΛ n hn]
  refine ⟨{ lambda := Λ
            special := hs
            I := I₀
            J := fun n => if n = 1 then I₀ else Ideal.span {gl341_d n}
            J_one := ite_eq_left rfl
            locallyPrincipal := ?_
            cartier := ?_
            map_I_le := ?_
            orbit := ?_
            le_radical := ?_
            prime_mem := ?_ }, rfl, fun _ hn => ite_eq_right hn.ne', hψ⟩
  · refine ⟨{1}, by simp, fun f _ => ?_⟩
    rw [Ideal.map_span, Set.image_singleton]
    infer_instance
  · intro n hn
    rw [ite_eq_right hn.ne']
    let g := LinearMap.toSpanSingleton P P (gl341_d n)
    have hg : Function.Injective g := fun _ _ he => mul_right_cancel₀ (gl341_d_ne n) he
    exact Module.Invertible.congr (LinearEquiv.ofInjective g hg ≪≫ₗ
      LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton _))
  · intro n hn
    rw [ite_eq_right hn.ne', hψ, Ideal.map_span, Set.image_singleton]
    exact Ideal.span_singleton_le_span_singleton.mpr (gl341_map_dvd n)
  · intro p a
    rw [ite_eq_right (Nat.one_lt_pow a.succ_ne_zero p.property.one_lt).ne',
      ite_eq_right p.property.one_lt.ne', Ideal.map_span, Set.image_singleton, hψ,
      gl341_psi_pow, gl341_d_pow, gl341_d_prime]
  · intro p
    rw [Ideal.span_singleton_eq_top.mpr (gl341_unit p), top_sup_eq]
    exact le_trans le_top Ideal.le_radical
  · intro p
    rw [ite_eq_right p.property.one_lt.ne', hψ]
    exact gl341_prime_mem p

end

/-- Paper: Complete Example II.2.3.1.1, p. 165. Non-vacuity of the standing hypotheses of the
example: a normalized global prism of all orders on `ℚ[h]` with the prescribed data exists
(Wilkerson's criterion gives the `Λ`-structure). -/
theorem exists_overlapData : ∃ (G : Prism ℚ[X]) (N : Normalized G), OverlapData G N := by
  obtain ⟨G, hI, hJ, hψ⟩ := gl341_prism
  refine ⟨G, { noetherian := inferInstance
               torsionFree := inferInstance
               flat := ?_
               principal := Or.inr ⟨X, fun _ _ he => mul_left_cancel₀ X_ne_zero he, hI⟩
               psi_I := ?_
               d := gl341_d
               generates := fun n hn => (hJ n hn).symm
               regular := fun n _ _ _ he => mul_left_cancel₀ (gl341_d_ne n) he
               residue_primePow := ?_
               residue_mixed := ?_ },
    ⟨hI, ?_, gl341_d_prime, ?_, fun n hn => ite_eq_right hn.2⟩⟩
  · rw [hI, ← sub_zero (X : ℚ[X]), ← C_0]
    exact Module.Flat.of_linearEquiv
      (quotientSpanXSubCAlgEquiv (0 : ℚ)).toRingEquiv.toAddEquiv.toIntLinearEquiv
  · intro n hn
    rw [hI, Ideal.map_span, Set.image_singleton, hψ, gl341_psi, ite_eq_right hn]
    exact Ideal.span_singleton_le_span_singleton.mpr (gl341_iter_dvd _)
  · intro p a
    rw [hI]
    exact gl341_residue p a
  · intro n hn
    rw [gl341_d, ite_eq_right hn.2, map_one]
  · intro p
    rw [hψ, gl341_psi_prime, gl341_phi_X]
  · intro p a
    dsimp only
    rw [hψ, gl341_psi_prime, gl341_d_pow, gl341_d_prime, gl341_iter_apply]

section
local notation "A" => ℚ[X]
local notation "u₀" => (1 - X : A)
variable {G : Prism A} (N : Normalized G) (k : Choice)
variable {σ : Type}
local notation "B" => MvPolynomial σ A

private theorem gl351_division (K : Ideal B) (p : Nat.Primes) (x : B) (hx : x ∈ K) :
    let F := adams N σ k K
    algebraMap A F (N.d p.val) ∣ algebraMap B F (polyPsi G σ p.val p.property.ne_zero x) := by
  intro F
  let z := primeFraction N σ p x
  have hz : z ∈ primeFractions N σ p K := Algebra.mem_sInf.mpr (fun _ h => h.1 x hx)
  have hf : primeInclude N σ p z ∈ fractions N σ K :=
    Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, z, hz, rfl⟩)
  have hF : fractions N σ K ≤ F := by
    cases k with
    | primePower => exact le_rfl
    | all => exact ADIV.MixedOrders.le_fractions _ _ _ _ _
  refine ⟨⟨_, hF hf⟩, Subtype.ext ?_⟩
  have h := congrArg (primeInclude N σ p) (mul_primeFraction N σ p x)
  rw [map_mul, AlgHom.commutes, AlgHom.commutes] at h
  exact h.symm

-- In the quotient by s, the two formulas for t^6 give 8 = 4.
private theorem gl351_two {D : Type} [CommRing D] (s t : D)
    (h₄ : IsUnit (4 : D)) (h₂ : s ∣ t ^ 2 - 2) (h₃ : s ∣ t ^ 3 - 2) : IsUnit s := by
  let q := Ideal.Quotient.mk (Ideal.span {s})
  have h (n : ℕ) (h : s ∣ t ^ n - 2) : q t ^ n = 2 := by
    have he : q (t ^ n - 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr h)
    rw [map_sub, map_pow, map_ofNat, sub_eq_zero] at he
    exact he
  have h' : (2 : D ⧸ Ideal.span {s}) ^ 3 = 2 ^ 2 := by
    calc
      _ = (q t ^ 2) ^ 3 := by rw [h 2 h₂]
      _ = (q t ^ 3) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = _ := by rw [h 3 h₃]
  have hz : q 4 = 0 := by
    rw [map_ofNat]
    linear_combination h'
  exact isUnit_of_dvd_unit
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)) h₄

private theorem gl351_unit (h : OverlapData G N) (K : Ideal B) (i : σ)
    (hi : MvPolynomial.X i - 2 ∈ K) :
    IsUnit (algebraMap A (adams N σ k K) u₀) := by
  let F := adams N σ k K
  let t := algebraMap B F (MvPolynomial.X i)
  have hd (p : Nat.Primes) : algebraMap A F u₀ ∣ t ^ p.val - 2 := by
    have hh := gl351_division N k K p _ hi
    dsimp only at hh
    simp only [h.d_prime, map_mul, map_sub, map_ofNat, polyPsi_X, map_pow, map_one] at hh
    rw [map_sub, map_one]
    exact (dvd_mul_left _ _).trans hh
  have h₄ : IsUnit (4 : F) := by
    have hv := ((isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℚ) ≠ 0)).map C).map (algebraMap A F)
    simpa only [map_ofNat] using hv
  exact gl351_two _ t h₄ (hd ⟨2, Nat.prime_two⟩) (hd ⟨3, Nat.prime_three⟩)

end

section
variable {R : Type} [CommRing R]
private theorem gl351_lim {J : Type} [SmallCategory J] (s : R) (F : J ⥤ ModuleCat.{0} R)
    (h : ∀ j, IsIso (s • 𝟙 (F.obj j))) : IsIso (s • 𝟙 (limit F)) := by
  have hi : IsIso (s • 𝟙 F) := (NatTrans.isIso_iff_isIso_app _).mpr h
  have he : limMap (s • 𝟙 F) = s • 𝟙 (limit F) := by
    apply limit.hom_ext
    intro j
    rw [limMap_π, Linear.smul_comp, Category.id_comp]
    exact (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (s • ·) (Category.comp_id _))
  rw [← he]
  exact lim.map_isIso _

private theorem gl351_norm_unit (s : R) (M : CosimplicialObject (ModuleCat.{0} R))
    (h : ∀ a, IsIso (s • 𝟙 (M.obj a))) (n : ℕ) :
    IsIso (s • 𝟙 (ModuleCat.of R (Foundations.ChartSite.cosimplicialNormSubmodule M n))) := by
  have hb (a : SimplexCategory) : Function.Bijective (fun x : M.obj a => s • x) :=
    (ConcreteCategory.isIso_iff_bijective _).mp (h a)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨fun x y e => Subtype.ext ((hb _).1 (congrArg Subtype.val e)), fun x => ?_⟩
  obtain ⟨y, hy⟩ := (hb (.mk n)).2 x.val
  refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (Foundations.ChartSite.mem_cosimplicialNormSubmodule_succ M n y).mpr
    intro i
    apply (hb _).1
    exact ((M.map (SimplexCategory.σ i)).hom.map_smul s y).symm.trans
      ((congrArg (M.map (SimplexCategory.σ i)).hom hy).trans
        (((Foundations.ChartSite.mem_cosimplicialNormSubmodule_succ M n _).mp x.property i).trans
          (smul_zero s).symm))

private theorem gl351_colim {J : Type} [SmallCategory J] [IsFiltered J]
    (s : R) (F : J ⥤ ModuleCat.{0} R) (c : Cocone F) (hc : IsColimit c)
    (h : ∀ j, ∃ l, Nonempty (j ⟶ l) ∧ IsIso (s • 𝟙 (F.obj l))) :
    IsIso (s • 𝟙 c.pt) := by
  have hb (j : J) : ∃ l, Nonempty (j ⟶ l) ∧ Function.Bijective (fun x : F.obj l => s • x) := by
    obtain ⟨l, f, hl⟩ := h j
    exact ⟨l, f, (ConcreteCategory.isIso_iff_bijective _).mp hl⟩
  have hw {j l : J} (g : j ⟶ l) (x : F.obj j) : c.ι.app l (F.map g x) = c.ι.app j x :=
    ConcreteCategory.congr_hom (c.w g) x
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y hxy
    obtain ⟨i, a, rfl⟩ := Concrete.isColimit_exists_rep F hc x
    obtain ⟨j, b, rfl⟩ := Concrete.isColimit_exists_rep F hc y
    have he : c.ι.app i (s • a) = c.ι.app j (s • b) :=
      ((c.ι.app i).hom.map_smul s a).trans (hxy.trans ((c.ι.app j).hom.map_smul s b).symm)
    obtain ⟨k, f, g, e⟩ := Concrete.isColimit_exists_of_rep_eq F hc _ _ he
    obtain ⟨l, ⟨t⟩, hl⟩ := hb k
    have ee : F.map (f ≫ t) (s • a) = F.map (g ≫ t) (s • b) := by
      rw [F.map_comp, F.map_comp]
      exact congrArg (F.map t) e
    apply Concrete.isColimit_rep_eq_of_exists F a b
    exact ⟨l, f ≫ t, g ≫ t, hl.1 (((F.map (f ≫ t)).hom.map_smul s a).symm.trans
      (ee.trans ((F.map (g ≫ t)).hom.map_smul s b)))⟩
  · intro x
    obtain ⟨j, a, rfl⟩ := Concrete.isColimit_exists_rep F hc x
    obtain ⟨l, ⟨g⟩, hl⟩ := hb j
    obtain ⟨b, e⟩ := hl.2 (F.map g a)
    exact ⟨c.ι.app l b, ((c.ι.app l).hom.map_smul s b).symm.trans
      ((congrArg (c.ι.app l) e).trans (hw g a))⟩

end

section
private theorem gl351_mod_unit {R D : Type} [CommRing R] [CommRing D] [Algebra R D]
    (I : Ideal D) (s : R) (h : IsUnit (algebraMap R D s)) :
    IsIso (s • 𝟙 (ModuleCat.of R (D ⧸ I))) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have e : (fun y : D ⧸ I => s • y) = (fun y => algebraMap R (D ⧸ I) s * y) :=
    funext (Algebra.smul_def s)
  change Function.Bijective (fun y : D ⧸ I => s • y)
  rw [e]
  exact (IsUnit.isUnit_iff_mulLeft_bijective.mp
    (show IsUnit (algebraMap R (D ⧸ I) s) from h.map (Ideal.Quotient.mk I)))
end

section
local notation "A" => ℚ[X]
local notation "u₀" => (1 - X : A)
variable {G : Prism A} (N : Normalized G) (k : Choice)
variable {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

private theorem gl351_chart_unit (h : OverlapData G N) (D : Chart f)
    (h2 : (2 : D.U.left.unop) ∈ D.V) (n : ℕ) :
    IsIso (u₀ • 𝟙 (((normalizedCochains (completedLevels f N k)).X n).obj D)) := by
  refine gl351_norm_unit u₀ ((completedLevels f N k).obj D) ?_ n
  intro a
  apply gl351_lim u₀ ((Functor.curry.obj (levelModules f N k)).obj (D,a))
  intro r
  let i : D.Variables a.len := (0, ⟨2,h2⟩)
  have he : MvPolynomial.X i - 2 ∈ D.kernel a.len := by
    rw [Chart.kernel, RingHom.mem_ker, Chart.evaluation, map_sub, MvPolynomial.eval₂Hom_X',
      map_ofNat]
    exact sub_self _
  let I := N.factorialLevel k (D.ideal_le_kernel a.len) (OrderDual.ofDual r)
  exact gl351_mod_unit I u₀ (gl351_unit N k h _ i he)

private theorem gl351_lan [Smooth f] (h : OverlapData G N) (n : ℕ) :
    IsIso (u₀ • 𝟙 ((Functor.lan (Chart.toAffineEtale f)).obj
      ((normalizedCochains (completedLevels f N k)).X n))) := by
  classical
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  rintro ⟨U⟩
  obtain ⟨hf, ⟨hc⟩⟩ := generatingSetCocone_filtered (f:=f) (completedLevels f N k) n U
  refine gl351_colim u₀ _ _ hc ?_
  intro V
  let W := insert 2 V.val
  have hs : V.val ⊆ W := Finset.subset_insert ..
  have hw : Function.Surjective (MvPolynomial.eval₂Hom (chartScalars f U)
      (Subtype.val : W → U.left.unop)) := by
    intro y
    obtain ⟨x, rfl⟩ := V.property y
    let g : V.val → W := fun v => ⟨v.1, hs v.2⟩
    exact ⟨MvPolynomial.rename g x, MvPolynomial.eval₂Hom_rename _ g _ x⟩
  let D : GeneratingSet f U := ⟨W, hw⟩
  exact ⟨D, ⟨homOfLE (show V ≤ D from hs)⟩,
    gl351_chart_unit N k f h ((GeneratingSet.toChart U).obj D) (Finset.mem_insert_self _ _) n⟩
end

section
open CochainComplex.DerivedTensor
open scoped Pointwise
variable {R : Type} [CommRing R]

private theorem gl351_congr {D : Type*} [Category* D] [Preadditive D] [Linear R D]
    {Y Z : D} (e : Y ≅ Z) (s : R) :
    IsIso (s • 𝟙 Y) ↔ IsIso (s • 𝟙 Z) := by
  rw [← isIso_comp_right_iff _ e.hom, Linear.smul_comp, Category.id_comp,
    ← isIso_comp_left_iff e.hom (s • 𝟙 Z), Linear.comp_smul, Category.comp_id]

variable {D : Type*} [Category* D] [Abelian D] [Linear R D]

private theorem gl351_extend (s : R) (K : CochainComplex D ℕ)
    (h : ∀ n, IsIso (s • 𝟙 (K.X n))) :
    IsIso (s • 𝟙 (K.extend ComplexShape.embeddingUpNat)) := by
  let e := ComplexShape.embeddingUpNat
  have hi (i : ℤ) : IsIso ((s • 𝟙 (K.extend e)).f i) := by
    rw [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f]
    by_cases hi : ∃ n, e.f n = i
    · obtain ⟨n, hn⟩ := hi
      exact (gl351_congr (K.extendXIso e hn) s).mpr (h n)
    · have hz := K.isZero_extend_X e i (fun n he => hi ⟨n,he⟩)
      exact isIso_of_source_target_iso_zero _ hz.isoZero hz.isoZero
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem gl351_reduce_zero (s : R) (hs : IsLeftRegular s)
    (K : DerivedCategory.Plus (ModuleCat.{0} R))
    (h : IsIso (s • 𝟙 (DerivedCategory.Plus.ι.obj K))) :
    IsZero ((derivedReduceBy (Ideal.span {s})).obj K) := by
  let K' := DerivedCategory.Plus.ι.obj K
  let T := canonicalDerivedTensorProduct R
  let F := T.tensor.obj K'
  let := T.commShift_right K'
  let := T.exact_right K'
  have hspan : Ideal.span {s} = s • (⊤ : Submodule R R) :=
    (Ideal.mul_top _).symm.trans (Submodule.ideal_span_singleton_smul s ⊤)
  rw [derivedReduceBy_def, derivedTensorModule_obj, hspan]
  have hR := IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R R) hs
  have h₁ := F.map_distinguished _ hR.singleTriangle_distinguished
  refine Pretriangulated.Triangle.isZero₃_of_isIso₁ _ h₁ ?_
  let S := DerivedCategory.singleFunctor (ModuleCat.{0} R) 0
  change IsIso (F.map (S.map (s • 𝟙 (ModuleCat.of R R))))
  rw [S.map_smul, S.map_id]
  exact (congrArg IsIso (gl351_scalar K' s)).mpr
    ((gl351_congr (derivedTensorProductRightUnitorIso K') s).mpr h)

private theorem gl351_derived [EnoughInjectives D] (s : R) (H : D ⥤ ModuleCat.{0} R)
    [H.Additive] [H.Linear R] (K : CochainComplex.Plus D) (h : IsIso (s • 𝟙 K.obj)) :
    IsIso (s • 𝟙 (DerivedCategory.Plus.ι.obj
      (H.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)))) := by
  have hi := DerivedCategory.Q.map_isIso (s • 𝟙 K.obj)
  rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hi
  have := isIso_Q_toInjectiveModel K
  let b := DerivedCategory.Plus.ι.mapIso (asIso (DerivedCategory.Plus.Q.map (toInjectiveModel K)))
  let P := injectiveModel K
  have hq : QuasiIso (s • 𝟙 P.obj) := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, CategoryTheory.Functor.map_id]
    exact (gl351_congr b s).mp hi
  obtain ⟨n, hn⟩ := P.property
  have : P.obj.IsStrictlyGE n := hn
  have (j : ℤ) : Injective (P.obj.X j) := injectiveModel_injective K j
  have := CochainComplex.isKInjective_of_injective P.obj n
  obtain ⟨e, he⟩ := H.homotopyEquivalences_mapHomologicalComplex_map _
    ((CochainComplex.IsKInjective.quasiIso_iff _).mp hq)
  have hi' := e.quasiIso_hom
  rw [he, Functor.map_smul, CategoryTheory.Functor.map_id,
    ← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, CategoryTheory.Functor.map_id] at hi'
  exact (gl351_congr (DerivedCategory.Plus.ι.mapIso (derivedByModel H K)) s).mpr hi'

end

section
private theorem gl351_left_linear {R : Type} [CommRing R] {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear R A] [Linear R B]
    {F : A ⥤ B} {G : B ⥤ A} [G.Linear R] (adj : F ⊣ G) : F.Linear R := by
  rw [Functor.linear_iff]
  intro X r
  apply (adj.homEquiv X (F.obj X)).injective
  have hn := adj.homEquiv_naturality_left (r • 𝟙 X) (𝟙 (F.obj X))
  rw [Category.comp_id, Linear.smul_comp, Category.id_comp] at hn
  rw [hn, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_smul, Linear.comp_smul]

private theorem gl351_global {R : Type} [CommRing R] {D : Type 1} [Category.{0} D]
    [EssentiallySmall.{0} D] (J : GrothendieckTopology D)
    (s : R) (K : CochainComplex.Plus (Dᵒᵖ ⥤ ModuleCat.{0} R))
    (h : IsIso (s • 𝟙 K.obj)) :
    IsIso (s • 𝟙 (DerivedCategory.Plus.ι.obj
      ((derivedGlobalSections R J).obj (DerivedCategory.Plus.Q.obj
        ((presheafToSheaf J _).mapCochainComplexPlus.obj K))))) := by
  have : (sheafToPresheaf J (ModuleCat.{0} R)).Linear R := ⟨fun _ _ => rfl⟩
  have : (presheafToSheaf J (ModuleCat.{0} R)).Linear R :=
    gl351_left_linear (sheafificationAdjunction J _)
  have : (globalSections R J).Linear R := by
    rw [Functor.linear_iff]
    intro X r
    change limMap (r • 𝟙 X.obj) = r • 𝟙 (limit X.obj)
    apply limit.hom_ext
    intro j
    rw [limMap_π, Linear.smul_comp, Category.id_comp]
    exact (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (r • ·) (Category.comp_id _))
  have hi := ((presheafToSheaf J (ModuleCat.{0} R)).mapHomologicalComplex (.up ℤ)).map_isIso
    (s • 𝟙 K.obj)
  rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hi
  exact gl351_derived s (globalSections R J) ((presheafToSheaf J _).mapCochainComplexPlus.obj K) hi

end

/-- Paper: Complete Example II.2.3.1.1, p. 165. Two cohomologies of the point: for `X = Spec ℚ`,
`u = 1 - h` and either choice of the Adams algebra,
`C_A^fac(X) ⊗^L_A A/(u) ≃ ℚ[0]` and `C_A^et(X) ⊗^L_A A/(u) ≃ 0`.
Here `ℚ[0]` is `ℚ` in degree zero as an `A`-module with `h` acting as `1`
(`A/(u) ≅ ℚ`), and `X` is the spectrum of `A₀ = ℚ[h]/(h) ≅ ℚ`; the structure map `f` is the unique
map of schemes `Spec ℚ → Spec A₀`. -/
theorem overlap_functors (G : Prism ℚ[X]) (N : Normalized G) (_hG : OverlapData G N)
    (k : Choice) (f : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of (ℚ[X] ⧸ G.I))) :
    Nonempty ((derivedReduceBy (Ideal.span {(1 - X : ℚ[X])})).obj (siteCohomology f N k) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ[X]) 0).obj
        (evalModule (RingHom.id ℚ) 1)) ∧
    IsZero ((derivedReduceBy (Ideal.span {(1 - X : ℚ[X])})).obj (etaleCohomology f N k)) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hx : G.I = Ideal.span {X - C (0 : ℚ)} := by rw [_hG.ideal, C_0, sub_zero]
  have hj : G.J 2 = Ideal.span {(1 - X : ℚ[X])} := by
    rw [← N.generates 2 (by decide)]
    exact (congrArg (fun c => Ideal.span {c}) (_hG.d_prime p)).trans
      (Ideal.span_singleton_mul_left_unit (gl341_unit p) _)
  constructor
  · rw [← hj]
    apply gl351_poly_point N k f 0 1 hx
    rw [hj, C_1, ← neg_sub X 1, Ideal.span_singleton_neg]
  let U := AffineEtale.whole (CommRingCat.of ℚ)
  let e := (Ideal.quotEquivOfEq hx).trans (quotientSpanXSubCAlgEquiv (0 : ℚ)).toRingEquiv
  have he : chartScalars f U = e.toRingHom := by
    have h : (chartScalars f U).comp e.symm.toRingHom = RingHom.id ℚ := Subsingleton.elim _ _
    exact RingHom.ext fun z => (congrArg (chartScalars f U) (e.symm_apply_apply z).symm).trans
      (RingHom.congr_fun h (e z))
  have hf : f = Spec.map e.toCommRingCatIso.hom := by
    have m := chartScalars_map f U
    rw [he] at m
    exact (Category.id_comp f).symm.trans m.symm
  have : Smooth f := by rw [hf]; infer_instance
  have hu : (1 - X : ℚ[X]) ≠ 0 := by
    rw [← neg_sub X 1, neg_ne_zero, ← C_1 (R := ℚ)]
    exact X_sub_C_ne_zero _
  refine gl351_reduce_zero _ (fun _ _ h => mul_left_cancel₀ hu h) _ ?_
  refine gl351_global (Scheme.AffineEtale.topology _) _ (affineComplex f N k) ?_
  exact gl351_extend _ (((Functor.lan (Chart.toAffineEtale f) :
    (Chart f ⥤ ModuleCat.{0} ℚ[X]) ⥤ _).mapHomologicalComplex (.up ℕ)).obj
      (normalizedCochains (completedLevels f N k))) (gl351_lan N k f _hG)

/-- Paper: Complete Example II.2.3.1.1, p. 165. Joint non-vacuity: the data on `ℚ[h]` and a smooth
map `Spec ℚ → Spec A₀` (evaluation at `h = 0`) exist together. -/
theorem overlapWitness : ∃ (G : Prism ℚ[X]) (N : Normalized G), OverlapData G N ∧
    ∃ f : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of (ℚ[X] ⧸ G.I)), Smooth f := by
  obtain ⟨G, N, h⟩ := exists_overlapData
  refine ⟨G, N, h, ?_⟩
  have hI : G.I = Ideal.span {X - C (0 : ℚ)} := by rw [h.ideal, C_0, sub_zero]
  exact ⟨Spec.map ((Ideal.quotEquivOfEq hI).trans
    (quotientSpanXSubCAlgEquiv (0 : ℚ)).toRingEquiv).toCommRingCatIso.hom, inferInstance⟩

end Overlap

/-! ### Proposition II.2.3.1.2 -/

section SixPoint

open ADIV.AllOrders

/-- Paper: Complete Proposition II.2.3.1.2, p. 165 (and Example II.1.2.2.1). The standing data
of the proposition: `A = ℤ[q]` with `ψⁿ(q) = qⁿ`, `I = (q - 1)` and `J_n = (Φ_n(q))` for `n > 1`. -/
structure CyclotomicData (G : Prism ℤ[X]) : Prop where
  ideal : G.I = Ideal.span {X - 1}
  psi_X (n : ℕ) (hn : n ≠ 0) : G.psi n hn X = X ^ n
  divisor (n : ℕ) (hn : 1 < n) : G.J n = Ideal.span {Polynomial.cyclotomic n ℤ}

/-- Paper: Complete Proposition II.2.3.1.2, p. 165. Non-vacuity of the standing hypotheses: the
cyclotomic data of `ℤ[q]` is realized by a normalized global prism of all orders, by Example
II.1.2.2.1 (`exists_cyclotomicPrism`). -/
theorem exists_cyclotomicData : ∃ (G : Prism ℤ[X]) (_ : Normalized G), CyclotomicData G := by
  obtain ⟨G, hJ, hψ, ⟨N⟩⟩ := exists_cyclotomicPrism
  refine ⟨G, N, ⟨?_, hψ, fun n _ => hJ n⟩⟩
  rw [← G.J_one, hJ 1, Polynomial.cyclotomic_one]

/-- Paper: Complete Proposition II.2.3.1.2, p. 165. The intersection of the divisors of orders two
and six, first assertion: with `A = ℤ[q]`, `I = (q - 1)`, `J_n = (Φ_n(q))` and the algebra `F⁺`
of all orders, for `X = Spec ℤ` and `t = q + 1`,
`C_A^fac(X) ⊗^L_A A/(t) ≃ ℤ[0]`, where `ℤ[0]` is `ℤ` in degree zero with `q` acting as `-1`
(`A/(t) ≅ ℤ`). The map `f` is the unique map `Spec ℤ → Spec A₀`. -/
theorem six_point_fac (G : Prism ℤ[X]) (N : Normalized G) (_hG : CyclotomicData G)
    (f : Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (ℤ[X] ⧸ G.I))) :
    Nonempty ((derivedReduceBy (Ideal.span {(X + 1 : ℤ[X])})).obj (siteCohomology f N .all) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ[X]) 0).obj
        (evalModule (RingHom.id ℤ) (-1))) := by
  have hJ : G.J 2 = Ideal.span {X + 1} := by
    rw [_hG.divisor 2 (by decide), Polynomial.cyclotomic_two]
  rw [← hJ]
  exact gl351_poly_point N .all f 1 (-1) (by rw [_hG.ideal, C_1])
    (by rw [hJ, C_neg, C_1, sub_eq_add_neg, neg_neg])

section
variable {A : Type u} [CommRing A]

private theorem gl2122_colim {J : Type u} [SmallCategory J] [IsFiltered J]
    (s : A) (F : J ⥤ ModuleCat.{u} A) (c : Cocone F) (hc : IsColimit c)
    (h : ∀ j, IsSMulRegular (F.obj j) s) : IsSMulRegular c.pt s := by
  intro x y hxy
  obtain ⟨i, a, rfl⟩ := Concrete.isColimit_exists_rep F hc x
  obtain ⟨j, b, rfl⟩ := Concrete.isColimit_exists_rep F hc y
  have he : c.ι.app i (s • a) = c.ι.app j (s • b) :=
    ((c.ι.app i).hom.map_smul s a).trans (hxy.trans ((c.ι.app j).hom.map_smul s b).symm)
  obtain ⟨k, f, g, e⟩ := Concrete.isColimit_exists_of_rep_eq F hc _ _ he
  apply Concrete.isColimit_rep_eq_of_exists F a b
  exact ⟨k, f, g, h k (((F.map f).hom.map_smul s a).symm.trans
    (e.trans ((F.map g).hom.map_smul s b)))⟩

end

section
open ADIV
local notation "A" => ℤ[X]
local notation "t" => (X + 1 : A)
local notation "Y₀" => Spec (CommRingCat.of ℤ)
variable {G : Prism A} (N : Normalized G) (f : Y₀ ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

private theorem six_smooth (hG : CyclotomicData G) : Smooth f := by
  let U := AffineEtale.whole (CommRingCat.of ℤ)
  have hx : G.I = Ideal.span {X - C (1 : ℤ)} := by rw [hG.ideal, C_1]
  let e := (Ideal.quotEquivOfEq hx).trans (quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  have he : chartScalars f U = e.toRingHom := by
    have h : (chartScalars f U).comp e.symm.toRingHom = RingHom.id ℤ := Subsingleton.elim _ _
    exact RingHom.ext fun z => (congrArg (chartScalars f U) (e.symm_apply_apply z).symm).trans
      (RingHom.congr_fun h (e z))
  have hf : f = Spec.map e.toCommRingCatIso.hom := by
    have m := chartScalars_map f U
    rw [he] at m
    exact (Category.id_comp f).symm.trans m.symm
  rw [hf]
  infer_instance

private def six_terminal : IsTerminal (AffineEtale.whole (CommRingCat.of ℤ)) := by
  let U := AffineEtale.whole (CommRingCat.of ℤ)
  have : IsIso U.hom := inferInstanceAs (IsIso (𝟙 (Y₀)))
  refine IsTerminal.ofUniqueHom (fun V =>
    MorphismProperty.CostructuredArrow.homMk (Spec.preimage V.hom).op trivial
      ((Category.comp_id _).trans (Spec.map_preimage _))) ?_
  intro V m
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  apply Spec.map_injective
  apply (cancel_mono U.hom).mp
  exact (Foundations.ChartSite.EtaleChart.affineEtale_w m).trans
    ((Category.comp_id _).trans (Spec.map_preimage _)).symm

variable [Smooth f]

private theorem six_regular (hG : CyclotomicData G) (C : Chart f) (n : ℕ) :
    IsSMulRegular (((completedLevels f N .all).obj C).obj (.mk n)) t := by
  let P := Basis.chartPresentation f C n
  let _ := FactorialLimit.limitAlgebra (P.system N .all) A
  obtain ⟨e⟩ := gl351_level N .all C (.mk n) P rfl
  have hr : IsSMulRegular (P.system N .all).limit (N.d 2 ^ 1) :=
    P.cartier_regular N .all 2 1 (by decide) (by decide)
  have hd : N.d 2 ∈ Ideal.span {t} := by
    rw [← cyclotomic_two, ← hG.divisor 2 (by decide), ← N.generates 2 (by decide)]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hd
  rw [pow_one, ← hb] at hr
  exact (e.toLinearEquiv.isSMulRegular_congr t).mp hr.of_mul

private theorem six_affine_regular (hG : CyclotomicData G) (n : ℕ) (U : (Y₀).AffineEtaleᵒᵖ) :
    IsSMulRegular (((Functor.lan (Chart.toAffineEtale f)).obj
      ((normalizedCochains (completedLevels f N .all)).X n)).obj U) t := by
  obtain ⟨hf, ⟨hc⟩⟩ := generatingSetCocone_filtered (f := f) (completedLevels f N .all) n U.unop
  refine gl2122_colim t _ _ hc ?_
  intro V
  have h := six_regular N f hG ((GeneratingSet.toChart U.unop).obj V) n
  exact fun _ _ hxy => Subtype.ext (h (congrArg Subtype.val hxy))

end

/-- Paper: Complete Proposition II.2.3.1.2, p. 165. The intersection of the divisors of orders two
and six, second assertion: `H^0(C_A^et(X) ⊗^L_A A/(t))[3] ≠ 0`, the `3`-torsion submodule of the
zeroth cohomology `A`-module is nonzero. -/
theorem six_point_etale (G : Prism ℤ[X]) (N : Normalized G) (_hG : CyclotomicData G)
    (f : Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (ℤ[X] ⧸ G.I))) :
    Submodule.torsionBy ℤ[X]
      ((cohomologyModule 0).obj
        ((derivedReduceBy (Ideal.span {(X + 1 : ℤ[X])})).obj (etaleCohomology f N .all)))
      (3 : ℤ[X]) ≠ ⊥ := by
  have : Smooth f := six_smooth f _hG
  let J := Scheme.AffineEtale.topology (Spec (CommRingCat.of ℤ))
  have : (sheafToPresheaf J (ModuleCat.{0} ℤ[X])).Linear ℤ[X] := ⟨fun _ _ => rfl⟩
  have : (presheafToSheaf J (ModuleCat.{0} ℤ[X])).Linear ℤ[X] :=
    gl351_left_linear (sheafificationAdjunction J _)
  have : (globalSections ℤ[X] J).Linear ℤ[X] := by
    rw [Functor.linear_iff]
    intro Z r
    change limMap (r • 𝟙 Z.obj) = r • 𝟙 (limit Z.obj)
    apply limit.hom_ext
    intro j
    rw [limMap_π, Linear.smul_comp, Category.id_comp]
    exact (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (r • ·) (Category.comp_id _))
  have ht : (X + 1 : ℤ[X]) ≠ 0 := by
    simpa only [map_neg, map_one, sub_neg_eq_add] using X_sub_C_ne_zero (-1 : ℤ)
  let P := ((Functor.lan (Chart.toAffineEtale f) :
    (Chart f ⥤ ModuleCat.{0} ℤ[X]) ⥤ _).mapHomologicalComplex (.up ℕ)).obj
      (normalizedCochains (completedLevels f N .all))
  exact Six.of_section J P _ six_terminal (X + 1) 3 (fun _ _ h => mul_left_cancel₀ ht h)
    (six_affine_regular N f _hG) (fun B => gl351_scalar B (X + 1))
    (Six.section_class N f ⟨_hG.psi_X, _hG.divisor⟩ _hG.ideal (fun C => six_regular N f _hG C 0))

/-- Paper: Complete Example II.2.3.3.1, p. 168. Non-vacuity of the example: the field `𝔽₁₆` has an
element `α` of order `15`. -/
theorem exists_primitiveRoot_fifteen :
    ∃ α : GaloisField 2 4, IsPrimitiveRoot α 15 := by
  have hc : Nat.card (GaloisField 2 4)ˣ = 15 := by
    rw [Nat.card_units, GaloisField.card 2 4 (by norm_num)]
    norm_num
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 4)ˣ)
  refine ⟨g, ?_⟩
  rw [hc] at hg
  have := IsPrimitiveRoot.orderOf g
  rw [hg] at this
  exact IsPrimitiveRoot.coe_units_iff.mpr this

/-- Paper: Complete Proposition II.2.3.1.2, p. 165, Example II.2.3.3.1 and Corollary II.2.3.3.2,
p. 168. Joint non-vacuity: one normalized prism with the cyclotomic data carries a smooth map from
`Spec ℤ` (evaluation at `q = 1`), a smooth map from `Spec ℤ[1/2]`, an element `α ∈ 𝔽₁₆` of order
`15`, and for every `r ≥ 15` a nonzero generator `c` of the ideal `I^r 𝔣_r`. -/
theorem cyclotomicWitness :
    ∃ (G : Prism ℤ[X]) (_ : Normalized G), CyclotomicData G ∧
      (∃ f : Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (ℤ[X] ⧸ G.I)), Smooth f) ∧
      (∃ f : Spec (CommRingCat.of (Localization.Away (2 : ℤ))) ⟶
          Spec (CommRingCat.of (ℤ[X] ⧸ G.I)), Smooth f) ∧
      (∃ α : GaloisField 2 4, IsPrimitiveRoot α 15) ∧
      ∀ r : ℕ+, 15 ≤ r → ∃ c : ℤ[X], c ≠ 0 ∧
        Ideal.span {c} = G.I ^ (r : ℕ) * factorialIdeal G r := by
  obtain ⟨G, N, h⟩ := exists_cyclotomicData
  have hI : G.I = Ideal.span {X - C (1 : ℤ)} := by rw [h.ideal, C_1]
  let e : Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (ℤ[X] ⧸ G.I)) :=
    Spec.map ((Ideal.quotEquivOfEq hI).trans
      (quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv).toCommRingCatIso.hom
  have he : IsIso e := inferInstance
  refine ⟨G, N, h, ⟨e, inferInstance⟩, ⟨Spec.map (CommRingCat.ofHom
    (algebraMap ℤ (Localization.Away (2 : ℤ)))) ≫ e, ?_⟩, exists_primitiveRoot_fifteen,
    fun r _ => ?_⟩
  · infer_instance
  · have hd (n : ℕ) (hn : 1 < n) : N.d n ≠ 0 := (N.regular n hn).ne_zero
    have hb : N.b r ≠ 0 := by
      rw [Normalized.b, ADIV.MixedOrders.weight]
      exact Finset.prod_ne_zero_iff.mpr fun n hn =>
        pow_ne_zero _ (hd n (Finset.mem_Icc.mp hn).1)
    refine ⟨(X - C 1) ^ (r : ℕ) * N.b r, mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hb, ?_⟩
    rw [hI, N.factorialIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]

end SixPoint

/-! ### Theorem II.2.3.2.1 -/

section CrystallineComparison

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

section

open CategoryTheory.Pretriangulated CochainComplex.DerivedExtensionScalars
open scoped Pointwise

universe v

private theorem gl324_zero_iff {D : Type*} [Category* D] [HasZeroMorphisms D] (Y : D) :
    IsZero Y ↔ IsIso (0 : Y ⟶ Y) :=
  (IsZero.iff_id_eq_zero Y).trans ⟨(isIsoZeroSelfEquiv Y).symm, isIsoZeroSelfEquiv Y⟩

private theorem gl324_restrict_zero {B : Type u} [CommRing B] (φ : A →+* B)
    (T : CochainComplex (ModuleCat.{max u v} B) ℤ) :
    IsZero (DerivedCategory.Q.obj T) ↔ IsZero (DerivedCategory.Q.obj
      (((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj T)) := by
  have e := HomologicalComplex.quasiIso_map_iff_of_preservesHomology (0 : T ⟶ T)
    (ModuleCat.restrictScalars φ)
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← DerivedCategory.isIso_Q_map_iff_quasiIso,
    Functor.map_zero, Functor.map_zero, Functor.map_zero] at e
  exact (gl324_zero_iff _).trans (e.symm.trans (gl324_zero_iff _).symm)

private theorem gl324_scalar_congr {D : Type*} [Category* D] [Preadditive D] [Linear A D]
    {Y Z : D} (e : Y ≅ Z) (s : A) :
    IsIso (s • 𝟙 Y) ↔ IsIso (s • 𝟙 Z) := by
  rw [← isIso_comp_right_iff _ e.hom, Linear.smul_comp, Category.id_comp,
    ← isIso_comp_left_iff e.hom (s • 𝟙 Z), Linear.comp_smul, Category.comp_id]

/-- On a termwise flat model the quotient by a regular scalar is its cone.
For the zero ideal one uses the quotient map itself. -/
private theorem gl324_flat_criterion (I : Ideal A) (s : A) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) (P : CochainComplex (ModuleCat.{max u v} A) ℤ)
    (hf : ∀ i, Module.Flat A (P.X i)) :
    IsZero (DerivedCategory.Q.obj (((ModuleCat.extendScalars.{u,u,max u v} (Ideal.Quotient.mk I)
      ⋙ ModuleCat.restrictScalars (Ideal.Quotient.mk I)).mapHomologicalComplex _).obj P)) ↔
      IsIso (s • 𝟙 (DerivedCategory.Q.obj P)) := by
  let φ := Ideal.Quotient.mk I
  let V := ModuleCat.extendScalars.{u,u,max u v} φ ⋙ ModuleCat.restrictScalars φ
  let η := (ModuleCat.extendRestrictScalarsAdj.{max u v, u, u} φ).unit
  let q (L : ModuleCat.{max u v} A) : V.obj L ≃ₗ[A] L ⧸ (I • (⊤ : Submodule A L)) :=
    TensorProduct.quotTensorEquivQuotSMul L I
  have hq (L : ModuleCat.{max u v} A) (x : L) :
      q L (η.app L x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x
  have hker (L : ModuleCat.{max u v} A) (x : L) :
      η.app L x = 0 ↔ x ∈ s • (⊤ : Submodule A L) := by
    rw [← (q L).map_eq_zero_iff, hq, Submodule.Quotient.mk_eq_zero, hs,
      Submodule.ideal_span_singleton_smul]
  have hepi (L : ModuleCat.{max u v} A) : Epi (η.app L) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (q L z)
    exact ⟨x, (q L).injective ((hq L x).trans hx)⟩
  let ρ : P ⟶ (V.mapHomologicalComplex (.up ℤ)).obj P :=
    { f n := η.app (P.X n)
      comm' _ _ _ := (η.naturality _).symm }
  rcases hr with rfl | hr
  · have (n : ℤ) : IsIso (ρ.f n) := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (ModuleCat.epi_iff_surjective _).mp (hepi _)⟩
      intro x hx
      simpa only [zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot] using (hker _ x).mp hx
    have : IsIso ρ := HomologicalComplex.Hom.isIso_of_components _
    rw [zero_smul, ← gl324_zero_iff]
    exact (DerivedCategory.Q.mapIso (asIso ρ)).symm.isZero_iff
  · let S := ShortComplex.mk (s • 𝟙 P) ρ (by
      ext n x
      exact (hker (P.X n) _).mpr ⟨x, trivial, rfl⟩)
    have hS : S.ShortExact := by
      apply HomologicalComplex.shortExact_of_degreewise_shortExact
      intro n
      have hreg : IsSMulRegular (P.X n) s :=
        Module.Flat.isSMulRegular_of_isRegular ((Commute.isRegular_iff (Commute.all s)).mpr hr)
      refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr hreg) (hepi _)
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨y, _, hy⟩ := (hker _ x).mp hx
      exact ⟨y, hy⟩
    rw [← DerivedCategory.Q.map_id P, ← Functor.map_smul]
    exact Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished hS)

/-- Reduction vanishes exactly when the generator acts invertibly, in either universe. -/
private theorem gl324_criterion (I : Ideal A) (s : A) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) (W : DerivedCategory (ModuleCat.{max u v} A)) :
    IsZero ((totalDerivedExtensionScalars.{u,u,v} (Ideal.Quotient.mk I)).functor.obj W) ↔
      IsIso (s • 𝟙 W) := by
  obtain ⟨P, p, hP, hf, hqp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,v}
    (DerivedCategory.Q.objPreimage W)
  let e : DerivedCategory.Q.obj P ≅ W :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso W
  let D := totalDerivedExtensionScalars.{u,u,v} (Ideal.Quotient.mk I)
  have hi := D.comparison_isIso_of_kFlat P hP
  let a := D.functor.mapIso e.symm ≪≫ asIso (D.comparison.app P)
  exact a.isZero_iff.trans ((gl324_restrict_zero.{u,v} (Ideal.Quotient.mk I)
    (((ModuleCat.extendScalars.{u,u,max u v} (Ideal.Quotient.mk I)).mapHomologicalComplex _).obj P)).trans
      ((gl324_flat_criterion.{u,v} I s hs hr P hf).trans (gl324_scalar_congr e s)))

private theorem gl324_reflect_scalar (s : A) (W : DerivedCategory (ModuleCat.{u} A))
    (h : IsIso (s • 𝟙 ((ModuleCat.uliftFunctor.{u+1,u} A).mapDerivedCategory.obj W))) :
    IsIso (s • 𝟙 W) := by
  let F := ModuleCat.uliftFunctor.{u+1,u} A
  let P := DerivedCategory.Q.objPreimage W
  let e : DerivedCategory.Q.obj P ≅ W := DerivedCategory.Q.objObjPreimageIso W
  let a := F.mapDerivedCategory.mapIso e.symm ≪≫ F.mapDerivedCategoryFactors.app P
  have ha := (gl324_scalar_congr a s).mp h
  apply (gl324_scalar_congr e s).mp
  rw [← DerivedCategory.Q.map_id P, ← Functor.map_smul,
    DerivedCategory.isIso_Q_map_iff_quasiIso,
    ← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F,
    ← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, CategoryTheory.Functor.map_id,
    Functor.map_smul, CategoryTheory.Functor.map_id]
  exact ha

include N in
private theorem gl324_reflect_reduction {P T : DerivedCategory (ModuleCat.{u} A)} (g : P ⟶ T)
    (h : IsIso ((liftedBaseChange (Ideal.Quotient.mk G.I)).map
      ((ModuleCat.uliftFunctor.{u+1,u} A).mapDerivedCategory.map g))) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map g) := by
  obtain ⟨s, hs, hr⟩ : ∃ s : A, G.I = Ideal.span {s} ∧ (s = 0 ∨ IsLeftRegular s) := by
    rcases N.principal with hI | ⟨s, hr, hs⟩
    · exact ⟨0, hI.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr hr⟩
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle g
  let F := (ModuleCat.uliftFunctor.{u+1,u} A).mapDerivedCategory
  let B := (totalDerivedExtensionScalars.{u,u,u+1} (Ideal.Quotient.mk G.I)).functor
  let D := (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)).functor
  have hz : IsZero (B.obj (F.obj W)) :=
    Triangle.isZero₃_of_isIso₁ _ (B.map_distinguished _ (F.map_distinguished _ hd)) h
  exact (Triangle.isZero₃_iff_isIso₁ _ (D.map_distinguished _ hd)).mp
    ((gl324_criterion.{u,0} G.I s hs hr W).mpr (gl324_reflect_scalar s W
      ((gl324_criterion.{u,u+1} G.I s hs hr (F.obj W)).mp hz)))

include N in
private theorem gl324_unlift {P T : CochainComplex (ModuleCat.{u} A) ℕ} (g : P ⟶ T)
    (h : IsIso ((liftedReduction G).map g)) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map
      (DerivedCategory.Q.map (HomologicalComplex.extendMap g ComplexShape.embeddingUpNat))) := by
  let F := ModuleCat.uliftFunctor.{u+1,u} A
  let B := liftedBaseChange (Ideal.Quotient.mk G.I)
  let D := DerivedCategory.Q ⋙ B
  let i := ComplexShape.embeddingUpNat
  apply gl324_reflect_reduction N
  apply (NatIso.isIso_map_iff (Functor.isoWhiskerRight F.mapDerivedCategoryFactors B)
    (HomologicalComplex.extendMap g i)).mpr
  have hn := HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality F P g i
  have ht := congrArg D.map hn
  rw [D.map_comp, D.map_comp] at ht
  apply (isIso_comp_right_iff _ (D.map (HomologicalComplex.mapHomologicalComplexExtendIso
    F T i).inv)).mp
  exact (congrArg IsIso ht).mpr (IsIso.comp_isIso' (by infer_instance) h)

private theorem gl324_norm_iso {M M' : CosimplicialObject (ModuleCat.{u} A)}
    (g : M ⟶ M') [IsIso g] (n : ℕ) :
    IsIso (ModuleCat.ofHom (((g.app (.mk n)).hom).restrict (normMap_mem g n))) := by
  let e := asIso g
  refine ⟨ModuleCat.ofHom ((e.inv.app (.mk n)).hom.restrict (normMap_mem e.inv n)), ?_, ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom (e.app (.mk n)).hom_inv_id x.val
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom (e.app (.mk n)).inv_hom_id x.val

private theorem gl324_presentation_iso [Smooth f] (C : Chart f) :
    IsIso (presentationComparison f N k C) := by
  have := completedComparison_isIso f N k
  have (n : ℕ) : IsIso ((presentationComparison f N k C).f n) :=
    gl324_norm_iso ((completedComparison f N k).app C) n
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem gl324_square {D E : Type*} [Category* D] [Category* E] (L : D ⥤ E)
    {P Q R S : D} {a : P ⟶ Q} {b : Q ⟶ S} {c : P ⟶ R} {d : R ⟶ S}
    (h : a ≫ b = c ≫ d) (ha : IsIso (L.map a)) (hb : IsIso b) (hc : IsIso c) :
    IsIso (L.map d) := by
  rw [← isIso_comp_left_iff (L.map c), ← L.map_comp, ← h, L.map_comp]
  infer_instance

end

/-- Paper: Complete Theorem II.2.3.2.1, p. 166, first arrow of (II.2.3.2.1). For an `I`-crystalline
normalized prism, a smooth `X` over `A₀` and a presentation `(U, V)` of an affine étale `U` over
`X`, the map `C_{H_A,V}(R) ⊗^L_A A₀ → C_{H_A}(R) ⊗^L_A A₀` to the filtered colimit over the
generating sets (`chartToAffineNat`) is an equivalence in `D(A₀)`, `R = Γ(U, O_U)`. -/
theorem fac_classical_chart_iso [Smooth f] (_hc : G.IsICrystalline) (C : Chart f) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map
      (DerivedCategory.Q.map (HomologicalComplex.extendMap
        (chartToAffineNat (completedLevels f N k) C) ComplexShape.embeddingUpNat))) := by
  obtain ⟨_, _, hu, _⟩ := fac_classical_natural N k _hc
  obtain ⟨ω, hw⟩ := affineComplex_restriction f N k
  let V := (Chart.toPresentation (f := f)).obj C
  let L := liftedReduction G
  have hp := gl324_presentation_iso f N k C
  have hu' : IsIso (L.map ((presentationToSmooth N k).app V)) := hu V
  apply gl324_unlift N
  exact gl324_square L (hw C) hu' (ω.app (op C.U)).isIso_hom hp

section

open CategoryTheory.Pretriangulated CochainComplex.DerivedExtensionScalars
open ADIV.PrimeComparison.CrystallineTower.Finite (formsFunctor)
attribute [local instance] extendScalars_additive

include N in
/-- For this principal quotient a quasi-isomorphism between termwise flat
complexes remains a quasi-isomorphism after ordinary base change. -/
private theorem gl341_flat_map {P T : CochainComplex (ModuleCat.{u+1} A) ℤ}
    (p : P ⟶ T) (hp : QuasiIso p) (hP : ∀ i, Module.Flat A (P.X i))
    (hT : ∀ i, Module.Flat A (T.X i)) :
    IsIso (DerivedCategory.Q.map
      (((ModuleCat.extendScalars.{u,u,u+1} (Ideal.Quotient.mk G.I)).mapHomologicalComplex _).map p)) := by
  obtain ⟨s, hs, hr⟩ : ∃ s : A, G.I = Ideal.span {s} ∧ (s = 0 ∨ IsLeftRegular s) := by
    rcases N.principal with hI | ⟨s, hr, hs⟩
    · exact ⟨0, hI.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr hr⟩
  let K := CochainComplex.mappingCone p
  have hf (i : ℤ) : Module.Flat A (K.X i) := by
    have : Module.Flat A (P.X (i + 1) × T.X i) := Module.Flat.prod
    exact Module.Flat.of_linearEquiv
      ((HomologicalComplex.homotopyCofiber.XIsoBiprod p i (i + 1) rfl ≪≫
        ModuleCat.biprodIsoProd _ _).toLinearEquiv)
  have hz : IsZero (DerivedCategory.Q.obj K) :=
    Triangle.isZero₃_of_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished p)
      (inferInstanceAs (IsIso (DerivedCategory.Q.map p)))
  have hi : IsIso (s • 𝟙 (DerivedCategory.Q.obj K)) := by
    rw [hz.eq_of_src (s • 𝟙 _) (𝟙 _)]
    infer_instance
  let F := ModuleCat.extendScalars.{u,u,u+1} (Ideal.Quotient.mk G.I)
  let : F.Additive := extendScalars_additive (Ideal.Quotient.mk G.I)
  have h := (gl324_restrict_zero.{u,u+1} (Ideal.Quotient.mk G.I)
    ((F.mapHomologicalComplex _).obj K)).mpr
      ((gl324_flat_criterion.{u,u+1} G.I s hs hr K hf).mpr hi)
  exact (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished
    ((F.mapHomologicalComplex _).map p))).mp
      ((DerivedCategory.Q.mapIso
        (CochainComplex.mappingCone.mapHomologicalComplexIso p F)).isZero_iff.mp h)

include N in
/-- Compute the large derived reduction on a termwise flat complex. -/
private theorem gl341_flat_model (T : CochainComplex (ModuleCat.{u+1} A) ℤ)
    (hT : ∀ i, Module.Flat A (T.X i)) :
    Nonempty ((liftedBaseChange (Ideal.Quotient.mk G.I)).obj (DerivedCategory.Q.obj T) ≅
      DerivedCategory.Q.obj
        (((ModuleCat.extendScalars.{u,u,u+1} (Ideal.Quotient.mk G.I)).mapHomologicalComplex _).obj T)) := by
  obtain ⟨P, p, hP, hf, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u+1} T
  let D := totalDerivedExtensionScalars.{u,u,u+1} (Ideal.Quotient.mk G.I)
  have := D.comparison_isIso_of_kFlat P hP
  let F := ModuleCat.extendScalars.{u,u,u+1} (Ideal.Quotient.mk G.I)
  have hi := gl341_flat_map N p hp hf hT
  exact ⟨D.functor.mapIso (asIso (DerivedCategory.Q.map p)).symm ≪≫
    asIso (D.comparison.app P) ≪≫
      @asIso _ _ _ _ (DerivedCategory.Q.map ((F.mapHomologicalComplex _).map p)) hi⟩

/-- Ordinary base change commutes with increasing the universe of modules. -/
private def gl341_tensor_lift {B : Type u} [CommRing B] (φ : A →+* B)
    (P : CochainComplex (ModuleCat.{u} A) ℤ) :
    ((ModuleCat.extendScalars.{u,u,u+1} φ).mapHomologicalComplex _).obj
        (((ModuleCat.uliftFunctor.{u+1,u} A).mapHomologicalComplex _).obj P) ≅
      ((ModuleCat.uliftFunctor.{u+1,u} B).mapHomologicalComplex _).obj
        (((ModuleCat.extendScalars.{u,u,u} φ).mapHomologicalComplex _).obj P) := by
  letI := φ.toAlgebra
  let e (M : ModuleCat.{u} A) :
      (ModuleCat.extendScalars.{u,u,u+1} φ).obj ((ModuleCat.uliftFunctor.{u+1,u} A).obj M) ≅
        (ModuleCat.uliftFunctor.{u+1,u} B).obj ((ModuleCat.extendScalars.{u,u,u} φ).obj M) :=
    LinearEquiv.toModuleIso
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
        (ULift.moduleEquiv (R := A) (M := M))).trans
        (ULift.moduleEquiv (R := B) (M := TensorProduct A B M)).symm)
  refine HomologicalComplex.Hom.isoOfComponents (fun i => e (P.X i)) ?_
  intro i j _
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  rfl

/-- Descend an isomorphism with bounded below target by representing it by a
chain map into an injective resolution, then using fullness on cochains. -/
private theorem gl341_descend {B : Type u} [CommRing B]
    (P T : CochainComplex (ModuleCat.{u} B) ℤ) [T.IsStrictlyGE 0]
    (e : DerivedCategory.Q.obj (((ModuleCat.uliftFunctor.{u+1,u} B).mapHomologicalComplex _).obj P) ≅
      DerivedCategory.Q.obj (((ModuleCat.uliftFunctor.{u+1,u} B).mapHomologicalComplex _).obj T)) :
    Nonempty (DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj T) := by
  let F := ModuleCat.uliftFunctor.{u+1,u} B
  let U := F.mapHomologicalComplex (ComplexShape.up ℤ)
  obtain ⟨I, t, ht, hI, hb⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective T 0
  have : CochainComplex.IsStrictlyGE (U.obj I) 0 :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff I F 0).mpr hb
  have (n : ℤ) : Injective ((U.obj I).X n) := F.injective_obj_of_injective (hI n)
  have := CochainComplex.isKInjective_of_injective (U.obj I) 0
  let H := HomotopyCategory.quotient (ModuleCat.{u+1} B) (ComplexShape.up ℤ)
  let a := DerivedCategory.quotientCompQhIso (ModuleCat.{u+1} B)
  have hu : QuasiIso (U.map t) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology t F).mpr ht
  let b := a.app (U.obj P) ≪≫ e ≪≫ asIso (DerivedCategory.Q.map (U.map t)) ≪≫
    (a.app (U.obj I)).symm
  obtain ⟨v, hv⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    (H.obj (U.obj P)) (U.obj I)).surjective b.hom
  obtain ⟨g, rfl⟩ := H.map_surjective v
  have hi : IsIso (DerivedCategory.Q.map g) :=
    (NatIso.isIso_map_iff a g).mp ((congrArg IsIso hv).mpr b.isIso_hom)
  obtain ⟨w, hw⟩ := U.map_surjective g
  have hg : QuasiIso w := by
    rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F,
      ← DerivedCategory.isIso_Q_map_iff_quasiIso]
    rw [← hw] at hi
    exact hi
  exact ⟨asIso (DerivedCategory.Q.map w) ≪≫ (asIso (DerivedCategory.Q.map t)).symm⟩

include N in
private theorem gl341_small_model (K : CochainComplex (ModuleCat.{u} A) ℕ)
    (L : CochainComplex (ModuleCat.{u} (A ⧸ G.I)) ℕ)
    (e : (liftedReduction G).obj K ≅ representedBy.obj
      (((ModuleCat.uliftFunctor.{u+1,u} (A ⧸ G.I)).mapHomologicalComplex _).obj L)) :
    Nonempty ((derivedBaseChange (Ideal.Quotient.mk G.I)).obj (representedBy.obj K) ≅
      representedBy.obj L) := by
  let i := ComplexShape.embeddingUpNat
  let φ := Ideal.Quotient.mk G.I
  let U := ModuleCat.uliftFunctor.{u+1,u} A
  let V := ModuleCat.uliftFunctor.{u+1,u} (A ⧸ G.I)
  let F := ModuleCat.extendScalars.{u,u,u} φ
  let D := totalDerivedExtensionScalars.{u,u,0} φ
  let B := liftedBaseChange φ
  obtain ⟨P, p, hP, hf, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,0} (K.extend i)
  have := D.comparison_isIso_of_kFlat P hP
  let T := (U.mapHomologicalComplex (.up ℤ)).obj P
  have hT (n : ℤ) : Module.Flat A (T.X n) :=
    inferInstanceAs (Module.Flat A (ULift.{u+1} (P.X n)))
  obtain ⟨a⟩ := gl341_flat_model N T hT
  have hu : QuasiIso ((U.mapHomologicalComplex (.up ℤ)).map p) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology p U).mpr hp
  let b := asIso (DerivedCategory.Q.map ((U.mapHomologicalComplex (.up ℤ)).map p)) ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.mapHomologicalComplexExtendIso U K i).symm
  obtain ⟨c⟩ := gl341_descend ((F.mapHomologicalComplex _).obj P) (L.extend i)
    (DerivedCategory.Q.mapIso (gl341_tensor_lift φ P).symm ≪≫ a.symm ≪≫
      B.mapIso b ≪≫ e ≪≫
        DerivedCategory.Q.mapIso (HomologicalComplex.mapHomologicalComplexExtendIso V L i))
  exact ⟨D.functor.mapIso (asIso (DerivedCategory.Q.map p)).symm ≪≫ asIso (D.comparison.app P) ≪≫ c⟩

private theorem gl341_identify {B : Type u} [CommRing B] (R : SmoothAlgebra B)
    (K : DerivedCategory (ModuleCat.{u} B))
    (e : K ≅ representedBy.obj ((formsFunctor B).obj R.ring))
    (d : crystallineDiagram B ≅ formsDiagram B)
    (hcr : Nonempty ((crystallineDiagram B).obj R ≅ DerivedCategory.Plus.ι.obj
      (crystallineModules (Spec.map (CommRingCat.ofHom (algebraMap B R.ring))))))
    (hdr : Nonempty (DerivedCategory.Q.obj (((formsFunctor B).obj R.ring).extend
      ComplexShape.embeddingUpNat) ≅
        zariskiDeRhamCohomology (Spec.map (CommRingCat.ofHom (algebraMap B R.ring))))) :
    IdentifiesWithCrystallineDeRham K (Spec.map (CommRingCat.ofHom (algebraMap B R.ring))) := by
  obtain ⟨a⟩ := hcr
  refine ⟨(formsFunctor B).obj R.ring, ⟨e.symm⟩, ?_, hdr⟩
  refine ⟨DerivedCategory.Plus.ι.preimageIso ?_⟩
  rw [GlobalCris.toDerivedPlus_obj]
  exact (d.app R).symm ≪≫ a

private theorem gl341_transport {B : Type u} [CommRing B] {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of B)} {K L : DerivedCategory (ModuleCat.{u} B)}
    (a : K ≅ L) (h : IdentifiesWithCrystallineDeRham K g) :
    IdentifiesWithCrystallineDeRham L g := by
  obtain ⟨P, ⟨e⟩, hp⟩ := h
  exact ⟨P, ⟨e ≪≫ a⟩, hp⟩

end

/-- Paper: Complete Theorem II.2.3.2.1, p. 166, remaining arrows of (II.2.3.2.1). For an
`I`-crystalline normalized prism, `X` smooth over `A₀` and a presentation `(U, V)` of an affine
étale `U` over `X`, `C_{H_A,V}(R) ⊗^L_A A₀` (and so also `C_{H_A}(R) ⊗^L_A A₀`) is identified with
the crystalline cohomology `RΓ((U/A₀)_cris, 𝒪_cris)` over `(A₀, 0)` and with `RΓ(U_Zar,
Ω^•_{U/A₀})`, which for affine `U` is `Ω^•_{R/A₀}`.

Deviation: `Ω^•_{R/A₀}` is written as the Zariski hypercohomology of the sheaf of relative forms
on the affine scheme `U` (the sheaves of forms are quasi-coherent, hence acyclic on `U`); the
identifications are asserted to exist (`IdentifiesWithCrystallineDeRham`). Their naturality in all
smooth affine `A₀`-schemes and in the polynomial presentations, the products and the value on the
diagonal are in `fac_classical_natural` (`Globalisation.Functoriality`). -/
theorem fac_classical_chart_identification [Smooth f] (_hc : G.IsICrystalline) (C : Chart f) :
    IdentifiesWithCrystallineDeRham ((derivedBaseChange (Ideal.Quotient.mk G.I)).obj
      (DerivedCategory.Q.obj ((cechNatAt (completedLevels f N k) C).extend
        ComplexShape.embeddingUpNat))) (C.U.hom ≫ f) ∧
    IdentifiesWithCrystallineDeRham ((derivedBaseChange (Ideal.Quotient.mk G.I)).obj
      (DerivedCategory.Q.obj ((affineNatAt (completedLevels f N k) C.U).extend
        ComplexShape.embeddingUpNat))) (C.U.hom ≫ f) := by
  obtain ⟨e, d, _⟩ := fac_classical_natural N k _hc
  obtain ⟨ω, _⟩ := affineComplex_restriction f N k
  let R := (toSmoothAlgebra f).obj (op C.U)
  let L := (ADIV.PrimeComparison.CrystallineTower.Finite.formsFunctor (A ⧸ G.I)).obj R.ring
  obtain ⟨a⟩ := gl341_small_model N (affineNatAt (completedLevels f N k) C.U) L
    ((liftedReduction G).mapIso (ω.app (op C.U)).symm ≪≫ (e ≪≫ d).app R)
  have ha := gl341_identify R _ a d (crystallineDiagram_iso R) (formsDiagram_iso R)
  have hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R.ring)) = C.U.hom ≫ f :=
    chartScalars_map f C.U
  rw [hg] at ha
  have h := fac_classical_chart_iso f N k _hc C
  let a' := asIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map
    (DerivedCategory.Q.map (HomologicalComplex.extendMap
      (chartToAffineNat (completedLevels f N k) C) ComplexShape.embeddingUpNat)))
  exact ⟨gl341_transport a'.symm ha, ha⟩

section

open ADIV ADIV.AllOrders
variable [Smooth f]

private theorem gl2122_chartRegular (C : Chart f) (h : A) (hh : IsLeftRegular h)
    (hI : G.I = Ideal.span {h}) (n : ℕ) :
    IsSMulRegular (((normalizedCochains (completedLevels f N k)).X n).obj C) h := by
  let P := Basis.chartPresentation f C n
  let _ := FactorialLimit.limitAlgebra (P.system N k) A
  obtain ⟨e⟩ := gl351_level N k C (.mk n) P rfl
  have hr : IsSMulRegular (P.system N k).limit h := by
    intro x y hxy
    apply P.fac_regular_h N k h hh hI
    exact (Algebra.smul_def h x).symm.trans (hxy.trans (Algebra.smul_def h y))
  have hi := (e.toLinearEquiv.isSMulRegular_congr h).mp hr
  change IsSMulRegular (Foundations.ChartSite.cosimplicialNormSubmodule
    ((completedLevels f N k).obj C) n) h
  exact fun _ _ hxy => Subtype.ext (hi (congrArg Subtype.val hxy))

private theorem gl2122_atRegular (U : X.AffineEtale) (s : A) (hs : IsLeftRegular s)
    (hI : G.I = Ideal.span {s}) (n : ℕ) :
    IsSMulRegular ((affineNatAt (completedLevels f N k) U).X n) s := by
  obtain ⟨hf, ⟨h⟩⟩ := generatingSetCocone_filtered (f := f) (completedLevels f N k) n U
  exact gl2122_colim s _ _ h (fun j =>
    gl2122_chartRegular f N k ((GeneratingSet.toChart U).obj j) s hs hI n)

private theorem gl2122_extend (P : CochainComplex (ModuleCat.{u} A) ℕ) (s : A)
    (h : ∀ n, IsSMulRegular (P.X n) s) (i : ℤ) :
    IsSMulRegular ((P.extend ComplexShape.embeddingUpNat).X i) s := by
  let e := ComplexShape.embeddingUpNat
  by_cases hi : ∃ n, e.f n = i
  · obtain ⟨n, hn⟩ := hi
    exact ((P.extendXIso e hn).toLinearEquiv.isSMulRegular_congr s).mpr (h n)
  · have := ModuleCat.subsingleton_of_isZero (P.isZero_extend_X e i (fun n he => hi ⟨n,he⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem gl2122_regular (s : A) (hs : IsLeftRegular s) (hI : G.I = Ideal.span {s})
    (i : ℤ) (c : X.AffineEtaleᵒᵖ) : IsSMulRegular (((affineComplex f N k).obj.X i).obj c) s := by
  let K := ((Functor.lan (Chart.toAffineEtale f) : (Chart f ⥤ ModuleCat.{u} A) ⥤
    _).mapHomologicalComplex (.up ℕ)).obj (normalizedCochains (completedLevels f N k))
  let E := (evaluation _ (ModuleCat.{u} A)).obj c
  let e := HomologicalComplex.mapHomologicalComplexExtendIso E K ComplexShape.embeddingUpNat
  let b := (HomologicalComplex.eval _ _ i).mapIso e
  exact (b.toLinearEquiv.isSMulRegular_congr s).mp
    (gl2122_extend _ s (gl2122_atRegular f N k c.unop s hs hI) i)

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

-- The filtered comparison gives the actual unit map, without using
-- multiplicative naturality on the category of all smooth algebras.
private theorem gl2122_chartIso (hc : G.IsICrystalline) (C : Chart f) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map
      (DerivedCategory.Q.map (HomologicalComplex.extendMap
        (chartToAffineNat (completedLevels f N k) C) ComplexShape.embeddingUpNat))) := by
  have : (ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk G.I)).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{u} _).left_adjoint_additive
  apply Reduction.derived_of_ordinary
  · refine N.principal.imp_right ?_
    rintro ⟨s, hr, hs⟩
    exact ⟨s, hr, hs, gl2122_extend _ s (gl2122_chartRegular f N k C s hr hs),
      gl2122_extend _ s (gl2122_atRegular f N k C.U s hr hs)⟩
  · exact (HomologicalComplex.quasiIso_mapHomologicalComplex_map_extendMap_iff _ _ _).mpr
      ((Basis.presentationForms f N k hc).1 C)

private theorem gl2122_descent (hc : G.IsICrystalline) :
    ∃ s : A, G.I = Ideal.span {s} ∧ (s = 0 ∨ IsLeftRegular s) ∧
      QuasiIso (s • 𝟙 (CochainComplex.mappingCone
        (affineToDerivedSections f (completedLevels f N k)).hom)) := by
  obtain ⟨s, hs, hr⟩ : ∃ s : A, G.I = Ideal.span {s} ∧ (s = 0 ∨ IsLeftRegular s) := by
    rcases N.principal with hI | ⟨s, hr, hs⟩
    · exact ⟨0, hI.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr hr⟩
  obtain ⟨e⟩ := (Basis.presentationForms f N k hc).2
  exact ⟨s, hs, hr, Basis.affine_descent f N k s hs
    (hr.imp_right fun h => gl2122_regular f N k s h hs) e (Basis.forms_acyclic f)⟩

private theorem gl2122_etale (hc : G.IsICrystalline) :
    Nonempty ((reduceToBase G.I).obj (etaleCohomology f N k) ≅ zariskiDeRhamCohomology f) := by
  obtain ⟨s, hs, hr, hu⟩ := gl2122_descent f N k hc
  obtain ⟨a⟩ := Basis.etale_limit f N k gl324_criterion.{u,0} s hs hr hu
  obtain ⟨e⟩ := (Basis.presentationForms f N k hc).2
  obtain ⟨b⟩ := Basis.zariski_reduction f N k (N.principal.imp_right (by
    rintro ⟨x, h, hx⟩
    exact ⟨x, h, hx, gl2122_regular f N k x h hx⟩)) e
  obtain ⟨c⟩ := Basis.chartForms_limit f
  exact ⟨a ≪≫ b ≪≫ c⟩

end

/-- Paper: Complete §II.2.3.2, p. 167 (the paragraph after the proof of Theorem II.2.3.2.1). For an
`I`-crystalline normalized prism and `X` smooth over `A₀`, the canonical maps
`C_A^fac(X) → C_A^et(X)` (`facToEt`) and `C_A^Zar(X) → C_A^et(X)` (`zarToEt`) become equivalences
after derived reduction modulo every positive power of `I`; if `I = 0` they are equivalences. The
maps are fixed before reduction, so the equivalences are compatible as the power varies. -/
theorem comparisons [Smooth f] (_hc : G.IsICrystalline) :
    let s := facToEt f N k
    let z := zarToEt f N k
    (∀ m : ℕ+, IsIso ((reduceToBase (G.I ^ (m : ℕ))).map s) ∧
      IsIso ((reduceToBase (G.I ^ (m : ℕ))).map z)) ∧
    (G.I = ⊥ → IsIso s ∧ IsIso z) := by
  obtain ⟨s, hs, hr, hu⟩ := gl2122_descent f N k _hc
  exact Basis.comparisons_of_descent f N k gl324_criterion.{u,0}
    (gl2122_chartIso f N k _hc) s hs hr hu

/-- Paper: Complete Theorem II.2.3.2.1, p. 167, (II.2.3.2.2), first arrow. For an `I`-crystalline
normalized prism and `X` smooth over `A₀`, the canonical map
`C_A^fac(X) ⊗^L_A A₀ → C_A^et(X) ⊗^L_A A₀`, the reduction of `facToEt`, is an equivalence. -/
theorem fac_site_classical_equiv [Smooth f] (_hc : G.IsICrystalline) :
    IsIso ((reduceToBase G.I).map (facToEt f N k)) := by
  have h := ((comparisons f N k _hc).1 1).1
  rw [PNat.one_coe, pow_one] at h
  exact h

/-- Paper: Complete Theorem II.2.3.2.1, p. 167, (II.2.3.2.2), remaining arrows. For an
`I`-crystalline normalized prism and `X` smooth over `A₀`, both `C_A^fac(X) ⊗^L_A A₀` and
`C_A^et(X) ⊗^L_A A₀` are identified with the crystalline cohomology `RΓ((X/A₀)_cris, 𝒪_cris)`
over `(A₀, 0)` and with `RΓ(X_Zar, Ω^•_{X/A₀})`, `A₀`-linearly. The first identification is the
composite of the reduction of `facToEt` (`fac_site_classical_equiv`) with the second. -/
theorem fac_site_classical_identification [Smooth f] (_hc : G.IsICrystalline) :
    IdentifiesWithCrystallineDeRham ((reduceToBase G.I).obj (siteCohomology f N k)) f ∧
    IdentifiesWithCrystallineDeRham ((reduceToBase G.I).obj (etaleCohomology f N k)) f := by
  have h := (Basis.identifies_iff f _).mpr
    ⟨gl2122_etale f N k _hc, Basis.structure_crystal f⟩
  have := fac_site_classical_equiv f N k _hc
  exact ⟨gl341_transport (asIso ((reduceToBase G.I).map (facToEt f N k))).symm h, h⟩

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. Non-vacuity of the hypotheses of the theorem:
the integral prism `intPrism` (`I = 0`, `J_n = (dₙ)`) is `I`-crystalline and normalized, so the
hypotheses `Normalized G` and `G.IsICrystalline` are jointly satisfiable. -/
theorem exists_crystalline_normalized :
    ∃ (G : ADIV.AllOrders.Prism ℤ) (_ : ADIV.AllOrders.Normalized G), G.IsICrystalline :=
  ⟨ADIV.AllOrders.intPrism, ADIV.AllOrders.intNormalized,
    ADIV.AllOrders.intPrism_isICrystalline⟩

section

open KaehlerDifferential (deRhamComplex deRhamComplex_X)

/-- The identity algebra has nonzero functions and vanishing one-forms. -/
private theorem gl341_forms_nonzero (B : Type u) [CommRing B] [Nontrivial B] :
    ¬ IsZero (DerivedCategory.Q.obj ((deRhamComplex B B).extend
      ComplexShape.embeddingUpNat)) := by
  intro hz
  let K := deRhamComplex B B
  let i := ComplexShape.embeddingUpNat
  have h : K.ExactAt 0 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology,
      ← (K.extendHomologyIso i (j := 0) (j' := 0) rfl).isZero_iff]
    exact ((DerivedCategory.homologyFunctorFactors _ 0).app (K.extend i)).isZero_iff.mp
      ((DerivedCategory.homologyFunctor _ 0).map_isZero hz)
  have h₁ : Subsingleton (K.X 1) := by
    rw [deRhamComplex_X]
    have := KaehlerDifferential.subsingleton_of_surjective B B (fun b => ⟨b, rfl⟩)
    exact (exteriorPower.oneEquiv B (Ω[B⁄B])).injective.subsingleton
  rw [K.exactAt_iff' 0 0 1 (by simp) (by simp),
    ShortComplex.exact_iff_mono _ (K.shape 0 0 (by simp)), ModuleCat.mono_iff_injective] at h
  have h₀ : Subsingleton (K.X 0) := Function.Injective.subsingleton
    (f := ⇑(K.d 0 1)) h
  rw [deRhamComplex_X] at h₀
  have : Subsingleton B := (exteriorPower.zeroEquiv B (Ω[B⁄B])).surjective.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : B) 1)

private theorem gl341_base_identification (B : Type u) [CommRing B] [Nontrivial B]
    (d : crystallineDiagram B ≅ formsDiagram B) :
    let f := 𝟙 (Spec (CommRingCat.of B))
    IdentifiesWithCrystallineDeRham (zariskiDeRhamCohomology f) f ∧
      ¬ IsZero (zariskiDeRhamCohomology f) := by
  let R : SmoothAlgebra B := ⟨CommAlgCat.of B B, inferInstanceAs (Algebra.Smooth B B)⟩
  obtain ⟨e⟩ := formsDiagram_iso R
  have h := gl341_identify R _ e.symm d (crystallineDiagram_iso R) ⟨e⟩
  have hn := mt e.isZero_iff.mpr (gl341_forms_nonzero B)
  have he : Spec.map (CommRingCat.ofHom (algebraMap B R.ring)) = 𝟙 (Spec (CommRingCat.of B)) :=
    Spec.map_id _
  rw [he] at h hn
  exact ⟨h, hn⟩

end

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. Joint non-vacuity: for the integral prism
(`A₀ = ℤ`) and the identity of `Spec A₀` the hypotheses of the theorem hold together, there is a
presentation, and the de Rham hypercohomology, which is `ℤ` in degree zero, is nonzero and
identified with crystalline cohomology. -/
theorem comparisonWitness :
    ∃ (G : ADIV.AllOrders.Prism ℤ) (_ : ADIV.AllOrders.Normalized G),
      G.IsICrystalline ∧
      ∃ f : Spec (CommRingCat.of (ℤ ⧸ G.I)) ⟶ Spec (CommRingCat.of (ℤ ⧸ G.I)),
        Smooth f ∧ Nonempty (Chart f) ∧
        IdentifiesWithCrystallineDeRham (zariskiDeRhamCohomology f) f ∧
        ¬ IsZero (zariskiDeRhamCohomology f) := by
  let G := ADIV.AllOrders.intPrism
  let B := ℤ ⧸ G.I
  let f := 𝟙 (Spec (CommRingCat.of B))
  have : Nontrivial (ℤ ⧸ ADIV.AllOrders.intPrism.I) := by
    rw [ADIV.AllOrders.intPrism_I]
    exact (RingEquiv.quotientBot ℤ).symm.injective.nontrivial
  obtain ⟨C, _⟩ := exists_chart (f := f) (AffineEtale.whole (CommRingCat.of B))
  have hc := ADIV.AllOrders.intPrism_isICrystalline
  obtain ⟨_, d, _⟩ := fac_classical_natural ADIV.AllOrders.intNormalized .all hc
  exact ⟨G, ADIV.AllOrders.intNormalized, hc, f, inferInstance, ⟨C⟩,
    gl341_base_identification B d⟩

end CrystallineComparison

/-! ### Example II.2.3.3.1 and Corollary II.2.3.3.2 -/

section EtaleZariski

open ADIV.AllOrders

/-- Paper: Complete Corollary II.2.3.3.2, p. 168. The integer `2` is a unit on `X = Spec ℤ[1/2]`,
that is, in its ring of functions `ℤ[1/2]`. -/
theorem isUnit_two_away : IsUnit ((2 : ℤ) : Localization.Away (2 : ℤ)) := by
  have := IsLocalization.Away.algebraMap_isUnit (R := ℤ) (S := Localization.Away (2 : ℤ)) 2
  simpa using this

/-- Paper: Complete Example II.2.3.3.1, p. 168. The field `k = 𝔽₁₆`, as an `A = ℤ[q]`-module with
`q ↦ α`, `α` of order `15`, is a perfect `A`-module: it is a direct factor of `A/(2, Φ₁₅)`, since
`Φ₁₅` is separable modulo `2`, and the two equations form a regular sequence. -/
theorem residueModule_isPerfect (α : GaloisField 2 4) (_hα : IsPrimitiveRoot α 15) :
    StacksDraft.Perfect.IsPerfect ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ[X]) 0).obj
      (evalModule (Int.castRingHom (GaloisField 2 4)) α)) := by
  have hfin : Module.Finite ℤ[X] (evalModule (Int.castRingHom (GaloisField 2 4)) α) := by
    have : Finite (evalModule (Int.castRingHom (GaloisField 2 4)) α) :=
      (inferInstance : Finite (GaloisField 2 4))
    exact Module.Finite.of_finite
  exact ((StacksDraft.Perfect.isPerfectModule_iff_finite_and_isPerfect_iff_bounded_finiteCohomology
    (R := ℤ[X])).1 (evalModule (Int.castRingHom (GaloisField 2 4)) α)).2 hfin

/-- Paper: Complete Example II.2.3.3.1, p. 168. The affine calculation before sheafification. On the
cyclotomic base `A = ℤ[q]` with the prime-power fractions, let `X = Spec ℤ[1/2]`, `α ∈ 𝔽₁₆` of
order `15` and `k = 𝔽₁₆` the `A`-module with `q ↦ α`. On the nonempty affine étale `U` over `X`
the diagram `U ↦ C_{H_A}(Γ(U, O_U)) ⊗^L_A k` is the constant diagram `k` in degree zero, with
identity restriction maps. -/
theorem etale_zariski_affine (G : Prism ℤ[X]) (N : Normalized G) (_hG : CyclotomicData G)
    (α : GaloisField 2 4) (_hα : IsPrimitiveRoot α 15)
    (f : Spec (CommRingCat.of (Localization.Away (2 : ℤ))) ⟶
      Spec (CommRingCat.of (ℤ[X] ⧸ G.I))) :
    let Y := Spec (CommRingCat.of (Localization.Away (2 : ℤ)))
    let K := (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ[X]) 0).obj
      (evalModule (Int.castRingHom (GaloisField 2 4)) α)
    Nonempty ((ObjectProperty.ι (fun U : Y.AffineEtale => Nontrivial U.left.unop)).op ⋙
        (affineComplex f N .primePower).obj.asFunctor ⋙ DerivedCategory.Q ⋙
          ((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct ℤ[X]).tensor).flip.obj K ≅
      (Functor.const _).obj K) := by
  sorry

/- For both sites in Corollary II.2.3.3.2 it suffices to detect the class of 1 in
degree zero. Send every chart variable to zero and q to a primitive fifteenth root
in characteristic two. At finite level this works for r ≥ 15. For the completed
complex use the projection to level 15. The same evaluation kills the extra
boundaries in the cone since the generator c belongs to the factorial ideal. -/
section

open TauCeti
open scoped nonZeroDivisors
section
variable {B L : Type} [CommRing B] [CommRing L] [Algebra B L]

-- Clear denominators inside the fraction algebra. The ambient localization also
-- inverts 2, so evaluation in characteristic two cannot be defined on all of it.
private def gl341_clear (S : Submonoid B) (L : Type) [CommRing L] [Algebra B L] :
    Subalgebra B L where
  carrier := {z | ∃ t ∈ S, ∃ y : B, algebraMap B L t * z = algebraMap B L y}
  algebraMap_mem' x := ⟨1, S.one_mem, x, by rw [map_one, one_mul]⟩
  one_mem' := ⟨1, S.one_mem, 1, mul_one _⟩
  zero_mem' := ⟨1, S.one_mem, 0, by rw [mul_zero, map_zero]⟩
  add_mem' := by
    rintro x z ⟨s, hs, y, hy⟩ ⟨t, ht, w, hw⟩
    refine ⟨s*t, S.mul_mem hs ht, t*y+s*w, ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← hy, ← hw]
    ring
  mul_mem' := by
    rintro x z ⟨s, hs, y, hy⟩ ⟨t, ht, w, hw⟩
    refine ⟨s*t, S.mul_mem hs ht, y*w, ?_⟩
    rw [map_mul, map_mul, ← hy, ← hw]
    ring

-- If t clears x, then φ(t) * t^p clears δ(x) by the product formula.
private theorem gl341_delta_clear (p : ℕ) [Fact p.Prime] [DeltaRing p L]
    (φ : B →+* B) (S : Submonoid B) (st : ∀ t ∈ S, φ t ∈ S)
    (hf : ∀ t, DeltaRing.frobenius p L (algebraMap B L t) = algebraMap B L (φ t))
    (hd : ∀ t, ∃ y, DeltaRing.delta p (algebraMap B L t) = algebraMap B L y)
    (z : L) (hz : z ∈ gl341_clear S L) : DeltaRing.delta p z ∈ gl341_clear S L := by
  obtain ⟨t, ht, y, hy⟩ := hz
  obtain ⟨v, hv⟩ := hd t
  obtain ⟨w, hw⟩ := hd y
  refine ⟨φ t * t ^ p, S.mul_mem (st _ ht) (S.pow_mem ht _), t ^ p * w - y ^ p * v, ?_⟩
  rw [map_mul, map_pow, ← hf, DeltaRing.frobenius_apply, map_sub, map_mul, map_mul,
    map_pow, map_pow, ← hw, ← hv, ← hy, DeltaRing.delta_mul]
  ring

end

section
local notation "A" => ℤ[X]
local notation "k" => GaloisField 2 4
variable {G : Prism A} (N : Normalized G)
variable (σ : Type) (α : k)
local notation "ρ" => (Polynomial.eval₂RingHom (Int.castRingHom k) α)
local notation "B" => MvPolynomial σ A
local notation "τ" => (MvPolynomial.eval₂Hom ρ (fun _ : σ => 0))
local notation "L" => Localization (Algebra.algebraMapSubmonoid B N.denoms)
local notation "Lp" p => Localization (Algebra.algebraMapSubmonoid B (N.primeDenoms p))

private theorem gl341_d_eval (hG : CyclotomicData G) (hα : IsPrimitiveRoot α 15)
    (p : Nat.Primes) (a : ℕ) :
    ρ (N.d (p.val ^ (a+1))) ≠ 0 := by
  let n := p.val ^ (a+1)
  have hn : 1 < n := Nat.one_lt_pow a.succ_ne_zero p.property.one_lt
  have hd : N.d n ∣ X ^ n - 1 := by
    rw [← Ideal.mem_span_singleton, N.generates _ hn, hG.divisor _ hn,
      Ideal.mem_span_singleton]
    exact cyclotomic.dvd_X_pow_sub_one _ _
  intro h
  have e := map_dvd ρ hd
  have ex : ρ X = α := Polynomial.eval₂_X _ _
  rw [h, zero_dvd_iff, map_sub, map_pow, ex, map_one, sub_eq_zero] at e
  have hp : IsPrimePow n := (isPrimePow_nat_iff _).mpr ⟨_, _, p.property, a.succ_pos, rfl⟩
  obtain ⟨q, _, unique⟩ := isPrimePow_iff_unique_prime_dvd.mp
    (hp.dvd (hα.dvd_of_pow_eq_one n e) (by decide))
  have he := (unique 3 (by decide)).trans (unique 5 (by decide)).symm
  exact (by decide : (3 : ℕ) ≠ 5) he

private theorem gl341_prime_clear (hG : CyclotomicData G) (hα : IsPrimitiveRoot α 15)
    (p : Nat.Primes) (K : Ideal B) (z : Lp p)
    (hz : z ∈ primeFractions N σ p K) :
    ∃ t : B, τ t ≠ 0 ∧ ∃ y : B, algebraMap B (Lp p) t * z = algebraMap B (Lp p) y := by
  let φ := polyPsi G σ p.val p.property.ne_zero
  let S : Submonoid B :=
    { carrier := {t | ∀ i : ℕ, τ (φ^[i] t) ≠ 0}
      one_mem' := fun i => by rw [iterate_map_one, map_one]; exact one_ne_zero
      mul_mem' := fun {x y} hx hy i => by
        rw [iterate_map_mul, map_mul]
        exact mul_ne_zero (hx i) (hy i) }
  have ht : algebraMap A B (N.d p.val) ∈ S := by
    have hd (i : ℕ) : φ^[i] (algebraMap A B (N.d p.val)) ∣
        algebraMap A B (N.d (p.val ^ (i+1))) := by
      induction i with
      | zero => simp
      | succ i ih =>
        obtain ⟨c, hc⟩ := psi_denom N p i
        rw [Function.iterate_succ_apply']
        refine (map_dvd φ ih).trans ?_
        rw [polyPsi_C, hc, map_mul]
        exact dvd_mul_right _ _
    intro i h
    have e := map_dvd τ (hd i)
    rw [h, zero_dvd_iff, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C] at e
    exact gl341_d_eval N α hG hα p i e
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨D, hφ, hδ, hd⟩ := PrimeReduction.localizedDelta_spec N σ p
  have hle : primeFractions N σ p K ≤ gl341_clear S (Lp p) := by
    apply sInf_le
    constructor
    · exact fun x _ => ⟨_, ht, _, mul_primeFraction N σ p x⟩
    · intro w hw
      rw [← hδ]
      exact gl341_delta_clear p.val φ S (fun t h i => h (i+1))
        (fun t => by rw [hφ]; exact primePhi_algebraMap N σ p t) hd w hw
  obtain ⟨t, h, y, hy⟩ := hle hz
  exact ⟨t, h 0, y, hy⟩

private theorem gl341_clear_all (hG : CyclotomicData G) (hα : IsPrimitiveRoot α 15)
    (K : Ideal B) :
    fractions N σ K ≤ gl341_clear ((nonZeroDivisors k).comap (τ).toMonoidHom) L := by
  apply Algebra.adjoin_le
  intro x hx
  obtain ⟨p, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
  obtain ⟨t, ht, y, hy⟩ := gl341_prime_clear N σ α hG hα p K z hz
  refine ⟨t, mem_nonZeroDivisors_of_ne_zero ht, y, ?_⟩
  have e := congrArg (primeInclude N σ p) hy
  simpa only [map_mul, AlgHom.commutes] using e

end

section
local notation "k" => GaloisField 2 4

private theorem gl341_factorial {G : Prism ℤ[X]} (hG : CyclotomicData G)
    (α : k) (hα : IsPrimitiveRoot α 15) (r : ℕ+) (hr : 15 ≤ r) :
    factorialIdeal G r ≤ RingHom.ker (Polynomial.eval₂RingHom (Int.castRingHom k) α) := by
  refine (G.factorialIdeal_antitone (show 15 ≤ r.val from hr)).trans ?_
  have he : factorialIdeal G 15 ≤ G.J 15 := by
    rw [factorialIdeal, ← Finset.mul_prod_erase _ _ (show 15 ∈ Finset.Icc 2 15 by decide),
      Nat.div_self (by decide : 0 < 15), pow_one]
    exact Ideal.mul_le_left
  refine he.trans ?_
  rw [hG.divisor _ (by decide), Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  rw [coe_eval₂RingHom, eval₂_eq_eval_map, map_cyclotomic]
  exact hα.isRoot_cyclotomic (by decide)

end

section

-- Evaluate a fraction using any denominator with nonzero image.
private theorem gl341_extend {B L K : Type} [CommRing B] [CommRing L] [Field K]
    [Algebra B L] (i : Function.Injective (algebraMap B L))
    (F : Subalgebra B L) (τ : B →+* K)
    (hF : F ≤ gl341_clear ((nonZeroDivisors K).comap τ.toMonoidHom) L) :
    ∃! e : F →+* K, ∀ b, e (algebraMap B F b) = τ b := by
  let j := algebraMap B F
  have hj : Function.Injective j := fun _ _ h => i (congrArg Subtype.val h)
  have h (x : F) : ∃ t : B, τ t ≠ 0 ∧ ∃ y, j t * x = j y := by
    obtain ⟨t, ht, y, hy⟩ := hF x.property
    exact ⟨t, nonZeroDivisors.ne_zero ht, y, Subtype.ext hy⟩
  have he (x : F) : ∃ v : K, ∀ s y, j s * x = j y → τ s * v = τ y := by
    obtain ⟨t, ht, z, hz⟩ := h x
    refine ⟨τ z / τ t, fun s y hy => ?_⟩
    have e : s*z = y*t := hj (by rw [map_mul, map_mul, ← hz, ← hy]; ring)
    rw [← mul_div_assoc, div_eq_iff ht, ← map_mul, ← map_mul, e]
  choose e he using he
  have ec (b : B) : e (j b) = τ b := by
    simpa only [map_one, one_mul] using he (j b) 1 b (by rw [map_one, one_mul])
  let f : F →+* K :=
    { toFun := e
      map_one' := by simpa only [map_one] using ec 1
      map_zero' := by simpa only [map_zero] using ec 0
      map_add' := by
        intro x z
        obtain ⟨s, hs, y, hy⟩ := h x
        obtain ⟨t, ht, w, hw⟩ := h z
        apply mul_left_cancel₀ (mul_ne_zero hs ht)
        rw [← map_mul, he _ _ (t*y+s*w) (by rw [map_mul, map_add, map_mul, map_mul, ← hy, ← hw]; ring),
          map_mul, map_add, map_mul, map_mul, ← he _ _ _ hy, ← he _ _ _ hw]
        ring
      map_mul' := by
        intro x z
        obtain ⟨s, hs, y, hy⟩ := h x
        obtain ⟨t, ht, w, hw⟩ := h z
        apply mul_left_cancel₀ (mul_ne_zero hs ht)
        rw [← map_mul, he _ _ (y*w) (by rw [map_mul, map_mul, ← hy, ← hw]; ring),
          map_mul, map_mul, ← he _ _ _ hy, ← he _ _ _ hw]
        ring }
  refine ⟨f, ec, fun g hg => RingHom.ext fun x => ?_⟩
  obtain ⟨s, hs, y, hy⟩ := h x
  apply mul_left_cancel₀ hs
  exact (by rw [← hg, ← map_mul, hy, hg] : τ s * g x = τ y).trans (he _ _ _ hy).symm

end

section
local notation "A" => ℤ[X]
local notation "k" => GaloisField 2 4
variable {G : Prism A} (N : Normalized G)
variable (σ : Type) (α : k)
local notation "ρ" => (Polynomial.eval₂RingHom (Int.castRingHom k) α)
local notation "B" => MvPolynomial σ A
local notation "τ" => (MvPolynomial.eval₂Hom ρ (fun _ : σ => 0))
local notation "L" => Localization (Algebra.algebraMapSubmonoid B N.denoms)

private theorem gl341_eval (hG : CyclotomicData G) (hα : IsPrimitiveRoot α 15) (K : Ideal B) :
    ∃! e : adams N σ .primePower K →+* k, ∀ b, e (algebraMap B _ b) = τ b := by
  have he : N.denoms ≤ nonZeroDivisors A := by
    refine Submonoid.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨m, hm, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hm)
    · rintro _ ⟨n, hn, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (N.regular n hn).ne_zero
  refine gl341_extend (IsLocalization.injective L (M := Algebra.algebraMapSubmonoid B N.denoms) ?_) _ _
    (gl341_clear_all N σ α hG hα K)
  rintro _ ⟨x, hx, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (MvPolynomial.C_ne_zero.mpr (nonZeroDivisors.ne_zero (he hx)))

variable {Y : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

private theorem gl341_levels (hG : CyclotomicData G) (hα : IsPrimitiveRoot α 15)
    (r : ℕ+) (hr : 15 ≤ r) :
    ∃ e : ∀ C : Chart f, C.Level N .primePower 0 r →+* k,
      (∀ C a, e C (algebraMap A _ a) = ρ a) ∧
      ∀ {C D : Chart f} (g : C ⟶ D) (x : C.Level N .primePower 0 r),
        e D ((Chart.levelMap N .primePower g (𝟙 (.mk 0)) (le_refl r)).hom x) = e C x := by
  let F (C : Chart f) := adams N (C.Variables 0) .primePower (C.kernel 0)
  have H (C : Chart f) := gl341_eval N (C.Variables 0) α hG hα (C.kernel 0)
  let v (C : Chart f) := (H C).choose
  have hv (C : Chart f) (a : A) : v C (algebraMap A (F C) a) = ρ a := by
    rw [IsScalarTower.algebraMap_apply A (MvPolynomial (C.Variables 0) A) (F C)]
    exact ((H C).choose_spec.1 _).trans (MvPolynomial.eval₂Hom_C _ _ _)
  have hk (C : Chart f) : N.factorialLevel .primePower (C.ideal_le_kernel 0) r ≤
      RingHom.ker (v C) := by
    rw [Normalized.factorialLevel_def]
    refine Ideal.mul_le_left.trans (Ideal.map_le_iff_le_comap.mpr fun a ha => ?_)
    exact (hv C a).trans (gl341_factorial hG α hα r hr ha)
  let e (C : Chart f) := Ideal.Quotient.lift _ (v C) (hk C)
  refine ⟨e, hv, ?_⟩
  intro C D g x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  let m := N.adamsMap .primePower (Chart.substitute g (𝟙 (.mk 0)))
    (Chart.kernel_substitute g (𝟙 (.mk 0)))
  have hm : (v D).comp m.toRingHom = v C := by
    apply (H C).choose_spec.2
    intro b
    have hb : m (algebraMap _ (F C) b) =
        algebraMap _ (F D) (MvPolynomial.rename (Chart.substitute g (𝟙 (.mk 0))) b) :=
      Subtype.ext (N.renameLocalization_algebraMap _ _)
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hb]
    exact ((H D).choose_spec.1 _).trans (MvPolynomial.eval₂Hom_rename _ _ _ _)
  exact RingHom.congr_fun hm y

end

section
open CochainComplex

-- A cycle detected by a map annihilated by 2 obstructs invertibility on H⁰.
private theorem gl341_detect {D : Type*} [Category* D] [Abelian D]
    (K : CochainComplex D ℤ) {U V : D} (u : U ⟶ K.X 0) (v : K.X 0 ⟶ V)
    (hu : u ≫ K.d 0 1 = 0) (hv : K.d (-1) 0 ≫ v = 0) (hne : u ≫ v ≠ 0)
    (ht : (2 : ℤ) • 𝟙 V = 0) : ¬ IsIso ((2 : ℤ) • 𝟙 (K.homology 0)) := by
  intro h
  let a := K.liftCycles u 1 (by simp) hu
  let b := K.homologyι 0 ≫ K.descOpcycles v (-1) (by simp) hv
  have hb : b = 0 := by
    apply (cancel_epi ((2 : ℤ) • 𝟙 (K.homology 0))).mp
    rw [Preadditive.zsmul_comp, Category.id_comp, Limits.comp_zero, ← Category.comp_id b,
      ← Preadditive.comp_zsmul, ht, Limits.comp_zero]
  apply hne
  calc
    _ = a ≫ K.homologyπ 0 ≫ b := by
      simp only [a, b, HomologicalComplex.homology_π_ι_assoc,
        HomologicalComplex.p_descOpcycles, HomologicalComplex.liftCycles_i_assoc]
    _ = 0 := by rw [hb, Limits.comp_zero, Limits.comp_zero]

private theorem gl341_cone {D : Type*} [Category* D] [Abelian D]
    (K : CochainComplex D ℤ) {U V : D} (u : U ⟶ K.X 0) (v : K.X 0 ⟶ V)
    (hu : u ≫ K.d 0 1 = 0) (hv : K.d (-1) 0 ≫ v = 0) (hne : u ≫ v ≠ 0)
    (ht : (2 : ℤ) • 𝟙 V = 0) (g : K ⟶ K) (hg : g.f 0 ≫ v = 0) :
    ¬ IsIso ((2 : ℤ) • 𝟙 ((mappingCone g).homology 0)) := by
  refine gl341_detect _ (u ≫ (mappingCone.inr g).f 0)
    ((mappingCone.snd g).v 0 0 (add_zero _) ≫ v) ?_ ?_ ?_ ht
  · rw [Category.assoc, mappingCone.inr_f_d, ← Category.assoc, hu, Limits.zero_comp]
  · rw [← Category.assoc, mappingCone.d_snd_v g (-1) 0 (by decide), Preadditive.add_comp,
      Category.assoc, hg, Category.assoc, hv, Limits.comp_zero, Limits.comp_zero, add_zero]
  · rwa [Category.assoc, mappingCone.inr_f_snd_v_assoc]
end

section
variable {A : Type} [CommRing A]
variable {C : Type*} [Category.{0} C] [EssentiallySmall.{0} C]
variable {D : Type 1} [Category.{0} D] [EssentiallySmall.{0} D]

-- As in CompletedCrisComparison.ccc324_linear, transfer linearity by adjunction.
private theorem gl341_left_linear {R : Type} [CommRing R] {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear R A] [Linear R B]
    {F : A ⥤ B} {G : B ⥤ A} [G.Linear R] (adj : F ⊣ G) : F.Linear R := by
  rw [Functor.linear_iff]
  intro X r
  apply (adj.homEquiv X (F.obj X)).injective
  have hn := adj.homEquiv_naturality_left (r • 𝟙 X) (𝟙 (F.obj X))
  rw [Category.comp_id, Linear.smul_comp, Category.id_comp] at hn
  rw [hn, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_smul, Linear.comp_smul]

private theorem gl341_nonzero (J : GrothendieckTopology C) {M : ModuleCat.{0} A}
    {P : Cᵒᵖ ⥤ ModuleCat.{0} A} (w : P ⟶ (Functor.const _).obj M)
    (U : C) (hU : (⊥ : Sieve U) ∉ J U) (h : w.app (op U) ≠ 0) :
    (presheafToSheaf J _).map w ≠ 0 := by
  have : J.WEqualsLocallyBijective (ModuleCat.{0} A) := .ofEssentiallySmall J
  intro he
  have h0 : sheafifyMap J w = 0 :=
    (congrArg (sheafToPresheaf J (ModuleCat.{0} A)).map he).trans (Functor.map_zero _ _ _)
  have e := NatTrans.congr_app (toSheafify_naturality J w) (op U)
  rw [h0, Limits.comp_zero, NatTrans.comp_app, NatTrans.app_zero] at e
  apply h
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have eq := Presheaf.equalizerSieve_mem J
    (CategoryTheory.toSheafify J ((Functor.const Cᵒᵖ).obj M)) ((w.app (op U)).hom x) (0 : M)
    ((ConcreteCategory.congr_hom e x).trans (map_zero _).symm)
  by_contra hne
  apply hU
  convert eq using 1
  symm
  refine Sieve.ext fun V g => ?_
  simp only [Presheaf.equalizerSieve_apply, Functor.const_obj_map, Sieve.bot_apply, iff_false]
  exact hne

private theorem gl341_test {E : Type*} [Category* E] [Abelian E] [Linear A E]
    (H : (Dᵒᵖ ⥤ ModuleCat.{0} A) ⥤ E) [H.Additive]
    (K : CochainComplex (Dᵒᵖ ⥤ ModuleCat.{0} A) ℕ)
    {U V : Dᵒᵖ ⥤ ModuleCat.{0} A} (u : U ⟶ K.X 0) (v : K.X 0 ⟶ V)
    (hu : u ≫ K.d 0 1 = 0) (hne : H.map (u ≫ v) ≠ 0)
    (ht : (2 : ℤ) • 𝟙 (H.obj V) = 0) (c : A) (hc : c • 𝟙 (H.obj V) = 0) :
    let T := (H.mapHomologicalComplex (.up ℤ)).obj (K.extend ComplexShape.embeddingUpNat)
    (¬ IsIso ((2 : ℤ) • 𝟙 (T.homology 0))) ∧
    ¬ IsIso ((2 : ℤ) • 𝟙 ((CochainComplex.mappingCone (c • 𝟙 T)).homology 0)) := by
  intro T
  let i := ComplexShape.embeddingUpNat
  let a := K.extendXIso i (i := 0) (i' := 0) rfl
  let b := K.extendXIso i (i := 1) (i' := 1) rfl
  let x := H.map (u ≫ a.inv)
  let y := H.map (a.hom ≫ v)
  have hx : x ≫ T.d 0 1 = 0 := by
    have hh : (K.extend i).d 0 1 = a.hom ≫ K.d 0 1 ≫ b.inv := K.extend_d_eq i rfl rfl
    exact (H.map_comp _ _).symm.trans (by rw [hh, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, hu, Limits.zero_comp, H.map_zero])
  have hy : T.d (-1) 0 ≫ y = 0 := by
    have hh := K.extend_d_to_eq_zero i (-1) 0 0 rfl (by simp)
    exact (H.map_comp _ _).symm.trans (by rw [hh, Limits.zero_comp, H.map_zero])
  have he : x ≫ y ≠ 0 := by
    dsimp only [x, y]
    rwa [← H.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  refine ⟨gl341_detect T x y hx hy he ht, gl341_cone T x y hx hy he ht _ ?_⟩
  have hh : (c • 𝟙 T : T ⟶ T).f 0 = c • 𝟙 (T.X 0) := rfl
  rw [hh, Linear.smul_comp, Category.id_comp, ← Category.comp_id y,
    ← Linear.comp_smul, hc, Limits.comp_zero]

-- Adjunction transports the evaluation through the Kan extension. The composite
-- remains nonzero after sheafification on an object with no empty covering.
private theorem gl341_lan_test {S : Type 1} [Category.{0} S] (p : S ⥤ Dᵒᵖ)
    [∀ F : S ⥤ ModuleCat.{0} A, p.HasLeftKanExtension F]
    [(p.lan : (S ⥤ ModuleCat.{0} A) ⥤ _).Additive]
    (J : GrothendieckTopology C) (W : C ⥤ D) (U : C) (hU : (⊥ : Sieve U) ∉ J U)
    (s : S) (hs : p.obj s = op (W.obj U))
    (K : CochainComplex (S ⥤ ModuleCat.{0} A) ℕ)
    (M : ModuleCat.{0} A) (u : (Functor.const S).obj (ModuleCat.of A A) ⟶ K.X 0)
    (v : K.X 0 ⟶ p ⋙ (Functor.const Dᵒᵖ).obj M)
    (hu : u ≫ K.d 0 1 = 0) (hne : u.app s ≫ v.app s ≠ 0)
    (ht : (2 : ℤ) • 𝟙 M = 0) (c : A) (hc : c • 𝟙 M = 0) :
    let H := ((Functor.whiskeringLeft _ _ (ModuleCat.{0} A)).obj W.op) ⋙ presheafToSheaf J _
    let T := (H.mapHomologicalComplex (.up ℤ)).obj
      ((((p.lan : (S ⥤ ModuleCat.{0} A) ⥤ _).mapHomologicalComplex (.up ℕ)).obj K).extend
        ComplexShape.embeddingUpNat)
    (¬ IsIso ((2 : ℤ) • 𝟙 (T.homology 0))) ∧
    ¬ IsIso ((2 : ℤ) • 𝟙 ((CochainComplex.mappingCone (c • 𝟙 T)).homology 0)) := by
  intro H T
  let L : (S ⥤ ModuleCat.{0} A) ⥤ (Dᵒᵖ ⥤ ModuleCat.{0} A) := p.lan
  let adj := p.lanAdjunction (ModuleCat.{0} A)
  let b := (adj.homEquiv (K.X 0) ((Functor.const Dᵒᵖ).obj M)).symm v
  let a := L.map u
  have he : (a ≫ b).app (p.obj s) ≠ 0 := by
    intro h
    have hb : adj.unit.app (K.X 0) ≫ Functor.whiskerLeft p b = v :=
      (adj.homEquiv _ _).apply_symm_apply v
    have h' := congrArg (fun t => (adj.unit.app ((Functor.const S).obj (ModuleCat.of A A))).app s ≫ t) h
    rw [NatTrans.comp_app, ← Category.assoc, Limits.comp_zero] at h'
    have ha : (adj.unit.app ((Functor.const S).obj (ModuleCat.of A A))).app s ≫ a.app (p.obj s) =
        u.app s ≫ (adj.unit.app (K.X 0)).app s :=
      (NatTrans.congr_app (adj.unit.naturality u) s).symm
    rw [ha, Category.assoc] at h'
    apply hne
    rw [← hb]
    exact h'
  rw [hs] at he
  refine gl341_test H ((L.mapHomologicalComplex _).obj K) a b
    ((L.map_comp _ _).symm.trans (by rw [hu, L.map_zero])) ?_ ?_ c ?_
  · exact gl341_nonzero J (Functor.whiskerLeft W.op (a ≫ b)) U hU he
  · exact (show (2 : ℤ) • 𝟙 ((Functor.const Cᵒᵖ ⋙ presheafToSheaf J (ModuleCat.{0} A)).obj M) = 0 by
      rw [← CategoryTheory.Functor.map_id, ← Functor.map_zsmul, ht, Functor.map_zero])
  · have : (sheafToPresheaf J (ModuleCat.{0} A)).Linear A := ⟨fun _ _ => rfl⟩
    have : (presheafToSheaf J (ModuleCat.{0} A)).Linear A :=
      gl341_left_linear (sheafificationAdjunction J _)
    have : (Functor.const Cᵒᵖ (C := ModuleCat.{0} A)).Linear A := ⟨fun _ _ => rfl⟩
    exact (show c • 𝟙 ((Functor.const Cᵒᵖ ⋙ presheafToSheaf J (ModuleCat.{0} A)).obj M) = 0 by
      rw [← CategoryTheory.Functor.map_id, ← Functor.map_smul, hc, Functor.map_zero])

end

section
local notation "A" => ℤ[X]
local notation "k" => GaloisField 2 4
local notation "R" => ModuleCat.of ℤ[X] ℤ[X]
variable {G : Prism A} {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : Normalized G) (α : k)
local notation "M" => evalModule (Int.castRingHom k) α
local notation "ρ" => (Polynomial.eval₂RingHom (Int.castRingHom k) α)
local notation "J" => (Chart f × SimplexCategory)
local notation "B" => (Functor.curry.obj (levelModules f N Choice.primePower))

private def gl341_inc (r : ℕ+ᵒᵈ) : (Functor.const J).obj (R) ⟶
    B ⋙ (evaluation ℕ+ᵒᵈ (ModuleCat.{0} ℤ[X])).obj r where
  app j := ModuleCat.ofHom (Algebra.linearMap A ((levelFunctor f N .primePower).obj (j, r)))
  naturality i j g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (((levelFunctor f N .primePower).map (X := (i, r)) (Y := (j, r)) (g, 𝟙 r)).hom.commutes x).symm

private def gl341_incLim : (Functor.const J).obj (R) ⟶ B ⋙ lim where
  app j := limit.lift ((B).obj j)
    { pt := R
      π := { app := fun r => (gl341_inc f N r).app j
             naturality := fun r s g => ModuleCat.hom_ext (LinearMap.ext fun x =>
               (((levelFunctor f N .primePower).map (X := (j, r)) (Y := (j, s)) (𝟙 j, g)).hom.commutes x).symm) } }
  naturality i j g := by
    apply limit.hom_ext
    intro r
    rw [Category.assoc, limit.lift_π, Category.assoc, Functor.comp_map, lim_map, limMap_π,
      limit.lift_π_assoc]
    exact (gl341_inc f N r).naturality g

private theorem gl341_out (hG : CyclotomicData G) (hα : IsPrimitiveRoot α 15)
    (r : ℕ+) (hr : 15 ≤ r) :
    ∃ v : ∀ C : Chart f, ((B).obj (C, SimplexCategory.mk 0)).obj (OrderDual.toDual r) ⟶ (M),
      (∀ {C D : Chart f} (g : C ⟶ D), ((B).map
        (X := (C, SimplexCategory.mk 0)) (Y := (D, SimplexCategory.mk 0))
        (g, 𝟙 (SimplexCategory.mk 0))).app (OrderDual.toDual r) ≫ v D = v C)
        ∧ ∀ C, (gl341_inc f N (OrderDual.toDual r)).app (C, SimplexCategory.mk 0) ≫ v C ≠ 0 := by
  obtain ⟨e, he, hmap⟩ := gl341_levels N α (f := f) hG hα r hr
  let v (C : Chart f) : ModuleCat.of A (C.Level N .primePower 0 r) ⟶ (M) :=
    ModuleCat.ofHom («R» := A) (X := C.Level N .primePower 0 r) (Y := (M))
      { toFun := e C
        map_add' := map_add _
        map_smul' := fun a x => by
          rw [Algebra.smul_def, map_mul, he]
          exact (evalModule_smul (Int.castRingHom k) α a (e C x)).symm }
  refine ⟨v, fun g => ModuleCat.hom_ext (LinearMap.ext fun x => hmap g x), ?_⟩
  intro C h
  have h0 : e C (algebraMap A _ 1) = 0 := ConcreteCategory.congr_hom h (1 : A)
  rw [map_one, map_one] at h0
  exact one_ne_zero h0

private theorem gl341_alternating {T : Type} [AddCommGroup T] (w : Fin 2 → T)
    (y : T) (h : ∀ i, w i = y) : ∑ i, ((-1 : ℤ) ^ i.val) • w i = 0 := by
  rw [Fin.sum_univ_two, h, h, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_smul, one_smul, add_neg_cancel]

private theorem gl341_norm (P : J ⥤ ModuleCat.{0} ℤ[X]) (u : (Functor.const J).obj (R) ⟶ P)
    (v : ∀ C : Chart f, P.obj (C, SimplexCategory.mk 0) ⟶ (M))
    (hv : ∀ {C D : Chart f} (g : C ⟶ D), P.map
      (X := (C, SimplexCategory.mk 0)) (Y := (D, SimplexCategory.mk 0))
      (g, 𝟙 (SimplexCategory.mk 0)) ≫ v D = v C)
    (hn : ∀ C, u.app (C, SimplexCategory.mk 0) ≫ v C ≠ 0) :
    let K := normalizedCochains (Functor.curry.obj P)
    ∃ (a : (Functor.const _).obj (R) ⟶ K.X 0)
      (b : K.X 0 ⟶ Chart.toAffineEtale f ⋙ (Functor.const _).obj (M)),
      a ≫ K.d 0 1 = 0 ∧ ∀ C, a.app C ≫ b.app C ≠ 0 := by
  intro K
  let a : (Functor.const _).obj (R) ⟶ K.X 0 :=
    { app := fun C => ModuleCat.ofHom ((u.app (C, SimplexCategory.mk 0)).hom.codRestrict ⊤ (fun _ => trivial))
      naturality := fun C D g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        Subtype.ext (ConcreteCategory.congr_hom (u.naturality
          (X := (C, SimplexCategory.mk 0)) (Y := (D, SimplexCategory.mk 0))
          (g, 𝟙 (SimplexCategory.mk 0))) x)) }
  let b : K.X 0 ⟶ Chart.toAffineEtale f ⋙ (Functor.const _).obj (M) :=
    { app := fun C =>
        ModuleCat.ofHom (Submodule.subtype (⊤ : Submodule A (P.obj (C, SimplexCategory.mk 0)))) ≫ v C
      naturality := fun C D g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        ConcreteCategory.congr_hom (hv g) x.val) }
  refine ⟨a, b, ?_, hn⟩
  refine NatTrans.ext (funext fun C => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  have h (i : Fin 2) : (P.map (X := (C, SimplexCategory.mk 0))
      (Y := (C, SimplexCategory.mk 1)) (𝟙 C, SimplexCategory.δ i)).hom ((u.app (C, SimplexCategory.mk 0)).hom x) =
      (u.app (C, SimplexCategory.mk 1)).hom x :=
    (ConcreteCategory.congr_hom (u.naturality (X := (C, SimplexCategory.mk 0))
      (Y := (C, SimplexCategory.mk 1)) (𝟙 C, SimplexCategory.δ i)) x).symm
  refine Subtype.ext ?_
  have eq : Foundations.ChartSite.cosimplicialCofaceSum ((Functor.curry.obj P).obj C) 0
      ((u.app (C, SimplexCategory.mk 0)).hom x) = 0 := by
    simp only [Foundations.ChartSite.cosimplicialCofaceSum, LinearMap.sum_apply,
      LinearMap.smul_apply]
    exact gl341_alternating (fun i => (P.map (X := (C, SimplexCategory.mk 0))
      (Y := (C, SimplexCategory.mk 1)) (𝟙 C, SimplexCategory.δ i)).hom
      ((u.app (C, SimplexCategory.mk 0)).hom x)) _ h
  exact eq
end

section
local notation "A" => ℤ[X]
local notation "k" => GaloisField 2 4
local notation "R" => ModuleCat.of ℤ[X] ℤ[X]
variable {G : Prism A} {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : Normalized G) (α : k)
local notation "M" => evalModule (Int.castRingHom k) α
local notation "ρ" => (Polynomial.eval₂RingHom (Int.castRingHom k) α)
local notation "B" => (Functor.curry.obj (levelModules f N Choice.primePower))

private theorem gl341_lim_out (hG : CyclotomicData G) (hα : IsPrimitiveRoot α 15) :
    ∃ v : ∀ C : Chart f, (B ⋙ lim).obj (C, .mk 0) ⟶ (M),
      (∀ {C D : Chart f} (g : C ⟶ D), (B ⋙ lim).map
        (X := (C, SimplexCategory.mk 0)) (Y := (D, SimplexCategory.mk 0))
        (g, 𝟙 (SimplexCategory.mk 0)) ≫ v D = v C)
        ∧ ∀ C, (gl341_incLim f N).app (C, .mk 0) ≫ v C ≠ 0 := by
  obtain ⟨v, hv, hn⟩ := gl341_out f N α hG hα 15 le_rfl
  refine ⟨fun C => limit.π ((B).obj (C, .mk 0)) (OrderDual.toDual (15 : ℕ+)) ≫ v C, ?_, ?_⟩
  · intro C D g
    rw [Functor.comp_map, lim_map, limMap_π_assoc, hv]
  · intro C
    simp only [gl341_incLim, limit.lift_π_assoc]
    exact hn C

private theorem gl341_site_detect {E : Type*} [Category.{0} E] [EssentiallySmall.{0} E]
    (J : GrothendieckTopology E) (W : E ⥤ Y.AffineEtale) (U : E)
    (hU : (⊥ : Sieve U) ∉ J U) [Smooth f]
    (P : (Chart f × SimplexCategory) ⥤ ModuleCat.{0} A)
    (u : (Functor.const _).obj (R) ⟶ P)
    (v : ∀ C : Chart f, P.obj (C, .mk 0) ⟶ (M))
    (hv : ∀ {C D : Chart f} (g : C ⟶ D), P.map
      (X := (C, SimplexCategory.mk 0)) (Y := (D, SimplexCategory.mk 0))
      (g, 𝟙 (SimplexCategory.mk 0)) ≫ v D = v C)
    (hn : ∀ C, u.app (C, .mk 0) ≫ v C ≠ 0)
    (c : A) (hc : ρ c = 0) :
    let H := ((Functor.whiskeringLeft _ _ (ModuleCat.{0} A)).obj W.op) ⋙ presheafToSheaf J _
    let T := (H.mapHomologicalComplex (.up ℤ)).obj (affineComplexOf f (Functor.curry.obj P)).obj
    (¬ IsIso ((2 : ℤ) • 𝟙 (T.homology 0))) ∧
    ¬ IsIso ((2 : ℤ) • 𝟙 ((CochainComplex.mappingCone (c • 𝟙 T)).homology 0)) := by
  obtain ⟨a, b, ha, hb⟩ := gl341_norm f α P u v hv hn
  obtain ⟨s, hs⟩ := exists_chart (f := f) (W.obj U)
  have ht : (2 : ℤ) • 𝟙 (M) = 0 := by
    have aux (x : k) : (2 : ℤ) • x = 0 := by
      rw [zsmul_eq_mul, Int.cast_ofNat, show (2 : k) = 0 by
        simpa using CharP.cast_eq_zero k 2, zero_mul]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => aux x)
  have hz : c • 𝟙 (M) = 0 := by
    have aux (x : k) : ρ c * x = 0 := by rw [hc, zero_mul]
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      (evalModule_smul (Int.castRingHom k) α c x).trans (aux x))
  exact gl341_lan_test (Chart.toAffineEtale f) J W U hU s (congrArg op hs)
    (normalizedCochains (Functor.curry.obj P)) (M) a b ha (hb s) ht c hz
end

section
local notation "Z" => Localization.Away (2 : ℤ)
private theorem gl341_smooth {G : Prism ℤ[X]} (h : CyclotomicData G)
    (f : Spec (CommRingCat.of Z) ⟶ Spec (CommRingCat.of (ℤ[X] ⧸ G.I))) : Smooth f := by
  have hI : G.I = Ideal.span {X - C (1 : ℤ)} := by rw [h.ideal, C_1]
  let e : Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (ℤ[X] ⧸ G.I)) :=
    Spec.map ((Ideal.quotEquivOfEq hI).trans
      (quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv).toCommRingCatIso.hom
  have he : IsIso e := inferInstance
  have heq : Spec.preimage (f ≫ inv e) = CommRingCat.ofHom (algebraMap ℤ Z) :=
    CommRingCat.hom_ext (Subsingleton.elim _ _)
  have hh := Spec.map_preimage (f ≫ inv e)
  rw [heq] at hh
  have hf : f = Spec.map (CommRingCat.ofHom (algebraMap ℤ Z)) ≫ e := by
    rw [hh, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [hf]
  infer_instance

end

end

section
local notation "k" => GaloisField 2 4
local notation "ρ" α => Polynomial.eval₂RingHom (Int.castRingHom k) α

private theorem gl1936_surj (α : k) (hα : IsPrimitiveRoot α 15) : Function.Surjective (ρ α) := by
  intro x
  by_cases hx : x = 0
  · exact ⟨0, (map_zero _).trans hx.symm⟩
  let := Fintype.ofFinite k
  have hcard : Fintype.card k = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
    decide
  have hp := FiniteField.pow_card_sub_one_eq_one x hx
  rw [hcard] at hp
  obtain ⟨i, _, hi⟩ := hα.eq_pow_of_pow_eq_one hp
  exact ⟨(Polynomial.X : ℤ[X]) ^ i, by rw [map_pow, show (ρ α) Polynomial.X = α from Polynomial.eval₂_X _ _, hi]⟩

private theorem gl1936_kernel (α : k) :
    ∃ P : ℤ[X], RingHom.ker (ρ α) = Ideal.span {2, P} ∧
      IsSMulRegular (ℤ[X] ⧸ Ideal.span {(2 : ℤ[X])}) P := by
  let : Algebra (ZMod 2) k := ZMod.algebra k 2
  have : Module.Finite (ZMod 2) k := Module.Finite.of_finite
  let m := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have hm : Function.Surjective m := Polynomial.map_surjective _ (ZMod.ringHom_surjective _)
  let p := minpoly (ZMod 2) α
  obtain ⟨P, hP⟩ := hm p
  have hp : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)
  have hker : RingHom.ker m = Ideal.span {(2 : ℤ[X])} := by
    have hk : RingHom.ker (Int.castRingHom (ZMod 2)) = Ideal.span {(2 : ℤ)} := by
      ext x
      rw [RingHom.mem_ker, Ideal.mem_span_singleton]
      exact ZMod.intCast_zmod_eq_zero_iff_dvd x 2
    rw [Polynomial.ker_mapRingHom, hk, Ideal.map_span, Set.image_singleton]
    norm_num
  refine ⟨P, ?_, ?_⟩
  swap
  · let e := (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hm)
    have he (x : ℤ[X]) : e (Ideal.Quotient.mk _ x) = m x :=
      (congrArg (RingHom.quotientKerEquivOfSurjective hm) (Ideal.quotEquivOfEq_mk hker.symm x)).trans
        (RingHom.quotientKerEquivOfSurjective_apply_mk hm x)
    intro x y h
    apply e.injective
    have h' : e (P • x) = e (P • y) := congrArg e h
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
      Ideal.Quotient.algebraMap_eq, he, hP] at h'
    exact mul_left_cancel₀ hp h'
  have he (a : ℤ[X]) : (ρ α) a = (aeval α : (ZMod 2)[X] →ₐ[ZMod 2] k) (m a) := by
    rw [Polynomial.aeval_def, Polynomial.coe_eval₂RingHom]
    change _ = Polynomial.eval₂ (algebraMap (ZMod 2) k) α (Polynomial.map (Int.castRingHom (ZMod 2)) a)
    rw [Polynomial.eval₂_map]
    congr
    ext x
    simp
  have hker' : RingHom.ker (ρ α) = Ideal.comap m (Ideal.span {p}) := by
    ext x
    rw [RingHom.mem_ker, he, Ideal.mem_comap, Ideal.mem_span_singleton]
    exact ⟨minpoly.dvd (ZMod 2) α, fun ⟨y, hy⟩ => by
      rw [hy, map_mul, minpoly.aeval, zero_mul]⟩
  rw [hker', ← hP, ← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_of_surjective _ hm,
    ← RingHom.ker_eq_comap_bot, hker, sup_comm, ← Ideal.span_insert]


section
open CategoryTheory.Pretriangulated CochainComplex MonoidalCategory CochainComplex.DerivedTensor
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R]
local notation "D" => (DerivedCategory (ModuleCat R) : Type 1)
local notation "S" => (DerivedCategory.singleFunctor (ModuleCat R) 0 : ModuleCat R ⥤ D)
local notation "T" => canonicalDerivedTensorProduct R

private theorem gl1936_scalar (K L : D) (c : R) :
    ((T).tensor.obj K).map (c • 𝟙 L) = c • 𝟙 (((T).tensor.obj K).obj L) := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative K
  obtain ⟨Q, hQ, ⟨eQ⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative L
  let F := (T).tensor.obj (DerivedCategory.Q.obj P)
  have h : F.map (c • 𝟙 (DerivedCategory.Q.obj Q)) =
      c • 𝟙 (F.obj (DerivedCategory.Q.obj Q)) := by
    have hn := (T).comparison_naturality (𝟙 P) (c • 𝟙 Q) hP hP hQ hQ
    rw [← cancel_mono ((T).comparison P Q hP hQ).hom, Linear.smul_comp, Category.id_comp]
    have hId : DerivedCategory.Q.map (𝟙 (HomologicalComplex.tensorObj P Q)) =
        𝟙 (DerivedCategory.Q.obj (HomologicalComplex.tensorObj P Q)) :=
      CategoryTheory.Functor.map_id _ _
    simpa only [F, hId, gl351_tensor_smul, Functor.map_smul, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] using hn
  have h' : F.map (c • 𝟙 L) = c • 𝟙 (F.obj L) := by
    apply (cancel_epi (F.mapIso eQ).hom).mp
    rw [Functor.mapIso_hom, ← F.map_comp, Linear.comp_smul, Category.comp_id,
      ← Category.id_comp eQ.hom, ← Linear.smul_comp, Category.id_comp, F.map_comp,
      h, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
  rw [← cancel_epi (((T).tensor.mapIso eP).app L).hom]
  dsimp only [Iso.app_hom, Functor.mapIso_hom]
  rw [← ((T).tensor.map eP.hom).naturality, h', Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

private theorem gl1936_cone (K : D) (B C : ModuleCat.{0} R) (c : R)
    (π : B ⟶ C) (hzero : (c • 𝟙 B) ≫ π = 0)
    (hs : (ShortComplex.mk (c • 𝟙 B) π hzero).ShortExact)
    (L : CochainComplex (ModuleCat.{0} R) ℤ)
    (e : ((T).tensor.obj K).obj ((S).obj B) ≅ DerivedCategory.Q.obj L) :
    Nonempty (((T).tensor.obj K).obj ((S).obj C) ≅
      DerivedCategory.Q.obj (mappingCone (c • 𝟙 L))) := by
  let F := (T).tensor.obj K
  have h₁ := F.map_distinguished _ hs.singleTriangle_distinguished
  have h₂ := DerivedCategory.mappingCone_triangle_distinguished (c • 𝟙 L)
  refine ⟨(Pretriangulated.Triangle.π₃ (C := D)).mapIso
    (Pretriangulated.isoTriangleOfIso₁₂ _ _ h₁ h₂ e e ?_)⟩
  change F.map ((S).map (c • 𝟙 B)) ≫ e.hom = e.hom ≫ DerivedCategory.Q.map (c • 𝟙 L)
  rw [(S).map_smul, (S).map_id, gl1936_scalar, Functor.map_smul, CategoryTheory.Functor.map_id,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
end

section
open CochainComplex.DerivedTensor CochainComplex
attribute [local instance] HasDerivedCategory.standard
local notation "A" => ℤ[X]
local notation "M" α => evalModule (Int.castRingHom k) α
local notation "J" => Ideal.span {(2 : A)}
local notation "Q2" => ModuleCat.of A (A ⧸ J)
local notation "D" => (DerivedCategory (ModuleCat A) : Type 1)
local notation "S" => (DerivedCategory.singleFunctor (ModuleCat A) 0 : ModuleCat A ⥤ D)
local notation "T" => canonicalDerivedTensorProduct A

private theorem gl1936_two_exact :
    ∃ (π : ModuleCat.of A A ⟶ Q2) (hzero : ((2 : A) • 𝟙 _) ≫ π = 0),
      (ShortComplex.mk ((2 : A) • 𝟙 (ModuleCat.of A A)) π hzero).ShortExact := by
  let π : ModuleCat.of A A ⟶ Q2 := ModuleCat.ofHom (Ideal.Quotient.mkₐ A J).toLinearMap
  have hπ (x : A) : π x = 0 ↔ ∃ y : A, (2 : A) * y = x := by
    rw [show (π x = 0) = (Ideal.Quotient.mk J x = 0) by rfl, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
  refine ⟨π, ?_, ?_⟩
  · exact ModuleCat.hom_ext (LinearMap.ext fun x => (hπ _).mpr ⟨x, rfl⟩)
  · refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr ?_)
      ((ModuleCat.epi_iff_surjective _).mpr Ideal.Quotient.mk_surjective)
    · rw [ShortComplex.moduleCat_exact_iff]
      exact fun x hx => (hπ x).mp hx
    · exact fun x y h => mul_left_cancel₀ (by norm_num : (2 : A) ≠ 0) h

private theorem gl1936_p_exact (α : k) (hα : IsPrimitiveRoot α 15) (P : A)
    (hker : RingHom.ker (ρ α) = Ideal.span {2, P}) (hreg : IsSMulRegular (A ⧸ J) P) :
    ∃ (π : Q2 ⟶ (M α)) (hzero : (P • 𝟙 Q2) ≫ π = 0),
      (ShortComplex.mk (P • 𝟙 Q2) π hzero).ShortExact := by
  have hk : J ≤ RingHom.ker (ρ α) := by
    rw [hker]
    exact Ideal.span_mono (by simp)
  let e := Ideal.Quotient.lift J (ρ α) (fun a ha => hk ha)
  have he (a : A) : e (Ideal.Quotient.mk J a) = (ρ α) a := rfl
  let π : Q2 ⟶ (M α) := ModuleCat.ofHom («R» := A) (X := Q2) (Y := (M α)) {
    toFun := e
    map_add' := map_add _
    map_smul' := by
      intro a x
      rw [Algebra.smul_def, map_mul, Ideal.Quotient.algebraMap_eq, he]
      exact (evalModule_smul (Int.castRingHom k) α a (e x)).symm }
  have hP : (ρ α) P = 0 := by
    exact (show P ∈ RingHom.ker (ρ α) by rw [hker]; exact Ideal.subset_span (by simp))
  refine ⟨π, ?_, ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change e (P • x) = 0
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul, he, hP, zero_mul]
  · refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr hreg)
      ((ModuleCat.epi_iff_surjective _).mpr ?_)
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hy : y ∈ RingHom.ker (ρ α) := hx
      rw [hker, Ideal.mem_span_pair] at hy
      obtain ⟨a, b, hab⟩ := hy
      refine ⟨Ideal.Quotient.mk J b, ?_⟩
      change P • (Ideal.Quotient.mk J b) = _
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, ← hab, map_add, map_mul, map_mul,
        show Ideal.Quotient.mk J (2 : A) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Set.mem_singleton _)), mul_zero, zero_add, mul_comm]
      exact (map_mul _ _ _).symm
    · intro y
      obtain ⟨x, hx⟩ := gl1936_surj α hα y
      exact ⟨Ideal.Quotient.mk J x, hx⟩

private theorem gl1936_double (α : k) (hα : IsPrimitiveRoot α 15) (P : A)
    (hk : RingHom.ker (ρ α) = Ideal.span {2,P}) (hr : IsSMulRegular (A ⧸ J) P)
    (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    let E := mappingCone ((2 : ℤ) • 𝟙 K)
    Nonempty ((((T).tensor.obj (DerivedCategory.Q.obj K)).obj ((S).obj (M α))) ≅
      DerivedCategory.Q.obj (mappingCone (P • 𝟙 E))) := by
  have he : (2 : ℤ) • 𝟙 K = (2 : A) • 𝟙 K := by simp only [two_smul]
  dsimp only
  rw [he]
  obtain ⟨π, hzero, hshort⟩ := gl1936_two_exact
  obtain ⟨e⟩ := gl1936_cone (DerivedCategory.Q.obj K) _ _ 2 π hzero hshort K
    (derivedTensorProductRightUnitorIso (DerivedCategory.Q.obj K))
  obtain ⟨π', hzero', hshort'⟩ := gl1936_p_exact α hα P hk hr
  exact gl1936_cone (DerivedCategory.Q.obj K) _ _ P π' hzero' hshort' _ e
end

section
open CochainComplex
variable {R : Type} [CommRing R] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [Linear R C] [Linear R D]

private def gl1936_coneCongr {K L : CochainComplex C ℤ} (e : K ≅ L) (a : R) :
    mappingCone (a • 𝟙 K) ≅ mappingCone (a • 𝟙 L) where
  hom := mappingCone.map _ _ e.hom e.hom
    (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  inv := mappingCone.map _ _ e.inv e.inv
    (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  hom_inv_id := by rw [← mappingCone.map_comp]; simp only [Iso.hom_inv_id, mappingCone.map_id]
  inv_hom_id := by rw [← mappingCone.map_comp]; simp only [Iso.inv_hom_id, mappingCone.map_id]

private def gl1936_mapCone (H : C ⥤ D) [H.Additive] [H.Linear R]
    (K : CochainComplex C ℤ) (a : R) :
    (H.mapHomologicalComplex (.up ℤ)).obj (mappingCone (a • 𝟙 K)) ≅
      mappingCone (a • 𝟙 ((H.mapHomologicalComplex (.up ℤ)).obj K)) :=
  mappingCone.mapHomologicalComplexIso _ H ≪≫ eqToIso (by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id])

private def gl1936_mapDouble (H : C ⥤ D) [H.Additive] [H.Linear R]
    (K : CochainComplex C ℤ) (a b : R) :
    (H.mapHomologicalComplex (.up ℤ)).obj (mappingCone (b • 𝟙 (mappingCone (a • 𝟙 K)))) ≅
      mappingCone (b • 𝟙 (mappingCone (a • 𝟙 ((H.mapHomologicalComplex (.up ℤ)).obj K)))) :=
  gl1936_mapCone H _ b ≪≫ gl1936_coneCongr (gl1936_mapCone H K a) b

private theorem gl1936_pair (K : CochainComplex C ℤ) {U V : C} (u : U ⟶ K.X 0) (v : K.X 0 ⟶ V)
    (hu : u ≫ K.d 0 1 = 0) (hv : K.d (-1) 0 ≫ v = 0)
    (s : R) (hs : s • 𝟙 V = 0) :
    let L := mappingCone (s • 𝟙 K)
    ∃ (u' : U ⟶ L.X 0) (v' : L.X 0 ⟶ V),
      u' ≫ L.d 0 1 = 0 ∧ L.d (-1) 0 ≫ v' = 0 ∧ u' ≫ v' = u ≫ v := by
  intro L
  let g : K ⟶ K := s • 𝟙 K
  have hg : g.f 0 ≫ v = 0 := by
    change (s • 𝟙 (K.X 0)) ≫ v = 0
    rw [Linear.smul_comp, Category.id_comp, ← Category.comp_id v, ← Linear.comp_smul, hs, Limits.comp_zero]
  refine ⟨u ≫ (mappingCone.inr g).f 0, (mappingCone.snd g).v 0 0 (add_zero _) ≫ v, ?_, ?_, ?_⟩
  · rw [Category.assoc, mappingCone.inr_f_d, ← Category.assoc, hu, Limits.zero_comp]
  · rw [← Category.assoc, mappingCone.d_snd_v g (-1) 0 (by decide), Preadditive.add_comp,
      Category.assoc, hg, Category.assoc, hv, Limits.comp_zero, Limits.comp_zero, add_zero]
  · rw [Category.assoc, mappingCone.inr_f_snd_v_assoc]

private theorem gl1936_hom_pair (K : CochainComplex C ℤ) {U V : C} (u : U ⟶ K.X 0) (v : K.X 0 ⟶ V)
    (hu : u ≫ K.d 0 1 = 0) (hv : K.d (-1) 0 ≫ v = 0) :
    ∃ (a : U ⟶ K.homology 0) (b : K.homology 0 ⟶ V), a ≫ b = u ≫ v := by
  refine ⟨K.liftCycles u 1 (by simp) hu ≫ K.homologyπ 0,
    K.homologyι 0 ≫ K.descOpcycles v (-1) (by simp) hv, ?_⟩
  simp only [Category.assoc, HomologicalComplex.homology_π_ι_assoc,
    HomologicalComplex.p_descOpcycles, HomologicalComplex.liftCycles_i_assoc]

private def gl1936_homologyIso (H : C ⥤ D) [H.PreservesZeroMorphisms] [H.PreservesHomology]
    (K : CochainComplex C ℤ) (n : ℤ) :
    ((H.mapHomologicalComplex (.up ℤ)).obj K).homology n ≅ H.obj (K.homology n) :=
  (K.sc n).mapHomologyIso H
end

section
variable {R : Type} [CommRing R] {C : Type*} [Category.{0} C] [EssentiallySmall.{0} C]
private theorem gl1936_local_iso (J : GrothendieckTopology C)
    {F G : Cᵒᵖ ⥤ ModuleCat.{0} R} (g : F ⟶ G)
    (h : ∀ U : C, (⊥ : Sieve U) ∉ J U → IsIso (g.app (op U))) :
    IsIso ((presheafToSheaf J _).map g) := by
  have : J.WEqualsLocallyBijective (ModuleCat.{0} R) := .ofEssentiallySmall J
  apply (J.W_iff _).mp
  rw [J.W_iff_isLocallyBijective]
  constructor
  · constructor
    intro U x y he
    by_cases hU : (⊥ : Sieve U.unop) ∈ J U.unop
    · exact J.superset_covering bot_le hU
    · have hi := (ConcreteCategory.isIso_iff_bijective _).mp (h U.unop hU)
      rw [hi.1 he, Presheaf.equalizerSieve_self_eq_top]
      exact J.top_mem _
  · constructor
    intro U y
    by_cases hU : (⊥ : Sieve U) ∈ J U
    · exact J.superset_covering bot_le hU
    · have hi := (ConcreteCategory.isIso_iff_bijective _).mp (h U hU)
      obtain ⟨x, rfl⟩ := hi.2 y
      rw [Presheaf.imageSieve_app]
      exact J.top_mem _
end

section
local notation "A" => ℤ[X]
local notation "M" α => evalModule (Int.castRingHom k) α

private theorem gl1936_nonzero_iso (α : k) (hα : IsPrimitiveRoot α 15) {L : ModuleCat.{0} A}
    (e : L ≅ (M α)) (g : L ⟶ (M α)) (hg : g ≠ 0) : IsIso g := by
  have hx : ∃ x : L, g x ≠ 0 := by
    by_contra! h
    apply hg
    exact ModuleCat.hom_ext (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hx
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨a, ha⟩ := gl1936_surj α hα ((show k from y) / (show k from g x))
    refine ⟨a • x, ?_⟩
    change g.hom (a • x) = y
    rw [map_smul]
    exact (evalModule_smul (Int.castRingHom k) α a (g x)).trans
      (by change (ρ α) a * (show k from g x) = (show k from y)
          rw [ha, div_mul_cancel₀ _ hx])
  let i := (ConcreteCategory.isIso_iff_bijective e.hom).mp e.isIso_hom
  have : Finite (M α) := inferInstanceAs (Finite k)
  have : Finite L := Finite.of_injective _ i.1
  exact (ConcreteCategory.isIso_iff_bijective g).mpr
    ⟨(Finite.injective_iff_surjective_of_equiv (Equiv.ofBijective _ i)).mpr hs, hs⟩
end

section
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] {C E : Type*} [Category.{0} C] [Category.{0} E]
variable [EssentiallySmall.{0} E] (J : GrothendieckTopology E) (W : E ⥤ C)
private theorem gl1936_sheaf (L : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} R) ℤ) (M : ModuleCat.{0} R)
    (b : L.homology 0 ⟶ (Functor.const _).obj M)
    (hb : ∀ U : E, (⊥ : Sieve U) ∉ J U → IsIso (b.app (op (W.obj U))))
    (hz : ∀ (n : ℤ), n ≠ 0 → ∀ U : E, (⊥ : Sieve U) ∉ J U →
      IsZero ((L.homology n).obj (op (W.obj U)))) :
    let H := (Functor.whiskeringLeft _ _ (ModuleCat.{0} R)).obj W.op ⋙ presheafToSheaf J (ModuleCat.{0} R)
    Nonempty (DerivedCategory.Q.obj ((H.mapHomologicalComplex (.up ℤ)).obj L) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((constantSheaf J _).obj M)) := by
  intro H
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{0} R)).obj W.op
  let B := presheafToSheaf J (ModuleCat.{0} R)
  let K := (H.mapHomologicalComplex (.up ℤ)).obj L
  have h0 : IsIso (B.map (F.map b)) := gl1936_local_iso J _ hb
  let e0 : K.homology 0 ≅ (constantSheaf J _).obj M :=
    gl1936_homologyIso H L 0 ≪≫ asIso (B.map (F.map b))
  have hz' (n : ℤ) (hn : n ≠ 0) : IsZero (K.homology n) := by
    have hi : IsIso (B.map (0 : F.obj (L.homology n) ⟶ F.obj (L.homology n))) :=
      gl1936_local_iso J _ (fun U hU => (hz n hn U hU).isIso (hz n hn U hU) _)
    rw [Functor.map_zero] at hi
    have hh : IsZero (H.obj (L.homology n)) :=
      (IsZero.iff_id_eq_zero _).mpr (isIsoZeroSelfEquiv _ hi)
    exact hh.of_iso (gl1936_homologyIso H L n)
  let Z := DerivedCategory.Q.obj K
  have hz'' (n : ℤ) (hn : n ≠ 0) : IsZero ((DerivedCategory.homologyFunctor _ n).obj Z) :=
    (hz' n hn).of_iso ((DerivedCategory.homologyFunctorFactors _ n).app K)
  have : Z.IsGE 0 := (DerivedCategory.isGE_iff _ _).mpr fun n hn => hz'' n (by omega)
  have : Z.IsLE 0 := (DerivedCategory.isLE_iff _ _).mpr fun n hn => hz'' n (by omega)
  obtain ⟨M', ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Z 0
  let v := ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M').symm ≪≫
    (DerivedCategory.homologyFunctor _ 0).mapIso e.symm ≪≫
    (DerivedCategory.homologyFunctorFactors _ 0).app K ≪≫ e0
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso v⟩
end

end

section
open CochainComplex
local notation "A" => ℤ[X]
local notation "k" => GaloisField 2 4
local notation "ρ" α => Polynomial.eval₂RingHom (Int.castRingHom k) α
local notation "M" α => evalModule (Int.castRingHom k) α
variable {G : Prism A} {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : Normalized G) (α : k)

private theorem gl1936_affine_pair [Smooth f] (hG : CyclotomicData G)
    (hα : IsPrimitiveRoot α 15) :
    let K := (affineComplex f N .primePower).obj
    ∃ (U : Y.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A)
      (u : U ⟶ K.X 0) (v : K.X 0 ⟶ (Functor.const _).obj (M α)),
      u ≫ K.d 0 1 = 0 ∧ K.d (-1) 0 ≫ v = 0 ∧
      ∀ V : Y.AffineEtale, (u ≫ v).app (op V) ≠ 0 := by
  intro K
  obtain ⟨v, hv, hn⟩ := gl341_lim_out f N α hG hα
  obtain ⟨a, b, ha, hb⟩ := gl341_norm f α _ (gl341_incLim f N) v hv hn
  let p := Chart.toAffineEtale f
  let L : (Chart f ⥤ ModuleCat.{0} A) ⥤ (Y.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A) := p.lan
  let adj := p.lanAdjunction (ModuleCat.{0} A)
  let T := normalizedCochains (Functor.curry.obj (Functor.curry.obj (levelModules f N .primePower) ⋙ lim))
  let a' : L.obj ((Functor.const (Chart f)).obj (ModuleCat.of A A)) ⟶ L.obj (T.X 0) := L.map a
  let b' := (adj.homEquiv (T.X 0) ((Functor.const Y.AffineEtaleᵒᵖ).obj (M α))).symm b
  let C := (L.mapHomologicalComplex (.up ℕ)).obj T
  have hu : a' ≫ C.d 0 1 = 0 :=
    (L.map_comp _ _).symm.trans ((congrArg L.map ha).trans (L.map_zero _ _))
  have he (V : Y.AffineEtale) : (a' ≫ b').app (op V) ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_chart (f := f) V
    have hs' : p.obj s = op V := congrArg op hs
    rw [← hs']
    intro h
    have hbb : adj.unit.app (T.X 0) ≫ Functor.whiskerLeft p b' = b :=
      (adj.homEquiv _ _).apply_symm_apply b
    have h' := congrArg (fun t => (adj.unit.app ((Functor.const (Chart f)).obj
        (ModuleCat.of A A))).app s ≫ t) h
    have h'' : (adj.unit.app ((Functor.const (Chart f)).obj (ModuleCat.of A A))).app s ≫
        a'.app (p.obj s) ≫ b'.app (p.obj s) = 0 := h'.trans Limits.comp_zero
    rw [← Category.assoc] at h''
    have haa : (adj.unit.app ((Functor.const (Chart f)).obj (ModuleCat.of A A))).app s ≫
        a'.app (p.obj s) = a.app s ≫ (adj.unit.app (T.X 0)).app s :=
      (NatTrans.congr_app (adj.unit.naturality a) s).symm
    rw [haa, Category.assoc] at h''
    apply hb s
    rw [← hbb]
    exact h''
  let i := ComplexShape.embeddingUpNat
  let e₀ := C.extendXIso i (i := 0) (i' := 0) rfl
  let e₁ := C.extendXIso i (i := 1) (i' := 1) rfl
  refine ⟨_, a' ≫ e₀.inv, e₀.hom ≫ b', ?_, ?_, ?_⟩
  · have hd : K.d 0 1 = e₀.hom ≫ C.d 0 1 ≫ e₁.inv := C.extend_d_eq i rfl rfl
    rw [hd]
    calc _ = a' ≫ C.d 0 1 ≫ e₁.inv := (Category.assoc _ _ _).trans (congrArg (a' ≫ ·) (Iso.inv_hom_id_assoc _ _))
         _ = 0 := (Category.assoc _ _ _).symm.trans (by rw [hu, Limits.zero_comp])
  · have hd : K.d (-1) 0 = 0 := C.extend_d_to_eq_zero i (-1) 0 0 rfl (by simp)
    rw [hd, Limits.zero_comp]
  · intro V
    have hh : (a' ≫ e₀.inv) ≫ (e₀.hom ≫ b') = a' ≫ b' :=
      (Category.assoc _ _ _).trans (congrArg (a' ≫ ·) (Iso.inv_hom_id_assoc _ _))
    intro h
    exact he V ((congrArg (fun t => t.app (op V)) hh).symm.trans h)
end

section
open CochainComplex.DerivedTensor CochainComplex
local notation "A" => ℤ[X]
local notation "Z" => Localization.Away (2 : ℤ)
local notation "Y" => Spec (CommRingCat.of Z)
local notation "k" => GaloisField 2 4
local notation "ρ" α => Polynomial.eval₂RingHom (Int.castRingHom k) α
local notation "M" α => evalModule (Int.castRingHom k) α

private theorem gl1936_affine_homology {G : Prism A} (N : Normalized G)
    (f : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (hG : CyclotomicData G)
    (α : k) (hα : IsPrimitiveRoot α 15) (P : A)
    (hk : RingHom.ker (ρ α) = Ideal.span {2, P})
    (hr : IsSMulRegular (A ⧸ Ideal.span {(2 : A)}) P) :
    let K := (affineComplex f N .primePower).obj
    let E := mappingCone ((2 : A) • 𝟙 K)
    let L := mappingCone (P • 𝟙 E)
    ∃ (b : L.homology 0 ⟶ (Functor.const _).obj (M α)),
      (∀ U : (Y).AffineEtale, Nontrivial U.left.unop → IsIso (b.app (op U))) ∧
      ∀ (n : ℤ), n ≠ 0 → ∀ U : (Y).AffineEtale, Nontrivial U.left.unop →
        IsZero ((L.homology n).obj (op U)) := by
  intro K E L
  have : Smooth f := gl341_smooth hG f
  obtain ⟨U, u, v, hu, hv, huv⟩ := gl1936_affine_pair f N α hG hα
  have ht : (2 : A) • 𝟙 (M α) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h : (ρ α) (2 : A) = 0 := by
      rw [map_ofNat]
      exact CharP.cast_eq_zero k 2
    exact (evalModule_smul (Int.castRingHom k) α 2 (show k from x)).trans
      (show (ρ α) 2 * (show k from x) = 0 by rw [h, zero_mul])
  have hp : P • 𝟙 (M α) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (evalModule_smul (Int.castRingHom k) α P (show k from x)).trans
      (show (ρ α) P * (show k from x) = 0 by
        rw [show (ρ α) P = 0 from (show P ∈ RingHom.ker (ρ α) by
          rw [hk]; exact Ideal.subset_span (by simp)), zero_mul])
  have ht' : (2 : A) • 𝟙 ((Functor.const (Y).AffineEtaleᵒᵖ).obj (M α)) = 0 :=
    NatTrans.ext (funext fun _ => ht)
  have hp' : P • 𝟙 ((Functor.const (Y).AffineEtaleᵒᵖ).obj (M α)) = 0 :=
    NatTrans.ext (funext fun _ => hp)
  obtain ⟨u', v', hu', hv', h'⟩ := gl1936_pair K u v hu hv 2 ht'
  obtain ⟨u'', v'', hu'', hv'', h''⟩ := gl1936_pair E u' v' hu' hv' P hp'
  obtain ⟨a, b, hab⟩ := gl1936_hom_pair L u'' v'' hu'' hv''
  have hb (V : (Y).AffineEtale) : b.app (op V) ≠ 0 := by
    intro h
    have hc := huv V
    rw [← h', ← h'', ← hab, NatTrans.comp_app, h, Limits.comp_zero] at hc
    exact hc rfl
  obtain ⟨e⟩ := etale_zariski_affine G N hG α hα f
  let S := DerivedCategory.singleFunctor (ModuleCat.{0} A) 0
  have hObj (V : (Y).AffineEtale) (hV : Nontrivial V.left.unop) :
      Nonempty (DerivedCategory.Q.obj ((((evaluation _ _).obj (op V)).mapHomologicalComplex
        (.up ℤ)).obj L) ≅ S.obj (M α)) := by
    let H := (evaluation (Y).AffineEtaleᵒᵖ (ModuleCat.{0} A)).obj (op V)
    have : H.Linear A := ⟨fun _ _ => rfl⟩
    let T := (H.mapHomologicalComplex (.up ℤ)).obj K
    obtain ⟨d⟩ := gl1936_double α hα P hk hr T
    have he : (2 : ℤ) • 𝟙 T = (2 : A) • 𝟙 T := by simp only [two_smul]
    let e₂ := gl1936_coneCongr (eqToIso (congrArg (fun g : T ⟶ T => CochainComplex.mappingCone g) he)) P
    exact ⟨DerivedCategory.Q.mapIso (gl1936_mapDouble H K 2 P ≪≫ e₂.symm) ≪≫ d.symm ≪≫
      e.app (op ⟨V, hV⟩)⟩
  refine ⟨b, ?_, ?_⟩
  · intro V hV
    obtain ⟨d⟩ := hObj V hV
    let H := (evaluation (Y).AffineEtaleᵒᵖ (ModuleCat.{0} A)).obj (op V)
    let e' := (gl1936_homologyIso H L 0).symm ≪≫
      (DerivedCategory.homologyFunctorFactors _ 0).symm.app _ ≪≫
      (DerivedCategory.homologyFunctor _ 0).mapIso d ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app (M α)
    exact gl1936_nonzero_iso α hα e' _ (hb V)
  · intro n hn V hV
    obtain ⟨d⟩ := hObj V hV
    let H := (evaluation (Y).AffineEtaleᵒᵖ (ModuleCat.{0} A)).obj (op V)
    have hzero : IsZero ((DerivedCategory.homologyFunctor _ n).obj (S.obj (M α))) := by
      rcases lt_or_gt_of_ne hn with h | h
      · exact DerivedCategory.isZero_of_isGE _ 0 n h
      · exact DerivedCategory.isZero_of_isLE _ 0 n h
    exact hzero.of_iso ((gl1936_homologyIso H L n).symm ≪≫
      (DerivedCategory.homologyFunctorFactors _ n).symm.app _ ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso d)
end

section
private theorem gl1936_finish {C : Type*} [Category.{0} C] [EssentiallySmall.{0} C]
      {Y : Scheme.{0}} (K : CochainComplex (Y.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} ℤ[X]) ℤ)
      (M : ModuleCat.{0} ℤ[X]) (P : ℤ[X])
      (J : GrothendieckTopology C) (W : C ⥤ Y.AffineEtale)
      (b : (CochainComplex.mappingCone (P • 𝟙 (CochainComplex.mappingCone ((2 : ℤ[X]) • 𝟙 K)))).homology 0
        ⟶ (Functor.const _).obj M)
      (hb : ∀ U : Y.AffineEtale, Nontrivial U.left.unop → IsIso (b.app (op U)))
      (hz : ∀ (n : ℤ), n ≠ 0 → ∀ U : Y.AffineEtale, Nontrivial U.left.unop →
        IsZero (((CochainComplex.mappingCone (P • 𝟙 (CochainComplex.mappingCone ((2 : ℤ[X]) • 𝟙 K)))).homology n).obj (op U)))
      (hn : ∀ U : C, (⊥ : Sieve U) ∉ J U → Nontrivial (W.obj U).left.unop) :
      let H := (Functor.whiskeringLeft _ _ (ModuleCat.{0} ℤ[X])).obj W.op ⋙ presheafToSheaf J _
      let E := CochainComplex.mappingCone ((2 : ℤ) • 𝟙 ((H.mapHomologicalComplex (.up ℤ)).obj K))
      Nonempty (DerivedCategory.Q.obj (CochainComplex.mappingCone (P • 𝟙 E)) ≅
        (DerivedCategory.singleFunctor _ 0).obj ((constantSheaf J _).obj M)) := by
    intro H E
    let L := CochainComplex.mappingCone (P • 𝟙 (CochainComplex.mappingCone ((2 : ℤ[X]) • 𝟙 K)))
    have : (sheafToPresheaf J (ModuleCat.{0} ℤ[X])).Linear ℤ[X] := ⟨fun _ _ => rfl⟩
    have : (presheafToSheaf J (ModuleCat.{0} ℤ[X])).Linear ℤ[X] :=
      gl351_left_linear (sheafificationAdjunction J _)
    have : ((Functor.whiskeringLeft _ _ (ModuleCat.{0} ℤ[X])).obj W.op).Linear ℤ[X] :=
      ⟨fun _ _ => rfl⟩
    have : H.Linear ℤ[X] := inferInstanceAs
      (((Functor.whiskeringLeft _ _ (ModuleCat.{0} ℤ[X])).obj W.op ⋙
        presheafToSheaf J _).Linear ℤ[X])
    obtain ⟨e⟩ := gl1936_sheaf J W L M b (fun U hU => hb (W.obj U) (hn U hU))
      (fun n h U hU => hz n h (W.obj U) (hn U hU))
    have he : (2 : ℤ) • 𝟙 ((H.mapHomologicalComplex (.up ℤ)).obj K) =
      (2 : ℤ[X]) • 𝟙 ((H.mapHomologicalComplex (.up ℤ)).obj K) := by simp only [two_smul]
    let e₂ := gl1936_coneCongr (eqToIso (congrArg (fun g : (H.mapHomologicalComplex (.up ℤ)).obj K ⟶ _ => CochainComplex.mappingCone g) he)) P
    exact ⟨DerivedCategory.Q.mapIso (e₂ ≪≫ (gl1936_mapDouble H K 2 P).symm) ≪≫ e⟩
end

/-- Paper: Complete Example II.2.3.3.1, p. 168. A constant sheaf on the base. In the situation of
`etale_zariski_affine`, the derived reductions `⊗^L_A k` of the étale and of the Zariski
hypersheafification of the affine complex are the constant sheaves `k` on the two sites, placed in
degree zero.

Deviation: the derived reduction is computed by two mapping cones. A lift `P ∈ ℤ[q]` of the
minimal polynomial of `α` over `𝔽₂` gives the regular sequence `(2, P)` generating the kernel of
`A → k`, so the cone of `P` on the cone of `2` is `- ⊗^L_A k`. (With all of `Φ₁₅` in place of `P`
there would be two field factors.) -/
theorem etale_zariski_constantSheaf (G : Prism ℤ[X]) (N : Normalized G)
    (_hG : CyclotomicData G) (α : GaloisField 2 4) (_hα : IsPrimitiveRoot α 15)
    (f : Spec (CommRingCat.of (Localization.Away (2 : ℤ))) ⟶
      Spec (CommRingCat.of (ℤ[X] ⧸ G.I))) :
    let Y := Spec (CommRingCat.of (Localization.Away (2 : ℤ)))
    let M := evalModule (Int.castRingHom (GaloisField 2 4)) α
    ∃ P : ℤ[X], RingHom.ker (Polynomial.eval₂RingHom
        (Int.castRingHom (GaloisField 2 4)) α) = Ideal.span {2, P} ∧
      (let E := CochainComplex.mappingCone
         ((2 : ℤ) • 𝟙 (etaleSheafComplex f N .primePower).obj)
       Nonempty (DerivedCategory.Q.obj (CochainComplex.mappingCone (P • 𝟙 E)) ≅
         (DerivedCategory.singleFunctor _ 0).obj
           ((constantSheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{0} ℤ[X])).obj M))) ∧
      (let Z := CochainComplex.mappingCone
         ((2 : ℤ) • 𝟙 (zariskiSheafComplexOf f (completedLevels f N .primePower)).obj)
       Nonempty (DerivedCategory.Q.obj (CochainComplex.mappingCone (P • 𝟙 Z)) ≅
         (DerivedCategory.singleFunctor _ 0).obj
           ((constantSheaf (Scheme.AffineZariskiSite.grothendieckTopology Y)
             (ModuleCat.{0} ℤ[X])).obj M))) := by
  intro Y M
  obtain ⟨P, hk, hr⟩ := gl1936_kernel α
  refine ⟨P, hk, ?_⟩
  let K := (affineComplex f N .primePower).obj
  let L := CochainComplex.mappingCone (P • 𝟙 (CochainComplex.mappingCone ((2 : ℤ[X]) • 𝟙 K)))
  obtain ⟨b, hb, hz⟩ := gl1936_affine_homology N f _hG α _hα P hk hr
  constructor
  · apply gl1936_finish K M P (Scheme.AffineEtale.topology Y) (𝟭 _) b hb hz
    intro U hU
    by_contra h
    have : IsEmpty (PrimeSpectrum U.left.unop) := PrimeSpectrum.isEmpty_iff_subsingleton.mpr
      (not_nontrivial_iff_subsingleton.mp h)
    apply hU
    exact (EtaleChart.mem_affineEtale_topology U ⊥).mpr fun x =>
      isEmptyElim (show PrimeSpectrum U.left.unop from x)
  · apply gl1936_finish K M P (Scheme.AffineZariskiSite.grothendieckTopology Y) (zariskiToEtale Y) b hb hz
    intro U hU
    by_contra h
    have : IsEmpty (PrimeSpectrum Γ(Y, U.toOpens)) :=
      PrimeSpectrum.isEmpty_iff_subsingleton.mpr (not_nontrivial_iff_subsingleton.mp h)
    apply hU
    refine Scheme.AffineZariskiSite.mem_grothendieckTopology.mpr fun x hx => ?_
    obtain ⟨z, _⟩ := (show x ∈ Set.range U.2.fromSpec by rwa [U.2.range_fromSpec])
    exact isEmptyElim (show PrimeSpectrum Γ(Y, U.toOpens) from z)

/-- Paper: Complete Example II.2.3.3.1, p. 168. The consequences for the cohomology of `X`. In the
situation of `etale_zariski_affine`, the Zariski constant sheaf `k` has no higher cohomology (`X`
is irreducible), while the étale one has nonzero first cohomology (the double cover given by
`√-1`): the `H^q` of `C_A^Zar(X) ⊗^L_A k` vanish for `q ≠ 0` and `H^0 ≅ k`, and
`H^1(C_A^et(X) ⊗^L_A k) ≠ 0`. Hence the two reductions are not isomorphic, and the canonical map
`zarToEt : C_A^Zar(X) → C_A^et(X)` before reduction by `I` is not an equivalence. The constant
sheaves themselves are in `etale_zariski_constantSheaf`. -/
theorem etale_zariski_example (G : Prism ℤ[X]) (N : Normalized G) (_hG : CyclotomicData G)
    (α : GaloisField 2 4) (_hα : IsPrimitiveRoot α 15)
    (f : Spec (CommRingCat.of (Localization.Away (2 : ℤ))) ⟶
      Spec (CommRingCat.of (ℤ[X] ⧸ G.I))) :
    (∀ q : ℤ, q ≠ 0 → IsZero ((cohomologyModule q).obj
      ((derivedTensorModule (evalModule (Int.castRingHom (GaloisField 2 4)) α)).obj
        (zariskiCohomology f N .primePower)))) ∧
    Nonempty ((cohomologyModule 0).obj
      ((derivedTensorModule (evalModule (Int.castRingHom (GaloisField 2 4)) α)).obj
        (zariskiCohomology f N .primePower)) ≅
      evalModule (Int.castRingHom (GaloisField 2 4)) α) ∧
    ¬ IsZero ((cohomologyModule 1).obj
      ((derivedTensorModule (evalModule (Int.castRingHom (GaloisField 2 4)) α)).obj
        (etaleCohomology f N .primePower))) ∧
    ¬ Nonempty ((derivedTensorModule (evalModule (Int.castRingHom (GaloisField 2 4)) α)).obj
        (zariskiCohomology f N .primePower) ≅
      (derivedTensorModule (evalModule (Int.castRingHom (GaloisField 2 4)) α)).obj
        (etaleCohomology f N .primePower)) ∧
    ¬ IsIso (zarToEt f N .primePower) := by
  sorry

/-- Paper: Complete Corollary II.2.3.3.2, p. 168. Failure of quasi-coherence on the base, on the
étale site. For `X = Spec ℤ[1/2]` as in Example II.2.3.3.1 the integer `2` is a unit on `X`
(`isUnit_two_away`), yet multiplication by `2` is not invertible on the cohomology sheaves of the
étale hypersheafification of the affine complex: for some `q` the `q`th cohomology sheaf is not an
isomorphism under multiplication by `2`, so these cohomology sheaves carry no structure of
`𝒪_X`-modules compatible with addition, in particular they are not quasi-coherent `𝒪_X`-modules.
For every `r ≥ 15` the same holds after derived reduction by the `h`-factorial ideal `I^r 𝔣_r` of
the base (the cone of multiplication by a generator `c` of that ideal; generators exist by
`cyclotomicWitness`) and when we stop at order `r` in the inverse system of envelopes
(`etaleSheafComplexOf f (levelCosimplicial f N k r)`). The corollary is meant on both sites of
Example II.2.3.3.1; the Zariski form is `failure_of_quasiCoherence_zariski`.

Deviation: the printed text does not define an `𝒪_X`-module structure on the cohomology sheaves;
non-quasi-coherence is recorded through the key step of its proof, that `2` does not act
invertibly although `2` is a unit of `Γ(X, 𝒪_X)`. The reduction by `I^r 𝔣_r = (c)` is the cone of
multiplication by `c`, since `c` is a nonzerodivisor on `A` (the quotient `A/(c)` has the free
resolution `A →^c A`). -/
theorem failure_of_quasiCoherence (G : Prism ℤ[X]) (N : Normalized G) (_hG : CyclotomicData G)
    (f : Spec (CommRingCat.of (Localization.Away (2 : ℤ))) ⟶
      Spec (CommRingCat.of (ℤ[X] ⧸ G.I))) :
    (∃ q : ℤ, ¬ IsIso ((2 : ℤ) • 𝟙 (HomologicalComplex.homology
      (etaleSheafComplex f N .primePower).obj q))) ∧
    ∀ r : ℕ+, 15 ≤ r → ∀ c : ℤ[X], Ideal.span {c} = G.I ^ (r : ℕ) * factorialIdeal G r →
      (∃ q : ℤ, ¬ IsIso ((2 : ℤ) • 𝟙 (HomologicalComplex.homology
        (CochainComplex.mappingCone (c • 𝟙 (etaleSheafComplex f N .primePower).obj)) q))) ∧
      (∃ q : ℤ, ¬ IsIso ((2 : ℤ) • 𝟙 (HomologicalComplex.homology
        (etaleSheafComplexOf f (levelCosimplicial f N .primePower r)).obj q))) := by
  have : Smooth f := gl341_smooth _hG f
  let Y := Spec (CommRingCat.of (Localization.Away (2 : ℤ)))
  let U := AffineEtale.whole (CommRingCat.of (Localization.Away (2 : ℤ)))
  let J := Scheme.AffineEtale.topology Y
  let W := 𝟭 Y.AffineEtale
  have hU : (⊥ : Sieve U) ∉ J U := by
    intro he
    have : IsDomain (Localization.Away (2 : ℤ)) :=
      Localization.Away.isDomain (show (2 : ℤ) ≠ 0 by decide)
    obtain ⟨V, i, hi, _⟩ := (EtaleChart.mem_affineEtale_topology U ⊥).mp he
      (Classical.arbitrary (PrimeSpectrum (Localization.Away (2 : ℤ))))
    exact hi
  obtain ⟨α, hα⟩ := exists_primitiveRoot_fifteen
  obtain ⟨v, hv, hn⟩ := gl341_lim_out f N α _hG hα
  have h := gl341_site_detect f α J W U hU _ (gl341_incLim f N) v hv hn
  refine ⟨⟨0, (h 0 (map_zero _)).1⟩, ?_⟩
  intro r hr c hc
  have hcr : c ∈ factorialIdeal G r :=
    (show Ideal.span {c} ≤ factorialIdeal G r by rw [hc]; exact Ideal.mul_le_right)
      (Ideal.subset_span (Set.mem_singleton c))
  obtain ⟨w, hw, hn'⟩ := gl341_out f N α _hG hα r hr
  have hz := gl341_site_detect f α J W U hU _ (gl341_inc f N (OrderDual.toDual r)) w hw hn'
  exact ⟨⟨0, (h c (gl341_factorial _hG α hα r hr hcr)).2⟩, ⟨0, (hz 0 (map_zero _)).1⟩⟩

/-- Paper: Complete Corollary II.2.3.3.2, p. 168. Failure of quasi-coherence on the base, on the
Zariski site: the statements of `failure_of_quasiCoherence` for the Zariski hypersheafification of
the affine complex on `X = Spec ℤ[1/2]`. The argument is the same, since the Zariski reduction
`⊗^L_A k` is the nonzero constant sheaf `k`, of characteristic `2`. -/
theorem failure_of_quasiCoherence_zariski (G : Prism ℤ[X]) (N : Normalized G)
    (_hG : CyclotomicData G)
    (f : Spec (CommRingCat.of (Localization.Away (2 : ℤ))) ⟶
      Spec (CommRingCat.of (ℤ[X] ⧸ G.I))) :
    (∃ q : ℤ, ¬ IsIso ((2 : ℤ) • 𝟙 (HomologicalComplex.homology
      (zariskiSheafComplexOf f (completedLevels f N .primePower)).obj q))) ∧
    ∀ r : ℕ+, 15 ≤ r → ∀ c : ℤ[X], Ideal.span {c} = G.I ^ (r : ℕ) * factorialIdeal G r →
      (∃ q : ℤ, ¬ IsIso ((2 : ℤ) • 𝟙 (HomologicalComplex.homology
        (CochainComplex.mappingCone
          (c • 𝟙 (zariskiSheafComplexOf f (completedLevels f N .primePower)).obj)) q))) ∧
      (∃ q : ℤ, ¬ IsIso ((2 : ℤ) • 𝟙 (HomologicalComplex.homology
        (zariskiSheafComplexOf f (levelCosimplicial f N .primePower r)).obj q))) := by
  have : Smooth f := gl341_smooth _hG f
  let Y := Spec (CommRingCat.of (Localization.Away (2 : ℤ)))
  let U : Y.AffineZariskiSite := ⟨⊤, isAffineOpen_top _⟩
  have hU : (⊥ : Sieve U) ∉ Scheme.AffineZariskiSite.grothendieckTopology Y U := by
    intro he
    have : IsDomain (Localization.Away (2 : ℤ)) :=
      Localization.Away.isDomain (show (2 : ℤ) ≠ 0 by decide)
    obtain ⟨V, i, hi, _⟩ := Scheme.AffineZariskiSite.mem_grothendieckTopology.mp he
      (Classical.arbitrary (PrimeSpectrum (Localization.Away (2 : ℤ)))) trivial
    exact hi
  let J := Scheme.AffineZariskiSite.grothendieckTopology Y
  let W := zariskiToEtale Y
  obtain ⟨α, hα⟩ := exists_primitiveRoot_fifteen
  obtain ⟨v, hv, hn⟩ := gl341_lim_out f N α _hG hα
  have h := gl341_site_detect f α J W U hU _ (gl341_incLim f N) v hv hn
  refine ⟨⟨0, (h 0 (map_zero _)).1⟩, ?_⟩
  intro r hr c hc
  have hcr : c ∈ factorialIdeal G r :=
    (show Ideal.span {c} ≤ factorialIdeal G r by rw [hc]; exact Ideal.mul_le_right)
      (Ideal.subset_span (Set.mem_singleton c))
  obtain ⟨w, hw, hn'⟩ := gl341_out f N α _hG hα r hr
  have hz := gl341_site_detect f α J W U hU _ (gl341_inc f N (OrderDual.toDual r)) w hw hn'
  exact ⟨⟨0, (h c (gl341_factorial _hG α hα r hr hcr)).2⟩, ⟨0, (hz 0 (map_zero _)).1⟩⟩

end EtaleZariski

end Masullo.PartII.Chapter2
