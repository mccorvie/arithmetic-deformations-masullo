module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.CechCochains
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.TensorModel
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.FlatChange
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.KFlatFibre
import StacksFrontier.Homology.KFlat.Closure
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete II.3.8.2.5, p. 208. The transpose of a map of Čech–Alexander
cochains over a change of prisms, tested against the derived p-complete objects
of the target. The hypotheses concern only the ordinary closed fibres. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CechCochains

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial TauCeti
open Masullo.ADIV.Interpolation.CrystallinePullback EtaleModel FlatCokernels DerivedCriterion
open Masullo.Foundations.PrismaticSite.SectionModels
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard extend_additive

universe u

local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)

/-- The module underlying an algebra. -/
abbrev forgetMod (T : Type u) [CommRing T] : CommAlgCat.{u} T ⥤ ModuleCat.{u} T :=
  forget₂ (CommAlgCat.{u} T) (AlgCat.{u} T) ⋙ forget₂ (AlgCat.{u} T) (ModuleCat.{u} T)

/-- The Čech–Alexander cochains, in the module universe of the site. -/
abbrev cech {T : Type u} [CommRing T] (L : CosimplicialObject (CommAlgCat.{u} T)) :
    CochainComplex (ModuleCat.{u + 1} T) ℕ := cochains (L ⋙ forgetMod T)

section Maps

variable {T S : Type u} [CommRing T] [CommRing S] (b : T →+* S)
    {L : CosimplicialObject (CommAlgCat.{u} T)} {M : CosimplicialObject (CommAlgCat.{u} S)}

/-- The semilinear maps of cosimplicial modules given by maps of algebras over b. -/
@[expose] def overNat (i : ∀ a, L.obj a →+* M.obj a)
    (hi : ∀ a t, i a (algebraMap T (L.obj a) t) = algebraMap S (M.obj a) (b t))
    (hn : ∀ {a c : SimplexCategory} (θ : a ⟶ c) (x : L.obj a),
      i c ((L.map θ).hom x) = (M.map θ).hom (i a x)) :
    L ⋙ forgetMod T ⟶ (M ⋙ forgetMod S) ⋙ ModuleCat.restrictScalars.{u} b where
  app a := ModuleCat.ofHom (X := (forgetMod T).obj (L.obj a))
    (Y := (ModuleCat.restrictScalars.{u} b).obj ((forgetMod S).obj (M.obj a)))
    { toFun := fun x => i a x
      map_add' := fun x y => map_add (i a) x y
      map_smul' := fun t x => by
        refine (congrArg (i a) (Algebra.smul_def t (show L.obj a from x))).trans ?_
        rw [map_mul, hi]
        exact (Algebra.smul_def (b t) (i a x)).symm }
  naturality _ _ θ := ModuleCat.hom_ext (LinearMap.ext fun x => hn θ x)

/-- The map of Čech–Alexander cochains over a map of base rings. -/
@[expose] def cechMap (i : ∀ a, L.obj a →+* M.obj a)
    (hi : ∀ a t, i a (algebraMap T (L.obj a) t) = algebraMap S (M.obj a) (b t))
    (hn : ∀ {a c : SimplexCategory} (θ : a ⟶ c) (x : L.obj a),
      i c ((L.map θ).hom x) = (M.map θ).hom (i a x)) :
    cech L ⟶ (mc (res b)).obj (cech M) := semi b (overNat b i hi hn)

theorem cechMap_f (i : ∀ a, L.obj a →+* M.obj a)
    (hi : ∀ a t, i a (algebraMap T (L.obj a) t) = algebraMap S (M.obj a) (b t))
    (hn : ∀ {a c : SimplexCategory} (θ : a ⟶ c) (x : L.obj a),
      i c ((L.map θ).hom x) = (M.map θ).hom (i a x)) (n : ℕ) (x : ULift.{u + 1} (L.obj ⦋n⦌)) :
    ((cechMap b i hi hn).f n).hom x = ULift.up (i ⦋n⦌ x.down) := by rfl

variable (H : Ideal T) (L)

/-- Reduction to the closed fibre. -/
@[expose] def reduction : cech L ⟶ (mc (res (Ideal.Quotient.mk H))).obj (cochains (L ⋙ fibre H)) :=
  semi (Ideal.Quotient.mk H)
    { app := fun a => ModuleCat.ofHom (X := (forgetMod T).obj (L.obj a))
        (Y := (ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk H)).obj ((fibre H).obj (L.obj a)))
        { toFun := fun x => proj H (L.obj a) x
          map_add' := fun x y => map_add (proj H (L.obj a)) x y
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }

theorem reduction_f (n : ℕ) (x : ULift.{u + 1} (L.obj ⦋n⦌)) :
    ((reduction L H).f n).hom x = ULift.up (proj H (L.obj ⦋n⦌) x.down) := by rfl

variable {L} {L' : CosimplicialObject (CommAlgCat.{u} T)}

/-- Cochains of a map of cosimplicial algebras. -/
abbrev cechLin (θ : L ⟶ L') : cech L ⟶ cech L' :=
  (mc (ModuleCat.uliftFunctor.{u + 1, u} T)).map ((alternatingCofaceMapComplex _).map
    (Functor.whiskerRight θ (forgetMod T)))

/-- Closed fibres of a map of cosimplicial algebras. -/
abbrev fibreLin (θ : L ⟶ L') : cochains (L ⋙ fibre H) ⟶ cochains (L' ⋙ fibre H) :=
  (mc (ModuleCat.uliftFunctor.{u + 1, u} (T ⧸ H))).map ((alternatingCofaceMapComplex _).map
    (Functor.whiskerRight θ (fibre H)))

theorem reduction_natural (θ : L ⟶ L') : cechLin θ ≫ reduction L' H =
    reduction L H ≫ (mc (res (Ideal.Quotient.mk H))).map (fibreLin H θ) := by
  ext n x
  rfl

private theorem proj_eq_zero (r : T) (C : CommAlgCat.{u} T) (x : C)
    (h : proj (Ideal.span {r}) C x = 0) : ∃ z : C, r • z = x := by
  have h' : x ∈ (Ideal.span {r}).map (algebraMap T C) := Ideal.Quotient.eq_zero_iff_mem.mp h
  rw [Ideal.map_span, Set.image_singleton] at h'
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp h'
  exact ⟨z, (Algebra.smul_def r z).trans (mul_comm _ _)⟩

/-- Reduction to the closed fibre presents ordinary extension to T/r. -/
theorem closed_isIso (r : T) (hH : H = Ideal.span {r}) (n : ℕ) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} (Ideal.Quotient.mk H)).homEquiv _ _).symm
      ((reduction L H).f n)) := by
  subst hH
  refine reduction_isIso r _ ?_ ?_
  · rintro ⟨y⟩
    obtain ⟨x, rfl⟩ := proj_surjective _ y
    exact ⟨⟨x⟩, rfl⟩
  · intro x hx
    obtain ⟨z, hz⟩ := proj_eq_zero r (L.obj ⦋n⦌) x.down (congrArg ULift.down hx)
    exact ⟨⟨z⟩, ULift.ext hz⟩

end Maps

variable {p : Nat.Primes} [Fact p.val.Prime] {T S : Type u} [CommRing T] [CommRing S]
    [DeltaRing p.val T] [DeltaRing p.val S] {H : Ideal T} {K : Ideal S}
    {R : CommAlgCat.{u} (T ⧸ H)} {Y : CommAlgCat.{u} (S ⧸ K)} {b : T →+* S}

private theorem lift_baseChange {A k M N : Type u} [CommRing A] [CommRing k] [Algebra A k]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower A k N]
    (f : M →ₗ[A] N) (h : IsBaseChange k f) {N' : Type (u + 1)} [AddCommGroup N'] [Module A N']
    [Module k N'] [IsScalarTower A k N'] (e : N ≃ₗ[k] N') :
    ∃ g : ULift.{u + 1} M →ₗ[A] N', (∀ x, g x = e (f x.down)) ∧ IsBaseChange k g := by
  let g : ULift.{u + 1} M →ₗ[A] N' :=
    { toFun := fun x => e (f x.down)
      map_add' := fun x y => (congrArg e (map_add f x.down y.down)).trans (map_add e _ _)
      map_smul' := fun a x => (congrArg e ((map_smul f a x.down).trans
        (algebraMap_smul k a (f x.down)).symm)).trans ((map_smul e _ _).trans (algebraMap_smul k a _)) }
  refine ⟨g, fun _ => rfl, IsBaseChange.of_equiv ((TensorProduct.AlgebraTensorModule.congr
    (LinearEquiv.refl k k) ULift.moduleEquiv) ≪≫ₗ h.equiv ≪≫ₗ e) fun x => congrArg e ?_⟩
  exact (h.equiv_tmul 1 x.down).trans (one_smul k _)

private theorem two_step {A k k' E E₀ N : Type u} [CommRing A] [CommRing k] [CommRing k'] [CommRing E]
    [CommRing E₀] [CommRing N] [Algebra A k] [Algebra k k'] [Algebra A k'] [IsScalarTower A k k']
    [Algebra A E] [Algebra k E₀] [Algebra A E₀] [IsScalarTower A k E₀] [Algebra k' N] [Algebra k N]
    [IsScalarTower k k' N] [Algebra A N] [IsScalarTower A k' N] (α : E →+* E₀) (β : E₀ →+* N)
    (h₁ : IsPushout (CommRingCat.ofHom (algebraMap A k)) (CommRingCat.ofHom (algebraMap A E))
      (CommRingCat.ofHom (algebraMap k E₀)) (CommRingCat.ofHom α))
    (h₂ : IsPushout (CommRingCat.ofHom (algebraMap k k')) (CommRingCat.ofHom (algebraMap k E₀))
      (CommRingCat.ofHom (algebraMap k' N)) (CommRingCat.ofHom β)) :
    ∃ f : E →ₗ[A] N, (∀ x, f x = β (α x)) ∧ IsBaseChange k' f := by
  have : IsScalarTower A k N := IsScalarTower.to₁₂₄ A k k' N
  obtain ⟨f, hf, hf'⟩ := scalar_baseChange α h₁
  obtain ⟨g, hg, hg'⟩ := scalar_baseChange β h₂
  exact ⟨_, fun x => (hg _).trans (congrArg β (hf x)), hf'.comp hg'⟩

private theorem change_isIso (F : Change p b R Y) (hK : K = Ideal.span {(p.val : S)})
    {L : CosimplicialObject (CommAlgCat.{u} T)} {M : CosimplicialObject (CommAlgCat.{u} S)}
    (i : ∀ a, L.obj a →+* M.obj a)
    (hi : ∀ a t, i a (algebraMap T (L.obj a) t) = algebraMap S (M.obj a) (b t))
    (hn : ∀ {a c : SimplexCategory} (θ : a ⟶ c) (x : L.obj a),
      i c ((L.map θ).hom x) = (M.map θ).hom (i a x))
    (hP : ∀ a, IsPushout (CommRingCat.ofHom (Ideal.quotientMap K b (Ideal.map_le_iff_le_comap.mp F.ideal.le)))
      (CommRingCat.ofHom (algebraMap (T ⧸ H) (Fibre H (L.obj a))))
      (CommRingCat.ofHom (algebraMap (S ⧸ K) (Fibre K (M.obj a))))
      (CommRingCat.ofHom (TensorModel.overMap F (i a) (hi a)))) (n : ℕ) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} (Ideal.Quotient.mk K)).homEquiv _ _).symm
      (((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} b).homEquiv _ _).symm
        ((cechMap b i hi hn).f n) ≫ (reduction M K).f n)) := by
  subst hK
  let K := Ideal.span {(p.val : S)}
  let ρ := Ideal.quotientMap K b (Ideal.map_le_iff_le_comap.mp F.ideal.le)
  let N := Fibre K (M.obj ⦋n⦌)
  let := ρ.toAlgebra
  let := ((Ideal.Quotient.mk K).comp b).toAlgebra
  let := ((algebraMap (S ⧸ K) N).comp ρ).toAlgebra
  let := ((algebraMap (S ⧸ K) N).comp ((Ideal.Quotient.mk K).comp b)).toAlgebra
  let := ((algebraMap (T ⧸ H) (Fibre H (L.obj ⦋n⦌))).comp (Ideal.Quotient.mk H)).toAlgebra
  have h₁ : IsScalarTower T (T ⧸ H) (S ⧸ K) := .of_algebraMap_eq' rfl
  have h₂ : IsScalarTower (T ⧸ H) (S ⧸ K) N := .of_algebraMap_eq' rfl
  have h₃ : IsScalarTower T (S ⧸ K) N := .of_algebraMap_eq' rfl
  have h₄ : IsScalarTower T (T ⧸ H) (Fibre H (L.obj ⦋n⦌)) := .of_algebraMap_eq' rfl
  obtain ⟨f, hf, hf'⟩ := two_step (A := T) (k := T ⧸ H) (k' := S ⧸ K) (proj H (L.obj ⦋n⦌))
    (TensorModel.overMap F (i ⦋n⦌) (hi ⦋n⦌))
    (TensorModel.quotient_pushout (algebraMap T (L.obj ⦋n⦌)) H _ rfl).flip (hP ⦋n⦌)
  let N' := (cochains (M ⋙ fibre K)).X n
  let := Module.compHom N' ((Ideal.Quotient.mk K).comp b)
  have h₅ : IsScalarTower T (S ⧸ K) N' := .of_algebraMap_smul fun _ _ => rfl
  let e : N ≃ₗ[S ⧸ K] N' := (ULift.moduleEquiv (R := S ⧸ K) (M := N)).symm
  obtain ⟨g, hg, hg'⟩ := lift_baseChange f hf' e
  refine baseChange_isIso (p.val : S) b _ _ ⟨g, fun x => (hg x).trans ?_, hg'⟩
  exact congrArg ULift.up (hf x.down)

private theorem regular_extend {A : Type u} [CommRing A] (r : A)
    (X : CochainComplex (ModuleCat.{u + 1} A) ℕ) (h : ∀ n, IsSMulRegular (X.X n) r) (i : ℤ) :
    IsSMulRegular ((X.extend emb).X i) r := by
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    let e := (X.extendXIso emb (i := n) rfl).toLinearEquiv
    intro x y hxy
    exact e.injective (h n (((map_smul e r x).symm.trans (congrArg e hxy)).trans (map_smul e r y)))
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (X.isZero_extend_X emb i (fun n hn => hi ⟨n, hn⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem regular_cech {A : Type u} [CommRing A] {L : CosimplicialObject (CommAlgCat.{u} A)}
    (h : ∀ a, IsRegular (p.val : L.obj a)) (i : ℤ) :
    IsSMulRegular (((cech L).extend emb).X i) (p.val : A) := by
  refine regular_extend _ _ (fun n x y hxy => ULift.ext ((h ⦋n⦌).left ?_)) i
  have hz (z : L.obj ⦋n⦌) : (p.val : A) • z = (p.val : L.obj ⦋n⦌) * z := by
    rw [Algebra.smul_def, map_natCast]
  exact (hz x.down).symm.trans ((congrArg ULift.down hxy).trans (hz y.down))

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. The transpose of a map of
Čech–Alexander cochains over a change of crystalline prisms is orthogonal to the
derived p-complete objects. The map factors through a diagram M₁ whose closed
fibre is the ordinary base change, followed by a quasi-isomorphism on closed
fibres. -/
theorem cech_bijective (F : Change p b R Y) (hH : H = Ideal.span {(p.val : T)})
    (hK : K = Ideal.span {(p.val : S)}) (hT : (p.val : T) ∈ nonZeroDivisors T)
    (hS : (p.val : S) ∈ nonZeroDivisors S)
    {L : CosimplicialObject (CommAlgCat.{u} T)} {M₁ M : CosimplicialObject (CommAlgCat.{u} S)}
    (hL : ∀ a, IsRegular (p.val : L.obj a)) (hM : ∀ a, IsRegular (p.val : M.obj a))
    (hf : Flat H L) (i : ∀ a, L.obj a →+* M₁.obj a)
    (hi : ∀ a t, i a (algebraMap T (L.obj a) t) = algebraMap S (M₁.obj a) (b t))
    (hn : ∀ {a c : SimplexCategory} (θ : a ⟶ c) (x : L.obj a),
      i c ((L.map θ).hom x) = (M₁.map θ).hom (i a x))
    (hP : ∀ a, IsPushout (CommRingCat.ofHom (Ideal.quotientMap K b (Ideal.map_le_iff_le_comap.mp F.ideal.le)))
      (CommRingCat.ofHom (algebraMap (T ⧸ H) (Fibre H (L.obj a))))
      (CommRingCat.ofHom (algebraMap (S ⧸ K) (Fibre K (M₁.obj a))))
      (CommRingCat.ofHom (TensorModel.overMap F (i a) (hi a))))
    (θ : M₁ ⟶ M)
    (hθ : QuasiIso ((alternatingCofaceMapComplex _).map (Functor.whiskerRight θ (fibre K))))
    (c : cech L ⟶ (mc (res b)).obj (cech M))
    (hc : c = cechMap b i hi hn ≫ (mc (res b)).map (cechLin θ))
    {Z : DerivedCategory (ModuleCat.{u + 1} S)} (hZ : IsDerivedCompleteAt Z (p.val : S)) :
    Function.Bijective (fun k : DerivedCategory.Q.obj ((cech M).extend emb) ⟶ Z =>
      derivedTranspose b (extendAfter (res b) c) ≫ k) := by
  subst hc hH hK
  let πT := Ideal.Quotient.mk (Ideal.span {(p.val : T)})
  let πS := Ideal.Quotient.mk (Ideal.span {(p.val : S)})
  let y := extendAfter (res πS) (reduction M (Ideal.span {(p.val : S)}))
  let y₁ := extendAfter (res πS) (reduction M₁ (Ideal.span {(p.val : S)}))
  let z := extendAfter (res πT) (reduction L (Ideal.span {(p.val : T)}))
  let c₁ := extendAfter (res b) (cechMap b i hi hn)
  let t := HomologicalComplex.extendMap (cechLin θ) emb
  let g := HomologicalComplex.extendMap (fibreLin (Ideal.span {(p.val : S)}) θ) emb
  have hy : IsIso (transpose πS y) := by
    have hn (n : ℤ) : IsIso ((transpose πS y).f n) :=
      transpose_extend _ _ (closed_isIso _ (p.val : S) rfl) n
    exact HomologicalComplex.Hom.isIso_of_components _
  have hz : IsIso (transpose πT z) := by
    have hn (n : ℤ) : IsIso ((transpose πT z).f n) :=
      transpose_extend _ _ (closed_isIso _ (p.val : T) rfl) n
    exact HomologicalComplex.Hom.isIso_of_components _
  have hx : IsIso (transpose πS (transpose b c₁ ≫ y₁)) := by
    have hn (n : ℤ) : IsIso ((transpose πS (transpose b c₁ ≫ y₁)).f n) :=
      transpose_extend_two _ _ _ _ (change_isIso F rfl i hi hn hP) n
    exact HomologicalComplex.Hom.isIso_of_components _
  have hg : QuasiIso g := by
    have h : QuasiIso (fibreLin (Ideal.span {(p.val : S)}) θ) := by
      have := hθ
      infer_instance
    exact (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr h
  have hsq : t ≫ y = y₁ ≫ (rc πS).map g :=
    (extendAfter_pre _ _ _).symm.trans ((congrArg (extendAfter (res πS))
      (reduction_natural (Ideal.span {(p.val : S)}) θ)).trans (extendAfter_post _ _ _))
  have hc : transpose b (extendAfter (res b) (cechMap b i hi hn ≫ (mc (res b)).map (cechLin θ))) =
      transpose b c₁ ≫ t := by
    rw [extendAfter_post]
    exact Adjunction.homEquiv_naturality_right_symm _ _ _
  have hq : QuasiIso ((bc πS).map (transpose b c₁ ≫ t)) := by
    have h : (bc πS).map (transpose b c₁ ≫ t) ≫ transpose πS y =
        transpose πS (transpose b c₁ ≫ y₁) ≫ g := by
      refine (Adjunction.homEquiv_naturality_left_symm _ _ _).symm.trans ?_
      refine Eq.trans (congrArg _ ?_) (Adjunction.homEquiv_naturality_right_symm _ _ _)
      rw [Category.assoc, hsq, Category.assoc]
    rw [← quasiIso_iff_comp_right _ (transpose πS y), h]
    infer_instance
  have hk : CochainComplex.KFlat.{u, u + 1} ((bc πT).obj ((cech L).extend emb)) :=
    CochainComplex.kFlat_of_iso.{u, u + 1} (asIso (transpose πT z)).symm (kFlat_fibre.{u, u + 1} hf)
  exact bijective_transpose b (p.val : T) (p.val : S) (map_natCast b _) hT hS _
    (regular_cech hL) (regular_cech hM) hk (hc ▸ hq) hZ

end Masullo.ADIV.PrimeComparison.CechCochains
