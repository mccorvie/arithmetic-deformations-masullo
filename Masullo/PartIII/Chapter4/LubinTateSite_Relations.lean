module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import StacksFrontier.RingTheory.DeRham.PolynomialHomotopy
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Masullo.PartIII.Chapter4.LubinTateSite_Relations_Imports

/-! Complete Theorem III.4.2.2.1, p. 313. Differential forms on a
quotient. The kernel argument follows StacksFrontier, LogPolesRestriction
(Stacks 0FMW), using the presentation of an exterior power (Stacks 00DO).
Here we only need containment in a given submodule. -/

noncomputable section
namespace Masullo.ADIII.LubinTateRelations

open CategoryTheory Limits KaehlerDifferential
open scoped TensorProduct

section Forms
variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
local notation "W[" A "," n "]" => (⋀[A]^n (Ω[A⁄k]))

private def forms (p : A →ₐ[k] B) (n : ℕ) : W[A,n] →ₗ[k] W[B,n] :=
  let : Algebra A B := p.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' p.comp_algebraMap.symm
  (mapExteriorPower k A B n).restrictScalars k

private theorem forms_smul (p : A →ₐ[k] B) (n : ℕ) (a : A) (x : W[A,n]) :
    forms p n (a • x) = p a • forms p n x := by
  let : Algebra A B := p.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' p.comp_algebraMap.symm
  exact (map_smul (mapExteriorPower k A B n) a x).trans (IsScalarTower.algebraMap_smul B a _).symm

private theorem forms_wedge (p : A →ₐ[k] B) (n : ℕ) (a : A) (x : W[A,n]) :
    forms p (n+1) (exteriorPower.wedgeLeft (D k A a) n x) =
      exteriorPower.wedgeLeft (D k B (p a)) n (forms p n x) := by
  let : Algebra A B := p.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' p.comp_algebraMap.symm
  have h := mapExteriorPower_wedgeLeft k A B n (D k A a) x
  rw [map_D] at h
  exact h

private theorem forms_surj (p : A →ₐ[k] B) (hp : Function.Surjective p) (n : ℕ) :
    Function.Surjective (forms p n) := by
  let : Algebra A B := p.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' p.comp_algebraMap.symm
  have hd := KaehlerDifferential.map_surjective_of_surjective k k A B hp
  intro y
  have hy : y ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B n (M := Ω[B⁄k]))) := by
    rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    choose u hu using fun i ↦ hd (v i)
    exact ⟨exteriorPower.ιMulti A n u, (mapExteriorPower_ιMulti k A B n u).trans
      (congrArg (exteriorPower.ιMulti B n) (funext hu))⟩
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ _ _ h h' =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨y, rfl⟩ := h'
    exact ⟨x + y, map_add _ _ _⟩
  | smul r _ _ h =>
    obtain ⟨s, rfl⟩ := hp r
    obtain ⟨x, rfl⟩ := h
    exact ⟨s • x, forms_smul p n s x⟩

variable (k) (I : Ideal A)

private def reduce (n : ℕ) := ExteriorAlgebra.exteriorPowerBaseChangeMap A (A ⧸ I) Ω[A⁄k] n

private theorem reduce_eq (n : ℕ) (x : W[A,n]) :
    reduce k I n x = exteriorPower.baseChangeEquiv A Ω[A⁄k] (A ⧸ I) n ((1 : A ⧸ I) ⊗ₜ[A] x) := by
  rw [ExteriorAlgebra.exteriorPowerBaseChange_tmul, one_smul]
  rfl

private theorem reduce_surj (n : ℕ) : Function.Surjective (reduce k I n) := by
  intro y
  obtain ⟨z, rfl⟩ := (exteriorPower.baseChangeEquiv A Ω[A⁄k] (A ⧸ I) n).surjective y
  let e := TensorProduct.quotTensorEquivQuotSMul W[A,n] I
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e z)
  exact ⟨x, (reduce_eq k I n x).trans (congrArg _ (e.injective
    ((TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x).trans hx)))⟩

private theorem reduce_ker (n : ℕ) {x : W[A,n]} (h : reduce k I n x = 0) :
    x ∈ I • (⊤ : Submodule A W[A,n]) := by
  rw [reduce_eq, LinearEquiv.map_eq_zero_iff] at h
  rw [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker]
  exact h

private theorem reduce_wedge (n : ℕ) (a : A) (x : W[A,n]) :
    reduce k I (n+1) (exteriorPower.wedgeLeft (D k A a) n x) =
      exteriorPower.wedgeLeft ((1 : A ⧸ I) ⊗ₜ[A] D k A a) n (reduce k I n x) := by
  let l := exteriorPower.wedgeLeft (R := A) (D k A a) n
  let l' := exteriorPower.wedgeLeft (R := A ⧸ I) ((1 : A ⧸ I) ⊗ₜ[A] D k A a) n
  suffices h : (reduce k I (n+1)).comp l = (l'.restrictScalars A).comp (reduce k I n)
    from LinearMap.congr_fun h x
  refine LinearMap.ext_on (exteriorPower.ιMulti_span A n Ω[A⁄k]) ?_
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.comp_apply, l, l', reduce, LinearMap.coe_restrictScalars,
    exteriorPower.wedgeLeft_ιMulti, ExteriorAlgebra.exteriorPowerBaseChangeMap_ιMulti]
  exact congrArg (exteriorPower.ιMulti (A ⧸ I) (n+1)) (funext fun i ↦
    Fin.cases rfl (fun _ ↦ rfl) i)

private theorem restrict_eq (n : ℕ) :
    mapExteriorPower k A (A ⧸ I) n =
      ((exteriorPower.map n (mapBaseChange k A (A ⧸ I))).restrictScalars A).comp (reduce k I n) := by
  refine LinearMap.ext_on (exteriorPower.ιMulti_span A n Ω[A⁄k]) ?_
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.comp_apply, reduce, LinearMap.coe_restrictScalars,
    mapExteriorPower_ιMulti, ExteriorAlgebra.exteriorPowerBaseChangeMap_ιMulti,
    exteriorPower.map_apply_ιMulti]
  refine congrArg (exteriorPower.ιMulti (A ⧸ I) n) (funext fun i ↦ ?_)
  rw [Function.comp_apply, mapBaseChange_tmul, one_smul]

private theorem kernel_le (N : ∀ n : ℕ, Submodule A W[A,n])
    (hs : ∀ n, I • (⊤ : Submodule A W[A,n]) ≤ N n)
    (hd : ∀ n a, a ∈ I → ∀ x : W[A,n], exteriorPower.wedgeLeft (D k A a) n x ∈ N (n+1))
    (n : ℕ) : LinearMap.ker (mapExteriorPower k A (A ⧸ I) n) ≤ N n := by
  intro x hx
  rw [LinearMap.mem_ker, restrict_eq, LinearMap.comp_apply, LinearMap.coe_restrictScalars] at hx
  let f := mapBaseChange k A (A ⧸ I)
  cases n with
  | zero =>
    apply hs 0
    apply reduce_ker k I 0
    apply (exteriorPower.zeroEquiv (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄k])).injective
    have h := LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality f) (reduce k I 0 x)
    rw [LinearMap.comp_apply, hx, map_zero] at h
    exact h.symm.trans (map_zero _).symm
  | succ n =>
    have hpos : reduce k I (n+1) x ∈ LinearMap.range (ExtPow.beta n (LinearMap.ker f).subtype) := by
      rw [(exterior_power_presentation (LinearMap.ker f).subtype f
        (mapBaseChange_surjective k A (A ⧸ I) Ideal.Quotient.mk_surjective)
        (Submodule.range_subtype _) n).2]
      exact hx
    obtain ⟨z, hz⟩ := hpos
    have hmem : reduce k I (n+1) x ∈ (N (n+1)).map (reduce k I (n+1)) := by
      rw [← hz]
      clear hz
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | tmul u ξ =>
        obtain ⟨c, hc⟩ : ∃ c, kerCotangentToTensor k A (A ⧸ I) c =
            (u : (A ⧸ I) ⊗[A] Ω[A⁄k]) :=
          (range_kerCotangentToTensor k A (A ⧸ I) Ideal.Quotient.mk_surjective).ge u.property
        obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ c
        obtain ⟨y, rfl⟩ := reduce_surj k I n ξ
        have ha : (a : A) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp a.property)
        refine ⟨_, hd n _ ha y, ?_⟩
        rw [reduce_wedge]
        refine Subtype.ext ?_
        rw [exteriorPower.coe_wedgeLeft, ExtPow.beta_tmul,
          show (LinearMap.ker f).subtype u = (1 : A ⧸ I) ⊗ₜ[A] D k A (a : A) by
            rw [Submodule.subtype_apply, ← hc, kerCotangentToTensor_toCotangent]]
    obtain ⟨y, hy, he⟩ := hmem
    have hxy : x - y ∈ N (n+1) := hs _ (reduce_ker _ _ _ (by rw [map_sub, he, sub_self]))
    exact (sub_add_cancel x y) ▸ (N _).add_mem hxy hy

end Forms

section Pair

variable {k A B C : Type} [CommRing k] [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C] (a b : A →ₐ[k] B) (p : B →ₐ[k] C)
local notation "W[" A "," n "]" => (⋀[A]^n (Ω[A⁄k]))

private def differences (hs : ∀ y, ∃ x, a x = y ∧ b x = y) (n : ℕ) :
    Submodule B W[B,n] where
  carrier := {x | ∃ y, forms a n y - forms b n y = x}
  zero_mem' := ⟨0, by rw [map_zero, map_zero, sub_zero]⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, by rw [map_add, map_add]; abel⟩
  smul_mem' := by
    rintro y _ ⟨x, rfl⟩
    obtain ⟨r, ha, hb⟩ := hs y
    exact ⟨r • x, by rw [forms_smul, forms_smul, ha, hb, smul_sub]⟩

private theorem forms_kernel (hp : Function.Surjective p)
    (hs : ∀ y, ∃ x, a x = y ∧ b x = y)
    (he : ∀ y, p y = 0 → ∃ x, a x - b x = y) (n : ℕ) :
    LinearMap.ker (forms p n) ≤ (differences a b hs n).restrictScalars k := by
  let : Algebra B C := p.toRingHom.toAlgebra
  have : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq' p.comp_algebraMap.symm
  have ha : Function.Surjective a := fun y ↦ (hs y).imp fun _ h ↦ h.1
  have hpair (y : B) (hy : p y = 0) : ∃ x, a x = y ∧ b x = 0 := by
    obtain ⟨r, hr⟩ := he y hy
    obtain ⟨s, h, h'⟩ := hs (b r)
    exact ⟨r - s, by rw [map_sub, h, hr], by rw [map_sub, h', sub_self]⟩
  let e : (B ⧸ RingHom.ker p) ≃ₐ[B] C :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId B C) hp
  suffices h : LinearMap.ker (mapExteriorPower k B C n) ≤ differences a b hs n from
    fun _ h' ↦ h h'
  rw [← ker_mapExteriorPower_eq_of_algEquiv k B e n]
  refine kernel_le k _ (differences a b hs) ?_ ?_ n
  · intro i
    refine Submodule.smul_le.mpr fun y hy z _ ↦ ?_
    obtain ⟨x, hax, hbx⟩ := hpair y hy
    obtain ⟨ω, rfl⟩ := forms_surj a ha i z
    exact ⟨x • ω, by rw [forms_smul, forms_smul, hax, hbx, zero_smul, sub_zero]⟩
  · intro i y hy z
    obtain ⟨x, hax, hbx⟩ := hpair y hy
    obtain ⟨ω, rfl⟩ := forms_surj a ha i z
    exact ⟨exteriorPower.wedgeLeft (D k A x) i ω, by
      rw [forms_wedge, forms_wedge, hax, hbx, map_zero, exteriorPower.wedgeLeft_zero,
        LinearMap.zero_apply, sub_zero]⟩

end Pair

section Coforks

variable {k : Type} [CommRing k]

/-- A degreewise surjection whose kernel consists of differences
has the required universal property in the category of complexes. -/
public theorem cofork {X Y Z : CochainComplex (ModuleCat.{0} k) ℤ} (a b : X ⟶ Y) (p : Y ⟶ Z)
    (w : a ≫ p = b ≫ p)
    (h : ∀ i, Function.Surjective (p.f i) ∧
      ∀ y, p.f i y = 0 → ∃ x, a.f i x - b.f i x = y) :
    Nonempty (IsColimit (Cofork.ofπ p w)) := by
  refine ⟨HomologicalComplex.isColimitOfEval _ _ fun i ↦ ?_⟩
  refine (isColimitMapCoconeCoforkEquiv _ w).symm ?_
  have hex : Function.Exact (a.f i - b.f i).hom (p.f i).hom := by
    intro y
    refine ⟨(h i).2 y, ?_⟩
    rintro ⟨x, rfl⟩
    change p.f i (a.f i x - b.f i x) = 0
    rw [map_sub, sub_eq_zero]
    exact ConcreteCategory.congr_hom (congrArg (fun f ↦ HomologicalComplex.Hom.f f i) w) x
  exact Preadditive.isColimitCoforkOfCokernelCofork
    (ModuleCat.isColimitCokernelCofork (a.f i - b.f i) (p.f i) hex (h i).1)

end Coforks

section Extended

open HomologicalComplex

variable {k : Type} [CommRing k]
local notation "up" => ComplexShape.embeddingUpNat

private theorem extend_cofork {X Y Z : CochainComplex (ModuleCat.{0} k) ℕ} (a b : X ⟶ Y) (p : Y ⟶ Z)
    (w : extendMap a up ≫ extendMap p up = extendMap b up ≫ extendMap p up)
    (h : ∀ i, Function.Surjective (p.f i) ∧
      ∀ y, p.f i y = 0 → ∃ x, a.f i x - b.f i x = y) :
    Nonempty (IsColimit (Cofork.ofπ (extendMap p up) w)) := by
  apply cofork _ _ _ w
  intro i
  by_cases hi : ∃ n, (up).f n = i
  · obtain ⟨n, hn⟩ := hi
    rw [extendMap_f _ up hn, extendMap_f _ up hn, extendMap_f _ up hn]
    let e := X.extendXIso up hn
    let d := Y.extendXIso up hn
    let c := Z.extendXIso up hn
    refine ⟨(ConcreteCategory.bijective_of_isIso c.inv).2.comp ((h n).1.comp
      (ConcreteCategory.bijective_of_isIso d.hom).2), fun y hy ↦ ?_⟩
    have hy' : p.f n (d.hom y) = 0 :=
      (ConcreteCategory.bijective_of_isIso c.inv).1 (hy.trans (map_zero c.inv.hom).symm)
    obtain ⟨x, hx⟩ := (h n).2 _ hy'
    refine ⟨e.inv x, ?_⟩
    change d.inv (a.f n (e.hom (e.inv x))) - d.inv (b.f n (e.hom (e.inv x))) = y
    rw [ModuleCat.hom_inv_apply, ← map_sub, hx, ModuleCat.inv_hom_apply]
  · have := ModuleCat.subsingleton_of_isZero
      (Z.isZero_extend_X up i fun n hn ↦ hi ⟨n, hn⟩)
    have := ModuleCat.subsingleton_of_isZero
      (Y.isZero_extend_X up i fun n hn ↦ hi ⟨n, hn⟩)
    exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]

/-- Pullback of forms with the algebra structure carried by the given homomorphism. -/
@[expose] public def pull (p : A →ₐ[k] B) : deRhamComplex k A ⟶ deRhamComplex k B :=
  letI : Algebra A B := p.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' p.comp_algebraMap.symm
  deRhamComplexMap k A B

/-- Paper: Complete Theorem III.4.2.2.1, p. 313. A pair presenting a
quotient and admitting simultaneous lifts of scalars presents the
extended de Rham complex by a coequalizer of complexes of modules. -/
public theorem forms_cofork (a b : A →ₐ[k] B) (p : B →ₐ[k] C)
    (hp : Function.Surjective p)
    (hs : ∀ y, ∃ x, a x = y ∧ b x = y)
    (he : ∀ y, p y = 0 → ∃ x, a x - b x = y)
    (w : extendMap (pull a) up ≫ extendMap (pull p) up =
      extendMap (pull b) up ≫ extendMap (pull p) up) :
    Nonempty (IsColimit (Cofork.ofπ (extendMap (pull p) up) w)) :=
  extend_cofork _ _ _ w fun n ↦ ⟨forms_surj p hp n, fun _ h ↦ forms_kernel a b p hp hs he n h⟩

end Extended

section Presentation

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- Conditions on the two substitutions and their common quotient. -/
public structure Pair (a b : A →ₐ[R] B) (p : B →ₐ[R] C) : Prop where
  surj : Function.Surjective p
  comp : p.comp a = p.comp b
  same : ∀ y, ∃ x, a x = y ∧ b x = y
  ker : ∀ y, p y = 0 → ∃ x, a x - b x = y

/-- The simultaneous lifts and the presentation of the kernel survive
arbitrary scalar extension by right exactness. -/
public theorem Pair.tensor {a b : A →ₐ[R] B} {p : B →ₐ[R] C} (h : Pair a b p)
    (T : Type) [CommRing T] [Algebra R T] :
    let m := AlgHom.id R T
    let α := Algebra.TensorProduct.map m a
    let β := Algebra.TensorProduct.map m b
    let π := Algebra.TensorProduct.map m p
    Function.Surjective π ∧ (∀ y, ∃ x, α x = y ∧ β x = y) ∧
      (∀ y, π y = 0 → ∃ x, α x - β x = y) := by
  intro m α β π
  have eq {X Y : Type} [CommRing X] [CommRing Y] [Algebra R X] [Algebra R Y]
      (f : X →ₐ[R] Y) (x : T ⊗[R] X) :
      Algebra.TensorProduct.map m f x = f.toLinearMap.lTensor T x := by
    induction x using TensorProduct.inductionOn with
    | tmul u v => rw [Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul]; rfl
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective T
      (show Function.Surjective p.toLinearMap from h.surj) y
    exact ⟨x, (eq p x).trans hx⟩
  · induction y using TensorProduct.inductionOn with
    | tmul u v =>
      obtain ⟨r, hr, hr'⟩ := h.same v
      exact ⟨u ⊗ₜ[R] r, by rw [eq a, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, hr],
        by rw [eq b, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, hr']⟩
    | add _ _ hx hy =>
      obtain ⟨x, rfl, hx⟩ := hx
      obtain ⟨y, rfl, hy⟩ := hy
      exact ⟨x+y, map_add _ _ _, by rw [map_add, hx, hy]⟩
  · have hex : Function.Exact (a.toLinearMap - b.toLinearMap) p.toLinearMap := by
      intro y
      refine ⟨h.ker y, ?_⟩
      rintro ⟨x, rfl⟩
      change p (a x - b x) = 0
      rw [map_sub, sub_eq_zero]
      exact AlgHom.congr_fun h.comp x
    obtain ⟨x, hx⟩ := (lTensor_exact T hex h.surj y).mp ((eq p y).symm.trans hy)
    exact ⟨x, by rw [eq a, eq b, ← LinearMap.sub_apply, ← LinearMap.lTensor_sub]; exact hx⟩

open MvPolynomial

/-- Choose polynomial variables for the generators, and one extra
variable for each equation, evaluated at that equation and at zero. -/
public theorem exists_pair (R C : Type) [CommRing R] [CommRing C] [Algebra R C]
    [IsNoetherianRing R] [Algebra.FiniteType R C] :
    ∃ (n : ℕ) (I : Type) (_ : Fintype I)
      (a b : MvPolynomial I R →ₐ[R] MvPolynomial (Fin n) R)
      (p : MvPolynomial (Fin n) R →ₐ[R] C), Pair a b p := by
  obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R C)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker p)
  let I := Fin n ⊕ ↥s
  let a := aeval (R := R) (Sum.elim (X (R := R)) (fun i : ↥s ↦ i.val) : I → MvPolynomial (Fin n) R)
  let b := aeval (R := R) (Sum.elim (X (R := R)) (fun _ : ↥s ↦ 0) : I → MvPolynomial (Fin n) R)
  have hsame (y : MvPolynomial (Fin n) R) : ∃ x, a x = y ∧ b x = y := by
    have ha : a.comp (rename Sum.inl) = AlgHom.id R _ := by
      ext i; simp only [a, AlgHom.comp_apply, rename_X, aeval_X, Sum.elim_inl, AlgHom.id_apply]
    have hb : b.comp (rename Sum.inl) = AlgHom.id R _ := by
      ext i; simp only [b, AlgHom.comp_apply, rename_X, aeval_X, Sum.elim_inl, AlgHom.id_apply]
    exact ⟨_, AlgHom.congr_fun ha y, AlgHom.congr_fun hb y⟩
  refine ⟨n, I, inferInstance, a, b, p, hp, ?_, hsame, ?_⟩
  · ext i
    cases i with
    | inl i => simp only [a, b, AlgHom.comp_apply, aeval_X, Sum.elim_inl]
    | inr i =>
      simp only [a, b, AlgHom.comp_apply, aeval_X, Sum.elim_inr, map_zero]
      exact RingHom.mem_ker.mp (hs ▸ Submodule.subset_span i.property)
  · intro y hy
    have hm : y ∈ Submodule.span (MvPolynomial (Fin n) R) (s : Set _) :=
      hs.symm ▸ (show y ∈ RingHom.ker p from hy)
    clear hy
    induction hm using Submodule.span_induction with
    | mem r hr =>
      exact ⟨X (Sum.inr ⟨r, hr⟩), by simp only [a, b, aeval_X, Sum.elim_inr, sub_zero]⟩
    | zero => exact ⟨0, by rw [map_zero, map_zero, sub_zero]⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, by rw [map_add, map_add]; abel⟩
    | smul r _ _ hx =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨z, ha, hb⟩ := hsame r
      exact ⟨z * x, by rw [map_mul, map_mul, ha, hb, smul_eq_mul, mul_sub]⟩

end Presentation
end Masullo.ADIII.LubinTateRelations
