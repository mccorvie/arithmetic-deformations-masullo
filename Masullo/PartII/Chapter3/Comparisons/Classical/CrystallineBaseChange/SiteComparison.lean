module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.PrismaticSite
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Affine
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineBridge
import TauCeti.RingTheory.Prismatic.Crystalline

/-! Complete Theorem II.3.8.2.1, p. 208, for a smooth affine X. The sections of the structure
sheaf on the flat prismatic site of the Frobenius twist of X_k over (S,(p)) are the ordinary
specialization of K_p(X) and the crystalline sections of X_k. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open Masullo.Foundations.PrismaticSite Prismatic PrismaticPoints
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Targets

variable {l : ℕ} [Fact l.Prime] {Q : BP.{u} l} {X Y : Scheme.{u}} {f : X ⟶ Y}

/-- Formal targets which are the same base change of f at every precision are isomorphic. -/
theorem target_iso_of_cartesian {T W : PadicFormalTarget Q} {g : ∀ n, baseLevel Q n ⟶ Y}
    (x : ∀ n, T.level n ⟶ X) (y : ∀ n, W.level n ⟶ X)
    (hx : ∀ n, IsPullback (x n) (T.proj n) f (g n))
    (hy : ∀ n, IsPullback (y n) (W.proj n) f (g n))
    (sx : ∀ n, T.step n ≫ x (n+1) = x n) (sy : ∀ n, W.step n ≫ y (n+1) = y n) :
    Nonempty (T ≅ W) :=
  ⟨⟨sameFibre f x y hx hy sx sy, sameFibre f y x hy hx sy sx,
    PadicFormalTarget.Hom.ext (funext fun n =>
      (IsPullback.isoIsPullback _ _ (hx n) (hy n)).hom_inv_id),
    PadicFormalTarget.Hom.ext (funext fun n =>
      (IsPullback.isoIsPullback _ _ (hy n) (hx n)).hom_inv_id)⟩⟩

/-- Isomorphic targets have isomorphic prismatic cohomology. -/
theorem sections_iso_of_target {T W : PadicFormalTarget Q} (h : Nonempty (T ≅ W)) :
    Nonempty (RGammaDelta Q T ≅ RGammaDelta Q W) :=
  h.map fun e => (deltaFunctor Q).mapIso e.symm.op

end Targets

section Tensor

variable {p : Nat.Primes} [Fact p.val.Prime] (Q : BP.{u} p.val)
variable {A₀ R : Type u} [CommRing A₀] [CommRing R] [Algebra A₀ R]
  (v : A₀ →+* Q.obj.carrier ⧸ Q.obj.prism.ideal)

/-- The base change of R along v, as an algebra over the residue ring. -/
@[expose] def tensorAlgebra : CommAlgCat.{u} (Q.obj.carrier ⧸ Q.obj.prism.ideal) :=
  letI := v.toAlgebra
  CommAlgCat.of _ ((Q.obj.carrier ⧸ Q.obj.prism.ideal) ⊗[A₀] R)

/-- The projection of the base change to Spec R. -/
@[expose] def tensorProjection :
    Spec (CommRingCat.of (tensorAlgebra Q (R := R) v)) ⟶ Spec (CommRingCat.of R) :=
  letI := v.toAlgebra
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
    R →+* (Q.obj.carrier ⧸ Q.obj.prism.ideal) ⊗[A₀] R))

theorem tensor_cartesian :
    IsPullback (tensorProjection Q (R := R) v) (structureMap Q (tensorAlgebra Q (R := R) v))
      (Spec.map (CommRingCat.ofHom (algebraMap A₀ R))) (Spec.map (CommRingCat.ofHom v)) := by
  let := v.toAlgebra
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct A₀ (Q.obj.carrier ⧸ Q.obj.prism.ideal) R)).flip

theorem tensor_target_cartesian (n : ℕ) :
    IsPullback (toSpec Q (tensorAlgebra Q (R := R) v) n ≫ tensorProjection Q v)
      ((target Q (tensorAlgebra Q (R := R) v)).proj n)
      (Spec.map (CommRingCat.ofHom (algebraMap A₀ R)))
      (baseMap Q n ≫ Spec.map (CommRingCat.ofHom v)) :=
  (IsPullback.of_hasPullback (structureMap Q (tensorAlgebra Q (R := R) v))
    (baseMap Q n)).paste_horiz (tensor_cartesian Q v)

theorem tensor_target_step (n : ℕ) :
    (target Q (tensorAlgebra Q (R := R) v)).step n ≫
      (toSpec Q (tensorAlgebra Q (R := R) v) (n + 1) ≫ tensorProjection Q v) =
      toSpec Q (tensorAlgebra Q (R := R) v) n ≫ tensorProjection Q v :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (toSpec_step Q _ n))

/-- The formal target of the fibre along v is that of the tensor product. -/
theorem ordinary_target :
    Nonempty (target Q (tensorAlgebra Q (R := R) v) ≅
      PadicFormalTarget.ofScheme Q (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A₀ R)))
        (Spec.map (CommRingCat.ofHom v)))) :=
  target_iso_of_cartesian (f := Spec.map (CommRingCat.ofHom (algebraMap A₀ R)))
    (fun n => toSpec Q _ n ≫ tensorProjection Q v)
    (fun n => pullback.fst _ (baseMap Q n) ≫ pullback.fst _ _)
    (tensor_target_cartesian Q v)
    (fun n => (IsPullback.of_hasPullback _ (baseMap Q n)).paste_horiz
      (IsPullback.of_hasPullback _ _))
    (tensor_target_step Q v)
    (fun _ => (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pullback.lift_fst _ _ _)))

/-- The base change of the fibre along v by a morphism a of prisms is the formal target
of the tensor product along the composite of v and the residue map of a. -/
theorem twisted_target {P : BP.{u} p.val} (a : P ⟶ Q)
    (w : A₀ →+* P.obj.carrier ⧸ P.obj.prism.ideal) (h : (residueMap a).comp w = v) :
    Nonempty (target Q (tensorAlgebra Q (R := R) v) ≅
      bc a (PadicFormalTarget.ofScheme P
        (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A₀ R)))
          (Spec.map (CommRingCat.ofHom w))))) := by
  subst h
  refine target_iso_of_cartesian (f := Spec.map (CommRingCat.ofHom (algebraMap A₀ R)))
    (fun n => toSpec Q _ n ≫ tensorProjection Q _)
    (toScheme _ a (Spec.map (CommRingCat.ofHom w)))
    (tensor_target_cartesian Q _) (fun n => ?_) (tensor_target_step Q _) (toScheme_step _ a _)
  have hs : Spec.map (CommRingCat.ofHom ((residueMap a).comp w)) =
      Spec.map (CommRingCat.ofHom (residueMap a)) ≫ Spec.map (CommRingCat.ofHom w) :=
    Spec.map_comp (CommRingCat.ofHom w) (CommRingCat.ofHom (residueMap a))
  exact hs ▸ toScheme_cartesian _ a (Spec.map (CommRingCat.ofHom w)) n

end Tensor

section Comparison

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]

local instance fact_prime_siteComparison : Fact p.val.Prime := ⟨p.property⟩

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "pIdeal" T => Ideal.span {(p.val : T)}
local notation "pComp" T => completionFunctor (pIdeal T) (Submodule.fg_span_singleton _)

private theorem delta_ext {T : Type u} [CommRing T] (hr : IsRegular (p.val : T))
    (δ δ' : DeltaRing p.val T)
    (h : ∀ x, @DeltaRing.frobenius p.val T _ _ δ x = @DeltaRing.frobenius p.val T _ _ δ' x) :
    δ = δ' := by
  apply DeltaRing.ext
  funext x
  apply hr.left
  have hx := h x
  rw [@DeltaRing.frobenius_apply p.val T _ _ δ, @DeltaRing.frobenius_apply p.val T _ _ δ'] at hx
  exact add_left_cancel hx

/-- Paper: Complete Theorem II.3.8.2.1 and Equation (II.3.8.2.4), p. 208, for X = Spec R
smooth over A₀. With S = B/IB and K_p the sections of the uncompleted site, the
ordinary specialization of K_p(X) to S is the derived prismatic cohomology of the Frobenius
twist of X_k on the flat prismatic site over (S,(p)), and this is the crystalline cohomology of
X_k over S. The complex C is a model in the universe of S of the prismatic cohomology of X_k,
and its derived p-completed φ_S-extension is a model of that of the twist. -/
theorem affine_site_comparison (N : Normalization G) (V : Chart G R) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap A₀ R))
    letI : Smooth g := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr V.smooth)
    let fibre := pullback.snd g (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))
    let K := (pComp B).obj ((scalarExtension (toCompletedBase G p)).obj (PrismaticOpen.RGamma g N))
    let L := (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory
    let Q := crystallineBP p N
    let hQ := crystallineBP_isCrystalline p N
    letI : DeltaRing p.val S := Q.obj.deltaRing
    ∃ a : Algebra (DividedPowers.IntegersAtPrime p.val) S, letI := a
    let crys : DerivedCategory (ModuleCat.{u+1} S) := crystallineSections p
      (crystallineBasePowers p N) fibre (Ideal.mem_span_singleton_self _)
    Nonempty (L.obj ((scalarExtension (Ideal.Quotient.mk IB)).obj K) ≅
      RGammaDelta Q (twistedOver Q.obj.prism hQ fibre)) ∧
    Nonempty (RGammaDelta Q (twistedOver Q.obj.prism hQ fibre) ≅ crys) ∧
    ∃ C : DerivedCategory (ModuleCat.{u} S),
      Nonempty (L.obj C ≅ RGammaDelta Q (PadicFormalTarget.ofScheme Q fibre)) ∧
      Nonempty (L.obj ((pComp S).obj ((scalarExtension (DeltaRing.frobenius p.val S)).obj C)) ≅
        RGammaDelta Q (twistedOver Q.obj.prism hQ fibre)) := by
  intro g fibre K L Q hQ
  let : Smooth g := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr V.smooth)
  let δ₀ : DeltaRing p.val S := Q.obj.deltaRing
  obtain ⟨a, γ, -, Fk, hFk, δ, hδ, E, E', ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := affine_site_specialization p N V
  obtain rfl : γ = crystallineBasePowers p N := crystallineBasePowers_unique p N γ
  have hφ := (crystallineBase_prism p N (crystallineBasePowers p N)).choose_spec.choose_spec.2.2.2.1
  obtain rfl : δ = δ₀ := delta_ext p
      (isLeftRegular_iff_isRegular.mp (crystallineBase_regular p N)) δ δ₀ fun x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (hδ b).trans (hφ b)
  let κ := ordinaryResidue p G
  have hw : (residueMap (crysEnd Q hQ)).comp κ = Fk.comp κ := RingHom.ext fun x =>
    (crysEnd_residue Q hQ (κ x)).trans (hFk (κ x)).symm
  obtain ⟨i⟩ := site_iso_cech Q rfl E
  obtain ⟨i'⟩ := site_iso_cech Q rfl E'
  obtain ⟨j⟩ := sections_iso_of_target (ordinary_target Q (R := R) κ)
  obtain ⟨j'⟩ := sections_iso_of_target (twisted_target Q (R := R) (Fk.comp κ) (crysEnd Q hQ) κ hw)
  exact ⟨a, ⟨e₁ ≪≫ i'.symm ≪≫ j'⟩, ⟨j'.symm ≪≫ i' ≪≫ e₃⟩, affineComplex E.rings,
    ⟨i.symm ≪≫ j⟩, ⟨e₂.symm ≪≫ e₁ ≪≫ i'.symm ≪≫ j'⟩⟩

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Both isomorphisms of the theorem, and
Equation (II.3.8.2.4), for the spectrum of an arbitrary smooth A₀-algebra. The middle term is
the derived prismatic cohomology of the flat site over (S,(p)). -/
theorem smooth_affine_comparison (N : Normalization G) [Algebra.Smooth (A ⧸ G.I) R] :
    let g := Spec.map (CommRingCat.ofHom (algebraMap A₀ R))
    letI : Smooth g := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr inferInstance)
    let fibre := pullback.snd g (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))
    let K := (pComp B).obj ((scalarExtension (toCompletedBase G p)).obj (PrismaticOpen.RGamma g N))
    let L := (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory
    let Q := crystallineBP p N
    let hQ := crystallineBP_isCrystalline p N
    ∃ a : Algebra (DividedPowers.IntegersAtPrime p.val) S, letI := a
    let crys : DerivedCategory (ModuleCat.{u+1} S) := crystallineSections p
      (crystallineBasePowers p N) fibre (Ideal.mem_span_singleton_self _)
    Nonempty (L.obj ((scalarExtension (Ideal.Quotient.mk IB)).obj K) ≅
      RGammaDelta Q (twistedOver Q.obj.prism hQ fibre)) ∧
    Nonempty (RGammaDelta Q (twistedOver Q.obj.prism hQ fibre) ≅ crys) ∧
    letI : DeltaRing p.val S := Q.obj.deltaRing
    ∃ C : DerivedCategory (ModuleCat.{u} S),
      Nonempty (L.obj C ≅ RGammaDelta Q (PadicFormalTarget.ofScheme Q fibre)) ∧
      Nonempty (L.obj ((pComp S).obj ((scalarExtension (DeltaRing.frobenius p.val S)).obj C)) ≅
        RGammaDelta Q (twistedOver Q.obj.prism hQ fibre)) := by
  obtain ⟨W, hW⟩ := (inferInstance : Algebra.FiniteType (A ⧸ G.I) R).out
  obtain ⟨V, _⟩ := chart_exists N (inferInstance : Algebra.Smooth (A ⧸ G.I) R) W hW
  exact affine_site_comparison p N V

end Comparison

end Masullo.ADIV.PrimeComparison
