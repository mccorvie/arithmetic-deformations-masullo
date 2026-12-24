module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Fibre
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Normalize
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Adjunction.Additive
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, pp. 26–27. Complete, Proposition I.3.5.4.1,
p. 106, and Theorem I.3.5.5.1, pp. 107–108. Compute the special fibre
of the affine complex as a natural isomorphism of strict diagrams, with
the evaluation formula on normalized cochains. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "hA" => algebraMap S (A) h
local notation "emb" => ComplexShape.embeddingUpNat
local notation "red" => ModuleCat.extendScalars (constAug R)
local notation "adj" => ModuleCat.extendRestrictScalarsAdj (constAug R)

section

variable {B T : Type} [CommRing B] [CommRing T] (f : B →+* T)
  {M : ModuleCat.{0} B} {N : ModuleCat.{0} T}

private theorem unit_surjective (hf : Function.Surjective f) (M : ModuleCat.{0} B) :
    Function.Surjective ((ModuleCat.extendRestrictScalarsAdj f).unit.app M) := by
  let U := (ModuleCat.restrictScalars f).obj (ModuleCat.of T T)
  let u : U := (1 : T)
  intro y
  change U ⊗[B] M at y
  change ∃ x : M, u ⊗ₜ[B] x = y
  induction y using TensorProduct.inductionOn with
  | tmul t m =>
    obtain ⟨b, hb⟩ := hf t
    have hbu : b • u = t := (mul_one (f b)).trans hb
    exact ⟨b • m, (TensorProduct.smul_tmul b u m).symm.trans
      (congrArg (fun v : U => v ⊗ₜ[B] m) hbu)⟩
  | add x y hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    exact ⟨m+n, TensorProduct.tmul_add _ _ _⟩

private theorem quotient_iso (hf : Function.Surjective f) (t : B) (ht : f t = 0)
    (g : M ⟶ (ModuleCat.restrictScalars f).obj N)
    (hs : Function.Surjective g) (hk : ∀ x, g x = 0 → ∃ y : M, t • y = x) :
    ∃ e : (ModuleCat.extendScalars f).obj M ≅ N,
      ∀ x : M, e.hom ((ModuleCat.extendRestrictScalarsAdj f).unit.app M x) = g x := by
  let a := ModuleCat.extendRestrictScalarsAdj.{0,0,0} f
  let v := (a.homEquiv M N).symm g
  have hv (x : M) : v (a.unit.app M x) = g x :=
    ConcreteCategory.congr_hom ((a.homEquiv M N).apply_symm_apply g) x
  have hi : IsIso v := by
    apply (ConcreteCategory.isIso_iff_bijective v).mpr
    constructor
    · apply (injective_iff_map_eq_zero v.hom).mpr
      intro y hy
      obtain ⟨x, rfl⟩ := unit_surjective f hf M y
      obtain ⟨z, rfl⟩ := hk x ((hv x).symm.trans hy)
      exact ((a.unit.app M).hom.map_smul t z).trans (by
        rw [ModuleCat.restrictScalars.smul_def, ht, zero_smul])
    · intro y
      obtain ⟨x, hx⟩ := hs y
      exact ⟨a.unit.app M x, (hv x).trans hx⟩
  exact ⟨asIso v, hv⟩

end

section

private def specializeLinear (E : Sm) (a : SimplexCategory) :
    ((relativeModules F).obj E).obj a ⟶
      (ModuleCat.restrictScalars (constAug R)).obj (((specialModules F).obj E).obj a) :=
  (algebraModules (A)).map (((specialization F).app E).app a)

private theorem specializeLinear_apply (E : Sm) (a : SimplexCategory)
    (x : ((relativeModules F).obj E).obj a) :
    specializeLinear F E a x = specializeAt F E a x :=
  specialization_apply F E a x

private theorem exists_termIso (E : Sm) (a : SimplexCategory) :
    ∃ e : (red).obj (((relativeModules F).obj E).obj a) ≅ ((specialModules F).obj E).obj a,
      ∀ x : ((relativeModules F).obj E).obj a,
      e.hom ((adj).unit.app _ x) = specializeAt F E a x := by
  have ht : constAug R hA = 0 := RingHom.mem_ker.mp (by
    rw [ker_constAug]
    exact Ideal.mem_span_singleton_self _)
  have hs : Function.Surjective (specializeLinear F E a) := by
    intro y
    obtain ⟨x, hx⟩ := specializeAt_surjective F E a y
    exact ⟨x, (specializeLinear_apply F E a x).trans hx⟩
  obtain ⟨e, he⟩ := quotient_iso (constAug R) (fun r => ⟨constIncl R r, constAug_constIncl r⟩)
    hA ht (specializeLinear F E a) hs (fun x hx =>
      (specializeAt_eq_zero F E a x).mp ((specializeLinear_apply F E a x).symm.trans hx))
  exact ⟨e, fun x => (he x).trans (specializeLinear_apply F E a x)⟩

private def termIso (E : Sm) (a : SimplexCategory) :
    (red).obj (((relativeModules F).obj E).obj a) ≅ ((specialModules F).obj E).obj a :=
  (exists_termIso F E a).choose

private theorem termIso_unit (E : Sm) (a : SimplexCategory)
    (x : ((relativeModules F).obj E).obj a) :
    (termIso F E a).hom ((adj).unit.app _ x) = specializeAt F E a x :=
  (exists_termIso F E a).choose_spec x

private theorem termIso_naturality {E E' : Sm} {a b : SimplexCategory}
    (u : ((relativeModules F).obj E).obj a ⟶ ((relativeModules F).obj E').obj b)
    (v : ((specialModules F).obj E).obj a ⟶ ((specialModules F).obj E').obj b)
    (h : ∀ x, specializeAt F E' b (u x) = v (specializeAt F E a x)) :
    (red).map u ≫ (termIso F E' b).hom = (termIso F E a).hom ≫ v := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  exact (termIso_unit F E' b (u x)).trans ((h x).trans (congrArg v (termIso_unit F E a x).symm))

/-- Termwise scalar extension to R is the quotient of the initial nerve,
naturally in the simplex and the smooth algebra. -/
def specialModulesIso :
    relativeModules F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj (red) ≅
      specialModules F :=
  NatIso.ofComponents (fun E => NatIso.ofComponents (termIso F E)
    (fun g => termIso_naturality F (((relativeModules F).obj E).map g)
      (((specialModules F).obj E).map g) (fun x =>
        ConcreteCategory.congr_hom (residue.naturality ((nerve F E).map g)) x)))
    (fun f => NatTrans.ext (funext fun a =>
      termIso_naturality F (((relativeModules F).map f).app a) (((specialModules F).map f).app a)
        (fun x => ConcreteCategory.congr_hom (residue.naturality ((nerveMap F f).app a)) x)))

/-- On generators the isomorphism evaluates the expansion at h = 0. -/
theorem specialModulesIso_unit (E : Sm) (a : SimplexCategory)
    (x : ((relativeModules F).obj E).obj a) :
    ((specialModulesIso F).hom.app E).app a ((adj).unit.app _ x) = specializeAt F E a x :=
  termIso_unit F E a x

end

section

variable {T : Type} [CommRing T]

/-- Termwise extension of the strict complex is normalization of the
termwise extension of its coefficients, for any change of base. -/
def relativeChange (f : (A) →+* T) :
    relativeComplex F ⋙ (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℕ) ≅
      (relativeModules F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj
        (ModuleCat.extendScalars f)) ⋙ normalization T :=
  let G := ModuleCat.extendScalars.{0,0,0} f
  letI : G.Additive := (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive
  Functor.isoWhiskerRight (relativeNormalizationIso F).symm (G.mapHomologicalComplex (.up ℕ)) ≪≫
    Functor.isoWhiskerLeft (relativeModules F) (normalizationChange G)

/-- The normalized coefficient of 1 ⊗ x is 1 ⊗ the coefficient of x. -/
theorem relativeChange_unit (f : (A) →+* T) (E : Sm) (n : ℕ)
    (x : ((relativeComplex F).obj E).X n) :
    (((relativeChange F f).hom.app E).f n ((ModuleCat.extendRestrictScalarsAdj f).unit.app
        (((relativeComplex F).obj E).X n) x)).val =
      (ModuleCat.extendRestrictScalarsAdj f).unit.app (((relativeModules F).obj E).obj ⦋n⦌)
        (((restrictionIso F).hom.app E).f n x).val := by
  let G := ModuleCat.extendScalars.{0,0,0} f
  have : G.Additive := (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive
  let X := (relativeModules F).obj E
  let y : term X n := ((relativeNormalizationIso F).inv.app E).f n x
  let η := (ModuleCat.extendRestrictScalarsAdj.{0,0,0} f).unit
  exact (normalizationChange_val G X n (η.app ((normalized X).X n) y)).trans
    (congrArg (η.app (X.obj ⦋n⦌)) ((inclusion_val X n y).trans
      (relativeNormalizationIso_inv_val F E n x)))

end

/-- Paper: Complete (I.3.5.4.3) and (I.3.5.5.1), pp. 106–107.
The strict reduction identifies the entire diagram of cochain complexes
with the normalization of the termwise special fibre of the initial nerve. -/
def relativeReduction :
    relativeComplex F ⋙ (red).mapHomologicalComplex (.up ℕ) ≅
      specialModules F ⋙ normalization R :=
  relativeChange F (constAug R) ≪≫ Functor.isoWhiskerRight (specialModulesIso F) (normalization R)

/-- On a normalized cochain the reduction is exactly evaluation of its
expanded coefficient in the quotient of the initial nerve. -/
theorem relativeReduction_unit (E : Sm) (n : ℕ) (x : ((relativeComplex F).obj E).X n) :
    (((relativeReduction F).hom.app E).f n ((adj).unit.app (((relativeComplex F).obj E).X n) x)).val =
      specializeAt F E ⦋n⦌ (((restrictionIso F).hom.app E).f n x).val := by
  let y := ((relativeChange F (constAug R)).hom.app E).f n
    ((adj).unit.app (((relativeComplex F).obj E).X n) x)
  exact (normalization_map_val ((specialModulesIso F).hom.app E) n y).trans
    ((congrArg (((specialModulesIso F).hom.app E).app ⦋n⦌)
      (relativeChange_unit F (constAug R) E n x)).trans (specialModulesIso_unit F E ⦋n⦌ _))

/-- Applying the expansion unit first gives the ordinary quotient of
the original normalized coefficient. -/
theorem relativeReduction_expand (E : Sm) (n : ℕ) (x : term ((modules F).obj E) n) :
    (((relativeReduction F).hom.app E).f n ((adj).unit.app (((relativeComplex F).obj E).X n)
      (((restrictionIso F).inv.app E).f n (((strictUnit F).app E).f n x)))).val =
        Ideal.Quotient.mk (Ideal.span {algebraMap Habiro ((nerve F E).obj ⦋n⦌) H}) x.val := by
  let y := ((strictUnit F).app E).f n x
  have he := ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom ((restrictionIso F).app E).inv_hom_id n) y
  refine (relativeReduction_unit F E n _).trans ?_
  refine (congrArg (specializeAt F E ⦋n⦌) ((congrArg Subtype.val he).trans
    (normalization_map_val ((expandNerve F).app E) n x))).trans ?_
  exact specializeAt_expand F E ⦋n⦌ x.val

section
open HomologicalComplex CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

private def derivedChange {T : Type} [CommRing T] (f : (A) →+* T)
    (hc : ∀ E, IsIso ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app
      (((relativeComplex F).obj E).extend (emb)))) :
    relativeDerived F ⋙ (totalDerivedExtensionScalars.{0,0,0} f).functor ≅
      (relativeComplex F ⋙ (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℕ)) ⋙
        (emb).extendFunctor (ModuleCat.{0} T) ⋙ DerivedCategory.Q :=
  let G := ModuleCat.extendScalars.{0,0,0} f
  let X := relativeComplex F
  let α := Functor.whiskerLeft (X ⋙ (emb).extendFunctor _)
    (totalDerivedExtensionScalars.{0,0,0} f).comparison
  let : ∀ E, IsIso (α.app E) := hc
  let : IsIso α := NatIso.isIso_of_isIso_app α
  let i := asIso α
  let e : (emb).extendFunctor _ ⋙ G.mapHomologicalComplex (.up ℤ) ≅
      G.mapHomologicalComplex (.up ℕ) ⋙ (emb).extendFunctor _ :=
    NatIso.ofComponents (fun K => (mapHomologicalComplexExtendIso G K (emb)).symm)
      (fun g => mapHomologicalComplexExtendIso_inv_naturality G _ g (emb))
  i ≪≫ Functor.isoWhiskerLeft X (Functor.isoWhiskerRight e DerivedCategory.Q)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Derived reduction to R is
naturally computed by normalizing the special fibre of the initial
nerve, via the canonical comparison and strict reduction. -/
def relativeDerivedReduction :
    relativeDerived F ⋙ (totalDerivedExtensionScalars.{0,0,0} (constAug R)).functor ≅
      (specialModules F ⋙ normalization R) ⋙ (emb).extendFunctor _ ⋙ DerivedCategory.Q :=
  derivedChange F (constAug R) (relativeComplex_constAug_comparison F) ≪≫
    Functor.isoWhiskerRight (relativeReduction F) ((emb).extendFunctor _ ⋙ DerivedCategory.Q)

/-- Component formula for the comparison to the normalized special fibre. -/
theorem relativeDerivedReduction_hom (E : Sm) :
    (relativeDerivedReduction F).hom.app E =
      ((totalDerivedExtensionScalars (constAug R)).comparison.app
          (((relativeComplex F).obj E).extend emb) ≫
        DerivedCategory.Q.map (mapHomologicalComplexExtendIso
          (ModuleCat.extendScalars (constAug R)) ((relativeComplex F).obj E) emb).inv) ≫
        DerivedCategory.Q.map (extendMap ((relativeReduction F).hom.app E) emb) := by rfl

end

section

/-- The reduction map itself, as a map of R⟦h⟧-linear diagrams. -/
def reduceCochains : relativeComplex F ⟶ (specialModules F ⋙ normalization R) ⋙
    (ModuleCat.restrictScalars (constAug R)).mapHomologicalComplex (.up ℕ) :=
  Functor.whiskerLeft (relativeComplex F) ((adj).unit.mapHomologicalComplex (.up ℕ)) ≫
    Functor.whiskerRight (relativeReduction F).hom
      ((ModuleCat.restrictScalars (constAug R)).mapHomologicalComplex (.up ℕ))

theorem reduceCochains_val (E : Sm) (n : ℕ) (x : ((relativeComplex F).obj E).X n) :
    (show term ((specialModules F).obj E) n from ((reduceCochains F).app E).f n x).val =
      specializeAt F E ⦋n⦌ (((relativeNormalizationIso F).inv.app E).f n x).val := by
  rw [relativeNormalizationIso_inv_val]
  exact relativeReduction_unit F E n x

theorem reduceCochains_surjective (E : Sm) (n : ℕ) :
    Function.Surjective (((reduceCochains F).app E).f n) := by
  let e := HomologicalComplex.Hom.isoApp ((relativeReduction F).app E) n
  exact e.toLinearEquiv.surjective.comp (unit_surjective (constAug R)
    (fun r => ⟨constIncl R r, constAug_constIncl r⟩) (((relativeComplex F).obj E).X n))

private theorem normalized_division {B : Type} [CommRing B]
    (X : CosimplicialObject (ModuleCat.{0} B)) (t : B)
    (ht : ∀ a, IsSMulRegular (X.obj a) t) (n : ℕ) (x : term X n)
    (y : X.obj ⦋n⦌) (hy : t • y = x.val) : y ∈ term X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (mem_term X n y).mpr
    intro i
    apply ht ⦋n⦌
    exact ((X.σ i).hom.map_smul t y).symm.trans
      ((congrArg (X.σ i) hy).trans (((mem_term X n _).mp x.property i).trans (smul_zero t).symm))

/-- A normalized cochain specializes to zero precisely when one can
divide it by h inside the normalized complex. -/
theorem reduceCochains_eq_zero (E : Sm) (n : ℕ) (x : ((relativeComplex F).obj E).X n) :
    ((reduceCochains F).app E).f n x = 0 ↔ ∃ y : ((relativeComplex F).obj E).X n, hA • y = x := by
  let X := (relativeModules F).obj E
  let e : ((relativeComplex F).obj E).X n ≃ₗ[(A)] term X n :=
    (HomologicalComplex.Hom.isoApp ((relativeNormalizationIso F).symm.app E) n).toLinearEquiv
  let z : term X n := e x
  constructor
  · intro hx
    have hz : specializeAt F E ⦋n⦌ z.val = 0 :=
      (reduceCochains_val F E n x).symm.trans
        (congrArg (fun w : term ((specialModules F).obj E) n => w.val) hx)
    obtain ⟨y, hy⟩ := (specializeAt_eq_zero F E ⦋n⦌ z.val).mp hz
    let w : term X n := ⟨y, normalized_division X hA (relativeNerve_regular F E) n z y hy⟩
    refine ⟨e.symm w, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    exact Subtype.ext hy
  · rintro ⟨y, rfl⟩
    rw [map_smul]
    have ht : constAug R hA = 0 := RingHom.mem_ker.mp (by
      rw [ker_constAug]
      exact Ideal.mem_span_singleton_self _)
    exact (congrArg (fun b : R => b • (show term ((specialModules F).obj E) n from
      ((reduceCochains F).app E).f n y)) ht).trans (zero_smul R _)

/-- Multiplication by h followed by coefficient evaluation vanishes. -/
theorem h_reduceCochains : (hA • 𝟙 (relativeComplex F)) ≫ reduceCochains F = 0 := by
  apply NatTrans.ext
  funext E
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (reduceCochains_eq_zero F E n _).mpr ⟨x, rfl⟩

/-- The multiplication sequence is short exact as a diagram of complexes
on the full category of smooth algebras. -/
theorem relativeReduction_shortExact :
    (ShortComplex.mk (hA • 𝟙 (relativeComplex F)) (reduceCochains F)
      (h_reduceCochains F)).ShortExact := by
  apply ShortComplex.shortExact_of_app
  intro E
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact ModuleCat.shortComplex_shortExact _ (reduceCochains_eq_zero F E n)
    (relativeComplex_regular F E n) (reduceCochains_surjective F E n)

end

end Masullo.ADII.Scholze.RelativeTotal
