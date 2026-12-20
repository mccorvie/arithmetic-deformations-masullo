module
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.MultiplicativeSheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import StacksFrontier.RingTheory.Etale.ResidueFieldColimit
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.Away.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantSheafVanishingTransport

/-! Complete, Proposition I.2.3.4.1 (proof), p. 67, equation (I.2.3.4.2).

Use the Kummer boundary of `-1`, which is the class of the double cover
adjoining its square root. Square roots of units are extracted on surjective
étale affine covers. The sheaf of square roots of unity is identified with
the constant `ZMod 2` sheaf by the two signs in local rings. The additive
inclusion of `ZMod 2` in the coefficient field splits.

The square-cover and local-root arguments specialize those in the local
StacksFrontier `KummerTheory` sources to degree two, using the morphism
universe of the affine étale site for the coefficients.
-/

noncomputable section
namespace Masullo.Complete.Globalisation.KummerTwo
open CategoryTheory CategoryTheory.Abelian Limits Opposite AlgebraicGeometry Polynomial
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt

section UnitsSheaf

private def multiplicativePresheaf (Y : Scheme.{0}) : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{0} :=
  (Scheme.Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ ⋙
    forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ commGroupAddCommGroupEquivalence.functor

private def multiplicativeSheaf (Y : Scheme.{0}) : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0} := by
  refine ⟨multiplicativePresheaf Y, Stacks.Sites.isSheaf_addCommGrpCat_of_isSheaf_forget _ _ ?_⟩
  have hrep : Presieve.IsSheaf Y.smallEtaleTopology
      ((Scheme.Etale.forget Y).op ⋙ globalUnits Y ⋙ forget GrpCat) :=
    have : (globalUnits Y ⋙ forget GrpCat).IsRepresentable :=
      (multiplicativeGroupBaseChangeRepresentsGlobalUnits Y).isRepresentable
    Scheme.isSheaf_smallEtale_comp_of_isRepresentable Y _
  exact (Presieve.isSheaf_iff_of_nat_equiv
    (P₂ := multiplicativePresheaf Y ⋙ CategoryTheory.forget AddCommGrpCat)
    (fun {_} => Additive.ofMul) (fun _ _ _ _ => rfl)).1 hrep

private def ofUnit {Y : Scheme.{0}} {U : Y.Etale} (x : (Γ(U.left, ⊤))ˣ) :
    ToType ((multiplicativeSheaf Y).obj.obj (op U)) := Additive.ofMul x

private theorem ofUnit_surjective {Y : Scheme.{0}} {U : Y.Etale} :
    Function.Surjective (ofUnit (Y := Y) (U := U)) := Additive.ofMul.surjective

private theorem ofUnit_injective {Y : Scheme.{0}} {U : Y.Etale} :
    Function.Injective (ofUnit (Y := Y) (U := U)) := Additive.ofMul.injective

private theorem ofUnit_one {Y : Scheme.{0}} {U : Y.Etale} :
    ofUnit (Y := Y) (U := U) 1 = 0 := rfl

private theorem map_ofUnit {Y : Scheme.{0}} {U V : Y.Etale} (f : V ⟶ U) (x : (Γ(U.left, ⊤))ˣ) :
    (multiplicativeSheaf Y).obj.map f.op (ofUnit x) = ofUnit (Units.map f.left.appTop.hom x) := rfl

private def powMap (Y : Scheme.{0}) (n : ℕ) : multiplicativeSheaf Y ⟶ multiplicativeSheaf Y := n • 𝟙 _

private theorem powMap_app_ofUnit (Y : Scheme.{0}) (n : ℕ) (U : Y.Etale) (x : (Γ(U.left, ⊤))ˣ) :
    (powMap Y n).hom.app (op U) (ofUnit x) = ofUnit (x ^ n) := rfl

private def rootsOfUnitySheaf (Y : Scheme.{0}) (n : ℕ) : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0} :=
  kernel (powMap Y n)

private def rootsOfUnityι (Y : Scheme.{0}) (n : ℕ) : rootsOfUnitySheaf Y n ⟶ multiplicativeSheaf Y :=
  kernel.ι _

private instance mono_rootsOfUnityι (Y : Scheme.{0}) (n : ℕ) : Mono (rootsOfUnityι Y n) := inferInstanceAs (Mono (kernel.ι _))

private theorem pow_eq_one_of_rootsOfUnitySheaf (Y : Scheme.{0}) (n : ℕ) (U : Y.Etale)
    (s : ToType ((rootsOfUnitySheaf Y n).obj.obj (op U))) (x : (Γ(U.left, ⊤))ˣ)
    (hx : (rootsOfUnityι Y n).hom.app (op U) s = ofUnit x) : x ^ n = 1 := by
  have hc : rootsOfUnityι Y n ≫ powMap Y n = 0 := kernel.condition _
  have h := congrArg (fun (φ : rootsOfUnitySheaf Y n ⟶ multiplicativeSheaf Y) =>
    φ.hom.app (op U) s) hc
  change (powMap Y n).hom.app (op U) ((rootsOfUnityι Y n).hom.app (op U) s) = 0 at h
  rw [hx, powMap_app_ofUnit] at h
  exact ofUnit_injective (h.trans ofUnit_one.symm)

end UnitsSheaf

section SquareRoot
variable {A : Type} [CommRing A]

private theorem square_root_etale (h2 : IsUnit (2 : A)) (v : Aˣ) :
    Algebra.Etale A (AdjoinRoot (Polynomial.X ^ 2 - C (v : A))) := by
  obtain ⟨a, b, hab⟩ := separable_X_pow_sub_C_unit v (n := 2) h2
  have h := congrArg (AdjoinRoot.mk (Polynomial.X ^ 2 - C (v : A))) hab
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at h
  exact Stacks.Etale.ResidueFieldColimit.etale_adjoinRoot
    (monic_X_pow_sub_C (v : A) (by decide : (2 : ℕ) ≠ 0))
    ⟨⟨_, AdjoinRoot.mk _ b, by rwa [mul_comm], h⟩, rfl⟩

private theorem square_root_eq (v : Aˣ) :
    AdjoinRoot.root (Polynomial.X ^ 2 - C (v : A)) ^ 2 =
      algebraMap A (AdjoinRoot (Polynomial.X ^ 2 - C (v : A))) (v : A) := by
  have h : AdjoinRoot.mk (Polynomial.X ^ 2 - C (v : A)) (Polynomial.X ^ 2 - C (v : A)) = 0 := AdjoinRoot.mk_self
  rwa [← AdjoinRoot.aeval_eq, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h

private theorem square_root_unit (v : Aˣ) : IsUnit (AdjoinRoot.root (Polynomial.X ^ 2 - C (v : A))) := by
  rw [← isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0), square_root_eq]
  exact v.isUnit.map (algebraMap A _)

private theorem square_root_surjective (v : Aˣ) : Function.Surjective
    (PrimeSpectrum.comap (algebraMap A (AdjoinRoot (Polynomial.X ^ 2 - C (v : A))))) := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact fun p ↦ isEmptyElim p
  · have hm := monic_X_pow_sub_C (v : A) (by decide : (2 : ℕ) ≠ 0)
    have := hm.free_adjoinRoot
    have : Nontrivial (AdjoinRoot (Polynomial.X ^ 2 - C (v : A))) :=
      (AdjoinRoot.nontrivial_iff_of_monic hm).mpr (by rw [degree_X_pow_sub_C (by decide : 0 < (2 : ℕ))]; decide)
    have : Module.FaithfullyFlat A (AdjoinRoot (Polynomial.X ^ 2 - C (v : A))) := inferInstance
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat

end SquareRoot

private theorem affine_square_cover (R : CommRingCat.{0}) (h2 : IsUnit (2 : R))
    (y : (Γ(Spec R, ⊤))ˣ) :
    ∃ (S : CommRingCat.{0}) (ϕ : R ⟶ S), Etale (Spec.map ϕ) ∧
      Function.Surjective (Spec.map ϕ).base ∧ ∃ w : (Γ(Spec S, ⊤))ˣ,
      w ^ 2 = Units.map (Spec.map ϕ).appTop.hom.toMonoidHom y := by
  obtain ⟨v, rfl⟩ : ∃ v : Rˣ, Units.map (Scheme.ΓSpecIso R).inv.hom.toMonoidHom v = y :=
    ⟨Units.map (Scheme.ΓSpecIso R).hom.hom.toMonoidHom y, by apply Units.ext; simp⟩
  let S := CommRingCat.of (AdjoinRoot (Polynomial.X ^ 2 - C (v : R)))
  let ϕ : R ⟶ S := CommRingCat.ofHom (algebraMap R S)
  let w := (square_root_unit v).unit
  have hw : w ^ 2 = Units.map ϕ.hom.toMonoidHom v :=
    Units.ext ((Units.val_pow_eq_pow_val _ _).trans (square_root_eq v))
  refine ⟨S, ϕ, ?_, square_root_surjective v, Units.map (Scheme.ΓSpecIso S).inv.hom.toMonoidHom w, ?_⟩
  · rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 (square_root_etale h2 v)
  · rw [← map_pow, hw]
    exact Units.ext (congrArg (fun (g : R ⟶ Γ(Spec S, ⊤)) ↦ g.hom (v : R))
      (Scheme.ΓSpecIso_inv_naturality ϕ))

private theorem square_cover_at_point (Y : Scheme.{0}) (h2 : IsUnit (2 : Γ(Y, ⊤)))
    (U : Y.Etale) (x : (Γ(U.left, ⊤))ˣ) (p : U.left) :
    ∃ (W : Scheme.{0}) (q : W ⟶ U.left) (_ : Etale q) (w : (Γ(W, ⊤))ˣ),
      p ∈ Set.range q.base ∧ w ^ 2 = Units.map q.appTop.hom.toMonoidHom x := by
  obtain ⟨R, g, hg, y₀, hy₀⟩ := Scheme.exists_Spec_apply_eq p
  have hnR : IsUnit (2 : R) := by
    simpa only [map_ofNat] using h2.map ((g ≫ U.hom).appTop ≫ (Scheme.ΓSpecIso R).hom).hom
  obtain ⟨S, ϕ, hϕ, hsurj, w, hw⟩ := affine_square_cover R hnR
    (Units.map g.appTop.hom.toMonoidHom x)
  refine ⟨Spec S, Spec.map ϕ ≫ g, inferInstance, w, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hsurj y₀
    refine ⟨z, ?_⟩
    have hcomp : (Spec.map ϕ ≫ g) z = g ((Spec.map ϕ) z) := rfl
    rw [hcomp, hz, hy₀]
  · exact hw.trans (Units.ext rfl)

private theorem square_powMap_epi (X₀ : Scheme.{0}) (h2 : IsUnit (2 : Γ(X₀, ⊤))) :
    Epi (powMap X₀ 2) := by
  have hl : Sheaf.IsLocallySurjective (powMap X₀ 2) := by
    refine ⟨fun {U} s ↦ ?_⟩
    obtain ⟨x, rfl⟩ := ofUnit_surjective s
    choose W q hq w hp hw using square_cover_at_point X₀ h2 U x
    have hetale (p : U.left) : Etale (q p ≫ U.hom) := inferInstance
    let Z : U.left → X₀.Etale := fun p ↦ Scheme.Etale.mk (q p ≫ U.hom)
    let f : (p : U.left) → Z p ⟶ U := fun p ↦ MorphismProperty.Over.homMk (q p) rfl
    have hleft (p : U.left) : (f p).left = q p := rfl
    have hcov : Sieve.ofArrows Z f ∈ X₀.smallEtaleTopology U := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      exact Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.2 ⟨p, hp p⟩
    refine X₀.smallEtaleTopology.superset_covering ?_ hcov
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro V - ⟨p⟩
    refine ⟨ofUnit (w p), ?_⟩
    rw [powMap_app_ofUnit X₀ 2 (Z p) (w p), map_ofUnit (f p) x, hleft p]
    exact congrArg _ (hw p)
  infer_instance

private theorem square_kummer_exact (Y : Scheme.{0}) (h2 : IsUnit (2 : Γ(Y, ⊤))) :
    (ShortComplex.kernelSequence (powMap Y 2)).ShortExact :=
  .mk' (ShortComplex.kernelSequence_exact _) inferInstance (square_powMap_epi Y h2)

section ConstantRoots

variable (X₀ : Scheme.{0})
local notation "J" => X₀.smallEtaleTopology
local notation "C₂" => (AddCommGrpCat.of (ZMod 2))
local notation "P₂" => (Functor.obj (Functor.const (X₀.Etale)ᵒᵖ) C₂)

private theorem root_or_negative {A : Type} [CommRing A] [IsLocalRing A]
    (h2 : IsUnit (2 : A)) (x : A) (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h : (x - 1) * (x + 1) = 0 := by linear_combination hx
  have hu : IsUnit ((1 - x) + (x + 1)) := by
    rw [show (1 - x) + (x + 1) = 2 by ring]
    exact h2
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h₁ | h₁
  · right
    have hz : (1 - x) * (x + 1) = 0 := by linear_combination -h
    have he := h₁.mul_right_eq_zero.mp hz
    linear_combination he
  · left
    exact sub_eq_zero.mp (h₁.mul_left_eq_zero.mp h)

private def rootHom (U : X₀.Etale) : ZMod 2 →+ ToType ((multiplicativeSheaf X₀).obj.obj (op U)) :=
  ZMod.lift 2 ⟨zmultiplesHom _ (ofUnit (-1)), by
    change (2 : ℤ) • ofUnit (Y := X₀) (U := U) (-1) = 0
    change 2 • Additive.ofMul (-1 : (Γ(U.left, ⊤))ˣ) = Additive.ofMul (1 : (Γ(U.left, ⊤))ˣ)
    exact congrArg (fun a : (Γ(U.left, ⊤))ˣ => Additive.ofMul a) neg_one_sq⟩

private theorem rootHom_intCast (U : X₀.Etale) (z : ℤ) :
    rootHom X₀ U z = z • ofUnit (-1) := ZMod.lift_coe _ _ z

private theorem rootHom_one (U : X₀.Etale) : rootHom X₀ U 1 = ofUnit (-1) := by
  simpa only [Int.cast_one, one_zsmul] using rootHom_intCast X₀ U 1

private theorem rootHom_natCast (U : X₀.Etale) (i : ℕ) :
    rootHom X₀ U i = ofUnit ((-1) ^ i) := by
  rw [← Int.cast_natCast, rootHom_intCast, natCast_zsmul]
  change i • Additive.ofMul (-1 : (Γ(U.left, ⊤))ˣ) = Additive.ofMul ((-1) ^ i)
  rw [← ofMul_pow]

private theorem zmod_two_cases (m : ZMod 2) : m = 0 ∨ m = 1 := by
  fin_cases m
  · exact Or.inl rfl
  · exact Or.inr rfl

private def rootPresheafHom : P₂ ⟶ (multiplicativeSheaf X₀).obj where
  app U := AddCommGrpCat.ofHom (rootHom X₀ U.unop)
  naturality U V g := by
    ext m
    change rootHom X₀ V.unop m =
      (multiplicativeSheaf X₀).obj.map g (rootHom X₀ U.unop m)
    rcases zmod_two_cases m with ha | ha
    · rw [ha, map_zero, map_zero, map_zero]
    · rw [ha, rootHom_one, rootHom_one]
      change ofUnit (-1) = (multiplicativeSheaf X₀).obj.map g.unop.op (ofUnit (-1))
      rw [map_ofUnit, Units.map_neg, map_one]

private def rootSheafHom : (constantSheaf J AddCommGrpCat.{0}).obj C₂ ⟶ multiplicativeSheaf X₀ :=
  ((sheafificationAdjunction J AddCommGrpCat.{0}).homEquiv _ _).symm (rootPresheafHom X₀)

private theorem rootSheafHom_unit :
    toSheafify J P₂ ≫ (rootSheafHom X₀).hom = rootPresheafHom X₀ :=
  toSheafify_sheafifyLift _ _ (multiplicativeSheaf X₀).property

private theorem rootPresheafHom_closed : rootPresheafHom X₀ ≫ (powMap X₀ 2).hom = 0 := by
  ext U m
  change (powMap X₀ 2).hom.app U (rootHom X₀ U.unop m) = 0
  rcases zmod_two_cases m with ha | ha
  · rw [ha, map_zero, map_zero]
  · rw [ha, rootHom_one, powMap_app_ofUnit, neg_one_sq, ofUnit_one]

private theorem rootSheafHom_closed : rootSheafHom X₀ ≫ powMap X₀ 2 = 0 := by
  ext : 1
  refine sheafify_hom_ext _ _ _ (multiplicativeSheaf X₀).property ?_
  change toSheafify J P₂ ≫ (rootSheafHom X₀).hom ≫ (powMap X₀ 2).hom = toSheafify J P₂ ≫ 0
  rw [← Category.assoc, rootSheafHom_unit, rootPresheafHom_closed, Limits.comp_zero]

private def rootsMap : (constantSheaf J AddCommGrpCat.{0}).obj C₂ ⟶ rootsOfUnitySheaf X₀ 2 :=
  kernel.lift _ (rootSheafHom X₀) (rootSheafHom_closed X₀)

private theorem rootsMap_comp : rootsMap X₀ ≫ rootsOfUnityι X₀ 2 = rootSheafHom X₀ :=
  kernel.lift_ι _ _ _

private theorem rootsMap_apply (U : (X₀.Etale)ᵒᵖ) (m : ZMod 2) :
    (rootsOfUnityι X₀ 2).hom.app U ((rootsMap X₀).hom.app U ((toSheafify J P₂).app U m)) =
      rootHom X₀ U.unop m := by
  have e1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (rootsMap_comp X₀)) U)
      ((toSheafify J P₂).app U m)
  have e2 := ConcreteCategory.congr_hom (NatTrans.congr_app (rootSheafHom_unit X₀) U) m
  exact e1.trans e2

private theorem two_unit_on (h2 : IsUnit (2 : Γ(X₀, ⊤))) (U : X₀.Etale) :
    IsUnit (2 : Γ(U.left, ⊤)) := by
  simpa only [map_ofNat] using h2.map U.hom.appTop.hom

private theorem rootHom_injective (h2 : IsUnit (2 : Γ(X₀, ⊤))) (U : X₀.Etale) [Nonempty U.left] :
    Function.Injective (rootHom X₀ U) := by
  obtain ⟨p⟩ := ‹Nonempty U.left›
  have : Nonempty (⊤ : U.left.Opens) := ⟨⟨p, trivial⟩⟩
  have : Nontrivial Γ(U.left, ⊤) := inferInstance
  have hne : rootHom X₀ U 1 ≠ rootHom X₀ U 0 := by
    rw [rootHom_one, map_zero, ← ofUnit_one]
    intro hc
    have hc' : (-1 : (Γ(U.left, ⊤))ˣ) = 1 := ofUnit_injective hc
    have hv : (-1 : Γ(U.left, ⊤)) = 1 := congrArg Units.val hc'
    exact (two_unit_on X₀ h2 U).ne_zero (by linear_combination -hv)
  intro a b h
  rcases zmod_two_cases a with ha | ha <;> rcases zmod_two_cases b with hb | hb <;>
    rw [ha, hb] at h ⊢
  · exact False.elim (hne h.symm)
  · exact False.elim (hne h)

private theorem empty_covers (U : X₀.Etale) (hU : IsEmpty U.left) (S : Sieve U) : S ∈ J U := by
  refine (J).superset_covering ?_
    ((Scheme.ofArrows_mem_smallEtaleTopology_iff (Z := fun i : PEmpty.{2} => U)
      (fun i => i.elim)).2 (Set.eq_univ_of_forall fun p => hU.elim p))
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨⟨⟩⟩

private theorem rootsMap_mono (h2 : IsUnit (2 : Γ(X₀, ⊤))) : Mono (rootsMap X₀) := by
  have hi : Presheaf.IsLocallyInjective J (rootPresheafHom X₀) := by
    constructor
    intro U a b h
    rcases isEmpty_or_nonempty U.unop.left with hU | hU
    · exact empty_covers X₀ U.unop hU _
    · have hab : a = b := rootHom_injective X₀ h2 U.unop h
      rw [hab, Presheaf.equalizerSieve_self_eq_top]
      exact (J).top_mem _
  have : Presheaf.IsLocallySurjective J (toSheafify J P₂) := ((J).W_toSheafify _).isLocallySurjective
  have hs : Sheaf.IsLocallyInjective (rootSheafHom X₀) :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac J
      (rootPresheafHom X₀) (rootSheafHom_unit X₀)
  have : Sheaf.IsLocallyInjective (rootsMap X₀) :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_fac J
      (congrArg InducedCategory.Hom.hom (rootsMap_comp X₀))
  exact Sheaf.mono_of_isLocallyInjective _

private theorem rootsι_injective (U : (X₀.Etale)ᵒᵖ) :
    Function.Injective ((rootsOfUnityι X₀ 2).hom.app U) := by
  have : Mono (rootsOfUnityι X₀ 2).hom :=
    (sheafToPresheaf J AddCommGrpCat.{0}).map_mono _
  exact (AddCommGrpCat.mono_iff_injective _).1 inferInstance

private theorem locally_a_sign (h2 : IsUnit (2 : Γ(X₀, ⊤))) (U : X₀.Etale)
    (x : Γ(U.left, ⊤)) (hx : x ^ 2 = 1) (p : U.left) :
    ∃ (i : ℕ) (W : U.left.Opens) (_ : p ∈ W) (iW : W ⟶ ⊤),
      U.left.presheaf.map iW.op ((-1) ^ i) = U.left.presheaf.map iW.op x := by
  let V := U.left
  let φ : Γ(V, ⊤) →+* V.presheaf.stalk p := (V.presheaf.germ ⊤ p trivial).hom
  have hφ : (φ x) ^ 2 = 1 := by rw [← map_pow, hx, map_one]
  have ht : IsUnit (2 : V.presheaf.stalk p) := by
    simpa only [map_ofNat] using (two_unit_on X₀ h2 U).map φ
  obtain ⟨i, hi⟩ : ∃ i : ℕ, φ ((-1) ^ i) = φ x := by
    rcases root_or_negative ht (φ x) hφ with h | h
    · exact ⟨0, by rw [pow_zero, map_one, h]⟩
    · exact ⟨1, by rw [pow_one, map_neg, map_one, h]⟩
  obtain ⟨W, hpW, iU, iV, he⟩ := V.presheaf.germ_eq (U := ⊤) (V := ⊤) p trivial trivial _ _ hi
  exact ⟨i, W, hpW, iU, by rwa [Subsingleton.elim iV iU] at he⟩

private theorem rootsMap_epimorphic (h2 : IsUnit (2 : Γ(X₀, ⊤))) : Epi (rootsMap X₀) := by
  have hloc : Presheaf.IsLocallySurjective J (toSheafify J P₂ ≫ (rootsMap X₀).hom) := by
    constructor
    intro U s
    obtain ⟨x, hx⟩ := ofUnit_surjective ((rootsOfUnityι X₀ 2).hom.app (op U) s)
    have hxn : x ^ 2 = 1 := pow_eq_one_of_rootsOfUnitySheaf X₀ 2 U s x hx.symm
    have hxn' : (x : Γ(U.left, ⊤)) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hxn, Units.val_one]
    choose i W hpW iW hW using locally_a_sign X₀ h2 U (x : Γ(U.left, ⊤)) hxn'
    let Z : U.left → X₀.Etale := fun p ↦ Scheme.Etale.mk ((W p).ι ≫ U.hom)
    let g : (p : U.left) → Z p ⟶ U := fun p ↦ MorphismProperty.Over.homMk (W p).ι rfl
    have hcov : Sieve.ofArrows Z g ∈ J U := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      refine Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.2 ⟨p, ?_⟩
      change p ∈ Set.range (W p).ι
      rw [Scheme.Opens.range_ι]
      exact hpW p
    refine (J).superset_covering ?_ hcov
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨p⟩
    refine ⟨(i p : ZMod 2), rootsι_injective X₀ (op (Z p)) ?_⟩
    change _ = (rootsOfUnityι X₀ 2).hom.app (op (Z p))
      ((rootsOfUnitySheaf X₀ 2).obj.map (g p).op s)
    refine (rootsMap_apply X₀ (op (Z p)) _).trans ?_
    rw [NatTrans.naturality_apply, ← hx, map_ofUnit, rootHom_natCast]
    congr 1
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Units.coe_map]
    change (-1 : Γ((W p).toScheme, ⊤)) ^ i p = (W p).ι.appTop.hom (x : Γ(U.left, ⊤))
    rw [← map_one (W p).ι.appTop.hom, ← map_neg, ← map_pow]
    rw [Scheme.Opens.ι_appTop]
    have h : (W p).ι ''ᵁ ⊤ ≤ W p := by rw [Scheme.Opens.ι_image_top]
    have hfac : (homOfLE (le_top : (W p).ι ''ᵁ ⊤ ≤ ⊤)).op = (iW p).op ≫ (homOfLE h).op := rfl
    rw [hfac, Functor.map_comp]
    change (U.left.presheaf.map (homOfLE h).op).hom ((U.left.presheaf.map (iW p).op).hom _) =
      (U.left.presheaf.map (homOfLE h).op).hom ((U.left.presheaf.map (iW p).op).hom _)
    rw [hW p]
  have : Sheaf.IsLocallySurjective (rootsMap X₀) :=
    Presheaf.isLocallySurjective_of_isLocallySurjective J (toSheafify J P₂) (rootsMap X₀).hom
  exact Sheaf.epi_of_isLocallySurjective _

private def rootsIso (h2 : IsUnit (2 : Γ(X₀, ⊤))) :
    (constantSheaf J AddCommGrpCat.{0}).obj C₂ ≅ rootsOfUnitySheaf X₀ 2 := by
  have := rootsMap_mono X₀ h2
  have := rootsMap_epimorphic X₀ h2
  have := isIso_of_mono_of_epi (rootsMap X₀)
  exact asIso (rootsMap X₀)

end ConstantRoots

section HalfLine

local notation "R₂" => Localization.Away (2 : ℤ)
local notation "X₀" => (Spec (CommRingCat.of R₂))
local notation "J" => Scheme.smallEtaleTopology X₀

private theorem two_unit : IsUnit (2 : R₂) := by
  simpa only [map_ofNat, Int.cast_ofNat] using
    (IsLocalization.Away.algebraMap_isUnit (2 : ℤ) : IsUnit (algebraMap ℤ R₂ 2))

private theorem no_square_root (x : R₂) : x ^ 2 ≠ -1 := by
  let i : R₂ →+* ℚ := IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom ℚ) (by norm_num)
  intro hx
  have h := congrArg i hx
  rw [map_pow, map_neg, map_one] at h
  nlinarith [sq_nonneg (i x)]

private theorem nonzero_boundary (S : ShortComplex (Sheaf J AddCommGrpCat.{0})) (hs : S.ShortExact)
    {U : (X₀).Etale} (hU : IsTerminal U) (s : S.X₃.obj.obj (op U))
    (h : ¬ ∃ t : S.X₂.obj.obj (op U), S.g.hom.app (op U) t = s) :
    ¬ Subsingleton (Sheaf.H.{0,0} S.X₁ 1) := by
  intro hz
  let x := (Sheaf.H.equiv₀ S.X₃ hU).symm s
  have hx : x.comp hs.extClass (show 0 + 1 = 1 from rfl) = 0 := hz.elim _ _
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hs x rfl hx
  apply h
  refine ⟨Sheaf.H.equiv₀ S.X₂ hU y, ?_⟩
  rw [Sheaf.H.equiv₀_naturality]
  exact congrArg (Sheaf.H.equiv₀ S.X₃ hU) hy |>.trans
    ((Sheaf.H.equiv₀ S.X₃ hU).apply_symm_apply s)

private theorem constant_two_nonzero :
    ¬ Subsingleton (Sheaf.H.{0,0} ((constantSheaf J AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ZMod 2))) 1) := by
  let h2 : IsUnit (2 : Γ(X₀, ⊤)) := by
    simpa only [map_ofNat] using two_unit.map (Scheme.ΓSpecIso (CommRingCat.of R₂)).inv.hom
  let S := ShortComplex.kernelSequence (powMap X₀ 2)
  have hs : S.ShortExact := square_kummer_exact X₀ h2
  let U := Scheme.Etale.mk (𝟙 X₀)
  let : MorphismProperty.ContainsIdentities (@Etale.{0}) := ⟨fun _ => inferInstance⟩
  have hU : IsTerminal U := MorphismProperty.Over.mkIdTerminal _ _
  have hno : ¬ ∃ t : S.X₂.obj.obj (op U), S.g.hom.app (op U) t = ofUnit (-1) := by
    rintro ⟨t, ht⟩
    obtain ⟨a, rfl⟩ := ofUnit_surjective t
    change (powMap X₀ 2).hom.app (op U) (ofUnit a) = ofUnit (-1) at ht
    rw [powMap_app_ofUnit] at ht
    have he := ofUnit_injective ht
    let e := Scheme.ΓSpecIso (CommRingCat.of R₂)
    let a' : (Γ(X₀, ⊤))ˣ := a
    have he' : a' ^ 2 = -1 := he
    have hh := congrArg (fun v : (Γ(X₀, ⊤))ˣ => e.hom.hom (v : Γ(X₀, ⊤))) he'
    exact no_square_root (e.hom.hom (a' : Γ(X₀, ⊤))) (by
      simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, map_pow, map_neg, map_one] using hh)
  have hn := nonzero_boundary S hs hU (ofUnit (-1)) hno
  let e := rootsIso X₀ h2
  let F := Sheaf.functorH.{0,0} J 1
  intro hz
  apply hn
  exact ⟨fun x y => (ConcreteCategory.bijective_of_isIso (F.map e.inv)).injective (hz.elim _ _)⟩

private theorem coefficient_split {k : Type} [Field k] [CharP k 2] :
    ∃ (i : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of k)
      (r : AddCommGrpCat.of k ⟶ AddCommGrpCat.of (ZMod 2)), i ≫ r = 𝟙 _ := by
  let g : ZMod 2 →+* k := ZMod.castHom dvd_rfl k
  letI := g.toAlgebra
  let m : ZMod 2 →ₗ[ZMod 2] k := Algebra.linearMap (ZMod 2) k
  obtain ⟨p, hp⟩ := m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr g.injective)
  refine ⟨AddCommGrpCat.ofHom m.toAddMonoidHom, AddCommGrpCat.ofHom p.toAddMonoidHom, ?_⟩
  exact congrArg (fun e : ZMod 2 →ₗ[ZMod 2] ZMod 2 => AddCommGrpCat.ofHom e.toAddMonoidHom) hp

/-- Paper: Complete Proposition I.2.3.4.1 (proof), p. 67. The quadratic class of
`-1` in the first étale cohomology with sixteen-element constant coefficients is nonzero. -/
public theorem constant_first_nonzero {k : Type} [Field k] (hk : Nat.card k = 16) :
    ¬ Subsingleton (Sheaf.H.{0,0} ((constantSheaf J AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of k)) 1) := by
  intro hz
  have : Finite k := (Nat.card_pos_iff.mp (hk ▸ (by decide : 0 < 16))).2
  let := Fintype.ofFinite k
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP k 2 := charP_of_card_eq_prime_pow (p := 2) (f := 4) (by
    rw [← Nat.card_eq_fintype_card, hk]
    decide)
  obtain ⟨i, r, hir⟩ := coefficient_split (k := k)
  let F := constantSheaf J AddCommGrpCat.{0} ⋙ Sheaf.functorH.{0,0} J 1
  have hsplit : F.map i ≫ F.map r = 𝟙 _ := by rw [← F.map_comp, hir, F.map_id]
  apply constant_two_nonzero
  refine ⟨fun x y => ?_⟩
  have hx := ConcreteCategory.congr_hom hsplit x
  have hy := ConcreteCategory.congr_hom hsplit y
  exact hx.symm.trans ((congrArg (F.map r) (hz.elim (F.map i x) (F.map i y))).trans hy)

end HalfLine

end Masullo.Complete.Globalisation.KummerTwo
