module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Fibre
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Imports

/-! Complete, Part II, §§II.3.1.1–II.3.1.3, pp. 173–176 and §II.3.2.1, pp. 176–177.

The Bockstein after inverting `p` (Lemma II.3.1.2.1), the Hodge–Tate comparison on the localized
divisor of order `p` (Theorem II.3.1.3.1) and the rational comparison at the divisor of order `n`
(Proposition II.3.2.1.1). -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate

open CategoryTheory Limits Masullo.ADIV
open Masullo.ADII.Hab (IsLEta derivedBaseChange)
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard

variable {A : Type} [CommRing A] {G : AllOrders.Prism A}

open FractionComparison

/-! ### Reduction modulo `t` commutes with the totalization -/

section

private theorem sw339_37_cochains_regular (B : CosimplicialObject (CommAlgCat.{0} A))
    (t : A) (h : ∀ a : ℕ, IsSMulRegular (B.obj (.mk a)) t) (i : ℤ) :
    IsSMulRegular (((cochains A).obj B).X i) t := by
  by_cases hi : ∃ a, (a : ℕ) = i
  · obtain ⟨a, rfl⟩ := hi
    exact IsSMulRegular.of_injective (cochainValue B a) (cochainValue_injective B a) (h a)
  · have : Subsingleton (((cochains A).obj B).X i) := ModuleCat.subsingleton_of_isZero
      (((cochainsNat A).obj B).isZero_extend_X ComplexShape.embeddingUpNat i
        (fun a ha => hi ⟨a, ha⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem sw339_37_regular_colimit_at {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ (SimplexCategory ⥤ CommAlgCat.{0} A)) (n : ℕ) (t : A)
    (hr : ∀ V, IsSMulRegular ((F.obj V).obj (.mk n)) t) :
    IsSMulRegular ((colimit F).obj (.mk n)) t := by
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} A)).obj (.mk n)
  let G := ev ⋙ forget (CommAlgCat.{0} A)
  have hc : IsColimit (G.mapCocone (colimit.cocone F)) :=
    isColimitOfPreserves (forget (CommAlgCat.{0} A))
      (isColimitOfPreserves ev (colimit.isColimit F))
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  obtain ⟨V, (a : (F.obj V).obj (.mk n)), ha⟩ := Types.jointly_surjective _ hc x
  have ha' : ((colimit.ι F V).app (.mk n)).hom a = x := ha
  rw [← ha', ← map_smul, ← map_zero ((colimit.ι F V).app (.mk n)).hom] at hx
  obtain ⟨W, u, hu⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' hc (i := V) (t • a) (0 : (F.obj V).obj (.mk n))).mp hx
  change ((F.map u).app (.mk n)).hom (t • a) = ((F.map u).app (.mk n)).hom 0 at hu
  rw [map_smul, map_zero] at hu
  rw [← ha', ← colimit.w F u]
  change ((colimit.ι F W).app (.mk n)).hom (((F.map u).app (.mk n)).hom a) = 0
  rw [(hr W).right_eq_zero_of_smul hu, map_zero]

end

section
private theorem sw339_37_comparison {T : Type} [CommRing T] (t : A) (ht : IsLeftRegular t)
    (f : A →+* T) (hf : ∃ g : (A ⧸ Ideal.span {t}) →+* T,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f)
    (X : CochainComplex (ModuleCat.{0} A) ℤ) (hX : ∀ i, IsSMulRegular (X.X i) t) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} f).comparison.app X) := by
  obtain ⟨g, hg, rfl⟩ := hf
  apply ADII.Hab.isIso_baseChange_comparison_comp_flat _ g hg
  exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ t rfl
    ((Commute.isRegular_iff (fun b => mul_comm t b)).mpr ht) X hX

end

section Reduction
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

/-- Paper: Complete §II.3.1.1, p. 173, by Lemma II.1.5.2.1. Multiplication by `t = d_n` is
injective on the cochains of a fixed generating set. -/
theorem fixed_regular (C : Pair G) (i : ℤ) :
    IsSMulRegular (((cochains A).obj ((fixedAlgebra N k).obj C)).X i) (N.d n.val) := by
  exact sw339_37_cochains_regular _ _ (fixed_level_regular n N k C) i

/-- Paper: Complete §II.3.1.1, p. 173, by Lemma II.1.5.2.1. Multiplication by `t = d_n` is
injective on the cochains of the colimit over the generating sets. -/
theorem colimit_regular (R : SmoothAlg G) (i : ℤ) :
    IsSMulRegular (((cochains A).obj ((colimitAlgebra N k).obj R)).X i) (N.d n.val) := by
  have := generatingSet_filtered R
  exact sw339_37_cochains_regular _ _ (fun a =>
    sw339_37_regular_colimit_at (stages N k R) a _ fun V =>
      fixed_level_regular n N k ⟨R, V⟩ a) i

/-- Paper: Complete Equation (II.3.1.1.2), p. 173. For a cosimplicial algebra whose cochains have
no `t`-torsion, the canonical map from `M ⊗ᴸ_A D` to the complex `M ⊗_A D` formed degree by degree
is an isomorphism. So `fibre` is `C_D`. -/
theorem fibre_comparison (B : CosimplicialObject (CommAlgCat.{0} A))
    (hB : ∀ i, IsSMulRegular (((cochains A).obj B).X i) (N.d n.val)) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (toCoeff n M)).comparison.app
      ((cochains A).obj B)) := by
  exact sw339_37_comparison _ (N.regular n.val n.property) _ (flat_factor n M N)
    ((cochains A).obj B) hB

/-- Paper: Complete Equations (II.3.1.1.2)–(II.3.1.1.3), p. 173. The modules `H^i(C_D)` are the
cohomology of the derived base change `M ⊗ᴸ_A D`. -/
theorem cohomology_derived (B : CosimplicialObject (CommAlgCat.{0} A))
    (hB : ∀ i, IsSMulRegular (((cochains A).obj B).X i) (N.d n.val)) (i : ℕ) :
    Nonempty ((cohomology n M i).obj B ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{0} (Coeff n M)) (i : ℤ)).obj
        (derivedBaseChange (toCoeff n M) (DerivedCategory.Q.obj ((cochains A).obj B)))) := by
  have := fibre_comparison n M N B hB
  exact ⟨((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} (Coeff n M)) (i : ℤ)).app
    ((fibre n M).obj B)).symm ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{0} (Coeff n M)) (i : ℤ)).mapIso
        (asIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (toCoeff n M)).comparison.app
          ((cochains A).obj B))).symm⟩

end Reduction

/-! ### Inverting the prime -/

section Invert
variable (p : Nat.Primes) (M : Submonoid (A ⧸ G.J (primeOrder p).val))

/-- Paper: Complete §II.3.1.2, p. 173. The denominators of `E = D[1/p]`. -/
@[expose] def withPrime : Submonoid (A ⧸ G.J (primeOrder p).val) :=
  M ⊔ Submonoid.powers (p.val : A ⧸ G.J (primeOrder p).val)

/-- Paper: Complete §II.3.1.2, p. 173. The localization map `D → E = D[1/p]`. -/
@[expose] def invertPrime : Coeff (primeOrder p) M →+* Coeff (primeOrder p) (withPrime p M) :=
  IsLocalization.lift (M := M) (S := Coeff (primeOrder p) M)
    (g := algebraMap (A ⧸ G.J (primeOrder p).val) (Coeff (primeOrder p) (withPrime p M)))
    fun s => IsLocalization.map_units _ (⟨s.val, le_sup_left (b := Submonoid.powers _) s.property⟩ :
      withPrime p M)

/-- Paper: Complete §II.3.1.2, p. 173. The map `D → E` is the identity on `A/J_p`. -/
theorem invertPrime_algebraMap (a : A ⧸ G.J (primeOrder p).val) :
    invertPrime p M (algebraMap _ (Coeff (primeOrder p) M) a) =
      algebraMap _ (Coeff (primeOrder p) (withPrime p M)) a :=
  IsLocalization.lift_eq _ a

/-- Paper: Complete §II.3.1.2, p. 173. `E` is the localization `D[1/p]`. -/
theorem invertPrime_away :
    letI := (invertPrime p M).toAlgebra
    IsLocalization.Away (p.val : Coeff (primeOrder p) M)
      (Coeff (primeOrder p) (withPrime p M)) := by
  let := (invertPrime p M).toAlgebra
  have : IsScalarTower (A ⧸ G.J (primeOrder p).val) (Coeff (primeOrder p) M)
      (Coeff (primeOrder p) (withPrime p M)) :=
    IsScalarTower.of_algebraMap_eq fun a => (invertPrime_algebraMap p M a).symm
  have h := IsLocalization.isLocalization_of_submonoid_le (Coeff (primeOrder p) M)
    (Coeff (primeOrder p) (withPrime p M)) M (withPrime p M) le_sup_left
  have hle : Submonoid.powers (p.val : Coeff (primeOrder p) M) ≤
      (withPrime p M).map (algebraMap (A ⧸ G.J (primeOrder p).val) (Coeff (primeOrder p) M)) := by
    rw [Submonoid.powers_le]
    exact ⟨_, le_sup_right (a := M) (Submonoid.mem_powers _), map_natCast _ _⟩
  refine (IsLocalization.iff_of_le_of_exists_dvd _ _ hle ?_).mpr h
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, z, ⟨e, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hx
  refine ⟨_, ⟨e, rfl⟩, ?_⟩
  have hu := IsLocalization.map_units (Coeff (primeOrder p) M) (⟨y, hy⟩ : M)
  rw [map_mul, map_pow, map_natCast]
  exact hu.mul_left_dvd.mpr dvd_rfl

/-- Paper: Complete §II.3.1.1, p. 173. The hypothesis that every `d_m` with `m ≥ 2` and `m ≠ p` is
a unit in `D[1/p]`. -/
@[expose] def UnitsAfterPrime (N : AllOrders.Normalized G) : Prop :=
  ∀ m : ℕ, 1 < m → m ≠ p.val → IsUnit (toCoeff (primeOrder p) (withPrime p M) (N.d m))

/-- Paper: Complete Equation (II.3.1.2.1), p. 173. The functor `− ⊗_D E`. -/
@[expose] def overInverted : ModuleCat.{0} (Coeff (primeOrder p) M) ⥤
    ModuleCat.{0} (Coeff (primeOrder p) (withPrime p M)) :=
  ModuleCat.extendScalars (invertPrime p M)

/-- The element `x ⊗ 1` of `X ⊗_D E`. -/
@[expose] def inverted (X : ModuleCat.{0} (Coeff (primeOrder p) M)) (x : X) :
    (overInverted p M).obj X :=
  (1 : Coeff (primeOrder p) (withPrime p M)) ⊗ₜ[Coeff (primeOrder p) M, invertPrime p M] x

end Invert

/-! ### From classes to décalage by flat localization -/

section

-- Adapt the quotient argument of RationalComparison.EtaFibre before flat localization.
open HomologicalComplex
open Masullo.ADII.Hab (decalage decalageCycles bocksteinRel)
variable {R : Type} [CommRing R] (t : R)
local notation "q" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton t))
local notation "extQ" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "U" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars q) (ComplexShape.up ℤ)
local notation "u" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q)

private def sw339_37_reduction (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    K ⟶ (U).obj ((extQ).obj K) where
  f i := (u).app (K.X i)
  comm' i j _ := ((u).naturality (K.d i j)).symm

private theorem sw339_37_quotient_iso (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) :
    ∃ e : cokernel (t • 𝟙 K) ≅ (U).obj ((extQ).obj K),
      cokernel.π (t • 𝟙 K) ≫ e.hom = sw339_37_reduction t K := by
  have w : (t • 𝟙 K) ≫ sw339_37_reduction t K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => ((quotient_exact t (K.X i)).1 _).mpr ⟨x, rfl⟩
  have h : (ShortComplex.mk _ _ w).ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro i
    obtain ⟨hex, hs⟩ := quotient_exact t (K.X i)
    exact ModuleCat.shortComplex_shortExact _ hex (hK i) hs
  let a := cokernelIsCokernel (t • 𝟙 K)
  exact ⟨a.coconePointUniqueUpToIso h.gIsCokernel,
    a.comp_coconePointUniqueUpToIso_hom h.gIsCokernel WalkingParallelPair.one⟩

private theorem sw339_37_reduction_iso_of_annihilated (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i (x : K.X i), t • x = 0) : IsIso (sw339_37_reduction t K) := by
  have hi (i : ℤ) : IsIso ((sw339_37_reduction t K).f i) := by
    obtain ⟨hex, hs⟩ := quotient_exact t (K.X i)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨(injective_iff_map_eq_zero ((u).app (K.X i)).hom).mpr ?_, hs⟩
    intro x hx
    obtain ⟨y, hy⟩ := (hex x).mp hx
    exact hy.symm.trans (hK i y)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem sw339_37_bockstein_annihilated (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) (x : (ADII.Hab.bockstein t K hK).X i) :
    t • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t K i) x
  apply (Submodule.Quotient.mk_eq_zero (bocksteinRel t K i)).mpr
  exact Submodule.mem_sup_left ⟨y.val, rfl⟩

/-- Restriction to the original ring detects quasi-isomorphisms. Under that
restriction the map on the quotient is the given projection conjugated by
the two unit comparisons. -/
private theorem sw339_37_reduce_projection {K W : CochainComplex (ModuleCat.{0} R) ℤ}
    (hK : ∀ i, IsSMulRegular (K.X i) t) (hW : ∀ i (x : W.X i), t • x = 0)
    (π : cokernel (t • 𝟙 K) ⟶ W) (hπ : QuasiIso π) :
    QuasiIso ((extQ).map (cokernel.π (t • 𝟙 K) ≫ π)) := by
  let f := cokernel.π (t • 𝟙 K) ≫ π
  obtain ⟨e, he⟩ := sw339_37_quotient_iso t K hK
  have hw := sw339_37_reduction_iso_of_annihilated t W hW
  have hnat : sw339_37_reduction t K ≫ (U).map ((extQ).map f) = f ≫ sw339_37_reduction t W := by
    ext i : 1
    exact ((u).naturality (f.f i)).symm
  have h : (U).map ((extQ).map f) = e.inv ≫ π ≫ sw339_37_reduction t W := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply (cancel_epi (cokernel.π (t • 𝟙 K))).mp
    rw [← Category.assoc, he, hnat, ← Category.assoc]
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars q)).mp
  rw [h]
  infer_instance

variable {T : Type} [CommRing T]

private theorem sw339_37_flat_quasiIso {B : Type} [CommRing B] (f : R →+* B) (g : B →+* T)
    (hg : g.Flat) {X Y : CochainComplex (ModuleCat.{0} R) ℤ} (v : X ⟶ Y)
    (hv : QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map v)) :
    QuasiIso (((ModuleCat.extendScalars (g.comp f)).mapHomologicalComplex (.up ℤ)).map v) := by
  have : PreservesFiniteLimits (ModuleCat.extendScalars g) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  have : (ModuleCat.extendScalars g).Additive :=
    Functor.additive_of_preserves_binary_products _
  let e := Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality v).symm)).mp
      (quasiIso_map_of_preservesHomology _ (ModuleCat.extendScalars g))

private theorem sw339_37_eta_baseChange (X : CochainComplex (ModuleCat.{0} R) ℤ)
    (hX : ∀ i, IsSMulRegular (X.X i) t)
    (f : R →+* T) (hf : ∃ g : (R ⧸ Ideal.span {t}) →+* T,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f)
    {K : DerivedCategory (ModuleCat.{0} R)} (hK : IsLEta t (DerivedCategory.Q.obj X) K) :
    Nonempty (derivedBaseChange f K ≅ DerivedCategory.Q.obj
      (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj
        (ADII.Hab.bockstein t X hX))) := by
  obtain ⟨e⟩ := IsLEta.nonempty_iso hK.1 hK
    (show IsLEta t _ (DerivedCategory.Q.obj (decalage t X hX)) from
      ⟨hK.1, X, hX, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩)
  have hη : ∀ i, IsSMulRegular ((decalage t X hX).X i) t :=
    fun i => IsSMulRegular.submodule (decalageCycles t X i) t (hX i)
  have hc := sw339_37_comparison t hK.1.isLeftRegular f hf (decalage t X hX) hη
  obtain ⟨π, hπ, -⟩ := ADII.Hab.bockstein_projection hK.1 X hX
  have hp := sw339_37_reduce_projection t hη (sw339_37_bockstein_annihilated t X hX) π hπ
  obtain ⟨g, hg, rfl⟩ := hf
  have hv := sw339_37_flat_quasiIso _ g hg _ hp
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hv
  exact ⟨(derivedExtensionScalarsGeneral.{0, 0, 0} (g.comp q)).functor.mapIso e ≪≫
    @asIso _ _ _ _ _ hc ≪≫ @asIso _ _ _ _ _ hi⟩

end

section

open Masullo.ADII.Hab (decalageCycles bocksteinRel decalageD smul_decalageDiv bockstein_d_mk)

private theorem sw339_37_extend_iso {D : Type} [CommRing D]
    (W : CochainComplex (ModuleCat.{0} D) ℤ) (Y : CochainComplex (ModuleCat.{0} D) ℕ)
    (hz : ∀ i : ℕ, IsZero (W.X (.negSucc i)))
    (e : ∀ i : ℕ, W.X i ≅ Y.X i)
    (he : ∀ i : ℕ, (e i).hom ≫ Y.d i (i+1) =
      W.d i (↑(i+1 : ℕ) : ℤ) ≫ (e (i+1)).hom) :
    Nonempty (W ≅ Y.extend ComplexShape.embeddingUpNat) := by
  let a (i : ℕ) := Y.extendXIso ComplexShape.embeddingUpNat (i := i) (i' := i) rfl
  let b : ∀ i : ℤ, W.X i ≅ (Y.extend ComplexShape.embeddingUpNat).X i
    | .ofNat i => e i ≪≫ (a i).symm
    | .negSucc i => (hz i).iso (Y.isZero_extend_X ComplexShape.embeddingUpNat _
        (fun j hj => by rw [ComplexShape.embeddingUpNat_f] at hj; omega))
  refine ⟨HomologicalComplex.Hom.isoOfComponents b ?_⟩
  rintro i j (rfl : i + 1 = j)
  cases i with
  | negSucc i => exact (hz i).eq_of_src _ _
  | ofNat i =>
    change ((e i).hom ≫ (a i).inv) ≫ (Y.extend ComplexShape.embeddingUpNat).d i
      (↑(i+1 : ℕ) : ℤ) = W.d i (↑(i+1 : ℕ) : ℤ) ≫ (e (i+1)).hom ≫ (a (i+1)).inv
    rw [Y.extend_d_eq ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f i)
      (ComplexShape.embeddingUpNat_f (i+1)), Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, he, Category.assoc]

private theorem sw339_37_d_tmul {D : Type} [CommRing D] (t : A)
    (X : CochainComplex (ModuleCat.{0} A) ℤ) (hX : ∀ i, IsSMulRegular (X.X i) t)
    (f : A →+* D) (i : ℤ) (x : decalageCycles t X i) :
    (ModuleCat.extendScalars f).map ((ADII.Hab.bockstein t X hX).d i (i+1))
        ((1 : D) ⊗ₜ[A,f] (Submodule.Quotient.mk x)) =
      (1 : D) ⊗ₜ[A,f] (Submodule.Quotient.mk (decalageD t X hX i x)) := by
  let unit := (ModuleCat.extendRestrictScalarsAdj f).unit.app
    ((ADII.Hab.bockstein t X hX).X (i+1))
  exact congrArg unit (bockstein_d_mk t X hX i x)

private theorem sw339_37_bockstein_iso {D : Type} [CommRing D] (t : A)
    (X : CochainComplex (ModuleCat.{0} A) ℤ) (hX : ∀ i, IsSMulRegular (X.X i) t)
    (hneg : ∀ i : ℕ, IsZero (X.X (.negSucc i))) (f : A →+* D)
    (Y : CochainComplex (ModuleCat.{0} D) ℕ)
    (e : ∀ i : ℕ, (ModuleCat.extendScalars f).obj ((ADII.Hab.bockstein t X hX).X i) ≅ Y.X i)
    (he : ∀ (i : ℕ) (x : decalageCycles t X i),
      ∃ z : decalageCycles t X (↑(i+1 : ℕ) : ℤ),
        t • z.val = X.d i (↑(i+1 : ℕ) : ℤ) x.val ∧
        Y.d i (i+1) ((e i).hom ((1 : D) ⊗ₜ[A,f] (Submodule.Quotient.mk x))) =
          (e (i+1)).hom ((1 : D) ⊗ₜ[A,f] (Submodule.Quotient.mk z))) :
    Nonempty (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj
      (ADII.Hab.bockstein t X hX) ≅ Y.extend ComplexShape.embeddingUpNat) := by
  refine sw339_37_extend_iso _ _ ?_ e ?_
  · intro i
    have := ModuleCat.subsingleton_of_isZero (hneg i)
    apply (ModuleCat.extendScalars f).map_isZero
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (inferInstanceAs (Subsingleton (decalageCycles t X (.negSucc i) ⧸
        bocksteinRel t X (.negSucc i))))
  · intro i
    apply ModuleCat.ExtendScalars.hom_ext
    intro v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t X i) v
    obtain ⟨z, hz, hez⟩ := he i x
    have hz' : z = decalageD t X hX i x :=
      Subtype.ext (hX (i+1) (hz.trans (smul_decalageDiv t X hX i x).symm))
    subst z
    refine hez.trans (congrArg (e (i+1)).hom ?_)
    exact (sw339_37_d_tmul t X hX f i x).symm

end

section

open Masullo.ADII.Hab (decalageCycles)

variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (N : AllOrders.Normalized G)
  (B : CosimplicialObject (CommAlgCat.{0} A))

-- Use the oriented comparison backwards to read the form attached to each lifted class.
private theorem sw339_37_class_iso
    (hB : ∀ i, IsSMulRegular (((cochains A).obj B).X i) (N.d n.val))
    (R : SmoothAlg G) (i : ℕ)
    (φ : (twistedForms n M i).obj R ≅ (cohomology n M i).obj B) :
    ∃ e : (ModuleCat.extendScalars (toCoeff n M)).obj
        ((ADII.Hab.bockstein (N.d n.val) ((cochains A).obj B) hB).X i) ≅
        ((forms n M).obj R).X i,
      ∀ (x : decalageCycles (N.d n.val) ((cochains A).obj B) i) (ω : ((forms n M).obj R).X i),
        φ.hom (orient n M N i R ω) = cocycleClass n M N B i x ↔
          ω = e.hom ((1 : Coeff n M) ⊗ₜ[A,toCoeff n M] (Submodule.Quotient.mk x)) := by
  obtain ⟨ρ, hρ⟩ := ADII.Hab.bockstein_flat_specialization _ _ hB (toCoeff n M)
    (flat_factor n M N) i
  let γ : ((forms n M).obj R).X i ≅ (cohomology n M i).obj B :=
    (LinearEquiv.ofBijective _ (orient_bijective n M N i R)).toModuleIso ≪≫ φ
  refine ⟨ρ ≪≫ γ.symm, fun x ω => ?_⟩
  obtain ⟨z, hz, hπ⟩ := hρ x
  have he : z = cocycle n M N B i x := by
    apply (ModuleCat.mono_iff_injective (((fibre n M).obj B).iCycles i)).mp inferInstance
    exact hz.trans (iCycles_cocycle n M N B i x).symm
  subst z
  exact (congrArg (fun c => γ.hom ω = c) hπ.symm).to_iff.trans
    (γ.toLinearEquiv.toEquiv.eq_symm_apply.symm)

private theorem sw339_37_decalage
    (hB : ∀ i, IsSMulRegular (((cochains A).obj B).X i) (N.d n.val))
    (k : AllOrders.Choice) (R : SmoothAlg G) (V : GeneratingSet R)
    (ι : (fixedAlgebra N k).obj ⟨R, V⟩ ⟶ B)
    (φ : ∀ i, (twistedForms n M i).obj R ≅ (cohomology n M i).obj B)
    (hφ : RespectsClasses n M N k R V ι fun i ω c => (φ i).hom (orient n M N i R ω) = c)
    {K : DerivedCategory (ModuleCat.{0} A)}
    (hK : IsLEta (N.d n.val) (DerivedCategory.Q.obj ((cochains A).obj B)) K) :
    Nonempty (derivedBaseChange (toCoeff n M) K ≅ DerivedCategory.Q.obj
      (((forms n M).obj R).extend ComplexShape.embeddingUpNat)) := by
  obtain ⟨a⟩ := sw339_37_eta_baseChange _ _ hB _ (flat_factor n M N) hK
  choose e he using fun i => sw339_37_class_iso n M N B hB R i (φ i)
  have hz (i : ℕ) : IsZero (((cochains A).obj B).X (.negSucc i)) :=
    ((cochainsNat A).obj B).isZero_extend_X ComplexShape.embeddingUpNat _
      (fun j hj => by rw [ComplexShape.embeddingUpNat_f] at hj; omega)
  obtain ⟨b⟩ := sw339_37_bockstein_iso _ _ hB hz (toCoeff n M) ((forms n M).obj R) e
    (fun i x => by
      obtain ⟨z, hz, h⟩ := hφ.differential i x _ ((he i x _).mpr rfl)
      exact ⟨z, hz, (he (i+1) z _).mp h⟩)
  exact ⟨a ≪≫ DerivedCategory.Q.mapIso b⟩

end

/-! ### Passing the comparison on classes through the filtered colimit -/

section

variable {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ CosimplicialObject (CommAlgCat.{0} A))

private def sw339_37_level_colimit (i : ℕ) :
    IsColimit (((evaluation _ _).obj (SimplexCategory.mk i) ⋙ forget (CommAlgCat.{0} A)).mapCocone
      (colimit.cocone F)) :=
  isColimitOfPreserves (forget (CommAlgCat.{0} A))
    (isColimitOfPreserves
      ((evaluation SimplexCategory (CommAlgCat.{0} A)).obj (SimplexCategory.mk i))
      (colimit.isColimit F))

-- Lift the underlying element first, then kill its finitely many codegeneracies together.
private theorem sw339_37_lift_cochain (i : ℕ) (x : ((cochains A).obj (colimit F)).X i) :
    ∃ j y, ((cochains A).map (colimit.ι F j)).f i y = x := by
  obtain ⟨j, (y : (F.obj j).obj (.mk i)), hy⟩ :=
    Types.jointly_surjective _ (sw339_37_level_colimit F i) (cochainValue (colimit F) i x)
  have hy' : ((colimit.ι F j).app (.mk i)).hom y = cochainValue (colimit F) i x := hy
  suffices ∃ k, ∃ u : j ⟶ k, ∃ z, cochainValue (F.obj k) i z = ((F.map u).app (.mk i)).hom y by
    obtain ⟨k, u, z, hz⟩ := this
    refine ⟨k, z, cochainValue_injective _ i ?_⟩
    rw [cochainValue_map, hz, ← hy']
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w F u) _) y
  cases i with
  | zero =>
    exact ⟨j, 𝟙 _, exists_cochainValue _ _ _
      (mem_norm_zero ((underlyingModule A).obj (F.obj j)) _)⟩
  | succ i =>
    have hx : cochainValue (colimit F) (i+1) x ∈
        ADIII.cosimplicialNormSubmodule ((underlyingModule A).obj (colimit F)) (i+1) :=
      ((((cochainsNat A).obj (colimit F)).extendXIso ComplexShape.embeddingUpNat
        (i := i+1) (i' := (↑(i+1 : ℕ) : ℤ)) rfl).hom x).property
    have hx' := (mem_norm_succ ((underlyingModule A).obj (colimit F)) i _).mp hx
    have lift (a : Fin (i+1)) : ∃ k, ∃ u : j ⟶ k,
        ((F.map u).app (.mk i)).hom (((F.obj j).map (SimplexCategory.σ a)).hom y) = 0 := by
      have ha : ((colimit F).map (SimplexCategory.σ a)).hom
          (cochainValue (colimit F) (i+1) x) = 0 := hx' a
      rw [← hy'] at ha
      have hb := ConcreteCategory.congr_hom ((colimit.ι F j).naturality (SimplexCategory.σ a)) y
      obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff'
        (sw339_37_level_colimit F i) (i := j) (((F.obj j).map (SimplexCategory.σ a)).hom y)
        (0 : (F.obj j).obj (.mk i))).mp
          (hb.trans (ha.trans (map_zero ((colimit.ι F j).app (.mk i)).hom).symm))
      exact ⟨k, u, hu.trans (map_zero ((F.map u).app (.mk i)).hom)⟩
    choose k u hu using lift
    obtain ⟨l, v, w, hw⟩ := IsFiltered.wideSpan u
    refine ⟨l, v, exists_cochainValue _ _ _ ?_⟩
    refine (mem_norm_succ ((underlyingModule A).obj (F.obj l)) i _).mpr ?_
    intro a
    refine (ConcreteCategory.congr_hom ((F.map v).naturality (SimplexCategory.σ a)) y).symm.trans ?_
    rw [← hw a, F.map_comp]
    exact (congrArg ((F.map (w a)).app (.mk i)).hom (hu a)).trans
      (map_zero ((F.map (w a)).app (.mk i)).hom)

private def sw339_37_cochain_colimit :
    IsColimit ((cochains A).mapCocone (colimit.cocone F)) := by
  apply HomologicalComplex.isColimitOfEval
  intro i
  apply isColimitOfReflects (forget (ModuleCat.{0} A))
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    cases i with
    | ofNat i =>
      obtain ⟨j, y, hy⟩ := sw339_37_lift_cochain F i x
      exact ⟨j, y, hy.symm⟩
    | negSucc i =>
      obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
      have : Subsingleton (((cochains A).obj (colimit F)).X (.negSucc i)) :=
        ModuleCat.subsingleton_of_isZero (((cochainsNat A).obj (colimit F)).isZero_extend_X
          ComplexShape.embeddingUpNat _ (fun n h => by
            rw [ComplexShape.embeddingUpNat_f] at h
            omega))
      exact ⟨j, (0 : ((cochains A).obj (F.obj j)).X (.negSucc i)), this.elim _ _⟩
  · intro j x y h
    cases i with
    | negSucc i =>
      have : Subsingleton (((cochains A).obj (F.obj j)).X (.negSucc i)) :=
        ModuleCat.subsingleton_of_isZero (((cochainsNat A).obj (F.obj j)).isZero_extend_X
          ComplexShape.embeddingUpNat _ (fun n h => by
            rw [ComplexShape.embeddingUpNat_f] at h
            omega))
      exact ⟨j, 𝟙 _, this.elim _ _⟩
    | ofNat i =>
      have he := congrArg (cochainValue (colimit F) i) h
      have he' : ((colimit.ι F j).app (.mk i)).hom (cochainValue (F.obj j) i x) =
          ((colimit.ι F j).app (.mk i)).hom (cochainValue (F.obj j) i y) :=
        (cochainValue_map (colimit.ι F j) i x).symm.trans
          (he.trans (cochainValue_map (colimit.ι F j) i y))
      obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff'
        (sw339_37_level_colimit F i) (i := j) _ _).mp he'
      exact ⟨k, u, cochainValue_injective _ i ((cochainValue_map (F.map u) i x).trans
        (hu.trans (cochainValue_map (F.map u) i y).symm))⟩

end

section

open Masullo.ADII.Hab (decalageCycles map_mem_decalageCycles mem_decalageCycles_iff)

variable {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ CosimplicialObject (CommAlgCat.{0} A))

private def sw339_37_homology_colimit (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    (i : ℕ) : IsColimit ((cohomology n M i).mapCocone (colimit.cocone F)) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} (Coeff n M)) (.up ℤ) (i : ℤ)
  have : PreservesColimitsOfShape J H :=
    Stacks.HomologyColimit.preservesColimitsOfShape_homologyFunctor _ _
  exact isColimitOfPreserves H (isColimitOfPreserves
    ((ModuleCat.extendScalars (toCoeff n M)).mapHomologicalComplex (.up ℤ))
    (sw339_37_cochain_colimit F))

-- Lift x and a witness for dx = t z, then pass to a stage where the equality holds.
private theorem sw339_37_lift_cycle (t : A) (i : ℤ)
    (x : decalageCycles t ((cochains A).obj (colimit F)) i) :
    ∃ j y, pushCycle (colimit.ι F j) y = x := by
  let X := F ⋙ cochains A
  let c := (cochains A).mapCocone (colimit.cocone F)
  let hc (a : ℤ) := isColimitOfPreserves (forget (ModuleCat.{0} A))
    (isColimitOfPreserves (HomologicalComplex.eval _ _ a) (sw339_37_cochain_colimit F))
  obtain ⟨z, hz⟩ := (mem_decalageCycles_iff _ _ _ _).mp x.property
  obtain ⟨j, (y : (X.obj j).X i), hy⟩ := Types.jointly_surjective _ (hc i) x.val
  obtain ⟨k, (v : (X.obj k).X (i+1)), hv⟩ := Types.jointly_surjective _ (hc (i+1)) z
  let l := IsFiltered.max j k
  let a := IsFiltered.leftToMax j k
  let b := IsFiltered.rightToMax j k
  let y' := (X.map a).f i y
  let v' := (X.map b).f (i+1) v
  have h1 : (c.ι.app l).f i y' = x.val :=
    (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (c.w a) i) y).trans hy
  have h2 : (c.ι.app l).f (i+1) v' = z :=
    (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (c.w b) (i+1)) v).trans hv
  have he : (c.ι.app l).f (i+1) (t • v') =
      (c.ι.app l).f (i+1) ((X.obj l).d i (i+1) y') := by
    rw [map_smul, h2, hz, ← h1]
    exact ConcreteCategory.congr_hom ((c.ι.app l).comm i (i+1)) y'
  obtain ⟨m, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hc (i+1))
    (i := l) (t • v') ((X.obj l).d i (i+1) y')).mp he
  refine ⟨m, ⟨(X.map u).f i y', (mem_decalageCycles_iff _ _ _ _).mpr
    ⟨(X.map u).f (i+1) v', ?_⟩⟩, Subtype.ext ?_⟩
  · exact (map_smul ((X.map u).f (i+1)).hom t v').symm.trans
      (hu.trans (ConcreteCategory.congr_hom ((X.map u).comm i (i+1)) y').symm)
  · exact (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (c.w u) i) y').trans h1

private theorem sw339_37_lift_pair (t : A) (i j : ℤ)
    (x : decalageCycles t ((cochains A).obj (colimit F)) i)
    (y : decalageCycles t ((cochains A).obj (colimit F)) j) :
    ∃ l a b, pushCycle (colimit.ι F l) a = x ∧ pushCycle (colimit.ι F l) b = y := by
  obtain ⟨m, a, rfl⟩ := sw339_37_lift_cycle F t i x
  obtain ⟨n, b, rfl⟩ := sw339_37_lift_cycle F t j y
  let c := (cochains A).mapCocone (colimit.cocone F)
  refine ⟨IsFiltered.max m n, pushCycle (F.map (IsFiltered.leftToMax m n)) a,
    pushCycle (F.map (IsFiltered.rightToMax m n)) b, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (c.w (IsFiltered.leftToMax m n)) i) a.val
  · exact ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (c.w (IsFiltered.rightToMax m n)) j) b.val

end

section

variable (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  {D : Type} [CommRing D] (X : SmoothAlg G ⥤ ModuleCat.{0} D)
  (H : CosimplicialObject (CommAlgCat.{0} A) ⥤ ModuleCat.{0} D)

-- Over a fixed algebra every transition corresponds to the identity on X.
private theorem sw339_37_descend_iso
    (hc : ∀ R : SmoothAlg G, IsColimit (H.mapCocone (colimit.cocone (stages N k R))))
    (e : Pair.forget G ⋙ X ≅ fixedAlgebra N k ⋙ H) :
    ∃ d : X ≅ colimitAlgebra N k ⋙ H, ∀ R V, IsIso (H.map (toColimit N k R V)) ∧
      d.hom.app R =
      e.hom.app ⟨R, V⟩ ≫ H.map (toColimit N k R V) := by
  have h (R : SmoothAlg G) (V W : GeneratingSet R) (u : V ⟶ W) :
      e.hom.app ⟨R, V⟩ ≫ H.map ((stages N k R).map u) = e.hom.app ⟨R, W⟩ := by
    exact (e.hom.naturality ((Pair.inclusion R).map u)).symm.trans
      ((congrArg (· ≫ e.hom.app ⟨R, W⟩) (X.map_id R)).trans (Category.id_comp _))
  have ht (R : SmoothAlg G) (V : GeneratingSet R) : IsIso (H.map (toColimit N k R V)) := by
    have := generatingSet_filtered R
    have he : (stages N k R ⋙ H).IsEventuallyConstantFrom V := by
      intro W u
      let a := e.app ⟨R, V⟩
      let b := e.app ⟨R, W⟩
      have eq : a.hom ≫ H.map ((stages N k R).map u) = b.hom := h R V W u
      exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ a.isIso_hom b.isIso_hom eq
    exact he.isIso_ι_of_isColimit (hc R)
  let a (R : SmoothAlg G) (V : GeneratingSet R) : X.obj R ≅ H.obj (colimitObj N k R) :=
    e.app ⟨R, V⟩ ≪≫ asIso (H.map (toColimit N k R V))
  have hw (R : SmoothAlg G) {V W : GeneratingSet R} (u : V ⟶ W) :
      (a R V).hom = (a R W).hom := by
    have hw' : (stages N k R).map u ≫ toColimit N k R W = toColimit N k R V :=
      colimit.w (stages N k R) u
    exact (congrArg (fun g => e.hom.app ⟨R, V⟩ ≫ H.map g) hw'.symm).trans
      ((congrArg (e.hom.app ⟨R, V⟩ ≫ ·) (H.map_comp _ _)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ H.map (toColimit N k R W)) (h R V W u))))
  let v (R : SmoothAlg G) : GeneratingSet R := (generatingSet_filtered R).nonempty.some
  have hv (R : SmoothAlg G) (V : GeneratingSet R) : (a R (v R)).hom = (a R V).hom := by
    have := generatingSet_filtered R
    exact (hw R (IsFiltered.leftToMax (v R) V)).trans (hw R (IsFiltered.rightToMax (v R) V)).symm
  refine ⟨NatIso.ofComponents (fun R => a R (v R)) ?_, fun R V => ⟨ht R V, hv R V⟩⟩
  intro R S f
  obtain ⟨W, hW⟩ := exists_target f (v R)
  have he : X.map f ≫ e.hom.app ⟨S, W⟩ = e.hom.app ⟨R, v R⟩ ≫
      H.map ((fixedAlgebra N k).map (⟨f, hW⟩ : Pair.Hom ⟨R, v R⟩ ⟨S, W⟩)) :=
    e.hom.naturality (⟨f, hW⟩ : Pair.Hom ⟨R, v R⟩ ⟨S, W⟩)
  rw [hv S W]
  have hcomp := congrArg H.map (toColimit_map N k f (v R) W hW)
  rw [H.map_comp, H.map_comp] at hcomp
  exact (Category.assoc (X.map f) (e.hom.app ⟨S, W⟩) (H.map (toColimit N k S W))).symm.trans
    ((congrArg (· ≫ H.map (toColimit N k S W)) he).trans
      ((Category.assoc _ _ _).trans ((congrArg (e.hom.app ⟨R, v R⟩ ≫ ·) hcomp.symm).trans
        (Category.assoc _ _ _).symm)))

end

section

private theorem sw339_37_descend_classes (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    (N : AllOrders.Normalized G) (k : AllOrders.Choice) (R : SmoothAlg G)
    (S : ∀ V : GeneratingSet R, ∀ i : ℕ, ((forms n M).obj R).X i →
      (cohomology n M i).obj ((fixedAlgebra N k).obj ⟨R, V⟩) → Prop)
    (T : ∀ i : ℕ, ((forms n M).obj R).X i →
      (cohomology n M i).obj ((colimitAlgebra N k).obj R) → Prop)
    (hs : ∀ V, RespectsClasses n M N k R V (𝟙 _) (S V))
    (ht : ∀ V i ω c, S V i ω c ↔ T i ω ((cohomology n M i).map (toColimit N k R V) c))
    (V : GeneratingSet R) : RespectsClasses n M N k R V (toColimit N k R V) T := by
  have := generatingSet_filtered R
  have h (W : GeneratingSet R) (i : ℕ) ω
      (x : ADII.Hab.decalageCycles (N.d n.val)
        ((cochains A).obj ((fixedAlgebra N k).obj ⟨R, W⟩)) i) :
      S W i ω (cocycleClass n M N _ i x) ↔
        T i ω (cocycleClass n M N _ i (pushCycle (toColimit N k R W) x)) :=
    (ht W i ω _).trans (iff_of_eq (congrArg (T i ω)
      (cocycleClass_map n M N (toColimit N k R W) i x)))
  constructor
  · intro f
    obtain ⟨x, hx, hc⟩ := (hs V).function f
    refine ⟨pushCycle (toColimit N k R V) x, ?_, (h V _ _ x).mp hc⟩
    exact (cochainValue_map (toColimit N k R V) 0 x.val).trans
      (congrArg ((toColimit N k R V).app (.mk 0)).hom hx)
  · intro i j x y ω η ζ hx hy hζ
    obtain ⟨W, a, b, ha, hb⟩ := sw339_37_lift_pair (stages N k R) _ i j x y
    subst x
    subst y
    obtain ⟨z, hz, hc⟩ := (hs W).wedge i j a b ω η ζ
      ((h W i ω a).mpr hx) ((h W j η b).mpr hy) hζ
    exact ⟨pushCycle (toColimit N k R W) z,
      cochainValue_map_product (toColimit N k R W) i j a.val b.val z.val hz,
      (h W _ _ z).mp hc⟩
  · intro i x ω hx
    obtain ⟨W, a, ha⟩ := sw339_37_lift_cycle (stages N k R) _ i x
    subst x
    obtain ⟨z, hz, hc⟩ := (hs W).differential i a ω ((h W i ω a).mpr hx)
    let g := (cochains A).map (toColimit N k R W)
    exact ⟨pushCycle (toColimit N k R W) z,
      (map_smul (g.f (↑(i+1 : ℕ) : ℤ)).hom _ z.val).symm.trans
        ((congrArg (g.f (↑(i+1 : ℕ) : ℤ)) hz).trans
          (ConcreteCategory.congr_hom (g.comm i (↑(i+1 : ℕ) : ℤ)) a.val).symm),
      (h W _ _ z).mp hc⟩

end

section

-- The generator of the twist is independent of the algebra and its generators.
private def uht356_orientIso (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    (N : AllOrders.Normalized G) (i : ℕ) :
    forms n M ⋙ HomologicalComplex.eval _ _ i ≅ twistedForms n M i :=
  NatIso.ofComponents
    (fun R => (LinearEquiv.ofBijective _ (orient_bijective n M N i R)).toModuleIso)
    (fun {_ _} f => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (ModuleCat.MonoidalCategory.whiskerRight_apply
        (((forms n M).map f).f i) (twist n M i) x (twistGenerator n M N i)).symm)

variable (p : Nat.Primes) (M : Submonoid (A ⧸ G.J (primeOrder p).val))

private theorem uht356_inverted_congr {X Y : ModuleCat.{0} (Coeff (primeOrder p) M)}
    (f : X ⟶ Y) {x x' : X} (h : inverted p M X x = inverted p M X x') :
    inverted p M Y (f x) = inverted p M Y (f x') :=
  (ModuleCat.ExtendScalars.map_tmul (invertPrime p M) f 1 x).symm.trans
    ((congrArg ((overInverted p M).map f) h).trans
      (ModuleCat.ExtendScalars.map_tmul (invertPrime p M) f 1 x'))

-- A relation after localization need not be an equality over D. Pull the class
-- back through the integral isomorphism to get an actual representative over D.
private theorem uht356_representative {X Y : ModuleCat.{0} (Coeff (primeOrder p) M)}
    (e : X ≅ Y) (x : X) (c : Y)
    (h : (overInverted p M).map e.hom (inverted p M X x) = inverted p M Y c) :
    ∃ y : X, e.hom y = c ∧ inverted p M X x = inverted p M X y := by
  obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective c
  refine ⟨y, rfl, ?_⟩
  apply (ModuleCat.mono_iff_injective ((overInverted p M).map e.hom)).mp inferInstance
  exact h.trans (ModuleCat.ExtendScalars.map_tmul (invertPrime p M) e.hom 1 y).symm

private theorem uht356_wedge_congr (R : SmoothAlg G) (i j : ℕ)
    {x x' : ((forms (primeOrder p) M).obj R).X i}
    {y y' : ((forms (primeOrder p) M).obj R).X j}
    {z z' : ((forms (primeOrder p) M).obj R).X (i+j)}
    (hx : inverted p M _ x = inverted p M _ x')
    (hy : inverted p M _ y = inverted p M _ y')
    (hz : IsWedge (primeOrder p) M R x y z) (hz' : IsWedge (primeOrder p) M R x' y' z') :
    inverted p M _ z = inverted p M _ z' := by
  let D := Coeff (primeOrder p) M
  let S := D ⊗[A ⧸ G.I] R.obj
  let w : ((forms (primeOrder p) M).obj R).X i →ₗ[D]
      ((forms (primeOrder p) M).obj R).X j →ₗ[D] ((forms (primeOrder p) M).obj R).X (i+j) :=
    (exteriorPower.wedge S (KaehlerDifferential D S) i j).restrictScalars₁₂ D D
  have e : z = w x y := Subtype.ext hz
  have e' : z' = w x' y' := Subtype.ext hz'
  rw [e, e']
  exact (uht356_inverted_congr p M (ModuleCat.ofHom (w.flip y)) hx).trans
    (uht356_inverted_congr p M (ModuleCat.ofHom (w x')) hy)

private theorem uht356_invert_classes (N : AllOrders.Normalized G) (k : AllOrders.Choice)
    (R : SmoothAlg G) (V : GeneratingSet R)
    (e : ∀ i : ℕ, ((forms (primeOrder p) M).obj R).X i ≅
      (cohomology (primeOrder p) M i).obj ((fixedAlgebra N k).obj ⟨R, V⟩))
    (he : RespectsClasses (primeOrder p) M N k R V (𝟙 _) fun i ω c => (e i).hom ω = c) :
    RespectsClasses (primeOrder p) M N k R V (𝟙 _) fun i ω c =>
      (overInverted p M).map (e i).hom (inverted p M _ ω) = inverted p M _ c := by
  have h (i : ℕ) (ω ω' : ((forms (primeOrder p) M).obj R).X i) c
      (hw : inverted p M _ ω = inverted p M _ ω') (hc : (e i).hom ω' = c) :
      (overInverted p M).map (e i).hom (inverted p M _ ω) = inverted p M _ c := by
    rw [hw, ← hc]
    exact ModuleCat.ExtendScalars.map_tmul (invertPrime p M) (e i).hom 1 ω'
  constructor
  · intro f
    obtain ⟨x, hx, hc⟩ := he.function f
    exact ⟨x, hx, h 0 _ _ _ rfl hc⟩
  · intro i j x y ω η ζ hω hη hζ
    obtain ⟨ω', hω', hw⟩ := uht356_representative p M (e i) ω _ hω
    obtain ⟨η', hη', hu⟩ := uht356_representative p M (e j) η _ hη
    obtain ⟨ζ', hζ'⟩ := exists_isWedge (primeOrder p) M R ω' η'
    obtain ⟨z, hz, hc⟩ := he.wedge i j x y ω' η' ζ' hω' hη' hζ'
    exact ⟨z, hz, h _ _ _ _ (uht356_wedge_congr p M R i j hw hu hζ hζ') hc⟩
  · intro i x ω hω
    obtain ⟨ω', hω', hw⟩ := uht356_representative p M (e i) ω _ hω
    obtain ⟨z, hz, hc⟩ := he.differential i x ω' hω'
    exact ⟨z, hz, h _ _ _ _ (uht356_inverted_congr p M
      (((forms (primeOrder p) M).obj R).d i (i+1)) hw) hc⟩

end

/-! ### Naturality on differential forms -/

section
open PrimeComparison.CrystallineTower.Finite
open Masullo.ADII.Hab (decalageCycles)

variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    (N : AllOrders.Normalized G) (k : AllOrders.Choice)
local notation "D" => Coeff n M
local notation "A₀" => A ⧸ G.I
local notation "B" => fixedAlgebra N k
local notation "H" => cohomology n M
local notation "Ω" => forms n M

variable {C C' : Pair G} (f : C ⟶ C')

private theorem formWord_map (i : ℕ) (x : Fin (i+1) → C.alg.obj) :
    ((Ω).map f.base).f i (formWord n M C.alg x) =
      formWord n M C'.alg (fun j => f.base.hom.hom (x j)) := by
  let g := (adamsPullback n M).map f.base
  have h := (Masullo.ADII.Scholze.exists_relDeRhamMap g).exists.choose_spec i
    ((1 : D) ⊗ₜ[A₀] x 0) (fun j => (1 : D) ⊗ₜ[A₀] x j.succ)
  rw [← Masullo.ADII.Scholze.relDeRhamMap_choice] at h
  exact h

private theorem fraction_projection (P : Pair G) (r : ℕ+ᵒᵈ)
    (x : AllOrders.adams N _ k (presentation P.alg P.V 0).K) :
    (limit.π ((Functor.curry.obj (Pair.levels N k)).obj (P, .mk 0)) r).hom
      (ofFraction N k P 0 x) =
      Ideal.Quotient.mk (N.factorialLevel k (presentation P.alg P.V 0).base_le_K
        (OrderDual.ofDual r)) x :=
  ConcreteCategory.congr_hom (ofFraction_π N k P 0 r) x

private theorem fraction_map
    (x : AllOrders.adams N _ k (presentation C.alg C.V 0).K) :
    (((B).map f).app (.mk 0)).hom (ofFraction N k C 0 x) =
      ofFraction N k C' 0 (N.adamsMap k (Pair.substitute f (𝟙 (SimplexCategory.mk 0)))
        (Pair.kernel_substitute f (𝟙 (SimplexCategory.mk 0))) x) := by
  let : PreservesLimits (forget (CommAlgCat.{0} A)) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  let t := (Functor.curry.obj (Pair.levels N k)).map
    ((f, 𝟙 (SimplexCategory.mk 0)) : (C, SimplexCategory.mk 0) ⟶ (C', SimplexCategory.mk 0))
  refine Concrete.limit_ext ((Functor.curry.obj (Pair.levels N k)).obj (C', .mk 0))
    _ _ fun r => ?_
  refine (ConcreteCategory.congr_hom (limMap_π t r) (ofFraction N k C 0 x)).trans ?_
  refine (congrArg (t.app r).hom (fraction_projection N k C r x)).trans ?_
  exact (Pair.levelMap_mk N k f (𝟙 (SimplexCategory.mk 0)) (le_refl (OrderDual.ofDual r)) x).trans
    (fraction_projection N k C' r _).symm

private theorem adamsMap_polynomial {σ τ : Type} {K : Ideal (MvPolynomial σ A)}
    {K' : Ideal (MvPolynomial τ A)} (ρ : σ → τ)
    (hρ : K ≤ K'.comap (MvPolynomial.rename (R := A) ρ)) (x : MvPolynomial σ A) :
    N.adamsMap k ρ hρ (algebraMap (MvPolynomial σ A) (AllOrders.adams N σ k K) x) =
      algebraMap (MvPolynomial τ A) (AllOrders.adams N τ k K') (MvPolynomial.rename ρ x) := by
  apply Subtype.ext
  rw [N.adamsMap_val]
  exact N.renameLocalization_algebraMap ρ x

private theorem polynomial_map (x : MvPolynomial (Fin 1 × C.V.val) A) :
    (((B).map f).app (.mk 0)).hom (ofPolynomial N k C 0 x) =
      ofPolynomial N k C' 0 (MvPolynomial.rename (Pair.substitute f (𝟙 (.mk 0))) x) := by
  rw [ofPolynomial_def, ofPolynomial_def]
  refine (fraction_map N k f _).trans ?_
  exact congrArg (ofFraction N k C' 0) (adamsMap_polynomial N k
    (Pair.substitute f (𝟙 (SimplexCategory.mk 0))) (Pair.kernel_substitute f (𝟙 (SimplexCategory.mk 0))) x)

private def MatchingClasses {C C' : Pair G} (f : C ⟶ C')
    (e : ∀ (P : Pair G) (i : ℕ), ((Ω).obj P.alg).X i ≅ (cohomology n M i).obj ((B).obj P))
    (i : ℕ) (ω : ((Ω).obj C.alg).X i) (η : ((Ω).obj C'.alg).X i) : Prop :=
  ∃ x : decalageCycles (N.d n.val) ((cochains A).obj ((B).obj C)) i,
    (e C i).hom ω = cocycleClass n M N ((B).obj C) i x ∧
    (e C' i).hom η = cocycleClass n M N ((B).obj C') i (pushCycle ((B).map f) x)

private def PointwiseRules
    (e : ∀ (P : Pair G) (i : ℕ), ((Ω).obj P.alg).X i ≅ (cohomology n M i).obj ((B).obj P)) : Prop := ∀ P : Pair G,
  RespectsClasses n M N k P.alg P.V (𝟙 ((B).obj P)) fun i ω c => (e P i).hom ω = c

variable (e :
    ∀ (P : Pair G) (i : ℕ), ((forms n M).obj P.alg).X i ≅ (cohomology n M i).obj ((fixedAlgebra N k).obj P))

private theorem matches_function (he : PointwiseRules n M N k e) (b : C.alg.obj) :
    MatchingClasses n M N k f e 0 (functionForm n M C.alg (1 ⊗ₜ[A₀] b))
      (functionForm n M C'.alg (1 ⊗ₜ[A₀] f.base.hom.hom b)) := by
  obtain ⟨u, rfl⟩ := (presentation C.alg C.V 0).eval_surjective b
  let ρ := Pair.substitute f (𝟙 (.mk 0))
  obtain ⟨x, hx, h⟩ := (he C).function u
  obtain ⟨y, hy, h'⟩ := (he C').function (MvPolynomial.rename ρ u)
  have ha : y = pushCycle ((B).map f) x := by
    apply Subtype.ext
    apply cochainValue_injective _ 0
    refine hy.trans ?_
    symm
    refine (cochainValue_map ((B).map f) 0 x.val).trans ?_
    exact (congrArg (((B).map f).app (.mk 0)).hom hx).trans
      ((polynomial_map N k f _).trans
        (congrArg (ofPolynomial N k C' 0) (AllOrders.rename_polyPsi ρ n.val n.ne_zero u)))
  refine ⟨x, h, ?_⟩
  have hu : (presentation C'.alg C'.V 0).eval (MvPolynomial.rename ρ u) =
      f.base.hom.hom ((presentation C.alg C.V 0).eval u) := Pair.eval_substitute f (𝟙 (.mk 0)) u
  rw [← hu, ← ha]
  exact h'

private theorem matches_differential (he : PointwiseRules n M N k e)
    {i : ℕ} {ω : ((Ω).obj C.alg).X i} {η : ((Ω).obj C'.alg).X i}
    (h : MatchingClasses n M N k f e i ω η) :
    MatchingClasses n M N k f e (i+1) (((Ω).obj C.alg).d i (i+1) ω)
      (((Ω).obj C'.alg).d i (i+1) η) := by
  obtain ⟨x, hx, hy⟩ := h
  obtain ⟨z, hz, hu⟩ := (he C).differential i x ω hx
  obtain ⟨w, hw, hv⟩ := (he C').differential i _ η hy
  have ha : pushCycle ((B).map f) z = w := by
    apply Subtype.ext
    apply fixed_regular n N k C' (↑(i+1 : ℕ) : ℤ)
    let g := (cochains A).map ((B).map f)
    exact (map_smul (g.f (↑(i+1 : ℕ) : ℤ)).hom _ z.val).symm.trans
      ((congrArg (g.f (↑(i+1 : ℕ) : ℤ)) hz).trans
        ((ConcreteCategory.congr_hom (g.comm i (↑(i+1 : ℕ) : ℤ)) x.val).symm.trans hw.symm))
  refine ⟨z, hu, ?_⟩
  rw [ha]; exact hv

private theorem matches_product (he : PointwiseRules n M N k e)
    {i j : ℕ} {ω : ((Ω).obj C.alg).X i} {ω' : ((Ω).obj C'.alg).X i}
    {η : ((Ω).obj C.alg).X j} {η' : ((Ω).obj C'.alg).X j}
    {ζ : ((Ω).obj C.alg).X (i+j)} {ζ' : ((Ω).obj C'.alg).X (i+j)}
    (h : MatchingClasses n M N k f e i ω ω') (h' : MatchingClasses n M N k f e j η η')
    (hw : IsWedge n M C.alg ω η ζ) (hw' : IsWedge n M C'.alg ω' η' ζ') :
    MatchingClasses n M N k f e (i+j) ζ ζ' := by
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨y, hy, hy'⟩ := h'
  obtain ⟨z, hz, hu⟩ := (he C).wedge i j x y ω η ζ hx hy hw
  obtain ⟨w, hw, hv⟩ := (he C').wedge i j _ _ ω' η' ζ' hx' hy' hw'
  have ha : pushCycle ((B).map f) z = w := Subtype.ext
    (cochainValue_injective _ _ ((cochainValue_map_product ((B).map f) i j
      x.val y.val z.val hz).trans hw.symm))
  refine ⟨z, hu, ?_⟩
  rw [ha]; exact hv

private theorem matches_formWord (he : PointwiseRules n M N k e) (i : ℕ) (x : Fin (i+1) → C.alg.obj) :
    MatchingClasses n M N k f e i (formWord n M C.alg x)
      (formWord n M C'.alg (fun j => f.base.hom.hom (x j))) := by
  induction i with
  | zero =>
    rw [formWord_zero, formWord_zero]
    exact matches_function n M N k f e he (x 0)
  | succ i ih =>
    exact matches_product n M N k f e he (i := i+1) (j := 0)
      (matches_differential n M N k f e he (i := i) (ih fun j => x j.succ))
      (matches_function n M N k f e he (x 0)) (formWord_step n M C.alg i x)
      (formWord_step n M C'.alg i (fun j => f.base.hom.hom (x j)))

private theorem natural_on_words (he : PointwiseRules n M N k e) (i : ℕ) :
    ((Ω).map f.base).f i ≫ (e C' i).hom = (e C i).hom ≫ (H i).map ((B).map f) := by
  apply formWord_ext n M C.alg i
  intro x
  obtain ⟨z, hz, hw⟩ := matches_formWord n M N k f e he i x
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, formWord_map, hz, cocycleClass_map]
  exact hw

private theorem fixed_of_pointwise (he : PointwiseRules n M N k e) :
    ∃ Φ : ∀ i : ℕ, Pair.forget G ⋙ twistedForms n M i ≅
        fixedAlgebra N k ⋙ cohomology n M i,
      ∀ (R : SmoothAlg G) (V : GeneratingSet R),
        RespectsClasses n M N k R V (𝟙 _) fun i ω c =>
          (Φ i).hom.app ⟨R, V⟩ (orient n M N i R ω) = c := by
  let a (i : ℕ) : Pair.forget G ⋙ forms n M ⋙ HomologicalComplex.eval _ _ i ≅
      fixedAlgebra N k ⋙ cohomology n M i :=
    NatIso.ofComponents (fun P => e P i) fun {_ _} g => natural_on_words n M N k g e he i
  let Φ (i : ℕ) := Functor.isoWhiskerLeft (Pair.forget G) (uht356_orientIso n M N i).symm ≪≫ a i
  refine ⟨Φ, fun R V => ?_⟩
  apply (congrArg (RespectsClasses n M N k R V (𝟙 _)) ?_).mp (he ⟨R,V⟩)
  funext i ω c
  let b := (uht356_orientIso n M N i).app R
  have hb : b.inv (orient n M N i R ω) = ω := b.toLinearEquiv.symm_apply_apply ω
  exact congrArg (fun z => (e ⟨R,V⟩ i).hom z = c) hb.symm
private theorem rational_of_pointwise (he : PointwiseRules n M N k e) :
    ∃ Φ : ∀ i : ℕ, twistedForms n M i ≅ colimitAlgebra N k ⋙ cohomology n M i,
      ∀ (R : SmoothAlg G) (V : GeneratingSet R),
        RespectsClasses n M N k R V (toColimit N k R V) fun i ω c =>
          (Φ i).hom.app R (orient n M N i R ω) = c := by
  obtain ⟨d, hd⟩ := fixed_of_pointwise n M N k e he
  have hc (i : ℕ) (R : SmoothAlg G) :
      IsColimit ((cohomology n M i).mapCocone (colimit.cocone (stages N k R))) := by
    have := generatingSet_filtered R
    exact sw339_37_homology_colimit (stages N k R) n M i
  choose a ha using fun i => sw339_37_descend_iso N k (twistedForms n M i)
    (cohomology n M i) (hc i) (d i)
  refine ⟨a, fun R V => sw339_37_descend_classes n M N k R
    (fun W i ω c => (d i).hom.app ⟨R, W⟩ (orient n M N i R ω) = c)
    _ (hd R) ?_ V⟩
  intro W i ω c
  let u := (cohomology n M i).map (toColimit N k R W)
  have : IsIso u := (ha i R W).1
  have hi := (ModuleCat.mono_iff_injective u).mp inferInstance
  rw [(ha i R W).2]
  exact hi.eq_iff.symm

end

/-! ### Lifting from the two fibres -/

section

-- Cancel h after reducing the equation h x = dₚ z modulo I and using p-regularity there.
private theorem sw339_37_coeff_regular (N : AllOrders.Normalized G) (p : Nat.Primes)
    (M : Submonoid (A ⧸ G.J (primeOrder p).val)) {h : A}
    (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h}) :
    IsRegular (toCoeff (primeOrder p) M h) := by
  have hd : Ideal.Quotient.mk G.I (N.d p.val) = (p.val : A ⧸ G.I) := by
    simpa only [zero_add, pow_one] using N.residue_primePow p 0
  have := N.flat
  have : HasUniqueDiv (A ⧸ G.I) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  have : IsAddTorsionFree (A ⧸ G.I) := inferInstance
  have hq : IsLeftRegular (Ideal.Quotient.mk (G.J p.val) h) := by
    rw [isLeftRegular_iff_right_eq_zero_of_mul]
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← N.generates _ p.property.one_lt,
      Ideal.mem_span_singleton] at hy
    obtain ⟨z, hz⟩ := hy
    have hpz : p.val • Ideal.Quotient.mk G.I z = 0 := by
      rw [nsmul_eq_mul, ← hd, ← map_mul, ← hz, Ideal.Quotient.eq_zero_iff_mem, hI]
      exact Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self h)
    have hzI := (nsmul_eq_zero_iff_right p.property.ne_zero).mp hpz
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton] at hzI
    obtain ⟨w, rfl⟩ := hzI
    have hx : x = N.d p.val * w := hh (hz.trans (mul_left_comm _ _ _))
    rw [Ideal.Quotient.eq_zero_iff_mem, ← N.generates _ p.property.one_lt]
    exact Ideal.mem_span_singleton.mpr ⟨w, hx⟩
  rw [← primeOrder_val p] at hq
  have := IsLocalization.flat (Coeff (primeOrder p) M) M
  rw [toCoeff_apply, ← isLeftRegular_iff_isRegular]
  exact ((isSMulRegular_algebraMap_iff _).mpr
    (Module.Flat.isSMulRegular_of_isRegular (M := Coeff (primeOrder p) M)
      (isLeftRegular_iff_isRegular.mp hq))).isLeftRegular

private theorem sw339_37_forms_regular {D : Type} [CommRing D] (R : Type) [CommRing R]
    [Algebra D R] [Algebra.Smooth D R] {x : D} (hx : IsRegular x) (i : ℕ) :
    IsSMulRegular ((KaehlerDifferential.deRhamComplex D R).X i) x := by
  -- Exterior powers preserve the splitting of the free presentation of Ω¹.
  have : Module.Flat R (⋀[R]^i (KaehlerDifferential D R)) := by
    obtain ⟨s, hs⟩ := Module.projective_def'.mp
      (inferInstance : Module.Projective R (KaehlerDifferential D R))
    have := exteriorPower.instFree R (M := KaehlerDifferential D R →₀ R) i
    exact Module.Flat.of_retract (exteriorPower.map i s)
      (exteriorPower.map i (Finsupp.linearCombination R id))
      (by rw [← exteriorPower.map_comp, hs, exteriorPower.map_id])
  have : Module.Flat D (⋀[R]^i (KaehlerDifferential D R)) := Module.Flat.trans _ R _
  exact Module.Flat.isSMulRegular_of_isRegular (M := ⋀[R]^i (KaehlerDifferential D R)) hx

end

section

variable {D X Y W : Type} [CommRing D] [AddCommGroup X] [Module D X]
    [AddCommGroup Y] [Module D Y] [AddCommGroup W] [Module D W] (p h : D)

private theorem localization_injective (f : X →ₗ[D] W) [IsLocalizedModule (Submonoid.powers p) f]
    (hp : ∃ n : ℕ, p ∣ h ^ n) (hx : IsSMulRegular X h) : Function.Injective f := by
  obtain ⟨n, c, hc⟩ := hp
  have hr := hx.pow n
  rw [hc, IsSMulRegular.mul_iff] at hr
  apply (IsLocalizedModule.injective_iff_isRegular (Submonoid.powers p) f).mpr
  rintro ⟨_, m, rfl⟩
  exact hr.1.pow m

-- Clear denominators, then divide h out of the image one power at a time.
private theorem saturated_range (f : X →ₗ[D] W) (g : Y →ₗ[D] W)
    [IsLocalizedModule (Submonoid.powers p) g] (hh : h ∣ p) (hp : ∃ n : ℕ, p ∣ h ^ n)
    (hd : ∀ x y, f (h • x) = g y → ∃ y', y = h • y') :
    LinearMap.range f ≤ LinearMap.range g := by
  have hw : IsSMulRegular W p :=
    IsLocalizedModule.smul_injective g (⟨p, Submonoid.mem_powers p⟩ : Submonoid.powers p)
  obtain ⟨u, hu⟩ := hh
  have hh' : IsSMulRegular W h := (IsSMulRegular.mul_iff.mp (hu ▸ hw : IsSMulRegular W (h * u))).1
  rintro _ ⟨x, rfl⟩
  have step (n : ℕ) (y : Y) (eq : f (h ^ n • x) = g y) : f x ∈ LinearMap.range g := by
    induction n generalizing y with
    | zero => rw [pow_zero, one_smul] at eq; exact ⟨y, eq.symm⟩
    | succ n ih =>
      rw [pow_succ', mul_smul] at eq
      obtain ⟨z, rfl⟩ := hd _ _ eq
      rw [map_smul f h, map_smul g h] at eq
      exact ih z (hh' eq)
  obtain ⟨⟨y, ⟨_, m, rfl⟩⟩, e⟩ := IsLocalizedModule.surj (Submonoid.powers p) g (f x)
  have e' : p ^ m • f x = g y := e
  obtain ⟨n, c, hc⟩ := hp
  apply step (n*m) (c^m • y)
  rw [map_smul, map_smul, ← e', pow_mul, hc, mul_pow, mul_comm, mul_smul]

private theorem common_image (f : X →ₗ[D] W) (g : Y →ₗ[D] W)
    [IsLocalizedModule (Submonoid.powers p) f] [IsLocalizedModule (Submonoid.powers p) g]
    (hh : h ∣ p) (hp : ∃ n : ℕ, p ∣ h ^ n) (hx : IsSMulRegular X h) (hy : IsSMulRegular Y h)
    (hd : ∀ x y, f x = g y → ((∃ x', x = h • x') ↔ ∃ y', y = h • y')) :
    ∃ e : X ≃ₗ[D] Y, ∀ x y, e x = y ↔ f x = g y := by
  have heq : LinearMap.range f = LinearMap.range g :=
    le_antisymm (saturated_range p h f g hh hp (fun x y e => (hd _ _ e).mp ⟨x, rfl⟩))
      (saturated_range p h g f hh hp (fun y x e => (hd _ _ e.symm).mpr ⟨y, rfl⟩))
  let a := LinearEquiv.ofInjective f (localization_injective p h f hp hx)
  let b := LinearEquiv.ofInjective g (localization_injective p h g hp hy)
  let c := a.trans (LinearEquiv.ofEq _ _ heq)
  refine ⟨c.trans b.symm, fun x y => ?_⟩
  exact (b.symm_apply_eq).trans (Subtype.ext_iff)

end

section
variable (p : Nat.Primes) (M : Submonoid (A ⧸ G.J (primeOrder p).val))
local notation "D" => Coeff (primeOrder p) M
local notation "E" => Coeff (primeOrder p) (withPrime p M)

private theorem prime_divides_power (N : AllOrders.Normalized G) {h : A} (hI : G.I = Ideal.span {h}) :
    toCoeff (primeOrder p) M h ∣ (p.val : D) ∧
      ∃ n : ℕ, (p.val : D) ∣ (toCoeff (primeOrder p) M h)^n := by
  have hd : Ideal.Quotient.mk G.I (N.d p.val) = (p.val : A ⧸ G.I) := by
    simpa only [zero_add, pow_one] using N.residue_primePow p 0
  have hdh : (p.val : A) - N.d p.val ∈ G.I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hd, map_natCast, sub_self]
  rw [hI, Ideal.mem_span_singleton] at hdh
  obtain ⟨z, hz⟩ := hdh
  have hm := congrArg (toCoeff (primeOrder p) M) hz
  have ht : toCoeff (primeOrder p) M (N.d p.val) = 0 := toCoeff_d _ _ N
  rw [map_sub, ht, sub_zero, map_mul, map_natCast] at hm
  refine ⟨⟨_, hm⟩, p.val, ?_⟩
  have hh : h ∈ G.I := hI.symm ▸ Ideal.mem_span_singleton_self h
  have ha : toCoeff (primeOrder p) M (G.psi p.val p.property.ne_zero h) = 0 :=
    toCoeff_eq_zero _ _ (G.map_I_le p.val p.property.one_lt (Ideal.mem_map_of_mem _ hh))
  rw [G.psi_apply, adams_eq_pow_add_delta G.lambda G.special p h, map_add, map_mul,
    map_natCast, map_pow] at ha
  exact ⟨-toCoeff (primeOrder p) M (canonicalDelta G.lambda p h), by
    rw [mul_neg]; exact eq_neg_of_add_eq_zero_left ha⟩

private theorem lift_iso {X Y : ModuleCat.{0} D} (h : D)
    (hh : h ∣ (p.val : D)) (hp : ∃ n : ℕ, (p.val : D) ∣ h^n)
    (hx : IsSMulRegular X h) (hy : IsSMulRegular Y h)
    (e : (overInverted p M).obj X ≅ (overInverted p M).obj Y)
    (hd : ∀ x y, e.hom (inverted p M X x) = inverted p M Y y →
      ((∃ x', x = h • x') ↔ ∃ y', y = h • y')) :
    ∃ a : X ≅ Y, ∀ x y, a.hom x = y ↔ e.hom (inverted p M X x) = inverted p M Y y := by
  let := (invertPrime p M).toAlgebra
  have : IsLocalization.Away (p.val : D) E := invertPrime_away p M
  let b : (E ⊗[D] X) ≃ₗ[E] (E ⊗[D] Y) := e.toLinearEquiv
  obtain ⟨a, ha⟩ := common_image (p.val : D) h
    ((b.restrictScalars D).toLinearMap.comp (TensorProduct.mk D E X 1))
    (TensorProduct.mk D E Y 1) hh hp hx hy hd
  exact ⟨a.toModuleIso, ha⟩

end
section
open PrimeComparison.CrystallineTower.Finite
open Masullo.ADII.Hab (decalageCycles)

variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    (N : AllOrders.Normalized G) (k : AllOrders.Choice)
local notation "D" => Coeff n M
local notation "A₀" => A ⧸ G.I
local notation "B" => fixedAlgebra N k
local notation "H" => cohomology n M
local notation "Ω" => forms n M

-- The class rules on words imply that the relation projects onto all forms.
private theorem lift_word (P : Pair G)
    (rel : ∀ i : ℕ, ((forms n M).obj P.alg).X i →
      (cohomology n M i).obj ((fixedAlgebra N k).obj P) → Prop)
    (hr : RespectsClasses n M N k P.alg P.V (𝟙 ((B).obj P)) rel)
    (i : ℕ) (x : Fin (i+1) → P.alg.obj) :
    ∃ z, rel i (formWord n M P.alg x) (cocycleClass n M N ((B).obj P) i z) := by
  have hf (b : P.alg.obj) :
      ∃ z, rel 0 (functionForm n M P.alg (1 ⊗ₜ[A₀] b))
        (cocycleClass n M N ((B).obj P) 0 z) := by
    obtain ⟨f, rfl⟩ := (presentation P.alg P.V 0).eval_surjective b
    obtain ⟨z, -, hz⟩ := hr.function f
    exact ⟨z, hz⟩
  induction i with
  | zero =>
    rw [formWord_zero]
    exact hf _
  | succ i ih =>
    obtain ⟨z, hz⟩ := ih (fun j => x j.succ)
    obtain ⟨w, -, hw⟩ := hr.differential i z _ hz
    obtain ⟨u, hu⟩ := hf (x 0)
    obtain ⟨v, -, hv⟩ := hr.wedge (i+1) 0 w u _ _ _ hw hu (formWord_step n M P.alg i x)
    exact ⟨v, hv⟩

end

section
variable (p : Nat.Primes) (M : Submonoid (A ⧸ G.J (primeOrder p).val))
local notation "D" => Coeff (primeOrder p) M
local notation "E" => Coeff (primeOrder p) (withPrime p M)
local notation "n" => primeOrder p

private theorem lift_compatible (P : Pair G)
    (F H : ℕ → ModuleCat.{0} D)
    (e : ∀ i, (overInverted p M).obj (F i) ≅ (overInverted p M).obj (H i))
    (Z : ℕ → ModuleCat.{0} D) (a : ∀ i, F i →ₗ[D] Z i) (b : ∀ i, H i →ₗ[D] Z i)
    (i : ℕ) (f : ((forms n M).obj P.alg).X i →ₗ[D] F i)
    (hw : ∀ w : Fin (i+1) → P.alg.obj, ∃ y,
      (e i).hom (inverted p M _ (f (formWord n M P.alg w))) = inverted p M _ y ∧
      a i (f (formWord n M P.alg w)) = b i y)
    (x : ((forms n M).obj P.alg).X i) :
    ∃ y, (e i).hom (inverted p M _ (f x)) = inverted p M _ y ∧ a i (f x) = b i y := by
  let := (invertPrime p M).toAlgebra
  let d : (E ⊗[D] F i) ≃ₗ[E] (E ⊗[D] H i) := (e i).toLinearEquiv
  let u : F i →ₗ[D] E ⊗[D] H i :=
    (d.restrictScalars D).toLinearMap.comp (TensorProduct.mk D E (F i) 1)
  let v := TensorProduct.mk D E (H i) 1
  obtain ⟨y, hy⟩ := lift_from_words n M P.alg i ((u.prod (a i)).comp f) (v.prod (b i))
    (fun w => by obtain ⟨y, h, h'⟩ := hw w; exact ⟨y, Prod.ext h h'⟩) x
  exact ⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩

end

section
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (N : AllOrders.Normalized G)
    (k : AllOrders.Choice)

-- The representatives in the two tests coincide, by injectivity in normalized
-- cochains and regularity of the Cartier divisor before reduction.
private theorem simultaneous_rules (P : Pair G)
    (f g : ∀ i : ℕ, ((forms n M).obj P.alg).X i →
      (cohomology n M i).obj ((fixedAlgebra N k).obj P) → Prop)
    (hf : RespectsClasses n M N k P.alg P.V (𝟙 ((fixedAlgebra N k).obj P)) f)
    (hg : RespectsClasses n M N k P.alg P.V (𝟙 ((fixedAlgebra N k).obj P)) g) :
    RespectsClasses n M N k P.alg P.V (𝟙 ((fixedAlgebra N k).obj P)) fun i ω c =>
      f i ω c ∧ g i ω c := by
  constructor
  · intro a
    obtain ⟨x, hx, hf'⟩ := hf.function a
    obtain ⟨y, hy, hg'⟩ := hg.function a
    have h : x = y := Subtype.ext (cochainValue_injective _ 0 (hx.trans hy.symm))
    exact ⟨x, hx, hf', by rw [h]; exact hg'⟩
  · intro i j x y ω η ζ hω hη hζ
    obtain ⟨a, ha, hf'⟩ := hf.wedge i j x y ω η ζ hω.1 hη.1 hζ
    obtain ⟨b, hb, hg'⟩ := hg.wedge i j x y ω η ζ hω.2 hη.2 hζ
    have h : a = b := Subtype.ext (cochainValue_injective _ (i+j) (ha.trans hb.symm))
    exact ⟨a, ha, hf', by rw [h]; exact hg'⟩
  · intro i x ω hω
    obtain ⟨a, ha, hf'⟩ := hf.differential i x ω hω.1
    obtain ⟨b, hb, hg'⟩ := hg.differential i x ω hω.2
    have h : a = b := Subtype.ext (fixed_regular n N k P _ (ha.trans hb.symm))
    exact ⟨a, ha, hf', by rw [h]; exact hg'⟩

end

section
variable (p : Nat.Primes) (M : Submonoid (A ⧸ G.J (primeOrder p).val))
local notation "D" => Coeff (primeOrder p) M
local notation "E" => Coeff (primeOrder p) (withPrime p M)
local notation "n" => primeOrder p
variable (N : AllOrders.Normalized G) (k : AllOrders.Choice)
local notation "L[" P "]" => Functor.obj (fibre n M) (Functor.obj (fixedAlgebra N k) P)

private theorem divisibility_test {h : A} (hI : G.I = Ideal.span {h}) (P : Pair G)
    (hr : ∀ i : ℕ, IsSMulRegular ((L[P]).X i) (toCoeff n M h))
    (e : ∀ i : ℕ, (overInverted p M).obj (((forms n M).obj P.alg).X i) ≅
      (overInverted p M).obj ((L[P]).homology i))
    (he : RespectsClasses n M N k P.alg P.V (𝟙 ((fixedAlgebra N k).obj P)) fun i ω c =>
        (e i).hom (inverted p M _ ω) = inverted p M _ c)
    (C : ∀ i, ClosedTest (L[P]) (toCoeff n M h) i (((forms n M).obj P.alg).X i))
    (hc : RespectsClasses n M N k P.alg P.V (𝟙 ((fixedAlgebra N k).obj P)) fun i ω c =>
      (C i).ρ ω = (C i).π (((L[P]).homologyι i).hom c)) :
    (∀ i : ℕ, IsSMulRegular ((L[P]).homology i) (toCoeff n M h)) ∧
    ∀ (i : ℕ) (x : ((forms n M).obj P.alg).X i) (y : (L[P]).homology i),
      (e i).hom (inverted p M _ x) = inverted p M _ y →
        ((∃ x', x = toCoeff n M h • x') ↔ ∃ y', y = toCoeff n M h • y') := by
  have both := simultaneous_rules n M N k P _ _ he hc
  have lift (i : ℕ) (x : ((forms n M).obj P.alg).X i) :
      ∃ y : (L[P]).homology i, (e i).hom (inverted p M _ x) = inverted p M _ y ∧
        (C i).ρ x = (C i).π (((L[P]).homologyι i).hom y) := by
    refine lift_compatible p M P (fun j => ((forms n M).obj P.alg).X j) (fun j => (L[P]).homology j) e
      (fun j => (C j).Z) (fun j => (C j).ρ)
      (fun j => (C j).π.comp ((L[P]).homologyι j).hom) i LinearMap.id ?_ x
    intro w
    obtain ⟨z, hz⟩ := lift_word n M N k P _ both i w
    exact ⟨cocycleClass n M N ((fixedAlgebra N k).obj P) i z, hz⟩
  have h0 : IsZero ((L[P]).X (-1)) := by
    apply (ModuleCat.extendScalars (toCoeff n M)).map_isZero
    exact ((cochainsNat A).obj ((fixedAlgebra N k).obj P)).isZero_extend_X
      ComplexShape.embeddingUpNat _ (fun j hj => by rw [ComplexShape.embeddingUpNat_f] at hj; omega)
  have H := regular_homology (L[P]) (toCoeff n M h) h0 hr (X := fun j => ((forms n M).obj P.alg).X j) C
    (fun i x => by obtain ⟨y, -, hy⟩ := lift i x; exact ⟨y, hy⟩)
  refine ⟨H, fun i x y hxy => ?_⟩
  let := (invertPrime p M).toAlgebra
  have : IsLocalization.Away (p.val : D) E := invertPrime_away p M
  have inj := localization_injective (p.val : D) (toCoeff n M h)
    (TensorProduct.mk D E ((L[P]).homology i) 1) (prime_divides_power p M N hI).2 (H i)
  have eq (u : ((forms n M).obj P.alg).X i) (v : (L[P]).homology i)
      (hu : (e i).hom (inverted p M _ u) = inverted p M _ v) :
      (C i).ρ u = (C i).π (((L[P]).homologyι i).hom v) := by
    obtain ⟨v', hv', hw⟩ := lift i u
    have ev : v' = v := inj (hv'.symm.trans hu)
    rw [← ev]; exact hw
  constructor
  · rintro ⟨x', rfl⟩
    obtain ⟨v, hv, -⟩ := lift i x'
    let d : (E ⊗[D] ((forms n M).obj P.alg).X i) ≃ₗ[E] (E ⊗[D] (L[P]).homology i) := (e i).toLinearEquiv
    let u : ((forms n M).obj P.alg).X i →ₗ[D] E ⊗[D] (L[P]).homology i :=
      (d.restrictScalars D).toLinearMap.comp (TensorProduct.mk D E (((forms n M).obj P.alg).X i) 1)
    let b := TensorProduct.mk D E ((L[P]).homology i) 1
    have hu : u x' = b v := hv
    refine ⟨v, inj (hxy.symm.trans ?_)⟩
    suffices u (toCoeff n M h • x') = b (toCoeff n M h • v) from this
    rw [map_smul, map_smul, hu]
  · rintro ⟨y', rfl⟩
    apply (C i).independent
    rw [eq _ _ hxy, map_smul]
    exact ((C i).kerπ _).mpr ⟨_, rfl⟩

end

section
variable (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)
  (M : Submonoid (A ⧸ G.J (primeOrder p).val))
local notation "n" => primeOrder p
local notation "D" => Coeff (primeOrder p) M

local notation "L[" P "]" => Functor.obj (fibre n M) (Functor.obj (fixedAlgebra N k) P)

-- Neither input needs naturality. Both are pointwise calculations of the indicated classes.
private theorem assemble_integral
    (closed : ∀ (h : A), G.I = Ideal.span {h} → ∀ P : Pair G,
      ∃ C : ∀ i, ClosedTest (L[P]) (toCoeff n M h) i (((forms n M).obj P.alg).X i),
        RespectsClasses n M N k P.alg P.V (𝟙 ((fixedAlgebra N k).obj P)) fun i ω c =>
          (C i).ρ ω = (C i).π (((L[P]).homologyι i).hom c))
    (generic : ∀ (h : A), IsLeftRegular h → G.I = Ideal.span {h} → ∀ P : Pair G,
      ∃ e : ∀ i : ℕ, (overInverted p M).obj (((forms n M).obj P.alg).X i) ≅
        (overInverted p M).obj ((L[P]).homology i),
        RespectsClasses n M N k P.alg P.V (𝟙 ((fixedAlgebra N k).obj P)) fun i ω c =>
          (e i).hom (inverted p M _ ω) = inverted p M _ c) :
    ∃ Φ : ∀ i : ℕ, Pair.forget G ⋙ twistedForms n M i ≅ fixedAlgebra N k ⋙ cohomology n M i,
      ∀ (R : SmoothAlg G) (V : GeneratingSet R),
        RespectsClasses n M N k R V (𝟙 _) fun i ω c =>
          (Φ i).hom.app ⟨R,V⟩ (orient n M N i R ω) = c := by
  suffices point : ∀ P : Pair G, ∃ a : ∀ i : ℕ, (((forms n M).obj P.alg).X i) ≅ (L[P]).homology i,
      RespectsClasses n M N k P.alg P.V (𝟙 ((fixedAlgebra N k).obj P))
        fun i ω c => (a i).hom ω = c by
    choose a ha using point
    exact fixed_of_pointwise n M N k a ha
  intro P
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · have h0 := closed 0 (by rw [hI, Ideal.span_singleton_eq_bot.mpr rfl]) P
    rw [map_zero] at h0
    obtain ⟨C, hc⟩ := h0
    have lift (i : ℕ) (x : (((forms n M).obj P.alg).X i)) :
        ∃ y, (C i).ρ x = (C i).π (((L[P]).homologyι i).hom y) := by
      refine lift_from_words n M P.alg i (C i).ρ ((C i).π.comp ((L[P]).homologyι i).hom) ?_ x
      intro w
      obtain ⟨z, hz⟩ := lift_word n M N k P _ hc i w
      exact ⟨cocycleClass n M N ((fixedAlgebra N k).obj P) i z, hz⟩
    choose a ha using fun i => comparison_at_zero (L[P]) i (((forms n M).obj P.alg).X i) (C i) (lift i)
    refine ⟨a, ?_⟩
    apply (congrArg (RespectsClasses n M N k P.alg P.V (𝟙 ((fixedAlgebra N k).obj P))) ?_).mp hc
    exact funext fun i => funext fun ω => funext fun c => propext (ha i ω c).symm
  · obtain ⟨C, hc⟩ := closed h hI P
    obtain ⟨e, he⟩ := generic h hh hI P
    obtain ⟨hy, hd⟩ := divisibility_test p M N k hI P (regular_fibre_term N k p M hh hI P) e he C hc
    have hx (i : ℕ) : IsSMulRegular (((forms n M).obj P.alg).X i) (toCoeff n M h) := by
      rw [forms_obj]
      have : Algebra.Smooth (A ⧸ G.I) P.alg.obj := P.alg.property
      exact sw339_37_forms_regular (D ⊗[A ⧸ G.I] P.alg.obj)
        (sw339_37_coeff_regular N p M hh hI) i
    obtain ⟨hu, hv⟩ := prime_divides_power p M N hI
    choose a ha using fun i => lift_iso p M _ hu hv (hx i) (hy i) (e i) (hd i)
    refine ⟨a, ?_⟩
    apply (congrArg (RespectsClasses n M N k P.alg P.V (𝟙 ((fixedAlgebra N k).obj P))) ?_).mp he
    exact funext fun i => funext fun ω => funext fun c => propext (ha i ω c).symm

end

section
open HomologicalComplex
variable (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)
  (M : Submonoid (A ⧸ G.J (primeOrder p).val))
local notation "n" => primeOrder p
local notation "D" => Coeff (primeOrder p) M

private theorem transfer_localization {X Y Z : ModuleCat.{0} D} (e : Y ≅ Z)
    (a : (overInverted p M).obj X ≅ (overInverted p M).obj Y) :
    ∃ b : (overInverted p M).obj X ≅ (overInverted p M).obj Z, ∀ x y,
      b.hom (inverted p M X x) = inverted p M Z (e.hom y) ↔
        a.hom (inverted p M X x) = inverted p M Y y := by
  let d := (overInverted p M).mapIso e
  refine ⟨a ≪≫ d, fun x y => ?_⟩
  have h : d.hom (inverted p M Y y) = inverted p M Z (e.hom y) :=
    ModuleCat.ExtendScalars.map_tmul (invertPrime p M) e.hom 1 y
  rw [← h]
  exact d.toLinearEquiv.injective.eq_iff

private def GenericComparison (P : Pair G) : Prop :=
  ∃ e : ∀ i : ℕ, (overInverted p M).obj (((forms n M).obj P.alg).X i) ≅
        (overInverted p M).obj ((cohomology n M i).obj (fractionNerve N k P)),
    ClassRules n M N k P fun i ω c => (e i).hom (inverted p M _ ω) = inverted p M _ c

private theorem prime_of_charts
    (closed : ∀ (h : A), G.I = Ideal.span {h} → ∀ P : Pair G, SpecialComparison N k p M h P)
    (generic : ∀ (h : A), IsLeftRegular h → G.I = Ideal.span {h} →
      ∀ P : Pair G, GenericComparison N k p M P) :
    ∃ Φ : ∀ i : ℕ, Pair.forget G ⋙ twistedForms n M i ≅ fixedAlgebra N k ⋙ cohomology n M i,
      ∀ (R : SmoothAlg G) (V : GeneratingSet R),
        RespectsClasses n M N k R V (𝟙 _) fun i ω c =>
          (Φ i).hom.app ⟨R,V⟩ (orient n M N i R ω) = c := by
  apply assemble_integral N k p M
  · intro h hI P
    obtain ⟨a, ha⟩ := closed h hI P
    let f := (fibre n M).map (toFixed N k P)
    have : IsIso f := completion_fibre_iso N k P n M
    choose C hc using fun i => transfer_quotient (toCoeff n M h) (asIso f) i
      (((forms n M).obj P.alg).X i) (a i)
    refine ⟨C, complete_rules n M N k P _ ?_⟩
    apply (congrArg (ClassRules n M N k P) ?_).mp ha
    exact funext fun i => funext fun ω => funext fun c => propext (hc i ω c).symm
  · intro h hh hI P
    obtain ⟨a, ha⟩ := generic h hh hI P
    let f := (fibre n M).map (toFixed N k P)
    have : IsIso f := completion_fibre_iso N k P n M
    choose b hb using fun i : ℕ => transfer_localization p M (homologyMapIso (asIso f) i) (a i)
    refine ⟨b, complete_rules n M N k P _ ?_⟩
    apply (congrArg (ClassRules n M N k P) ?_).mp ha
    exact funext fun i => funext fun ω => funext fun c => propext (hb i ω c).symm

end

section

/-- Paper: Complete Theorem II.3.1.3.1, pp. 175–176. Recover the closed comparison
from the inverse Cartier formula degree by degree. -/
private theorem special_chart (N : AllOrders.Normalized G) (k : AllOrders.Choice)
    (p : Nat.Primes) (M : Submonoid (A ⧸ G.J (primeOrder p).val))
    (h : A) (hI : G.I = Ideal.span {h}) (P : Pair G) :
    SpecialComparison N k p M h P := by
  choose e he using cartier_symbols N k p M h P hI
  exact special_of_symbols N k p M h P hI e he

/-- Paper: Complete Lemma II.3.1.2.1, pp. 173–174, and Proposition II.3.2.1.1, p. 177.
The rational calculation on one uncompleted presentation. The only possible
nonunit divisor is the one at the specified order. -/
private theorem rational_chart (N : AllOrders.Normalized G) (k : AllOrders.Choice)
    (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (hk : k = .all ∨ n.val.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : Coeff n M))
    (hd : ∀ m, 1 < m → m ≠ n.val → IsUnit (toCoeff n M (N.d m))) (P : Pair G) :
    ∃ e : ∀ i : ℕ, ((forms n M).obj P.alg).X i ≅
        (cohomology n M i).obj (fractionNerve N k P),
      ClassRules n M N k P (fun i ω c => (e i).hom ω = c) := by
  choose e he using tangent_symbols N k n M P hk hp hd
  exact rational_of_symbols N k n M P hk hp hd e he

private theorem rational_units (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    (hM : rationalDenominators G n ≤ M) (q : Nat.Primes) : IsUnit (q.val : Coeff n M) := by
  have hz := Int.natCast_ne_zero.mpr q.property.ne_zero
  have hq : (q.val : A ⧸ G.J n.val) ∈ M := hM
    ⟨q.val, mem_nonZeroDivisors_of_ne_zero hz, map_natCast _ _⟩
  rw [← map_natCast (algebraMap (A ⧸ G.J n.val) (Coeff n M))]
  exact IsLocalization.map_units _ (⟨_, hq⟩ : M)

private theorem inverted_units (p : Nat.Primes) (M : Submonoid (A ⧸ G.J (primeOrder p).val))
    (hM : primeDenominators G p ≤ M) (q : Nat.Primes) :
    IsUnit (q.val : Coeff (primeOrder p) (withPrime p M)) := by
  have hq : (q.val : A ⧸ G.J (primeOrder p).val) ∈ withPrime p M := by
    by_cases h : p.val = q.val
    · rw [← h]
      exact le_sup_right (a := M) (Submonoid.mem_powers _)
    have hp : (q.val : ℤ) ∈ ADII.Hab.PrimePower.pComplement p := by
      rw [ADII.Hab.PrimePower.mem_pComplement_iff, Int.natCast_dvd_natCast]
      exact fun hd => h ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd)
    exact le_sup_left (b := Submonoid.powers _) (hM ⟨q.val, hp, map_natCast _ _⟩)
  rw [← map_natCast (algebraMap (A ⧸ G.J (primeOrder p).val) (Coeff (primeOrder p) (withPrime p M)))]
  exact IsLocalization.map_units _ (⟨_, hq⟩ : withPrime p M)

private theorem generic_chart (N : AllOrders.Normalized G) (k : AllOrders.Choice)
    (p : Nat.Primes) (M : Submonoid (A ⧸ G.J (primeOrder p).val))
    (hM : primeDenominators G p ≤ M) (hN : UnitsAfterPrime p M N) (P : Pair G) :
    GenericComparison N k p M P := by
  obtain ⟨e, he⟩ := rational_chart N k (primeOrder p) (withPrime p M) (Or.inr p.property)
    (inverted_units p M hM) hN P
  have hg : (invertPrime p M).comp (toCoeff (primeOrder p) M) =
      toCoeff (primeOrder p) (withPrime p M) :=
    RingHom.ext fun x => invertPrime_algebraMap p M (Ideal.Quotient.mk _ x)
  have hf : (invertPrime p M).Flat := by
    let := (invertPrime p M).toAlgebra
    have : IsLocalization.Away (p.val : Coeff (primeOrder p) M)
        (Coeff (primeOrder p) (withPrime p M)) := invertPrime_away p M
    exact RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (Coeff (primeOrder p) (withPrime p M))
        (Submonoid.powers (p.val : Coeff (primeOrder p) M)))
  exact localize_chart (primeOrder p) M (withPrime p M) (invertPrime p M) hg hf N k P e he

end

/-! ### The comparison at a prime -/

section Prime
variable (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)
  (M : Submonoid (A ⧸ G.J (primeOrder p).val))

/-- Paper: Complete Theorem II.3.1.3.1, p. 175, equation (II.3.1.3.1), for the complex of a fixed
generating set. The natural multiplicative isomorphisms `Ω^i_{R_D/D} ⊗_D L^{⊗(−i)} ≅ H^i(C_D)`. In
the basis of `L` given by `t` (the map `orient`) they are given by `θ` on functions, are
multiplicative, and carry the de Rham differential to the Bockstein. No completeness is assumed. -/
theorem hodgeTate_fixed (hG : G.IsICrystalline) (hM : primeDenominators G p ≤ M)
    (hN : UnitsAfterPrime p M N) :
    ∃ Φ : ∀ i : ℕ, Pair.forget G ⋙ twistedForms (primeOrder p) M i ≅
        fixedAlgebra N k ⋙ cohomology (primeOrder p) M i,
      ∀ (R : SmoothAlg G) (V : GeneratingSet R),
        RespectsClasses (primeOrder p) M N k R V (𝟙 _) fun i ω c =>
          (Φ i).hom.app ⟨R, V⟩ (orient (primeOrder p) M N i R ω) = c := by
  -- The comparison uses only the normalization and the two unit hypotheses.
  have _ := hG
  exact prime_of_charts N k p M (special_chart N k p M)
    (fun _ _ _ => generic_chart N k p M hM hN)

/-- Paper: Complete Lemma II.3.1.2.1, p. 173, equation (II.3.1.2.1), for the complex of a fixed
generating set. Over `E = D[1/p]` the maps `θ` and `db ↦ β_t θ(b)` induce an isomorphism of graded
algebras `Ω^*_{R_D/D} ⊗_D E ≅ H^*(C_D) ⊗_D E`. The family is natural in the pair `(R, V)`;
`RespectsClasses` says that it is given by `θ` on functions, is multiplicative, and takes `d` to
`β_t`. The choice `k` is `F` or `F⁺`. -/
theorem bockstein_inverted_fixed (hG : G.IsICrystalline) (hM : primeDenominators G p ≤ M)
    (hN : UnitsAfterPrime p M N) :
    ∃ Φ : ∀ i : ℕ,
      Pair.forget G ⋙ forms (primeOrder p) M ⋙ HomologicalComplex.eval _ _ i ⋙
          overInverted p M ≅
        fixedAlgebra N k ⋙ cohomology (primeOrder p) M i ⋙ overInverted p M,
      ∀ (R : SmoothAlg G) (V : GeneratingSet R),
        RespectsClasses (primeOrder p) M N k R V (𝟙 _) fun i ω c =>
          (Φ i).hom.app ⟨R, V⟩ (inverted p M (((forms (primeOrder p) M).obj R).X i) ω) =
            inverted p M ((cohomology (primeOrder p) M i).obj
              ((fixedAlgebra N k).obj ⟨R, V⟩)) c := by
  -- Localize the integral comparison. The generic calculation used in the paper's
  -- proof of II.3.1.3.1 must therefore be established independently of this corollary.
  obtain ⟨φ, hφ⟩ := hodgeTate_fixed N k p M hG hM hN
  let e (i : ℕ) := Functor.isoWhiskerLeft (Pair.forget G)
    (uht356_orientIso (primeOrder p) M N i) ≪≫ φ i
  refine ⟨fun i => Functor.isoWhiskerRight (e i) (overInverted p M), fun R V => ?_⟩
  exact uht356_invert_classes p M N k R V (fun i => (e i).app ⟨R, V⟩) (hφ R V)

/-- Paper: Complete Lemma II.3.1.2.1, p. 173, equation (II.3.1.2.1), for the colimit over the
generating sets: `Ω^*_{R_D/D} ⊗_D E ≅ H^*(C_D) ⊗_D E`, naturally in `R`, given by the same classes
for every generating set `V`. -/
theorem bockstein_inverted (hG : G.IsICrystalline) (hM : primeDenominators G p ≤ M)
    (hN : UnitsAfterPrime p M N) :
    ∃ Φ : ∀ i : ℕ,
      forms (primeOrder p) M ⋙ HomologicalComplex.eval _ _ i ⋙ overInverted p M ≅
        colimitAlgebra N k ⋙ cohomology (primeOrder p) M i ⋙ overInverted p M,
      ∀ (R : SmoothAlg G) (V : GeneratingSet R),
        RespectsClasses (primeOrder p) M N k R V (toColimit N k R V) fun i ω c =>
          (Φ i).hom.app R (inverted p M (((forms (primeOrder p) M).obj R).X i) ω) =
            inverted p M ((cohomology (primeOrder p) M i).obj
              ((colimitAlgebra N k).obj R)) c := by
  obtain ⟨e, he⟩ := bockstein_inverted_fixed N k p M hG hM hN
  let H (i : ℕ) := cohomology (primeOrder p) M i ⋙ overInverted p M
  have hc (i : ℕ) (R : SmoothAlg G) :
      IsColimit ((H i).mapCocone (colimit.cocone (stages N k R))) := by
    have := generatingSet_filtered R
    exact isColimitOfPreserves (ModuleCat.extendScalars (invertPrime p M))
      (sw339_37_homology_colimit (stages N k R) (primeOrder p) M i)
  choose d hd using fun i => sw339_37_descend_iso N k
    (forms (primeOrder p) M ⋙ HomologicalComplex.eval _ _ i ⋙ overInverted p M)
    (H i) (hc i) (e i)
  refine ⟨d, fun R V => sw339_37_descend_classes (primeOrder p) M N k R
    (fun W i ω c => (e i).hom.app ⟨R, W⟩ (inverted p M (((forms (primeOrder p) M).obj R).X i) ω) =
      inverted p M ((cohomology (primeOrder p) M i).obj ((fixedAlgebra N k).obj ⟨R, W⟩)) c)
    _ (he R) ?_ V⟩
  intro W i ω c
  let u := (cohomology (primeOrder p) M i).map (toColimit N k R W)
  let v := (overInverted p M).map u
  let f : (overInverted p M).obj (((forms (primeOrder p) M).obj R).X i) ⟶ _ :=
    (e i).hom.app ⟨R, W⟩
  let x := inverted p M (((forms (primeOrder p) M).obj R).X i) ω
  let y := inverted p M _ c
  have : IsIso v := (hd i R W).1
  have hi := (ModuleCat.mono_iff_injective v).mp inferInstance
  have hcomp : (d i).hom.app R x = v (f x) :=
    (ConcreteCategory.congr_hom (hd i R W).2 x).trans (ModuleCat.comp_apply f v x)
  have hmap : v y = inverted p M _ (u c) :=
    ModuleCat.ExtendScalars.map_tmul (invertPrime p M) u 1 c
  exact hi.eq_iff.symm.trans (congrArg₂ Eq hcomp.symm hmap).to_iff

/-- Paper: Complete Theorem II.3.1.3.1, p. 175, equation (II.3.1.3.1), for the colimit over the
generating sets: `Ω^i_{R_D/D} ⊗_D L^{⊗(−i)} ≅ H^i(C_D)`, naturally in `R` and multiplicatively.
In the basis given by `t` the Bockstein is the de Rham differential. -/
theorem hodgeTate (hG : G.IsICrystalline) (hM : primeDenominators G p ≤ M)
    (hN : UnitsAfterPrime p M N) :
    ∃ Φ : ∀ i : ℕ, twistedForms (primeOrder p) M i ≅
        colimitAlgebra N k ⋙ cohomology (primeOrder p) M i,
      ∀ (R : SmoothAlg G) (V : GeneratingSet R),
        RespectsClasses (primeOrder p) M N k R V (toColimit N k R V) fun i ω c =>
          (Φ i).hom.app R (orient (primeOrder p) M N i R ω) = c := by
  obtain ⟨e, he⟩ := hodgeTate_fixed N k p M hG hM hN
  have hc (i : ℕ) (R : SmoothAlg G) :
      IsColimit ((cohomology (primeOrder p) M i).mapCocone (colimit.cocone (stages N k R))) := by
    have := generatingSet_filtered R
    exact sw339_37_homology_colimit (stages N k R) (primeOrder p) M i
  choose d hd using fun i => sw339_37_descend_iso N k (twistedForms (primeOrder p) M i)
    (cohomology (primeOrder p) M i) (hc i) (e i)
  refine ⟨d, fun R V => sw339_37_descend_classes (primeOrder p) M N k R
    (fun W i ω c => (e i).hom.app ⟨R, W⟩ (orient (primeOrder p) M N i R ω) = c)
    _ (he R) ?_ V⟩
  intro W i ω c
  let u := (cohomology (primeOrder p) M i).map (toColimit N k R W)
  have : IsIso u := (hd i R W).1
  have hi := (ModuleCat.mono_iff_injective u).mp inferInstance
  rw [(hd i R W).2]
  exact hi.eq_iff.symm

/-- Paper: Complete Theorem II.3.1.3.1 (proof), p. 175. If `I = (h)` with `h` regular, then
multiplication by `h` on `H^i(C_D)` is injective. This is the step which replaces completeness. -/
theorem cohomology_h_regular (hG : G.IsICrystalline) (hM : primeDenominators G p ≤ M)
    (hN : UnitsAfterPrime p M N) {h : A} (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h})
    (C : Pair G) (i : ℕ) :
    IsSMulRegular ((cohomology (primeOrder p) M i).obj ((fixedAlgebra N k).obj C))
      (toCoeff (primeOrder p) M h) := by
  obtain ⟨Φ, -⟩ := hodgeTate_fixed N k p M hG hM hN
  let e := LinearEquiv.ofBijective _ (orient_bijective (primeOrder p) M N i C.alg)
  refine (((Φ i).app C).toLinearEquiv.isSMulRegular_congr _).mp
    ((e.isSMulRegular_congr _).mp ?_)
  rw [forms_obj]
  have : Algebra.Smooth (A ⧸ G.I) C.alg.obj := C.alg.property
  exact sw339_37_forms_regular (Coeff (primeOrder p) M ⊗[A ⧸ G.I] C.alg.obj)
    (sw339_37_coeff_regular N p M hh hI) i

/-- Paper: Complete Theorem II.3.1.3.1, p. 175, last display, for a fixed generating set:
`(Lη_t M) ⊗ᴸ_A D ≃ Ω^•_{R_D/D}`. -/
theorem hodgeTate_decalage_fixed (hG : G.IsICrystalline) (hM : primeDenominators G p ≤ M)
    (hN : UnitsAfterPrime p M N) (C : Pair G) {K : DerivedCategory (ModuleCat.{0} A)}
    (hK : IsLEta (N.d p.val)
      (DerivedCategory.Q.obj ((cochains A).obj ((fixedAlgebra N k).obj C))) K) :
    Nonempty (derivedBaseChange (toCoeff (primeOrder p) M) K ≅ DerivedCategory.Q.obj
      (((forms (primeOrder p) M).obj C.alg).extend ComplexShape.embeddingUpNat)) := by
  obtain ⟨Φ, hΦ⟩ := hodgeTate_fixed N k p M hG hM hN
  exact sw339_37_decalage (primeOrder p) M N ((fixedAlgebra N k).obj C)
    (sw339_37_cochains_regular _ _ (fixed_level_regular (primeOrder p) N k C))
    k C.alg C.V (𝟙 _) (fun i => (Φ i).app C) (hΦ C.alg C.V) hK

/-- Paper: Complete Theorem II.3.1.3.1, p. 175, last display, for the colimit over the generating
sets: `(Lη_t M) ⊗ᴸ_A D ≃ Ω^•_{R_D/D}`. -/
theorem hodgeTate_decalage (hG : G.IsICrystalline) (hM : primeDenominators G p ≤ M)
    (hN : UnitsAfterPrime p M N) (R : SmoothAlg G) {K : DerivedCategory (ModuleCat.{0} A)}
    (hK : IsLEta (N.d p.val)
      (DerivedCategory.Q.obj ((cochains A).obj ((colimitAlgebra N k).obj R))) K) :
    Nonempty (derivedBaseChange (toCoeff (primeOrder p) M) K ≅ DerivedCategory.Q.obj
      (((forms (primeOrder p) M).obj R).extend ComplexShape.embeddingUpNat)) := by
  obtain ⟨Φ, hΦ⟩ := hodgeTate N k p M hG hM hN
  have := generatingSet_filtered R
  obtain ⟨V⟩ := IsFiltered.nonempty (C := GeneratingSet R)
  exact sw339_37_decalage (primeOrder p) M N ((colimitAlgebra N k).obj R)
    (colimit_regular (primeOrder p) N k R) k R V (toColimit N k R V)
    (fun i => (Φ i).app R) (hΦ R V) hK

end Prime

/-! ### The rational comparison at the divisor of order `n` -/

section Rational
variable (N : AllOrders.Normalized G) (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))

/-- Paper: Complete §II.3.2.1, p. 176. The hypothesis that `d_m` is invertible in `E_n` for every
`m > 1` different from `n`. -/
@[expose] def OtherUnits : Prop :=
  ∀ m : ℕ, 1 < m → m ≠ n.val → IsUnit (toCoeff n M (N.d m))

/-- Paper: Complete Proposition II.3.2.1.1, p. 177, equation (II.3.2.1.2). For every order `n > 1`,
composite or not, and every smooth `A₀`-algebra `R`, functorial isomorphisms
`Ω^i_{R_n/E_n} ⊗ L_n^{⊗(−i)} ≅ H^i(C_{H_A}(R; F⁺) ⊗ᴸ_A E_n)`, where `R_n` is formed along the `n`th
Adams operation. In the basis given by `t = d_n` they are given by `θ` on functions, are
multiplicative, and carry the de Rham differential to the Bockstein. The algebra is `F⁺`, with the
fractions of mixed order. -/
theorem rational_hodgeTate (hG : G.IsICrystalline) (hM : rationalDenominators G n ≤ M)
    (hN : OtherUnits N n M) :
    ∃ Φ : ∀ i : ℕ, twistedForms n M i ≅ colimitAlgebra N .all ⋙ cohomology n M i,
      ∀ (R : SmoothAlg G) (V : GeneratingSet R),
        RespectsClasses n M N .all R V (toColimit N .all R V) fun i ω c =>
          (Φ i).hom.app R (orient n M N i R ω) = c := by
  -- On the rational fibre only the denominator assumptions enter the calculation.
  have _ := hG
  choose e he using rational_chart N .all n M (Or.inl rfl) (rational_units n M hM) hN
  choose a ha using fun P => complete_pointwise n M N .all P (e P) (he P)
  exact rational_of_pointwise n M N .all a ha

/-- Paper: Complete Proposition II.3.2.1.1, p. 177, equation (II.3.2.1.3):
`(Lη_t C_{H_A}(R; F⁺)) ⊗ᴸ_A E_n ≃ Ω^•_{R_n/E_n}`. -/
theorem rational_decalage (hG : G.IsICrystalline) (hM : rationalDenominators G n ≤ M)
    (hN : OtherUnits N n M) (R : SmoothAlg G) {K : DerivedCategory (ModuleCat.{0} A)}
    (hK : IsLEta (N.d n.val)
      (DerivedCategory.Q.obj ((cochains A).obj ((colimitAlgebra N .all).obj R))) K) :
    Nonempty (derivedBaseChange (toCoeff n M) K ≅ DerivedCategory.Q.obj
      (((forms n M).obj R).extend ComplexShape.embeddingUpNat)) := by
  obtain ⟨Φ, hΦ⟩ := rational_hodgeTate N n M hG hM hN
  have := generatingSet_filtered R
  obtain ⟨V⟩ := IsFiltered.nonempty (C := GeneratingSet R)
  exact sw339_37_decalage n M N ((colimitAlgebra N .all).obj R)
    (colimit_regular n N .all R) .all R V (toColimit N .all R V)
    (fun i => (Φ i).app R) (hΦ R V) hK

end Rational

end Masullo.PartII.Chapter3.UncompletedHodgeTate
