module

public import Masullo.PartIV.Chapter2.FixedVectorRank
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Masullo.PartIV.Chapter2.HigherDirectImages_Prism_Imports

/-! Complete III.4.4.3.1, pp. 339–340. Relative prism cochains on a finite affine cover.
The diagonal is closed, so the joint coordinates still generate on intersections.
The idempotent components of each finite product give the legs to the twisted fibre. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.DirectImage.Twist
open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII Limits
open scoped TensorProduct Simplicial
open AlgebraicGeometry Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothBSchemes H)
local notation "S" => PowerSeries (𝓞 H)
local notation "D[" x "]" => PowerSeries (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x))
local notation "Rows" U:arg a:arg => Fin (SimplexCategory.len a + 1) → Fin (PrismCover.count U)
local notation "Vars" U:arg a:arg => Fin (SimplexCategory.len a + 1) × Fin (PrismCover.arity U)

section
variable (v : HeightOneSpectrum (𝓞 F)) {ι : Type}
local notation "P" => MvPolynomial ι S
private theorem frac (K : Ideal P) (p : P) (hp : p ∈ K) :
    algebraMap P (adamsEnvelope G K) (MvPolynomial.C (G.divisionFactor v 1)) ∣
      algebraMap P (adamsEnvelope G K) (polyFrobenius G v ι p) := by
  let z := primeFraction G v p
  have hz : z ∈ primeEnvelope G v K := by
    rw [primeEnvelope, Algebra.mem_sInf]
    exact fun E hE => hE.1 p hp
  have hm : includePrimeLoc G v ι z ∈ adamsEnvelope G K :=
    Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, z, hz, rfl⟩)
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  let d : primeDenoms G v ι :=
    ⟨MvPolynomial.C (G.divisionFactor v 1), Submonoid.subset_closure ⟨0, rfl⟩⟩
  let j := includePrimeLoc G v ι
  have he : algebraMap P (Localization (primeDenoms G v ι)) (polyFrobenius G v ι p) =
      algebraMap P _ (d : P) * z := by
    dsimp only [z, primeFraction]
    rw [Localization.mk_eq_mk']
    exact (IsLocalization.mk'_spec' (Localization (primeDenoms G v ι))
      (polyFrobenius G v ι p) d).symm
  have h := congrArg j he
  rw [map_mul, AlgHom.commutes, AlgHom.commutes] at h
  exact h
end

variable {X : ObjectProperty.FullSubcategory (smoothBSchemes H)} (x : PlaceIndex F H) (U : PrismCover X)
    (a : SimplexCategory) (s : Rows U a)
local notation "P" => MvPolynomial (Vars U a) S

def poly : P →+* prismComponent G x U a s :=
  let E := adamsEnvelope G (ι := Vars U a) (PrismCover.ker U a s)
  let I := (idealWH x.w).map (algebraMap S E)
  (algebraMap E (AdicCompletion I E)).comp (algebraMap P E)

private theorem poly_apply (p : P) : poly G x U a s p = prismPolynomial G x U a s p := by rfl

def evalRow : P →+* Γ(X.obj.left, ⨅ j, U.U (s j)) :=
  let W : X.obj.left.Opens := ⨅ j, U.U (s j)
  let u (i : Vars U a) := (X.obj.left.presheaf.map
    (homOfLE (iInf_le (fun j => U.U (s j)) i.1)).op).hom (U.coord (s i.1) i.2)
  MvPolynomial.eval₂Hom ((overSpecBAlgMap (T := X.obj) W).comp PowerSeries.constantCoeff) u

private theorem evalRow_ker : RingHom.ker (evalRow U a s) = U.ker a s := rfl

private theorem twist_dvd (p : P) (hp : p ∈ U.ker a s) :
    poly G x U a s (MvPolynomial.C (G.divisionFactor x.v 1)) ∣
      poly G x U a s (polyFrobenius G x.v _ p) := by
  let E := adamsEnvelope G (ι := Vars U a) (PrismCover.ker U a s)
  let I := (idealWH x.w).map (algebraMap S E)
  exact map_dvd (algebraMap E (AdicCompletion I E)) (frac G x.v _ p hp)

private theorem desc {T : Type} [CommRing T]
    (he : Function.Surjective (evalRow U a s))
    (τ : prismComponent G x U a s →+* T)
    (hτ : τ (poly G x U a s (MvPolynomial.C (G.divisionFactor x.v 1))) = 0) :
    ∃ w : Γ(X.obj.left, ⨅ j, U.U (s j)) →+* T, ∀ p,
      w (evalRow U a s p) = τ (poly G x U a s (polyFrobenius G x.v _ p)) := by
  let f := τ.comp ((poly G x U a s).comp (polyFrobenius G x.v _))
  have h : RingHom.ker (evalRow U a s) ≤ RingHom.ker f := by
    rw [evalRow_ker]
    intro p hp
    have hd := map_dvd τ (twist_dvd G x U a s p hp)
    rw [hτ, zero_dvd_iff] at hd
    exact hd
  exact ⟨RingHom.liftOfSurjective _ he ⟨f,h⟩, fun p =>
    RingHom.congr_fun (RingHom.liftOfSurjective_comp _ he ⟨f,h⟩) p⟩

private theorem scalar_spec {V : X.obj.left.Opens} (hv : IsAffineOpen V) :
    hv.fromSpec ≫ X.obj.hom = Spec.map (CommRingCat.ofHom (overSpecBAlgMap (T := X.obj) V)) := by
  have : IsAffine (specB H) := inferInstanceAs (IsAffine (Spec (CommRingCat.of (𝓞 H))))
  have h := IsAffineOpen.SpecMap_appLE_fromSpec X.obj.hom (isAffineOpen_top (specB H)) hv (fun _ _ => trivial)
  rw [IsAffineOpen.fromSpec_top] at h
  rw [← h, overSpecBAlgMap, CommRingCat.ofHom_hom]
  refine Eq.trans ?_ (Spec.map_comp (Scheme.ΓSpecIso (CommRingCat.of (𝓞 H))).inv
    (X.obj.hom.appLE ⊤ V le_top)).symm
  exact congrArg (Spec.map (X.obj.hom.appLE ⊤ V le_top) ≫ ·)
    (Scheme.isoSpec_Spec_inv (CommRingCat.of (𝓞 H)))

private theorem restrictScalar (T : Over (specB H)) {V' V : T.left.Opens} (h : V' ≤ V) (b : 𝓞 H) :
    (T.left.presheaf.map (homOfLE h).op).hom (overSpecBAlgMap (T := T) V b) =
      overSpecBAlgMap (T := T) V' b := by
  have e := T.hom.appLE_map (U := ⊤) (V := V) le_top (homOfLE h).op
  exact congrArg (fun k ↦ k.hom ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 H))).inv.hom b)) e

private theorem on_vertex (r : Fin (a.len+1)) (p : MvPolynomial (Fin U.arity) (𝓞 H)) :
    (X.obj.left.presheaf.map (homOfLE (iInf_le (fun j => U.U (s j)) r)).op).hom
      (MvPolynomial.eval₂Hom (overSpecBAlgMap (T := X.obj) (U.U (s r))) (U.coord (s r)) p) =
    evalRow U a s (MvPolynomial.rename (fun j => (r,j)) (MvPolynomial.map PowerSeries.C p)) := by
  let f := (X.obj.left.presheaf.map (homOfLE (iInf_le (fun j => U.U (s j)) r)).op).hom
  let b := MvPolynomial.eval₂Hom (overSpecBAlgMap (T := X.obj) (U.U (s r))) (U.coord (s r))
  let h := (MvPolynomial.rename (R := S) (fun j : Fin U.arity => (r,j))).toRingHom.comp
    (MvPolynomial.map PowerSeries.C)
  suffices f.comp b = (evalRow U a s).comp h from RingHom.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro y
    simp only [f, b, h, evalRow, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.map_C, MvPolynomial.rename_C,
      PowerSeries.constantCoeff_C]
    exact restrictScalar X.obj _ _
  · intro i
    simp only [f, b, h, evalRow, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.map_X, MvPolynomial.rename_X]

section Separated
variable {Y : Scheme.{0}}

private theorem surj_spec {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    [IsClosedImmersion (Spec.map (CommRingCat.ofHom f))] : Function.Surjective f := by
  have h := (Spec.map (CommRingCat.ofHom f)).app_surjective ⊤ (isAffineOpen_top _)
  have e := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
  intro z
  obtain ⟨a, ha⟩ := h ((Scheme.ΓSpecIso (CommRingCat.of B)).inv z)
  let i := Scheme.ΓSpecIso (CommRingCat.of A)
  let j := Scheme.ΓSpecIso (CommRingCat.of B)
  refine ⟨i.hom a, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso j.inv).injective
  exact (ConcreteCategory.congr_hom e (i.hom a)).trans
    ((congrArg (Spec.map (CommRingCat.ofHom f)).appTop
      (ConcreteCategory.congr_hom i.hom_inv_id a)).trans ha)

private theorem pair {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : IsAffineOpen (U ⊓ V)) :
    IsPullback (Spec.map (Y.presheaf.map (homOfLE inf_le_left).op))
      (Spec.map (Y.presheaf.map (homOfLE inf_le_right).op)) hU.fromSpec hV.fromSpec := by
  apply (isPullback_opens_inf U V).of_iso h.isoSpec hU.isoSpec hV.isoSpec (Iso.refl Y)
  · rw [← cancel_mono hU.fromSpec]
    simp only [Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec, Scheme.homOfLE_ι]
    rw [hU.map_fromSpec h, IsAffineOpen.isoSpec_hom_fromSpec]
  · rw [← cancel_mono hV.fromSpec]
    simp only [Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec, Scheme.homOfLE_ι]
    rw [hV.map_fromSpec h, IsAffineOpen.isoSpec_hom_fromSpec]
  · simp
  · simp

private theorem closed [Y.IsSeparated] {A B W T : Scheme.{0}}
    {f : W ⟶ A} {g : W ⟶ B} {p : A ⟶ Y} {q : B ⟶ Y}
    (h : IsPullback f g p q) (u : W ⟶ T) [IsAffine T] (v : T ⟶ A) (w : T ⟶ B)
    (hv : u ≫ v = f) (hw : u ≫ w = g) : IsClosedImmersion u := by
  let d := pullback.mapDesc p q (terminal.from Y)
  let e := pullback.lift v w (show v ≫ p ≫ terminal.from Y = w ≫ q ≫ terminal.from Y from
    terminal.hom_ext _ _)
  have he : u ≫ e = h.isoPullback.hom ≫ d := by
    apply pullback.hom_ext <;> simp [e, d, hv, hw]
  have : IsClosedImmersion (u ≫ e) := he.symm ▸ inferInstanceAs (IsClosedImmersion (h.isoPullback.hom ≫ d))
  exact IsClosedImmersion.of_comp u e

private theorem contain [Y.IsSeparated] {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (B : Subring Γ(Y, U ⊓ V))
    (hu : ∀ z, (Y.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom z ∈ B)
    (hv : ∀ z, (Y.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom z ∈ B) :
    ∀ z, z ∈ B := by
  let i := Spec.map (CommRingCat.ofHom B.subtype)
  let v := Spec.map (CommRingCat.ofHom
    ((Y.presheaf.map (homOfLE inf_le_left).op).hom.codRestrict B hu))
  let w := Spec.map (CommRingCat.ofHom
    ((Y.presheaf.map (homOfLE inf_le_right).op).hom.codRestrict B hv))
  have h := closed (pair hU hV (hU.inf hV)) i v w (Spec.map_comp _ _).symm (Spec.map_comp _ _).symm
  intro z
  obtain ⟨z,rfl⟩ := surj_spec B.subtype z
  exact z.property

private theorem restr_trans {W U V : Y.Opens} (h : W ≤ U) (k : U ≤ V) (z : Γ(Y,V)) :
    (Y.presheaf.map (homOfLE h).op).hom ((Y.presheaf.map (homOfLE k).op).hom z) =
    (Y.presheaf.map (homOfLE (h.trans k)).op).hom z :=
  ConcreteCategory.congr_hom (Y.presheaf.map_comp (homOfLE k).op (homOfLE h).op).symm z

private theorem contain_all [Y.IsSeparated] {ι : Type} [Finite ι] [Nonempty ι] (A : ι → Y.Opens)
    (hA : ∀ i, IsAffineOpen (A i)) (B : Subring Γ(Y, ⨅ i, A i))
    (h : ∀ i z, (Y.presheaf.map (homOfLE (iInf_le A i)).op).hom z ∈ B) : ∀ z, z ∈ B := by
  let W := ⨅ i, A i
  let T : Set Y.Opens := { V | IsAffineOpen V ∧ ∃ h : W ≤ V,
    ∀ z, (Y.presheaf.map (homOfLE h).op).hom z ∈ B }
  have hs : InfClosed T := by
    rintro U ⟨hU, r, hr⟩ V ⟨hV, t, ht⟩
    let p := le_inf r t
    refine ⟨hU.inf hV, p, ?_⟩
    apply contain hU hV (B.comap (Y.presheaf.map (homOfLE p).op).hom)
    · intro z
      rw [Subring.mem_comap, restr_trans]
      exact hr z
    · intro z
      rw [Subring.mem_comap, restr_trans]
      exact ht z
  obtain ⟨_, e, he⟩ := show W ∈ T from hs.iInf_mem_of_nonempty fun i => ⟨hA i, iInf_le A i, h i⟩
  intro z
  have hx := he z
  rwa [show (homOfLE e).op = 𝟙 _ from rfl, Y.presheaf.map_id, CommRingCat.hom_id] at hx
end Separated

private theorem onto [X.obj.left.IsSeparated] : Function.Surjective (evalRow U a s) := by
  apply contain_all (fun i => U.U (s i)) (fun i => U.affine (s i)) (evalRow U a s).range
  intro i z
  obtain ⟨p,rfl⟩ := U.onto (s i) z
  exact ⟨_, (on_vertex U a s i p).symm⟩

local notation "π₀" => (PowerSeries.C (LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
        (canonicalLocalUniformizer (PlaceIndex.v x))) : D[x])

structure RowData where
  base : D[x] →+* prismComponent G x U a s
  scalar (b : S) : base (localDiscMap x.w b) = prismPolynomial G x U a s (MvPolynomial.C b)
  flat : base.Flat
  complete : IsAdicComplete
    ((Ideal.span {π₀, G.localDivisionFactor x.v x.w 1}).map base) (prismComponent G x U a s)
  reg : IsSMulRegular (prismComponent G x U a s) (base PowerSeries.X)
  div : ∀ z, base PowerSeries.X ∣ base π₀*z → base PowerSeries.X ∣ z
  maximal : IsAdicComplete ((Ideal.comap PowerSeries.constantCoeff
    (IsLocalRing.maximalIdeal (x.w.adicCompletionIntegers H))).map base) (prismComponent G x U a s)
  red : prismComponent G x U a s →+* crisComponent G x U a s
  surj : Function.Surjective red
  ker : RingHom.ker red = Ideal.span {base PowerSeries.X}
  reduction (p : P) : red (prismPolynomial G x U a s p) = crisPolynomial G x U a s p

private theorem row_of_special
    (hi : Function.Injective (specialFibreToRat G (U.ker a s)))
    (hs : Set.range (specialFibreToRat G (U.ker a s)) =
      (ramifiedPDEnvelope G (specialFibreIdeal (U.ker a s)) : Set _)) :
    Nonempty (RowData G x U a s) := by
  let K := U.ker a s
  let A := adamsEnvelope G K
  let B := ramifiedPDEnvelope G (specialFibreIdeal K)
  let i := algebraMap S A
  let I := (idealWH x.w).map i
  obtain ⟨u,hu⟩ := Disc.exists_disc x.w i
  obtain ⟨hr,q,hq,hk,hp⟩ := Adic.completed_pd G x.w K hi hs
  have huc := Disc.complete_disc x.w i u hu
  have hX : u PowerSeries.X = AdicCompletion.of I A (i PowerSeries.X) :=
    (congrArg u (PowerSeries.map_X (algebraMap (𝓞 H) (x.w.adicCompletionIntegers H))).symm).trans (hu _)
  have hh : RingHom.ker q = Ideal.span {u PowerSeries.X} := by rw [hX]; exact hk
  have hdiv : ∀ z, u PowerSeries.X ∣ u π₀*z → u PowerSeries.X ∣ z := by
    obtain ⟨r,hr',hm,n,hn⟩ := Disc.class_gen x.w
    have hrq : IsSMulRegular (AdicCompletion (x.w.asIdeal.map (algebraMap (𝓞 H) B)) B)
        (q (u (PowerSeries.C (algebraMap (𝓞 H) (x.w.adicCompletionIntegers H) r)))) := by
      rw [← PowerSeries.map_C, show PowerSeries.map (algebraMap (𝓞 H)
        (x.w.adicCompletionIntegers H)) = localDiscMap x.w from rfl, hu,
        show q (AdicCompletion.of I A (i (PowerSeries.C r))) = AdicCompletion.of
          (x.w.asIdeal.map (algebraMap (𝓞 H) B)) B (algebraMap (𝓞 H) B r)
            from hp (MvPolynomial.C (PowerSeries.C r))]
      refine Disc.reg_complete _ _ n ?_ (Adic.reg_pd G K r hr')
      rw [← Ideal.map_pow, hn, Ideal.map_span,Set.image_singleton]
    rw [← localUniformizer_span_eq_maximalIdeal (canonicalLocalGround g x.liesOver) _
      (canonicalLocalUniformizer_irreducible x.v),Ideal.mem_span_singleton] at hm
    obtain ⟨y,hy⟩ := hm
    intro z hz
    rw [← Ideal.mem_span_singleton,← hh,RingHom.mem_ker] at hz ⊢
    apply hrq
    simp only [smul_eq_mul]
    rw [hy,map_mul,map_mul,map_mul,mul_zero,mul_right_comm,← map_mul,hz,zero_mul]
  have hreg : IsSMulRegular (AdicCompletion I A) (u PowerSeries.X) := by rw [hX]; exact hr
  refine ⟨⟨u,hu,?_,?_,hreg,hdiv,huc,q,hq,hh,hp⟩⟩
  · apply Disc.adic_flat (B := B) x.w u huc _ q hq hh _ (Adic.reg_pd G K)
    · rw [hX]; exact hr
    · intro b
      rw [← PowerSeries.map_C, show PowerSeries.map (algebraMap (𝓞 H)
        (x.w.adicCompletionIntegers H)) = localDiscMap x.w from rfl, hu]
      exact hp (MvPolynomial.C (PowerSeries.C b))
  · exact Disc.complete_smaller _ _
      (Ideal.map_mono (Disc.span_le x.w G x.v x.liesOver))
      (Ideal.FG.map (IsNoetherian.noetherian _) u) huc

private theorem row [X.obj.left.IsSeparated] : Nonempty (RowData G x U a s) := by
  let W := ⨅ j, U.U (s j)
  have hW : IsAffineOpen W := IsAffineOpen.iInf (fun j => U.affine (s j))
  let f := overSpecBAlgMap (T := X.obj) W
  let := f.toAlgebra
  have hSmooth : AlgebraicGeometry.Smooth (Spec.map (CommRingCat.ofHom f)) := by
    rw [← scalar_spec (X := X) hW]
    have : AlgebraicGeometry.Smooth X.obj.hom := X.property
    have : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
    have h1 : AlgebraicGeometry.Smooth hW.fromSpec := by infer_instance
    exact MorphismProperty.comp_mem _ _ _ h1 (show AlgebraicGeometry.Smooth X.obj.hom from X.property)
  have hR : Algebra.Smooth (𝓞 H) Γ(X.obj.left, W) :=
    RingHom.Smooth.toAlgebra (HasRingHomProperty.Spec_iff.mp hSmooth)
  let u (i : Vars U a) := (X.obj.left.presheaf.map
    (homOfLE (iInf_le (fun j => U.U (s j)) i.1)).op).hom (U.coord (s i.1) i.2)
  have hu : Function.Surjective (presentationMap H u) := onto U a s
  exact row_of_special G x U a s (specialFibreToRat_injective G hR u hu)
    (specialFibreToRat_range G hR u hu)

local notation "φ₀" => IntegralModel.localFrobenius G (canonicalLocalGround g (PlaceIndex.liesOver x))
local notation "𝔪₀" => Ideal.comap (PowerSeries.constantCoeff (R := HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x)))
  (IsLocalRing.maximalIdeal (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x)))

private theorem oper (L : RowData G x U a s) :
    ∃ F : prismComponent G x U a s →+* prismComponent G x U a s,
      (∀ p : P, F (prismPolynomial G x U a s p) =
          prismPolynomial G x U a s (polyFrobenius G x.v _ p)) ∧
      (∀ d, F (L.base d) = L.base (φ₀ d)) ∧
      (∀ z, F z - z ^ x.v.asIdeal.absNorm ∈ Ideal.span {L.base π₀}) := by
  refine Lift.phi G x (U.ker a s) L.base (fun r => (L.scalar r).symm)
    L.maximal ?_ L.reg L.div
  have hi : Ideal.span {L.base PowerSeries.X} ≤ (𝔪₀).map L.base := by
    rw [Ideal.span_singleton_le_iff_mem]
    apply Ideal.mem_map_of_mem
    rw [Ideal.mem_comap,PowerSeries.constantCoeff_X]
    exact Ideal.zero_mem _
  exact Disc.complete_smaller _ _ hi (Submodule.fg_span_singleton _) L.maximal

private theorem ext_base {B : Type} [CommRing B] (L : RowData G x U a s)
    (d : D[x] →+* B) (hc : IsAdicComplete ((𝔪₀).map d) B) (hf : d.Flat)
    (u v : prismComponent G x U a s →+* B)
    (hu : ∀ r, u (L.base r) = d r) (hv : ∀ r, v (L.base r) = d r)
    (he : ∀ p : P, u (prismPolynomial G x U a s p) = v (prismPolynomial G x U a s p)) :
    u = v :=
  Lift.ext_h G x (U.ker a s) L.base (fun r => (L.scalar r).symm) d hc
    (Lift.reg_d G x d hf) u v hu hv he

private theorem ext_phi {B : Type} [CommRing B] (L : RowData G x U a s)
    (d : D[x] →+* B) (hc : IsAdicComplete ((𝔪₀).map d) B) (hf : d.Flat)
    (u v : prismComponent G x U a s →+* B)
    (hu : ∀ r, u (L.base r) = d (φ₀ r)) (hv : ∀ r, v (L.base r) = d (φ₀ r))
    (he : ∀ p : P, u (prismPolynomial G x U a s p) = v (prismPolynomial G x U a s p)) :
    u = v := by
  apply Lift.ext_phi G x (U.ker a s) L.base (fun r => (L.scalar r).symm) d _ hf u v hu hv he
  rw [← Ideal.map_map]
  exact Disc.complete_smaller _ _ (Ideal.map_mono (Lift.phi_max G x))
    (Ideal.FG.map (IsNoetherian.noetherian _) _) hc

private theorem substitute {a b : SimplexCategory} (f : a ⟶ b) (s : Rows U b)
    (h : (U.ker a (s ∘ f.toOrderHom)).map
      (MvPolynomial.rename (fun i => (f.toOrderHom i.1, i.2))).toRingHom ≤ U.ker b s)
    (L : RowData G x U a (s ∘ f.toOrderHom)) (N : RowData G x U b s) :
    ∃ u : prismComponent G x U a (s ∘ f.toOrderHom) →+* prismComponent G x U b s,
      (∀ p, u (prismPolynomial G x U a (s ∘ f.toOrderHom) p) =
        prismPolynomial G x U b s (MvPolynomial.rename (fun i => (f.toOrderHom i.1, i.2)) p)) ∧
      ∀ d, u (L.base d) = N.base d :=
  Lift.rename G x _ _ _ h L.base N.base (fun r => (L.scalar r).symm)
    (fun r => (N.scalar r).symm) N.maximal

section Glue
variable {ι : Type} [Finite ι] {A : Type} [CommRing A]

private theorem split_points (C : ι → CommRingCat.{0}) (q : ∀ i, A →+* C i)
    (h : Function.Bijective (RingHom.pi q)) (Y : Scheme.{0}) :
    Function.Bijective (fun f : Spec (CommRingCat.of A) ⟶ Y =>
      fun i => Spec.map (CommRingCat.ofHom (q i)) ≫ f) := by
  let e := (RingEquiv.ofBijective (RingHom.pi q) h).toCommRingCatIso
  let m := sigmaSpec C ≫ Spec.map e.hom
  have hm (i) : Sigma.ι _ i ≫ m = Spec.map (CommRingCat.ofHom (q i)) := by
    dsimp only [m]
    rw [ι_sigmaSpec_assoc, ← Spec.map_comp]
    rfl
  constructor
  · intro f g hfg
    apply (cancel_epi m).mp
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc _ m f, ← Category.assoc _ m g, hm]
    exact congrFun hfg i
  · intro f
    refine ⟨inv m ≫ Sigma.desc f, funext fun i => ?_⟩
    dsimp only
    rw [← hm, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]

private theorem pieces (C : ι → CommRingCat.{0}) (e : A ≃+* ∀ i, C i) (J : Ideal A) :
    ∃ (T : ι → CommRingCat.{0}) (q : ∀ i, A ⧸ J →+* T i),
      Function.Bijective (RingHom.pi q) ∧
      (∀ i z, e z i = 0 → q i (Ideal.Quotient.mk J z) = 0) ∧
      (∀ i {R : Type} [CommRing R] (ρ : A ⧸ J →+* R),
        (∀ z, e z i = 0 → ρ (Ideal.Quotient.mk J z) = 0) →
        ∃ φ : T i →+* R, ρ = φ.comp (q i)) := by
  classical
  let _ := Fintype.ofFinite ι
  let b (i : ι) : A := e.symm (Pi.single i 1)
  let p := Ideal.Quotient.mk J
  let I (i) := Ideal.span {1 - p (b i)}
  have hb (i) (z : A) (hz : e z i = 0) : b i * z = 0 := by
    apply e.injective
    simp only [b, map_mul, RingEquiv.apply_symm_apply, map_zero]
    ext k
    by_cases hk : k = i
    · subst k
      rw [Pi.mul_apply, hz, mul_zero, Pi.zero_apply]
    · simp [Pi.single_eq_of_ne hk]
  have mem (i) (z : A) (hz : e z i = 0) : p z ∈ I i := by
    apply Ideal.mem_span_singleton.mpr
    exact ⟨p z, by rw [sub_mul, one_mul, ← map_mul, hb i z hz, map_zero, sub_zero]⟩
  have hc : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    refine Ideal.isCoprime_iff_exists.mpr ⟨_, Ideal.mem_span_singleton_self _, p (b i), ?_,
      sub_add_cancel _ _⟩
    exact mem j _ (by simp [b, Pi.single_eq_of_ne hij.symm])
  let T := fun i => CommRingCat.of ((A ⧸ J) ⧸ I i)
  let q (i) := Ideal.Quotient.mk (I i)
  refine ⟨T,q, ⟨?_, ?_⟩, fun i z hz => Ideal.Quotient.eq_zero_iff_mem.mpr (mem i z hz), ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot, Ideal.ker_Pi_Quotient_mk]
    apply le_bot_iff.mp
    intro z hz
    rw [Ideal.mem_iInf] at hz
    have he : ∑ i, b i = 1 := by
      apply e.injective
      rw [map_sum, map_one]
      ext j
      rw [Finset.sum_apply, Fintype.sum_eq_single j]
      · simp [b]
      · exact fun i hi => by simp [b, Pi.single_eq_of_ne hi.symm]
    have he' : ∑ i, p (b i) = 1 := by rw [← map_sum, he, map_one]
    change z = 0
    calc
      z = (∑ i, p (b i)) * z := by rw [he', one_mul]
      _ = 0 := by
        rw [Finset.sum_mul]
        apply Finset.sum_eq_zero
        intro i _
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hz i)
        rw [hu, ← mul_assoc, mul_sub, mul_one, ← map_mul,
          show b i * b i = b i by
            apply e.injective
            ext j
            by_cases hj : j = i
            · subst j; simp [b]
            · simp [b, Pi.single_eq_of_ne hj],
          sub_self, zero_mul]
  · intro y
    obtain ⟨x,hx⟩ := Ideal.pi_quotient_surjective hc y
    exact ⟨x, funext hx⟩
  · intro i R _ ρ hρ
    have h : I i ≤ RingHom.ker ρ := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      have hv := hρ (1 - b i) (by simp [b])
      rw [map_sub, map_one] at hv
      exact hv
    exact ⟨Ideal.Quotient.lift (I i) ρ (fun x hx => h hx), rfl⟩

end Glue

section
variable {R : SimplexCategory ⥤ CommAlgCat.{0} (PowerSeries (x.w.adicCompletionIntegers H))} {φ : ∀ a, R.obj a →+* R.obj a}
    (L : PrismCharts G x U R φ)

private theorem chart_onto : Function.Surjective (fun z => L.chart a z s) :=
  (Function.surjective_eval s).comp (L.chart a).surjective

private theorem chart_factor (n : ℕ) {T : Type} [CommRing T]
    (ρ : R.obj a ⧸ ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) →+* T) (hρ : ∀ z, L.chart a z s = 0 →
      ρ (Ideal.Quotient.mk ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) z) = 0) :
    ∃ τ : prismComponent G x U a s →+* T,
      (∀ z, τ (L.chart a z s) = ρ (Ideal.Quotient.mk ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) z)) ∧
      τ (poly G x U a s (MvPolynomial.C (G.divisionFactor x.v 1))) = 0 := by
  let v : R.obj a →+* prismComponent G x U a s :=
    (Pi.evalRingHom _ s).comp (L.chart a).toRingHom
  have hv : Function.Surjective v := chart_onto G x U a s L
  let q := Ideal.Quotient.mk ((twistIdeal G x n).map (algebraMap D[x] (R.obj a)))
  let w : {k : R.obj a →+* T // RingHom.ker v ≤ RingHom.ker k} :=
    ⟨ρ.comp q, fun {z} hz => hρ z hz⟩
  let τ := RingHom.liftOfSurjective v hv w
  have he (z) : τ (L.chart a z s) = ρ (q z) :=
    RingHom.congr_fun (RingHom.liftOfSurjective_comp _ hv w) z
  refine ⟨τ, he, ?_⟩
  rw [poly_apply, ← L.scalar a s, he]
  have hz : q (algebraMap D[x] (R.obj a) (G.localDivisionFactor x.v x.w 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _
      (Ideal.subset_span (Set.mem_insert _ _)))
  rw [show localDiscMap x.w (G.divisionFactor x.v 1) = G.localDivisionFactor x.v x.w 1 by rfl,
    hz, map_zero]

def point (n : ℕ) {T : Type} [CommRing T] (ρ : R.obj a ⧸ ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) →+* T)
    (f : Spec (CommRingCat.of T) ⟶ X.obj.left) : Prop :=
  ∀ (r : Fin (a.len+1)), ∃ u : Γ(X.obj.left, U.U (s r)) →+* T,
    f = Spec.map (CommRingCat.ofHom u) ≫ (U.affine (s r)).fromSpec ∧
    (∀ b, u (overSpecBAlgMap (T := X.obj) (U.U (s r)) b) =
      ρ (Ideal.Quotient.mk ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) (algebraMap D[x] _
        (localDiscMap x.w (PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal x.v)) b)))))) ∧
    ∀ j z, L.chart a z s = prismPolynomial G x U a s (MvPolynomial.X (r, j)) →
      u (U.coord (s r) j) = ρ (Ideal.Quotient.mk ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) z) ^ x.v.asIdeal.absNorm

private theorem exists_point [X.obj.left.IsSeparated] (n : ℕ) {T : Type} [CommRing T]
    (ρ : R.obj a ⧸ ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) →+* T) (hρ : ∀ z, L.chart a z s = 0 →
      ρ (Ideal.Quotient.mk ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) z) = 0) :
    ∃ f, point G x U a s L n ρ f := by
  obtain ⟨τ, hτ, hz⟩ := chart_factor G x U a s L n ρ hρ
  obtain ⟨w,hw⟩ := desc G x U a s (onto U a s) τ hz
  let W := ⨅ j, U.U (s j)
  have hW : IsAffineOpen W := IsAffineOpen.iInf fun j => U.affine (s j)
  refine ⟨Spec.map (CommRingCat.ofHom w) ≫ hW.fromSpec, fun r => ?_⟩
  let p := iInf_le (fun j => U.U (s j)) r
  let i := X.obj.left.presheaf.map (homOfLE p).op
  refine ⟨w.comp i.hom, ?_, ?_, ?_⟩
  · have e : CommRingCat.ofHom (w.comp i.hom) = i ≫ CommRingCat.ofHom w := rfl
    rw [e, Spec.map_comp, Category.assoc, (U.affine (s r)).map_fromSpec hW]
  · intro b
    have h := hw (MvPolynomial.C (PowerSeries.C b))
    simp only [evalRow, polyFrobenius, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      PowerSeries.constantCoeff_C, G.globalFrobenius_C] at h
    change w ((X.obj.left.presheaf.map (homOfLE p).op).hom _) = _
    rw [restrictScalar X.obj, h, poly_apply, ← L.scalar a s, hτ]
  · intro j z hj
    have h := hw (MvPolynomial.X (r,j))
    simp only [evalRow, polyFrobenius, MvPolynomial.eval₂Hom_X', map_pow] at h
    rw [poly_apply, ← hj, hτ] at h
    exact h

private theorem point_comp (n : ℕ) {T B : Type} [CommRing T] [CommRing B]
    (ρ : R.obj a ⧸ ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) →+* T) (f : Spec (CommRingCat.of T) ⟶ X.obj.left)
    (hf : point G x U a s L n ρ f) (v : T →+* B) :
    point G x U a s L n (v.comp ρ) (Spec.map (CommRingCat.ofHom v) ≫ f) := by
  intro r
  obtain ⟨u, hu, hb, hc⟩ := hf r
  refine ⟨v.comp u, ?_, fun b => congrArg v (hb b), fun j z hz => ?_⟩
  · rw [hu, ← Category.assoc, ← Spec.map_comp]
    rfl
  · exact (congrArg v (hc j z hz)).trans (map_pow _ _ _)

def leg (n : ℕ) (f : Spec (CommRingCat.of (R.obj a ⧸ ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))))) ⟶ X.obj.left) : Prop :=
  ∀ (s : Rows U a) {T : Type} [CommRing T] (ρ : R.obj a ⧸ ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) →+* T),
    (∀ z, L.chart a z s = 0 → ρ (Ideal.Quotient.mk ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) z) = 0) →
      point G x U a s L n ρ (Spec.map (CommRingCat.ofHom ρ) ≫ f)

private theorem exists_leg [X.obj.left.IsSeparated] (n : ℕ) : ∃ f, leg G x U a L n f := by
  obtain ⟨T,q,h,hh,hf⟩ := pieces (prismComponent G x U a) (L.chart a) ((twistIdeal G x n).map (algebraMap D[x] (R.obj a)))
  choose p hp using fun s => exists_point G x U a s L n (q s) (hh s)
  obtain ⟨f,hf'⟩ := (split_points T q h X.obj.left).surjective p
  refine ⟨f, fun s B _ ρ hρ => ?_⟩
  obtain ⟨v,rfl⟩ := hf s ρ hρ
  have e : CommRingCat.ofHom (v.comp (q s)) = CommRingCat.ofHom (q s) ≫ CommRingCat.ofHom v := rfl
  have e' : Spec.map (CommRingCat.ofHom (q s)) ≫ f = p s := congrFun hf' s
  rw [e, Spec.map_comp, Category.assoc, e']
  exact point_comp G x U a s L n (q s) (p s) (hp s) v

include L in
private theorem leg_ext (n : ℕ) {Y : Scheme.{0}} (f g : Spec (CommRingCat.of (R.obj a ⧸ ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))))) ⟶ Y)
    (h : ∀ (s : Rows U a) {T : Type} [CommRing T] (ρ : R.obj a ⧸ ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) →+* T),
      (∀ z, L.chart a z s = 0 → ρ (Ideal.Quotient.mk ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) z) = 0) →
      Spec.map (CommRingCat.ofHom ρ) ≫ f = Spec.map (CommRingCat.ofHom ρ) ≫ g) : f = g := by
  obtain ⟨T,q,hq,hh,-⟩ := pieces (prismComponent G x U a) (L.chart a) ((twistIdeal G x n).map (algebraMap D[x] (R.obj a)))
  exact (split_points T q hq Y).injective (funext fun s => h s (q s) (hh s))

private theorem vertex_ext (i : Fin U.count) {T : Type} [CommRing T]
    (u v : Γ(X.obj.left, U.U i) →+* T)
    (hb : ∀ b, u (overSpecBAlgMap (T := X.obj) (U.U i) b) =
       v (overSpecBAlgMap (T := X.obj) (U.U i) b))
    (hc : ∀ j, u (U.coord i j) = v (U.coord i j)) : u = v := by
  let e := MvPolynomial.eval₂Hom (overSpecBAlgMap (T := X.obj) (U.U i)) (U.coord i)
  have he : u.comp e = v.comp e := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [e, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, hb]
    · intro j
      simp only [e, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hc]
  exact RingHom.ext fun z => by
    obtain ⟨p,rfl⟩ := U.onto i z
    exact RingHom.congr_fun he p

private theorem leg_natural {a b : SimplexCategory} (f : a ⟶ b) {m n : ℕ} (h : n ≤ m)
    {p : Spec (CommRingCat.of (R.obj a ⧸ (twistIdeal G x m).map (algebraMap D[x] (R.obj a)))) ⟶ X.obj.left}
    {p' : Spec (CommRingCat.of (R.obj b ⧸ (twistIdeal G x n).map (algebraMap D[x] (R.obj b)))) ⟶ X.obj.left}
    (hp : leg G x U a L m p) (hp' : leg G x U b L n p') :
    let q := Ideal.quotientMap _ (R.map f).hom.toRingHom (twistIdeal_map G x (R.map f) h)
    Spec.map (CommRingCat.ofHom q) ≫ p = p' := by
  intro q
  apply leg_ext G x U b L n
  intro s T _ ρ hρ
  let v := ρ.comp q
  let t := s ∘ f.toOrderHom
  have hv (z) : L.chart a z t = 0 → v (Ideal.Quotient.mk _ z) = 0 := by
    intro hz
    apply hρ (R.map f z)
    have h0 := L.rename f s z 0 (hz.trans ((poly_apply G x U a t 0).symm.trans (map_zero _)).symm)
    rw [map_zero, ← poly_apply, map_zero] at h0
    exact h0
  obtain ⟨u, hu, hb, hc⟩ := hp t v hv 0
  obtain ⟨w, hw, hb', hc'⟩ := hp' s ρ hρ (f.toOrderHom 0)
  have he : u = w := by
    apply vertex_ext U (t 0)
    · intro d
      erw [hb, hb']
      dsimp only [v,q]
      rw [RingHom.comp_apply, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, AlgHom.commutes]
    · intro j
      obtain ⟨z,hz⟩ := chart_onto G x U a t L (prismPolynomial G x U a t (MvPolynomial.X (0,j)))
      have h1 := L.rename f s z (MvPolynomial.X (0,j)) hz
      rw [MvPolynomial.rename_X] at h1
      exact (hc j z hz).trans (hc' j (R.map f z) h1).symm
  rw [← Category.assoc, ← Spec.map_comp, hw]
  exact hu.trans (by rw [he])

private theorem leg_base (n : ℕ)
    {p : Spec (CommRingCat.of (R.obj a ⧸ (twistIdeal G x n).map (algebraMap D[x] (R.obj a)))) ⟶ X.obj.left}
    (hp : leg G x U a L n p) :
    let I := twistIdeal G x n
    let i := algebraMap D[x] (R.obj a)
    let u := Ideal.quotientMap (I := I) (I.map i) i Ideal.le_comap_map
    p ≫ X.obj.hom = Spec.map (CommRingCat.ofHom u) ≫ Spec.map (CommRingCat.ofHom (twistBase G x n)) := by
  intro I i u
  apply leg_ext G x U a L n
  intro s T _ ρ hρ
  obtain ⟨v, hv, hb, -⟩ := hp s ρ hρ 0
  have he : (CommRingCat.ofHom (overSpecBAlgMap (T := X.obj) (U.U (s 0)))) ≫
      CommRingCat.ofHom v =
      CommRingCat.ofHom (twistBase G x n) ≫ CommRingCat.ofHom u ≫ CommRingCat.ofHom ρ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change v (overSpecBAlgMap (T := X.obj) (U.U (s 0)) b) = ρ (u (twistBase G x n b))
    rw [hb]
    simp only [u, twistBase, RingHom.comp_apply, localDiscMap, PowerSeries.map_C]
    rfl
  rw [← Category.assoc, hv, Category.assoc, scalar_spec (X := X)]
  have hh := congrArg Spec.map he
  rw [Spec.map_comp, Spec.map_comp, Spec.map_comp, Category.assoc] at hh
  exact hh

include L in
private theorem make_model [X.obj.left.IsSeparated]
    (flat : ∀ a, Module.Flat D[x] (R.obj a))
    (complete : ∀ a, IsAdicComplete
      ((Ideal.span {(PowerSeries.C ((canonicalLocalGround g x.liesOver).intMap
          (canonicalLocalUniformizer x.v)) : D[x]), G.localDivisionFactor x.v x.w 1}).map
        (algebraMap D[x] (R.obj a))) (R.obj a))
    (overBase : ∀ a d, φ a (algebraMap D[x] _ d) =
      algebraMap D[x] _ (G.localFrobenius (canonicalLocalGround g x.liesOver) d))
    (liftQ : ∀ a z, φ a z - z ^ x.v.asIdeal.absNorm ∈
      Ideal.span {algebraMap D[x] (R.obj a) (PowerSeries.C
        ((canonicalLocalGround g x.liesOver).intMap (canonicalLocalUniformizer x.v)))})
    (natural : ∀ {a b} (f : a ⟶ b) z, R.map f (φ a z) = φ b (R.map f z)) :
    ∃ M : RelativePrismModel G X x, M.rings = R ∧ HEq M.frob φ := by
  choose p hp using fun a n => exists_leg G x U a L n
  let u (a : SimplexCategory) (n : ℕ) := Ideal.quotientMap (I := twistIdeal G x n)
    ((twistIdeal G x n).map (algebraMap D[x] (R.obj a))) (algebraMap D[x] (R.obj a)) Ideal.le_comap_map
  let v (a : SimplexCategory) (n : ℕ) :
      Spec (CommRingCat.of (R.obj a ⧸ (twistIdeal G x n).map (algebraMap D[x] (R.obj a)))) ⟶
        twistedDivisionLevel G x X n :=
    pullback.lift (p a n) (Spec.map (CommRingCat.ofHom (u a n))) (leg_base G x U a L n (hp a n))
  have hv (a n) : v a n ≫ pullback.fst X.obj.hom (Scheme.Spec.map
      (CommRingCat.ofHom (twistBase G x n)).op) = p a n := pullback.lift_fst _ _ _
  let M : RelativePrismModel G X x :=
    { rings := R, flat := flat, complete := complete, frob := φ
      overBase := overBase, liftQ := liftQ, natural := natural, cover := U, charts := L
      overTwist := v
      overBaseTwist := fun _ _ => pullback.lift_snd _ _ _
      twistNatural := by
        intro a b f m n h q
        rw [hv,hv]
        exact leg_natural G x U L f h (hp a m) (hp b n)
      twistCoordinates := by
        intro i n I s B _ ρ hρ
        obtain ⟨w, hw, -, hc⟩ := hp ⦋0⦌ n s ρ hρ 0
        exact ⟨w, by rw [hv]; exact hw, hc⟩ }
  exact ⟨M, rfl, HEq.rfl⟩
end

private theorem map_ker {a b : SimplexCategory} (f : a ⟶ b) (s : Rows U b) :
    (U.ker a (s ∘ f.toOrderHom)).map
      (MvPolynomial.rename (fun i => (f.toOrderHom i.1, i.2))).toRingHom ≤ U.ker b s := by
  let t := s ∘ f.toOrderHom
  let i : (⨅ j, U.U (s j)) ≤ ⨅ j, U.U (t j) :=
    le_iInf fun j => iInf_le (fun j => U.U (s j)) (f.toOrderHom j)
  let u : Vars U a → Vars U b := fun j => (f.toOrderHom j.1, j.2)
  have e : (X.obj.left.presheaf.map (homOfLE i).op).hom.comp (evalRow U a t) =
      (evalRow U b s).comp (MvPolynomial.rename u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [evalRow, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_C]
      exact restrictScalar X.obj _ _
    · intro j
      simp only [evalRow, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X]
      exact restr_trans i _ _
  rw [Ideal.map_le_iff_le_comap, ← evalRow_ker, ← evalRow_ker]
  intro p hp
  rw [Ideal.mem_comap,RingHom.mem_ker, ← RingHom.comp_apply, ← e,
     RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]

structure RowSystem where
  data (a : SimplexCategory) (s : Rows U a) : RowData G x U a s
  op (a : SimplexCategory) (s : Rows U a) : prismComponent G x U a s →+* prismComponent G x U a s
  opPoly (a : SimplexCategory) (s : Rows U a) (p) : op a s (prismPolynomial G x U a s p) =
      prismPolynomial G x U a s (polyFrobenius G x.v _ p)
  opBase (a : SimplexCategory) (s : Rows U a) (d) : op a s ((data a s).base d) = (data a s).base (φ₀ d)
  opQ (a : SimplexCategory) (s : Rows U a) (z) : op a s z - z ^ x.v.asIdeal.absNorm ∈ Ideal.span {(data a s).base π₀}
  res {a b : SimplexCategory} (f : a ⟶ b) (s : Rows U b) :
    prismComponent G x U a (s ∘ f.toOrderHom) →+* prismComponent G x U b s
  resPoly {a b : SimplexCategory} (f : a ⟶ b) (s : Rows U b) (p) :
    res f s (prismPolynomial G x U a (s ∘ f.toOrderHom) p) =
      prismPolynomial G x U b s (MvPolynomial.rename (fun i => (f.toOrderHom i.1, i.2)) p)
  resBase {a b : SimplexCategory} (f : a ⟶ b) (s : Rows U b) (d) :
    res f s ((data a (s ∘ f.toOrderHom)).base d) = (data b s).base d
  ext {a : SimplexCategory} (s : Rows U a) {b} (t : Rows U b)
    (u v : prismComponent G x U a s →+* prismComponent G x U b t)
    (hu : ∀ r, u ((data a s).base r) = (data b t).base r)
    (hv : ∀ r, v ((data a s).base r) = (data b t).base r)
    (he : ∀ p, u (prismPolynomial G x U a s p) = v (prismPolynomial G x U a s p)) :
    u = v
  extF {a : SimplexCategory} (s : Rows U a) {b} (t : Rows U b)
    (u v : prismComponent G x U a s →+* prismComponent G x U b t)
    (hu : ∀ r, u ((data a s).base r) = (data b t).base (φ₀ r))
    (hv : ∀ r, v ((data a s).base r) = (data b t).base (φ₀ r))
    (he : ∀ p, u (prismPolynomial G x U a s p) = v (prismPolynomial G x U a s p)) :
    u = v

private theorem rename_polyFrobenius {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (p : MvPolynomial ι S) :
    MvPolynomial.rename φ (polyFrobenius G v ι p) =
      polyFrobenius G v κ (MvPolynomial.rename φ p) := by
  have he : (MvPolynomial.rename φ).toRingHom.comp (polyFrobenius G v ι) =
      (polyFrobenius G v κ).comp (MvPolynomial.rename φ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        polyFrobenius, MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        polyFrobenius, MvPolynomial.eval₂Hom_X', map_pow, MvPolynomial.rename_X]
  exact DFunLike.congr_fun he p

variable {G x U}
namespace RowSystem
variable (L : RowSystem G x U)
include L
private theorem res_id : L.res (𝟙 a) s = RingHom.id (prismComponent G x U a s) := by
  refine L.ext s s (L.res (𝟙 a) s) (RingHom.id _) (L.resBase (𝟙 a) s) (fun _ => rfl) ?_
  intro p
  exact (L.resPoly (𝟙 a) s p).trans (congrArg (prismPolynomial G x U a s)
    (DFunLike.congr_fun MvPolynomial.rename_id p))

private theorem res_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (s : Rows U c) :
    L.res (f ≫ g) s = (L.res g s).comp (L.res f (s ∘ g.toOrderHom)) := by
  refine L.ext (s ∘ (f ≫ g).toOrderHom) s _ _ (L.resBase (f ≫ g) s) ?_ ?_
  · intro d
    exact (congrArg (L.res g s) (L.resBase f (s ∘ g.toOrderHom) d)).trans (L.resBase g s d)
  · intro p
    refine (L.resPoly (f ≫ g) s p).trans (Eq.symm ((congrArg (L.res g s)
      (L.resPoly f (s ∘ g.toOrderHom) p)).trans ((L.resPoly g s _).trans ?_)))
    rw [MvPolynomial.rename_rename]
    rfl

private theorem res_op {a b : SimplexCategory} (f : a ⟶ b) (s : Rows U b) :
    (L.res f s).comp (L.op a (s ∘ f.toOrderHom)) = (L.op b s).comp (L.res f s) := by
  apply L.extF _ s
  · intro r
    rw [RingHom.comp_apply, L.opBase, L.resBase]
  · intro r
    rw [RingHom.comp_apply, L.resBase, L.opBase]
  · intro p
    rw [RingHom.comp_apply, RingHom.comp_apply, L.opPoly, L.resPoly, L.resPoly, L.opPoly,
      rename_polyFrobenius]

def obj (a : SimplexCategory) : CommAlgCat.{0} D[x] :=
  letI : ∀ s : Rows U a, Algebra D[x] (prismComponent G x U a s) := fun s => (L.data a s).base.toAlgebra
  CommAlgCat.of D[x] ((∀ s : Rows U a, ↑(prismComponent G x U a s)))

def arr {a b : SimplexCategory} (f : a ⟶ b) : L.obj a ⟶ L.obj b :=
  CommAlgCat.ofHom (X := L.obj a) (Y := L.obj b) (R := D[x])
    { toRingHom := RingHom.pi (fun s => (L.res f s).comp
        (Pi.evalRingHom (fun t : Rows U a => ↑(prismComponent G x U a t)) (s ∘ f.toOrderHom)))
      commutes' := fun r => funext fun s => L.resBase f s r }

def diagram : SimplexCategory ⥤ CommAlgCat.{0} D[x] where
  obj := L.obj
  map := L.arr
  map_id a := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro z
    funext s
    exact RingHom.congr_fun (res_id a s L) _
  map_comp f g := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro z
    funext s
    exact RingHom.congr_fun (L.res_comp f g s) _

def fr (a : SimplexCategory) : L.diagram.obj a →+* L.diagram.obj a :=
  RingHom.pi fun s => (L.op a s).comp
    (Pi.evalRingHom (fun t : Rows U a => ↑(prismComponent G x U a t)) s)

private theorem flat : Module.Flat D[x] (L.diagram.obj a) := by
  classical
  let : ∀ s : Rows U a, Algebra D[x] (prismComponent G x U a s) := fun s => (L.data a s).base.toAlgebra
  let : ∀ s : Rows U a, Module.Flat D[x] (prismComponent G x U a s) :=
    fun s => RingHom.flat_algebraMap_iff.mp (L.data a s).flat
  exact Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := D[x])
    (M := fun s : Rows U a => ↑(prismComponent G x U a s))).symm

private theorem complete : IsAdicComplete ((Ideal.span {π₀, G.localDivisionFactor x.v x.w 1}).map
    (algebraMap D[x] (L.diagram.obj a))) (L.diagram.obj a) := by
  let : ∀ s : Rows U a, Algebra D[x] (prismComponent G x U a s) := fun s => (L.data a s).base.toAlgebra
  let I := Ideal.span {π₀, G.localDivisionFactor x.v x.w 1}
  let : ∀ s : Rows U a, IsAdicComplete I (prismComponent G x U a s) := fun s =>
    (IsAdicComplete.map_algebraMap_iff («S» := ↑(prismComponent G x U a s)) I _).mp (L.data a s).complete
  exact (IsAdicComplete.map_algebraMap_iff I _).mpr
    (IsAdicComplete.pi I (fun s : Rows U a => ↑(prismComponent G x U a s)))

private theorem stable (z : prismComponent G x U a s) (p : P)
    (hz : (L.data a s).red z = crisPolynomial G x U a s p) :
    (L.data a s).red (L.op a s z) = crisPolynomial G x U a s (polyFrobenius G x.v _ p) := by
  have hd : (L.data a s).base PowerSeries.X ∣ z - prismPolynomial G x U a s p := by
    rw [← Ideal.mem_span_singleton, ← (L.data a s).ker, RingHom.mem_ker, map_sub, hz,
      (L.data a s).reduction, sub_self]
  have hf := map_dvd (L.op a s) hd
  rw [L.opBase, G.localFrobenius_X, ← G.X_mul_firstDivisionFactor, map_mul,
    show localDiscMap x.w PowerSeries.X = PowerSeries.X from PowerSeries.map_X _, map_mul] at hf
  have h := dvd_trans (dvd_mul_right _ _) hf
  rw [← Ideal.mem_span_singleton, ← (L.data a s).ker, RingHom.mem_ker, map_sub, map_sub,
    L.opPoly, (L.data a s).reduction, sub_eq_zero] at h
  exact h

def red (a : SimplexCategory) :
    L.diagram.obj a →+* ∀ s : Rows U a, ↑(crisComponent G x U a s) :=
  RingHom.pi fun s => (L.data a s).red.comp
    (Pi.evalRingHom (fun t : Rows U a => ↑(prismComponent G x U a t)) s)

private theorem surj : Function.Surjective (L.red a) := by
  intro z
  choose w hw using fun s => (L.data a s).surj (z s)
  exact ⟨w, funext hw⟩

private theorem ker : RingHom.ker (L.red a) = Ideal.span {algebraMap D[x] (L.diagram.obj a) PowerSeries.X} := by
  apply le_antisymm
  · intro z hz
    have h (s : Rows U a) : (L.data a s).base PowerSeries.X ∣ (z : (∀ s : Rows U a, ↑(prismComponent G x U a s))) s := by
      rw [← Ideal.mem_span_singleton, ← (L.data a s).ker, RingHom.mem_ker]
      exact congr_fun (RingHom.mem_ker.mp hz) s
    choose w hw using h
    exact Ideal.mem_span_singleton.mpr ⟨w,funext hw⟩
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    funext s
    exact RingHom.mem_ker.mp ((L.data a s).ker.symm ▸
      Ideal.mem_span_singleton_self ((L.data a s).base PowerSeries.X))

def charts : PrismCharts G x U L.diagram L.fr where
  chart a := RingEquiv.refl ((∀ s : Rows U a, ↑(prismComponent G x U a s)))
  scalar a s := (L.data a s).scalar
  rename {_ _} f s _ _ hz := (congrArg (L.res f s) hz).trans (L.resPoly _ _ _)
  lift a s _ _ hz := (congrArg (L.op a s) hz).trans (L.opPoly _ _ _)
  crystalline := L.red
  surj a := surj a L
  ker a := ker a L
  reduction a s _ _ hz := (congrArg (L.data a s).red hz).trans ((L.data a s).reduction _)
  crystallineFrob a s _ p hz := stable a s L _ p hz

private theorem liftQ (z : L.diagram.obj a) :
    L.fr a z - z ^ x.v.asIdeal.absNorm ∈ Ideal.span {algebraMap D[x] (L.diagram.obj a) π₀} := by
  choose w hw using fun s => Ideal.mem_span_singleton.mp (L.opQ a s ((z : (∀ s : Rows U a, ↑(prismComponent G x U a s))) s))
  exact Ideal.mem_span_singleton.mpr ⟨w,funext hw⟩

private theorem natural {a b : SimplexCategory} (f : a ⟶ b) (z : L.diagram.obj a) :
    L.diagram.map f (L.fr a z) = L.fr b (L.diagram.map f z) :=
  funext fun s => RingHom.congr_fun (L.res_op f s) ((z : (∀ s : Rows U a, ↑(prismComponent G x U a s))) (s ∘ f.toOrderHom))

end RowSystem

section AffineCover

private theorem cover_coordinates {A B : Type} [CommRing A] [CommRing B]
    (i : A →+* B) (hi : i.FiniteType) :
    ∃ n, ∀ m : ℕ, n ≤ m → ∃ u : Fin m → B,
      Function.Surjective (MvPolynomial.eval₂Hom i u) := by
  let : Algebra A B := i.toAlgebra
  have h : Algebra.FiniteType A B := hi
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  refine ⟨n, fun m hm => ?_⟩
  let u := Function.extend (Fin.castLE hm) (f ∘ MvPolynomial.X) (fun _ => 0)
  have hu : u ∘ Fin.castLE hm = f ∘ MvPolynomial.X :=
    funext ((Fin.castLE_injective hm).extend_apply (f ∘ MvPolynomial.X) (fun _ => 0))
  refine ⟨u, fun b => ?_⟩
  obtain ⟨p, rfl⟩ := hf b
  refine ⟨MvPolynomial.rename (Fin.castLE hm) p, ?_⟩
  exact (MvPolynomial.aeval_rename (Fin.castLE hm) u p).trans
    (by rw [hu, ← MvPolynomial.aeval_unique])

private theorem finite_affine_family (Y : Scheme.{0}) [CompactSpace Y] :
    ∃ n, ∃ U : Fin n → Y.Opens, iSup U = ⊤ ∧ ∀ i, IsAffineOpen (U i) := by
  obtain ⟨s, hs, h⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens
    (U := (⊤ : Y.Opens))).mp isCompact_univ
  let := hs.fintype
  let e := (Fintype.equivFin s).symm
  let V : s → Y.Opens := fun a => a.val.val
  refine ⟨_, V ∘ e, ?_, fun i => (e i).val.property⟩
  exact (e.iSup_comp (g := V)).trans ((iSup_subtype (f := V)).trans h.symm)

private theorem prismCover_exists (X : Sm) (h : IsProper X.obj.hom) :
    Nonempty (PrismCover X) := by
  have : IsAffine (specB H) := inferInstanceAs (IsAffine (Spec (CommRingCat.of (𝓞 H))))
  have := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  obtain ⟨n, U, hU, ha⟩ := finite_affine_family X.obj.left
  have ht (i : Fin n) : (overSpecBAlgMap (T := X.obj) (U i)).FiniteType := by
    let e := Scheme.ΓSpecIso (CommRingCat.of (𝓞 H))
    exact (X.obj.hom.finiteType_appLE (isAffineOpen_top _) (ha i) (fun _ _ => trivial)).comp
      (RingHom.FiniteType.of_surjective e.inv.hom
        (ConcreteCategory.bijective_of_isIso e.inv).surjective)
  choose k hk using fun i => cover_coordinates _ (ht i)
  let m := Finset.univ.sup k
  choose u hu using fun i => hk i m (Finset.le_sup (Finset.mem_univ i))
  exact ⟨⟨n, m, U, hU, ha, u, hu⟩⟩

end AffineCover

variable (G x U)
private theorem rowSystem_of_rows (d : ∀ a s, RowData G x U a s) : Nonempty (RowSystem G x U) := by
  choose u up ub uq using fun a s => oper G x U a s (d a s)
  choose v vp vb using fun (a b : SimplexCategory) (f : a ⟶ b) (s : Rows U b) =>
    substitute G x U f s (map_ker U f s) (d a (s ∘ f.toOrderHom)) (d b s)
  exact ⟨⟨d,u,up,ub,uq,fun {_ _} => v _ _,fun {_ _} => vp _ _,fun {_ _} => vb _ _,
    fun {a} s {b} t => ext_base G x U a s (d a s) (d b t).base (d b t).maximal (d b t).flat,
    fun {a} s {b} t => ext_phi G x U a s (d a s) (d b t).base (d b t).maximal (d b t).flat⟩⟩

private theorem model_of_rows [X.obj.left.IsSeparated] (d : ∀ a s, RowData G x U a s) :
    Nonempty (RelativePrismModel G X x) := by
  obtain ⟨L⟩ := rowSystem_of_rows G x U d
  obtain ⟨M, -, -⟩ := make_model G x U L.charts (fun a => L.flat a) (fun a => L.complete a)
    (fun a z => funext fun s => L.opBase a s z) (fun a => L.liftQ a) (fun f => L.natural f)
  exact ⟨M⟩

/-- Paper: Complete III.4.4.3.1, p. 339. The finite affine cover and its completed
Adams envelopes give the required relative prism model for a smooth proper scheme. -/
public theorem model (h : IsProper X.obj.hom) : Nonempty (RelativePrismModel G X x) := by
  have : IsAffine (specB H) := inferInstanceAs (IsAffine (Spec (CommRingCat.of (𝓞 H))))
  have : X.obj.left.IsSeparated := by
    constructor
    rw [← terminal.comp_from X.obj.hom]
    infer_instance
  obtain ⟨V⟩ := prismCover_exists X h
  exact model_of_rows G x V (fun a s => (row G x V a s).some)

end Masullo.PartIV.Shtukas.DirectImage.Twist
