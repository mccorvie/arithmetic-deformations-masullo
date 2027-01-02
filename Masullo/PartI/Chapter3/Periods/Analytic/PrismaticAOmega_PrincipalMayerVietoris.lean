module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Closed
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalMayerVietoris_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_General
import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Framed
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalMayerVietoris_Complete

/-!
# Mayer–Vietoris for décalage on principal formal opens

Paper: Complete Theorems I.3.5.3.1–2, pp. 102–103; BMS Theorem 9.4(iii) and Proposition 9.14,
pp. 70, 77–80. The complex `U ↦ RΓ(U, 𝔸_inf)` satisfies descent on principal formal opens. We
reduce Mayer–Vietoris for `U ↦ Lη_μ RΓ(U, 𝔸_inf)` to a statement on cohomology modulo `μ`.
For a covering of `b` by `V` and `W` the classes in `H(RΓ(b, 𝔸_inf)/μ)` vanishing on `V` and
`W` have to form an acyclic complex under the Bockstein. This condition is also necessary.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory TopologicalSpace
open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly Analytification ProEtale GlobalComparison
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued TensorProduct
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

section Square

variable {X : Type} [TopologicalSpace X] {𝓑 : Set (Opens X)}

/-- The covering of `b` by `V` and `W`, with intersection `V ⊓ W`. -/
@[expose] def pairSquare (h𝓑 : FiniteInter 𝓑) (b V W : BasisOpens 𝓑) (hV : V.open ≤ b.open)
    (hW : W.open ≤ b.open) : PairSquare (pairSieve b V W) where
  V := V
  W := W
  D := ⟨⟨V.open ⊓ W.open⟩, h𝓑.inter _ V.property _ W.property⟩
  iV := basisHom hV
  iW := basisHom hW
  dV := basisHom (b := ⟨⟨V.open ⊓ W.open⟩, h𝓑.inter _ V.property _ W.property⟩) inf_le_left
  dW := basisHom (b := ⟨⟨V.open ⊓ W.open⟩, h𝓑.inter _ V.property _ W.property⟩) inf_le_right
  thin := basisHomSubsingleton
  mem _ := or_congr ⟨fun h => ⟨basisHom h⟩, fun ⟨k⟩ => basis_le k⟩
    ⟨fun h => ⟨basisHom h⟩, fun ⟨k⟩ => basis_le k⟩
  inter h k := ⟨basisHom (c := ⟨⟨V.open ⊓ W.open⟩, h𝓑.inter _ V.property _ W.property⟩)
    (le_inf (basis_le h) (basis_le k))⟩

end Square

section Criterion

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {R : Type} [CommRing R] {φ : 𝒪[c.C] →+* R} (D : ModelCover (Analytification.sp φ))
    [AlgebraicGeometry.IsSeparated (Analytification.sp φ)]

local notation "A" => LargeRing (Ainf c)
local notation "JD" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "ZD" => formalZariski (Analytification.sp φ)
local notation "𝓑" => principalOpens φ
local notation "Hμ" => @modHomology (LargeRing (Ainf c)) _ (periodMu c)

/-- The complex of presheaves `U ↦ RΓ(U, 𝔸_inf)` on the principal opens of the affine formal
model. Sections are taken over the pro-étale site of the generic fibre of `U`. -/
@[expose] def principalSections : DerivedCategory ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) :=
  ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj
    (basisInclusion 𝓑 ⋙ ν_formal D).op).mapDerivedCategory.obj
    ((totalRightDerived (sheafToPresheaf JD (ModuleCat.{1} A))).obj (formalPeriodComplex c D))

theorem principalDecalage_def : principalDecalage c D =
    (presheafEta (BasisOpens 𝓑) A (periodMu c)).obj (principalSections c D) := rfl

/-- Paper: BMS Proposition 9.14, pp. 77–80. The complex `U ↦ RΓ(U, 𝔸_inf)` satisfies descent
for every covering of a principal formal open by principal formal opens. -/
theorem principalSections_descent {b : BasisOpens 𝓑} (S : Sieve b)
    (hS : S ∈ basisTopology 𝓑 (principalOpens_basis φ) b) :
    DescentAt S (principalSections c D) := by
  have := basisInclusion_flat (principalOpens_inter φ)
  have : (basisInclusion 𝓑).IsContinuous (basisTopology 𝓑 (principalOpens_basis φ)) ZD :=
    basisInclusion_continuous (principalOpens_basis φ) (principalOpens_inter φ)
  let N := (RνFormal A D).obj (formalPeriodComplex c D)
  let e : (totalRightDerived (sheafToPresheaf (basisTopology 𝓑 (principalOpens_basis φ))
      (ModuleCat.{1} A))).obj ((derivedPush (basisTopology 𝓑 (principalOpens_basis φ)) ZD A
        (basisInclusion 𝓑)).obj N) ≅ principalSections c D :=
    (sectionsReindex (basisTopology 𝓑 (principalOpens_basis φ)) ZD A (basisInclusion 𝓑)).app N ≪≫
      ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj
        (basisInclusion 𝓑).op).mapDerivedCategory.mapIso
          ((sectionsReindex ZD JD A (ν_formal D)).app (formalPeriodComplex c D)) ≪≫
        (Functor.mapDerivedCategoryCompIso
          ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj (ν_formal D).op)
          ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj (basisInclusion 𝓑).op)).app _
  exact DescentAt.of_iso (fun n f => derivedSections_descent _ hS _ n f) e

/-- The covering of a principal open `b` by the principal opens `V` and `W`. -/
@[expose] def principalSquare (b V W : BasisOpens 𝓑) (hV : V.open ≤ b.open)
    (hW : W.open ≤ b.open) : PairSquare (pairSieve b V W) :=
  pairSquare (principalOpens_inter φ) b V W hV hW

/-- The condition on killed classes for a complex of presheaves on the principal opens. For
principal opens `V` and `W` covering `b`, the classes modulo `μ` over `b` which vanish on `V`
and on `W` form an acyclic complex under the Bockstein. -/
@[expose] def KilledClassesExact
    (P : DerivedCategory ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A)) : Prop :=
  ∀ (b V W : BasisOpens 𝓑) (hV : V.open ≤ b.open) (hW : W.open ≤ b.open),
    b.open ≤ V.open ⊔ W.open →
      @KilledExact A _ (periodMu c) _ _ _ ((restrictValue (basisHom hV)).app P)
        ((restrictValue (basisHom hW)).app P)

/-- Paper: BMS Proposition 9.14, pp. 77–80. Mayer–Vietoris for `U ↦ Lη_μ RΓ(U, 𝔸_inf)` on
principal formal opens holds if and only if, for all principal opens `V` and `W` covering a
principal open `b`, the classes in `H(RΓ(b, 𝔸_inf)/μ)` which vanish on `V` and on `W` form an
acyclic complex under the Bockstein. -/
theorem principalMayerVietoris_iff :
    PrincipalMayerVietoris c D ↔ KilledClassesExact c (principalSections c D) := by
  have key (b V W : BasisOpens 𝓑) (hV : V.open ≤ b.open) (hW : W.open ≤ b.open)
      (hb : b.open ≤ V.open ⊔ W.open) :
      DescentAt (pairSieve b V W) (principalDecalage c D) ↔
        @KilledExact A _ (periodMu c) _ _ _
          ((restrictValue (basisHom hV)).app (principalSections c D))
          ((restrictValue (basisHom hW)).app (principalSections c D)) :=
    descentAt_eta_iff (periodMu c) (principalSquare c b V W hV hW) (principalSections c D)
      (principalSections_descent c D _ (pairCovers_covering _ b _
        (Or.inl ⟨V, W, hV, hW, hb, rfl⟩)))
  exact ⟨fun h b V W hV hW hb => (key b V W hV hW hb).mp (h b V W hV hW hb),
    fun h b V W hV hW hb => (key b V W hV hW hb).mpr (h b V W hV hW hb)⟩

/-- Classes modulo `μ` over a principal open are detected on two-element coverings by principal
opens. -/
@[expose] def DetectedOnPairs
    (P : DerivedCategory ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A)) : Prop :=
  ∀ (b V W : BasisOpens 𝓑) (hV : V.open ≤ b.open) (hW : W.open ≤ b.open),
    b.open ≤ V.open ⊔ W.open → ∀ (i : ℤ) (x : (Hμ i).obj ((valueAt b).obj P)),
      (Hμ i).map ((restrictValue (basisHom hV)).app P) x = 0 →
      (Hμ i).map ((restrictValue (basisHom hW)).app P) x = 0 → x = 0

theorem DetectedOnPairs.killedClassesExact
    {P : DerivedCategory ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A)} (h : DetectedOnPairs c P) :
    KilledClassesExact c P :=
  fun b V W hV hW hb => killedExact_of_injective _ _ _ (h b V W hV hW hb)

/-- Décalage of presheaves is invertible on a map if it is so on every value. -/
theorem presheafEta_map_isIso {B : Type 1} [Category.{0} B] {K : Type 1} [CommRing K] (f : K)
    {P P' : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} K)} (g : P ⟶ P')
    (h : ∀ b, IsIso ((moduleLEta f).map ((valueAt b).map g))) :
    IsIso ((presheafEta B K f).map g) := by
  apply isIso_of_evaluation
  intro b
  exact (NatIso.isIso_map_iff (presheafEtaEvaluation f (op b)) g).mpr (h b)

/-- Paper: BMS Proposition 9.14, pp. 77–80. Suppose that a complex of presheaves `P` satisfies
descent for two-element coverings, and that a map from it to `U ↦ RΓ(U, 𝔸_inf)` becomes invertible
under `Lη_μ` on every principal open. Then Mayer–Vietoris can be tested on the classes of `P`
modulo `μ`. -/
theorem principalMayerVietoris_iff_of_model
    (P : DerivedCategory ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A)) (g : P ⟶ principalSections c D)
    (hP : ∀ b V W : BasisOpens 𝓑, V.open ≤ b.open → W.open ≤ b.open →
      b.open ≤ V.open ⊔ W.open → DescentAt (pairSieve b V W) P)
    (hg : ∀ b, IsIso ((@moduleLEta A _ (periodMu c)).map ((valueAt b).map g))) :
    PrincipalMayerVietoris c D ↔ KilledClassesExact c P := by
  have hi := presheafEta_map_isIso (periodMu c) g hg
  have key (b V W : BasisOpens 𝓑) (hV : V.open ≤ b.open) (hW : W.open ≤ b.open)
      (hb : b.open ≤ V.open ⊔ W.open) := descentAt_eta_iff (periodMu c)
    (principalSquare c b V W hV hW) P (hP b V W hV hW hb)
  constructor
  · intro h b V W hV hW hb
    have h₀ : DescentAt (pairSieve b V W) (principalDecalage c D) := h b V W hV hW hb
    exact (key b V W hV hW hb).mp (h₀.of_iso (@asIso _ _ _ _ _ hi).symm)
  · intro h b V W hV hW hb
    exact ((key b V W hV hW hb).mpr (h b V W hV hW hb)).of_iso (@asIso _ _ _ _ _ hi)

/-- Paper: BMS Definition 5.4(vi), p. 46. The cohomology `H(U, 𝔸_inf)` of every principal formal
open `U` is derived `p`-complete. -/
theorem principalSections_complete (b : BasisOpens 𝓑) :
    completeCohomology (l.val : A) ((valueAt b).obj (principalSections c D)) := by
  let e := (Functor.mapDerivedCategoryCompIso
    ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj (basisInclusion 𝓑 ⋙ ν_formal D).op)
    ((evaluation (BasisOpens 𝓑)ᵒᵖ (ModuleCat.{1} A)).obj (op b))).app
      ((totalRightDerived (sheafToPresheaf JD (ModuleCat.{1} A))).obj (formalPeriodComplex c D))
  intro i
  exact (periodSections_complete c D ((basisInclusion 𝓑 ⋙ ν_formal D).obj b) i).of_linearEquiv
    ((DerivedCategory.homologyFunctor _ i).mapIso e.symm).toLinearEquiv

/-- Mayer–Vietoris holds if the special fibre of the affine model has at most one point. -/
theorem principalMayerVietoris_of_subsingleton
    (h : Subsingleton (formalSpace (Analytification.sp φ))) : PrincipalMayerVietoris c D := by
  rw [principalMayerVietoris_iff]
  have hc {b V : BasisOpens 𝓑} (hV : V.open ≤ b.open) (hb : b.open ≤ V.open) (i : ℤ)
      (x : (Hμ i).obj ((valueAt b).obj (principalSections c D)))
      (hx : (Hμ i).map
        ((restrictValue (basisHom hV)).app (principalSections c D)) x = 0) : x = 0 := by
    have hi : IsIso (basisHom hV) :=
      ⟨basisHom hb, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have hr := restrictValue_isIso (basisHom hV) hi (principalSections c D)
    exact (ConcreteCategory.bijective_of_isIso ((Hμ i).map
      ((restrictValue (basisHom hV)).app (principalSections c D)))).1 (hx.trans (map_zero _).symm)
  apply DetectedOnPairs.killedClassesExact
  intro b V W hV hW hb i x h₁ h₂
  have hl : b.open ≤ V.open ∨ b.open ≤ W.open := by
    by_cases hn : ∃ y, y ∈ b.open
    · obtain ⟨y, hy⟩ := hn
      rcases hb hy with hy | hy
      · exact Or.inl fun z _ => Subsingleton.elim y z ▸ hy
      · exact Or.inr fun z _ => Subsingleton.elim y z ▸ hy
    · exact Or.inl fun z hz => (hn ⟨z, hz⟩).elim
  rcases hl with hl | hl
  · exact hc hV hl i x h₁
  · exact hc hW hl i x h₂

omit [PeriodPair c] [AlgebraicGeometry.IsSeparated (Analytification.sp φ)] in
/-- The special fibre of a quotient of the base ring has at most one point. -/
theorem formalSpace_subsingleton (h : Function.Surjective φ) :
    Subsingleton (formalSpace (Analytification.sp φ)) := by
  have key (y : formalSpace (Analytification.sp φ)) (a : 𝒪[c.C]) :
      φ a ∈ y.1.asIdeal ↔ ¬ IsUnit a := by
    constructor
    · intro ha hu
      exact y.1.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (hu.map φ))
    · intro ha
      refine y.2 a (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_)
      refine lt_of_le_of_ne ((Valued.integer.norm_le_one a)) fun hn => ha ?_
      exact Valued.integer.isUnit_iff_norm_eq_one.mpr hn
  constructor
  intro y z
  apply Subtype.ext
  apply PrimeSpectrum.ext
  ext r
  obtain ⟨a, rfl⟩ := h r
  exact (key y a).trans (key z a).symm

end Criterion

section Almost

open ModMuBypass

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {R : Type} [CommRing R] {φ : 𝒪[c.C] →+* R} (D : ModelCover (Analytification.sp φ))
    [AlgebraicGeometry.IsSeparated (Analytification.sp φ)]

local notation "A" => LargeRing (Ainf c)
local notation "𝓑" => principalOpens φ
local notation "Hμ" => @modHomology (LargeRing (Ainf c)) _ (periodMu c)

/-- The elements `[ε^(1/pⁿ)] − 1`, in the coefficient ring of the period sheaf. -/
@[expose] def almostElement (n : ℕ) : A :=
  largeUp (Ainf c) (fractionalCharacter c n - (1 : WittVector l.val (PreTilt 𝒪[Cyclo.C c] l.val)))

theorem almostElement_rec (n : ℕ) : ∃ b, almostElement c n =
    ((l.val : A) + b * almostElement c (n + 1)) * almostElement c (n + 1) :=
  FixedCech.large_fraction_rec c n

theorem almostElement_dvd : almostElement c 0 ∣ periodMu c := by
  exact dvd_of_eq rfl

/-- Paper: BMS Proposition 9.14, pp. 77–80. A complex of presheaves on the principal opens of
the model from which Mayer–Vietoris for `U ↦ Lη_μ RΓ(U, 𝔸_inf)` can be read off. For a
small affine model the intended example is group cohomology with values in `𝔸_inf(R_∞)`. -/
structure SeparatedModel : Type 2 where
  /-- The complex of presheaves. -/
  complex : DerivedCategory ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A)
  /-- The map to the complex computing pro-étale cohomology. -/
  map : complex ⟶ principalSections c D
  /-- Descent for coverings by two principal opens. -/
  descent : ∀ b V W : BasisOpens 𝓑, V.open ≤ b.open → W.open ≤ b.open →
    b.open ≤ V.open ⊔ W.open → DescentAt (pairSieve b V W) complex
  /-- The cohomology of the model is derived complete. -/
  complete : ∀ b, completeCohomology (l.val : A) ((valueAt b).obj complex)
  /-- The map is almost invertible modulo `p`. -/
  almost : ∀ b, Coefficient.Almost l.val (almostElement c) ((valueAt b).map map)
  /-- The cohomology of the model modulo `μ` has no almost zero elements. -/
  separated : ∀ b i, Coefficient.Separated (almostElement c)
    ((Hμ i).obj ((valueAt b).obj complex))
  /-- Classes of the model modulo `μ` are detected on coverings. -/
  detected : DetectedOnPairs c complex

/-- Paper: BMS Proposition 9.14, pp. 77–80; Complete I.3.5.3.2, p. 103. A separated model for the
pro-étale cohomology of principal opens implies Mayer–Vietoris. -/
theorem SeparatedModel.principalMayerVietoris (M : SeparatedModel c D) :
    PrincipalMayerVietoris c D :=
  (principalMayerVietoris_iff_of_model c D M.complex M.map M.descent
    (fun b => Coefficient.isIso_of_separated l.val (almostElement c) (periodMu c)
      (almostElement_rec c) (almostElement_dvd c) _ (M.complete b)
      (principalSections_complete c D b) (M.almost b) (M.separated b))).mpr
        (M.detected.killedClassesExact c)

end Almost

section Smooth

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BMS Proposition 9.14, pp. 77–80. The exact
condition for Mayer–Vietoris on the smooth affine model `E`. -/
theorem smooth_principalMayerVietoris_iff : PrincipalMayerVietoris c (smoothModel c E) ↔
    KilledClassesExact c (principalSections c (smoothModel c E)) :=
  principalMayerVietoris_iff c (smoothModel c E)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BMS Theorem 9.4(iii), p. 70. The arrow from the
décalage of pro-étale cohomology to the sections of `AΩ` is an isomorphism if the killed
classes modulo `μ` on principal opens are acyclic under the Bockstein. -/
theorem smooth_formalSections_isIso
    (h : KilledClassesExact c (principalSections c (smoothModel c E))) :
    IsIso (proEtaleToFormalSections c (smoothModel c E)) :=
  legTwo_isIso_of_mayerVietoris c E ((smooth_principalMayerVietoris_iff c E).mpr h)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BMS Theorem 9.4(iii), p. 70. The arrow from the
décalage of pro-étale cohomology to the sections of `AΩ` is an isomorphism if a separated
model exists. -/
theorem smooth_formalSections_isIso_of_model (M : SeparatedModel c (smoothModel c E)) :
    IsIso (proEtaleToFormalSections c (smoothModel c E)) :=
  legTwo_isIso_of_mayerVietoris c E (M.principalMayerVietoris c (smoothModel c E))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BMS Theorem 9.4(iii), p. 70. If `E` is a quotient
of `ℤ`, for example `ℤ` itself, then Mayer–Vietoris holds and the arrow from the décalage of
pro-étale cohomology to the sections of `AΩ` is an isomorphism. -/
theorem point_formalSections_isIso (h : Function.Surjective (algebraMap ℤ E.obj)) :
    PrincipalMayerVietoris c (smoothModel c E) ∧
      IsIso (proEtaleToFormalSections c (smoothModel c E)) := by
  have hs : Function.Surjective (algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] E.obj)) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a r =>
      obtain ⟨n, rfl⟩ := h r
      refine ⟨n • a, ?_⟩
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
        Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
  have hm := principalMayerVietoris_of_subsingleton c (smoothModel c E)
    (formalSpace_subsingleton c hs)
  exact ⟨hm, legTwo_isIso_of_mayerVietoris c E hm⟩

end Smooth

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
