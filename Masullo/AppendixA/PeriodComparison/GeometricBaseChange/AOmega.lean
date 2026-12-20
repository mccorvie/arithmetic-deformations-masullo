module

public import Masullo.AppendixA.PeriodComparison.GeometricBaseChange.ProEtale
import Masullo.AppendixA.PeriodComparison.GeometricBaseChange_Imports

/-! Complete Definition A.7.6.11 and Lemma A.7.6.12, p. 595: the formal Zariski site, the complex `AΩ`
and the fixed comparison at the cyclotomic parameter (third part of `GeometricBaseChange`). -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise Masullo.ADI.Globalization Masullo.ADI.Comparison
open Masullo.ADII.Scholze (ZFrame valuationRing IsRootSystem mu xi)
open Masullo.ADII.Higher (ChainAlgebra IAlgebra)
open Masullo.ADII.Affine (smoothRings)
open Masullo.ADIV.PrimeComparison (RelativeMark RelativeCech affineComplex)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)
local notation "φinf(" p "," C ")" => WittVector.frobeniusEquiv p (PreTilt (valuationRing C) p)
local notation "SmoothZ" => smoothRings.FullSubcategory

/-! ### The Zariski site of formal schemes -/

section PeriodComplex

variable (p : Nat.Primes)

section FormalZariski

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The map `f : A → A'` is the
restriction of functions from `Spf A` to its basic open `g ≠ 0`: for every `n`, `A'/p^n` is the
localization of `A/p^n` at `g`. -/
@[expose] def IsFormalLocalization {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A')
    (g : A) : Prop :=
  ∀ n : ℕ,
    letI : Algebra (A ⧸ Ideal.span {((p.val : ℕ) : A) ^ n})
        (A' ⧸ (Ideal.span {((p.val : ℕ) : A) ^ n}).map f) :=
      (Ideal.quotientMap ((Ideal.span {((p.val : ℕ) : A) ^ n}).map f) f
        Ideal.le_comap_map).toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (Ideal.span {((p.val : ℕ) : A) ^ n}) g)
      (A' ⧸ (Ideal.span {((p.val : ℕ) : A) ^ n}).map f)

variable (V : Type) [CommRing V]

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Coverings of a formal
scheme `Spf A` by finitely many basic opens: functions `g_i` which generate the unit ideal modulo
`p`. -/
@[expose] def formalZariskiCovers : Precoverage (CommAlgCat.{0} V)ᵒᵖ where
  coverings X := {U | ∃ (m : ℕ) (A : Fin m → CommAlgCat.{0} V) (f : ∀ i, X.unop ⟶ A i)
      (g : Fin m → X.unop),
      (∀ i, IsFormalLocalization p (f i).hom.toRingHom (g i)) ∧
      Ideal.span (Set.range g) ⊔ Ideal.span {((p.val : ℕ) : X.unop)} = ⊤ ∧
      U = Presieve.ofArrows (fun i ↦ op (A i)) (fun i ↦ (f i).op)}

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The Zariski topology of
`p`-adic formal schemes on algebras. Deviation: this is the big Zariski site on affines; its
restriction to the opens of `Y` is the Zariski site in the definition, with the same cohomology. -/
@[expose] def formalZariskiTopology : GrothendieckTopology (CommAlgCat.{0} V)ᵒᵖ :=
  (formalZariskiCovers p V).toGrothendieck

end FormalZariski

section FormalRing

variable (V R R' : Type) [CommRing V] [CommRing R] [CommRing R']

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The ring `(V ⊗_ℤ R)^∧_p`.
For `V = 𝒪` it is the ring of `Y = Spf((R ⊗_ℤ 𝒪)^∧_p)` in display (A.7.6.4); it is restated with its
definition exposed since the maps in `R` are needed (`formalRing_equiv`). -/
@[expose] def FormalRing : Type :=
  AdicCompletion (Ideal.span {((p.val : ℕ) : V ⊗[ℤ] R)}) (V ⊗[ℤ] R)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Ring structure on
`FormalRing`. -/
instance instCommRingFormalRing : CommRing (FormalRing p V R) :=
  inferInstanceAs (CommRing
    (AdicCompletion (Ideal.span {((p.val : ℕ) : V ⊗[ℤ] R)}) (V ⊗[ℤ] R)))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `FormalRing` is a
`V`-algebra. -/
instance instAlgebraFormalRing : Algebra V (FormalRing p V R) :=
  inferInstanceAs (Algebra V
    (AdicCompletion (Ideal.span {((p.val : ℕ) : V ⊗[ℤ] R)}) (V ⊗[ℤ] R)))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The completion map `V ⊗_ℤ R
→ (V ⊗_ℤ R)^∧_p`. -/
@[expose] def formalRingOf : V ⊗[ℤ] R →ₐ[V] FormalRing p V R :=
  (IsScalarTower.toAlgHom V (V ⊗[ℤ] R)
    (AdicCompletion (Ideal.span {((p.val : ℕ) : V ⊗[ℤ] R)}) (V ⊗[ℤ] R)))

variable {R R'}

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Maps of `R` preserve the
ideal of completion. -/
theorem formalRing_le_comap (f : R →+* R') :
    Ideal.span {((p.val : ℕ) : V ⊗[ℤ] R)} ≤ (Ideal.span {((p.val : ℕ) : V ⊗[ℤ] R')}).comap
      (Algebra.TensorProduct.map (AlgHom.id V V) f.toIntAlgHom) := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
  exact Ideal.mem_span_singleton_self _

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Functoriality of `(V ⊗_ℤ
R)^∧_p` in `R`. -/
@[expose] def formalRingMap (f : R →+* R') : FormalRing p V R →ₐ[V] FormalRing p V R' :=
  AdicCompletion.mapₐ (Algebra.TensorProduct.map (AlgHom.id V V) f.toIntAlgHom)
    (formalRing_le_comap p V f)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `formalRingMap` on the
image of `V ⊗_ℤ R`. -/
theorem formalRingMap_of (f : R →+* R') (x : V ⊗[ℤ] R) :
    formalRingMap p V f (formalRingOf p V R x) =
      formalRingOf p V R' (Algebra.TensorProduct.map (AlgHom.id V V) f.toIntAlgHom x) :=
  AdicCompletion.mapₐ_of _ (formalRing_le_comap p V f) x

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Extension of scalars
preserves identities. -/
theorem tensorMap_id (s : V ⊗[ℤ] R) :
    Algebra.TensorProduct.map (AlgHom.id V V) (RingHom.id R).toIntAlgHom s = s := by
  induction s using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add a b ha hb => exact (map_add _ _ _).trans (congrArg₂ _ ha hb)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Extension of scalars
preserves composition. -/
theorem tensorMap_comp {R'' : Type} [CommRing R''] (f : R →+* R') (g : R' →+* R'')
    (s : V ⊗[ℤ] R) :
    Algebra.TensorProduct.map (AlgHom.id V V) (g.comp f).toIntAlgHom s =
      Algebra.TensorProduct.map (AlgHom.id V V) g.toIntAlgHom
        (Algebra.TensorProduct.map (AlgHom.id V V) f.toIntAlgHom s) := by
  induction s using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add a b ha hb =>
    exact (map_add _ _ _).trans ((congrArg₂ _ ha hb).trans
      ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).symm)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `formalRingMap` preserves
identities. -/
theorem formalRingMap_id : formalRingMap p V (RingHom.id R) = AlgHom.id V _ := by
  have hf : Ideal.span {((p.val : ℕ) : V ⊗[ℤ] R)} ≤
      (Ideal.span {((p.val : ℕ) : V ⊗[ℤ] R)}).comap (AlgHom.id V (V ⊗[ℤ] R)) := le_rfl
  have h := AdicCompletion.mapₐ_id hf
  refine AlgHom.ext fun x ↦ Eq.trans ?_ (DFunLike.congr_fun h x)
  exact AdicCompletion.mapₐ_congr (fun s ↦ tensorMap_id V s) x

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `formalRingMap` preserves
composition. -/
theorem formalRingMap_comp {R'' : Type} [CommRing R''] (f : R →+* R') (g : R' →+* R'') :
    formalRingMap p V (g.comp f) = (formalRingMap p V g).comp (formalRingMap p V f) := by
  refine AlgHom.ext fun x ↦ Eq.trans ?_ (AdicCompletion.mapₐ_mapₐ _ (formalRing_le_comap p V g) _
    (formalRing_le_comap p V f) x).symm
  exact AdicCompletion.mapₐ_congr (fun s ↦ tensorMap_comp V f g s) x

end FormalRing

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The functor `R ↦ (V ⊗_ℤ
R)^∧_p` from smooth `ℤ`-algebras to `V`-algebras. -/
@[expose] def formalRingFunctor (V : Type) [CommRing V] : SmoothZ ⥤ CommAlgCat.{0} V where
  obj R := CommAlgCat.of V (FormalRing p V R.obj)
  map f := CommAlgCat.ofHom (formalRingMap p V f.hom.hom)
  map_id _ := CommAlgCat.hom_ext (formalRingMap_id p V)
  map_comp f g := CommAlgCat.hom_ext (formalRingMap_comp p V f.hom.hom g.hom.hom)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `FormalRing` is the ring
`periodFormalRing` of display (A.7.6.4), compatibly with the maps from `𝒪` and from `R`. -/
theorem formalRing_equiv (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    (R : Type) [CommRing R] :
    ∃ e : FormalRing p (valuationRing C) R ≃+* periodFormalRing p C R,
      (e : FormalRing p (valuationRing C) R →+* periodFormalRing p C R).comp
          (algebraMap (valuationRing C) _) = periodFormalRingBaseMap p C R ∧
      ∀ r : R, e (formalRingOf p (valuationRing C) R (1 ⊗ₜ r)) = periodFormalRingOfR p C R r := by
  sorry

end PeriodComplex

/-! ### Definition A.7.6.11: the complex `AΩ` -/

section AOmega

variable (p : Nat.Primes) [Fact p.val.Prime]
  (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Sheaves of `A_inf`-modules
on the Zariski site form an abelian category. -/
instance instAbelianZariskiSheaves : Abelian (Sheaf (formalZariskiTopology p (valuationRing C))
      (ModuleCat.{1} (LargeRing (Ainf(p.val, C))))) :=
  inferInstance

variable {p C}

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The pro-étale complex `AΩ =
Lη_μ Rν_*𝔸_inf`, display (A.7.6.13), as a complex of sheaves of `A_inf`-modules on the Zariski site
of `p`-adic formal schemes over `𝒪`, with `μ = [ε] - 1`. `Rν_*𝔸_inf` is computed by a K-injective
resolution `Q` of `𝔸_inf`; its sections over `Spf A` are the sections of `Q` over the generic fibre.
`Lη_μ` is applied on sections and the result is sheafified, which gives `Lη_μ` of the complex of
sheaves because sheafification is exact. Deviation: the complex is defined on all affine formal
schemes at once; `AΩ_Y` is its restriction to `Y`. This makes the naturality in `Y` used in the next
lemma part of the definition. -/
@[expose] def aOmega (ε : tilt(p.val, C)) (Q : PeriodResolution p C) :
    CochainComplex (Sheaf (formalZariskiTopology p (valuationRing C))
      (ModuleCat.{1} (LargeRing (Ainf(p.val, C))))) ℤ :=
  ((presheafToSheaf (formalZariskiTopology p (valuationRing C))
      (ModuleCat.{1} (LargeRing (Ainf(p.val, C))))).mapHomologicalComplex (.up ℤ)).obj
    (presheafComplex (Q.sections ⋙ leta (largeUp (Ainf(p.val, C)) (mu p.val C ε))))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The data computing derived
sections of `AΩ`: a K-injective resolution `res` of `𝔸_inf` and a K-injective resolution `J` of the
complex of Zariski sheaves `aOmega ε res`. -/
structure AOmegaModel (ε : tilt(p.val, C)) where
  res : PeriodResolution p C
  J : CochainComplex (Sheaf (formalZariskiTopology p (valuationRing C))
      (ModuleCat.{1} (LargeRing (Ainf(p.val, C))))) ℤ
  kInjective : J.IsKInjective
  ι : aOmega ε res ⟶ J
  quasiIso : QuasiIso ι

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `AΩ` can be computed: the
complex `aOmega ε Q` of sheaves of `A_inf`-modules on the formal Zariski site has a K-injective
resolution, by the same application of `Stacks.Cohomology.moduleExistsKInjectiveResolution` as for
`nonempty_periodResolution`. -/
theorem nonempty_aOmegaModel (ε : tilt(p.val, C)) : Nonempty (AOmegaModel ε) := by
  let : IsGrothendieckAbelian.{1} (Sheaf (formalZariskiTopology p (valuationRing C))
      (ModuleCat.{1} (LargeRing (Ainf(p.val, C))))) :=
    Sheaf.isGrothendieckAbelian_of_small _ _
  obtain ⟨Q⟩ := nonempty_periodResolution (p := p) (C := C)
  obtain ⟨J, f, hJ, hf⟩ := Stacks.Cohomology.moduleExistsKInjectiveResolution _ (aOmega ε Q)
  exact ⟨Q, J, hJ, f, hf⟩

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Sections over a fixed open
are additive. -/
instance instAdditiveZariskiSections (A : (CommAlgCat.{0} (valuationRing C))ᵒᵖᵒᵖ) :
    ((sheafSections (formalZariskiTopology p (valuationRing C))
      (ModuleCat.{1} (LargeRing (Ainf(p.val, C))))).obj A).Additive where
  map_add := rfl

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The complex `RΓ(Spf A,
AΩ)`, as a functor of `A`. -/
@[expose] def AOmegaModel.sections {ε : tilt(p.val, C)} (M : AOmegaModel ε) :
    CommAlgCat.{0} (valuationRing C) ⥤
      CochainComplex (ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) ℤ where
  obj A := (((sheafSections (formalZariskiTopology p (valuationRing C)) _).obj
    (op (op A))).mapHomologicalComplex (.up ℤ)).obj M.J
  map f := (NatTrans.mapHomologicalComplex ((sheafSections
    (formalZariskiTopology p (valuationRing C)) _).map f.op.op) (.up ℤ)).app M.J
  map_id A := by
    refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
    exact (M.J.X i).obj.map_id _
  map_comp f g := by
    refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
    exact (M.J.X i).obj.map_comp f.op.op g.op.op

/-- Paper: Complete Lemma A.7.6.12 (ADI Lemma 7.6.11), p. 595. The derived sections `RΓ(Y, AΩ_Y)`
for `Y = Spf((R ⊗_ℤ 𝒪)^∧_p)`, as a functor from smooth `ℤ`-algebras `R` to `D(A_inf)`. -/
@[expose] def AOmegaModel.derivedSections {ε : tilt(p.val, C)} (M : AOmegaModel ε) :
    SmoothZ ⥤ DerivedCategory (ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) :=
  formalRingFunctor p (valuationRing C) ⋙ M.sections ⋙ DerivedCategory.Q

/-- Paper: Complete Proposition A.7.6.14 (ADI Proposition 7.6.12), p. 596. The natural map `Lη_μ
RΓ(Y_C, 𝔸_inf) → RΓ(Y, AΩ_Y)` from the sections of the presheaf to the derived sections of its
sheafification. -/
@[expose] def AOmegaModel.unit {ε : tilt(p.val, C)} (M : AOmegaModel ε) :
    M.res.sections ⋙ leta (largeUp (Ainf(p.val, C)) (mu p.val C ε)) ⟶ M.sections where
  app A :=
    { f := fun i ↦ (toSheafify (formalZariskiTopology p (valuationRing C))
          ((presheafComplex (M.res.sections ⋙ leta (largeUp (Ainf(p.val, C)) (mu p.val C ε)))).X
            i)).app (op (op A)) ≫ (M.ι.f i).hom.app (op (op A))
      comm' := fun i j _ ↦ by
        have e1 := NatTrans.congr_app (toSheafify_naturality
          (formalZariskiTopology p (valuationRing C)) ((presheafComplex (M.res.sections ⋙
            leta (largeUp (Ainf(p.val, C)) (mu p.val C ε)))).d i j)) (op (op A))
        have e2 := congrArg (fun f ↦ f.hom.app (op (op A))) (M.ι.comm i j)
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e2).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e1.symm).trans
            (Category.assoc _ _ _)))) }
  naturality A A' f := HomologicalComplex.hom_ext _ _ fun i ↦ by
    have e1 := (toSheafify (formalZariskiTopology p (valuationRing C))
      ((presheafComplex (M.res.sections ⋙ leta (largeUp (Ainf(p.val, C))
        (mu p.val C ε)))).X i)).naturality f.op.op
    have e2 := (M.ι.f i).hom.naturality f.op.op
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e1).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e2).trans (Category.assoc _ _ _).symm)))

section GbcCUnique

/-- Two K-injective resolutions of one object are compared by a quasi-isomorphism. -/
private theorem gbcC_lift {A : Type*} [Category* A] [Abelian A] {X I J : CochainComplex A ℤ}
    (a : X ⟶ I) (b : X ⟶ J) (ha : QuasiIso a) (hb : QuasiIso b) (hJ : J.IsKInjective) :
    ∃ g : I ⟶ J, QuasiIso g := by
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj I) J).surjective
    ((DerivedCategory.quotientCompQhIso A).hom.app I ≫ inv (DerivedCategory.Q.map a) ≫
      DerivedCategory.Q.map b ≫ (DerivedCategory.quotientCompQhIso A).inv.app J)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨g, (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).1 ?_⟩
  have e := DerivedCategory.quotientCompQhIso_hom_naturality g
  rw [hg] at e
  have e' : DerivedCategory.Q.map g = inv (DerivedCategory.Q.map a) ≫ DerivedCategory.Q.map b := by
    rw [← cancel_epi ((DerivedCategory.quotientCompQhIso A).hom.app I), ← e]
    simp
  rw [e']
  infer_instance

/-- Additive functors preserve quasi-isomorphisms of K-injective complexes. -/
private theorem gbcC_map_quasiIso {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] {I J : CochainComplex A ℤ} (hI : I.IsKInjective)
    (hJ : J.IsKInjective) (g : I ⟶ J) (hg : QuasiIso g) :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map g) :=
  homotopyEquivalences_le_quasiIso _ _ _
    (F.homotopyEquivalences_mapHomologicalComplex_map g
      ((CochainComplex.IsKInjective.quasiIso_iff g).1 hg))

section

variable {K : Type 1} [Category.{0} K] {B : Type 1} [CommRing B]

/-- `presheafComplex` on natural transformations. -/
private def gbcC_presheafMap {F G : K ⥤ CochainComplex (ModuleCat.{1} B) ℤ} (τ : F ⟶ G) :
    presheafComplex F ⟶ presheafComplex G where
  f i := Functor.whiskerLeft (unopUnop K)
    (Functor.whiskerRight τ (HomologicalComplex.eval _ _ i))
  comm' i j _ := by
    ext A : 2
    exact (τ.app A.unop.unop).comm i j

private theorem gbcC_presheafMap_quasiIso {F G : K ⥤ CochainComplex (ModuleCat.{1} B) ℤ}
    (τ : F ⟶ G) (h : ∀ A, QuasiIso (τ.app A)) : QuasiIso (gbcC_presheafMap τ) :=
  (HomologicalComplex.quasiIso_iff_evaluation _).2 fun A ↦ h A.unop.unop

end

/-- A map of resolutions induces a map of sections over generic fibres. -/
private def gbcC_resSections {Q Q' : PeriodResolution p C} (g : Q.I ⟶ Q'.I) :
    Q.sections ⟶ Q'.sections where
  app A := ((genericFibre p C A).mapHomologicalComplex (.up ℤ)).map
    (((sheafToPresheaf (proEtaleTopology p C) _).mapHomologicalComplex (.up ℤ)).map g)
  naturality _ _ f := (NatTrans.mapHomologicalComplex (genericFibreRestrict p C f)
    (.up ℤ)).naturality (((sheafToPresheaf (proEtaleTopology p C) _).mapHomologicalComplex
      (.up ℤ)).map g) |>.symm

private theorem gbcC_resSections_quasiIso {Q Q' : PeriodResolution p C} (g : Q.I ⟶ Q'.I)
    (hg : QuasiIso g) (A : CommAlgCat.{0} (valuationRing C)) :
    QuasiIso ((gbcC_resSections g).app A) :=
  gbcC_map_quasiIso (sheafToPresheaf (proEtaleTopology p C) _ ⋙ genericFibre p C A)
    Q.kInjective Q'.kInjective g hg

/-- Any two resolutions of `𝔸_inf` give quasi-isomorphic complexes `aOmega`. -/
private theorem gbcC_aOmega_compare (ε : tilt(p.val, C)) (Q Q' : PeriodResolution p C) :
    ∃ a : aOmega ε Q ⟶ aOmega ε Q', QuasiIso a := by
  obtain ⟨g, hg⟩ := gbcC_lift Q.ι Q'.ι Q.quasiIso Q'.quasiIso Q'.kInjective
  have h := gbcC_presheafMap_quasiIso (Functor.whiskerRight (gbcC_resSections g)
    (leta (largeUp (Ainf(p.val, C)) (mu p.val C ε)))) fun A ↦
      gbcC_leta_quasiIso _ _ (gbcC_resSections_quasiIso g hg A)
  exact ⟨((presheafToSheaf (formalZariskiTopology p (valuationRing C))
    (ModuleCat.{1} (LargeRing (Ainf(p.val, C))))).mapHomologicalComplex (.up ℤ)).map
      (gbcC_presheafMap (Functor.whiskerRight (gbcC_resSections g)
        (leta (largeUp (Ainf(p.val, C)) (mu p.val C ε))))),
    HomologicalComplex.quasiIso_map_of_preservesHomology _ _⟩

/-- A map of K-injective resolutions induces a map of sections of `AΩ`. -/
private def gbcC_modelSections {ε : tilt(p.val, C)} {M M' : AOmegaModel ε} (g : M.J ⟶ M'.J) :
    M.sections ⟶ M'.sections where
  app A := (((sheafSections (formalZariskiTopology p (valuationRing C)) _).obj
    (op (op A))).mapHomologicalComplex (.up ℤ)).map g
  naturality _ _ f := (NatTrans.mapHomologicalComplex ((sheafSections
    (formalZariskiTopology p (valuationRing C)) _).map f.op.op) (.up ℤ)).naturality g |>.symm

end GbcCUnique

/-- Paper: Complete Lemma A.7.6.12 (ADI Lemma 7.6.11), p. 595. The derived sections of `AΩ` do not
depend on the resolutions, naturally in `R`. -/
theorem aOmega_derivedSections_unique {ε : tilt(p.val, C)} (M M' : AOmegaModel ε) :
    Nonempty (M.derivedSections ≅ M'.derivedSections) := by
  obtain ⟨a, ha⟩ := gbcC_aOmega_compare ε M.res M'.res
  have hM' := M'.quasiIso
  obtain ⟨g, hg⟩ := gbcC_lift M.ι (a ≫ M'.ι) M.quasiIso inferInstance M'.kInjective
  let τ : M.derivedSections ⟶ M'.derivedSections :=
    Functor.whiskerLeft (formalRingFunctor p (valuationRing C))
      (Functor.whiskerRight (gbcC_modelSections g) DerivedCategory.Q)
  have h (R : SmoothZ) : IsIso (τ.app R) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      (gbcC_map_quasiIso ((sheafSections (formalZariskiTopology p (valuationRing C)) _).obj
        (op (op ((formalRingFunctor p (valuationRing C)).obj R)))) M.kInjective M'.kInjective g hg)
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  exact ⟨asIso τ⟩

end AOmega

/-! ### Lemma A.7.6.12: the value at the cyclotomic parameter -/

section CyclotomicParameter

variable (p : Nat.Primes) [Fact p.val.Prime]
  (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
  [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
  (ε : tilt(p.val, C))

-- TODO(later): transport [BS, Theorem 17.2] through the prismatic and pro-étale
-- site comparisons, with its specified natural map on derived sections: a natural equivalence
-- `φ^*Δ_{Y/(A,(ξ))} ≃ AΩ_Y` (Lemma A.7.6.12, p. 595). The statements below are conditional on a
-- fixed such map `β` (`FixedComparison`) and do not assert its existence.

/-- Paper: Complete Lemma A.7.6.12 (ADI Lemma 7.6.11), p. 595. The natural equivalence `e` between
the completed extension of `(qΩ_R)^{∧,L}_p` along `q ↦ [ε]` and `RΓ(Y, AΩ_Y)` is the one of the
lemma, for fixed data: it is the second equivalence `t` of (A.7.6.12), which is the Frobenius twist
of the fixed identification `κ` (`IsFrobeniusTwist`), followed by the fixed equivalence
`φ^*Δ_{Y/(A,(ξ))} ≃ AΩ_Y` of [BS, Theorem 17.2], `b`. All of `κ`, `t` and `b` are inputs; the
predicate is therefore about one given map `e` and does not hold for every isomorphism. -/
@[expose] def FixedComparison (hε : IsRootSystem p.val C ε)
    (Φ : SmoothZ ⥤ IAlgebra) (Lp : DPCompletion p) (M : AOmegaModel ε)
    (κ : qCompletedLarge p Φ Lp ≅ qPrismatic p)
    (t : qCompletedLarge p Φ Lp ⋙ largeCompletedExt (periodMapDp p C ε hε)
      ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε) ≅
        xiPrismatic p C ε hε ⋙ frobeniusPullback p C)
    (b : xiPrismatic p C ε hε ⋙ frobeniusPullback p C ≅ M.derivedSections)
    (e : qCompletedLarge p Φ Lp ⋙ largeCompletedExt (periodMapDp p C ε hε)
      ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε) ≅ M.derivedSections) : Prop :=
  IsFrobeniusTwist p C ε hε Φ Lp κ t ∧ e = t ≪≫ b

end CyclotomicParameter
