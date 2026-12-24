module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Tilt
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Endpoints
import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Reduction_Imports

/-!
# Derived reductions of the Witt module as one inverse system
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
open Analytification AnalyticSite AnalyticEtale TauCeti
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}
    {A : Type 1} [CommRing A]

private theorem shortExact_sections (S : ShortComplex (Sheaf J (ModuleCat.{1} A)))
    (h : ∀ V, (S.map ((sheafSections J _).obj V)).ShortExact) : S.ShortExact := by
  have hs : (S.map (sheafToPresheaf J _)).ShortExact :=
    ShortComplex.shortExact_of_app _ h
  let e := asIso (sheafificationAdjunction J (ModuleCat.{1} A)).counit
  exact (ShortComplex.shortExact_iff_of_iso (S.mapNatIso e)).mp
    (hs.map_of_exact (presheafToSheaf J _))

variable (p : ℕ) [Fact p.Prime] (F : Sheaf J CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V)
    (b : (Functor.const Bᵒᵖ).obj (CommRingCat.of A) ⟶ (wittSheaf p F).obj)

local notation "M" => scalarModule b

/-- The quotient by the first k zero coordinates, as a morphism of sheaves. -/
@[expose] def truncateSheaf (k : ℕ) : M ⟶ periodTrunc p F a b k where
  hom :=
    { app := fun V => overMap (b.app V).hom _ (WittVector.truncate k) rfl
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x =>
        (TruncatedWittVector.map_wittVector_truncate k (F.obj.map f).hom x).symm }

private theorem trunc_comp (k : ℕ) :
    truncateSheaf p F a b (k+1) ≫ periodTruncation p F a b k = truncateSheaf p F a b k := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  exact ConcreteCategory.hom_ext _ _ fun x =>
    TruncatedWittVector.truncate_wittVector_truncate k.le_succ x

private theorem kernel (R : Type 1) [CommRing R] [PerfectRing R p] (u : ZMod p →+* R)
    (k : ℕ) (x : WittVector p R) :
    WittVector.truncate k x = 0 ↔ ∃ y, p ^ k • y = x := by
  rcases subsingleton_or_nontrivial R with h|h
  · constructor
    · exact fun _ => ⟨0, WittVector.ext fun _ => Subsingleton.elim _ _⟩
    · exact fun _ => TruncatedWittVector.ext fun _ => Subsingleton.elim _ _
  have : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast u, ZMod.natCast_self, map_zero])
  rw [← RingHom.mem_ker, WittVector.ker_truncate, Ideal.mem_span_singleton]
  simp only [nsmul_eq_mul, Nat.cast_pow, dvd_def, eq_comm]

private theorem regular (R : Type 1) [CommRing R] [PerfectRing R p] (u : ZMod p →+* R)
    (k : ℕ) : Function.Injective (fun x : WittVector p R => p ^ k • x) := by
  rcases subsingleton_or_nontrivial R with h|h
  · exact fun _ _ _ => WittVector.ext fun _ => Subsingleton.elim _ _
  have : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast u, ZMod.natCast_self, map_zero])
  intro x y hxy
  simp only [nsmul_eq_mul, Nat.cast_pow] at hxy
  exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem WittVector.p_mem_nonZeroDivisors k)).mp hxy

private theorem section_mul (k : ℕ) (V : Bᵒᵖ) (x : WittVector p (F.obj.obj V)) :
    ((p ^ k • 𝟙 M).hom.app V).hom x = p ^ k • x := by
  let G := (sheafSections J (ModuleCat.{1} A)).obj V
  change (G.map (p ^ k • 𝟙 M)).hom x = _
  rw [Functor.map_nsmul, G.map_id, ModuleCat.hom_nsmul]
  rfl

private theorem zero_trunc (h : ∀ V, PerfectRing (F.obj.obj V) p) (k : ℕ) :
    (p ^ k • 𝟙 M) ≫ truncateSheaf p F a b k = 0 := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  have := h V
  exact (kernel p _ (a V) k _).mpr ⟨x, (section_mul p F b k V x).symm⟩

private theorem short_level (h : ∀ V, PerfectRing (F.obj.obj V) p) (k : ℕ) :
    (ShortComplex.mk _ _ (zero_trunc p F a b h k)).ShortExact := by
  apply shortExact_sections
  intro V
  have := h V
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    obtain ⟨y,hy⟩ := (kernel p _ (a V) k x).mp hx
    exact ⟨y, (section_mul p F b k V y).trans hy⟩
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y e
    apply regular p _ (a V) k
    exact (section_mul p F b k V x).symm.trans (e.trans (section_mul p F b k V y))
  · exact (ModuleCat.epi_iff_surjective _).mpr (WittVector.truncate_surjective p k _)

end

section

variable {C : Type 2} [Category.{1} C] [Abelian C] (p : ℕ) (M : C) {T : ℕᵒᵖ ⥤ C}
    (q : (Functor.const ℕᵒᵖ).obj M ⟶ T)

/-- A termwise short exact quotient computes the entire derived reduction tower. -/
def reductionIso (h : pPowerDifferential p M ≫ q = 0)
    (hs : (ShortComplex.mk _ _ h).ShortExact) :
    DerivedCategory.Plus.Q.obj (pKoszulTower p M) ≅
      DerivedCategory.Plus.Q.obj ((inDegreeZero _).obj T) := by
  let K := CochainComplex.singleFunctor (ℕᵒᵖ ⥤ C) 0
  let d := CochainComplex.mappingCone.descShortComplex ((ShortComplex.mk _ _ h).map K)
  have : QuasiIso d := CochainComplex.mappingCone.quasiIso_descShortComplex (hs.map_of_exact K)
  let f : pKoszulTower p M ⟶ (inDegreeZero _).obj T := ObjectProperty.homMk d
  have : IsIso (DerivedCategory.Plus.Q.map f) := by
    have : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map f)) :=
      inferInstanceAs (IsIso (DerivedCategory.Q.map d))
    exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι
  exact asIso (DerivedCategory.Plus.Q.map f)

end

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (p : ℕ) [Fact p.Prime] (F : Sheaf (ProEtaleSite S) CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf p F).obj)

/-- All the quotient maps together, with their truncation compatibilities. -/
@[expose] def truncateTower :
    (Functor.const ℕᵒᵖ).obj (scalarModule b) ⟶ periodTower S p F a b :=
  NatTrans.ofOpSequence (fun k => truncateSheaf p F a b k) (by
    intro n
    simp only [Functor.const_obj_map, periodTower, Functor.ofOpSequence_map_homOfLE_succ]
    exact (Category.id_comp _).trans (trunc_comp p F a b n).symm)

/-- Paper: BMS Definition 5.4(vi), p. 46. Truncation computes the derived
reductions, including the transition maps in both degrees. -/
def wittReduction (h : ∀ V, PerfectRing (F.obj.obj V) p) :
    DerivedCategory.Plus.Q.obj (pKoszulTower p (scalarModule b)) ≅
      DerivedCategory.Plus.Q.obj ((inDegreeZero _).obj (periodTower S p F a b)) := by
  refine reductionIso p _ (truncateTower S p F a b) ?_ ?_
  · apply NatTrans.ext
    funext k
    exact zero_trunc p F a b h k.unop
  · apply ShortComplex.shortExact_of_app
    exact fun k => short_level p F a b h k.unop

/-- The reduction map to the Witt tower is the map of cones of the truncations. -/
@[expose] def WittReductionFormula
    (e : DerivedCategory.Plus.Q.obj (pKoszulTower p (scalarModule b)) ≅
      DerivedCategory.Plus.Q.obj ((inDegreeZero _).obj (periodTower S p F a b))) : Prop :=
  ∃ hz : pPowerDifferential p (scalarModule b) ≫ truncateTower S p F a b = 0,
    e.hom = DerivedCategory.Plus.Q.map
      (ObjectProperty.homMk (CochainComplex.mappingCone.descShortComplex
        ((ShortComplex.mk _ _ hz).map (CochainComplex.singleFunctor _ 0))))

private theorem wittReduction_formula (h : ∀ V, PerfectRing (F.obj.obj V) p) :
    WittReductionFormula S p F a b (wittReduction S p F a b h) := by
  have hz : pPowerDifferential p (scalarModule b) ≫ truncateTower S p F a b = 0 := by
    apply NatTrans.ext
    funext k
    exact zero_trunc p F a b h k.unop
  exact ⟨hz, rfl⟩

end

section

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
  {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "S" => ProEtale.analyticData D.rigid (rigid_analytic D)
local notation "F" => analyticTilted (rigid_analytic D) l.val
local notation "a" => tiltedConstants c (Specialization.scalars D) (rigid_analytic D)

/-- Paper: BMS Definition 5.4(vi), p. 46. The identification on the model
uses only regularity of p on the integral charts. -/
def modelReduction :
    letI := finiteLimits (rigid_analytic D)
    DerivedCategory.Plus.Q.obj (pKoszulTower l.val (formalPeriodModule c D)) ≅
      DerivedCategory.Plus.Q.obj ((inDegreeZero _).obj
        (periodTower S l.val F a (modelWittBase c D))) := by
  letI := finiteLimits (rigid_analytic D)
  refine wittReduction S l.val F a (modelWittBase c D) (fun V =>
    perfectTilt c S ((toAdic D.rigid).op ⋙ adicPlus)
      (analyticScalars c (Specialization.scalars D) (rigid_analytic D)) V ?_)
  intro i
  apply adicPlus_regular
  have : CharZero c.C := charZero_of_injective_algebraMap (algebraMap ℚ_[l.val] c.C).injective
  exact Specialization.scalar_unit (i.unop.π ≫ Specialization.rigidBase D) l.val
    (Nat.cast_ne_zero.mpr l.property.ne_zero)

/-- On a model, reduction is induced by the mapping cone map of the Witt truncations. -/
theorem modelReduction_hom :
    let := finiteLimits (rigid_analytic D)
    WittReductionFormula S l.val F a (modelWittBase c D) (modelReduction c D) := by
  let := finiteLimits (rigid_analytic D)
  have h : ∀ V, PerfectRing ((F).obj.obj V) l.val := by
    intro V
    refine perfectTilt c S ((toAdic D.rigid).op ⋙ adicPlus)
      (analyticScalars c (Specialization.scalars D) (rigid_analytic D)) V ?_
    intro i
    apply adicPlus_regular
    have : CharZero c.C := charZero_of_injective_algebraMap (algebraMap ℚ_[l.val] c.C).injective
    exact Specialization.scalar_unit (i.unop.π ≫ Specialization.rigidBase D) l.val
      (Nat.cast_ne_zero.mpr l.property.ne_zero)
  exact wittReduction_formula S l.val F a (modelWittBase c D) h

end

section ReductionNaturality

/-- Naturality of `reductionIso` under a compatible pair of morphisms on coefficients and
quotient towers. -/
theorem reductionIso_natural {C : Type 2} [Category.{1} C] [Abelian C]
    (p : ℕ) {M M' : C} {T T' : ℕᵒᵖ ⥤ C}
    (q : (Functor.const ℕᵒᵖ).obj M ⟶ T) (q' : (Functor.const ℕᵒᵖ).obj M' ⟶ T')
    (h : pPowerDifferential p M ≫ q = 0) (h' : pPowerDifferential p M' ≫ q' = 0)
    (hs : (ShortComplex.mk _ _ h).ShortExact) (hs' : (ShortComplex.mk _ _ h').ShortExact)
    (φ : M ⟶ M') (ψ : T ⟶ T') (hcomm : (Functor.const ℕᵒᵖ).map φ ≫ q' = q ≫ ψ) :
    DerivedCategory.Plus.Q.map (pKoszulTowerMap p φ) ≫ (reductionIso p M' q' h' hs').hom =
      (reductionIso p M q h hs).hom ≫ DerivedCategory.Plus.Q.map ((inDegreeZero _).map ψ) := by
  let K := CochainComplex.singleFunctor (ℕᵒᵖ ⥤ C) 0
  let S₁ := (ShortComplex.mk _ _ h).map K
  let S₂ := (ShortComplex.mk _ _ h').map K
  let pMap : pPowerTower p M ⟶ pPowerTower p M' :=
    { app := fun _ => φ
      naturality := fun i j _ => by
        change (p ^ (i.unop - j.unop) • 𝟙 M) ≫ φ = φ ≫ (p ^ (i.unop - j.unop) • 𝟙 M')
        rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id] }
  let fSC : S₁ ⟶ S₂ :=
    { τ₁ := K.map pMap
      τ₂ := K.map ((Functor.const ℕᵒᵖ).map φ)
      τ₃ := K.map ψ
      comm₁₂ := by
        dsimp only [S₁, S₂, ShortComplex.map]
        rw [← K.map_comp, ← K.map_comp]
        congr 1
        apply NatTrans.ext
        funext i
        change φ ≫ (p ^ i.unop • 𝟙 M') = (p ^ i.unop • 𝟙 M) ≫ φ
        rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id]
      comm₂₃ := by
        dsimp only [S₁, S₂, ShortComplex.map]
        rw [← K.map_comp, ← K.map_comp, hcomm] }
  change DerivedCategory.Plus.Q.map (pKoszulTowerMap p φ) ≫
      DerivedCategory.Plus.Q.map
        (ObjectProperty.homMk (X := pKoszulTower p M') (Y := (inDegreeZero _).obj T')
          (CochainComplex.mappingCone.descShortComplex S₂)) =
    DerivedCategory.Plus.Q.map
        (ObjectProperty.homMk (X := pKoszulTower p M) (Y := (inDegreeZero _).obj T)
          (CochainComplex.mappingCone.descShortComplex S₁)) ≫
      DerivedCategory.Plus.Q.map ((inDegreeZero _).map ψ)
  rw [← DerivedCategory.Plus.Q.map_comp, ← DerivedCategory.Plus.Q.map_comp]
  congr 1
  apply ObjectProperty.hom_ext
  exact CochainComplex.mappingCone.map_descShortComplex S₁ S₂ fSC

/-- Naturality of `modelReduction` under compatible endomorphisms of the Witt module sheaf and
its truncated period tower. -/
theorem modelReduction_natural {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)
    (φ : formalPeriodModule c D ⟶ formalPeriodModule c D)
    (ψ : letI := finiteLimits (rigid_analytic D)
      periodTower (ProEtale.analyticData D.rigid (rigid_analytic D)) l.val
        (analyticTilted (rigid_analytic D) l.val)
        (tiltedConstants c (Specialization.scalars D) (rigid_analytic D))
        (modelWittBase c D) ⟶
      periodTower (ProEtale.analyticData D.rigid (rigid_analytic D)) l.val
        (analyticTilted (rigid_analytic D) l.val)
        (tiltedConstants c (Specialization.scalars D) (rigid_analytic D))
        (modelWittBase c D))
    (hcomm : letI := finiteLimits (rigid_analytic D)
      (Functor.const ℕᵒᵖ).map φ ≫
        truncateTower (ProEtale.analyticData D.rigid (rigid_analytic D)) l.val
          (analyticTilted (rigid_analytic D) l.val)
          (tiltedConstants c (Specialization.scalars D) (rigid_analytic D))
          (modelWittBase c D) =
      truncateTower (ProEtale.analyticData D.rigid (rigid_analytic D)) l.val
        (analyticTilted (rigid_analytic D) l.val)
        (tiltedConstants c (Specialization.scalars D) (rigid_analytic D))
        (modelWittBase c D) ≫ ψ) :
    letI := finiteLimits (rigid_analytic D)
    DerivedCategory.Plus.Q.map (pKoszulTowerMap l.val φ) ≫ (modelReduction c D).hom =
      (modelReduction c D).hom ≫ DerivedCategory.Plus.Q.map ((inDegreeZero _).map ψ) := by
  let := finiteLimits (rigid_analytic D)
  unfold modelReduction wittReduction
  exact reductionIso_natural l.val _ _ _ _ _ _ φ ψ hcomm

end ReductionNaturality

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
