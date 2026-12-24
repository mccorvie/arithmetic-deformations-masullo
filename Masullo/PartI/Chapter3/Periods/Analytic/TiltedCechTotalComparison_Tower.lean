module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Perfection
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Witt
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Sections
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Tower_Imports

/-!
# The coherent Witt reduction of the period sheaf

Paper: BMS Definition 5.4(vi) and the proof of the period sheaf lemma.
The truncation short exact sequences are compatible in the category
of towers. We use sectionwise surjectivity, so no exactness of products
of sheaves or of global sections is required.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open AnalyticSite ConstantsArrow CochainComplex
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Exact

variable {D : Type 1} [Category.{0} D] {J : GrothendieckTopology D}

private theorem sectionwise (S : ShortComplex (Sheaf J AddCommGrpCat.{1}))
    (hf : ∀ X, Function.Injective (S.f.hom.app X))
    (hg : ∀ X, Function.Surjective (S.g.hom.app X))
    (hex : ∀ X x, S.g.hom.app X x = 0 → ∃ y, S.f.hom.app X y = x) :
    S.ShortExact := by
  have hm : Mono S.f := by
    have : ∀ X, Mono (((sheafToPresheaf J _).map S.f).app X) :=
      fun X => (AddCommGrpCat.mono_iff_injective _).mpr (hf X)
    have : Mono ((sheafToPresheaf J _).map S.f) := NatTrans.mono_of_mono_app _
    exact (sheafToPresheaf J _).mono_of_mono_map this
  have he : Epi S.g := by
    have := Presheaf.isLocallySurjective_of_surjective J S.g.hom hg
    exact Sheaf.epi_of_isLocallySurjective S.g
  refine ShortComplex.ShortExact.mk' ?_ hm he
  rw [ShortComplex.exact_iff_epi_toCycles]
  have hi : ∀ X, Function.Injective (S.iCycles.hom.app X) := fun X => by
    have : Mono ((sheafToPresheaf J _).map S.iCycles) := inferInstance
    exact (AddCommGrpCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp this X)
  have : Presheaf.IsLocallySurjective J S.toCycles.hom :=
    Presheaf.isLocallySurjective_of_surjective J S.toCycles.hom fun X c => by
      obtain ⟨x, hx⟩ := hex X (S.iCycles.hom.app X c) (by
        change (S.iCycles ≫ S.g).hom.app X c = 0
        rw [S.iCycles_g]
        rfl)
      refine ⟨x, hi X ?_⟩
      change (S.toCycles ≫ S.iCycles).hom.app X x = _
      rw [S.toCycles_i]
      exact hx
  exact Sheaf.epi_of_isLocallySurjective S.toCycles

private theorem exact_tower {C : Type 2} [Category.{1} C] [Abelian C]
    (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : ∀ n, (S.map ((evaluation _ _).obj n)).ShortExact) : S.ShortExact := by
  have : ∀ n, Mono (S.f.app n) := fun n => (h n).mono_f
  have : ∀ n, Epi (S.g.app n) := fun n => (h n).epi_g
  refine ShortComplex.ShortExact.mk' ?_
    (NatTrans.mono_of_mono_app S.f)
    (NatTrans.epi_of_epi_app S.g)
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun k => ?_
  exact ((ShortComplex.exact_iff_isZero_homology _).mp (h k).exact).of_iso
    (S.mapHomologyIso ((evaluation _ _).obj k)).symm

private theorem nsmul_apply (M : Sheaf J AddCommGrpCat.{1}) (n : ℕ)
    (V : Dᵒᵖ) (x : M.obj.obj V) :
    (n • 𝟙 M).hom.app V x = n • x := by
  change (((sheafToPresheaf J _).map (n • 𝟙 M)).app V).hom x = _
  rw [Functor.map_nsmul, (sheafToPresheaf J _).map_id, NatTrans.app_nsmul,
    NatTrans.id_app, AddCommGrpCat.hom_nsmul]
  rfl

variable (p : ℕ) [hp : Fact p.Prime] {R : Type 1} [CommRing R] [PerfectRing R p]

private theorem regular (hz : (p : R) = 0) (n : ℕ) :
    Function.Injective fun x : WittVector p R => p ^ n • x := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact fun _ _ _ => WittVector.ext fun _ => h.elim _ _
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
  intro x y e
  dsimp only at e
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow] at e
  have hreg : (p : WittVector p R) ^ n ∈ (WittVector p R)⁰ :=
    pow_mem WittVector.p_mem_nonZeroDivisors n
  exact (mul_cancel_left_mem_nonZeroDivisors hreg).mp e

private theorem truncate_zero (hz : (p : R) = 0) (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n x = 0 ↔ ∃ y, p ^ n • y = x := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact iff_of_true (TruncatedWittVector.ext fun _ => h.elim _ _)
      ⟨0, WittVector.ext fun _ => h.elim _ _⟩
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
  rw [← RingHom.mem_ker, WittVector.ker_truncate, Ideal.mem_span_singleton]
  simp only [nsmul_eq_mul, Nat.cast_pow]
  exact exists_congr fun _ => eq_comm

variable (F : Sheaf J CommRingCat.{1})

/-- The compatible truncation projections from the constant Witt sheaf tower. -/
def truncations :
    (Functor.const ℕᵒᵖ).obj (additiveSheaf (wittSheaf p F)) ⟶ finiteWittTower p F where
  app n :=
    { hom :=
      { app := fun X => AddCommGrpCat.ofHom (WittVector.truncate n.unop).toAddMonoidHom
        naturality := fun X Y f => ConcreteCategory.hom_ext _ _ fun x =>
          (TruncatedWittVector.map_wittVector_truncate n.unop (F.obj.map f).hom x).symm } }
  naturality n m f := by
    ext X x
    exact (TruncatedWittVector.truncate_wittVector_truncate (leOfHom f.unop) x).symm

private theorem exact_reductions {M : ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{1}}
    (d : M ⟶ (Functor.const ℕᵒᵖ).obj (additiveSheaf (wittSheaf p F)))
    (hd : ∀ n (U : Dᵒᵖ), Function.Injective ((d.app n).hom.app U))
    (he : ∀ n (U : Dᵒᵖ) x, ((truncations p F).app n).hom.app U x = 0 ↔
      ∃ y, (d.app n).hom.app U y = x) :
    ∃ h : d ≫ truncations p F = 0, (ShortComplex.mk d (truncations p F) h).ShortExact := by
  have h : d ≫ truncations p F = 0 := by
    ext n U x
    exact (he n U _).mpr ⟨x, rfl⟩
  refine ⟨h, exact_tower _ fun n => sectionwise _ (hd n) ?_ (fun U x => (he n U x).mp)⟩
  exact fun U => WittVector.truncate_surjective p n.unop (F.obj.obj U)

end Exact

section Shift

/-- Drop level zero from an inverse sequence. -/
@[expose] def successor : ℕᵒᵖ ⥤ ℕᵒᵖ where
  obj n := op (n.unop + 1)
  map f := (homOfLE (Nat.succ_le_succ (leOfHom f.unop))).op

/-- Restriction from the tail of an inverse sequence to the sequence. -/
@[expose] def transition {C : Type*} [Category* C] (T : ℕᵒᵖ ⥤ C) : successor ⋙ T ⟶ T where
  app n := T.map (homOfLE (Nat.le_succ n.unop)).op
  naturality _ _ _ := by
    dsimp only [Functor.comp_map]
    erw [← T.map_comp, ← T.map_comp]
    congr 1

variable (p : ℕ) [hp : Fact p.Prime] {R : Type 1} [CommRing R] [PerfectRing R p]

private theorem mul_lift (hz : (p : R) = 0) (n : ℕ) :
    ∃ f : TruncatedWittVector p n R →+ TruncatedWittVector p (n+1) R,
      ∀ x : WittVector p R, f (WittVector.truncate n x) =
        WittVector.truncate (n+1) (p • x) := by
  let a := (WittVector.truncate (p := p) (R := R) n).toAddMonoidHom
  let b := p • (WittVector.truncate (p := p) (R := R) (n+1)).toAddMonoidHom
  have h : a.ker ≤ b.ker := by
    intro x hx
    obtain ⟨y,rfl⟩ := (truncate_zero p hz n x).mp hx
    change p • WittVector.truncate (n+1) (p ^ n • y) = 0
    rw [← map_nsmul, ← mul_smul, ← pow_succ']
    exact (truncate_zero p hz (n+1) _).mpr ⟨y,rfl⟩
  have hs : Function.Surjective a := WittVector.truncate_surjective p n R
  refine ⟨a.liftOfSurjective hs ⟨b,h⟩, fun x => ?_⟩
  rw [map_nsmul]
  exact a.liftOfRightInverse_comp_apply (Function.surjInv hs)
    (Function.rightInverse_surjInv hs) ⟨b,h⟩ x

private theorem mul_injective (hz : (p : R) = 0) (n : ℕ)
    (f : TruncatedWittVector p n R →+ TruncatedWittVector p (n+1) R)
    (hf : ∀ x : WittVector p R, f (WittVector.truncate n x) =
      WittVector.truncate (n+1) (p • x)) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x h
  obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p n R x
  rw [hf, truncate_zero p hz] at h
  obtain ⟨z,hz'⟩ := h
  rw [pow_succ', mul_smul] at hz'
  have hinj := regular p hz 1
  rw [pow_one] at hinj
  exact (truncate_zero p hz n y).mpr ⟨z,hinj hz'⟩

private theorem coeff_zero (hz : (p : R) = 0) (x : WittVector p R) :
    WittVector.constantCoeff x = 0 ↔ ∃ y, p • y = x := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact iff_of_true (h.elim _ _) ⟨0, WittVector.ext fun _ => h.elim _ _⟩
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
  rw [← RingHom.mem_ker, WittVector.ker_constantCoeff, Ideal.mem_span_singleton]
  simp only [nsmul_eq_mul]
  exact exists_congr fun _ => eq_comm

variable {D : Type 1} [Category.{0} D] {J : GrothendieckTopology D}
  (F : Sheaf J CommRingCat.{1})

local notation "T" => finiteWittTower p F

private def coeffAt (n : ℕ) : (T).obj (op (n+1)) ⟶ additiveSheaf F where
  hom :=
    { app := fun _ => AddCommGrpCat.ofHom
        (TruncatedWittVector.constantCoeff (n := n+1)).toAddMonoidHom
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x =>
        TruncatedWittVector.constantCoeff_map (n := n+1) (F.obj.map f).hom x }

private def zeroth : successor ⋙ T ⟶ (Functor.const ℕᵒᵖ).obj (additiveSheaf F) where
  app n := coeffAt p F n.unop
  naturality n m f := by
    ext V x
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p (n.unop+1) (F.obj.obj V) x
    change TruncatedWittVector.constantCoeff (TruncatedWittVector.truncate
      (Nat.succ_le_succ (leOfHom f.unop)) (WittVector.truncate _ y)) =
        TruncatedWittVector.constantCoeff (WittVector.truncate (n.unop+1) y)
    rw [TruncatedWittVector.truncate_wittVector_truncate,
      TruncatedWittVector.constantCoeff_wittVector_truncate,
      TruncatedWittVector.constantCoeff_wittVector_truncate]

/-- The short exact sequence from a Witt tower to its tail, with constant
quotient the original sheaf. Returning along the restriction gives multiplication by p. -/
theorem tail_shortExact (hF : ∀ V, PerfectRing (F.obj.obj V) p)
    (hz : ∀ V, (p : F.obj.obj V) = 0) :
    ∃ (f : T ⟶ successor ⋙ T)
      (g : successor ⋙ T ⟶ (Functor.const ℕᵒᵖ).obj (additiveSheaf F)) (h : f ≫ g = 0),
      (ShortComplex.mk f g h).ShortExact ∧ f ≫ transition T = p • 𝟙 T := by
  have h (n : ℕ) (V : Dᵒᵖ) := mul_lift p (hz V) n
  choose a ha using h
  let f : T ⟶ successor ⋙ T :=
    { app := fun n =>
        { hom :=
          { app := fun V => AddCommGrpCat.ofHom (a n.unop V)
            naturality := by
              intro V U r
              apply ConcreteCategory.hom_ext
              intro x
              obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p n.unop (F.obj.obj V) x
              change a _ _ (TruncatedWittVector.map _ (F.obj.map r).hom
                (WittVector.truncate _ y)) =
                TruncatedWittVector.map _ (F.obj.map r).hom (a _ _ (WittVector.truncate _ y))
              rw [TruncatedWittVector.map_wittVector_truncate, ha, ha,
                TruncatedWittVector.map_wittVector_truncate, map_nsmul (WittVector.map _)] } }
      naturality := by
        intro n m r
        ext V x
        obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p n.unop (F.obj.obj V) x
        change a _ _ (TruncatedWittVector.truncate (leOfHom r.unop) (WittVector.truncate _ y)) =
          TruncatedWittVector.truncate (Nat.succ_le_succ (leOfHom r.unop))
            (a _ _ (WittVector.truncate _ y))
        rw [TruncatedWittVector.truncate_wittVector_truncate, ha, ha,
          TruncatedWittVector.truncate_wittVector_truncate] }
  have hzero : f ≫ zeroth p F = 0 := by
    ext n V x
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p n.unop (F.obj.obj V) x
    change TruncatedWittVector.constantCoeff (a n.unop V (WittVector.truncate _ y)) = 0
    rw [ha, TruncatedWittVector.constantCoeff_wittVector_truncate]
    exact (coeff_zero p (hz V) _).mpr ⟨y,rfl⟩
  refine ⟨f,zeroth p F,hzero,exact_tower _ fun n => sectionwise _ ?_ ?_ ?_, ?_⟩
  · exact fun V => mul_injective p (hz V) n.unop _ (ha _ _)
  · exact fun V => TruncatedWittVector.constantCoeff_surjective (n := n.unop+1) (p := p) (A := F.obj.obj V)
  · intro V x hx
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p (n.unop+1) (F.obj.obj V) x
    change TruncatedWittVector.constantCoeff (WittVector.truncate (n.unop+1) y) = 0 at hx
    rw [TruncatedWittVector.constantCoeff_wittVector_truncate] at hx
    obtain ⟨z,rfl⟩ := (coeff_zero p (hz V) y).mp hx
    exact ⟨WittVector.truncate _ z, ha _ _ z⟩
  · ext n V x
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p n.unop (F.obj.obj V) x
    rw [NatTrans.app_nsmul, NatTrans.id_app]
    refine Eq.trans ?_ (nsmul_apply ((T).obj n) p V (WittVector.truncate n.unop y)).symm
    change TruncatedWittVector.truncate (Nat.le_succ n.unop)
      (a n.unop V (WittVector.truncate _ y)) = p • WittVector.truncate n.unop y
    rw [ha, TruncatedWittVector.truncate_wittVector_truncate, map_nsmul]

end Shift

section Cone

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
    (G : C ⥤ D) [G.Additive] {X Y : C} (f : X ⟶ Y) {Z : D} (g : G.obj Y ⟶ Z)

private theorem cone_comparison (h : G.map f ≫ g = 0)
    (hs : (ShortComplex.mk (G.map f) g h).ShortExact) :
    ∃ a : (G.mapHomologicalComplex (.up ℤ)).obj
        (mappingCone ((CochainComplex.singleFunctor C 0).map f)) ⟶
          (CochainComplex.singleFunctor D 0).obj Z, QuasiIso a := by
  let T := CochainComplex.singleFunctor D 0
  let s := CochainComplex.singleFunctor C 0
  let H := G.mapHomologicalComplex (.up ℤ)
  let e := HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0
  have he : H.map (s.map f) ≫ e.hom.app Y = e.hom.app X ≫ T.map (G.map f) := e.hom.naturality f
  let S := ShortComplex.mk (H.map (s.map f)) (e.hom.app Y ≫ T.map g) (by
    rw [← Category.assoc, he, Category.assoc, ← T.map_comp, h, T.map_zero, comp_zero])
  have hS : S.ShortExact := by
    have i : S ≅ (ShortComplex.mk (G.map f) g h).map T :=
      ShortComplex.isoMk (e.app X) (e.app Y) (Iso.refl _) he.symm (Category.comp_id _).symm
    exact ShortComplex.shortExact_of_iso i.symm (hs.map_of_exact T)
  have hq := mappingCone.quasiIso_descShortComplex hS
  exact ⟨(mappingCone.mapHomologicalComplexIso (s.map f) G).hom ≫
    mappingCone.descShortComplex S, by infer_instance⟩

end Cone

section Analytic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {X : AdicSpace.{0}} (b : 𝒪[c.C] →+* adicPlus.obj (op X))

local notation "q" => (p : ℕ)
local notation "J" hX:max => ProEtale.analyticTopology X hX
local notation "F" hX:max => analyticTilted hX q
local notation "M" hX:max => analyticPeriodModule c b hX
local notation "G" hX:max => moduleForget (J hX) (ULift (Ainf c) : Type 1)
local notation "U" hX:max => levelwise (G hX)

local instance moduleForgetAdditive (A : Type 1) [CommRing A]
    {D : Type 1} [Category.{0} D] (K : GrothendieckTopology D) : (moduleForget K A).Additive :=
  ⟨fun {_ _ _ _} => rfl⟩

private theorem differential_app (hX : X.IsLocallyNoetherianAnalytic) (n : ℕᵒᵖ) (V : (AnalyticProEtale X hX)ᵒᵖ)
    (x : WittVector q ((F hX).obj.obj V)) :
    (((U hX).map (pPowerDifferential q (M hX))).app n).hom.app V x = q ^ n.unop • x := by
  change ((G hX).map (q ^ n.unop • 𝟙 (M hX))).hom.app V x = _
  rw [Functor.map_nsmul, (G hX).map_id]
  exact nsmul_apply ((G hX).obj (M hX)) _ _ _

/-- Multiplication by any power of the prime is regular on every section. -/
theorem period_regular (hX : X.IsLocallyNoetherianAnalytic) (n : ℕ) (V : (AnalyticProEtale X hX)ᵒᵖ) :
    Function.Injective fun x : (M hX).obj.obj V => q ^ n • x := by
  have := analyticTilted_perfect c b hX V
  exact regular q (analyticTilted_cast_zero c b hX V) n

/-- Short exact sequence of towers of sheaves, with multiplication by
p to the power of the level as first map and Witt truncation as second map. -/
theorem period_shortExact (hX : X.IsLocallyNoetherianAnalytic) :
    ∃ h : (U hX).map (pPowerDifferential q (M hX)) ≫ truncations q (F hX) = 0,
      (ShortComplex.mk ((U hX).map (pPowerDifferential q (M hX))) (truncations q (F hX)) h).ShortExact := by
  apply exact_reductions q (F hX)
  · intro n V x y e
    exact period_regular c b hX n.unop V ((differential_app c b hX n V x).symm.trans
      (e.trans (differential_app c b hX n V y)))
  · intro n V x
    have := analyticTilted_perfect c b hX V
    refine (truncate_zero q (analyticTilted_cast_zero c b hX V) n.unop x).trans ?_
    exact exists_congr fun y => (congrArg (· = x) (differential_app c b hX n V y).symm).to_iff

/-- Paper: BMS Definition 5.4(vi). After forgetting scalars the entire
Koszul complex of towers maps quasi-isomorphically to the finite Witt tower. -/
theorem periodTower_quasiIso (hX : X.IsLocallyNoetherianAnalytic) :
    ∃ a : ((U hX).mapHomologicalComplex (.up ℤ)).obj (pKoszulTower q (M hX)).obj ⟶
      (CochainComplex.singleFunctor _ 0).obj (finiteWittTower q (F hX)), QuasiIso a := by
  obtain ⟨h,he⟩ := period_shortExact c b hX
  exact cone_comparison (U hX) (pPowerDifferential q (M hX)) (truncations q (F hX)) h he

end Analytic

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
