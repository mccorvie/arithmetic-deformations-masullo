module

public import Masullo.PartII.Chapter2.Globalisation.SixDerived
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! # Detecting a degree-zero class after sheafification

Complete, Proposition II.2.3.1.2, pp. 165–166. A representative modulo s survives
sheafification if every covering sieve contains an arrow on which its restriction
is not divisible by s. On a terminal object this gives a global section.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Six
open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.DerivedTensor
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C]
variable (J : GrothendieckTopology C)
local notation "Mod" => (ModuleCat R : Type 1)
local notation "L" => presheafToSheaf J Mod
local notation "H" => globalSections R J

section
variable (W : C) (s c : R)

private def representative {ι : Type} {shape : ComplexShape ι}
    (P : HomologicalComplex (Cᵒᵖ ⥤ Mod) shape) (i j : ι) : Prop :=
  ∃ x : (P.X i).obj (op W), (∃ y, s • y = c • x) ∧
    (∃ y, s • y = (P.d i j).app (op W) x) ∧
    ∀ S ∈ J W, ∃ (U : C) (b : U ⟶ W), S b ∧
      ∀ y : (P.X i).obj (op U), s • y ≠ (P.X i).map b.op x

local notation "emb" => ComplexShape.embeddingUpNat

private theorem extend_class (P : CochainComplex (Cᵒᵖ ⥤ Mod) ℕ)
    (hx : representative J W s c P 0 1) :
    representative J W s c (P.extend emb) 0 1 := by
  let e := P.extendXIso emb (i := 0) (i' := 0) rfl
  let d := P.extendXIso emb (i := 1) (i' := 1) rfl
  obtain ⟨x, ⟨y, hy⟩, ⟨z, hz⟩, hn⟩ := hx
  let m := e.inv.app (op W)
  let n := d.inv.app (op W)
  refine ⟨m x, ⟨m y, ?_⟩, ⟨n z, ?_⟩, ?_⟩
  · exact (m.hom.map_smul s y).symm.trans ((congrArg m hy).trans (m.hom.map_smul _ _))
  · have he : e.inv ≫ (P.extend emb).d 0 1 = P.d 0 1 ≫ d.inv := by
      rw [P.extend_d_eq emb (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl]
      exact e.inv_hom_id_assoc _
    exact (n.hom.map_smul s z).symm.trans ((congrArg n hz).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app he.symm (op W)) x))
  · intro S hS
    obtain ⟨U, b, hb, hu⟩ := hn S hS
    refine ⟨U, b, hb, fun a ha => hu (e.hom.app (op U) a) ?_⟩
    have he : e.inv ≫ e.hom = 𝟙 _ := e.inv_hom_id
    refine ((e.hom.app (op U)).hom.map_smul s a).symm.trans ((congrArg _ ha).trans ?_)
    exact (ConcreteCategory.congr_hom (e.hom.naturality b.op) (m x)).trans
      (congrArg ((P.X 0).map b.op) (ConcreteCategory.congr_hom
        (NatTrans.congr_app he (op W)) x))

private theorem extend_regular (P : CochainComplex (Cᵒᵖ ⥤ Mod) ℕ)
    (hr : ∀ i U, IsSMulRegular ((P.X i).obj U) s) :
    Mono (s • 𝟙 (P.extend emb)) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  rw [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f]
  by_cases hi : ∃ n, (emb).f n = i
  · obtain ⟨n, hn⟩ := hi
    have (U : Cᵒᵖ) : Mono ((s • 𝟙 ((P.extend emb).X i)).app U) :=
      (ModuleCat.mono_iff_injective _).mpr
        ((((P.extendXIso emb hn).app U).toLinearEquiv.isSMulRegular_congr s).mpr (hr n U))
    exact NatTrans.mono_of_mono_app _
  · exact (P.isZero_extend_X emb i (not_exists.mp hi)).mono _

private theorem quotient_class {K V : CochainComplex (Cᵒᵖ ⥤ Mod) ℤ}
    (p : K ⟶ V) (w : (s • 𝟙 K) ≫ p = 0) (hS : (ShortComplex.mk _ p w).ShortExact)
    (hx : representative J W s c K 0 1) :
    ∃ x : (V.X 0).obj (op W), c • x = 0 ∧ (V.d 0 1).app (op W) x = 0 ∧
      ∀ S ∈ J W, ∃ (U : C) (b : U ⟶ W), S b ∧ (V.X 0).map b.op x ≠ 0 := by
  have he (i : ℤ) (U : Cᵒᵖ) (x : (K.X i).obj U) : (p.f i).app U x = 0 ↔ ∃ y, s • y = x := by
    let S := ShortComplex.mk _ p w
    let E := (evaluation _ Mod).obj U
    have h := ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS i).map_of_exact E
    refine ⟨(ShortComplex.moduleCat_exact_iff _).mp h.exact x, ?_⟩
    rintro ⟨y, rfl⟩
    exact ShortComplex.moduleCat_zero_apply ((S.map (HomologicalComplex.eval _ _ i)).map E) y
  obtain ⟨x, hy, hz, hn⟩ := hx
  refine ⟨(p.f 0).app (op W) x, ?_, ?_, ?_⟩
  · exact (((p.f 0).app (op W)).hom.map_smul c x).symm.trans ((he _ _ _).mpr hy)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (p.comm 0 1) (op W)) x).trans
      ((he _ _ _).mpr hz)
  · intro S hS'
    obtain ⟨U, b, hb, hu⟩ := hn S hS'
    refine ⟨U, b, hb, fun h => ?_⟩
    obtain ⟨y, hy⟩ := (he 0 (op U) ((K.X 0).map b.op x)).mp
      ((ConcreteCategory.congr_hom ((p.f 0).naturality b.op) x).trans h)
    exact hu y hy

private theorem global_class (hW : IsTerminal W) (V : CochainComplex (Cᵒᵖ ⥤ Mod) ℤ)
    (hx : ∃ x : (V.X 0).obj (op W), c • x = 0 ∧ (V.d 0 1).app (op W) x = 0 ∧
      ∀ S ∈ J W, ∃ (U : C) (b : U ⟶ W), S b ∧ (V.X 0).map b.op x ≠ 0) :
    ∃ x : (H).obj ((L).obj (V.X 0)), x ≠ 0 ∧ c • x = 0 ∧
      (H).map ((L).map (V.d 0 1)) x = 0 := by
  have : J.WEqualsLocallyBijective Mod := .ofEssentiallySmall J
  obtain ⟨x, hc, hd, hn⟩ := hx
  let m := (toSheafify J (V.X 0)).app (op W)
  have hm : m x ≠ 0 := by
    intro he
    have hs := Presheaf.equalizerSieve_mem J (toSheafify J (V.X 0)) (X := op W)
      x 0 (he.trans m.hom.map_zero.symm)
    obtain ⟨U, b, hb, hu⟩ := hn _ hs
    exact hu (Eq.trans hb (map_zero ((V.X 0).map b.op).hom))
  have hv : (sheafifyMap J (V.d 0 1)).app (op W) (m x) = 0 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (toSheafify_naturality J (V.d 0 1)).symm (op W)) x).trans
        ((congrArg ((toSheafify J (V.X 1)).app (op W)) hd).trans (map_zero _))
  let p (i : ℤ) := limit.π (sheafify J (V.X i)) (op W)
  have hp (i : ℤ) : IsIso (p i) := isIso_π_of_isInitial hW.op _
  obtain ⟨z, hz⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (hp 0)).2 (m x)
  refine ⟨z, fun h => hm (hz.symm.trans ((congrArg (p 0) h).trans (map_zero _))), ?_, ?_⟩
  · apply (ModuleCat.mono_iff_injective (p 0)).mp inferInstance
    exact ((p 0).hom.map_smul c z).trans ((congrArg (c • ·) hz).trans
      ((m.hom.map_smul c x).symm.trans ((congrArg m hc).trans
        (m.hom.map_zero.trans (p 0).hom.map_zero.symm))))
  · apply (ModuleCat.mono_iff_injective (p 1)).mp inferInstance
    exact (ConcreteCategory.congr_hom (limMap_π (sheafifyMap J (V.d 0 1)) (op W)) z).trans
      ((congrArg ((sheafifyMap J (V.d 0 1)).app (op W)) hz).trans
        (hv.trans (p 1).hom.map_zero.symm))

end

private theorem map_shortExact {B D : Type*} [Category* B] [Category* D]
    [Abelian B] [Abelian D] [Linear R B] [Linear R D]
    (F : B ⥤ D) [F.Additive] [F.Linear R] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K V : B} (s : R) (p : K ⟶ V) (w : (s • 𝟙 K) ≫ p = 0)
    (h : (ShortComplex.mk _ p w).ShortExact) :
    ∃ w' : (s • 𝟙 (F.obj K)) ≫ F.map p = 0, (ShortComplex.mk _ _ w').ShortExact := by
  rw [← F.map_id, ← F.map_smul]
  exact ⟨(ShortComplex.map (ShortComplex.mk _ p w) F).zero, h.map_of_exact F⟩

private theorem quotient_nonnegative (K V : CochainComplex (Cᵒᵖ ⥤ Mod) ℤ)
    [K.IsStrictlyGE 0] (p : K ⟶ V) [Epi p] :
    CochainComplex.IsStrictlyGE (((L).mapHomologicalComplex _).obj V) 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact (L).map_isZero (IsZero.of_epi (p.f i) (K.isZero_of_isStrictlyGE 0 i hi))

/-- A class on the terminal object, closed and killed by c modulo s, gives
nonzero c-torsion in reduced hypercohomology if its restrictions survive on
some member of every covering sieve. -/
public theorem of_section [(L).Linear R] [(H).Linear R]
    (P : CochainComplex (Cᵒᵖ ⥤ Mod) ℕ) (W : C) (hW : IsTerminal W)
    (s c : R) (hs : IsLeftRegular s) (hr : ∀ i U, IsSMulRegular ((P.X i).obj U) s)
    (hc : ∀ B : DerivedCategory Mod,
      let U := (DerivedCategory.singleFunctor Mod 0).obj (ModuleCat.of R R)
      let F := (canonicalDerivedTensorProductFunctor R).obj B
      F.map (s • 𝟙 U) = s • 𝟙 (F.obj U))
    (hx : ∃ x : (P.X 0).obj (op W), (∃ y, s • y = c • x) ∧
      (∃ y, s • y = (P.d 0 1).app (op W) x) ∧
      ∀ S ∈ J W, ∃ (U : C) (b : U ⟶ W), S b ∧
        ∀ y : (P.X 0).obj (op U), s • y ≠ (P.X 0).map b.op x) :
    let K : CochainComplex.Plus (Cᵒᵖ ⥤ Mod) :=
      ⟨P.extend ComplexShape.embeddingUpNat, 0, inferInstance⟩
    Submodule.torsionBy R ((cohomologyModule 0).obj ((derivedReduceBy (Ideal.span {s})).obj
      ((derivedGlobalSections R J).obj (DerivedCategory.Plus.Q.obj
        ((L).mapCochainComplexPlus.obj K))))) c ≠ ⊥ := by
  intro K
  let a := s • 𝟙 K.obj
  have : Mono a := extend_regular s P hr
  let V : CochainComplex (Cᵒᵖ ⥤ Mod) ℤ := cokernel a
  let p : K.obj ⟶ V := cokernel.π a
  have hS : (ShortComplex.mk _ p (cokernel.condition a)).ShortExact :=
    { exact := ShortComplex.exact_cokernel a }
  have : K.obj.IsStrictlyGE 0 := inferInstanceAs
    (CochainComplex.IsStrictlyGE (P.extend ComplexShape.embeddingUpNat) 0)
  have hz := quotient_nonnegative J K.obj V p
  let V' : CochainComplex.Plus (Sheaf J Mod) :=
    ⟨((L).mapHomologicalComplex _).obj V, 0, hz⟩
  have : V'.obj.IsStrictlyGE 0 := hz
  have : PreservesFiniteLimits (H) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J Mod ⋙ lim))
  obtain ⟨w, h⟩ := map_shortExact ((L).mapHomologicalComplex _) s p (cokernel.condition a) hS
  exact torsion (H) ((L).mapCochainComplexPlus.obj K) V' s c hs
    (((L).mapHomologicalComplex _).map p) w h hc (global_class J W c hW V
      (quotient_class J W s c p (cokernel.condition a) hS (extend_class J W s c P hx)))

end Masullo.PartII.Chapter2.Six
