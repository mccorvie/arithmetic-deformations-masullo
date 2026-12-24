module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Weight

/-!
# Passing from boundary representatives to the derived reduction

The first component of a closed pair detects its class modulo μ if
multiplication by μ is injective on the next term.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
open CategoryTheory Limits DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open scoped NormedField Valued
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "α" n:max => (fractionalCharacter c n - 1)

open TauCeti PeriodChart

section Strict
variable {A : Type} [CommRing A] (u : A) (K : CochainComplex (ModuleCat A) ℤ)

private theorem pairTest (i : ℤ) (hr : IsSMulRegular (K.X (i+1+1)) u)
    (z : etaTerm u K (i+1)) :
    reductionClass u K (i+1) z = 0 ↔ Boundary u (K.d i (i+1)).hom z.val.1 := by
  rw [reductionClass_zero]
  constructor
  · rintro ⟨a,b,h,_⟩
    exact ⟨a,-b,by rw [smul_neg,← sub_eq_add_neg]; exact h.symm⟩
  rintro ⟨a,b,h⟩
  refine ⟨a,-b,by rw [smul_neg,sub_neg_eq_add]; exact h.symm,?_⟩
  apply hr
  dsimp only
  rw [map_neg,neg_neg,← map_smul,← z.property.1,h,map_add,K.d_comp_d_apply,zero_add]

private theorem completeHomology (hd : ∀ i, TauCeti.IsDerivedComplete (Ideal.span {u}) (K.X i))
    (i : ℤ) : TauCeti.IsDerivedComplete (Ideal.span {u}) (K.homology i) := by
  let j := (ComplexShape.up ℤ).prev i
  let d := (K.d i (i+1)).hom
  let b := (K.d j i).hom.codRestrict (LinearMap.ker d)
    (fun x => K.d_comp_d_apply j i (i+1) x)
  let π := K.moduleCatKerHomologyClass (next ℤ i)
  have he : LinearMap.ker π = LinearMap.range b := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    refine (K.exact_inclusion_moduleCatKerHomologyClass (next ℤ i)
      (show (ComplexShape.up ℤ).prev i = j from rfl) x).trans ?_
    constructor
    · rintro ⟨⟨_,y,rfl⟩,rfl⟩
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨⟨_,y,rfl⟩,rfl⟩
  apply TauCeti.IsDerivedComplete.of_linearEquiv _ (π.quotKerEquivOfSurjective
    (K.moduleCatKerHomologyClass_surjective (next ℤ i)))
  rw [he]
  exact (hd j).quotient_range ((hd i).ker (hd (i+1)) d) b

end Strict

local notation "H" => homologyFunctor (ModuleCat W)
local notation "emb" => ComplexShape.embeddingUpNat

section Extension

private theorem transportBoundary {X Y X' Y' : ModuleCat W} (d : X ⟶ Y)
    (e : X' ≅ X) (f : Y' ≅ Y) (y : Y') :
    Boundary μ (e.hom ≫ d ≫ f.inv).hom y ↔ Boundary μ d.hom (f.hom y) := by
  constructor
  · rintro ⟨a,b,rfl⟩
    refine ⟨e.hom a,f.hom b,?_⟩
    rw [map_add,map_smul]
    exact congrArg (· + μ • f.hom b)
      (ConcreteCategory.congr_hom (show (e.hom ≫ d ≫ f.inv) ≫ f.hom = e.hom ≫ d by simp) a)
  rintro ⟨a,b,h⟩
  refine ⟨e.inv a,f.inv b,?_⟩
  have hh := congrArg f.inv h
  rw [← ModuleCat.comp_apply,f.hom_inv_id,ModuleCat.id_apply,map_add,map_smul] at hh
  change y = (e.hom ≫ d ≫ f.inv) (e.inv a) + μ • f.inv b
  rw [← ModuleCat.comp_apply,e.inv_hom_id_assoc]
  exact hh

variable (K : CochainComplex (ModuleCat (WittVector p.val (PreTilt 𝒪[c.C] p.val))) ℕ)
local notation "L" => K.extend emb

private theorem extendRegular (hr : ∀ i, IsSMulRegular (K.X i) μ)
    (j : ℤ) : IsSMulRegular ((L).X j) μ := by
  by_cases h : ∃ m, ComplexShape.embeddingUpNat.f m = j
  · obtain ⟨m,hm⟩ := h
    let f := (K.extendXIso emb hm).toLinearEquiv
    intro x y he
    exact f.injective (hr m ((map_smul f μ x).symm.trans ((congrArg f he).trans (map_smul f μ y))))
  · have := ModuleCat.isZero_iff_subsingleton.mp (K.isZero_extend_X emb j (not_exists.mp h))
    exact fun _ _ _ => Subsingleton.elim _ _

section Detection

variable {ι : Type} (Y : ι → CochainComplex (ModuleCat (WittVector p.val (PreTilt 𝒪[c.C] p.val))) ℕ)
    (f : ∀ z, K ⟶ Y z)

private theorem detectExtended
    (hμ : ∀ i (x : K.X i), (∀ z, ∃ y, μ • y = (f z).f i x) → ∃ y, μ • y = x)
    (hb : ∀ i (x : K.X (i+1)),
      (∀ z, Boundary μ ((Y z).d i (i+1)).hom ((f z).f (i+1) x)) →
      Boundary μ (K.d i (i+1)).hom x) (i : ℤ) (x : (L).X (i+1))
    (hx : ∀ z, Boundary μ (((Y z).extend emb).d i (i+1)).hom
      ((HomologicalComplex.extendMap (f z) emb).f (i+1) x)) :
    Boundary μ ((L).d i (i+1)).hom x := by
  by_cases h : ∃ m, ComplexShape.embeddingUpNat.f m = i
  · obtain ⟨m,hm⟩ := h
    have hm' : ComplexShape.embeddingUpNat.f (m+1) = i+1 := by simp [← hm]
    rw [K.extend_d_eq emb hm hm']
    apply (transportBoundary c _ _ _ _).mpr
    apply hb
    intro z
    specialize hx z
    rw [(Y z).extend_d_eq emb hm hm',HomologicalComplex.extendMap_f _ emb hm',
      transportBoundary] at hx
    rw [← ModuleCat.comp_apply,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id] at hx
    exact hx
  by_cases h' : ∃ m, ComplexShape.embeddingUpNat.f m = i+1
  · obtain ⟨m,hm⟩ := h'
    let g := (K.extendXIso emb hm).toLinearEquiv
    obtain ⟨y,hy⟩ := hμ m (g x) (fun z => by
      have := ModuleCat.isZero_iff_subsingleton.mp
        ((Y z).isZero_extend_X emb i (not_exists.mp h))
      obtain ⟨a,b,hb'⟩ := hx z
      change (HomologicalComplex.extendMap (f z) emb).f (i+1) x = _ at hb'
      rw [Subsingleton.elim a 0,map_zero,zero_add,HomologicalComplex.extendMap_f _ emb hm] at hb'
      let u := (Y z).extendXIso emb hm
      refine ⟨u.hom b,?_⟩
      dsimp only [u]
      rw [← map_smul,← hb',← ModuleCat.comp_apply,Category.assoc,Category.assoc,
        Iso.inv_hom_id,Category.comp_id]
      rfl)
    exact ⟨0,g.symm y,by rw [map_zero,zero_add,← map_smul,hy,g.symm_apply_apply]⟩
  have := ModuleCat.isZero_iff_subsingleton.mp (K.isZero_extend_X emb (i+1) (not_exists.mp h'))
  exact ⟨0,0,Subsingleton.elim _ _⟩

/-- Injectivity on cohomology of the derived reductions from boundary detection
in positive degrees and coefficient detection in degree zero. -/
public theorem injectiveOnReduction
    (hr : ∀ i, IsSMulRegular (K.X i) μ)
    (hμ : ∀ i (x : K.X i), (∀ z, ∃ y, μ • y = (f z).f i x) → ∃ y, μ • y = x)
    (hb : ∀ i (x : K.X (i+1)),
      (∀ z, Boundary μ ((Y z).d i (i+1)).hom ((f z).f (i+1) x)) →
      Boundary μ (K.d i (i+1)).hom x) (j : ℤ) :
    Function.Injective (fun x : (koszulModObj μ L).homology j => fun z =>
      HomologicalComplex.homologyMap
        ((koszulModComplex μ).map (HomologicalComplex.extendMap (f z) emb)) j x) := by
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  intro x y h
  apply sub_eq_zero.mp
  obtain ⟨v,hv⟩ := reductionClass_surj μ L (i+1) (x-y)
  rw [← hv]
  apply (pairTest μ L i (extendRegular c K hr _) v).mpr
  apply detectExtended c K Y f hμ hb
  intro z
  let g := HomologicalComplex.extendMap (f z) emb
  have hz : HomologicalComplex.homologyMap ((koszulModComplex μ).map g) (i+1)
      (reductionClass μ L (i+1) v) = 0 := by
    rw [hv]
    exact (map_sub (HomologicalComplex.homologyMap ((koszulModComplex μ).map g) (i+1)).hom
      x y).trans (sub_eq_zero.mpr (congrFun h z))
  rw [reductionClass_map] at hz
  obtain ⟨a,b,ha,_⟩ := (reductionClass_zero μ _ i _).mp hz
  exact ⟨a,-b,by rw [smul_neg,← sub_eq_add_neg]; exact ha.symm⟩

end Detection

private theorem extendTorsion
    (hr : ∀ i, IsSMulRegular (K.X i) μ)
    (hμ : ∀ i (x : K.X i), (∀ n, ∃ y, μ • y = (α n)^2 • x) → ∃ y, μ • y = x)
    (hb : ∀ i (x : K.X (i+1)), (∀ n, Boundary μ (K.d i (i+1)).hom ((α n)^2 • x)) →
      Boundary μ (K.d i (i+1)).hom x) (i : ℤ) :
    NoSimultaneousTorsion c ((koszulModObj μ L).homology (i+1)) := by
  have reg := extendRegular c K hr
  intro z hz
  obtain ⟨w,rfl⟩ := reductionClass_surj μ L (i+1) z
  have hw (n : ℕ) : Boundary μ ((L).d i (i+1)).hom ((α n)^2 • w.val.1) :=
    (pairTest μ L i (reg _) ((α n)^2 • w)).mp ((map_smul _ _ _).trans (hz n))
  apply (pairTest μ L i (reg _) w).mpr
  by_cases h : ∃ m, ComplexShape.embeddingUpNat.f m = i
  · obtain ⟨m,hm⟩ := h
    have hm' : ComplexShape.embeddingUpNat.f (m+1) = i+1 := by simp [← hm]
    rw [K.extend_d_eq emb hm hm'] at hw ⊢
    apply (transportBoundary c _ _ _ _).mpr
    apply hb m
    intro n
    rw [← map_smul]
    exact (transportBoundary c _ _ _ _).mp (hw n)
  have := ModuleCat.isZero_iff_subsingleton.mp (K.isZero_extend_X emb i (not_exists.mp h))
  by_cases h' : ∃ m, ComplexShape.embeddingUpNat.f m = i+1
  · obtain ⟨m,hm⟩ := h'
    let f := (K.extendXIso emb hm).toLinearEquiv
    obtain ⟨y,hy⟩ := hμ m (f w.val.1) (fun n => by
      obtain ⟨a,b,hb'⟩ := hw n
      rw [Subsingleton.elim a 0,map_zero,zero_add] at hb'
      exact ⟨f b,by rw [← map_smul,← hb',map_smul]⟩)
    exact ⟨0,f.symm y,by rw [map_zero,zero_add,← map_smul,hy,f.symm_apply_apply]⟩
  have := ModuleCat.isZero_iff_subsingleton.mp (K.isZero_extend_X emb (i+1) (not_exists.mp h'))
  exact ⟨0,0,Subsingleton.elim _ _⟩

private theorem extendComplete (hd : ∀ n, TauCeti.IsDerivedComplete (Ideal.span {(q : W)}) (K.X n))
    (i : ℤ) : TauCeti.IsDerivedComplete (Ideal.span {(q : W)}) ((L).X i) := by
  by_cases hi : ∃ n, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n,hn⟩ := hi
    exact (hd n).of_linearEquiv (K.extendXIso emb hn).symm.toLinearEquiv
  have := ModuleCat.isZero_iff_subsingleton.mp (K.isZero_extend_X emb i (not_exists.mp hi))
  rw [TauCeti.isDerivedComplete_iff]
  intro a ha
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

end Extension

section Model
variable {N : Type} [AddCommGroup N] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) N]
    {r : ℕ} (D : Fin r → Module.End (WittVector p.val (PreTilt 𝒪[c.C] p.val)) N)

/-- A μ-regular Koszul model with the boundary criterion controls the
derived reduction, also in degree zero and in negative degrees. -/
public theorem ofKoszulModel (hc : ∀ i j, Function.Commute (D i) (D j))
    (hm : DividedCoefficients c N) (hd : TauCeti.IsDerivedComplete (Ideal.span {(q : W)}) N)
    (hb : ∀ n (x : (Fin (n+1) ↪o Fin r) → N),
      (∀ j, Boundary μ (differential D n) ((α j)^2 • x)) → Boundary μ (differential D n) x)
    (C : DerivedCategory (ModuleCat W))
    (e : C ≅ Q.obj ((koszul D hc).extend emb)) :
    completeCohomology (q : W) C ∧ ∀ i, NoSimultaneousTorsion c ((modHomology μ i).obj C) := by
  let K := koszul D hc
  let L := K.extend emb
  constructor
  · intro i
    let f : (H i).obj C ≅ L.homology i := (H i).mapIso e ≪≫ (homologyFunctorFactors _ i).app L
    apply TauCeti.IsDerivedComplete.of_linearEquiv _ f.symm.toLinearEquiv
    refine completeHomology _ _ (extendComplete c K ?_) i
    intro n
    exact TauCeti.IsDerivedComplete.pi (M := fun _ : Fin n ↪o Fin r => N) (fun _ => hd)
  intro i
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  let f : (modHomology μ (j+1)).obj C ≅ (koszulModObj μ L).homology (j+1) :=
    (modHomology μ (j+1)).mapIso e ≪≫ (modHomologyFactors μ (j+1)).app L
  intro x hx
  apply f.toLinearEquiv.injective
  rw [map_zero]
  refine extendTorsion c K ?_ ?_ ?_ j _ (fun n => by rw [← map_smul,hx,map_zero])
  · exact fun _ _ _ h => funext fun I => hm.regular (congrFun h I)
  · intro n v hv
    choose y hy using hv
    choose z hz using fun I => muDivision c hm ((show (Fin n ↪o Fin r) → N from v) I)
      (fun m => ⟨_,congrFun (hy m) I⟩)
    exact ⟨z,funext hz⟩
  · intro n v
    simp only [K,koszul,CochainComplex.of_d,ModuleCat.hom_ofHom]
    exact hb n v

end Model

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
