module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_KoszulSeparated
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedCovering

/-!
# Detection modulo μ on principal covers of a framed chart

Paper: Complete Theorem I.3.5.3.1, pp. 102–103, BMS §9.2, Lemma 9.13 and Proposition 9.14.
After projection to a fractional weight the differential modulo μ has scalar entries.
We choose their common factor over the coefficient ring, so the divided differential
commutes with restriction. Two tests for divisibility then detect boundaries, including
when one of the localized rings vanishes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open CategoryTheory CategoryTheory.Limits Opposite Ideal KummerTorus EtaleKummerTower TauCeti
open LocalizedTower AOmega AOmega.FormalLeg EnlargedKummer Masullo.ADI.Scholze AOmega.ModMuBypass
open PeriodChart DerivedCategory AOmega.PrincipalCech
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section Restriction

open HomologicalComplex

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A]
  {b V : B} (j : V ⟶ b) (K : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℕ)

local notation "emb" => ComplexShape.embeddingUpNat

private theorem evalExtend (o : Option ℕ) :
    ((evaluation Bᵒᵖ (ModuleCat.{1} A)).map j.op).app (extend.X K o) ≫
        (mapExtendXIso ((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op V)) K o).hom =
      (mapExtendXIso ((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b)) K o).hom ≫
        extend.mapX ((NatTrans.mapHomologicalComplex
          ((evaluation Bᵒᵖ (ModuleCat.{1} A)).map j.op) (.up ℕ)).app K) o := by
  cases o with
  | none =>
    exact (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b)).map_isZero (Limits.isZero_zero _)).eq_of_src _ _
  | some i =>
    rw [mapExtendXIso_hom_some, mapExtendXIso_hom_some]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

private def atOpen (U : B) : CochainComplex (ModuleCat.{1} A) ℕ :=
  (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op U)).mapHomologicalComplex _).obj K

private def onRestriction : atOpen K b ⟶ atOpen K V :=
  (NatTrans.mapHomologicalComplex ((evaluation Bᵒᵖ (ModuleCat.{1} A)).map j.op) (.up ℕ)).app K

private theorem extend_restrict :
    (restrictValue j).app (Q.obj (K.extend emb)) ≫ (extendValueIso V K).hom =
      (extendValueIso b K).hom ≫ Q.map (extendMap (onRestriction j K) emb) := by
  let evV := (evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op V)
  let evB := (evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b)
  let res := (evaluation Bᵒᵖ (ModuleCat.{1} A)).map j.op
  let r := (NatTrans.mapHomologicalComplex res (.up ℤ)).app (K.extend emb)
  have hr : r ≫ (mapExtendIso evV K emb).hom =
      (mapExtendIso evB K emb).hom ≫ extendMap (onRestriction j K) emb := by
    refine hom_ext _ _ fun i => ?_
    erw [comp_f, comp_f, mapExtendIso_hom_f, mapExtendIso_hom_f]
    exact evalExtend j K ((emb).r i)
  have h := NatTrans.mapDerivedCategory_app_Q_obj res (K.extend emb)
  refine (congrArg (· ≫ _) h).trans ?_
  change ((evB.mapDerivedCategoryFactors.app (K.extend emb)).hom ≫ Q.map r ≫
      (evV.mapDerivedCategoryFactors.app (K.extend emb)).inv) ≫
    (evV.mapDerivedCategoryFactors.app (K.extend emb)).hom ≫
      Q.map (mapExtendIso evV K emb).hom =
    ((evB.mapDerivedCategoryFactors.app (K.extend emb)).hom ≫
      Q.map (mapExtendIso evB K emb).hom) ≫ Q.map (extendMap (onRestriction j K) emb)
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact (congrArg (_ ≫ ·) ((Q.map_comp _ _).symm.trans
    ((congrArg Q.map hr).trans (Q.map_comp _ _)))).trans (Category.assoc _ _ _).symm

variable (f : A)

private def reductionAt (U : B) (i : ℤ) :
    (modHomology f i).obj ((valueAt U).obj (Q.obj (K.extend emb))) ≅
      (koszulModObj f ((atOpen K U).extend emb)).homology i :=
  (modHomology f i).mapIso (extendValueIso U K) ≪≫ (modHomologyFactors f i).app _

private theorem reduction_restrict (i : ℤ) :
    (modHomology f i).map ((restrictValue j).app (Q.obj (K.extend emb))) ≫
        (reductionAt K f V i).hom =
      (reductionAt K f b i).hom ≫ HomologicalComplex.homologyMap ((koszulModComplex f).map
        (extendMap (onRestriction j K) emb)) i := by
  have h₁ := congrArg (fun r => (modHomology f i).map r) (extend_restrict j K)
  have h₂ := (modHomologyFactors f i).hom.naturality (extendMap (onRestriction j K) emb)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (((modHomology f i).map_comp _ _).symm.trans
    (h₁.trans ((modHomology f i).map_comp _ _)))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

variable {n : ℕ} {P : Bᵒᵖ ⥤ ModuleCat.{1} A} (δ : Fin n → (P ⟶ P))

private theorem boundary_atOpen (h : ∀ i k, δ i ≫ δ k = δ k ≫ δ i) (U : B) (m : ℕ)
    (x : (Fin (m + 1) ↪o Fin n) → P.obj (op U)) :
    BoundaryMod f ((atOpen (koszulPresheaf P δ h) U).d m (m + 1)) x ↔
      KoszulBoundary f U δ m x := by
  have he : (atOpen (koszulPresheaf P δ h) U).d m (m + 1) =
      ModuleCat.ofHom (koszulDifferential (fun k => ((δ k).app (op U)).hom) m) :=
    congrArg (fun r : (koszulPresheaf P δ h).X m ⟶ (koszulPresheaf P δ h).X (m + 1) =>
      r.app (op U)) (CochainComplex.of_d _ _ m)
  rw [he]
  exact Iff.rfl

/-- Detection on the derived reduction from detection on representatives in all degrees. -/
private theorem detectRestrictions (h : ∀ i k, δ i ≫ δ k = δ k ≫ δ i)
    {ι : Type} (U : ι → B) (a : ∀ t, U t ⟶ b) (hr : IsSMulRegular (P.obj (op b)) f)
    (hf : ∀ x : P.obj (op b), (∀ t, ∃ y, f • y = (P.map (a t).op).hom x) → ∃ y, f • y = x)
    (hb : ∀ m (x : (Fin (m + 1) ↪o Fin n) → P.obj (op b)),
      (∀ t, KoszulBoundary f (U t) δ m (fun I => (P.map (a t).op).hom (x I))) →
        KoszulBoundary f b δ m x) (i : ℤ)
    (x : (modHomology f i).obj ((valueAt b).obj (Q.obj (koszulCochains P δ h))))
    (hx : ∀ t, (modHomology f i).map ((restrictValue (a t)).app
      (Q.obj (koszulCochains P δ h))) x = 0) : x = 0 := by
  let L := koszulPresheaf P δ h
  have key := reduction_injective f (atOpen L b) (fun t => atOpen L (U t))
    (fun t => onRestriction (a t) L)
    (fun m _ _ e => funext fun I : Fin m ↪o Fin n => hr (congrFun e I))
    (fun m v hv => by
      choose y hy using hv
      choose z hz using fun I : Fin m ↪o Fin n => hf
        ((show (Fin m ↪o Fin n) → P.obj (op b) from v) I) fun t =>
          ⟨(show (Fin m ↪o Fin n) → P.obj (op (U t)) from y t) I, congrFun (hy t) I⟩
      exact ⟨z, funext hz⟩)
    (fun m v hv => (boundary_atOpen f δ h b m v).mpr
      (hb m v fun t => (boundary_atOpen f δ h (U t) m _).mp (hv t))) i
  let e := reductionAt L f b i
  refine (map_eq_zero_iff e.toLinearEquiv e.toLinearEquiv.injective).mp ?_
  refine key _ fun t => ?_
  have hn := ConcreteCategory.congr_hom (reduction_restrict (a t) L f i) x
  exact hn.symm.trans ((congrArg (reductionAt L f (U t) i).hom (hx t)).trans (map_zero _))

end Restriction

section Scalars
open CochainComplex

variable {k : Type} [CommRing k] {r : ℕ}

/-- Take the divided entries on the coefficient ring itself. This makes their choice
independent of both the module and the principal open. -/
private theorem scalarFactors (a : Fin r → k) (u : k)
    (h : (∀ i, a i • (LinearMap.id : Module.End k k) = 0) ∨
      ∃ (f g : k) (G : Fin r → Module.End k k) (t : Fin r),
        f * g = u ∧ (∀ i j, Function.Commute (G i) (G j)) ∧
        Function.Bijective (G t) ∧ ∀ i x, (a i • (LinearMap.id : Module.End k k)) x = f • G i x) :
    (∀ i, a i = 0) ∨ ∃ (f g : k) (d : Fin r → k) (t : Fin r),
      f * g = u ∧ IsUnit (d t) ∧ ∀ i, a i = f * d i := by
  rcases h with hz | ⟨f, g, G, t, he, _, ht, hG⟩
  · left
    intro i
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one,
      LinearMap.zero_apply] using LinearMap.congr_fun (hz i) 1
  right
  refine ⟨f, g, fun i => G i 1, t, he, ?_, fun i => ?_⟩
  · obtain ⟨y, hy⟩ := ht.2 1
    exact IsUnit.of_mul_eq_one_right y (by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, hy])
  · simpa only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one] using hG i 1

variable (M : Type) [AddCommGroup M] [Module k M]

private def entries (a : Fin r → k) (i : Fin r) : Module.End k M := a i • LinearMap.id

variable {M}

local notation "E" n:max => ((Fin n ↪o Fin r) → M)
local notation "D" a:max => koszulDifferential (entries M a)

private theorem dividedPrimitive (d : Fin r → k) (t : Fin r) (ht : IsUnit (d t))
    (n : ℕ) (x : E (n + 1)) (hx : (D d) (n + 1) x = 0) : ∃ y, (D d) n y = x := by
  have hc : ∀ i j, Function.Commute (entries M d i) (entries M d j) :=
    fun i j v => smul_comm (d i) (d j) v
  let K := koszul (entries M d) hc
  have hz : K.d (n + 1) (n + 1 + 1) x = 0 := by
    simp only [K, koszul, CochainComplex.of_d]
    exact hx
  let v := K.moduleCatCyclesMk x (n + 1 + 1) (next ℕ (n + 1)) hz
  have hbij : Function.Bijective (entries M d t) := ht.smul_bijective
  have hv := koszul_cohomology_killed (entries M d) hc t hbij.1 (1 : k)
    (fun y => hbij.2 (1 • y)) _ (K.homologyπ (n + 1) v)
  rw [one_smul] at hv
  have h := (K.moduleCat_homologyπ_eq_zero_iff_exists_d_eq
    ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)) v).mp hv
  rw [show K.iCycles (n + 1) v = x from K.iCycles_moduleCatCyclesMk _ x _ _ hz] at h
  simp only [K, koszul, CochainComplex.of_d] at h
  exact h

private theorem dividedSquare (d : Fin r → k) (n : ℕ) (x : E n) :
    (D d) (n + 1) ((D d) n x) = 0 :=
  LinearMap.congr_fun (koszulDifferential_sq (entries M d)
    (fun i j v => smul_comm (d i) (d j) v) n) x

private theorem factorDifferential {f : k} {a d : Fin r → k} (ha : ∀ i, a i = f * d i)
    (n : ℕ) (v : E n) : (D a) n v = f • (D d) n v := by
  funext I
  simp only [koszulDifferential_apply, entries, LinearMap.smul_apply, LinearMap.id_apply,
    ha, mul_smul, Pi.smul_apply, Finset.smul_sum, smul_comm f (_ : ℤ)]

/-- The two divisibility tests of the single-weight argument in
`ModMuCechDecalageBypass_Weight`, with the same divided scalars on every open. -/
private theorem boundaryTests {u f g : k} (he : f * g = u) (hr : IsSMulRegular M u)
    {a d : Fin r → k} (t : Fin r) (ht : IsUnit (d t)) (ha : ∀ i, a i = f * d i)
    (n : ℕ) (x : E (n + 1)) :
    Boundary u ((D a) n) x ↔ (∃ y, f • y = x) ∧ (∃ z, u • z = (D d) (n + 1) x) := by
  constructor
  · rintro ⟨b, y, rfl⟩
    rw [factorDifferential ha]
    exact ⟨⟨(D d) n b + g • y, by rw [smul_add, ← mul_smul, he]⟩,
      ⟨(D d) (n + 1) y, by rw [map_add, map_smul, dividedSquare, smul_zero, zero_add, map_smul]⟩⟩
  rintro ⟨⟨y, rfl⟩, z, hz⟩
  have hu {ι : Type} : Function.Injective (fun v : ι → M => u • v) :=
    fun _ _ h => funext fun j => hr (congrFun h j)
  have hzero : (D d) (n + 2) z = 0 := by
    apply hu
    dsimp only
    rw [← map_smul, hz, dividedSquare, smul_zero]
  obtain ⟨w, rfl⟩ := dividedPrimitive d t ht (n + 1) z hzero
  have hy : (D d) (n + 1) (y - g • w) = 0 := by
    rw [map_sub, map_smul, sub_eq_zero]
    apply hu
    dsimp only
    rw [← he, mul_smul, mul_smul, smul_comm f g, ← map_smul, ← hz, smul_comm g u, ← he, mul_smul]
  obtain ⟨b, hb⟩ := dividedPrimitive d t ht n _ hy
  exact ⟨b, w, by rw [factorDifferential ha, hb, smul_sub, ← mul_smul, he, sub_add_cancel]⟩

private theorem scalarDetection {ι : Type} {L : ι → Type} [∀ i, AddCommGroup (L i)]
    [∀ i, Module k (L i)] (ρ : ∀ i, M →ₗ[k] L i) {u : k} (hr : IsSMulRegular M u)
    (hl : ∀ i, IsSMulRegular (L i) u)
    (cover : ∀ f, f ∣ u → ∀ v : M, (∀ i, ∃ y, f • y = ρ i v) → ∃ y, f • y = v)
    (a : Fin r → k) (ha : (∀ i, a i = 0) ∨ ∃ (f g : k) (d : Fin r → k) (t : Fin r),
      f * g = u ∧ IsUnit (d t) ∧ ∀ i, a i = f * d i)
    (n : ℕ) (x : E (n + 1))
    (hx : ∀ i, Boundary u (koszulDifferential (entries (L i) a) n) (fun I => ρ i (x I))) :
    Boundary u ((D a) n) x := by
  have detect {J : Type} (f : k) (hf : f ∣ u) (v : J → M)
      (hv : ∀ i, ∃ y : J → L i, f • y = fun j => ρ i (v j)) : ∃ y, f • y = v := by
    choose y hy using hv
    choose w hw using fun j => cover f hf (v j) fun i => ⟨y i j, congrFun (hy i) j⟩
    exact ⟨w, funext hw⟩
  rcases ha with hz | ⟨f, g, d, t, he, ht, hd⟩
  · obtain ⟨w, hw⟩ := detect u dvd_rfl x fun i => by
      obtain ⟨b, y, hy⟩ := hx i
      have hzero : koszulDifferential (entries (L i) a) n b = 0 := by
        funext I
        simp only [koszulDifferential_apply, entries, hz, zero_smul, LinearMap.zero_apply,
          smul_zero, Finset.sum_const_zero, Pi.zero_apply]
      exact ⟨y, by rw [hy, hzero, zero_add]⟩
    exact ⟨0, w, by rw [map_zero, zero_add, hw]⟩
  have localTests (i : ι) := (boundaryTests he (hl i) t ht hd n _).mp (hx i)
  refine (boundaryTests he hr t ht hd n x).mpr ⟨detect f ⟨g, he.symm⟩ x
    (fun i => (localTests i).1), detect u dvd_rfl _ fun i => ?_⟩
  obtain ⟨y, hy⟩ := (localTests i).2
  refine ⟨y, hy.trans (funext fun I => ?_)⟩
  exact (koszulDifferential_map (entries M d) (entries (L i) d) (ρ i)
    (fun j v => map_smul (ρ i) (d j) v) (n + 1) x I).symm

end Scalars

section Transfer

variable {k : Type} [CommRing k] {S : Type} [AddCommGroup S] [Module k S]
  {A : Type 1} [CommRing A] {V : ModuleCat.{1} A} {r : ℕ}

/-- Compare the lifted Koszul complex directly with its scalar differential modulo
the parameter. The correction term is the alternating sum of the entrywise errors. -/
private theorem scalarTransfer (t : A) (u : k) (e : V ≃+ S) (he : ∀ v, e (t • v) = u • e v)
    (δ : Fin r → Module.End A V) (a : Fin r → k)
    (h : ∀ i v, ∃ w, e (δ i v) = a i • e v + u • w)
    (n : ℕ) (x : (Fin (n + 1) ↪o Fin r) → V) :
    (∃ v y, x = koszulDifferential δ n v + t • y) ↔
      Boundary u (koszulDifferential (entries S a) n) (fun I => e (x I)) := by
  choose w hw using h
  let err := fun (v : (Fin n ↪o Fin r) → V) (I : Fin (n + 1) ↪o Fin r) =>
    ∑ j : Fin (n + 1), ((-1 : ℤ) ^ j.val) • w (I j) (v (j.succAboveOrderEmb.trans I))
  have hd (v : (Fin n ↪o Fin r) → V) (I) : e (koszulDifferential δ n v I) =
      koszulDifferential (entries S a) n (fun K => e (v K)) I + u • err v I := by
    simp only [koszulDifferential_apply, map_sum, map_zsmul, hw, smul_add, Finset.sum_add_distrib,
      entries, LinearMap.smul_apply, LinearMap.id_apply, err, Finset.smul_sum, smul_comm u (_ : ℤ)]
  constructor
  · rintro ⟨v, y, rfl⟩
    refine ⟨fun K => e (v K), fun I => err v I + e (y I), funext fun I => ?_⟩
    rw [Pi.add_apply, map_add, hd, Pi.smul_apply, he, Pi.add_apply, Pi.smul_apply, smul_add, add_assoc]
  · rintro ⟨v, y, hv⟩
    let b := fun K => e.symm (v K)
    refine ⟨b, fun I => e.symm (y I - err b I), funext fun I => e.injective ?_⟩
    rw [Pi.add_apply, map_add, hd, Pi.smul_apply, he, e.apply_symm_apply, add_assoc,
      ← smul_add, add_sub_cancel]
    simp only [b, e.apply_symm_apply]
    exact congrFun hv I

end Transfer

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "W₀" => WittVector q (PreTilt 𝒪[Cyclo.C c] q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q (VerySmallFrame.d F))
local notation "N" b:max => LiftAway (Ideal.span {(q : W₀), Cyclo.ξ c}) (openLift c F b)
local notation "P" => weightModules c F (periodConstants c)
local notation "δ" => weightOperator c F (periodConstants c)

section Summand

private def liftedMu : LargeRing (Ainf c) := periodMu c

private theorem liftedMu_scalar : periodConstants c (liftedMu c) = μ := by rfl

private def forgetLift (b : BasisOpens 𝓑) : (P).obj (op b) ≃+ N b :=
  (AddEquiv.ulift : ULift.{1} (N b) ≃+ N b)

private def restrictionLinear {b V : BasisOpens 𝓑} (j : V ⟶ b) : N b →ₗ[W₀] N V :=
  (summandRestrict c F (openLift_isLift c F b) (openLift_isLift c F V)
    (equation_mono c j)).toLinearMap

private theorem forgetLift_mu (b : BasisOpens 𝓑) (v : (P).obj (op b)) :
    forgetLift c F b ((liftedMu c) • v) = μ • forgetLift c F b v := by
  rw [← liftedMu_scalar]
  exact (Algebra.smul_def (periodConstants c (liftedMu c)) (forgetLift c F b v)).symm

private theorem weight_regular (b : BasisOpens 𝓑) :
    IsSMulRegular ((P).obj (op b)) (liftedMu c) := by
  intro x y h
  apply (forgetLift c F b).injective
  apply (summand_coefficients c F (openLift_isLift c F b)).regular
  exact (forgetLift_mu c F b x).symm.trans
    ((congrArg (forgetLift c F b) h).trans (forgetLift_mu c F b y))

private theorem forgetLift_operator (b : BasisOpens 𝓑) (z : J) (i : Fin F.d)
    (v : (P).obj (op b)) :
    forgetLift c F b (((δ z i).app (op b)).hom v) =
      weightDifference c F (openLift_isLift c F b) z i (forgetLift c F b v) := by rfl

private theorem scalar_boundary (b : BasisOpens 𝓑) (z : J) (m : ℕ)
    (x : (Fin (m + 1) ↪o Fin F.d) → (P).obj (op b)) :
    KoszulBoundary (periodMu c) b (δ z) m x ↔
      Boundary μ (koszulDifferential (entries (N b) (fun i => frameCharacter c F z i - 1)) m)
        (fun I => forgetLift c F b (x I)) :=
  scalarTransfer (liftedMu c) μ (forgetLift c F b) (forgetLift_mu c F b)
    (fun i => ((δ z i).app (op b)).hom) (fun i => frameCharacter c F z i - 1)
    (fun i v => by
      obtain ⟨w, hw⟩ := weightDifference_mod c F (openLift_isLift c F b) z i (forgetLift c F b v)
      exact ⟨w, (forgetLift_operator c F b z i v).trans hw⟩) m x

variable {b : BasisOpens (principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj)))}
  (U : Bool → BasisOpens (principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))))
  (j : ∀ i, U i ⟶ b)

/-- The summand covering theorem on the chosen lifts, also valid for zero localizations. -/
private theorem detectDivisor (hb : b.open ≤ (U false).open ⊔ (U true).open)
    (f : W₀) (hf : f ∣ μ) (v : N b)
    (hv : ∀ i, ∃ y, f • y = restrictionLinear c F (j i) v) : ∃ y, f • y = v := by
  obtain ⟨y, hy⟩ := hv false
  obtain ⟨z, hz⟩ := hv true
  obtain ⟨w, hw⟩ := summand_cover_dvd c F (openLift_isLift c F b)
    (openLift_isLift c F (U false)) (openLift_isLift c F (U true))
    (equation_mono c (j false)) (equation_mono c (j true))
    (by rwa [equation_open, equation_open, equation_open]) hf v ⟨y, hy.symm⟩ ⟨z, hz.symm⟩
  exact ⟨w, hw.symm⟩

private theorem detectMu (hb : b.open ≤ (U false).open ⊔ (U true).open)
    (x : (P).obj (op b)) (hx : ∀ i, ∃ y, (liftedMu c) • y = ((P).map (j i).op).hom x) :
    ∃ y, (liftedMu c) • y = x := by
  obtain ⟨v, hv⟩ := detectDivisor c F U j hb μ dvd_rfl (forgetLift c F b x) fun i => by
    obtain ⟨y, hy⟩ := hx i
    exact ⟨forgetLift c F (U i) y, (forgetLift_mu c F (U i) y).symm.trans
      (congrArg (forgetLift c F (U i)) hy)⟩
  refine ⟨(forgetLift c F b).symm v, (forgetLift c F b).injective ?_⟩
  rw [forgetLift_mu, AddEquiv.apply_symm_apply, hv]

private theorem detectBoundary (hb : b.open ≤ (U false).open ⊔ (U true).open)
    (z : J) (m : ℕ) (x : (Fin (m + 1) ↪o Fin F.d) → (P).obj (op b))
    (hx : ∀ i, KoszulBoundary (periodMu c) (U i) (δ z) m
      (fun I => ((P).map (j i).op).hom (x I))) : KoszulBoundary (periodMu c) b (δ z) m x := by
  apply (scalar_boundary c F b z m x).mpr
  rcases localized_zero_or_nonunit c F (equation c b) with h | h
  · have := summand_empty c F (openLift_isLift c F b)
    exact ⟨0, 0, Subsingleton.elim _ _⟩
  · exact scalarDetection (fun i => restrictionLinear c F (j i))
      (summand_coefficients c F (openLift_isLift c F b)).regular
      (fun i => (summand_coefficients c F (openLift_isLift c F (U i))).regular)
      (detectDivisor c F U j hb) (fun k => frameCharacter c F z k - 1)
      (scalarFactors _ μ (character_weight c F z W₀)) m (fun I => forgetLift c F b (x I))
      (fun i => (scalar_boundary c F (U i) z m _).mp (hx i))

end Summand

/-- Paper: BMS §9.2, Lemma 9.13 and Proposition 9.14. Every weight detects classes
modulo μ on coverings by two principal opens, in all degrees. -/
theorem weightKoszul_detected (z : J) : DetectedOnPairs c (weightKoszul c F z) := by
  intro b V W hV hW hb i x hx hy
  let U : Bool → BasisOpens 𝓑 := Bool.rec V W
  let j : ∀ t, U t ⟶ b := Bool.rec (basisHom hV) (basisHom hW)
  exact detectRestrictions (liftedMu c) (δ z) (weightOperator_comm c F (periodConstants c) z)
    U j (weight_regular c F b) (detectMu c F U j hb) (detectBoundary c F U j hb z)
    i x (by intro t; cases t <;> assumption)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103, BMS Proposition 9.14.
The cohomology modulo μ of the full Koszul complex is detected on pairs of
principal opens. No nonvanishing assumption is needed. -/
theorem periodKoszul_detected : KoszulDetected c F :=
  koszulDetected_of_weights c F (weightKoszul_detected c F)

end Masullo.Foundations.PrismaticSite.LocalizedWeights

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory Masullo.ADI.Scholze AnalyticSite EnlargedKummer KummerTorus EtaleKummerTower
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower affineGeneric
open ModMuBypass AlmostCech FixedCech LocalizedWeights
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

include F

local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103, BMS Lemma 9.13 and Proposition 9.14.
The separated Koszul model on the chart, from the perfectoid Čech obligation alone. -/
@[expose] def separatedKoszulModel (h : PerfectoidCechObligation c hX (affineGenericBase c E)) :
    SeparatedModel c (smoothModel c E) :=
  koszulModel c F h (periodKoszul_separated c F) (periodKoszul_detected c F)

/-- Paper: BMS Proposition 9.14. The perfectoid Čech obligation implies Mayer–Vietoris
for the principal formal opens of a framed chart. -/
theorem principalMayerVietoris_of_perfectoidCech
    (h : PerfectoidCechObligation c hX (affineGenericBase c E)) :
    PrincipalMayerVietoris c (smoothModel c E) :=
  (separatedKoszulModel c F h).principalMayerVietoris c (smoothModel c E)

/-- Paper: BMS Theorem 9.4(iii) and Proposition 9.14. The formal sections arrow
is an isomorphism on the chart under the perfectoid Čech obligation. -/
theorem formalSections_isIso_of_perfectoidCech
    (h : PerfectoidCechObligation c hX (affineGenericBase c E)) :
    IsIso (proEtaleToFormalSections c (smoothModel c E)) :=
  smooth_formalSections_isIso_of_model c E (separatedKoszulModel c F h)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. On a nonempty completed chart
the perfectoid Čech obligation suffices for the fixed frame comparison. -/
theorem frameMap_isIso_of_perfectoidCech
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
    (h : PerfectoidCechObligation c hX (affineGenericBase c E)) :
    IsIso (DirectComparison.FrameMap.map c F) :=
  DirectComparison.FrameMap.map_iso_of_descent c F h
    (principalMayerVietoris_of_perfectoidCech c F h)

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
