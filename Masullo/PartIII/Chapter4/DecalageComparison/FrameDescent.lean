module

public import Masullo.PartIII.Chapter4.FormalGroupDerivative_Arithmetic
public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Tower
import Masullo.PartIII.Chapter4.DecalageComparison.FrameDescent_Imports

/-! Strict representatives for the finite arithmetic comparisons of Complete
§III.4.6.1.3, p. 358.

The ordinary power quotients have surjective transitions. A Milnor triangle
lifts compatible maps in the derived category to a single derived arrow.
A second triangle, for the kernel of the difference of the reductions, gives
a roof satisfying the reduction equation strictly. We use an explicit shifted
cone so that both projections, including the homotopy, are accessible before
applying `finite_of_overlap` to obtain the library arithmetic cocone. -/

noncomputable section

namespace Masullo.ADIII.FrameDescent

open CategoryTheory Limits Opposite DerivedCategory IntegralTate FormalGroupDerivativeAux
open CountableMilnorTower CochainComplex HomComplex
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

variable {S : Type 1} [CommRing S]

section Tower

/-- Exactness of the Milnor sequence gives a lift of any compatible family of
derived morphisms. No uniqueness of the lift or vanishing of derived limits
of the groups of morphisms is needed. -/
private theorem lift_of_limit {F : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} S) ℤ}
    [∀ n : ℕ, Epi (F.map (homOfLE n.le_succ).op)]
    (c : Cone F) (hc : IsLimit c) {K : CochainComplex (ModuleCat.{1} S) ℤ}
    (a : ∀ n : ℕ, Q.obj K ⟶ Q.obj (F.obj (op n)))
    (ha : ∀ n, a (n + 1) ≫ Q.map (F.map (homOfLE n.le_succ).op) = a n) :
    ∃ f : Q.obj K ⟶ Q.obj c.pt, ∀ n : ℕ, f ≫ Q.map (c.π.app (op n)) = a n := by
  let X := fun n : ℕ ↦ F.obj (op n)
  obtain ⟨h⟩ := Stacks.DerivedProducts.isLimit_productFanInDerivedCategory X
  let b : Q.obj K ⟶ Q.obj (∏ᶜ X) := Fan.IsLimit.lift h a
  have hb (n : ℕ) : b ≫ Q.map (Pi.π X n) = a n := Fan.IsLimit.fac h a n
  have hz : b ≫ Q.map (oneMinusShift F) = 0 := by
    apply Fan.IsLimit.hom_ext h
    intro n
    change (b ≫ Q.map (oneMinusShift F)) ≫ Q.map (Pi.π (fun k : ℕ ↦ F.obj (op k)) n) =
      0 ≫ Q.map (Pi.π X n)
    rw [Category.assoc, ← Q.map_comp, oneMinusShift_π, Q.map_sub, Q.map_comp,
      Preadditive.comp_sub, ← Category.assoc, hb, hb, ha, sub_self, zero_comp]
  obtain ⟨f, hf⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _
    (triangleOfSES_distinguished (shortExact_ofCone c hc)) b hz
  change b = f ≫ Q.map (Pi.lift fun n : ℕ ↦ c.π.app (op n)) at hf
  refine ⟨f, fun n ↦ ?_⟩
  have he := hb n
  unfold X at he
  erw [hf, Category.assoc, ← Q.map_comp, Pi.lift_comp_π] at he
  exact he

variable (param : S) (W : CochainComplex (ModuleCat.{1} S) ℤ)

private def powerCone : Cone (quotientTower param W) where
  pt := W
  π := NatTrans.ofOpSequence (fun n ↦ cokernel.π ((param ^ (n+1)) • 𝟙 W)) fun n ↦ by
    change 𝟙 W ≫ _ = _ ≫ (quotientTower param W).map (homOfLE n.le_succ).op
    unfold quotientTower
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact (Category.id_comp _).trans (quotientStep_π param W n).symm

private theorem power_eq (n : ℕ) (i : ℤ) (x y : W.X i) :
    (cokernel.π ((param ^ (n+1)) • 𝟙 W)).f i x = (cokernel.π ((param ^ (n+1)) • 𝟙 W)).f i y ↔
      x ≡ y [SMOD (Ideal.span {param} ^ (n+1) • ⊤ : Submodule S (W.X i))] := by
  let D := HomologicalComplex.eval (ModuleCat.{1} S) (ComplexShape.up ℤ) i
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((ShortComplex.cokernelSequence_exact ((param ^ (n+1)) • 𝟙 W)).map D) (x - y)
  rw [← sub_eq_zero, ← map_sub, SModEq.sub_mem, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]
  exact he

/-- Identify the limit of the cokernels with the original complex degreewise.
The tower starts at exponent one, so the zeroth congruence is automatic. -/
private theorem power_comparison_bijective (i : ℤ)
    (hc : IsAdicComplete (Ideal.span {param}) (W.X i)) :
    Function.Bijective ((limit.lift (quotientTower param W) (powerCone param W)).f i) := by
  let F := quotientTower param W
  let G := HomologicalComplex.eval (ModuleCat.{1} S) (ComplexShape.up ℤ) i
  let π (n : ℕ) := (cokernel.π ((param ^ (n+1)) • 𝟙 W)).f i
  let p (n : ℕ) := (limit.π F (op n)).f i
  let u : W.X i ⟶ (limit F).X i := (limit.lift F (powerCone param W)).f i
  have hu (n : ℕ) (x : W.X i) : p n (u x) = π n x :=
    ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f i) (limit.lift_π (powerCone param W) (op n))) x
  have eq (n : ℕ) (x y : W.X i) := power_eq param W n i x y
  change Function.Bijective u
  constructor
  · intro x y he
    apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {param}) (M := W.X i)).mpr
    rintro (_ | n)
    · simp only [pow_zero, one_smul, SModEq.sub_mem, Submodule.mem_top]
    · exact (eq n x y).mp ((hu n x).symm.trans ((congrArg (p n) he).trans (hu n y)))
  · intro y
    have hs (n : ℕ) : Function.Surjective (π n) := (ModuleCat.epi_iff_surjective _).mp
      (inferInstanceAs (Epi (G.map (cokernel.π ((param ^ (n+1)) • 𝟙 W)))))
    choose x hx using fun n ↦ hs n (p n y)
    have hm (m n : ℕ) (hmn : m ≤ n) : π m (x m) = π m (x n) := by
      let f := (homOfLE hmn).op
      have e : π n ≫ (F.map f).f i = π m := by
        have hπ := (powerCone param W).w f
        exact congrArg (fun a ↦ a.f i) hπ
      have e' : p n ≫ (F.map f).f i = p m := congrArg (fun a ↦ a.f i) (limit.w F f)
      rw [hx, ← e, ← e']
      exact (congrArg ((F.map f).f i) (hx n)).symm
    obtain ⟨z, hz⟩ := hc.prec (f := fun n ↦ x (n-1)) (by
      rintro (_ | m) n hmn
      · simp only [pow_zero, one_smul, SModEq.sub_mem, Submodule.mem_top]
      · exact (eq m _ _).mp (hm m (n-1) (by omega)))
    refine ⟨z, Concrete.isLimit_ext (F ⋙ G) (isLimitOfPreserves G (limit.isLimit F)) _ _ ?_⟩
    intro j
    exact (hu j.unop z).trans (((eq j.unop _ _).mpr (hz (j.unop + 1))).symm.trans (hx j.unop))

private theorem power_lift (hc : ∀ i, IsAdicComplete (Ideal.span {param}) (W.X i))
    {K : CochainComplex (ModuleCat.{1} S) ℤ}
    (a : ∀ n : ℕ, Q.obj K ⟶ Q.obj (cokernel ((param ^ (n+1)) • 𝟙 W)))
    (ha : ∀ n, a (n+1) ≫ Q.map (quotientStep param W n) = a n) :
    ∃ f : Q.obj K ⟶ Q.obj W, ∀ n : ℕ, f ≫ Q.map (cokernel.π ((param ^ (n+1)) • 𝟙 W)) = a n := by
  let F := quotientTower param W
  have epi (n : ℕ) : Epi (F.map (homOfLE n.le_succ).op) := by
    unfold F quotientTower
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    have e := epi_of_epi_fac (quotientStep_π param W n)
    exact e
  have htrans (n : ℕ) : a (n+1) ≫ Q.map (F.map (homOfLE n.le_succ).op) = a n := by
    unfold F quotientTower
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact ha n
  obtain ⟨f, hf⟩ := lift_of_limit (limit.cone F) (limit.isLimit F) a htrans
  let u : W ⟶ limit F := limit.lift F (powerCone param W)
  have (i : ℤ) : IsIso (u.f i) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (power_comparison_bijective param W i (hc i))
  have : IsIso u := HomologicalComplex.Hom.isIso_of_components u
  refine ⟨f ≫ inv (Q.map u), fun n ↦ ?_⟩
  have he : u ≫ limit.π F (op n) = cokernel.π ((param ^ (n+1)) • 𝟙 W) :=
    limit.lift_π (powerCone param W) (op n)
  erw [← he, Q.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
  exact hf n

end Tower

section Roof

/-- Two arrows agreeing over the base in the derived category have representatives
with the same projection on a common roof, if one of the projections is epic. -/
private theorem strict_roof {K W Z : CochainComplex (ModuleCat.{1} S) ℤ} (p : W ⟶ Z) [Epi p] (b : K ⟶ Z)
    (f : Q.obj K ⟶ Q.obj W) (hf : f ≫ Q.map p = Q.map b) :
    ∃ (P : CochainComplex (ModuleCat.{1} S) ℤ) (s : P ⟶ K) (l : P ⟶ W), QuasiIso s ∧ l ≫ p = s ≫ b ∧
      Q.map l = Q.map s ≫ f := by
  let d : W ⊞ K ⟶ Z := biprod.fst ≫ p - biprod.snd ≫ b
  have hd : biprod.inl ≫ d = p := by
    rw [Preadditive.comp_sub, biprod.inl_fst_assoc, biprod.inl_snd_assoc, zero_comp, sub_zero]
  have : Epi d := epi_of_epi_fac hd
  have hs : (ShortComplex.kernelSequence d).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact d
      epi_g := ‹Epi d› }
  let a := f ≫ Q.map (biprod.inl : W ⟶ W ⊞ K) + Q.map (biprod.inr : K ⟶ W ⊞ K)
  have h₁ : a ≫ Q.map biprod.fst = f := by
    simp only [a, Preadditive.add_comp, Category.assoc, ← Q.map_comp, biprod.inl_fst,
      biprod.inr_fst, Q.map_id, Q.map_zero, Category.comp_id, add_zero]
  have h₂ : a ≫ Q.map biprod.snd = 𝟙 _ := by
    simp only [a, Preadditive.add_comp, Category.assoc, ← Q.map_comp, biprod.inl_snd,
      biprod.inr_snd, Q.map_id, Q.map_zero, comp_zero, zero_add]
  have ha : a ≫ Q.map d = 0 := by
    rw [Q.map_sub, Q.map_comp, Q.map_comp, Preadditive.comp_sub, ← Category.assoc, h₁, hf,
      ← Category.assoc, h₂, Category.id_comp, sub_self]
  obtain ⟨g, hg⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ (triangleOfSES_distinguished hs) a ha
  change a = g ≫ Q.map (kernel.ι d) at hg
  obtain ⟨P, t, ht, v, hv⟩ := right_fac g
  let u := v ≫ kernel.ι d
  have hu : Q.map u = Q.map t ≫ a := by
    rw [hg, hv, Category.assoc, IsIso.hom_inv_id_assoc]
    exact Q.map_comp _ _
  have hproj : Q.map (u ≫ biprod.snd) = Q.map t := by
    rw [Q.map_comp, hu, Category.assoc, h₂, Category.comp_id]
  refine ⟨P, u ≫ biprod.snd, u ≫ biprod.fst, (isIso_Q_map_iff_quasiIso _ _).mp ?_, ?_, ?_⟩
  · rw [hproj]
    exact ht
  · have hz : u ≫ d = 0 := by
      unfold u
      erw [Category.assoc, kernel.condition, comp_zero]
    rw [Preadditive.comp_sub] at hz
    rw [Category.assoc, Category.assoc]
    exact sub_eq_zero.mp hz
  · rw [hproj, Q.map_comp, hu, Category.assoc, h₁]

end Roof

section Reduction

variable {B : Type 1} [CommRing B] (q : S →+* B) (param : S)
local notation "E" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "U" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars q) (ComplexShape.up ℤ)
variable {K C W : CochainComplex (ModuleCat.{1} S) ℤ}

/-- The termwise reduction map, viewed over the source ring. -/
@[expose] public def reduction (X : CochainComplex (ModuleCat.{1} S) ℤ) :
    X ⟶ (U).obj ((E).obj X) where
  f i := (fibreAdjUnit q).app (X.X i)
  comm' i j _ := ((fibreAdjUnit q).naturality (X.d i j)).symm

private theorem reduction_epi (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {param})
    (X : CochainComplex (ModuleCat.{1} S) ℤ) : Epi (reduction q X) :=
  HomologicalComplex.epi_of_epi_f _ fun i ↦
    (ModuleCat.epi_iff_surjective _).mpr (fibre_unit_exact q param hs hk (X.X i)).2

private theorem reduce_eq {P : CochainComplex (ModuleCat.{1} S) ℤ}
    (s : P ⟶ K) (l : P ⟶ W) (α : (E).obj K ⟶ (E).obj W)
    (hl : l ≫ reduction q W = s ≫ reduction q K ≫ (U).map α) :
    (E).map l = (E).map s ≫ α := by
  ext i : 1
  let A := ModuleCat.extendRestrictScalarsAdj.{1,1,1} q
  apply (A.homEquiv (P.X i) (((E).obj W).X i)).injective
  change A.homEquiv _ _ ((ModuleCat.extendScalars q).map (l.f i)) =
    A.homEquiv _ _ ((ModuleCat.extendScalars q).map (s.f i) ≫ α.f i)
  rw [A.homEquiv_naturality_left, A.homEquiv_unit, A.homEquiv_unit]
  erw [← A.unit.naturality (l.f i)]
  exact congrArg (fun f ↦ f.f i) hl

/-- Paper: Complete §III.4.6.1.3, p. 358. A compatible family in the derived category
on positive parameter quotients. Stage zero has precision one. The equation with
the adjoint of the prescribed reduction is required only in the derived category,
via the identification `t` with the common presentation. The
map `r` is pinned by its composite with the epimorphic cokernel projection. -/
@[expose] public def HasFiniteMaps (t : Q.obj K ≅ Q.obj C) (α : (E).obj K ⟶ (E).obj W) : Prop :=
  ∃ (a : ∀ n : ℕ, Q.obj C ⟶ Q.obj (cokernel ((param ^ (n+1)) • 𝟙 W))),
    (∀ n, a (n+1) ≫ Q.map (quotientStep param W n) = a n) ∧
    ∀ r : cokernel ((param ^ (1 : ℕ)) • 𝟙 W) ⟶ (U).obj ((E).obj W),
      cokernel.π _ ≫ r = reduction q W →
      a 0 ≫ Q.map r = t.inv ≫ Q.map (reduction q K ≫ (U).map α)

/-- Paper: Complete §III.4.6.1.3, p. 358. Strictify derived finite maps by the
Milnor sequence and a single roof into the kernel of the difference at precision one. -/
private theorem strictify (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {param})
    (hc : ∀ i, IsAdicComplete (Ideal.span {param}) (W.X i))
    (t : Q.obj K ≅ Q.obj C) (α : (E).obj K ⟶ (E).obj W) (ha : HasFiniteMaps q param t α) :
    ∃ (P : CochainComplex (ModuleCat.{1} S) ℤ) (s : P ⟶ K) (l : P ⟶ W),
      QuasiIso s ∧ (E).map l = (E).map s ≫ α := by
  obtain ⟨a, ht, h₀⟩ := ha
  have hz : ((param ^ (1 : ℕ)) • 𝟙 W) ≫ reduction q W = 0 := by
    rw [pow_one]
    ext i x
    exact ((fibre_unit_exact q param hs hk (W.X i)).1 (param • x)).mpr ⟨x, rfl⟩
  let r := cokernel.desc _ _ hz
  have hr : cokernel.π _ ≫ r = reduction q W := cokernel.π_desc _ _ _
  obtain ⟨g, hg⟩ := power_lift param W hc a ht
  let f := t.hom ≫ g
  have he : f ≫ Q.map (reduction q W) = Q.map (reduction q K ≫ (U).map α) := by
    unfold f
    rw [← hr, Q.map_comp, Category.assoc, ← Category.assoc g, hg, h₀ r hr, t.hom_inv_id_assoc]
  have := reduction_epi q param hs hk W
  obtain ⟨P, s, l, hs', hl, _⟩ := strict_roof _ _ f he
  exact ⟨P, s, l, hs', reduce_eq q s l α hl⟩

/-- The first-precision condition only uses the derived class of the prescribed
reduction. Restriction of scalars preserves this equality. -/
public theorem HasFiniteMaps.congr {t : Q.obj K ≅ Q.obj C} {α β : (E).obj K ⟶ (E).obj W}
    (ha : HasFiniteMaps q param t α) (he : Q.map α = Q.map β) : HasFiniteMaps q param t β := by
  obtain ⟨a, ht, h₀⟩ := ha
  let F := ModuleCat.restrictScalars.{1,1,1} q
  have hu : Q.map ((U).map α) = Q.map ((U).map β) := by
    apply (cancel_epi (F.mapDerivedCategoryFactors.hom.app ((E).obj K))).mp
    rw [← F.mapDerivedCategoryFactors_hom_naturality,
      ← F.mapDerivedCategoryFactors_hom_naturality, he]
  exact ⟨a, ht, fun r hr ↦ (h₀ r hr).trans (by rw [Q.map_comp, Q.map_comp, hu])⟩

end Reduction

section Completeness

variable (param : S)
local notation "I" => Ideal.span (Singleton.singleton param)

private theorem map_congr {X Y : ModuleCat.{1} S} (f : X ⟶ Y) {x y : X} {n : ℕ}
    (e : x ≡ y [SMOD (I ^ n • ⊤ : Submodule S X)]) :
    f x ≡ f y [SMOD (I ^ n • ⊤ : Submodule S Y)] := by
  obtain ⟨a, ha⟩ := (mem_principal_pow param n _).mp (SModEq.sub_mem.mp e)
  exact SModEq.sub_mem.mpr ((mem_principal_pow param n _).mpr
    ⟨f a, by rw [← map_sub, ha, map_smul]⟩)

/-- Completeness passes to a module reconstructed as a sum of two continuous
linear components. This treats the biproduct and the shifted cone uniformly. -/
private theorem complete_linear_sum {T X Y : ModuleCat.{1} S}
    (p : T ⟶ X) (q : T ⟶ Y) (a : X ⟶ T) (b : Y ⟶ T)
    (hid : p ≫ a + q ≫ b = 𝟙 T)
    (hx : IsAdicComplete I X) (hy : IsAdicComplete I Y) : IsAdicComplete I T := by
  have eq (t : T) : a (p t) + b (q t) = t :=
    congrArg (fun f : T ⟶ T ↦ f t) hid
  refine { toIsHausdorff := ?_, toIsPrecomplete := ?_ }
  · exact ⟨fun t ht ↦ by
      have ep := hx.haus (p t) fun n ↦ (map_zero p.hom) ▸ map_congr param p (ht n)
      have eq' := hy.haus (q t) fun n ↦ (map_zero q.hom) ▸ map_congr param q (ht n)
      rw [← eq t, ep, eq', map_zero, map_zero, zero_add]⟩
  · refine ⟨fun t ht ↦ ?_⟩
    obtain ⟨x, ex⟩ := hx.prec (f := fun n ↦ p (t n)) fun {_ _} e ↦ map_congr param p (ht e)
    obtain ⟨y, ey⟩ := hy.prec (f := fun n ↦ q (t n)) fun {_ _} e ↦ map_congr param q (ht e)
    exact ⟨a x + b y, fun n ↦ (eq (t n)) ▸ (map_congr param a (ex n)).add (map_congr param b (ey n))⟩

private theorem complete_product {ι : Type} (X : ι → Type 1)
    [∀ i, AddCommGroup (X i)] [∀ i, Module S (X i)]
    (hc : ∀ i, IsAdicComplete I (X i)) : IsAdicComplete I (∀ i, X i) := by
  have proj {x y : ∀ i, X i} {n : ℕ} (i : ι)
      (e : x ≡ y [SMOD (I ^ n • ⊤ : Submodule S (∀ i, X i))]) :
      x i ≡ y i [SMOD (I ^ n • ⊤ : Submodule S (X i))] :=
    map_congr param (ModuleCat.ofHom (LinearMap.proj i)) e
  refine { toIsHausdorff := ?_, toIsPrecomplete := ?_ }
  · exact ⟨fun x hx ↦ funext fun i ↦ (hc i).haus (x i) fun n ↦ proj i (hx n)⟩
  · refine ⟨fun x hx ↦ ?_⟩
    choose y hy using fun i ↦ (hc i).prec (f := fun n ↦ x n i) fun {_ _} e ↦ proj i (hx e)
    refine ⟨y, fun n ↦ SModEq.sub_mem.mpr ((mem_principal_pow param n _).mpr ?_)⟩
    choose z hz using fun i ↦ (mem_principal_pow param n _).mp (SModEq.sub_mem.mp (hy i n))
    exact ⟨z, funext hz⟩

private theorem complete_rational (L : CochainComplex (ModuleCat.{1} S) ℤ) (i : ℤ) :
    IsAdicComplete I ((arithmeticRational param L).X i) := by
  obtain ⟨e, _⟩ := parameterRationalCoordinates param (L.X i)
  have : IsAdicComplete I (AdicCompletion I
      (Localization (integerDenominators S) ⊗[S] L.X i)) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton param)
  exact IsAdicComplete.of_linearEquiv e.symm

private theorem complete_integral (L : CochainComplex (ModuleCat.{1} S) ℤ)
    (hc : ∀ i, IsAdicComplete I (L.X i)) (hr : ∀ i, IsSMulRegular (L.X i) param)
    (hp : ∀ i (n m : ℕ), m ≠ 0 →
      IsSMulRegular (L.X i ⧸ (I ^ n • ⊤ : Submodule S (L.X i))) (m : S)) (i : ℤ) :
    IsAdicComplete I ((arithmeticIntegral L).X i) := by
  obtain ⟨e, _, _⟩ := arithmeticIntegralCoordinates L
  have := complete_product param _ (arithmeticPrime_complete param (L.X i) (hc i) (hr i) (hp i))
  exact IsAdicComplete.of_linearEquiv (e i).symm

private theorem complete_cocone {X Y Z : CochainComplex (ModuleCat.{1} S) ℤ}
    (d : X ⊞ Y ⟶ Z) (hx : ∀ i, IsAdicComplete I (X.X i))
    (hy : ∀ i, IsAdicComplete I (Y.X i)) (hz : ∀ i, IsAdicComplete I (Z.X i)) (i : ℤ) :
    IsAdicComplete I ((mappingCocone d).X i) := by
  have hxy : IsAdicComplete I ((X ⊞ Y).X i) := by
    have := complete_linear_sum param biprod.fst biprod.snd biprod.inl biprod.inr
      biprod.total (hx i) (hy i)
    exact IsAdicComplete.of_linearEquiv (HomologicalComplex.biprodXIso X Y i).toLinearEquiv.symm
  exact complete_linear_sum param _ _ _ _ (mappingCocone.id_X d i (i + -1) rfl) hxy (hz _)

end Completeness

section Arithmetic

variable (param : S) (L : CochainComplex (ModuleCat.{1} S) ℤ)
local notation "R" => Functor.mapHomologicalComplex (parameterRationalModules S param) (ComplexShape.up ℤ)

/-- The rational component maps to the rationalized product by functoriality. -/
@[expose] public def toOverlap :
    arithmeticRational param L ⟶ arithmeticRational param (arithmeticIntegral L) :=
  (R).map (arithmeticToIntegral L)

/-- Paper: Complete (III.4.6.1.6), p. 358. The arithmetic difference map, with
the product of completions on the second summand and the overlap on the right. -/
@[expose] public def difference :
    arithmeticRational param L ⊞ arithmeticIntegral L ⟶ arithmeticRational param (arithmeticIntegral L) :=
  biprod.fst ≫ toOverlap param L -
    biprod.snd ≫ arithmeticToRational param (arithmeticIntegral L)

private theorem arithmetic_zero :
    biprod.lift (arithmeticToRational param L) (arithmeticToIntegral L) ≫ difference param L = 0 := by
  rw [difference, Preadditive.comp_sub, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
    sub_eq_zero]
  let U := (parameterRationalUnit S param).mapHomologicalComplex (ComplexShape.up ℤ)
  let e := Functor.mapHomologicalComplexIdIso (ModuleCat.{1} S) (ComplexShape.up ℤ)
  let a := arithmeticToIntegral L
  change (e.inv.app L ≫ U.app L) ≫ (R).map a =
    a ≫ e.inv.app (arithmeticIntegral L) ≫ U.app (arithmeticIntegral L)
  rw [Category.assoc, ← U.naturality a]
  exact (e.inv.naturality_assoc a (U.app (arithmeticIntegral L))).symm

/-- Paper: Complete (III.4.6.1.6), p. 358. The diagonal into the shifted cone,
with zero homotopy on the overlap. -/
@[expose] public def diagonal : L ⟶ mappingCocone (difference param L) :=
  mappingCocone.lift (difference param L)
    (biprod.lift (arithmeticToRational param L) (arithmeticToIntegral L)) 0
    (by rw [arithmetic_zero, Cochain.ofHom_zero, δ_zero, add_zero])

variable {P : CochainComplex (ModuleCat.{1} S) ℤ} (l : P ⟶ mappingCocone (difference param L))

private theorem precomp_difference {V X Y Z : CochainComplex (ModuleCat.{1} S) ℤ}
    (u : P ⟶ V) (v : V ⟶ X ⊞ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    u ≫ v ≫ (biprod.fst ≫ f - biprod.snd ≫ g) =
      (u ≫ v ≫ biprod.fst) ≫ f - (u ≫ v ≫ biprod.snd) ≫ g := by
  simp only [Preadditive.comp_sub, Category.assoc]

/-- The second projection of the shifted cone supplies the overlap homotopy.
The sign is fixed by taking rational minus integral in `difference`. -/
private theorem homotopy_equation :
    δ (-1) 0 ((Cochain.ofHom l).comp (mappingCocone.snd (difference param L)) (zero_add _)) +
      Cochain.ofHom ((l ≫ mappingCocone.fst (difference param L) ≫ biprod.fst) ≫
        toOverlap param L) =
      Cochain.ofHom ((l ≫ mappingCocone.fst (difference param L) ≫ biprod.snd) ≫
        arithmeticToRational param (arithmeticIntegral L)) := by
  rw [δ_ofHom_comp, mappingCocone.δ_snd, Cochain.comp_neg, ← Cochain.ofHom_comp]
  let d := difference param L
  have hd : l ≫ mappingCocone.fst d ≫ d =
      (l ≫ mappingCocone.fst d ≫ biprod.fst) ≫ toOverlap param L -
      (l ≫ mappingCocone.fst d ≫ biprod.snd) ≫ arithmeticToRational param (arithmeticIntegral L) :=
    precomp_difference l (mappingCocone.fst d) (toOverlap param L)
      (arithmeticToRational param (arithmeticIntegral L))
  rw [hd, Cochain.ofHom_sub, neg_sub, sub_add_cancel]

variable {B : Type 1} [CommRing B] (E : ModuleCat.{1} S ⥤ ModuleCat.{1} B) [E.Additive]
local notation "D" => Functor.mapHomologicalComplex E (ComplexShape.up ℤ)

private theorem homotopy_reduction (α : (D).obj P ⟶ (D).obj L)
    (hl : (D).map l = α ≫ (D).map (diagonal param L)) (i j : ℤ) (e : i + (-1) = j) :
    E.map (((Cochain.ofHom l).comp (mappingCocone.snd (difference param L)) (zero_add _)).v i j e) = 0 := by
  let p := (mappingCocone.snd (difference param L)).v i j e
  have hp : (diagonal param L).f i ≫ p = 0 :=
    mappingCocone.lift_f_snd_v _ _ 0 _ i j e
  have hi : E.map (l.f i) = α.f i ≫ E.map ((diagonal param L).f i) :=
    congrArg (fun f ↦ f.f i) hl
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, E.map_comp, hi, Category.assoc,
    ← E.map_comp, hp, E.map_zero, comp_zero]

private theorem components (α : (D).obj P ⟶ (D).obj L)
    (hl : (D).map l = α ≫ (D).map (diagonal param L)) :
    (D).map (l ≫ mappingCocone.fst (difference param L)) =
      α ≫ (D).map (biprod.lift (arithmeticToRational param L) (arithmeticToIntegral L)) := by
  rw [Functor.map_comp, hl, Category.assoc, ← Functor.map_comp, diagonal,
    mappingCocone.lift_fst]

private theorem projection_reduction (α : (D).obj P ⟶ (D).obj L)
    (hl : (D).map l = α ≫ (D).map (diagonal param L))
    {T : CochainComplex (ModuleCat.{1} S) ℤ}
    (p : arithmeticRational param L ⊞ arithmeticIntegral L ⟶ T)
    (u : L ⟶ T)
    (hu : biprod.lift (arithmeticToRational param L) (arithmeticToIntegral L) ≫ p = u) :
    (D).map (l ≫ mappingCocone.fst (difference param L) ≫ p) = α ≫ (D).map u := by
  rw [← Category.assoc, Functor.map_comp, components param L l E α hl,
    Category.assoc, ← Functor.map_comp, hu]

end Arithmetic

section Descent

variable {B : Type 1} [CommRing B] (q : S →+* B) (param : S)
local notation "E" => ModuleCat.extendScalars q
local notation "D" => Functor.mapHomologicalComplex E (ComplexShape.up ℤ)
local notation "I" => Ideal.span (Singleton.singleton param)
variable {K C L : CochainComplex (ModuleCat.{1} S) ℤ}

/-- Paper: Complete §III.4.6.1.3, p. 358. Strict representatives in the arithmetic
square from compatible derived maps on the quotients of the explicit shifted cone.
The rational component comes from one map before passing to the quotients. -/
public theorem finite_arithmetic (hs : Function.Surjective q) (hk : RingHom.ker q = I)
    (hc : ∀ i, IsAdicComplete I (L.X i)) (hr : ∀ i, IsSMulRegular (L.X i) param)
    (hp : ∀ i (n m : ℕ), m ≠ 0 →
      IsSMulRegular (L.X i ⧸ (I ^ n • ⊤ : Submodule S (L.X i))) (m : S))
    (t : Q.obj K ≅ Q.obj C) (α : (D).obj K ⟶ (D).obj L)
    (ha : HasFiniteMaps q param t (α ≫ (D).map (diagonal param L))) :
    let W := arithmeticCocone param L
    ∃ (P : CochainComplex (ModuleCat.{1} S) ℤ) (s : P ⟶ K)
      (aQ : P ⟶ arithmeticRational param L)
      (a : ∀ n : ℕ, P ⟶ powQuotientComplex I n W),
      QuasiIso s ∧
      (∀ m n (hmn : m ≤ n), a n ≫ powQuotientComplexTransition I hmn W = a m) ∧
      (∀ n, a n ≫ powQuotientComplexMap I n (arithmeticCoconeRationalProjection param L) =
        aQ ≫ powQuotientComplexUnit I n (arithmeticRational param L)) ∧
      (D).map (a 1) = ((D).map s ≫ α) ≫
        (D).map (arithmeticCoconeUnit param L ≫ powQuotientComplexUnit I 1 W) := by
  have hw := complete_cocone param (difference param L) (complete_rational param L)
    (complete_integral param L hc hr hp) (complete_rational param (arithmeticIntegral L))
  obtain ⟨P, s, l, hs', hl⟩ := strictify q param hs hk hw t _ ha
  rw [← Category.assoc] at hl
  let A := ModuleCat.extendScalars.{1,1,1} q
  have : A.Additive := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} q).left_adjoint_additive
  let β := (A.mapHomologicalComplex (ComplexShape.up ℤ)).map s ≫ α
  have hx := projection_reduction param L l A β hl biprod.fst _ (biprod.lift_fst _ _)
  have hy := projection_reduction param L l A β hl biprod.snd _ (biprod.lift_snd _ _)
  obtain ⟨a, ht, hQ, he⟩ := finite_of_overlap A param L β _ _ _
    (homotopy_equation param L l) hx hy (homotopy_reduction param L l A β hl)
  exact ⟨P, s, l ≫ mappingCocone.fst (difference param L) ≫ biprod.fst, a, hs', ht, hQ, he⟩

end Descent

end Masullo.ADIII.FrameDescent
