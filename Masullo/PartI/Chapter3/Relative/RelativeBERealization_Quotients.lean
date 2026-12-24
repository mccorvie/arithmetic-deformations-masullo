module

public import Masullo.PartI.Chapter3.Relative.HabiroRelativeComplex
import Masullo.PartI.Chapter3.Relative.RelativeBERealization_Quotients_Imports

/-! # The specified Habiro cone and the strict limit

The strict levelwise limit in the proof of `HabiroRelativeComplex.c1` is
private. The public datum `AlgebraCompletion` retains the quotient maps,
their factorization through the unit and the identification of that unit.
We show that these alone force the map to the strict limit to be a
quasi-isomorphism. The division and regular reduction arguments below
adapt the corresponding private proofs in `HabiroRelativeComplex`. -/

noncomputable section
namespace Masullo.Complete.Relative.BERealization

open CategoryTheory Limits Pretriangulated CochainComplex HomologicalComplex
open Masullo.ADII Hab Higher Scholze RelativeTotal RelativeNerve HabiroRelativeComplex
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section
namespace Ordinary
variable {R : Type} [CommRing R] {M N : ModuleCat.{0} R}

variable (r : R)

private def sub (M : ModuleCat.{0} R) : Submodule R M :=
  LinearMap.range (r • LinearMap.id : M →ₗ[R] M)

private def reduce : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (M ⧸ sub r M)
  map {A B} f := ModuleCat.ofHom ((sub r A).mapQ (sub r B) f.hom (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_smul f.hom r x).symm⟩))
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private instance ordinaryReduceAdditive : (reduce r).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private def q : 𝟭 (ModuleCat.{0} R) ⟶ reduce r where
  app M := ModuleCat.ofHom (sub r M).mkQ
  naturality _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private theorem q_zero (x : M) : (q r).app M x = 0 ↔ ∃ z : M, x = r • z :=
  (Submodule.Quotient.mk_eq_zero (sub r M)).trans (exists_congr fun _ => eq_comm)

private theorem q_surj (M : ModuleCat.{0} R) : Function.Surjective ((q r).app M) :=
  Submodule.Quotient.mk_surjective (sub r M)

variable {r} {f : M ⟶ N}

private theorem mod_iso (hf : Reduction r f) : IsIso ((reduce r).map f) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have h (x : M) : (reduce r).map f ((q r).app M x) = (q r).app N (f x) := rfl
  constructor
  · apply (injective_iff_map_eq_zero ((reduce r).map f).hom).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := q_surj r M x
    obtain ⟨y, hy⟩ := (q_zero r (f a)).mp hx
    exact (q_zero r a).mpr (hf.kernel a y hy)
  · intro x
    obtain ⟨y, rfl⟩ := q_surj r N x
    obtain ⟨a, z, hz⟩ := hf.lift y
    refine ⟨(q r).app M a, (sub_eq_zero.mp ?_).symm⟩
    rw [h, ← map_sub]
    exact (q_zero r _).mpr ⟨z, hz⟩

private def modSequence (r : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ) :=
  ShortComplex.mk (r • 𝟙 K)
    (show K ⟶ ((reduce r).mapHomologicalComplex _).obj K from
      ((q r).mapHomologicalComplex _).app K) (by
      ext1 n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (q_zero r (r • x)).mpr ⟨x, rfl⟩)

private theorem mod_exact (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ n, IsSMulRegular (K.X n) r) : (modSequence r K).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  refine ModuleCat.shortComplex_shortExact _ ?_ (hK n) (q_surj r (K.X n))
  intro x
  exact (q_zero r (M := K.X n) x).trans (exists_congr fun _ => eq_comm)

private theorem regular_iso {M N : ModuleCat.{0} R} (e : M ≅ N)
    (hn : IsSMulRegular N r) : IsSMulRegular M r :=
  fun x y hxy => e.toLinearEquiv.injective (hn (by
    dsimp only
    rw [← map_smul, ← map_smul, show r • x = r • y from hxy]))

private theorem regular_prod {M N : ModuleCat.{0} R}
    (hm : IsSMulRegular M r) (hn : IsSMulRegular N r) :
    IsSMulRegular (ModuleCat.of R (M × N)) r :=
  fun _ _ he => Prod.ext (hm (congrArg Prod.fst he)) (hn (congrArg Prod.snd he))

/-- If reduction is an isomorphism degreewise and the terms are regular,
multiplication by r is invertible on the derived cone. -/
private theorem cone {C D : CochainComplex (ModuleCat.{0} R) ℤ} {g : C ⟶ D}
    (hg : ∀ n, Reduction r (g.f n)) :
    IsIso (r • 𝟙 (DerivedCategory.Q.obj
      (CochainComplex.mappingCone g))) := by
  let f := g
  let K := CochainComplex.mappingCone f
  let G := (reduce r).mapHomologicalComplex (.up ℤ)
  have h : IsIso (G.map f) := by
    have hm (n : ℤ) : IsIso ((G.map f).f n) := mod_iso (hg n)
    exact Hom.isIso_of_components _
  have hz : IsZero (DerivedCategory.Q.obj (G.obj K)) :=
    (Triangle.isZero₃_of_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished (G.map f))
      (DerivedCategory.Q.map_isIso (G.map f))).of_iso
        (DerivedCategory.Q.mapIso (CochainComplex.mappingCone.mapHomologicalComplexIso f (reduce r)))
  have hK (n : ℤ) : IsSMulRegular (K.X n) r := regular_iso
    (homotopyCofiber.XIsoBiprod f n (n+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _)
    (regular_prod ((hg _).left)
      ((hg _).right))
  have hi : IsIso (DerivedCategory.Q.map (r • 𝟙 K)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished
      (mod_exact K hK))).mp hz
  rwa [Functor.map_smul, DerivedCategory.Q.map_id] at hi
end Ordinary
end

/-! ### Reduction of a completed module

Suppose that for every r and i there is a j at which the modulus is divisible
by aᵣ aᵢ. To divide a compatible family with zero r-coordinate by aᵣ, lift its
j-coordinate to the original module and divide there. Regularity makes the
result independent of the lift modulo aᵢ. -/

section Division
open Opposite

variable {k : Type} [CommRing k] {T : ℕᵒᵖ ⥤ ModuleCat.{0} k} {M : ModuleCat.{0} k}
  (s : Cone T) (u : M ⟶ s.pt) (a : ℕ → k)
local notation "π₀(" n ")" => s.π.app (op n)

private theorem coord_eq {i j : ℕ} (h : i ≤ j) {x y : s.pt} (e : π₀(j) x = π₀(j) y) :
    π₀(i) x = π₀(i) y := by
  rw [← s.w (homOfLE h).op]
  exact congrArg (T.map (homOfLE h).op) e

private theorem divide_eq (r : ℕ) (hr : IsSMulRegular M (a r))
    (hk : ∀ n (x : M), π₀(n) (u x) = 0 ↔ ∃ z, a n • z = x)
    {i j : ℕ} (hd : a r * a i ∣ a j) {x y : M}
    (e : π₀(j) (u (a r • x)) = π₀(j) (u (a r • y))) :
    π₀(i) (u x) = π₀(i) (u y) := by
  obtain ⟨z, hz⟩ := (hk j (a r • x - a r • y)).mp (by rw [map_sub, map_sub, e, sub_self])
  obtain ⟨b, hb⟩ := hd
  rw [hb, mul_smul, mul_smul, ← smul_sub] at hz
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub]
  exact (hk i _).mpr ⟨b • z, hr hz⟩

private theorem coord_ext (hs : IsLimit s) (x y : s.pt) (h : ∀ n, π₀(n) x = π₀(n) y) :
    x = y := by
  have ht := (Types.isLimit_iff _).mp ⟨isLimitOfPreserves (forget (ModuleCat k)) hs⟩
  obtain ⟨_, _, uniq⟩ := ht (fun n => s.π.app n y)
    (fun f => ConcreteCategory.congr_hom (s.w f) y)
  exact (uniq x (fun n => h n.unop)).trans (uniq y (fun _ => rfl)).symm

private theorem divide_in_limit (hs : IsLimit s)
    (hg : ∀ r i, ∃ j, i ≤ j ∧ r ≤ j ∧ a r * a i ∣ a j)
    (hp : ∀ n, Function.Surjective (u ≫ π₀(n)) ∧
      ∀ x, π₀(n) (u x) = 0 ↔ ∃ z, a n • z = x)
    (r : ℕ) (hr : IsSMulRegular M (a r))
    (w : s.pt) (hw : π₀(r) w = 0) : ∃ v, w = a r • v := by
  have ht := (Types.isLimit_iff _).mp ⟨isLimitOfPreserves (forget (ModuleCat k)) hs⟩
  choose N hN hR hd using hg r
  have lift (n : ℕ) (hn : r ≤ n) : ∃ z, π₀(n) (u (a r • z)) = π₀(n) w := by
    obtain ⟨v, hv⟩ := (hp n).1 (π₀(n) w)
    obtain ⟨z, hz⟩ := (hp r).2 v |>.mp ((coord_eq s hn (x := u v) (y := w) hv).trans hw)
    exact ⟨z, hz.symm ▸ hv⟩
  choose z hz using fun i => lift (N i) (hR i)
  have compat {i j : ℕ} (h : i ≤ j) : π₀(i) (u (z j)) = π₀(i) (u (z i)) := by
    obtain ⟨b, hb⟩ := lift (max (N i) (N j)) ((hR i).trans (le_max_left _ _))
    have aux (l : ℕ) (hl : N l ≤ max (N i) (N j)) :
        π₀(l) (u b) = π₀(l) (u (z l)) :=
      divide_eq s u a r hr (fun n => (hp n).2) (hd l) ((coord_eq s hl hb).trans (hz l).symm)
    exact (coord_eq s h (aux j (le_max_right _ _))).symm.trans (aux i (le_max_left _ _))
  obtain ⟨v, hv, _⟩ := ht (fun i => s.π.app i (u (z i.unop))) (by
    intro i j f
    exact (ConcreteCategory.congr_hom (s.w f) _).trans (compat (leOfHom f.unop)))
  refine ⟨v, coord_ext s hs w _ fun i => ?_⟩
  have ev : π₀(i) v = π₀(i) (u (z i)) := hv (op i)
  rw [map_smul, ev, ← map_smul, ← map_smul]
  exact (coord_eq s (hN i) (hz i)).symm

private theorem completion_reduction (hs : IsLimit s)
    (hg : ∀ r i, ∃ j, i ≤ j ∧ r ≤ j ∧ a r * a i ∣ a j)
    (hp : ∀ n, Function.Surjective (u ≫ π₀(n)) ∧
      ∀ x, π₀(n) (u x) = 0 ↔ ∃ z, a n • z = x)
    (r : ℕ) (hr : IsSMulRegular M (a r)) : Reduction (a r) u := by
  choose N hN _hR hd using hg r
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro x y e
    apply coord_ext s hs
    intro i
    obtain ⟨v, hv⟩ := (hp (N i)).1 (π₀(N i) x)
    obtain ⟨w, hw⟩ := (hp (N i)).1 (π₀(N i) y)
    have eq : π₀(N i) (u v) = π₀(N i) x := hv
    have eq' : π₀(N i) (u w) = π₀(N i) y := hw
    rw [← coord_eq s (hN i) eq, ← coord_eq s (hN i) eq']
    apply divide_eq s u a r hr (fun n => (hp n).2) (hd i)
    rw [map_smul, map_smul, map_smul, map_smul, eq, eq', ← map_smul, ← map_smul]
    exact congrArg (π₀(N i)) e
  · intro y
    obtain ⟨x, hx⟩ := (hp r).1 (π₀(r) y)
    let w := y - u x
    have hw : π₀(r) w = 0 := by
      dsimp only [w]
      rw [map_sub]
      exact sub_eq_zero.mpr hx.symm
    obtain ⟨v, hv⟩ := divide_in_limit s u a hs hg hp r hr w hw
    exact ⟨x, v, hv⟩
  · intro x y e
    obtain ⟨v, hv⟩ := (hp r).1 (π₀(r) y)
    suffices h : π₀(r) (u x) = 0 from ((hp r).2 x |>.mp h).imp (fun _ => Eq.symm)
    have ev : π₀(r) (u v) = π₀(r) y := hv
    rw [e, map_smul, ← ev, ← map_smul, ← map_smul]
    exact ((hp r).2 _).mpr ⟨v, rfl⟩

end Division

local notation "Q" => DerivedCategory.Q
local notation "S" => Polynomial ℤ
local notation "CH" => CochainComplex (ModuleCat Habiro : Type 1) ℤ
local notation "α₀(" n ")" => algebraMap S Habiro (Hab.a n)

section
open CountableMilnorTower

private theorem complete_limit {T : ℕᵒᵖ ⥤ CH} (s : Cone T) (hs : IsLimit s)
    (he : ∀ n, Epi (T.map (homOfLE (Nat.le_succ n)).op))
    (hz : ∀ n : ℕ, α₀(n) • 𝟙 (T.obj ⟨n⟩) = 0) :
    IsCyclotomicallyComplete ((Q).obj s.pt) := by
  have h := quasiIso_augmentationMap_ofCone s hs
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h
  obtain ⟨δ, hd⟩ := map_quasiIso_and_milnor_triangle.2 T
  have hc : IsCyclotomicallyComplete ((Q).obj (countableMilnorFunctor.obj T)) := by
    refine IsCyclotomicallyComplete.of_derivedLimit («B» := T ⋙ Q) ⟨_, δ, hd⟩ ?_
    intro n X hx f
    have := hx n
    have hh := congrArg (Q).map (hz n)
    rw [Functor.map_smul, (Q).map_id, (Q).map_zero] at hh
    change (X ⟶ (Q).obj (T.obj ⟨n⟩)) at f
    rw [← cancel_epi (α₀(n) • 𝟙 X), comp_zero, Linear.smul_comp, Category.id_comp,
      ← Category.comp_id f, ← Linear.comp_smul, hh, comp_zero]
  intro X hx f
  let p : s.pt ⟶ countableMilnorFunctor.obj T := (TowerAugmentation.ofCone s).augmentationMap
  have : IsIso ((Q).map p) := hi
  apply (cancel_mono ((Q).map p)).mp
  rw [zero_comp]
  exact hc X hx _

private theorem precision_dvd {i j : ℕ} (h : i ≤ j) : Hab.a i ∣ Hab.a j :=
  Ideal.span_singleton_le_span_singleton.mp (habiroSystem.anti h)

-- A later factor 1 - q^(j+1) can be chosen with r+1 dividing j+1.
private theorem precision_product (r i : ℕ) :
    ∃ j, i ≤ j ∧ r ≤ j ∧ Hab.a r * Hab.a i ∣ Hab.a j := by
  induction r with
  | zero => exact ⟨i, le_rfl, Nat.zero_le _, by rw [Hab.a, Finset.prod_range_zero, one_mul]⟩
  | succ r ih =>
    obtain ⟨n, hi, hr, hn⟩ := ih
    obtain ⟨j, hj⟩ : ∃ j, (r+1) * (n / (r+1) + 1) = j + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))
    have hnj : n ≤ j := by
      have hlt := Nat.lt_mul_div_succ n (Nat.succ_pos r)
      rw [hj] at hlt
      exact Nat.lt_succ_iff.mp hlt
    refine ⟨j+1, by omega, by omega, ?_⟩
    rw [Hab.a_succ, mul_right_comm, Hab.a_succ j]
    refine mul_dvd_mul (hn.trans (precision_dvd hnj)) ?_
    rw [← hj, pow_mul]
    exact one_sub_dvd_one_sub_pow _ _

-- Both the given completion unit and the map to the strict limit are
-- quotient equivalences. Compare them by precomposition on complete targets.
private theorem compare_complete {X Y Z : DerivedCategory (ModuleCat.{0} Habiro)}
    (u : X ⟶ Y) (f : Y ⟶ Z) (hy : IsCyclotomicallyComplete Y)
    (hz : IsCyclotomicallyComplete Z)
    (hu : ∀ n, IsIso ((derivedReduction α₀(n)).map u))
    (hf : ∀ n, IsIso ((derivedReduction α₀(n)).map (u ≫ f))) :
    IsIso f := by
  obtain ⟨g, hg⟩ := (bijective_precomp_of_cyclotomic_reduction hf hy).surjective u
  change (u ≫ f) ≫ g = u at hg
  refine ⟨g, (bijective_precomp_of_cyclotomic_reduction hu hy).injective ?_,
    (bijective_precomp_of_cyclotomic_reduction hf hz).injective ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (hg.trans (Category.comp_id _).symm)
  · rw [← Category.assoc, hg, Category.comp_id]

private theorem strict_comparison {T : ℕᵒᵖ ⥤ CH} (s : Cone T) (hs : IsLimit s)
    {X Y : CH} (u : X ⟶ Y) (f : Y ⟶ s.pt)
    (hc : IsCyclotomicallyComplete ((Q).obj Y))
    (hu : ∀ n, IsIso ((derivedReduction α₀(n)).map ((Q).map u)))
    (he : ∀ n, Epi (T.map (homOfLE (Nat.le_succ n)).op))
    (hq : ∀ r n, let p := ((u ≫ f) ≫ s.π.app ⟨r⟩).f n
      IsSMulRegular (X.X n) α₀(r) ∧ Function.Surjective p ∧
        ∀ x, p x = 0 ↔ ∃ z, α₀(r) • z = x) :
    QuasiIso f := by
  have hz (r : ℕ) : α₀(r) • 𝟙 (T.obj ⟨r⟩) = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let p := ((u ≫ f) ≫ s.π.app ⟨r⟩).f n
    obtain ⟨y, hy⟩ := (hq r n).2.1 x
    have h : p (α₀(r) • y) = 0 := ((hq r n).2.2 _).mpr ⟨y, rfl⟩
    rw [map_smul] at h
    exact (congrArg (fun z => α₀(r) • z) hy.symm).trans h
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  apply compare_complete ((Q).map u) _ hc (complete_limit s hs he hz) hu
  intro r
  rw [← Functor.map_comp]
  apply (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished _)
    (a_isRegular r).left).mpr
  apply Ordinary.cone
  intro n
  refine completion_reduction _ _ (fun i => α₀(i))
    (isLimitOfPreserves (HomologicalComplex.eval _ _ n) hs) ?_
    (fun i => (hq i n).2) r (hq r n).1
  intro l i
  obtain ⟨j, hi, hl, hd⟩ := precision_product l i
  refine ⟨j, hi, hl, ?_⟩
  rw [← map_mul]
  exact map_dvd (algebraMap S Habiro) hd

end

public section

open Opposite
variable {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R} (M : AlgebraCompletion F)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "B" => Masullo.System.limit (baseSystem d)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of B)
local notation "U" => ModuleCat.restrictScalars (habiroBase d)
local notation "V" => Functor.mapHomologicalComplex (U) (ComplexShape.up ℤ)
local notation "L" => (Ev) ⋙ (V) ⋙ Q
local notation "pt" => FintypeCat.of (Fin 1)

/-- All transition maps are degreewise surjective at every finite set. -/
theorem transition_epi (E : Sm) (I : FintypeCat.{0}) (n : ℕ) :
    Epi (((M.tower.map (homOfLE (Nat.le_succ n)).op).app E).app I) := by
  let f := (homOfLE (Nat.le_succ n)).op
  have : Epi (((M.reduce.app (op n)).app E).app I) := HomologicalComplex.epi_of_epi_f _
    fun m => (ModuleCat.epi_iff_surjective _).mpr (M.quotient n E I m).2.1
  have e : M.reduce.app (op (n+1)) ≫ M.tower.map f = M.reduce.app (op n) :=
    (M.reduce.naturality f).symm.trans (Category.id_comp _)
  exact epi_of_epi_fac (congrArg (fun g => g.app I) (congr_app e E) :
    ((M.reduce.app (op (n+1))).app E).app I ≫ ((M.tower.map f).app E).app I =
      ((M.reduce.app (op n)).app E).app I)

/-- Singleton evaluation of the specified completion cone before realization. -/
@[expose] def singletonCone (E : Sm) : Cone (M.tower.flip.obj E ⋙ (Ev)) :=
  (((evaluation Sm _).obj E) ⋙ (Ev)).mapCone (⟨M.algebra, M.cone⟩ : Cone M.tower)

section

private theorem unit_mod (E : Sm) (n : ℕ) :
    IsIso ((derivedReduction α₀(n)).map ((L).map (M.unit.app E))) := by
  let G := derivedReduction α₀(n)
  have h : (L).map (M.unit.app E) ≫ M.identifies.hom.app E =
      (L).map (M.comparison.app E) ≫ (Q).map ((toTotal F).app E) ≫ (cyclotomicUnit F).app E :=
    NatTrans.congr_app M.unit_eq E
  have hc : IsIso ((L).map (M.comparison.app E)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((quasiIso_map_iff_of_preservesHomology _ (U)).mpr (M.weak E))
  have ht := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (toTotal_quasiIso F E)
  have := isIso_cyclotomicCompletionUnit_reduction_a n
  have hu : IsIso (G.map ((cyclotomicUnit F).app E)) := inferInstanceAs
    (IsIso ((Functor.whiskerRight cyclotomicCompletionUnit G).app ((total F).obj E)))
  erw [← isIso_comp_right_iff _ (G.map (M.identifies.hom.app E)), ← G.map_comp, h,
    G.map_comp, G.map_comp]
  exact IsIso.comp_isIso' (G.map_isIso _) (IsIso.comp_isIso' (G.map_isIso _) hu)

end

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The actual projections
induce a quasi-isomorphism to the strict limit over the completed base. -/
theorem singleton_limit (E : Sm) :
    QuasiIso (limit.lift _ (singletonCone M E)) := by
  let T := M.tower.flip.obj E ⋙ (Ev)
  let u := (Ev).map (M.unit.app E)
  let f := limit.lift T (singletonCone M E)
  apply (quasiIso_map_iff_of_preservesHomology _ (U)).mp
  apply strict_comparison ((V).mapCone (limit.cone T))
    (isLimitOfPreserves (V) (limit.isLimit T)) ((V).map u) ((V).map f) _ (unit_mod M E)
  · intro n
    have : Epi (T.map (homOfLE (Nat.le_succ n)).op) := transition_epi M E pt n
    exact (V).map_epi _
  · intro r n
    have e : (u ≫ f) ≫ limit.π T (op r) = (Ev).map ((M.reduce.app (op r)).app E) := by
      erw [Category.assoc, show f ≫ limit.π T (op r) = (singletonCone M E).π.app (op r) from
        limit.lift_π _ _]
      exact congrArg (Ev).map (congr_app (congr_app M.projects (op r)) E)
    have he : ((V).map u ≫ (V).map f) ≫ ((V).mapCone (limit.cone T)).π.app (op r) =
        (V).map ((Ev).map ((M.reduce.app (op r)).app E)) :=
      (congrArg (· ≫ _) ((V).map_comp u f).symm).trans
        (((V).map_comp _ _).symm.trans (congrArg (V).map e))
    dsimp only
    rw [he]
    exact M.quotient r E pt n
  · intro X hx g
    apply (cancel_mono (M.identifies.hom.app E)).mp
    rw [zero_comp]
    exact (isCyclotomicCompletion_obj ((total F).obj E)).complete X hx _

end
end Masullo.Complete.Relative.BERealization
