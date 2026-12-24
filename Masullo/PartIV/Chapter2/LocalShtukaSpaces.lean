module

public import Masullo.PartIV.Chapter2.LocalSpecialization
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.CategoryTheory.Sites.Sheaf
import Masullo.PartIV.Chapter2.LocalShtukaSpaces_Imports

/-! Complete §IV.2.8.1, pp. 435–436. We use charts with a basis of T.
On the Frobenius cover the source bundle is trivial and the target has
descent matrix b. A change of integral basis acts on the right.
Descent of these charts allows nonconstant local systems. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped Matrix TensorProduct
open Matrix (GeneralLinearGroup)
open Opposite

variable {p n : ℕ} [Fact p.Prime]

/-- Paper: Complete IV.2.8.1, p. 435. Dominance for decreasing integral tuples,
including the determinant condition. -/
@[expose] def LegBound (a μ : Fin n → ℤ) : Prop :=
  Antitone a ∧ Antitone μ ∧
  (∀ k : Fin n, ∑ i ∈ Finset.Iic k, a i ≤ ∑ i ∈ Finset.Iic k, μ i) ∧
  ∑ i, a i = ∑ i, μ i

/-- Paper: Complete IV.2.8.2, p. 437. A central translate of a zero-one cocharacter. -/
@[expose] def LegMinuscule (μ : Fin n → ℤ) : Prop :=
  Antitone μ ∧ ∃ c : ℤ, ∀ i, μ i = c ∨ μ i = c + 1

/-- Paper: Complete IV.2.8.1, p. 435. A dominant tuple is bounded by itself. -/
theorem LegBound.refl {μ : Fin n → ℤ} (h : Antitone μ) : LegBound μ μ :=
  ⟨h, h, fun _ => le_rfl, rfl⟩

/-- Paper: Complete IV.2.8.2, p. 437. A minuscule bound forces the elementary
divisors to equal the prescribed tuple, including its central shift. -/
theorem LegBound.eq_minuscule {a μ : Fin n → ℤ} (h : LegBound a μ)
    (hm : LegMinuscule μ) : a = μ := by
  obtain ⟨ha, _, hle, he⟩ := h
  obtain ⟨_, c, hc⟩ := hm
  have hall (i : Fin n) : μ i ≤ a i := by
    by_contra! hi
    let s := Finset.univ.filter (fun j => j < i)
    have hs : ∑ j ∈ s, a j ≤ ∑ j ∈ s, μ j := by
      by_cases hne : s.Nonempty
      · have hmax := Finset.mem_filter.mp (s.max'_mem hne)
        have eq : s = Finset.Iic (s.max' hne) := by
          ext j
          rw [Finset.mem_Iic]
          exact ⟨fun hj => s.le_max' j hj,
            fun hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.trans_lt hmax.2⟩⟩
        rw [eq]
        exact hle _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, Finset.sum_empty]
    have ht : ∑ j ∈ Finset.univ.filter (fun j => ¬j < i), a j <
        ∑ j ∈ Finset.univ.filter (fun j => ¬j < i), μ j := by
      refine Finset.sum_lt_sum (fun j hj => ?_) ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_irrefl _⟩, hi⟩
      have hij := ha (le_of_not_gt (Finset.mem_filter.mp hj).2)
      have hi' := hc i
      have hj' := hc j
      omega
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => j < i) a,
      ← Finset.sum_filter_add_sum_filter_not _ (fun j => j < i) μ] at he
    exact (add_lt_add_of_le_of_lt hs ht).ne he
  funext i
  by_contra hi
  exact (Finset.sum_lt_sum (fun j _ => hall j)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hall i) (Ne.symm hi)⟩).ne he.symm

/-- Paper: Complete IV.2.8.2.4, p. 436. Integral powers in the unit group
of the punctured ring, including negative exponents. -/
@[expose] def legDiagonal {S : Type} [CommRing S] (z : Sˣ) (a : Fin n → ℤ) :
    GL (Fin n) S where
  val := Matrix.diagonal fun i => ↑(z ^ a i)
  inv := Matrix.diagonal fun i => ↑((z ^ a i)⁻¹)
  val_inv := by simp only [Matrix.diagonal_mul_diagonal, Units.mul_inv, Matrix.diagonal_one]
  inv_val := by simp only [Matrix.diagonal_mul_diagonal, Units.inv_mul, Matrix.diagonal_one]

local notation "𝕜" => AlgebraicClosure (ZMod p)
local notation "W₀" => WittVector p 𝕜
local notation "Q₀" => FractionRing W₀

/-- Paper: Complete IV.2.8.1, p. 435. The isocrystal matrix over
W(F̄_p)[1/p] and the dominant bound. Frobenius acts by b after Witt Frobenius. -/
structure ShtukaDatum (p n : ℕ) [Fact p.Prime] where
  b : GL (Fin n) (FractionRing (WittVector p (AlgebraicClosure (ZMod p))))
  μ : Fin n → ℤ
  dominant : Antitone μ

/-- Paper: Complete IV.2.8.1, p. 435. The degree of the bundle is minus
the valuation of det b (Scholze–Weinstein, Definition 24.1.1). -/
@[expose] def ShtukaDatum.HasDegree (d : ShtukaDatum p n) (m : ℤ) : Prop :=
  ∃ u : W₀ˣ, (GeneralLinearGroup.det d.b : Q₀) =
    (p : Q₀) ^ (-m) * algebraMap W₀ Q₀ u.val

/-- Paper: Complete IV.2.8.1, p. 435. A level on the integral lattice,
including the trivial subgroup for a full basis at infinite level. -/
structure TateLevel (p n : ℕ) [Fact p.Prime] where
  K : Subgroup (GL (Fin n) ℤ_[p])
  level : K = ⊥ ∨ (IsOpen (K : Set (GL (Fin n) ℤ_[p])) ∧ IsCompact (K : Set (GL (Fin n) ℤ_[p])))

/-- Paper: Complete IV.2.8.1, p. 435. The full integral level. -/
theorem integralLevel_exists (p n : ℕ) [Fact p.Prime] :
    ∃ K : TateLevel p n, K.K = ⊤ := by
  let : CompactSpace (Matrix (Fin n) (Fin n) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → ℤ_[p]))
  exact ⟨⟨⊤, Or.inr ⟨isOpen_univ, isCompact_univ⟩⟩, rfl⟩

/-- Paper: Complete IV.2.8.1, p. 435. An affinoid perfectoid test with untilt
over Q̆_p, in integral coordinates. O is O⁺ of the untilt, O[1/p] its Tate
ring, and PreTilt O p is U⁺. R and K are the actual completed and punctured
period rings. We work on the nonempty affinoid basis. -/
structure LegTest (p : ℕ) [Fact p.Prime] where
  O : Type
  [ringO : CommRing O]
  [perfectoid : TauCeti.Perfectoid.IsIntegralPerfectoid p O]
  [nonunit : Fact (¬ IsUnit (p : O))]
  [complete : IsAdicComplete (Ideal.span {(p : O)}) O]
  closed : IsIntegrallyClosedIn O (Localization.Away (p : O))
  regular : IsRegular (p : O)
  residue : AlgebraicClosure (ZMod p) →+* PreTilt O p
  ξ : WittVector p (PreTilt O p)
  kernel : RingHom.ker (WittVector.fontaineTheta O p) = Ideal.span {ξ}
  R : Type
  [ringR : CommRing R]
  inc : WittVector p (PreTilt O p) →+* R
  completion : IsPeriodCompletion p (Ideal.span {ξ}) inc
  separated : IsAdicComplete (Ideal.span {inc ξ}) R
  parameter : IsRegular (inc ξ)
  K : Type
  [ringK : CommRing K]
  [alg : Algebra R K]
  [away : IsLocalization.Away (inc ξ) K]
  unram : FractionRing (WittVector p (AlgebraicClosure (ZMod p))) →+* R
  unram_witt (x : WittVector p (AlgebraicClosure (ZMod p))) :
    unram (algebraMap _ _ x) = inc (WittVector.map residue x)
  zp : ℤ_[p] →+* R
  integral (x : ℤ_[p]) : ∃ t : WittVector p (PreTilt O p),
    inc t = zp x ∧ WittVector.frobenius t = t ∧
    ∀ m : ℕ, ∃ a : ℕ, (p : ℤ_[p]) ^ m ∣ x - a ∧ (p : WittVector p (PreTilt O p)) ^ m ∣ t - a

attribute [instance] LegTest.ringO LegTest.perfectoid LegTest.nonunit LegTest.complete
  LegTest.ringR LegTest.ringK LegTest.alg LegTest.away

/-- Paper: Complete IV.2.8.1, p. 435. Geometric tests have an algebraically
closed complete untilt field with an open bounded valuation subring. -/
@[expose] def LegTest.Geometric (Z : LegTest p) : Prop :=
  ∃ _ : IsDomain Z.O, ValuationRing Z.O ∧ IsAlgClosed (FractionRing Z.O) ∧
    ∀ x : FractionRing Z.O, ∃ (m : ℕ) (a : Z.O),
      (p : FractionRing Z.O) ^ m * x = algebraMap Z.O (FractionRing Z.O) a

/-- Paper: Complete IV.2.8.2, p. 436. A map of tests and its induced
maps on relative period rings. Arrows point in the geometric direction. -/
structure LegMap (X Y : LegTest p) where
  plus : Y.O →+* X.O
  base : (PreTilt.map p plus).comp Y.residue = X.residue
  dR : Y.R →+* X.R
  witt : dR.comp Y.inc = X.inc.comp (WittVector.map (PreTilt.map p plus))
  constants : dR.comp Y.unram = X.unram
  integral : dR.comp Y.zp = X.zp
  punct : Y.K →+* X.K
  square : punct.comp (algebraMap Y.R Y.K) = (algebraMap X.R X.K).comp dR

instance instCategoryLegTest (p : ℕ) [Fact p.Prime] : Category (LegTest p) where
  Hom := LegMap
  id X := ⟨RingHom.id _, by rw [PreTilt.map_id, RingHom.id_comp], RingHom.id _,
    by rw [PreTilt.map_id, WittVector.map_id, RingHom.comp_id, RingHom.id_comp],
    RingHom.id_comp _, RingHom.id_comp _, RingHom.id _, by rw [RingHom.comp_id, RingHom.id_comp]⟩
  comp f g :=
    { plus := f.plus.comp g.plus
      base := by rw [PreTilt.map_comp, RingHom.comp_assoc, g.base, f.base]
      dR := f.dR.comp g.dR
      witt := by rw [RingHom.comp_assoc, g.witt, ← RingHom.comp_assoc, f.witt,
        RingHom.comp_assoc, PreTilt.map_comp, WittVector.map_comp]
      constants := by rw [RingHom.comp_assoc, g.constants, f.constants]
      integral := by rw [RingHom.comp_assoc, g.integral, f.integral]
      punct := f.punct.comp g.punct
      square := by rw [RingHom.comp_assoc, g.square, ← RingHom.comp_assoc, f.square,
        RingHom.comp_assoc] }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Paper: Complete IV.2.8.2, p. 436. Regard the ring maps as a site arrow. -/
@[expose] def LegMap.arrow {X Z : LegTest p} (f : LegMap X Z) : X ⟶ Z := f

/-- Paper: Complete IV.2.8.2, p. 436. Points of Spa(O[1/p],O) as bounded
valuations on O, continuous for the p-adic topology and nonzero on p. -/
structure LegValuation (Z : LegTest p) where
  Γ : Type
  [group : LinearOrderedCommGroupWithZero Γ]
  val : Valuation Z.O Γ
  bounded (x) : val x ≤ 1
  analytic : val (p : Z.O) ≠ 0
  continuous (γ : Γ) : γ ≠ 0 → ∃ m : ℕ, val (p : Z.O) ^ m < γ

attribute [instance] LegValuation.group

/-- Paper: Complete IV.2.8.2, p. 436. On affinoids a v-covering sieve
contains a finite family jointly surjective on the underlying adic spaces. -/
structure LegSite (p : ℕ) [Fact p.Prime] where
  v : GrothendieckTopology (LegTest p)
  covers (Z : LegTest p) (S : Sieve Z) : S ∈ v Z ↔
    ∃ (m : ℕ) (X : Fin m → LegTest p) (f : ∀ i, LegMap (X i) Z),
      (∀ i, S (f i)) ∧ ∀ x : LegValuation Z, ∃ (i : Fin m) (y : LegValuation (X i)),
        x.val.IsEquiv (y.val.comap (f i).plus)


/-- Paper: Complete IV.2.8.1, p. 435. Analytic input on the relative Frobenius
cover Y. M denotes functions meromorphic along the orbit of the leg.
Witt sections respect pullback, Frobenius and Laurent expansion. At each
geometric point expansion is injective and Fontaine's period has weight
one and a simple zero at ξ.
Deviation: the analytic section functor is supplied through this interface. -/
structure LegCurve (p : ℕ) [Fact p.Prime] extends LegSite p where
  M : LegTest p → Type
  [ring (Z : LegTest p) : CommRing (M Z)]
  φ (Z) : M Z ≃+* M Z
  coeff (Z) : FractionRing (WittVector p (AlgebraicClosure (ZMod p))) →+* M Z
  frob (Z) (x : WittVector p (AlgebraicClosure (ZMod p))) :
    φ Z (coeff Z (algebraMap _ _ x)) = coeff Z (algebraMap _ _ (WittVector.frobenius x))
  mer (Z) : Localization.Away Z.ξ →+* M Z
  mer_frob (Z) (x : WittVector p (PreTilt Z.O p)) :
    φ Z (mer Z (algebraMap _ _ x)) = mer Z (algebraMap _ _ (WittVector.frobeniusEquiv p _ x))
  expand (Z) : M Z →+* Z.K
  expand_inj (W : LegTest p) (hW : W.Geometric) : Function.Injective (expand W)
  constants (Z) : (expand Z).comp (coeff Z) = (algebraMap Z.R Z.K).comp Z.unram
  mer_expand (Z) (x : WittVector p (PreTilt Z.O p)) :
    expand Z (mer Z (algebraMap _ _ x)) = algebraMap Z.R Z.K (Z.inc x)
  fontaineT (W : LegTest p) (_ : W.Geometric) : ∃ (t : (M W)ˣ) (u : W.Rˣ),
    φ W t.val = coeff W (p : FractionRing (WittVector p (AlgebraicClosure (ZMod p)))) * t.val ∧
    expand W t.val = algebraMap W.R W.K (u.val * W.inc W.ξ)
  pull {X Y} : LegMap X Y → M Y →+* M X
  pull_id (X) : pull (X := X) (𝟙 X) = RingHom.id _
  pull_comp {X Y Z} (f : LegMap X Y) (g : LegMap Y Z) : pull (f.arrow ≫ g.arrow) = (pull f).comp (pull g)
  pull_φ {X Y} (f : LegMap X Y) : (pull f).comp (φ Y).toRingHom = (φ X).toRingHom.comp (pull f)
  pull_coeff {X Y} (f : LegMap X Y) : (pull f).comp (coeff Y) = coeff X
  pull_mer {X Y} (f : LegMap X Y) (x : WittVector p (PreTilt Y.O p)) :
    pull f (mer Y (algebraMap _ _ x)) =
      mer X (algebraMap _ _ (WittVector.map (PreTilt.map p f.plus) x))
  pull_expand {X Y} (f : LegMap X Y) : (expand X).comp (pull f) = f.punct.comp (expand Y)

attribute [instance] LegCurve.ring
open Matrix.GeneralLinearGroup (map)

variable {D : ShtukaDatum p n} {Y : LegCurve p} {Z : LegTest p}

/-- Paper: Complete IV.2.8.1, p. 435. The invertible leg parameter. -/
@[expose] def LegTest.uniformizer (Z : LegTest p) : Z.Kˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := Z.K) (Z.inc Z.ξ)).unit

/-- Paper: Complete IV.2.8.1, p. 435. Check relative position on all geometric
points using integral changes of bases on both sides of β. -/
@[expose] def BoundedModification (B : GL (Fin n) Z.K) (μ : Fin n → ℤ) : Prop :=
  ∀ (W : LegTest p) (_ : W.Geometric) (f : LegMap W Z),
    ∃ (a : Fin n → ℤ) (U V : GL (Fin n) W.R), LegBound a μ ∧
      map f.punct B = map (algebraMap W.R W.K) U * legDiagonal W.uniformizer a *
        map (algebraMap W.R W.K) V

/-- Paper: Complete IV.2.8.1, p. 435. In a pro-étale frame of T the
geometrically trivial bundle of T[1/p] has identity descent. The other
bundle descends by bφ_p. The displayed intertwiner and its inverse are
regular off the leg, with meromorphic continuation across it. -/
structure LocalShtukaChart (Y : LegCurve p) (D : ShtukaDatum p n) (Z : LegTest p) where
  β : GL (Fin n) (Y.M Z)
  descent : map (Y.coeff Z) D.b * map (Y.φ Z).toRingHom β = β
  bound : BoundedModification (Z := Z) (map (Y.expand Z) β) D.μ

/-- Paper: Complete IV.2.8.1, p. 435. The v-sheaf at level K, described by
its charts. The pointwise orbit test allows varying changes of integral
basis. The v-cover clause glues the local trivializations of T. -/
structure LocalShtukaSpace (Y : LegCurve p) (D : ShtukaDatum p n) (K : TateLevel p n) where
  sht : Sheaf Y.v (Type 1)
  point {Z : LegTest p} : LocalShtukaChart Y D Z → sht.obj.obj (op Z)
  natural {X Z : LegTest p} (f : LegMap X Z) (x : LocalShtukaChart Y D X) (z : LocalShtukaChart Y D Z)
    (h : x.β = map (Y.pull f) z.β) : sht.obj.map (f.arrow.op) (point z) = point x
  orbit {Z : LegTest p} (x y : LocalShtukaChart Y D Z) : point x = point y ↔
    ∀ (W : LegTest p) (_ : W.Geometric) (f : LegMap W Z), ∃ k : K.K,
      map ((Y.expand W).comp (Y.pull f)) x.β =
        map ((Y.expand W).comp (Y.pull f)) y.β * map ((algebraMap W.R W.K).comp W.zp) k.val
  localCharts {Z : LegTest p} (z : sht.obj.obj (op Z)) : ∃ S : Sieve Z, S ∈ Y.v Z ∧ ∀ ⦃X⦄ (f : X ⟶ Z), S f →
    ∃ x : LocalShtukaChart Y D X, point x = sht.obj.map f.op z
  geometric {Z : LegTest p} (h : LegTest.Geometric Z) : Function.Surjective (point (Z := Z))

section

private def pullShtukaChart {X : LegTest p} (f : LegMap X Z) (z : LocalShtukaChart Y D Z) :
    LocalShtukaChart Y D X where
  β := map (Y.pull f) z.β
  descent := by
    have hφ : map (Y.φ X).toRingHom (map (Y.pull f) z.β) =
        map (Y.pull f) (map (Y.φ Z).toRingHom z.β) := by
      simpa only [GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply] using
        congrArg (fun k => map k z.β) (Y.pull_φ f).symm
    have hb : map (Y.pull f) (map (Y.coeff Z) D.b) = map (Y.coeff X) D.b := by
      simpa only [GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply] using
        congrArg (fun k => map k D.b) (Y.pull_coeff f)
    rw [hφ, ← hb, ← map_mul, z.descent]
  bound := by
    intro W hW g
    have he : map (Y.expand X) (map (Y.pull f) z.β) =
        map f.punct (map (Y.expand Z) z.β) := by
      simpa only [GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply] using
        congrArg (fun k => map k z.β) (Y.pull_expand f)
    rw [he]
    exact z.bound W hW (g.arrow ≫ f.arrow)

private theorem coarserPoint_eq {K L : TateLevel p n} (S : LocalShtukaSpace Y D K)
    (T : LocalShtukaSpace Y D L) (h : K.K ≤ L.K) {x y : LocalShtukaChart Y D Z}
    (e : S.point x = S.point y) : T.point x = T.point y := by
  apply (T.orbit x y).2
  intro W hW f
  obtain ⟨k, hk⟩ := (S.orbit x y).1 e W hW f
  exact ⟨⟨k.val, h k.property⟩, hk⟩

private theorem existsUnique_coarserSection {K L : TateLevel p n} (S : LocalShtukaSpace Y D K)
    (T : LocalShtukaSpace Y D L) (h : K.K ≤ L.K) (s : S.sht.obj.obj (op Z)) :
    ∃! t : T.sht.obj.obj (op Z), ∀ ⦃X : LegTest p⦄ (f : X ⟶ Z) (x : LocalShtukaChart Y D X),
      S.point x = S.sht.obj.map f.op s → T.sht.obj.map f.op t = T.point x := by
  -- Use the sieve of all restrictions admitting a chart, so the gluing formula
  -- applies wherever a chart exists.
  let R : Sieve Z :=
    { arrows := fun X f => ∃ x : LocalShtukaChart Y D X, S.point x = S.sht.obj.map f.op s
      downward_closed := by
        intro X W f hf g
        obtain ⟨x, hx⟩ := hf
        refine ⟨pullShtukaChart g x, ?_⟩
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← hx]
        exact (S.natural g _ x rfl).symm }
  obtain ⟨V, hV, hcharts⟩ := S.localCharts s
  have hR : R ∈ Y.v Z := Y.v.superset_covering (fun _ f hf => hcharts f hf) hV
  have lift {X : LegTest p} (f : X ⟶ Z) (hf : R f) :
      ∃ x : LocalShtukaChart Y D X, S.point x = S.sht.obj.map f.op s := hf
  let chart {X : LegTest p} (f : X ⟶ Z) (hf : R f) := (lift f hf).choose
  have chart_spec {X : LegTest p} (f : X ⟶ Z) (hf : R f) :
      S.point (chart f hf) = S.sht.obj.map f.op s := (lift f hf).choose_spec
  let family : Presieve.FamilyOfElements T.sht.obj R.arrows :=
    fun _ f hf => T.point (chart f hf)
  have compatible : family.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible family).2
    intro X W f g hf
    let x := pullShtukaChart g (chart f hf)
    have hx : S.point x = S.sht.obj.map (g ≫ f).op s := by
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← chart_spec f hf]
      exact (S.natural g x _ rfl).symm
    exact (coarserPoint_eq S T h ((chart_spec (g ≫ f) (R.downward_closed hf g)).trans
      hx.symm)).trans (T.natural g x _ rfl).symm
  have sheafFor := (isSheaf_iff_isSheaf_of_type Y.v T.sht.obj).1 T.sht.property R hR
  refine ⟨sheafFor.amalgamate family compatible, ?_, ?_⟩
  · intro X f x hx
    have hf : R f := ⟨x, hx⟩
    exact (sheafFor.valid_glue compatible f hf).trans
      (coarserPoint_eq S T h ((chart_spec f hf).trans hx.symm))
  · intro t ht
    apply sheafFor.isSeparatedFor.ext
    intro X f hf
    exact (ht f _ (chart_spec f hf)).trans (sheafFor.valid_glue compatible f hf).symm

end

/-- Paper: Complete IV.2.8.1, p. 435. The same chart with a coarser level
induces the forgetful map.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem forgetTateLevel {K L : TateLevel p n} (S : LocalShtukaSpace Y D K)
    (T : LocalShtukaSpace Y D L) (h : K.K ≤ L.K) :
    ∃! f : S.sht ⟶ T.sht, ∀ (Z) (z : LocalShtukaChart Y D Z),
      f.hom.app (op Z) (S.point z) = T.point z := by
  let image (Z : LegTest p) (s : S.sht.obj.obj (op Z)) :=
    (existsUnique_coarserSection S T h s).exists.choose
  have image_spec (Z : LegTest p) (s : S.sht.obj.obj (op Z)) :=
    (existsUnique_coarserSection S T h s).exists.choose_spec
  let η : S.sht.obj ⟶ T.sht.obj :=
    { app := fun Z => ↾(image Z.unop)
      naturality := by
        intro Z X f
        apply ConcreteCategory.hom_ext
        intro s
        simp only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply]
        apply (existsUnique_coarserSection S T h (S.sht.obj.map f s)).unique (image_spec _ _)
        intro W g x hx
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp_unop f g.op]
        apply image_spec _ _ (g ≫ f.unop) x
        simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp,
          ConcreteCategory.comp_apply] using hx }
  refine ⟨⟨η⟩, ?_, ?_⟩
  · intro Z z
    have hs : S.point z = S.sht.obj.map (𝟙 Z).op (S.point z) := by
      rw [op_id, S.sht.obj.map_id, id_apply]
    have ht := image_spec Z (S.point z) (𝟙 Z) z hs
    rw [op_id, T.sht.obj.map_id, id_apply] at ht
    exact ht
  · intro m hm
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext Z
    apply ConcreteCategory.hom_ext
    intro s
    apply (existsUnique_coarserSection S T h s).unique ?_ (image_spec _ _)
    intro X f x hx
    rw [← NatTrans.naturality_apply, ← hx, hm]

/-- Paper: Complete IV.2.8.2, p. 435. The chosen embedding into C and the
test representing Spd C, with its identifications of period rings. -/
structure PeriodPoint (P : DeRhamPeriods p) where
  test : LegTest p
  geometric : test.Geometric
  integers : 𝓞_ℂ_[p] ≃+* test.O
  plus : P.B ≃+* test.R
  field : P.K ≃+* test.K
  witt (x : P.A) :
    letI : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
    plus (P.inc x) = test.inc (WittVector.map (PreTilt.map p integers.toRingHom) (P.witt x))
  square : field.toRingHom.comp (algebraMap P.B P.K) = (algebraMap test.R test.K).comp plus.toRingHom
  zp : field.toRingHom.comp P.zp = (algebraMap test.R test.K).comp test.zp
  embedding : FractionRing (WittVector p (AlgebraicClosure (ZMod p))) →+* ℂ_[p]
  residue : P.res.toRingHom.comp (plus.symm.toRingHom.comp test.unram) = embedding

/-- Paper: Complete IV.2.8.1, p. 435. For a pair from IV.2.7.2.1 a framing
is a meromorphic β whose restriction off the leg, together with its
identification of Ξ with the target lattice, glues to ρ : E′ ≃ E_b. -/
structure FramedFarguesPair {P : DeRhamPeriods p} (C : PeriodPoint P)
    (Y : LegCurve p) (D : ShtukaDatum p n) {T : Type} [AddCommGroup T] [Module ℤ_[p] T]
    (B : FarguesPair P T) where
  basis : Module.Basis (Fin n) ℤ_[p] T
  chart : LocalShtukaChart Y D C.test
  coords : PullbackModule P.zp T ≃ₗ[P.K] (Fin n → P.K)
  standard (i) : coords (PullbackModule.tmul P.zp 1 (basis i)) = Pi.single i 1
  rho (x : PullbackModule P.zp T) : x ∈ B.Ξ ↔ ∀ i,
    ((GeneralLinearGroup.toLin (map (Y.expand C.test) chart.β)).toLinearEquiv
      (fun j => C.field (coords x j))) i ∈ Set.range (algebraMap C.test.R C.test.K)

/-- Paper: Complete IV.2.8.1, p. 435. The ring of germs at the end away
from characteristic p. Every section is defined on some Y_[s,∞), and
equality means agreement on increasing s. The integral coefficients
embed in this nonzero germ ring. Positive integers are cofinal.
Deviation: analytic sections and their restriction maps are inputs. -/
structure FrobeniusEnd {A : Type} [CommRing A] (σ : A ≃+* A) (ξ : A) where
  B : ℕ → Type
  [rings (s) : CommRing (B s)]
  res {s t : ℕ} : s ≤ t → B s →+* B t
  id_res (s) : res (le_refl s) = RingHom.id _
  comp_res {s t u} (h : s ≤ t) (k : t ≤ u) : res (h.trans k) = (res k).comp (res h)
  G : Type
  [ring : CommRing G]
  [nontrivial : Nontrivial G]
  germ (s) : B s →+* G
  definedAt (x : G) : ∃ s, x ∈ Set.range (germ s)
  agree {s t} (x : B s) (y : B t) : germ s x = germ t y ↔
    ∃ (u : ℕ) (h : s ≤ u) (k : t ≤ u), res h x = res k y
  φ : G ≃+* G
  ι : Localization.Away ξ →+* G
  faithful : Function.Injective (ι.comp (algebraMap A (Localization.Away ξ)))
  coeff : FractionRing (WittVector p (AlgebraicClosure (ZMod p))) →+* G
  frob (x : A) : φ (ι (algebraMap A _ x)) = ι (algebraMap A _ (σ x))
  frob_coeff (x : WittVector p (AlgebraicClosure (ZMod p))) :
    φ (coeff (algebraMap _ _ x)) = coeff (algebraMap _ _ (WittVector.frobenius x))

attribute [instance] FrobeniusEnd.ring FrobeniusEnd.nontrivial

section EndFrame

variable {A : Type} [CommRing A] {σ : A ≃+* A} {ξ : A}
local notation "ι" => algebraMap A (Localization.Away ξ)

/-- Paper: Complete IV.2.8.1, p. 435. Identification with bφ_p at the
far end, expressed on generators of a finite projective Frobenius module. -/
structure EndFrame (E : FrobeniusEnd (p := p) σ ξ) (D : ShtukaDatum p n)
    {N : Type} [AddCommGroup N] [Module A N]
    (F : PullbackModule ((ι).comp σ.toRingHom) N ≃ₗ[Localization.Away ξ] PullbackModule ι N) where
  frame : PullbackModule E.ι (PullbackModule ι N) ≃ₗ[E.G] (Fin n → E.G)
  equivariant (x : N) :
    frame (PullbackModule.tmul E.ι 1 (F (PullbackModule.tmul ((ι).comp σ.toRingHom) 1 x))) =
      (GeneralLinearGroup.toLin (map E.coeff D.b)).toLinearEquiv
        (fun i => E.φ (frame (PullbackModule.tmul E.ι 1 (PullbackModule.tmul ι 1 x)) i))

end EndFrame

/-- Paper: Complete Remark IV.2.8.1.1 (sht:sign), p. 435. Relative to
the enlarged lattice generated by δ⁻¹e, the source generator has exponent
+1. The covariant linearization δ⁻¹ has a simple pole. Over a DVR these
are distinct and the cokernel of multiplication by δ is the residue field. -/
theorem modification_pole_sign {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field L] [Algebra O L] [IsFractionRing O L] {t : O} (ht : Irreducible t)
    (δ : Lˣ) (hδ : (δ : L) = algebraMap O L t) :
    Ideal.span {t} = IsLocalRing.maximalIdeal O ∧
    (↑(δ ^ (1 : ℤ)) : L) * (↑(δ ^ (-1 : ℤ)) : L) = 1 ∧
    (↑(δ ^ (-1 : ℤ)) : L) ∉ Set.range (algebraMap O L) := by
  have h : (↑(δ ^ (1 : ℤ)) : L) * (↑(δ ^ (-1 : ℤ)) : L) = 1 := by
    rw [zpow_one, zpow_neg_one, Units.mul_inv]
  refine ⟨ht.maximalIdeal_eq.symm, h, ?_⟩
  rintro ⟨x, hx⟩
  rw [zpow_one, hδ, ← hx, ← map_mul, ← map_one (algebraMap O L)] at h
  exact ht.not_isUnit ⟨⟨t, x, IsFractionRing.injective O L h, by rw [mul_comm]; exact IsFractionRing.injective O L h⟩, rfl⟩

/-- Paper: Complete IV.2.8.2, p. 436. Presentation over Spd C by objects
and pullback isomorphisms. For maps to a v-sheaf only the existence of a
given comparison matters. We use the v-stack generated by these charts. -/
structure LegCharts (C : LegTest p) where
  obj : LegTest p → Type 1
  base {X} : obj X → (X ⟶ C)
  relates {X Z} : LegMap X Z → obj X → obj Z → Prop
  over {X Z} {f : LegMap X Z} {x : obj X} {z : obj Z} :
    relates f x z → base x = f.arrow ≫ base z

/-- Paper: Complete IV.2.8.2.3, p. 436. A map out of the v-stack to
S × Spd C. The C coordinate is the structure morphism of the chart.
Sections of S respect every pullback comparison, hence glue by v-descent. -/
structure LegMapOver {C : LegTest p} (T : LegCharts C)
    {J : GrothendieckTopology (LegTest p)} (S : Sheaf J (Type 1)) where
  app {X} : T.obj X → S.obj.obj (op X)
  natural {X Z : LegTest p} (f : LegMap X Z) (x : T.obj X) (z : T.obj Z) :
    T.relates f x z → S.obj.map f.arrow.op (app z) = app x

/-- Paper: Complete IV.2.8.2.1, p. 436. Local surjectivity over the
specified map to Spd C, using the covering sieves of the v-topology. -/
@[expose] def LegMapOver.LocallySurjective {C : LegTest p} {T : LegCharts C}
    {J : GrothendieckTopology (LegTest p)} {S : Sheaf J (Type 1)}
    (sp : LegMapOver T S) : Prop :=
  ∀ (Z) (c : Z ⟶ C) (z : S.obj.obj (op Z)), ∃ V : Sieve Z, V ∈ J Z ∧
    ∀ ⦃X⦄ (f : X ⟶ Z), V f → ∃ x : T.obj X, T.base x = f ≫ c ∧ sp.app x = S.obj.map f.op z

section Cyclic

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {P : DeRhamPeriods p} {U : DivisionTower G v w p} {J : PeriodEvaluation P U}
variable {r : ℕ} {X : Shtuka.{0,0,0,0} G (𝓞 F) r} {a : AdicExtensionAt X v w U.hw}
variable {B : FrobeniusSpecialization J a} {L : CyclicFactors J}

/-- Paper: Complete IV.2.8.1, p. 435. The common meromorphic germ at C
for the cyclic module and the curve. Its restrictions agree on constants
and on the Witt vectors of the given untilt and commute with Frobenius. -/
structure CyclicEnd (C : PeriodPoint P) (Y : LegCurve p) where
  tail : FrobeniusEnd (p := p) P.φp P.ξ
  sections : Localization.Away P.ξ →+* Y.M C.test
  witt (x : P.A) :
    letI : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
    sections (algebraMap _ _ x) = Y.mer C.test (algebraMap _ _
      (WittVector.map (PreTilt.map p C.integers.toRingHom) (P.witt x)))
  H₀ : Type
  [ring : CommRing H₀]
  φ : H₀ ≃+* H₀
  far : tail.G →+* H₀
  mer : Y.M C.test →+* H₀
  injective : Function.Injective mer
  agree : mer.comp (Y.coeff C.test) = far.comp tail.coeff
  restrict : mer.comp sections = far.comp tail.ι
  far_frob : φ.toRingHom.comp far = far.comp tail.φ.toRingHom
  mer_frob : φ.toRingHom.comp mer = mer.comp (Y.φ C.test).toRingHom

attribute [instance] CyclicEnd.ring

/-- Paper: Complete IV.2.8.1, p. 435. The extra framing for the cyclic sum
of IV.2.7.3.1, on the side away from the characteristic-p end. -/
structure CyclicFraming (C : PeriodPoint P) (Y : LegCurve p)
    (D : ShtukaDatum p (r * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ)))
    (M : CyclicBKF L B) extends CyclicEnd C Y where
  frame : letI := M.action
          EndFrame tail D M.ordinary.linear

end Cyclic

end Masullo.PartIV.Shtukas
