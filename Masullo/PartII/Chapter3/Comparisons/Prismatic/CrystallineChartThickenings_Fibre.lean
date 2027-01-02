module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_Rings

/-!
# The affine opens of the special fibre given by diagonal charts

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `special` be the fibre of `f : X → Spec (A/I)` over `S/p`. A diagonal chart `C` with functions
`R` gives an open immersion `Spec (R/p) → special`. Its image is the inverse image of the open of
`C`. It is compatible with the refinement of charts.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "κ" => RingHom.comp (Ideal.Quotient.mk (pI S)) ρ
local notation "Xk" => pullback f (Spec.map (CommRingCat.ofHom κ))

section Scalars

/-- The functions on the chart modulo `p`. -/
local notation:max "Rk" C:arg => Finite.sections C ⧸ pI (Finite.sections C)

/-- Reduction of `A/I → S/p` is surjective. -/
theorem residueBase_surjective (N : Normalization G) : Function.Surjective κ := by
  intro z
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨b, hb⟩ := base_lift p N 0 s
  rw [zero_add, pow_one] at hb
  exact ⟨b, (Ideal.Quotient.eq.mpr hb).symm⟩

/-- The structure of `R/p` over `S/p`. -/
@[expose] def fibreScalars (C : DiagonalChart f) : (S ⧸ pI S) →+* Rk C :=
  Ideal.Quotient.lift (pI S) (Finite.fibre p N C).residue (by
    intro s hs
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hs
    rw [map_mul, map_natCast, ← map_natCast (Ideal.Quotient.mk (pI (Finite.sections C))),
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul])

/-- It is reduction of the coefficients of `f`. -/
theorem fibreScalars_scalar (C : DiagonalChart f) (b : A₀) :
    fibreScalars p N C (κ b) = Ideal.Quotient.mk (pI (Finite.sections C)) (openScalars f C.U b) := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact (Finite.fibre p N C).residue_coeff b

/-- Restriction of functions to a smaller chart, modulo `p`. -/
@[expose] def fibreRestriction {C C' : DiagonalChart f} (g : C ⟶ C') : Rk C →+* Rk C' :=
  Ideal.quotientMap (pI (Finite.sections C')) (restriction g).toRingHom (I := pI (Finite.sections C)) (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_natCast])

theorem fibreRestriction_mk {C C' : DiagonalChart f} (g : C ⟶ C') (x : Finite.sections C) :
    fibreRestriction p g (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (restriction g x) := rfl

theorem fibreRestriction_scalars {C C' : DiagonalChart f} (g : C ⟶ C') :
    (fibreRestriction p g).comp (fibreScalars p N C) = fibreScalars p N C' := by
  refine RingHom.ext fun z => ?_
  obtain ⟨b, rfl⟩ := residueBase_surjective p N z
  refine (congrArg (fibreRestriction p g) (fibreScalars_scalar p N C b)).trans ?_
  refine Eq.trans ?_ (fibreScalars_scalar p N C' b).symm
  exact congrArg (Ideal.Quotient.mk _) ((restriction g).commutes b)

end Scalars

section Geometry

/-- The open immersion of a chart, from the spectrum of its functions. -/
@[expose] def chartInclusion (C : DiagonalChart f) :
    Spec (CommRingCat.of (Finite.sections C)) ⟶ X := C.affine.fromSpec

theorem chartInclusion_isOpenImmersion (C : DiagonalChart f) :
    IsOpenImmersion (chartInclusion C) := C.affine.isOpenImmersion_fromSpec

theorem chartInclusion_range (C : DiagonalChart f) :
    Set.range (chartInclusion C) = (C.U : Set X) := C.affine.range_fromSpec

theorem chartInclusion_comp (C : DiagonalChart f) :
    chartInclusion C ≫ f = Spec.map (CommRingCat.ofHom (openScalars f C.U)) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) C.affine le_top
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  exact h.symm

theorem chartInclusion_natural {C C' : DiagonalChart f} (g : C ⟶ C') :
    Spec.map (CommRingCat.ofHom (restriction g).toRingHom) ≫ chartInclusion C =
      chartInclusion C' :=
  C.affine.map_fromSpec C'.affine (homOfLE (show C.Refines C' from leOfHom g).subset).op

variable (C : DiagonalChart f)

local notation "R" => Finite.sections C
local notation "qR" => Ideal.Quotient.mk (pI R)

/-- The point of the special fibre given by the functions on the chart modulo `p`. -/
@[expose] def chartPoint : Spec (CommRingCat.of (R ⧸ pI R)) ⟶ Xk :=
  pullback.lift (Spec.map (CommRingCat.ofHom qR) ≫ chartInclusion C)
    (Spec.map (CommRingCat.ofHom (fibreScalars p N C))) (by
      rw [Category.assoc, chartInclusion_comp]
      refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b =>
        (fibreScalars_scalar p N C b).symm)))

theorem chartPoint_fst : chartPoint p N C ≫ pullback.fst f (Spec.map (CommRingCat.ofHom κ)) =
    Spec.map (CommRingCat.ofHom qR) ≫ chartInclusion C := pullback.lift_fst _ _ _

theorem chartPoint_snd : chartPoint p N C ≫ pullback.snd f (Spec.map (CommRingCat.ofHom κ)) =
    Spec.map (CommRingCat.ofHom (fibreScalars p N C)) := pullback.lift_snd _ _ _

private theorem ring_square : IsPushout (CommRingCat.ofHom κ)
    (CommRingCat.ofHom (openScalars f C.U : A₀ →+* R)) (CommRingCat.ofHom (fibreScalars p N C))
    (CommRingCat.ofHom qR) := by
  have w : CommRingCat.ofHom κ ≫ CommRingCat.ofHom (fibreScalars p N C) =
      CommRingCat.ofHom (openScalars f C.U : A₀ →+* R) ≫ CommRingCat.ofHom qR :=
    CommRingCat.hom_ext (RingHom.ext (fibreScalars_scalar p N C))
  have hk : ∀ t : PushoutCocone (CommRingCat.ofHom κ)
      (CommRingCat.ofHom (openScalars f C.U : A₀ →+* R)), ∀ x ∈ pI R, t.inr.hom x = 0 := by
    intro t x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    have h : (p.val : S ⧸ pI S) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (pI S))]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have h' : (p.val : t.pt) = 0 := by
      rw [← map_natCast t.inl.hom, h, map_zero]
    exact (map_mul t.inr.hom _ _).trans
      ((congrArg (· * t.inr.hom y) ((map_natCast t.inr.hom p.val).trans h')).trans (zero_mul _))
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w (fun t => CommRingCat.ofHom
    (Ideal.Quotient.lift (pI R) t.inr.hom (hk t))) (fun t => ?_) (fun t => ?_)
    (fun t m _ hm => ?_)⟩⟩
  · refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    obtain ⟨b, rfl⟩ := residueBase_surjective p N z
    refine (congrArg (Ideal.Quotient.lift (pI R) t.inr.hom (hk t)) (fibreScalars_scalar p N C b)).trans ?_
    exact (ConcreteCategory.congr_hom t.condition b).symm
  · exact CommRingCat.hom_ext (RingHom.ext fun z => rfl)
  · refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ConcreteCategory.congr_hom hm y

/-- The chart of the special fibre is the inverse image of the chart of `X`. -/
theorem chartPoint_isPullback : IsPullback (chartPoint p N C) (Spec.map (CommRingCat.ofHom qR))
    (pullback.fst f (Spec.map (CommRingCat.ofHom κ))) (chartInclusion C) := by
  have h : IsPullback (Spec.map (CommRingCat.ofHom (fibreScalars p N C)))
      (Spec.map (CommRingCat.ofHom qR)) (Spec.map (CommRingCat.ofHom κ))
      (chartInclusion C ≫ f) := by
    rw [chartInclusion_comp]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (ring_square p N C)
  have h' : IsPullback (chartPoint p N C ≫ pullback.snd f (Spec.map (CommRingCat.ofHom κ)))
      (Spec.map (CommRingCat.ofHom qR)) (Spec.map (CommRingCat.ofHom κ))
      (chartInclusion C ≫ f) := by rwa [chartPoint_snd]
  exact IsPullback.of_right h' (chartPoint_fst p N C)
    (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom κ))).flip

/-- The chart gives an open immersion to the special fibre. -/
theorem chartPoint_isOpenImmersion : IsOpenImmersion (chartPoint p N C) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (chartPoint_isPullback p N C).flip
    (chartInclusion_isOpenImmersion C)

/-- Its image is the inverse image of the open of the chart. -/
theorem chartPoint_range : Set.range (chartPoint p N C) =
    pullback.fst f (Spec.map (CommRingCat.ofHom κ)) ⁻¹' (C.U : Set X) := by
  rw [← chartInclusion_range]
  have h := Scheme.image_preimage_eq_of_isPullback (chartPoint_isPullback p N C).flip Set.univ
  rwa [Set.preimage_univ, Set.image_univ, Set.image_univ] at h

variable {C} in
/-- The points for two charts agree under restriction of functions. -/
theorem chartPoint_natural {C' : DiagonalChart f} (g : C ⟶ C') :
    Spec.map (CommRingCat.ofHom (fibreRestriction p g)) ≫ chartPoint p N C = chartPoint p N C' := by
  apply pullback.hom_ext
  · rw [Category.assoc, chartPoint_fst, chartPoint_fst, ← chartInclusion_natural g,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ chartInclusion C) ?_
    refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
    rfl
  · rw [Category.assoc, chartPoint_snd, chartPoint_snd]
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
    exact fibreRestriction_scalars p N g

end Geometry

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
