module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic_Cech
public import Masullo.PartIII.Chapter4.LubinTateSite
public import Masullo.PartI.Chapter3.Relative.ProperCohomology
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic_Lifts_Imports

/-! Complete III.4.2.3.1, p. 317. Polynomial lifts on a category of thickenings.
The maps in the two arguments commute before sheafification. -/

noncomputable section

namespace Masullo.ADIII.ChartCech
open CategoryTheory Limits Opposite AlgebraicGeometry NumberField Masullo.ADII.Scholze

variable {H : Type} [Field H] [NumberField H]

/-- Each tuple presents the same algebra as the original generators. -/
public theorem lifts_generate {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {U : Finset R} (hU : Algebra.adjoin (𝓞 H) (U : Set R) = ⊤) (n : ℕ) :
    Function.Surjective (MvPolynomial.aeval (R := 𝓞 H) fun p : Fin (n + 1) × U ↦ p.2.val) := by
  let u := fun p : Fin (n + 1) × U ↦ p.2.val
  intro x
  have hx : x ∈ Algebra.adjoin (𝓞 H) (U : Set R) := hU.symm ▸ Algebra.mem_top
  change x ∈ (MvPolynomial.aeval (R := 𝓞 H) u).range
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact ⟨MvPolynomial.X (0, ⟨y, hy⟩), MvPolynomial.aeval_X u _⟩
  | algebraMap b => exact ⟨MvPolynomial.C b, MvPolynomial.aeval_C u _⟩
  | add _ _ _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul _ _ _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The lifted ring of integers is flat over the integers. -/
public theorem flat_lifted_integers (H : Type) [Field H] [NumberField H] :
    Module.Flat ℤ (ULift.{1} (𝓞 H)) := by
  have h : Module.IsTorsionFree ℤ (ULift.{1} (𝓞 H)) := by
    constructor
    intro r hr x y hxy
    change r • x = r • y at hxy
    rw [zsmul_eq_mul, zsmul_eq_mul] at hxy
    refine mul_left_cancel₀ ?_ hxy
    intro eq
    have h := congrArg (ULift.ringEquiv (R := 𝓞 H)) eq
    rw [map_intCast, map_zero] at h
    exact hr.ne_zero (Int.cast_eq_zero.mp h)
  infer_instance

/-- Paper: Complete III.4.2.3.1, p. 317. Constant coefficients identify the quotient
polynomial algebra and its presentation ideal with the polynomial presentation over
the ring of integers. In particular the power series presentation is surjective. -/
public theorem reducePresentation {R ι : Type} [CommRing R] [Algebra (𝓞 H) R]
    (u : ι → R) (hu : Function.Surjective (MvPolynomial.aeval (R := 𝓞 H) u)) :
    Function.Surjective (presentationMap H u) ∧
      ∃ π : specialFibrePoly H ι ≃ₐ[𝓞 H] MvPolynomial ι (𝓞 H),
        π.toRingHom.comp (toSpecialFibrePoly H ι) = MvPolynomial.map PowerSeries.constantCoeff ∧
        (specialFibreIdeal (RingHom.ker (presentationMap H u))).map π.toRingHom =
          RingHom.ker (MvPolynomial.aeval (R := 𝓞 H) u).toRingHom := by
  let q := toSpecialFibrePoly H ι
  let e := MvPolynomial.map (σ := ι) (PowerSeries.constantCoeff (R := 𝓞 H))
  let f := MvPolynomial.aeval (R := 𝓞 H) u
  have he (x) : f (e x) = presentationMap H u x := MvPolynomial.eval₂Hom_map_hom _ _ _ _
  have hs : Function.Surjective e := MvPolynomial.map_surjective _ PowerSeries.constantCoeff_surj
  refine ⟨fun x ↦ ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hu x
    obtain ⟨y, rfl⟩ := hs z
    exact ⟨y, (he y).symm⟩
  let v : MvPolynomial ι (PowerSeries (𝓞 H)) →ₐ[𝓞 H] MvPolynomial ι (𝓞 H) :=
    { e with
      commutes' := fun b ↦ by
        change MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.C (PowerSeries.C b)) = _
        rw [MvPolynomial.map_C, PowerSeries.constantCoeff_C]
        rfl }
  let I : Ideal (MvPolynomial ι (PowerSeries (𝓞 H))) := Ideal.span {MvPolynomial.C PowerSeries.X}
  have hk (x) : x ∈ I ↔ e x = 0 := (Ideal.mem_span_singleton.trans
    (MvPolynomial.C_dvd_iff_map_hom_eq_zero PowerSeries.constantCoeff PowerSeries.X
      (fun _ ↦ PowerSeries.X_dvd_iff.symm) x))
  let g : specialFibrePoly H ι →ₐ[𝓞 H] MvPolynomial ι (𝓞 H) :=
    Ideal.Quotient.liftₐ I v (fun x ↦ (hk x).mp)
  have hi : Function.Injective g := by
    intro x y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
    change e x = e y → _
    intro h
    exact Ideal.Quotient.eq.mpr ((hk _).mpr ((map_sub e x y).trans (sub_eq_zero.mpr h)))
  let π := AlgEquiv.ofBijective g ⟨hi, fun x ↦ ⟨q (hs x).choose, (hs x).choose_spec⟩⟩
  have hp : π.toRingHom.comp q = e := RingHom.ext fun _ ↦ rfl
  refine ⟨π, hp, ?_⟩
  change ((RingHom.ker (presentationMap H u)).map q).map π.toRingHom = _
  rw [Ideal.map_map, hp]
  ext x
  rw [Ideal.mem_map_iff_of_surjective e hs]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (he y).trans (RingHom.mem_ker.mp hy)
  · intro hx
    obtain ⟨y, rfl⟩ := hs x
    exact ⟨y, (he y).symm.trans hx, rfl⟩

variable (Y : (smoothBSchemes H).FullSubcategory)

/-- The coordinate algebras of the affine étale charts. -/
@[expose] public def chartAlgebras : Y.obj.left.AffineEtaleᵒᵖ ⥤ CommAlgCat.{0} (𝓞 H) :=
  @relChartRings (𝓞 H) _ Y.obj.left Y.obj.hom Y.property ⋙ (smoothBAlgebras H).ι

/-- The charts admit finite generating sets by smoothness. -/
public theorem chartFinite (U : Y.obj.left.AffineEtaleᵒᵖ) :
    Algebra.FiniteType (𝓞 H) ((chartAlgebras Y).obj U) := by
  have : Algebra.Smooth (𝓞 H) ((chartAlgebras Y).obj U) :=
    @relSmooth_chart (𝓞 H) _ Y.obj.left Y.obj.hom Y.property U.unop
  infer_instance

local notation "D" => ChartCech.Presentation (chartAlgebras Y)
variable {C : Type 1} [Category.{0} C] (p : C ⥤ Y.obj.left.Etale) (Q : C ⥤ Scheme.{0})
  (i : p ⋙ Scheme.Etale.forget _ ⋙ Over.forget _ ⟶ Q)
local notation "SpecU" => Scheme.AffineEtale.Spec Y.obj.left

/-- Paper: Complete III.4.2.3.1, p. 317. A map to the chart on the closed subscheme,
together with one lift on the thickening of each chosen polynomial variable. -/
public structure LiftPoint (W : D) (T : C) : Type 1 where
  u : p.obj T ⟶ (SpecU).obj W.chart.unop
  z : W.vars → Γ(Q.obj T, ⊤)
  red : ∀ x, (i.app T).appTop.hom (z x) =
    u.left.appTop.hom ((Scheme.ΓSpecIso W.chart.unop.left.unop).inv.hom x.val)

private theorem point_ext {W : D} {T : C} {s t : LiftPoint Y p Q i W T}
    (hu : s.u = t.u) (hz : ∀ x, s.z x = t.z x) : s = t := by
  cases s
  cases t
  congr
  exact funext hz

/-- Restrict a lift to another thickening. -/
@[expose] public def pullPoint {W : D} {T T' : C} (f : T' ⟶ T)
    (s : LiftPoint Y p Q i W T) : LiftPoint Y p Q i W T' where
  u := p.map f ≫ s.u
  z x := (Q.map f).appTop.hom (s.z x)
  red x := by
    have e : (i.app T' ≫ Q.map f).appTop = ((p.map f).left ≫ i.app T).appTop :=
      congrArg Scheme.Hom.appTop (i.naturality f).symm
    have h := (Scheme.Hom.comp_appTop (i.app T') (Q.map f)).symm.trans
      (e.trans (Scheme.Hom.comp_appTop (p.map f).left (i.app T)))
    refine (ConcreteCategory.congr_hom h (s.z x)).trans ?_
    refine (congrArg (p.map f).left.appTop.hom (s.red x)).trans ?_
    exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop (p.map f).left s.u.left).symm _

/-- The presheaf of lifts of a fixed generating set. -/
@[expose] public def liftPresheaf (W : D) : (C)ᵒᵖ ⥤ Type 1 where
  obj T := LiftPoint Y p Q i W T.unop
  map f := ↾(pullPoint Y p Q i f.unop)
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro s
    refine point_ext Y p Q i ?_ fun x ↦ ?_
    · exact (congrArg (· ≫ s.u) (p.map_id _)).trans (Category.id_comp _)
    · have e := (congrArg Scheme.Hom.appTop (Q.map_id T.unop)).trans Scheme.Hom.id_appTop
      exact ConcreteCategory.congr_hom e (s.z x)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    refine point_ext Y p Q i ?_ fun x ↦ ?_
    · exact (congrArg (· ≫ s.u) (p.map_comp g.unop f.unop)).trans (Category.assoc _ _ _)
    · have e := (congrArg Scheme.Hom.appTop (Q.map_comp g.unop f.unop)).trans
        (Scheme.Hom.comp_appTop _ _)
      exact ConcreteCategory.congr_hom e (s.z x)

/-- Substitute generators along a map of presentations. -/
@[expose] public def mapPoint {W Z : D} (f : W ⟶ Z) {T : C} (s : LiftPoint Y p Q i Z T) :
    LiftPoint Y p Q i W T where
  u := s.u ≫ (SpecU).map f.val.unop
  z x := s.z ⟨_, f.property x.val x.property⟩
  red x := by
    rw [s.red]
    let a := f.val.unop
    have e : a.left.unop ≫ ((Scheme.ΓSpecIso _).inv ≫ s.u.left.appTop) =
        (Scheme.ΓSpecIso _).inv ≫ (s.u.left ≫ Scheme.Spec.map a.left).appTop := by
      exact (Scheme.ΓSpecIso_inv_naturality_assoc a.left.unop s.u.left.appTop).trans
        (congrArg ((Scheme.ΓSpecIso _).inv ≫ ·)
          (Scheme.Hom.comp_appTop s.u.left (Scheme.Spec.map a.left)).symm)
    exact ConcreteCategory.congr_hom e x.val

/-- The charts pulled back along the projection from thickenings. -/
@[expose] public def liftBases : (D)ᵒᵖ ⥤ (C)ᵒᵖ ⥤ Type 1 :=
  (ChartCech.chart (chartAlgebras Y)).leftOp ⋙ SpecU ⋙ baseFunctor p

/-- Forget the lifts of the generators. -/
@[expose] public def forgetPoint (W : (D)ᵒᵖ) : liftPresheaf Y p Q i W.unop ⟶ (liftBases Y p).obj W where
  app _ := ↾fun s ↦ ULift.up s.u
  naturality _ _ _ := rfl

/-- The induced map of presheaves under substitution. -/
@[expose] public def pointMap {W Z : (D)ᵒᵖ} (f : W ⟶ Z) :
    liftPresheaf Y p Q i W.unop ⟶ liftPresheaf Y p Q i Z.unop where
  app _ := ↾(mapPoint Y p Q i f.unop)
  naturality _ _ h := by
    apply ConcreteCategory.hom_ext
    intro s
    exact point_ext Y p Q i (Category.assoc _ _ _) (fun _ ↦ rfl)

/-- Paper: Complete III.4.2.3.1, p. 317. The diagram of polynomial lift maps. -/
@[expose] public def liftCover : (D)ᵒᵖ ⥤ Arrow ((C)ᵒᵖ ⥤ Type 1) where
  obj W := Arrow.mk (forgetPoint Y p Q i W)
  map f := Arrow.homMk (pointMap Y p Q i f) ((liftBases Y p).map f) (by rfl)
  map_id W := by
    refine Arrow.hom_ext _ _ ?_ ((liftBases Y p).map_id W)
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro s
    refine point_ext Y p Q i ?_ (fun _ ↦ rfl)
    exact (congrArg (s.u ≫ ·) ((SpecU).map_id _)).trans (Category.comp_id _)
  map_comp f g := by
    refine Arrow.hom_ext _ _ ?_ ((liftBases Y p).map_comp f g)
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro s
    refine point_ext Y p Q i ?_ (fun _ ↦ rfl)
    exact (congrArg (s.u ≫ ·) ((SpecU).map_comp f.unop.val.unop g.unop.val.unop)).trans
      (Category.assoc _ _ _).symm

end Masullo.ADIII.ChartCech
