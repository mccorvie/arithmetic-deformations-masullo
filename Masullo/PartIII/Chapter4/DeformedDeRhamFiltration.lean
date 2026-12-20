module

public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.FormalSite
public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.FiniteQuotients
import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration_Imports

/-! Complete §III.4.2.4.3, pp. 323–324. The h-power filtration and its graded pieces on the formal fibre. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct

section HFiltration

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

attribute [local instance] HasDerivedCategory.standard

section HBarGradedPiece

/-- The `V`-submodule `(h^k)` of `D = V⟦h⟧`. -/
@[expose] def hPowSubmod (w : HeightOneSpectrum (𝓞 H)) (k : ℕ) :
    Submodule (w.adicCompletionIntegers H) (PowerSeries (w.adicCompletionIntegers H)) :=
  (Ideal.span {(PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) ^ k}).restrictScalars
    (w.adicCompletionIntegers H)

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.10), p. 324. The free rank-one `V`-module
`V h̄^m = (h^m) / (h^{m+1})` inside the graded ring of `D = V⟦h⟧`. Structured type with
`inferInstanceAs`. -/
def hPowerGradedPiece (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) : Type :=
  hPowSubmod w m ⧸ (hPowSubmod w (m + 1)).comap (hPowSubmod w m).subtype

instance instAddCommGroupHPowerGradedPiece (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    AddCommGroup (hPowerGradedPiece w m) :=
  inferInstanceAs (AddCommGroup
    (hPowSubmod w m ⧸ (hPowSubmod w (m + 1)).comap (hPowSubmod w m).subtype))

instance instModuleVHPowerGradedPiece (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    Module (w.adicCompletionIntegers H) (hPowerGradedPiece w m) :=
  inferInstanceAs (Module (w.adicCompletionIntegers H)
    (hPowSubmod w m ⧸ (hPowSubmod w (m + 1)).comap (hPowSubmod w m).subtype))

/-- Paper: Complete III.4.2.4.3, p. 324. The canonical basis class `h̄^m ∈ (h^m)/(h^{m+1})`. -/
def hBarPow (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) : hPowerGradedPiece w m :=
  Submodule.Quotient.mk (p := (hPowSubmod w (m + 1)).comap (hPowSubmod w m).subtype)
    ⟨(PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) ^ m, Ideal.subset_span rfl⟩

/-- Non-vanishing of `h̄^m` in `(h^m)/(h^{m+1})`: `h^m ∉ (h^{m+1})` in `D = V⟦h⟧`. -/
theorem hBarPow_ne_zero (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) : hBarPow w m ≠ 0 := by
  intro h0
  dsimp only [hPowerGradedPiece, hBarPow] at h0
  let D := PowerSeries (w.adicCompletionIntegers H)
  have hmem : (PowerSeries.X : D) ^ m ∈ Ideal.span {(PowerSeries.X : D) ^ (m + 1)} :=
    (Submodule.Quotient.mk_eq_zero ((hPowSubmod w (m + 1)).comap (hPowSubmod w m).subtype)).mp h0
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hcoeff := congrArg (PowerSeries.coeff m) hq
  rw [PowerSeries.coeff_X_pow_self] at hcoeff
  have hzero : PowerSeries.coeff m ((PowerSeries.X : D) ^ (m + 1) * q) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hzero] at hcoeff
  exact one_ne_zero hcoeff

/-- Paper: Complete III.4.2.4.3, Proposition III.4.2.4.4, p. 324. The `V`-linear isomorphism
`V h̄^m → V h̄^{m+1}` induced by multiplication by `h` (sending `h̄^m ↦ h̄^{m+1}`). -/
def hBarPowStep (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    hPowerGradedPiece w m →ₗ[w.adicCompletionIntegers H] hPowerGradedPiece w (m + 1) :=
  let mulH : hPowSubmod w m →ₗ[w.adicCompletionIntegers H] hPowSubmod w (m + 1) :=
    { toFun := fun x ↦ ⟨PowerSeries.X * x.val, by
        rcases Ideal.mem_span_singleton.mp x.property with ⟨q, hq⟩
        exact Ideal.mem_span_singleton.mpr ⟨q, by rw [hq, pow_succ', mul_assoc]⟩⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun a x ↦ Subtype.ext (by
        change (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) * (a • x.val) =
          a • ((PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) * x.val)
        rw [Algebra.smul_def, Algebra.smul_def]
        ring) }
  Submodule.mapQ ((hPowSubmod w (m + 1)).comap (hPowSubmod w m).subtype)
    ((hPowSubmod w (m + 2)).comap (hPowSubmod w (m + 1)).subtype) mulH
    (fun x hx ↦ by
      rcases Ideal.mem_span_singleton.mp hx with ⟨q, hq⟩
      have hq' : x.val = (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) ^ (m + 1) * q :=
        hq
      exact Ideal.mem_span_singleton.mpr ⟨q, by
        change (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) * x.val =
          (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) ^ (m + 2) * q
        rw [hq']
        ring⟩)

/-- `hBarPowStep w m` sends `h̄^m` to `h̄^{m+1}`. -/
theorem hBarPowStep_apply (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    hBarPowStep w m (hBarPow w m) = hBarPow w (m + 1) :=
  congrArg (Submodule.Quotient.mk (p := (hPowSubmod w (m + 2)).comap (hPowSubmod w (m + 1)).subtype))
    (Subtype.ext (pow_succ' _ _).symm)

private def tensorHBarPowModFunctor (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)) ⥤
      ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)) :=
  let V := w.adicCompletionIntegers H
  letI : Module (ULift.{1} V) (ULift.{1} (hPowerGradedPiece w m)) :=
    Module.compHom (ULift.{1} (hPowerGradedPiece w m)) (ULift.ringEquiv (R := V)).toRingHom
  { obj := fun N ↦ ModuleCat.of (ULift.{1} V) (N ⊗[ULift.{1} V] ULift.{1} (hPowerGradedPiece w m))
    map := fun f ↦ ModuleCat.ofHom (LinearMap.rTensor (ULift.{1} (hPowerGradedPiece w m)) f.hom)
    map_id := fun _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
    map_comp := fun _ _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl) }

/-- Tensoring a sheaf of `ULift V`-modules on `X_ét` with the rank-one `V`-module `V h̄^m`. -/
def sheafTensorHBarPow {X : Scheme.{0}} (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) :=
  let V := w.adicCompletionIntegers H
  sheafToPresheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)) ⋙
    (Functor.whiskeringRight _ _ _).obj (tensorHBarPowModFunctor w m) ⋙
    presheafToSheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V))

private theorem sheafTensorHBarPow_map_add {X : Scheme.{0}} (w : HeightOneSpectrum (𝓞 H)) (m : ℕ)
    {ℱ 𝒢 : Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))}
    (f g : ℱ ⟶ 𝒢) :
    (sheafTensorHBarPow (X := X) w m).map (f + g) =
      (sheafTensorHBarPow (X := X) w m).map f + (sheafTensorHBarPow (X := X) w m).map g := by
  have : (tensorHBarPowModFunctor w m).Additive := ⟨fun {_ _} a b ↦
    ModuleCat.hom_ext (LinearMap.rTensor_add _ a.hom b.hom)⟩
  dsimp only [sheafTensorHBarPow]
  exact Functor.map_add _ (f := f) (g := g)

instance instSheafTensorHBarPowAdditive {X : Scheme.{0}} (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    (sheafTensorHBarPow (X := X) w m).Additive where
  map_add := sheafTensorHBarPow_map_add w m _ _

/-- Natural transformation `id ⊗ (h̄^m ↦ h̄^{m+1})` between `sheafTensorHBarPow w m` and
`sheafTensorHBarPow w (m + 1)`. -/
def sheafTensorHBarPowStep {X : Scheme.{0}} (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    sheafTensorHBarPow (X := X) w m ⟶ sheafTensorHBarPow (X := X) w (m + 1) :=
  let V := w.adicCompletionIntegers H
  letI : Module (ULift.{1} V) (ULift.{1} (hPowerGradedPiece w m)) :=
    Module.compHom (ULift.{1} (hPowerGradedPiece w m)) (ULift.ringEquiv (R := V)).toRingHom
  letI : Module (ULift.{1} V) (ULift.{1} (hPowerGradedPiece w (m + 1))) :=
    Module.compHom (ULift.{1} (hPowerGradedPiece w (m + 1))) (ULift.ringEquiv (R := V)).toRingHom
  let stepL : ULift.{1} (hPowerGradedPiece w m) →ₗ[ULift.{1} V]
      ULift.{1} (hPowerGradedPiece w (m + 1)) :=
    { toFun := fun x ↦ ULift.up (hBarPowStep w m x.down)
      map_add' := fun x y ↦ congrArg ULift.up (map_add _ x.down y.down)
      map_smul' := fun a x ↦ congrArg ULift.up (map_smul _ a.down x.down) }
  let η : tensorHBarPowModFunctor w m ⟶ tensorHBarPowModFunctor w (m + 1) :=
    { app := fun N ↦ ModuleCat.ofHom (LinearMap.lTensor N stepL)
      naturality := fun _ _ _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl) }
  Functor.whiskerLeft (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)))
    (Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map η)
      (presheafToSheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V))))

end HBarGradedPiece

section CompletionFunctoriality

variable {Λ : Type*} [CommRing Λ]
variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [Linear Λ 𝒜] [HasProductsOfShape ℕ 𝒜]

private theorem coneMap_smul {K L K' L' : CochainComplex 𝒜 ℤ}
    {f : K ⟶ L} {f' : K' ⟶ L'} {a : K ⟶ K'} {b : L ⟶ L'}
    (h : f ≫ b = a ≫ f') (t : Λ) :
    t • CochainComplex.mappingCone.map f f' a b h =
      CochainComplex.mappingCone.map f f' (t • a) (t • b)
        (by rw [Linear.comp_smul, Linear.smul_comp, h]) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.smul_f_apply, CochainComplex.mappingCone.map,
    CochainComplex.mappingCone.desc_f _ _ _ _ n (n + 1) rfl,
    CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
    CochainComplex.HomComplex.Cochain.ofHom_v,
    HomologicalComplex.comp_f, Linear.smul_comp, Linear.comp_smul, smul_add]

/-- Pair completion maps take identity maps to identity maps. -/
private theorem derivedPairCompletionMapF_id (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) :
    derivedPairCompletionMapF t₁ t₂ (𝟙 K) = 𝟙 _ := by
  have he (n : ℕ) : derivedElemStageMap t₁ (𝟙 K) n = 𝟙 _ := by
    rw [(derivedElemStageMap_def t₁ (𝟙 K) n).choose_spec]
    exact CochainComplex.mappingCone.map_id _
  have hp (n : ℕ) : derivedPairStageMap t₁ t₂ (𝟙 K) n = 𝟙 _ := by
    rw [(derivedPairStageMap_def t₁ t₂ (𝟙 K) n).choose_spec]
    simp only [derivedPairStage, he, CochainComplex.mappingCone.map_id]
  have hP : Limits.Pi.map (derivedPairStageMap t₁ t₂ (𝟙 K)) = 𝟙 _ := by
    apply Pi.hom_ext
    intro n
    rw [Pi.map_π, hp, Category.comp_id, Category.id_comp]
  rw [(derivedPairCompletionMapF_def t₁ t₂ (𝟙 K)).choose_spec]
  simp only [hP, CochainComplex.mappingCone.map_id]
  exact (shiftFunctor (CochainComplex 𝒜 ℤ) (-1 : ℤ)).map_id _

/-- Pair completion maps preserve scalar multiplication on each hom group. -/
private theorem derivedPairCompletionMapF_smul (t₁ t₂ r : Λ) {K L : CochainComplex 𝒜 ℤ}
    (f : K ⟶ L) :
    derivedPairCompletionMapF t₁ t₂ (r • f) = r • derivedPairCompletionMapF t₁ t₂ f := by
  have he (n : ℕ) : derivedElemStageMap t₁ (r • f) n = r • derivedElemStageMap t₁ f n := by
    rw [(derivedElemStageMap_def t₁ (r • f) n).choose_spec, (derivedElemStageMap_def t₁ f n).choose_spec]
    exact (coneMap_smul _ r).symm
  have hp (n : ℕ) : derivedPairStageMap t₁ t₂ (r • f) n = r • derivedPairStageMap t₁ t₂ f n := by
    rw [(derivedPairStageMap_def t₁ t₂ (r • f) n).choose_spec, (derivedPairStageMap_def t₁ t₂ f n).choose_spec]
    simp only [he]
    exact (coneMap_smul _ r).symm
  have hP : Limits.Pi.map (derivedPairStageMap t₁ t₂ (r • f)) =
      r • Limits.Pi.map (derivedPairStageMap t₁ t₂ f) := by
    apply Pi.hom_ext
    intro n
    rw [Pi.map_π, Linear.smul_comp, Pi.map_π, hp, Linear.comp_smul]
  rw [(derivedPairCompletionMapF_def t₁ t₂ (r • f)).choose_spec, (derivedPairCompletionMapF_def t₁ t₂ f).choose_spec]
  let F := shiftFunctor (CochainComplex 𝒜 ℤ) (-1 : ℤ)
  refine (congrArg F.map ?_).trans (Functor.Linear.map_smul (F := F) _ _)
  simp only [hP, coneMap_smul]

section PairHomotopy

open HomologicalComplex Pretriangulated

private theorem coneMap_sub {K L K' L' : CochainComplex 𝒜 ℤ}
    {f : K ⟶ L} {f' : K' ⟶ L'} {a a' : K ⟶ K'} {b b' : L ⟶ L'}
    (h : f ≫ b = a ≫ f') (h' : f ≫ b' = a' ≫ f') :
    CochainComplex.mappingCone.map f f' a b h - CochainComplex.mappingCone.map f f' a' b' h' =
      CochainComplex.mappingCone.map f f' (a - a') (b - b')
        (by rw [Preadditive.comp_sub, Preadditive.sub_comp, h, h']) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.sub_f_apply, CochainComplex.mappingCone.map,
    CochainComplex.mappingCone.desc_f _ _ _ _ n (n + 1) rfl,
    CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
    CochainComplex.HomComplex.Cochain.ofHom_v,
    HomologicalComplex.comp_f, Preadditive.sub_comp, Preadditive.comp_sub]
  abel

private theorem derivedPairCompletionMapF_sub (a b : Λ) {K L : CochainComplex 𝒜 ℤ}
    (f g : K ⟶ L) :
    derivedPairCompletionMapF a b (f - g) =
      derivedPairCompletionMapF a b f - derivedPairCompletionMapF a b g := by
  have he (n : ℕ) : derivedElemStageMap a (f - g) n =
      derivedElemStageMap a f n - derivedElemStageMap a g n := by
    rw [(derivedElemStageMap_def a (f - g) n).choose_spec, (derivedElemStageMap_def a f n).choose_spec, (derivedElemStageMap_def a g n).choose_spec]
    exact (coneMap_sub _ _).symm
  have hp (n : ℕ) : derivedPairStageMap a b (f - g) n =
      derivedPairStageMap a b f n - derivedPairStageMap a b g n := by
    rw [(derivedPairStageMap_def a b (f - g) n).choose_spec, (derivedPairStageMap_def a b f n).choose_spec, (derivedPairStageMap_def a b g n).choose_spec]
    simp only [he]
    exact (coneMap_sub _ _).symm
  have hP : Limits.Pi.map (derivedPairStageMap a b (f - g)) =
      Limits.Pi.map (derivedPairStageMap a b f) - Limits.Pi.map (derivedPairStageMap a b g) := by
    apply Pi.hom_ext
    intro n
    rw [Pi.map_π, Preadditive.sub_comp, Pi.map_π, Pi.map_π, hp, Preadditive.comp_sub]
  rw [(derivedPairCompletionMapF_def a b (f - g)).choose_spec, (derivedPairCompletionMapF_def a b f).choose_spec, (derivedPairCompletionMapF_def a b g).choose_spec]
  let F := shiftFunctor (CochainComplex 𝒜 ℤ) (-1 : ℤ)
  refine (congrArg F.map ?_).trans F.map_sub
  simp only [hP, coneMap_sub]

private theorem cone_contractible {K : CochainComplex 𝒜 ℤ}
    (h : Nonempty (Homotopy (𝟙 K) 0)) (f : K ⟶ K) :
    Nonempty (Homotopy (𝟙 (CochainComplex.mappingCone f)) 0) := by
  have hz := (HomotopyCategory.isZero_quotient_obj_iff K).mpr h
  exact (HomotopyCategory.isZero_quotient_obj_iff _).mp
    (Triangle.isZero₃_of_isZero₁₂ _ (HomotopyCategory.mappingCone_triangleh_distinguished f) hz hz)

-- A contraction of each factor extends its projection across the cone of the identity.
-- The product of these extensions contracts the product without any AB4* assumption.
private theorem product_contractible (K : ℕ → CochainComplex 𝒜 ℤ)
    (h : ∀ n, Nonempty (Homotopy (𝟙 (K n)) 0)) :
    Nonempty (Homotopy (𝟙 (∏ᶜ K)) 0) := by
  let P := ∏ᶜ K
  have hπ (n : ℕ) : Homotopy (𝟙 P ≫ Pi.π K n) 0 := by
    simpa only [Category.id_comp, Category.comp_id, comp_zero] using
      ((h n).some.compLeft (Pi.π K n))
  let d := Pi.lift (fun n ↦ homotopyCofiber.desc (𝟙 P) (Pi.π K n) (hπ n))
  have hd : homotopyCofiber.inr (𝟙 P) ≫ d = 𝟙 P := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, Pi.lift_comp_π, homotopyCofiber.inr_desc, Category.id_comp]
  have hc : ∀ j, ∃ i, (ComplexShape.up ℤ).Rel i j :=
    fun j ↦ ⟨j - 1, sub_add_cancel _ _⟩
  exact ⟨by simpa only [Category.id_comp, zero_comp, hd] using
    ((homotopyCofiber.inrCompHomotopy (𝟙 P) hc).compRight d)⟩

private theorem pair_contractible (a b : Λ) (K : CochainComplex 𝒜 ℤ)
    (h : Nonempty (Homotopy (𝟙 K) 0)) :
    Nonempty (Homotopy (𝟙 (derivedPairCompletion a b K)) 0) := by
  have hs (n : ℕ) : Nonempty (Homotopy (𝟙 (derivedPairStage a b K n)) 0) :=
    cone_contractible (cone_contractible h ((a ^ (n + 1)) • 𝟙 K))
      ((b ^ (n + 1)) • 𝟙 (derivedElemStage a K n))
  have hc := cone_contractible (product_contractible _ hs) (derivedPairOneMinusShift a b K)
  delta derivedPairCompletion CochainComplex.mappingCocone
  exact ⟨by simpa only [CategoryTheory.Functor.map_id, Functor.map_zero] using hc.some.shift (-1 : ℤ)⟩

/-- The difference of two homotopic maps factors through a contractible cone.
Completion preserves this factorization, including the contraction. -/
private theorem pair_map_homotopy (a b : Λ) {K L : CochainComplex 𝒜 ℤ}
    {f g : K ⟶ L} (h : Homotopy f g) :
    DerivedCategory.Q.map (derivedPairCompletionMapF a b f) =
      DerivedCategory.Q.map (derivedPairCompletionMapF a b g) := by
  have h₀ : Homotopy (𝟙 K ≫ (f - g)) 0 := by
    rw [Category.id_comp]
    exact Homotopy.equivSubZero h
  let i := homotopyCofiber.inr (𝟙 K)
  let d := homotopyCofiber.desc (𝟙 K) (f - g) h₀
  have hd : i ≫ d = f - g := homotopyCofiber.inr_desc _ _ _
  have hc := pair_contractible a b (homotopyCofiber (𝟙 K))
    ⟨CochainComplex.mappingCone.homotopyToZeroOfId K⟩
  have hz := (DerivedCategory.Q_map_eq_of_homotopy _ hc.some)
  rw [CategoryTheory.Functor.map_id, Functor.map_zero] at hz
  rw [← sub_eq_zero, ← Functor.map_sub, ← derivedPairCompletionMapF_sub, ← hd,
    derivedPairCompletionMapF_comp, Functor.map_comp,
    ← Category.id_comp (DerivedCategory.Q.map (derivedPairCompletionMapF a b d)), hz, zero_comp, comp_zero]

private theorem pair_map_isIso (a b : Λ) {K L : CochainComplex 𝒜 ℤ}
    [K.IsKInjective] [L.IsKInjective] (f : K ⟶ L) (hf : QuasiIso f) :
    IsIso (DerivedCategory.Q.map (derivedPairCompletionMapF a b f)) := by
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).mp hf
  refine ⟨DerivedCategory.Q.map (derivedPairCompletionMapF a b e.inv), ?_, ?_⟩
  · rw [← Functor.map_comp, ← derivedPairCompletionMapF_comp, pair_map_homotopy a b e.homotopyHomInvId,
      derivedPairCompletionMapF_id, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, ← derivedPairCompletionMapF_comp, pair_map_homotopy a b e.homotopyInvHomId,
      derivedPairCompletionMapF_id, CategoryTheory.Functor.map_id]

end PairHomotopy
end CompletionFunctoriality

section ResolutionScalar
variable {R T C D : Type*} [CommRing R] [CommRing T]
  [Category* C] [Category* D] [Abelian C] [Abelian D] [Linear R C] [Linear T D]

private theorem adjScalar {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (a : R) (b : T) (hs : ∀ Y, G.map (b • 𝟙 Y) = a • 𝟙 (G.obj Y)) (X : C) :
    F.map (a • 𝟙 X) = b • 𝟙 (F.obj X) := by
  apply (adj.homEquiv X (F.obj X)).injective
  have hn := adj.homEquiv_naturality_left (a • 𝟙 X) (𝟙 (F.obj X))
  rw [Category.comp_id, Linear.smul_comp, Category.id_comp] at hn
  rw [hn, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hs,
    G.map_id, Linear.comp_smul]

private theorem mapComplex_scalar {ι : Type*} (c : ComplexShape ι)
    (F : C ⥤ D) [F.Additive] (a : R) (b : T)
    (hs : ∀ X, F.map (a • 𝟙 X) = b • 𝟙 (F.obj X)) (K : HomologicalComplex C c) :
    (F.mapHomologicalComplex c).map (a • 𝟙 K) = b • 𝟙 ((F.mapHomologicalComplex c).obj K) := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f]
  change F.map ((a • 𝟙 K).f i) = _
  rw [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f]
  exact hs _

private theorem extend_scalar (K : CochainComplex C ℕ) (r : R) :
    HomologicalComplex.extendMap (r • 𝟙 K) ComplexShape.embeddingUpNat =
      r • 𝟙 (K.extend ComplexShape.embeddingUpNat) := by
  let e := ComplexShape.embeddingUpNat
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : ∃ j, e.f j = i
  · obtain ⟨j, hj⟩ := hi
    rw [HomologicalComplex.extendMap_f _ e hj, HomologicalComplex.smul_f_apply,
      HomologicalComplex.id_f, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
  · exact (K.isZero_extend_X e i (fun j h ↦ hi ⟨j, h⟩)).eq_of_src _ _

/-- Scalar compatibility of the chosen functorial injective resolutions, up to homotopy. -/
private theorem resolution_scalar_homotopy (J : Resolutions C) (A : C) (r : R) :
    Nonempty (Homotopy (J.I.map (r • 𝟙 A)) (r • 𝟙 (J.I.obj A))) := by
  let K : InjectiveResolution A :=
    { cocomplex := J.I.obj A
      injective := J.inj A
      ι := J.ι.app A
      quasiIso := J.qi A }
  have hsingle : (CochainComplex.single₀ C).map (r • 𝟙 A) =
      r • 𝟙 ((CochainComplex.single₀ C).obj A) := by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => rw [CochainComplex.single₀_map_f_zero, HomologicalComplex.smul_f_apply,
        HomologicalComplex.id_f]
              rfl
    | succ n => exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 A (n+1)
        (Nat.succ_ne_zero n)).eq_of_src _ _
  refine ⟨InjectiveResolution.descHomotopy (I := K) (J := K) (r • 𝟙 A) _ _ ?_ ?_⟩
  · exact (J.ι.naturality _).symm
  · rw [hsingle, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- Two maps into a chosen K-injective resolution that agree in the derived category are homotopic. -/
private theorem kresolution_scalar_homotopy (J : KResolutions C) (K : CochainComplex C ℤ) (r : R)
    (f : K ⟶ K) (hf : DerivedCategory.Q.map f =
      DerivedCategory.Q.map (r • 𝟙 K)) :
    Nonempty (Homotopy (J.J.map f) (r • 𝟙 (J.J.obj K))) := by
  have : (J.J.obj K).IsKInjective := J.inj K
  have : QuasiIso (J.ι.app K) := J.qi K
  have he : DerivedCategory.Q.map (J.J.map f) =
      DerivedCategory.Q.map (r • 𝟙 (J.J.obj K)) := by
    apply (cancel_epi (DerivedCategory.Q.map (J.ι.app K))).mp
    rw [← Functor.map_comp, ← J.ι.naturality, Functor.id_map, Functor.map_comp, hf,
      ← Functor.map_comp, ← Functor.map_comp, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ((CochainComplex.IsKInjective.Qh_map_bijective _ _).injective ?_)⟩
  apply (cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app (J.J.obj K))).mp
  exact (DerivedCategory.quotientCompQhIso_hom_naturality (J.J.map f)).trans
    ((congrArg (((DerivedCategory.quotientCompQhIso C).hom.app (J.J.obj K)) ≫ ·) he).trans
      (DerivedCategory.quotientCompQhIso_hom_naturality (r • 𝟙 (J.J.obj K))).symm)

private theorem push_resolution_scalar (J : Resolutions C) (A : C) (r : R)
    (F : C ⥤ D) [F.Additive] (s : T) (hs : ∀ X, F.map (r • 𝟙 X) = s • 𝟙 (F.obj X)) :
    let G := J.I ⋙ F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      ComplexShape.embeddingUpNat.extendFunctor _
    Nonempty (Homotopy (G.map (r • 𝟙 A)) (s • 𝟙 (G.obj A))) := by
  let h := F.mapHomotopy (resolution_scalar_homotopy J A r).some
  refine ⟨(h.extend ComplexShape.embeddingUpNat).trans (Homotopy.ofEq ?_)⟩
  rw [mapComplex_scalar _ F r s hs, extend_scalar]
  rfl

end ResolutionScalar

section SheafScalar

private theorem sheafify_scalar {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    {R : Type} [CommRing R] (r : ULift.{1} R) (A : Cᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)) :
    (presheafToSheaf J _).map (r • 𝟙 A) = r • 𝟙 ((presheafToSheaf J _).obj A) :=
  adjScalar (sheafificationAdjunction J _) r r (fun _ ↦ rfl) A

private theorem extendSheaf_scalar {X : Scheme.{0}} {R T : Type} [CommRing R] [CommRing T]
    (φ : R →+* T) (r : ULift.{1} R)
    (A : Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} R))) :
    (sheafExtendScalars φ).map (r • 𝟙 A) =
      uliftRingHom φ r • 𝟙 ((sheafExtendScalars φ).obj A) := by
  let E := ModuleCat.extendScalars.{1, 1, 1} (uliftRingHom φ)
  let W := (Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj E
  have he : W.map (r • 𝟙 A.obj) = uliftRingHom φ r • 𝟙 (W.obj A.obj) := by
    apply NatTrans.ext
    funext U
    exact adjScalar (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftRingHom φ)) r
      (uliftRingHom φ r) (fun _ ↦ rfl) (A.obj.obj U)
  rw [sheafExtendScalars_def]
  exact (congrArg (presheafToSheaf X.smallEtaleTopology _).map he).trans
    (sheafify_scalar _ _ _)

private theorem formal_scalar (w : HeightOneSpectrum (𝓞 H)) (X : (smoothBSchemes H).FullSubcategory)
    {T : Type} [CommRing T] (s : ULift.{1} T)
    (A : Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} T))) :
    (onFormalSite w X T).map (s • 𝟙 A) = s • 𝟙 ((onFormalSite w X T).obj A) := by
  obtain ⟨bc, h⟩ := onFormalSite_def w X T
  rw [h]
  have he := adjScalar (bc.op.lanAdjunction (ModuleCat.{1} (ULift.{1} T))) s s
    (fun _ ↦ rfl) A.obj
  exact (congrArg (presheafToSheaf (formalSiteFibre w X).smallEtaleTopology _).map he).trans
    (sheafify_scalar _ _ _)

private theorem push_model (X : (smoothBSchemes H).FullSubcategory) :
    let A := ModuleCat.{1} (ULift.{1} S)
    ∃ P : Sheaf (deformationSiteTopology M X) A ⥤ (X.obj.left.Etaleᵒᵖ ⥤ A),
      P.Additive ∧
      deformationPushforwardFunctor M X = P ⋙ presheafToSheaf X.obj.left.smallEtaleTopology A ∧
      ∀ U : X.obj.left.Etale, P ⋙ (evaluation _ A).obj (op U) =
        sheafToPresheaf (deformationSiteTopology M X) A ⋙
          (Functor.whiskeringLeft _ _ A).obj (deformationRestrictFunctor M X U).op ⋙ lim := by
  obtain ⟨P, hp, he⟩ := deformationPushforwardFunctor_def M X
  refine ⟨P, ?_, hp, he⟩
  constructor
  intro A B f g
  apply NatTrans.ext
  funext U
  change (P ⋙ (evaluation _ _).obj U).map (f + g) =
    (P ⋙ (evaluation _ _).obj U).map f + (P ⋙ (evaluation _ _).obj U).map g
  rw [he U.unop]
  simp only [Functor.comp_map, lim_map]
  apply limit.hom_ext
  intro i
  simp only [limMap_π, Preadditive.add_comp]
  rfl

private theorem push_additive (X : (smoothBSchemes H).FullSubcategory) :
    (deformationPushforwardFunctor M X).Additive := by
  obtain ⟨P, hP, hp, _⟩ := push_model M X
  rw [hp]
  infer_instance

private theorem extend_quasiIso {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C] (P : A ⥤ B) [P.Additive] (G : B ⥤ C)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (F : A ⥤ C) [F.Additive] (h : F = P ⋙ G)
    {K L : CochainComplex A ℕ} (f : K ⟶ L)
    (hf : QuasiIso ((P.mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso ((ComplexShape.embeddingUpNat.extendFunctor C).map
      ((F.mapHomologicalComplex (.up ℕ)).map f)) := by
  subst F
  apply (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
  exact inferInstanceAs (QuasiIso ((G.mapHomologicalComplex (.up ℕ)).map
    ((P.mapHomologicalComplex (.up ℕ)).map f)))

-- Compare on each étale object before sheafifying. Sheafification is exact.
private theorem pushforward_quasiIso (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    QuasiIso ((deformationPushforwardComplexFunctor M X).map (hPowerSubsheafFromZero M X m)) := by
  obtain ⟨P, hP, hp, he⟩ := push_model M X
  have := push_additive M X
  rw [deformationPushforwardComplexFunctor_def]
  refine extend_quasiIso P (presheafToSheaf X.obj.left.smallEtaleTopology _)
    (deformationPushforwardFunctor M X) hp _ ?_
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro U
  exact DeformationShift.quasiIso_fromZero_sections M X U.unop m
    (exists_deformationResolutions M X).some (P ⋙ (evaluation _ _).obj U) (he U.unop)

private theorem push_scalar (X : (smoothBSchemes H).FullSubcategory) (r : ULift.{1} S)
    (A : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    (deformationPushforwardFunctor M X).map (r • 𝟙 A) =
      r • 𝟙 ((deformationPushforwardFunctor M X).obj A) := by
  obtain ⟨P, hp, he⟩ := deformationPushforwardFunctor_def M X
  have hs : P.map (r • 𝟙 A) = r • 𝟙 (P.obj A) := by
    apply NatTrans.ext
    funext U
    change (P ⋙ (evaluation _ _).obj U).map (r • 𝟙 A) =
      r • 𝟙 ((P ⋙ (evaluation _ _).obj U).obj A)
    rw [he U.unop]
    simp only [Functor.comp_map, Functor.comp_obj, lim_map, lim_obj]
    apply limit.hom_ext
    intro i
    rw [limMap_π, Linear.smul_comp, Category.id_comp]
    exact (Linear.comp_smul _ _ _ _ r (𝟙 _)).trans (by rw [Category.comp_id])
  rw [hp, Functor.comp_map, hs]
  exact sheafify_scalar _ _ _

private theorem pushforward_complex_scalar (X : (smoothBSchemes H).FullSubcategory)
    (r : ULift.{1} S) (A : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    Nonempty (Homotopy ((deformationPushforwardComplexFunctor M X).map (r • 𝟙 A))
      (r • 𝟙 ((deformationPushforwardComplexFunctor M X).obj A))) := by
  have := push_additive M X
  rw [deformationPushforwardComplexFunctor_def]
  exact push_resolution_scalar _ _ _ _ _ (push_scalar M X r)

private theorem formal_resolution_scalar (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory)
    (A : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    Nonempty (Homotopy ((formalDeformationResolution M w X).map (ULift.up (PowerSeries.X : S) • 𝟙 A))
      (ULift.up (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) •
        𝟙 ((formalDeformationResolution M w X).obj A))) := by
  let D := PowerSeries (w.adicCompletionIntegers H)
  let G := sheafExtendScalars (X := X.obj.left) (localDiscMap w) ⋙ onFormalSite w X D
  let r : ULift.{1} S := ULift.up PowerSeries.X
  let s : ULift.{1} D := ULift.up PowerSeries.X
  have he : uliftRingHom (localDiscMap w) r = s := congrArg ULift.up (PowerSeries.map_X _)
  have hs (Y) : G.map (r • 𝟙 Y) = s • 𝟙 (G.obj Y) := by
    rw [Functor.comp_map, extendSheaf_scalar, he, formal_scalar]
    rfl
  rw [formalDeformationResolution_def]
  refine kresolution_scalar_homotopy (exists_formalSiteKResolutions w X D).some _ s
    ((G.mapHomologicalComplex _).map ((deformationPushforwardComplexFunctor M X).map (r • 𝟙 A))) ?_
  apply DerivedCategory.Q_map_eq_of_homotopy _
  exact (G.mapHomotopy (pushforward_complex_scalar M X r A).some).trans
    (Homotopy.ofEq (mapComplex_scalar _ G r s hs _))

private theorem pair_map_resolution_iso {C : Type*} [Category* C] [Abelian C] {R : Type*}
    [CommRing R] [Linear R C] [HasProductsOfShape ℕ C]
    (a b : R) (J : KResolutions C) {K L : CochainComplex C ℤ} (f : K ⟶ L) (hf : QuasiIso f) :
    IsIso (DerivedCategory.Q.map (derivedPairCompletionMapF a b (J.J.map f))) := by
  have := J.inj K
  have := J.inj L
  have := J.qi K
  have := J.qi L
  apply pair_map_isIso
  rw [← quasiIso_iff_comp_left (J.ι.app K), ← J.ι.naturality, Functor.id_map]
  infer_instance

private theorem fromZero_iso_of_pushforward {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (π : w.adicCompletionIntegers H) (X : (smoothBSchemes H).FullSubcategory) (m : ℕ)
    (hf : QuasiIso ((deformationPushforwardComplexFunctor M X).map (hPowerSubsheafFromZero M X m))) :
    IsIso (DerivedCategory.Q.map (lubinTateFromZeroMap M hw π X m)) := by
  let D := PowerSeries (w.adicCompletionIntegers H)
  let G := sheafExtendScalars (X := X.obj.left) (localDiscMap w) ⋙ onFormalSite w X D
  have : PreservesFiniteLimits G := (formalSite_scalarChange_exact w X).1
  have : PreservesFiniteColimits G := (formalSite_scalarChange_exact w X).2.1
  let f := (deformationPushforwardComplexFunctor M X).map (hPowerSubsheafFromZero M X m)
  have h : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
    have : QuasiIso f := hf
    infer_instance
  have h' := pair_map_resolution_iso (ULift.up (PowerSeries.C π)) (ULift.up PowerSeries.X)
    (exists_formalSiteKResolutions w X D).some _ h
  have hi : IsIso (DerivedCategory.Q.map
      (derivedPairCompletionMapF (ULift.up (PowerSeries.C π)) (ULift.up PowerSeries.X)
        ((formalDeformationResolution M w X).map (hPowerSubsheafFromZero M X m)))) := by
    rw [formalDeformationResolution_def]
    exact h'
  rw [lubinTateFromZeroMap_def]
  exact hi

/-- The from-zero maps identify the inclusion of consecutive images with multiplication by h. -/
private theorem hPowerSubsheafFromZero_step (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    hPowerSubsheafFromZero M X (m + 1) ≫ hPowerSubsheafStep M X m =
      (ULift.up (PowerSeries.X : S) • 𝟙 (hPowerSubsheaf M X 0)) ≫
        hPowerSubsheafFromZero M X m := by
  let O := deformationStructureSheaf M X
  let a (n : ℕ) := (ULift.up (PowerSeries.X ^ n : S)) • 𝟙 O
  let i (n : ℕ) : hPowerSubsheaf M X n ⟶ O := image.ι (a n)
  have himono (n : ℕ) : Mono (i n) := inferInstanceAs (Mono (image.ι (a n)))
  have hi (n : ℕ) : hPowerSubsheafFromZero M X n ≫ i n = i 0 ≫ a n := by
    rw [hPowerSubsheafFromZero_def]
    exact Limits.image.map_ι _
  have hj : hPowerSubsheafStep M X m ≫ i m = i (m + 1) ≫ 𝟙 O := by
    rw [hPowerSubsheafStep_def]
    exact Limits.image.map_ι _
  apply (cancel_mono (i m)).mp
  rw [Category.assoc, hj, Category.comp_id, hi, Category.assoc, hi]
  simp only [Linear.smul_comp, Category.id_comp, ← Linear.comp_smul]
  congr 1
  simp only [a, smul_smul]
  congr 1
  apply ULift.ext
  simp only [ULift.mul_down, pow_succ']

private theorem tower_compatibility {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (π : w.adicCompletionIntegers H) (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    DerivedCategory.Q.map (lubinTateFromZeroMap M hw π X (m + 1)) ≫
        DerivedCategory.Q.map (filteredLubinTateStep M hw π X m) =
      DerivedCategory.Q.map ((ULift.up (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H))) •
        𝟙 (lubinTateComplex M hw π X)) ≫
        DerivedCategory.Q.map (lubinTateFromZeroMap M hw π X m) := by
  let a : ULift.{1} (PowerSeries (w.adicCompletionIntegers H)) := ULift.up (PowerSeries.C π)
  let b : ULift.{1} (PowerSeries (w.adicCompletionIntegers H)) := ULift.up PowerSeries.X
  have h := congrArg (fun f ↦ DerivedCategory.Q.map
    (derivedPairCompletionMapF a b ((formalDeformationResolution M w X).map f)))
    (hPowerSubsheafFromZero_step M X m)
  have hscalar := pair_map_homotopy a b (formal_resolution_scalar M w X (hPowerSubsheaf M X 0)).some
  simp only [Functor.map_comp, derivedPairCompletionMapF_comp, hscalar, derivedPairCompletionMapF_smul,
    derivedPairCompletionMapF_id] at h
  simp only [lubinTateFromZeroMap_def, filteredLubinTateStep_def]
  exact h

end SheafScalar

/-- Paper: Complete Proposition III.4.2.4.4 (equivalence of the `h`-power filtration tower),
(III.4.2.4.12), p. 324. For `m ≥ 0`, multiplication by `h^m` induces an isomorphism
`𝒢_w ≅ ℱ^m 𝒢_w` in `D(Z_ét, ULift D)`, under which the filtration inclusion
`ℱ^{m+1} 𝒢_w ⟶ ℱ^m 𝒢_w` is identified with multiplication by `h` on `𝒢_w`. -/
theorem lubinTateFiltration_hPow_equiv {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    IsIso (DerivedCategory.Q.map (lubinTateFromZeroMap M hw ϖ_w X m)) ∧
    DerivedCategory.Q.map (lubinTateFromZeroMap M hw ϖ_w X (m + 1)) ≫
        DerivedCategory.Q.map (filteredLubinTateStep M hw ϖ_w X m) =
      DerivedCategory.Q.map
        ((ULift.up (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H))) •
          𝟙 (lubinTateComplex M hw ϖ_w X)) ≫
        DerivedCategory.Q.map (lubinTateFromZeroMap M hw ϖ_w X m) := by
  -- The tower comparison works for every choice of parameter. Irreducibility is
  -- used for the special-fibre comparison in the graded statement below.
  have _ := hϖ
  exact ⟨fromZero_iso_of_pushforward M hw ϖ_w X m (pushforward_quasiIso M X m),
    tower_compatibility M hw ϖ_w X m⟩

section GradedCoefficientMaps

/-- Restriction of scalars on module sheaves preserves finite limits and colimits. -/
private theorem sheafRestrictScalars_exact {X : Scheme.{0}} {Λ₁ Λ₂ : Type} [CommRing Λ₁] [CommRing Λ₂]
    (φ : Λ₁ →+* Λ₂) :
    PreservesFiniteLimits (sheafRestrictScalars (X := X) φ) ∧
      PreservesFiniteColimits (sheafRestrictScalars (X := X) φ) := by
  rw [sheafRestrictScalars_def]
  let A := ModuleCat.{1} (ULift.{1} Λ₁)
  let B := ModuleCat.{1} (ULift.{1} Λ₂)
  let F : B ⥤ A := ModuleCat.restrictScalars (uliftRingHom φ)
  let J := X.smallEtaleTopology
  have : F.IsRightAdjoint := (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftRingHom φ)).isRightAdjoint
  have hco := ModuleCat.restrictCoextendScalarsAdj.{1, 1, 1} (uliftRingHom φ)
  have := hco.isRightAdjoint
  have : F.IsLeftAdjoint := hco.isLeftAdjoint
  have : (Sheaf.composeAndSheafify J F).IsLeftAdjoint := (Sheaf.adjunction J hco).isLeftAdjoint
  let e : sheafCompose J F ≅ Sheaf.composeAndSheafify J F := Functor.isoWhiskerLeft
    (sheafCompose J F) (sheafificationNatIso J A) ≪≫ Iso.refl _
  constructor
  · exact inferInstanceAs (PreservesFiniteLimits (sheafCompose J F))
  · exact preservesFiniteColimits_of_natIso e.symm

/-- Multiplication by h on the images after multiplication by h^m. -/
private theorem hPowerSubsheafFromZero_mulH (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    hPowerSubsheafFromZero M X m ≫ hPowerSubsheafMulH M X m =
      hPowerSubsheafFromZero M X (m + 1) := by
  let O := deformationStructureSheaf M X
  let a (n : ℕ) := (ULift.up (PowerSeries.X ^ n : S)) • 𝟙 O
  let i (n : ℕ) : hPowerSubsheaf M X n ⟶ O := image.ι (a n)
  have himono (n : ℕ) : Mono (i n) := inferInstanceAs (Mono (image.ι (a n)))
  have hi (n : ℕ) : hPowerSubsheafFromZero M X n ≫ i n = i 0 ≫ a n := by
    rw [hPowerSubsheafFromZero_def]
    exact Limits.image.map_ι _
  have hj : hPowerSubsheafMulH M X m ≫ i (m + 1) =
      i m ≫ ((ULift.up (PowerSeries.X : S)) • 𝟙 O) := by
    rw [hPowerSubsheafMulH_def]
    exact Limits.image.map_ι _
  apply (cancel_mono (i (m + 1))).mp
  rw [Category.assoc, hj, ← Category.assoc, hi, hi, Category.assoc]
  congr 1
  simp only [a, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  congr 1
  apply ULift.ext
  simp only [ULift.mul_down, pow_succ]
  exact mul_comm _ _

end GradedCoefficientMaps

section GradedRankOne

private theorem hPowSubmod_mem_iff_coeff (w : HeightOneSpectrum (𝓞 H)) (m : ℕ)
    (f : PowerSeries (w.adicCompletionIntegers H)) :
    f ∈ hPowSubmod w m ↔ ∀ n < m, PowerSeries.coeff n f = 0 := by
  change f ∈ Ideal.span {(PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) ^ m} ↔ _
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

private def hBarPowCoeff (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    hPowerGradedPiece w m →ₗ[w.adicCompletionIntegers H] w.adicCompletionIntegers H :=
  ((hPowSubmod w (m + 1)).comap (hPowSubmod w m).subtype).liftQ
    ((PowerSeries.coeff m).comp (hPowSubmod w m).subtype)
    (fun x hx ↦ (hPowSubmod_mem_iff_coeff w (m + 1) x.val).mp hx m (Nat.lt_succ_self m))

private theorem hBarPowCoeff_apply (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    hBarPowCoeff w m (hBarPow w m) = 1 := by
  exact PowerSeries.coeff_X_pow_self m

private theorem hBarPowCoeff_injective (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    Function.Injective (hBarPowCoeff w m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f, rfl⟩ := (Submodule.mkQ_surjective ((hPowSubmod w (m + 1)).comap
    (hPowSubmod w m).subtype)) x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply (hPowSubmod_mem_iff_coeff w (m + 1) f.val).mpr
  intro n hn
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
  · exact (hPowSubmod_mem_iff_coeff w m f.val).mp f.property n hlt
  · exact hx

private def hBarPowCoeffEquiv (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    hPowerGradedPiece w m ≃ₗ[w.adicCompletionIntegers H] w.adicCompletionIntegers H :=
  LinearEquiv.ofBijective (hBarPowCoeff w m) ⟨hBarPowCoeff_injective w m, fun a ↦
    ⟨a • hBarPow w m, by rw [map_smul, hBarPowCoeff_apply, smul_eq_mul, mul_one]⟩⟩

private theorem hBarPowStep_coeff (w : HeightOneSpectrum (𝓞 H)) (m : ℕ)
    (x : hPowerGradedPiece w m) :
    hBarPowCoeff w (m + 1) (hBarPowStep w m x) = hBarPowCoeff w m x := by
  have hx : x = hBarPowCoeff w m x • hBarPow w m := by
    apply hBarPowCoeff_injective w m
    rw [map_smul, hBarPowCoeff_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [hx]
  rw [map_smul, hBarPowStep_apply, map_smul, hBarPowCoeff_apply, smul_eq_mul, mul_one]

private def hBarPowStepEquiv (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    hPowerGradedPiece w m ≃ₗ[w.adicCompletionIntegers H] hPowerGradedPiece w (m + 1) :=
  (hBarPowCoeffEquiv w m).trans (hBarPowCoeffEquiv w (m + 1)).symm

private theorem hBarPowStepEquiv_apply (w : HeightOneSpectrum (𝓞 H)) (m : ℕ)
    (x : hPowerGradedPiece w m) : hBarPowStepEquiv w m x = hBarPowStep w m x := by
  apply hBarPowCoeff_injective w (m + 1)
  rw [hBarPowStep_coeff]
  exact (hBarPowCoeffEquiv w (m + 1)).apply_symm_apply _

private def uliftCoeffEquiv (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    let V := w.adicCompletionIntegers H
    letI : Module (ULift.{1} V) (ULift.{1} (hPowerGradedPiece w m)) :=
      Module.compHom _ (ULift.ringEquiv (R := V)).toRingHom
    ULift.{1} (hPowerGradedPiece w m) ≃ₗ[ULift.{1} V] ULift.{1} V :=
  { toEquiv := Equiv.ulift.trans ((hBarPowCoeffEquiv w m).toEquiv.trans Equiv.ulift.symm)
    map_add' := fun x y ↦ congrArg ULift.up (map_add (hBarPowCoeffEquiv w m) x.down y.down)
    map_smul' := fun a x ↦ congrArg ULift.up (map_smul (hBarPowCoeffEquiv w m) a.down x.down) }

private def tensorHBarPowModIsoId (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    tensorHBarPowModFunctor w m ≅ 𝟭 (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) := by
  let V := w.adicCompletionIntegers H
  letI : Module (ULift.{1} V) (ULift.{1} (hPowerGradedPiece w m)) :=
    Module.compHom _ (ULift.ringEquiv (R := V)).toRingHom
  refine NatIso.ofComponents (fun N ↦ (((uliftCoeffEquiv w m).lTensor N).trans
    (TensorProduct.rid (ULift.{1} V) N)).toModuleIso) ?_
  intro A B f
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  change (TensorProduct.rid (ULift.{1} V) B) ((uliftCoeffEquiv w m).lTensor B
    (f.hom a ⊗ₜ b)) = f.hom ((TensorProduct.rid (ULift.{1} V) A)
      ((uliftCoeffEquiv w m).lTensor A (a ⊗ₜ b)))
  rw [LinearEquiv.lTensor_tmul, LinearEquiv.lTensor_tmul, TensorProduct.rid_tmul,
    TensorProduct.rid_tmul, map_smul]

private def sheafTensorHBarPowIsoId {X : Scheme.{0}} (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    sheafTensorHBarPow (X := X) w m ≅
      𝟭 (Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) := by
  let A := ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))
  let W := Functor.whiskeringRight X.Etaleᵒᵖ A A
  let e := W.mapIso (tensorHBarPowModIsoId w m) ≪≫ Functor.whiskeringRightObjIdIso
  exact Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight e _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.leftUnitor _) ≪≫ (sheafificationNatIso _ _).symm

private theorem sheafTensorHBarPowStep_isIso {X : Scheme.{0}}
    (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    IsIso (sheafTensorHBarPowStep (X := X) w m) := by
  let V := w.adicCompletionIntegers H
  let : Module (ULift.{1} V) (ULift.{1} (hPowerGradedPiece w m)) :=
    Module.compHom _ (ULift.ringEquiv (R := V)).toRingHom
  let : Module (ULift.{1} V) (ULift.{1} (hPowerGradedPiece w (m + 1))) :=
    Module.compHom _ (ULift.ringEquiv (R := V)).toRingHom
  let stepL : ULift.{1} (hPowerGradedPiece w m) →ₗ[ULift.{1} V]
      ULift.{1} (hPowerGradedPiece w (m + 1)) :=
    { toFun := fun x ↦ ULift.up (hBarPowStep w m x.down)
      map_add' := fun x y ↦ congrArg ULift.up (map_add _ x.down y.down)
      map_smul' := fun a x ↦ congrArg ULift.up (map_smul _ a.down x.down) }
  let η : tensorHBarPowModFunctor w m ⟶ tensorHBarPowModFunctor w (m + 1) :=
    { app := fun N ↦ ModuleCat.ofHom (LinearMap.lTensor N stepL)
      naturality := fun _ _ _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl) }
  let e := (uliftCoeffEquiv w m).trans (uliftCoeffEquiv w (m + 1)).symm
  have he : e.toLinearMap = stepL := by
    ext x
    exact hBarPowStepEquiv_apply w m x.down
  have hη (N) : IsIso (η.app N) := by
    let E : (tensorHBarPowModFunctor w m).obj N ≅
        (tensorHBarPowModFunctor w (m + 1)).obj N := (e.lTensor N).toModuleIso
    have heN : η.app N = E.hom := by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      change x ⊗ₜ stepL y = x ⊗ₜ e y
      rw [← he]
      rfl
    rw [heN]
    exact E.isIso_hom
  have : IsIso η := NatIso.isIso_of_isIso_app η
  change IsIso (Functor.whiskerLeft (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)))
    (Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map η)
      (presheafToSheaf X.smallEtaleTopology _)))
  infer_instance

end GradedRankOne

section GradedMulHHelpers

private def filteredLubinTateMulH {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    filteredLubinTateComplex M hw ϖ_w X m ⟶ filteredLubinTateComplex M hw ϖ_w X (m + 1) :=
  derivedPairCompletionMapF (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
    ((formalDeformationResolution M w X).map (hPowerSubsheafMulH M X m))

/-- The coefficient square of `hPowerSubsheafMulH_sq` transported through
the common resolutions and the pair completion functor. -/
private theorem gradedLubinTateMulH_sq {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    filteredLubinTateStep M hw ϖ_w X m ≫ filteredLubinTateMulH M hw ϖ_w X m =
      filteredLubinTateMulH M hw ϖ_w X (m + 1) ≫ filteredLubinTateStep M hw ϖ_w X (m + 1) := by
  let R := formalDeformationResolution M w X
  let t₁ : ULift.{1} (PowerSeries (w.adicCompletionIntegers H)) := ULift.up (PowerSeries.C ϖ_w)
  let t₂ : ULift.{1} (PowerSeries (w.adicCompletionIntegers H)) := ULift.up PowerSeries.X
  have h := congrArg (fun f ↦ derivedPairCompletionMapF t₁ t₂ (R.map f))
    (hPowerSubsheafMulH_sq M X m)
  simp only [Functor.map_comp, derivedPairCompletionMapF_comp] at h
  simp only [filteredLubinTateStep_def, filteredLubinTateMulH]
  exact h

end GradedMulHHelpers

/-- Paper: Complete III.4.2.4.3, Proposition III.4.2.4.4, p. 324. Multiplication-by-`h` morphism
`gr^m_ℱ 𝒢_w ⟶ gr^{m+1}_ℱ 𝒢_w` between consecutive graded pieces. -/
def gradedLubinTateMulH {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    gradedLubinTatePiece M hw ϖ_w X m ⟶ gradedLubinTatePiece M hw ϖ_w X (m + 1) :=
  CochainComplex.mappingCone.map _ _
    (filteredLubinTateMulH M hw ϖ_w X (m + 1))
    (filteredLubinTateMulH M hw ϖ_w X m)
    (gradedLubinTateMulH_sq M hw ϖ_w X m)

section CompatibleIsos

-- Starting with a single isomorphism in degree zero, transport it along
-- the invertible multiplication maps on both sides.
private theorem compatibleIsos_of_steps {C : Type*} [Category* C]
    (A B : ℕ → C) (a : ∀ m, A m ⟶ A (m + 1)) (b : ∀ m, B m ⟶ B (m + 1))
    (ha : ∀ m, IsIso (a m)) (hb : ∀ m, IsIso (b m)) (e0 : A 0 ≅ B 0) :
    ∃ e : ∀ m, A m ≅ B m, ∀ m, a m ≫ (e (m + 1)).hom = (e m).hom ≫ b m := by
  let e : ∀ m, A m ≅ B m := Nat.rec e0
    (fun m em ↦ (asIso (a m)).symm ≪≫ em ≪≫ asIso (b m))
  refine ⟨e, fun m ↦ ?_⟩
  change a m ≫ ((asIso (a m)).symm ≪≫ e m ≪≫ asIso (b m)).hom = _
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, IsIso.hom_inv_id_assoc]

end CompatibleIsos

section GradedDerivedReduction

open Pretriangulated

private theorem gradedConeMap_isIso {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {A B A' B' : CochainComplex C ℤ} (f : A ⟶ B) (g : A' ⟶ B')
    (u : A ⟶ A') (v : B ⟶ B') (sq : f ≫ v = u ≫ g)
    (hu : IsIso (DerivedCategory.Q.map u)) (hv : IsIso (DerivedCategory.Q.map v)) :
    IsIso (DerivedCategory.Q.map (CochainComplex.mappingCone.map f g u v sq)) := by
  let T := DerivedCategory.Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap f g u v sq)
  exact isIso₃_of_isIso₁₂ T (DerivedCategory.mappingCone_triangle_distinguished f)
    (DerivedCategory.mappingCone_triangle_distinguished g) hu hv

private theorem derivedCone_iso_of_square {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {A B A' B' : CochainComplex C ℤ} (f : A ⟶ B) (g : A' ⟶ B')
    (u : DerivedCategory.Q.obj A ≅ DerivedCategory.Q.obj A')
    (v : DerivedCategory.Q.obj B ≅ DerivedCategory.Q.obj B')
    (sq : DerivedCategory.Q.map f ≫ v.hom = u.hom ≫ DerivedCategory.Q.map g) :
    Nonempty (DerivedCategory.Q.obj (CochainComplex.mappingCone f) ≅
      DerivedCategory.Q.obj (CochainComplex.mappingCone g)) := by
  let e := isoTriangleOfIso₁₂ _ _ (DerivedCategory.mappingCone_triangle_distinguished f)
    (DerivedCategory.mappingCone_triangle_distinguished g) u v sq
  exact ⟨Triangle.π₃.mapIso e⟩

private theorem graded_pieces_of_restricted_base_and_steps {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (π : w.adicCompletionIntegers H) (X : (smoothBSchemes H).FullSubcategory)
    (hbase : Nonempty (DerivedCategory.Q.obj
      (((sheafRestrictScalars (X := formalSiteFibre w X) (PowerSeries.C
        (R := w.adicCompletionIntegers H))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (gradedLubinTatePiece M hw π X 0)) ≅
      DerivedCategory.Q.obj (completedRamifiedCrisComplex M hw π X)))
    (hsteps : ∀ m : ℕ, IsIso (DerivedCategory.Q.map
      (((sheafRestrictScalars (X := formalSiteFibre w X) (PowerSeries.C
        (R := w.adicCompletionIntegers H))).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (gradedLubinTateMulH M hw π X m)))) :
    let resV := sheafRestrictScalars (X := formalSiteFibre w X)
      (PowerSeries.C (R := w.adicCompletionIntegers H))
    ∃ (e : ∀ m : ℕ,
        DerivedCategory.Q.obj
          ((resV.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (gradedLubinTatePiece M hw π X m)) ≅
        DerivedCategory.Q.obj
          (((sheafTensorHBarPow (X := formalSiteFibre w X) w m).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (completedRamifiedCrisComplex M hw π X))),
      ∀ m : ℕ,
        DerivedCategory.Q.map
            ((resV.mapHomologicalComplex (ComplexShape.up ℤ)).map
              (gradedLubinTateMulH M hw π X m)) ≫ (e (m + 1)).hom =
          (e m).hom ≫
            DerivedCategory.Q.map
              ((NatTrans.mapHomologicalComplex (sheafTensorHBarPowStep (X := formalSiteFibre w X) w m)
                (ComplexShape.up ℤ)).app (completedRamifiedCrisComplex M hw π X)) := by
  intro resV
  let Z := formalSiteFibre w X
  let C₀ := completedRamifiedCrisComplex M hw π X
  let G := resV.mapHomologicalComplex (ComplexShape.up ℤ)
  let A (m : ℕ) := DerivedCategory.Q.obj (G.obj (gradedLubinTatePiece M hw π X m))
  let B (m : ℕ) := DerivedCategory.Q.obj
    (((sheafTensorHBarPow (X := Z) w m).mapHomologicalComplex (ComplexShape.up ℤ)).obj C₀)
  let a (m : ℕ) : A m ⟶ A (m + 1) := DerivedCategory.Q.map (G.map (gradedLubinTateMulH M hw π X m))
  let b (m : ℕ) : B m ⟶ B (m + 1) := DerivedCategory.Q.map
    ((NatTrans.mapHomologicalComplex (sheafTensorHBarPowStep (X := Z) w m) (ComplexShape.up ℤ)).app C₀)
  have hb (m : ℕ) : IsIso (b m) := by
    have := sheafTensorHBarPowStep_isIso (X := Z) w m
    let e := NatIso.mapHomologicalComplex (asIso (sheafTensorHBarPowStep (X := Z) w m)) (ComplexShape.up ℤ)
    exact (DerivedCategory.Q.mapIso (e.app C₀)).isIso_hom
  let eC := NatIso.mapHomologicalComplex (sheafTensorHBarPowIsoId (X := Z) w 0) (ComplexShape.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso _ _
  let e₀ : A 0 ≅ B 0 := hbase.some ≪≫ (DerivedCategory.Q.mapIso (eC.app C₀)).symm
  exact compatibleIsos_of_steps A B a b hsteps hb e₀

end GradedDerivedReduction

/-- Paper: Complete Proposition III.4.2.4.4 (graded pieces and `h`-multiplication), (III.4.2.4.10),
p. 324. For `m ≥ 0`, `gr^m_ℱ 𝒢_w ≃ 𝒞_{0,w} ⊗_V V h̄^m` in `D(Z_ét, ULift V)`, and multiplication
by `h` from `gr^m_ℱ 𝒢_w` to `gr^{m+1}_ℱ 𝒢_w` corresponds to `id ⊗ (h̄^m ↦ h̄^{m+1})` on the second
factor. -/
theorem lubinTateFiltration_graded_pieces {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (X : (smoothBSchemes H).FullSubcategory) :
    let resV := sheafRestrictScalars (X := formalSiteFibre w X)
      (PowerSeries.C (R := w.adicCompletionIntegers H))
    ∃ (e : ∀ m : ℕ,
        DerivedCategory.Q.obj
          ((resV.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (gradedLubinTatePiece M hw ϖ_w X m)) ≅
        DerivedCategory.Q.obj
          (((sheafTensorHBarPow (X := formalSiteFibre w X) w m).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (completedRamifiedCrisComplex M hw ϖ_w X))),
      ∀ m : ℕ,
        DerivedCategory.Q.map
            ((resV.mapHomologicalComplex (ComplexShape.up ℤ)).map
              (gradedLubinTateMulH M hw ϖ_w X m)) ≫ (e (m + 1)).hom =
          (e m).hom ≫
            DerivedCategory.Q.map
              ((NatTrans.mapHomologicalComplex (sheafTensorHBarPowStep (X := formalSiteFibre w X) w m)
                (ComplexShape.up ℤ)).app (completedRamifiedCrisComplex M hw ϖ_w X)) := by
  intro resV
  obtain ⟨hl, hc⟩ := sheafRestrictScalars_exact (X := formalSiteFibre w X)
    (PowerSeries.C (R := w.adicCompletionIntegers H))
  have hpow (m : ℕ) := (lubinTateFiltration_hPow_equiv M hw ϖ_w hϖ X m).1
  have hcompat := (lubinTateFiltration_hPow_equiv M hw ϖ_w hϖ X 0).2
  let R := formalDeformationResolution M w X
  let t₁ : ULift.{1} (PowerSeries (w.adicCompletionIntegers H)) := ULift.up (PowerSeries.C ϖ_w)
  let t₂ : ULift.{1} (PowerSeries (w.adicCompletionIntegers H)) := ULift.up PowerSeries.X
  have hmulIso (m : ℕ) : IsIso (DerivedCategory.Q.map (filteredLubinTateMulH M hw ϖ_w X m)) := by
    have h := congrArg (fun f ↦ derivedPairCompletionMapF t₁ t₂ (R.map f)) (hPowerSubsheafFromZero_mulH M X m)
    simp only [Functor.map_comp, derivedPairCompletionMapF_comp] at h
    have he : lubinTateFromZeroMap M hw ϖ_w X m ≫ filteredLubinTateMulH M hw ϖ_w X m =
        lubinTateFromZeroMap M hw ϖ_w X (m + 1) := by
      simp only [lubinTateFromZeroMap_def, filteredLubinTateMulH]
      exact h
    have : IsIso (DerivedCategory.Q.map (lubinTateFromZeroMap M hw ϖ_w X m) ≫
        DerivedCategory.Q.map (filteredLubinTateMulH M hw ϖ_w X m)) := by
      rw [← Functor.map_comp, he]
      exact hpow (m + 1)
    exact IsIso.of_isIso_comp_left (DerivedCategory.Q.map (lubinTateFromZeroMap M hw ϖ_w X m)) _
  have hsteps (m : ℕ) : IsIso (DerivedCategory.Q.map ((resV.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (gradedLubinTateMulH M hw ϖ_w X m))) := by
    have hcone : IsIso (DerivedCategory.Q.map (gradedLubinTateMulH M hw ϖ_w X m)) :=
      gradedConeMap_isIso _ _ _ _ (gradedLubinTateMulH_sq M hw ϖ_w X m) (hmulIso (m + 1)) (hmulIso m)
    have : QuasiIso (gradedLubinTateMulH M hw ϖ_w X m) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hcone
    infer_instance
  have hbaseDisc : Nonempty (DerivedCategory.Q.obj
      (derivedElemStage t₂ (lubinTateComplex M hw ϖ_w X) 0) ≅
        DerivedCategory.Q.obj (gradedLubinTatePiece M hw ϖ_w X 0)) := by
    have hh := derivedCone_iso_of_square
      (t₂ • 𝟙 (lubinTateComplex M hw ϖ_w X)) (filteredLubinTateStep M hw ϖ_w X 0)
      (asIso (DerivedCategory.Q.map (lubinTateFromZeroMap M hw ϖ_w X 1)))
      (asIso (DerivedCategory.Q.map (lubinTateFromZeroMap M hw ϖ_w X 0))) hcompat.symm
    simp only [derivedElemStage, Nat.zero_add, pow_one, gradedLubinTatePiece]
    exact hh
  let D := resV.mapDerivedCategory
  let eF := resV.mapDerivedCategoryFactors
  have hbase := (completedRamifiedCris_iso_specialFibre M hw ϖ_w hϖ X).some
  let e := (eF.app _).symm ≪≫ D.mapIso hbaseDisc.some.symm ≪≫ eF.app _ ≪≫ hbase.symm
  exact graded_pieces_of_restricted_base_and_steps M hw ϖ_w X ⟨e⟩ hsteps

end HFiltration

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

attribute [local instance] HasDerivedCategory.standard

/-- Joint-hypothesis non-vacuity and non-triviality witness for §III.4.2.4.3: over `F = H = ℚ` at
any rational prime `p`, we jointly construct the canonical multiplicative model `M`, a place `v`
with `w = v`, uniformizer `ϖ_w ∈ ℤ_p`, smooth affine line `X = Spec (𝓞 ℚ)[x]` with a surjective
presentation `u : Unit → (𝓞 ℚ)[x]`, and non-zero graded generators `h̄^m ∈ V h̄^m` satisfying
`hBarPowStep v m (h̄^m) = h̄^{m+1}`. The structure sheaf satisfies affine deformation descent
on the identity chart of this line. -/
theorem deformedDeRhamFiltration_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (hw : v.asIdeal.LiesOver v.asIdeal)
      (ϖ_w : v.adicCompletionIntegers ℚ) (R : (smoothBAlgebras ℚ).FullSubcategory)
      (X : (smoothBSchemes ℚ).FullSubcategory) (u : Unit → R.obj),
      Irreducible ϖ_w ∧
      M.divisionFactor v 1 = ∑ k ∈ Finset.range p, (1 - PowerSeries.X) ^ k ∧
      Function.Surjective (presentationMap ℚ u) ∧
      (∀ m : ℕ, hBarPow v m ≠ 0) ∧
      (∀ m : ℕ, hBarPowStep v m (hBarPow v m) = hBarPow v (m + 1)) ∧
      X.obj = (specBFunctor ℚ).obj (op R) ∧
      Nonempty (R.obj ≃ₐ[𝓞 ℚ] MvPolynomial Unit (𝓞 ℚ)) ∧
      HasAffineDeformationDescent M X
        (MorphismProperty.Over.mk ⊤ (𝟙 X.obj.left) inferInstance)
        (deformationStructureSheaf M X) ∧
      Nonempty (formalSiteFibre v X) ∧
      Nonempty (Resolutions (Sheaf (deformationSiteTopology M X)
        (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 ℚ)))))) ∧
      Nonempty (KResolutions (Sheaf (formalSiteFibre v X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (PowerSeries (v.adicCompletionIntegers ℚ)))))) ∧
      𝟙 (DerivedCategory.Q.obj (lubinTateComplex M hw ϖ_w X)) ≠ 0 ∧
      AlgebraicGeometry.Smooth X.obj.hom := by sorry

end NonVacuityWitness

end Masullo.ADIII
