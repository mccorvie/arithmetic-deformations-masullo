module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Connected

/-! Complete III.4.2.3.4, pp. 318–319. Evaluation on the identity thickening. -/

public section

noncomputable section

namespace Masullo.ADIII.RamifiedCrisCrystal

open NumberField CategoryTheory Limits Opposite AlgebraicGeometry

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {X : Over (specB H)}

private theorem dpow_zero_of_pos {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {I : Ideal R} (δ : RamifiedDividedPowers M I) {n : ℕ} (hn : n ≠ 0) : δ.dpow n 0 = 0 := by
  have h := δ.dpow_mul (n := n) (a := 0) (x := 0) I.zero_mem
  rwa [zero_mul, zero_pow hn, zero_mul] at h

/-- A lift to X induces a crystalline map to the identity thickening. -/
def homToIdentity (Z : RamifiedCrisObj M X) (q : Z.T ⟶ X)
    (hq : Z.i ≫ q.left = Z.U.hom) : Z ⟶ trivialRamifiedCrisObj M X where
  u := MorphismProperty.Over.homMk Z.U.hom (Category.comp_id _)
  t := q
  comm := hq.trans (Category.comp_id _).symm
  dp_compat V := by
    let : Algebra (𝓞 H) Γ((trivialRamifiedCrisObj M X).T.left, V) := (overSpecBAlgMap V).toAlgebra
    let : Algebra (𝓞 H) Γ(Z.T.left, q.left ⁻¹ᵁ V) := (overSpecBAlgMap (q.left ⁻¹ᵁ V)).toAlgebra
    have hI : RingHom.ker ((trivialRamifiedCrisObj M X).i.app V).hom = ⊥ :=
      scheme_id_ker_eq_bot X.left V
    refine ⟨by rw [hI, Ideal.map_bot]; exact bot_le, fun n x hx ↦ ?_⟩
    have hx0 : x = 0 := Ideal.mem_bot.mp (hI ▸ hx)
    subst x
    rw [map_zero]
    by_cases hn : n = 0
    · subst n
      rw [(trivialRamifiedCrisObj M X).dpow V |>.dpow_zero (Ideal.zero_mem _), map_one]
      exact ((Z.dpow (q.left ⁻¹ᵁ V)).dpow_zero (Ideal.zero_mem _)).symm
    · have hz := dpow_zero_of_pos M (Z.dpow (q.left ⁻¹ᵁ V)) hn
      rw [dpow_zero_of_pos M _ hn, map_zero]
      exact hz.symm

/-- The underlying map of a lift to the identity thickening. -/
theorem homToIdentity_t (Z : RamifiedCrisObj M X) (q : Z.T ⟶ X)
    (hq : Z.i ≫ q.left = Z.U.hom) : (homToIdentity M Z q hq).t = q := by rfl

/-- The identity thickening satisfies every positive factorial bound on every open. -/
theorem identity_bound (r : ℕ) :
    let O := trivialRamifiedCrisObj M X
    ∀ V : O.T.left.Opens,
      letI : Algebra (𝓞 H) Γ(O.T.left, V) := (overSpecBAlgMap V).toAlgebra
      (O.dpow V).factorialFiltration (r+1) = ⊥ := by
  intro O V
  let : Algebra (𝓞 H) Γ(O.T.left, V) := (overSpecBAlgMap V).toAlgebra
  have hI : RingHom.ker (O.i.app V).hom = ⊥ := scheme_id_ker_eq_bot X.left V
  rw [RamifiedDividedPowers.factorialFiltration, RamifiedDividedPowers.dpFiltration,
    Ideal.span_mul_span, Ideal.span_eq_bot]
  rintro _ ⟨_, rfl, _, ⟨k, x, n, hx, hn, rfl⟩, rfl⟩
  have hp : ∃ i : Fin k, n i ≠ 0 := by
    by_contra! hz
    rw [Finset.sum_eq_zero (fun i _ ↦ hz i)] at hn
    exact Nat.not_succ_le_zero _ hn
  obtain ⟨i, hi⟩ := hp
  have hxi : x i = 0 := Ideal.mem_bot.mp (hI ▸ hx i)
  have hzi : (O.dpow V).dpow (n i) (x i) = 0 := by
    rw [hxi]
    exact dpow_zero_of_pos M _ hi
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hzi]
  exact mul_zero _

section IdentityScalars

variable (R : Type) [CommRing R] [Algebra (𝓞 H) R]
local notation "Xr" => (Over.mk (Scheme.Spec.map
  (op (CommRingCat.ofHom (algebraMap (𝓞 H) R)))) : Over (specB H))
local notation "O" => trivialRamifiedCrisObj M Xr

/-- On the identity thickening of an affine, the base action factors through
the usual identification of the algebra with the global sections. -/
theorem identity_scalar (C : RamifiedCrisCrystal M Xr)
    (b : 𝓞 H) (x : C.sheaf.obj.obj (op O)) :
    (C.modStruct O).smul ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (algebraMap (𝓞 H) R b)) x =
      ULift.up.{1} b • x := by
  let : Algebra (ULift.{1} (𝓞 H)) Γ((O).T.left, ⊤) :=
    ((overSpecBAlgMap (T := (O).T) ⊤).comp (ULift.ringEquiv (R := 𝓞 H)).toRingHom).toAlgebra
  let := C.modStruct O
  have := C.scalarTower O
  have h : (Scheme.ΓSpecIso (CommRingCat.of R)).inv (algebraMap (𝓞 H) R b) =
      overSpecBAlgMap (T := (O).T) ⊤ b := by
    have hs : (O).T.hom.appLE ⊤ ⊤ (by simp) = (O).T.hom.appTop :=
      Scheme.Hom.appLE_eq_app _ (U := ⊤)
    rw [overSpecBAlgMap, hs]
    exact ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap (𝓞 H) R))) b
  rw [h]
  exact IsScalarTower.algebraMap_smul Γ((O).T.left, ⊤) (ULift.up.{1} b) x

end IdentityScalars

section ConstantEvaluation

/-- For a constant system of vertex values, the identification with the
degree-zero limit intertwines every projected section with its vertex map. -/
theorem constant_vertex_limit {B : Type} [CommRing B]
    (T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} B)) ℕ)
    (V : ℕᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} B)) (W : ModuleCat.{1} (ULift.{1} B))
    (e : T ⋙ HomologicalComplex.eval _ _ 0 ≅ V)
    (v : (Functor.const ℕᵒᵖ).obj W ≅ V) :
    let res := ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := B)).symm.toRingHom
    ∃ E : res.obj ((lim.obj T).X 0) ≃ₗ[B] res.obj W,
      ∀ i x, e.hom.app i ((limit.π T i).f 0 x) = v.hom.app i (E x) := by
  intro res
  let L := (IsLimit.postcomposeHomEquiv e _).symm (isLimitOfPreserves
    (HomologicalComplex.eval (ModuleCat.{1} (ULift.{1} B)) (ComplexShape.up ℕ) 0)
    (limit.isLimit T))
  let L' := (IsLimit.postcomposeHomEquiv v _).symm (isLimitConstCone ℕᵒᵖ W)
  let i : (limit T).X 0 ≅ W := L.conePointUniqueUpToIso L'
  refine ⟨(res.mapIso i).toLinearEquiv, fun j x ↦ ?_⟩
  have h : i.hom ≫ 𝟙 W ≫ v.hom.app j = (limit.π T j).f 0 ≫ e.hom.app j :=
    L.conePointUniqueUpToIso_hom_comp L' j
  rw [Category.id_comp] at h
  exact ConcreteCategory.congr_hom h.symm x

end ConstantEvaluation

section LimitSections

/-- A termwise additive identification of crystal values with section rings
commuting with transition maps and base scalars gives a linear identification
of the degree-zero limit with the limit of the rings. -/
theorem limit_sections_equiv {B : Type} [CommRing B]
    (R : ℕᵒᵖ ⥤ CommRingCat.{0}) (V : ℕᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} B))
    (T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} B)) ℕ)
    (e : T ⋙ HomologicalComplex.eval _ _ 0 ≅ V)
    (alg : B →+* ↥(limit R)) (u : ∀ i, V.obj i ≃+ R.obj i)
    (hb : ∀ i (b : B) (x : V.obj i),
      u i (ULift.up.{1} b • x) = limit.π R i (alg b) * u i x)
    (hu : ∀ {i j} (f : i ⟶ j) (x : V.obj i), u j (V.map f x) = R.map f (u i x)) :
    letI : Algebra B ↥(limit R) := alg.toAlgebra
    let res := ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := B)).symm.toRingHom
    ∃ g : ↥(limit R) ≃ₗ[B] res.obj ((limit T).X 0),
      ∀ i x, u i (e.hom.app i ((limit.π T i).f 0 (g x))) = limit.π R i x := by
  intro res
  let : Algebra B ↥(limit R) := alg.toAlgebra
  let N := res.obj ((limit T).X 0)
  let p (i) := (limit.π T i).f 0 ≫ e.hom.app i
  have hp {i j} (f : i ⟶ j) (x : N) : V.map f (p i x) = p j x := by
    have hw : p i ≫ V.map f = p j := by
      dsimp only [p]
      rw [Category.assoc, ← e.hom.naturality, ← Category.assoc]
      exact congrArg (fun g ↦ g.f 0 ≫ e.hom.app j) (limit.w T f)
    exact ConcreteCategory.congr_hom hw x
  have ex (x : N) : ∃! a : ↥(limit R), ∀ i, limit.π R i a = u i (p i x) := by
    let L := isLimitOfPreserves (forget CommRingCat.{0}) (limit.isLimit R)
    apply (Types.isLimit_iff _).mp ⟨L⟩ (fun i ↦ u i (p i x))
    intro i j f
    exact (hu f (p i x)).symm.trans (congrArg (u j) (hp f x))
  let a (x : N) := (ex x).exists.choose
  have ha (i) (x : N) : limit.π R i (a x) = u i (p i x) := (ex x).exists.choose_spec i
  have families (y : ∀ j, V.obj j) (hy : ∀ {i j} (f : i ⟶ j), V.map f (y i) = y j) :
      ∃! x : (limit T).X 0, ∀ j, p j x = y j := by
    let E := HomologicalComplex.eval (ModuleCat.{1} (ULift.{1} B)) (ComplexShape.up ℕ) 0
    let L := (IsLimit.postcomposeHomEquiv e _).symm (isLimitOfPreserves E (limit.isLimit T))
    let h := isLimitOfPreserves (forget (ModuleCat.{1} (ULift.{1} B))) L
    exact (Types.isLimit_iff _).mp ⟨h⟩ y (fun f ↦ hy f)
  have inj : Function.Injective a := by
    intro x y h
    apply (families (fun i ↦ p i y) (fun f ↦ hp f y)).unique _ (fun _ ↦ rfl)
    intro i
    apply (u i).injective
    exact (ha i x).symm.trans ((congrArg (limit.π R i) h).trans (ha i y))
  have surj : Function.Surjective a := by
    intro z
    let y (i) := (u i).symm (limit.π R i z)
    have hy (i) : u i (y i) = limit.π R i z := (u i).apply_symm_apply _
    have hw {i j} (f : i ⟶ j) : V.map f (y i) = y j := by
      apply (u j).injective
      rw [hu, hy, hy]
      exact ConcreteCategory.congr_hom (limit.w R f) z
    obtain ⟨x, hx, _⟩ := families y hw
    refine ⟨x, Concrete.limit_ext R _ _ ?_⟩
    intro i
    exact (ha i x).trans ((congrArg (u i) (hx i)).trans (hy i))
  let g : N ≃ₗ[B] ↥(limit R) :=
    { Equiv.ofBijective a ⟨inj, surj⟩ with
      map_add' := by
        intro x y
        apply Concrete.limit_ext R
        intro i
        change limit.π R i (a (x + y)) = limit.π R i (a x + a y)
        rw [ha, map_add, ha, ha]
        exact (congrArg (u i) (map_add (p i).hom (show (limit T).X 0 from x)
          (show (limit T).X 0 from y))).trans (map_add (u i) _ _)
      map_smul' := by
        intro b x
        apply Concrete.limit_ext R
        intro i
        change limit.π R i (a (b • x)) = limit.π R i (alg b * a x)
        rw [ha, map_mul, ha]
        exact (congrArg (u i) (_root_.map_smul (p i).hom (ULift.up.{1} b)
          (show (limit T).X 0 from x))).trans (hb i b _) }
  refine ⟨g.symm, fun i x ↦ (ha i _).symm.trans ?_⟩
  exact congrArg (limit.π R i) (g.apply_symm_apply x)

/-- A termwise additive identification of crystal values with section rings
commuting with transition maps and base scalars gives a linear identification
of the degree-zero limit with the limit of the rings. -/
theorem limit_sections_iso {B : Type} [CommRing B]
    (R : ℕᵒᵖ ⥤ CommRingCat.{0}) (V : ℕᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} B))
    (T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} B)) ℕ)
    (e : T ⋙ HomologicalComplex.eval _ _ 0 ≅ V)
    (alg : B →+* ↥(limit R)) (u : ∀ i, V.obj i ≃+ R.obj i)
    (hb : ∀ i (b : B) (x : V.obj i),
      u i (ULift.up.{1} b • x) = limit.π R i (alg b) * u i x)
    (hu : ∀ {i j} (f : i ⟶ j) (x : V.obj i), u j (V.map f x) = R.map f (u i x)) :
    letI : Algebra B ↥(limit R) := alg.toAlgebra
    let res := ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := B)).symm.toRingHom
    Nonempty ((ModuleCat.uliftFunctor.{1, 0} B).obj (ModuleCat.of B ↥(limit R)) ≅
      res.obj ((limit T).X 0)) := by
  intro res
  let : Algebra B ↥(limit R) := alg.toAlgebra
  obtain ⟨g, _⟩ := limit_sections_equiv R V T e alg u hb hu
  exact ⟨(ULift.moduleEquiv.trans g).toModuleIso⟩

end LimitSections

end Masullo.ADIII.RamifiedCrisCrystal
