module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Yoneda

/-! # The composition product and the product of cochains

Complete, Theorem II.2.3.2.1, pp. 166–167. We define the composition product on the cohomology of
the global sections of an injective resolution of the unit by presheaves of `F`-modules, show that
it does not depend on choices, and compare it with the product of cochains on chains of objects.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open FactorialNerve FactorialNerve.Chains
open scoped Simplicial

universe u

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfShape
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts scalarsDown_additive

variable {B : Type u} [CommRing B] {C : Type (u + 1)} [Category.{u} C]
variable {F : Cᵒᵖ ⥤ CommAlgCat.{u} B}

namespace ModuleResolution

section Product

variable (M : ModuleResolution F)

/-- The components of a global cocycle are cocycles. -/
theorem component_closed {n : ℕ} (x : globalSections (M.complex.X n))
    (hx : (M.sections.d n (n + 1)).hom x = 0) (W : Cᵒᵖ) :
    ((M.complex.d n (n + 1)).app W).hom (component x W) = 0 :=
  (M.component_d (m := n + 1) x W).symm.trans ((congrArg (fun t : globalSections
    (M.complex.X (n + 1)) => component t W) hx).trans (component_zero W))

private theorem sign_sign {G : Type*} [AddCommGroup G] (i : ℕ) (x : G) :
    (-1 : ℤ) ^ i • (-1 : ℤ) ^ i • x = x := by
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

/-- The maps `ψₚ : Mᵖ → Mⁱ⁺ᵖ` are linear over `F`, commute with the differentials up to the sign
`(-1)ⁱ`, and carry `1` to `ξ`. -/
structure IsMultiplication {i : ℕ} (ξ : globalSections (M.complex.X i))
    (ψ : ∀ p, M.complex.X p ⟶ M.complex.X (i + p)) : Prop where
  one : ∀ W, ((ψ 0).app W).hom ((M.unit.app W).hom (unitSection W)) = component ξ W
  comm : ∀ p, ψ p ≫ M.signedDifferential i p = M.complex.d p (p + 1) ≫ ψ (p + 1)

/-- Every cocycle is given by a family of linear maps. -/
theorem exists_isMultiplication {i : ℕ} (ξ : globalSections (M.complex.X i))
    (hξ : (M.sections.d i (i + 1)).hom ξ = 0) : ∃ ψ, M.IsMultiplication ξ ψ := by
  obtain ⟨f, hf⟩ := exists_unit_hom ξ
  obtain ⟨ψ, h₀, h⟩ := M.resolves.exists_extension (N := fun p => M.complex.X (i + p))
    (fun p => M.injective (i + p)) (M.signedDifferential_d i) f (unit_hom_ext fun W => by
      refine (M.signedDifferential_apply i 0 W _).trans ?_
      have h₁ : ((M.complex.d i (i + 1)).app W).hom ((f.app W).hom (unitSection W)) = 0 := by
        rw [hf]
        exact M.component_closed ξ hξ W
      exact (congrArg ((-1 : ℤ) ^ i • ·) h₁).trans (smul_zero _))
  exact ⟨ψ, fun W => (congrArg (fun t => (PresheafOfModules.Hom.app t W).hom (unitSection W))
    h₀).trans (hf W), h⟩

variable {M} {i j : ℕ} {ξ ξ' : globalSections (M.complex.X i)}
  {ψ ψ' : ∀ p, M.complex.X p ⟶ M.complex.X (i + p)} {η η' : globalSections (M.complex.X j)}

theorem IsMultiplication.d_apply (h : M.IsMultiplication ξ ψ) (η : globalSections (M.complex.X j)) :
    (M.sections.d (i + j) (i + j + 1)).hom ((globalMap (ψ j)).hom η) =
      (-1 : ℤ) ^ i • (globalMap (ψ (j + 1))).hom ((M.sections.d j (j + 1)).hom η) := by
  refine component_ext fun W => ?_
  have h₁ := congrArg (fun t => (PresheafOfModules.Hom.app t W).hom (component η W)) (h.comm j)
  have h₂ := (M.signedDifferential_apply i j W (((ψ j).app W).hom (component η W))).symm.trans h₁
  refine (M.component_d (m := i + j + 1) _ W).trans ?_
  rw [component_globalMap]
  refine Eq.trans ?_ (component_zsmul _ _ W).symm
  refine Eq.trans ?_ (congrArg ((-1 : ℤ) ^ i • ·) (component_globalMap (ψ (j + 1)) _ W).symm)
  refine Eq.trans ?_ (congrArg (fun t => (-1 : ℤ) ^ i • ((ψ (j + 1)).app W).hom t)
    (M.component_d (m := j + 1) η W).symm)
  refine Eq.trans ?_ (congrArg ((-1 : ℤ) ^ i • ·) h₂)
  exact (sign_sign i _).symm

/-- The product of two cocycles is a cocycle. -/
theorem IsMultiplication.closed (h : M.IsMultiplication ξ ψ)
    (hη : (M.sections.d j (j + 1)).hom η = 0) :
    (M.sections.d (i + j) (i + j + 1)).hom ((globalMap (ψ j)).hom η) = 0 := by
  rw [h.d_apply, hη]
  exact (congrArg ((-1 : ℤ) ^ i • ·) (map_zero _)).trans (smul_zero _)

/-- Multiplication by a cocycle preserves coboundaries. -/
theorem IsMultiplication.isCoboundary (h : M.IsMultiplication ξ ψ)
    (hη : IsCoboundary M.sections (n := j) η) :
    IsCoboundary M.sections (n := i + j) ((globalMap (ψ j)).hom η) := by
  cases j with
  | zero =>
    have : η = 0 := isCoboundary_zero_iff.1 hη
    rw [this, map_zero]
    exact ⟨0, map_zero _⟩
  | succ n =>
    obtain ⟨κ, rfl⟩ := isCoboundary_succ_iff.1 hη
    have h₁ := congrArg ((-1 : ℤ) ^ i • ·) (h.d_apply (j := n) κ)
    have h₂ : (globalMap (ψ (n + 1))).hom ((M.sections.d n (n + 1)).hom κ) =
        (-1 : ℤ) ^ i • (M.sections.d (i + n) (i + n + 1)).hom ((globalMap (ψ n)).hom κ) := by
      exact (h₁.trans (sign_sign i _)).symm
    exact h₂ ▸ (isCoboundary_succ (K := M.sections) (n := i + n) _).zsmul _

/-- The class of the product depends only on the classes of the factors. -/
theorem IsMultiplication.sub (h : M.IsMultiplication ξ ψ) (h' : M.IsMultiplication ξ' ψ')
    (hξ : IsCoboundary M.sections (n := i) (ξ - ξ'))
    (hη : IsCoboundary M.sections (n := j) (η - η'))
    (hc : (M.sections.d j (j + 1)).hom η = 0) :
    IsCoboundary M.sections (n := i + j)
      ((globalMap (ψ j)).hom η - (globalMap (ψ' j)).hom η') := by
  have h₁ : IsCoboundary M.sections (n := i + j)
      ((globalMap (ψ j)).hom η - (globalMap (ψ' j)).hom η) := by
    refine M.isCoboundary_of_linear M.resolves (fun p => ψ p - ψ' p) (fun p => ?_) (ξ - ξ') hξ
      (fun W => ?_) (component η) (component_map η) (fun W => ?_) _ fun W => ?_
    · rw [Preadditive.sub_comp, h.comm, h'.comm, Preadditive.comp_sub]
    · rw [component_sub, ← h.one, ← h'.one]
      rfl
    · exact M.component_closed η hc W
    · rw [component_sub, component_globalMap, component_globalMap]
      rfl
  have h₂ := h'.isCoboundary hη
  have e : ((globalMap (ψ j)).hom η - (globalMap (ψ' j)).hom η) + (globalMap (ψ' j)).hom (η - η') =
      (globalMap (ψ j)).hom η - (globalMap (ψ' j)).hom η' := by
    rw [map_sub, sub_add_sub_cancel]
  exact e ▸ h₁.add h₂

variable (M) in
/-- The class of a composition product exists. -/
theorem exists_product (i j : ℕ) (α : (cohomologyAt i).obj (representedBy.obj M.sections))
    (β : (cohomologyAt j).obj (representedBy.obj M.sections)) :
    ∃ γ : (cohomologyAt (i + j)).obj (representedBy.obj M.sections),
      ∀ (ξ : globalSections (M.complex.X i)) ψ (η : globalSections (M.complex.X j)),
        HasClass M.sections (n := i) ξ α → M.IsMultiplication ξ ψ →
          HasClass M.sections (n := j) η β →
            HasClass M.sections (n := i + j) ((globalMap (ψ j)).hom η) γ := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_hasClass M.sections α
  obtain ⟨η₀, hη₀⟩ := exists_hasClass M.sections β
  obtain ⟨ψ₀, hψ₀⟩ := M.exists_isMultiplication ξ₀ (closed_of_hasClass hξ₀)
  obtain ⟨γ, hγ⟩ := exists_class (K := M.sections) _ (hψ₀.closed (closed_of_hasClass hη₀))
  refine ⟨γ, fun ξ ψ η hξ hψ hη => hasClass_of_sub hγ (hψ.closed (closed_of_hasClass hη)) ?_⟩
  exact hψ₀.sub hψ ((class_eq_iff hξ₀ hξ).1 rfl) ((class_eq_iff hη₀ hη).1 rfl)
    (closed_of_hasClass hη₀)

variable (M) in
/-- The composition product on the cohomology of the global sections of an injective resolution of
the unit by modules. -/
@[expose] def cup : CohomologyProduct (representedBy.obj M.sections) := fun i j α β =>
  (M.exists_product i j α β).choose

/-- The composition product is computed by all representing cocycles and all families of linear
maps. -/
theorem hasClass_cup {α : (cohomologyAt i).obj (representedBy.obj M.sections)}
    {β : (cohomologyAt j).obj (representedBy.obj M.sections)}
    (hξ : HasClass M.sections (n := i) ξ α) (hψ : M.IsMultiplication ξ ψ)
    (hη : HasClass M.sections (n := j) η β) :
    HasClass M.sections (n := i + j) ((globalMap (ψ j)).hom η) (M.cup i j α β) :=
  (M.exists_product i j α β).choose_spec ξ ψ η hξ hψ hη

end Product

section Independence

variable {M M' : ModuleResolution F}

/-- A map of complexes of modules on global sections. -/
@[expose] def sectionsMapOf (ρ : M.complex ⟶ M'.complex) : M.sections ⟶ M'.sections :=
  ((scalarsDown F ⋙ lim).mapHomologicalComplex (.up ℕ)).map ρ

theorem sectionsMapOf_f (ρ : M.complex ⟶ M'.complex) (n : ℕ) :
    (sectionsMapOf ρ).f n = globalMap (ρ.f n) := by rfl

/-- Two injective resolutions of the unit are related by a map under the unit. -/
theorem exists_map (M M' : ModuleResolution F) :
    ∃ ρ : M.complex ⟶ M'.complex, M.unit ≫ ρ.f 0 = M'.unit := by
  obtain ⟨ρ, h₀, h⟩ := M.resolves.exists_extension M'.injective
    (fun n => M'.complex.d_comp_d _ _ _) M'.unit M'.unit_d
  exact ⟨CochainComplex.ofHom ρ fun n => (h n).symm, h₀⟩

/-- The composition product is preserved by maps of resolutions of the unit. -/
theorem preservesCup_map (ρ : M.complex ⟶ M'.complex) (hρ : M.unit ≫ ρ.f 0 = M'.unit) :
    PreservesCup (representedBy.map (sectionsMapOf ρ)) M.cup M'.cup := by
  intro i j α β
  obtain ⟨ξ, hξ⟩ := exists_hasClass M.sections α
  obtain ⟨η, hη⟩ := exists_hasClass M.sections β
  obtain ⟨ψ, hψ⟩ := M.exists_isMultiplication ξ (closed_of_hasClass hξ)
  have hξ' := map_hasClass (sectionsMapOf ρ) hξ
  have hη' := map_hasClass (sectionsMapOf ρ) hη
  obtain ⟨ψ', hψ'⟩ := M'.exists_isMultiplication ((globalMap (ρ.f i)).hom ξ)
    (closed_of_hasClass hξ')
  have h₁ := map_hasClass (sectionsMapOf ρ) (hasClass_cup hξ hψ hη)
  have h₂ := hasClass_cup (M := M') hξ' hψ' hη'
  refine (class_eq_iff h₁ h₂).2 ?_
  refine M'.isCoboundary_of_linear M.resolves (fun p => ψ p ≫ ρ.f (i + p) - ρ.f p ≫ ψ' p)
    (fun p => ?_) 0 ⟨0, map_zero _⟩ (fun W => ?_) (component η) (component_map η) (fun W => ?_) _
      fun W => ?_
  · have e₁ : ρ.f (i + p) ≫ M'.signedDifferential i p =
        M.signedDifferential i p ≫ ρ.f (i + (p + 1)) := by
      rw [signedDifferential, signedDifferential, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
      exact congrArg ((-1 : ℤ) ^ i • ·) (ρ.comm _ _)
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.assoc, e₁, hψ'.comm,
      ← Category.assoc, hψ.comm, ← Category.assoc, ρ.comm, Category.assoc, Category.assoc]
  · have e₁ : ((ρ.f 0).app W).hom ((M.unit.app W).hom (unitSection W)) =
        (M'.unit.app W).hom (unitSection W) :=
      congrArg (fun t => (PresheafOfModules.Hom.app t W).hom (unitSection W)) hρ
    refine (congrArg₂ (· - ·) ((congrArg ((ρ.f i).app W).hom (hψ.one W)))
      ((congrArg ((ψ' 0).app W).hom e₁).trans (hψ'.one W))).trans ?_
    refine (congrArg (_ - ·) (component_globalMap (ρ.f i) ξ W)).trans ?_
    exact (sub_self _).trans (component_zero W).symm
  · exact M.component_closed η (closed_of_hasClass hη) W
  · refine (component_sub (N := M'.complex.X (i + j)) _ _ W).trans (congrArg₂ (· - ·) ?_ ?_)
    · exact (component_globalMap (ρ.f (i + j)) _ W).trans
        (congrArg _ (component_globalMap (ψ j) η W))
    · exact (component_globalMap (ψ' j) _ W).trans
        (congrArg _ (component_globalMap (ρ.f j) η W))

end Independence

section Cochains

variable (M : ModuleResolution F)

/-- The local chains map to every injective resolution of the unit by modules. -/
theorem exists_chains : ∃ φ : ∀ n, chainModules F n ⟶ M.complex.X n,
    chainAugmentation F ≫ φ 0 = M.unit ∧
      ∀ n, φ n ≫ M.complex.d n (n + 1) = chainDifferential F n ≫ φ (n + 1) :=
  (chain_resolves F).exists_extension M.injective (fun _ => M.complex.d_comp_d _ _ _) M.unit M.unit_d

/-- The chosen linear map from the local chains to the resolution. -/
@[expose] def chainsTo (n : ℕ) : chainModules F n ⟶ M.complex.X n := M.exists_chains.choose n

theorem chainsTo_zero : chainAugmentation F ≫ M.chainsTo 0 = M.unit :=
  M.exists_chains.choose_spec.1

theorem chainsTo_d (n : ℕ) : M.chainsTo n ≫ M.complex.d n (n + 1) =
    chainDifferential F n ≫ M.chainsTo (n + 1) := M.exists_chains.choose_spec.2 n

/-- The complex of diagrams of `B`-modules underlying the resolution. -/
@[expose] def diagrams : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{u + 1} B) ℕ :=
  ((scalarsDown F).mapHomologicalComplex (.up ℕ)).obj M.complex

/-- The chosen map as a map of complexes of diagrams of `B`-modules. -/
@[expose] def chainsMap : resolution F ⟶ M.diagrams where
  f n := chainDown (M.chainsTo n)
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    exact NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun x =>
      congrArg (fun t => (PresheafOfModules.Hom.app t W).hom x) (M.chainsTo_d n)))

theorem chainsMap_zero : augmentation F ≫ M.chainsMap.f 0 = unitDown M.unit :=
  NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg (fun t => (PresheafOfModules.Hom.app t W).hom x) M.chainsTo_zero))

/-- The map from the cochains on all chains to the global sections of the resolution. -/
@[expose] def fromCochains : algebraCochains.obj (chains F) ⟶ M.sections :=
  evaluate (M.chainsMap)

theorem component_fromCochains (n : ℕ) (x : (chains F).obj ⦋n⦌) (W : Cᵒᵖ) :
    component (N := M.complex.X n) ((M.fromCochains.f n).hom x) W =
      ((M.chainsTo n).app W).hom (((spread F W).app ⦋n⦌).hom x) :=
  evaluate_π M.chainsMap n x W

/-- The product of cochains on chains is carried to the composition product. -/
theorem preservesCup_fromCochains :
    PreservesCup (representedBy.map M.fromCochains) (alternatingProduct (chains F)).cup M.cup := by
  intro i j α β
  obtain ⟨a, ha⟩ := exists_hasClass _ α
  obtain ⟨b, hb⟩ := exists_hasClass _ β
  have ha' := map_hasClass M.fromCochains ha
  have hb' := map_hasClass M.fromCochains hb
  obtain ⟨ψ, hψ⟩ := M.exists_isMultiplication ((M.fromCochains.f i).hom a) (closed_of_hasClass ha')
  have h₁ := map_hasClass M.fromCochains ((alternatingProduct (chains F)).hasClass_cup ha hb)
  have h₂ := hasClass_cup (M := M) ha' hψ hb'
  refine ((class_eq_iff h₂ h₁).2 ?_).symm
  have ha₀ : ((algebraCochains.obj (chains F)).d i (i + 1)).hom a = 0 := closed_of_hasClass ha
  refine M.isCoboundary_of_linear (chain_resolves F)
    (fun p => M.chainsTo p ≫ ψ p - multiply a p ≫ M.chainsTo (i + p))
    (fun p => ?_) 0 ⟨0, map_zero _⟩ (fun W => ?_) (fun W => ((spread F W).app ⦋j⦌).hom b)
      (fun _ => rfl) (fun W => ?_) _ fun W => ?_
  · have e₁ : M.chainsTo (i + p) ≫ M.signedDifferential i p =
        (-1 : ℤ) ^ i • (chainDifferential F (i + p) ≫ M.chainsTo (i + (p + 1))) := by
      rw [signedDifferential, Preadditive.comp_zsmul]
      exact congrArg ((-1 : ℤ) ^ i • ·) (M.chainsTo_d (i + p))
    have e₂ : multiply a p ≫ ((-1 : ℤ) ^ i •
        (chainDifferential F (i + p) ≫ M.chainsTo (i + (p + 1)))) =
          chainDifferential F p ≫ multiply a (p + 1) ≫ M.chainsTo (i + (p + 1)) := by
      rw [Preadditive.comp_zsmul, ← Category.assoc, multiply_d a ha₀, Preadditive.comp_zsmul,
        Preadditive.zsmul_comp, sign_sign, Category.assoc]
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.assoc, e₁, e₂,
      hψ.comm, ← Category.assoc, M.chainsTo_d, Category.assoc]
  · have e₁ : ((M.chainsTo 0).app W).hom (((chainAugmentation F).app W).hom (unitSection W)) =
        (M.unit.app W).hom (unitSection W) :=
      congrArg (fun t => (PresheafOfModules.Hom.app t W).hom (unitSection W)) M.chainsTo_zero
    refine (congrArg₂ (· - ·) ((congrArg ((ψ 0).app W).hom e₁).trans (hψ.one W))
      (congrArg ((M.chainsTo i).app W).hom (multiply_one a W))).trans ?_
    refine (congrArg (· - _) (M.component_fromCochains i a W)).trans ?_
    exact (sub_self _).trans (component_zero W).symm
  · refine (ConcreteCategory.congr_hom
      ((algebraCochains.map (spread F W)).comm j (j + 1)) b).trans ?_
    exact (congrArg ((algebraCochains.map (spread F W)).f (j + 1)).hom
      (closed_of_hasClass hb)).trans (map_zero _)
  · refine (component_sub (N := M.complex.X (i + j)) _ _ W).trans (congrArg₂ (· - ·) ?_ ?_)
    · exact (component_globalMap (ψ j) _ W).trans
        (congrArg ((ψ j).app W).hom (M.component_fromCochains j b W))
    · refine (M.component_fromCochains (i + j) _ W).trans ?_
      exact congrArg ((M.chainsTo (i + j)).app W).hom (map_frontBack (spread F W) rfl a b)

end Cochains

end ModuleResolution

end Masullo.PartII.Chapter2.AffineCup
