module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Exactness of short complexes of complexes up to quasi-isomorphism

Paper: BMS Proposition 9.14, pp. 77–80. A sequence `B ⟶ Y ⟶ Z` of complexes with zero
composition is exact up to quasi-isomorphism when the cone of the first map is
quasi-isomorphic to `Z`. This is invariant under quasi-isomorphisms and can be tested on
the kernel and the image of the second map.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits DerivedCategory CochainComplex Pretriangulated

section Cone

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The canonical map from the cone of the first arrow to the third object is a
quasi-isomorphism. -/
@[expose] def ConeExact (S : ShortComplex (CochainComplex C ℤ)) : Prop :=
  QuasiIso (mappingCone.descShortComplex S)

theorem coneExact_of_shortExact {S : ShortComplex (CochainComplex C ℤ)} (h : S.ShortExact) :
    ConeExact S :=
  mappingCone.quasiIso_descShortComplex h

attribute [local instance] HasDerivedCategory.standard in
/-- The map on cones is a quasi-isomorphism when the first two maps are. -/
theorem cone_map_quasiIso {X₁ Y₁ X₂ Y₂ : CochainComplex C ℤ} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) (h : φ₁ ≫ b = a ≫ φ₂) (hb : QuasiIso b) :
    QuasiIso (mappingCone.map φ₁ φ₂ a b h) ↔ QuasiIso a := by
  let T := Q.mapTriangle.map (mappingCone.triangleMap φ₁ φ₂ a b h)
  have h₁ := mappingCone_triangle_distinguished φ₁
  have h₂ := mappingCone_triangle_distinguished φ₂
  have hb' : IsIso (Q.map b) := (isIso_Q_map_iff_quasiIso _ _).mpr hb
  constructor
  · intro hc
    have hc' : IsIso (Q.map (mappingCone.map φ₁ φ₂ a b h)) :=
      (isIso_Q_map_iff_quasiIso _ _).mpr hc
    exact (isIso_Q_map_iff_quasiIso _ _).mp (isIso₁_of_isIso₂₃ T h₁ h₂ hb' hc')
  · intro ha
    have ha' : IsIso (Q.map a) := (isIso_Q_map_iff_quasiIso _ _).mpr ha
    exact (isIso_Q_map_iff_quasiIso _ _).mp (isIso₃_of_isIso₁₂ T h₁ h₂ ha' hb')

/-- Exactness up to quasi-isomorphism is invariant under quasi-isomorphisms. -/
theorem coneExact_iff {S₁ S₂ : ShortComplex (CochainComplex C ℤ)} (f : S₁ ⟶ S₂)
    (h₁ : QuasiIso f.τ₁) (h₂ : QuasiIso f.τ₂) (h₃ : QuasiIso f.τ₃) :
    ConeExact S₁ ↔ ConeExact S₂ := by
  have hm := (cone_map_quasiIso S₁.f S₂.f f.τ₁ f.τ₂ f.comm₁₂.symm h₂).mpr h₁
  have e := mappingCone.map_descShortComplex S₁ S₂ f
  unfold ConeExact
  rw [← quasiIso_iff_comp_right _ f.τ₃, ← e, quasiIso_iff_comp_left]

/-- Compare a sequence with a short exact sequence having the same middle term. -/
theorem coneExact_factor {S T : ShortComplex (CochainComplex C ℤ)}
    (k : S.X₁ ⟶ T.X₁) (m : S.X₂ ⟶ T.X₂) (j : T.X₃ ⟶ S.X₃)
    (h₁ : S.f ≫ m = k ≫ T.f) (h₂ : m ≫ T.g ≫ j = S.g) :
    ConeExact S ↔ QuasiIso (mappingCone.map S.f T.f k m h₁ ≫
      mappingCone.descShortComplex T ≫ j) := by
  have e : mappingCone.map S.f T.f k m h₁ ≫ mappingCone.descShortComplex T ≫ j =
      mappingCone.descShortComplex S := by
    let U : ShortComplex (CochainComplex C ℤ) :=
      ShortComplex.mk T.f (T.g ≫ j) (by rw [← Category.assoc, T.zero, zero_comp])
    let a : S ⟶ U := { τ₁ := k, τ₂ := m, τ₃ := 𝟙 _, comm₁₂ := h₁.symm,
                       comm₂₃ := h₂.trans (Category.comp_id _).symm }
    let b : T ⟶ U := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := j,
                       comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm,
                       comm₂₃ := Category.id_comp _ }
    have ha := mappingCone.map_descShortComplex S U a
    have hb := mappingCone.map_descShortComplex T U b
    have hi : mappingCone.map T.f U.f b.τ₁ b.τ₂ b.comm₁₂.symm = 𝟙 _ := mappingCone.map_id T.f
    rw [hi, Category.id_comp] at hb
    rw [← hb]
    exact ha.trans (Category.comp_id _)
  rw [e]
  rfl

/-- If the first term is quasi-isomorphic to the kernel, exactness is the comparison
of the image with the third term. -/
theorem coneExact_iff_right {S T : ShortComplex (CochainComplex C ℤ)} (hT : T.ShortExact)
    (k : S.X₁ ⟶ T.X₁) (m : S.X₂ ⟶ T.X₂) (j : T.X₃ ⟶ S.X₃) (hm : IsIso m)
    (h₁ : S.f ≫ m = k ≫ T.f) (h₂ : m ≫ T.g ≫ j = S.g) (hk : QuasiIso k) :
    ConeExact S ↔ QuasiIso j := by
  have hd := mappingCone.quasiIso_descShortComplex hT
  have hc := (cone_map_quasiIso S.f T.f k m h₁ inferInstance).mpr hk
  rw [coneExact_factor k m j h₁ h₂, quasiIso_iff_comp_left, quasiIso_iff_comp_left]

/-- If the second map is surjective, exactness is the comparison of the first term with
the kernel. -/
theorem coneExact_iff_left {S T : ShortComplex (CochainComplex C ℤ)} (hT : T.ShortExact)
    (k : S.X₁ ⟶ T.X₁) (m : S.X₂ ⟶ T.X₂) (j : T.X₃ ⟶ S.X₃) (hm : IsIso m)
    (h₁ : S.f ≫ m = k ≫ T.f) (h₂ : m ≫ T.g ≫ j = S.g) (hj : QuasiIso j) :
    ConeExact S ↔ QuasiIso k := by
  have hd := mappingCone.quasiIso_descShortComplex hT
  rw [coneExact_factor k m j h₁ h₂, ← Category.assoc, quasiIso_iff_comp_right,
    quasiIso_iff_comp_right, cone_map_quasiIso _ _ _ _ _ inferInstance]

end Cone

section Modules

universe u

variable {A : Type u} [CommRing A]

attribute [local instance] HasDerivedCategory.standard in
/-- A complex vanishes in the derived category exactly when it is acyclic. -/
theorem isZero_Q_iff (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsZero (Q.obj K) ↔ K.Acyclic := by
  constructor
  · intro h i
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      (((homologyFunctor _ i).map_isZero h).of_iso ((homologyFunctorFactors _ i).app K).symm)
  · intro h
    let Z : CochainComplex (ModuleCat.{u} A) ℤ := kernel (𝟙 K)
    have hZ : IsZero Z := isZero_kernel_of_mono (𝟙 K)
    have hq : QuasiIso (0 : K ⟶ Z) := by
      rw [quasiIso_iff]
      intro i
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have h₁ := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (h i)
      have h₂ : IsZero (Z.homology i) :=
        (HomologicalComplex.homologyFunctor _ _ i).map_isZero hZ
      exact ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
    have := (isIso_Q_map_iff_quasiIso _ _).mpr hq
    exact (Q.map_isZero hZ).of_iso (asIso (Q.map (0 : K ⟶ Z)))

/-- Acyclicity of a complex of modules, on elements. -/
theorem acyclic_iff_elements (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    K.Acyclic ↔ ∀ (i : ℤ) (x : K.X (i + 1)), K.d (i + 1) (i + 1 + 1) x = 0 →
      ∃ y : K.X i, K.d i (i + 1) y = x := by
  have h (i : ℤ) : K.ExactAt (i + 1) ↔ ∀ x : K.X (i + 1), K.d (i + 1) (i + 1 + 1) x = 0 →
      ∃ y : K.X i, K.d i (i + 1) y = x := by
    rw [HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 1 + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    rfl
  constructor
  · intro hK i
    exact (h i).mp (hK (i + 1))
  · intro hK j
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by lia⟩
    exact (h i).mpr (hK i)

/-- A quasi-isomorphism is recognized on the outer terms of a short exact sequence. -/
theorem quasiIso_g_iff {S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ)}
    (h : S.ShortExact) : QuasiIso S.g ↔ S.X₁.Acyclic := by
  let _ := HasDerivedCategory.standard (ModuleCat.{u} A)
  have ht := triangleOfSES_distinguished h
  rw [← isIso_Q_map_iff_quasiIso, ← isZero_Q_iff]
  exact (Triangle.isZero₁_iff_isIso₂ _ ht).symm

theorem quasiIso_f_iff {S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ)}
    (h : S.ShortExact) : QuasiIso S.f ↔ S.X₃.Acyclic := by
  let _ := HasDerivedCategory.standard (ModuleCat.{u} A)
  have ht := triangleOfSES_distinguished h
  rw [← isIso_Q_map_iff_quasiIso, ← isZero_Q_iff]
  exact (Triangle.isZero₃_iff_isIso₁ _ ht).symm

/-- A termwise surjective map is a quasi-isomorphism exactly when its kernel is acyclic. -/
theorem quasiIso_iff_kernel {K L : CochainComplex (ModuleCat.{u} A) ℤ} (p : K ⟶ L)
    (hs : ∀ i, Function.Surjective (p.f i)) :
    QuasiIso p ↔ ∀ (i : ℤ) (x : K.X (i + 1)), p.f (i + 1) x = 0 →
      K.d (i + 1) (i + 1 + 1) x = 0 → ∃ y : K.X i, p.f i y = 0 ∧ K.d i (i + 1) y = x := by
  have hepi : Epi p := HomologicalComplex.epi_of_epi_f p
    (fun i => (ModuleCat.epi_iff_surjective _).mpr (hs i))
  let S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ) :=
    ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)
      mono_f := (inferInstance : Mono (kernel.ι p))
      epi_g := hepi }
  have hdeg (j) (x : K.X j) : p.f j x = 0 → ∃ n : (kernel p).X j, (kernel.ι p).f j n = x := by
    intro hx
    have hj := (HomologicalComplex.exact_iff_degreewise_exact S).mp hS.exact j
    rw [ShortComplex.moduleCat_exact_iff] at hj
    exact hj x hx
  have hinj (j) : Function.Injective ((kernel.ι p).f j) := by
    have h₁ : Mono ((HomologicalComplex.eval _ _ j).map (kernel.ι p)) := inferInstance
    exact (ModuleCat.mono_iff_injective _).mp h₁
  have hzero (j) (n : (kernel p).X j) : p.f j ((kernel.ι p).f j n) = 0 := by
    have h₀ : (kernel.ι p).f j ≫ p.f j = 0 := by
      rw [← HomologicalComplex.comp_f, kernel.condition]
      rfl
    exact ConcreteCategory.congr_hom h₀ n
  have hd (i j : ℤ) (n : (kernel p).X i) : (kernel.ι p).f j ((kernel p).d i j n) =
      K.d i j ((kernel.ι p).f i n) :=
    (ConcreteCategory.congr_hom ((kernel.ι p).comm i j) n).symm
  refine (quasiIso_g_iff hS).trans ((acyclic_iff_elements _).trans ⟨fun h i x hx hdx => ?_,
    fun h i n hn => ?_⟩)
  · obtain ⟨n, rfl⟩ := hdeg _ x hx
    obtain ⟨m, rfl⟩ := h i n (hinj _ (by rw [hd, hdx, map_zero]))
    exact ⟨(kernel.ι p).f i m, hzero _ _, (hd _ _ _).symm⟩
  · obtain ⟨y, hy, hyn⟩ := h i ((kernel.ι p).f _ n) (hzero _ n) (by
      rw [← hd, show (kernel p).d _ _ n = 0 from hn, map_zero])
    obtain ⟨m, rfl⟩ := hdeg i y hy
    exact ⟨m, hinj _ ((hd _ _ _).trans hyn)⟩

end Modules

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
