module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Products

/-! # Cocycles, coboundaries and classes

Complete, Theorem II.2.3.2.1, pp. 166–167. Elementary facts on the classes of cocycles in the
notation `HasClass` of `Globalisation.Products`, uniform in all degrees including zero.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory HomologicalComplex

universe u w

attribute [local instance] HasDerivedCategory.standard

variable {S : Type u} [CommRing S] {K L : CochainComplex (ModuleCat.{w} S) ℕ}

/-- The cochain `x` is a coboundary. In degree zero this means that it vanishes. -/
@[expose] def IsCoboundary (K : CochainComplex (ModuleCat.{w} S) ℕ) {n : ℕ} (x : K.X n) : Prop :=
  ∃ a : K.X ((ComplexShape.up ℕ).prev n), (K.d ((ComplexShape.up ℕ).prev n) n).hom a = x

theorem isCoboundary_succ {n : ℕ} (a : K.X n) : IsCoboundary K ((K.d n (n + 1)).hom a) := by
  have h : (ComplexShape.up ℕ).prev (n + 1) = n := (ComplexShape.up ℕ).prev_eq' rfl
  rw [IsCoboundary, h]
  exact ⟨a, rfl⟩

theorem isCoboundary_succ_iff {n : ℕ} {x : K.X (n + 1)} :
    IsCoboundary K x ↔ ∃ a : K.X n, (K.d n (n + 1)).hom a = x := by
  have h : (ComplexShape.up ℕ).prev (n + 1) = n := (ComplexShape.up ℕ).prev_eq' rfl
  rw [IsCoboundary, h]

theorem isCoboundary_zero : IsCoboundary K (0 : K.X 0) := ⟨0, map_zero _⟩

theorem isCoboundary_zero_iff {x : K.X 0} : IsCoboundary K x ↔ x = 0 := by
  refine ⟨?_, fun h => h ▸ isCoboundary_zero⟩
  rintro ⟨a, rfl⟩
  have h : K.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := K.shape _ _ (by simp)
  exact ConcreteCategory.congr_hom h a

theorem IsCoboundary.add {n : ℕ} {x y : K.X n} (hx : IsCoboundary K x) (hy : IsCoboundary K y) :
    IsCoboundary K (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, map_add _ _ _⟩

theorem IsCoboundary.zsmul {n : ℕ} {x : K.X n} (m : ℤ) (hx : IsCoboundary K x) :
    IsCoboundary K (m • x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨m • a, map_zsmul _ _ _⟩

/-- A cochain with a class is a cocycle. -/
theorem closed_of_hasClass {n : ℕ} {x : K.X n} {ξ : (cohomologyAt n).obj (representedBy.obj K)}
    (hx : HasClass K x ξ) : (K.d n (n + 1)).hom x = 0 := by
  obtain ⟨z, rfl, _⟩ := hx
  exact ConcreteCategory.congr_hom (K.iCycles_d n (n + 1)) z

/-- Every cocycle has a class. -/
theorem exists_class {n : ℕ} (x : K.X n) (hx : (K.d n (n + 1)).hom x = 0) :
    ∃ ξ, HasClass K x ξ := by
  let z : K.cycles n := K.cyclesMk x (n + 1) (by simp) hx
  refine ⟨(cohomologyIso K n).inv.hom ((K.homologyπ n).hom z), z, K.i_cyclesMk _ _ _ _, ?_⟩
  exact (ConcreteCategory.congr_hom (cohomologyIso K n).inv_hom_id _).symm

/-- Two cocycles have the same class exactly when they differ by a coboundary. -/
theorem class_eq_iff {n : ℕ} {x y : K.X n} {ξ η : (cohomologyAt n).obj (representedBy.obj K)}
    (hx : HasClass K x ξ) (hy : HasClass K y η) : ξ = η ↔ IsCoboundary K (x - y) := by
  have e {x : K.X n} {ξ : (cohomologyAt n).obj (representedBy.obj K)} (hx : HasClass K x ξ) :
      (K.homologyι n).hom ((cohomologyIso K n).hom.hom ξ) = (K.pOpcycles n).hom x := by
    obtain ⟨z, rfl, hz⟩ := hx
    rw [← hz]
    exact ConcreteCategory.congr_hom (K.homology_π_ι n) z
  have h₁ := (ModuleCat.mono_iff_injective (cohomologyIso K n).hom).mp inferInstance
  have h₂ := (ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance
  refine Iff.trans ⟨fun h => ?_, fun h => h₁ (h₂ ?_)⟩ ((K.sc n).moduleCat_pOpcycles_eq_iff x y)
  · exact (e hx).symm.trans ((congrArg _ (congrArg _ h)).trans (e hy))
  · exact (e hx).trans (h.trans (e hy).symm)

/-- A cocycle differing by a coboundary has the same class. -/
theorem hasClass_of_sub {n : ℕ} {x y : K.X n} {ξ : (cohomologyAt n).obj (representedBy.obj K)}
    (hx : HasClass K x ξ) (hy : (K.d n (n + 1)).hom y = 0) (h : IsCoboundary K (x - y)) :
    HasClass K y ξ := by
  obtain ⟨η, hη⟩ := exists_class y hy
  exact (class_eq_iff hx hη).2 h ▸ hη

private theorem homology_natural (f : K ⟶ L) (n : ℕ) :
    (cohomologyAt n).map (representedBy.map f) ≫ (cohomologyIso L n).hom =
      (cohomologyIso K n).hom ≫ homologyMap f n := by
  have h₁ := (DerivedCategory.homologyFunctorFactors (ModuleCat.{w} S) (n : ℤ)).hom.naturality
    (extendMap f ComplexShape.embeddingUpNat)
  have h₂ := extendHomologyIso_hom_naturality f ComplexShape.embeddingUpNat (j := n) rfl
  change _ ≫ _ ≫ _ = (_ ≫ _) ≫ _
  rw [Category.assoc, ← h₂, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) h₁

/-- The image of a cocycle represents the image of its class. -/
theorem map_hasClass (f : K ⟶ L) {n : ℕ} {x : K.X n}
    {ξ : (cohomologyAt n).obj (representedBy.obj K)} (h : HasClass K x ξ) :
    HasClass L ((f.f n).hom x) (((cohomologyAt n).map (representedBy.map f)).hom ξ) := by
  obtain ⟨z, rfl, hz⟩ := h
  refine ⟨(cyclesMap f n).hom z, ConcreteCategory.congr_hom (cyclesMap_i f n) z, ?_⟩
  exact (ConcreteCategory.congr_hom (homologyπ_naturality f n).symm z).trans
    ((congrArg (homologyMap f n).hom hz).trans
      (ConcreteCategory.congr_hom (homology_natural f n).symm ξ))

theorem quasiIso_of_cohomology (f : K ⟶ L)
    (h : ∀ n, IsIso ((cohomologyAt n).map (representedBy.map f))) : QuasiIso f := by
  refine ⟨fun n => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : IsIso ((cohomologyIso K n).hom ≫ homologyMap f n) := by
    rw [← homology_natural]
    infer_instance
  exact IsIso.of_isIso_comp_left (cohomologyIso K n).hom _

/-- A quasi-isomorphism is invertible in the derived category. -/
theorem isIso_representedBy (f : K ⟶ L) (hf : QuasiIso f) : IsIso (representedBy.map f) := by
  have := (quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).2 hf
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map (extendMap f ComplexShape.embeddingUpNat)))

/-- A map which changes cocycles by coboundaries only acts trivially on cohomology. -/
theorem map_eq_of_sub (f g : K ⟶ L) (h : ∀ n (x : K.X n), (K.d n (n + 1)).hom x = 0 →
    IsCoboundary L ((f.f n).hom x - (g.f n).hom x)) (n : ℕ) :
    (cohomologyAt n).map (representedBy.map f) = (cohomologyAt n).map (representedBy.map g) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun ξ => ?_)
  obtain ⟨x, hx⟩ := exists_hasClass K ξ
  exact (class_eq_iff (map_hasClass f hx) (map_hasClass g hx)).2 (h n x (closed_of_hasClass hx))

end Masullo.PartII.Chapter2.AffineCup
