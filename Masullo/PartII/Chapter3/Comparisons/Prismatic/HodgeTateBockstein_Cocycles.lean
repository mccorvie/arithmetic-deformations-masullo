module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Homology
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartClasses_Reduction
import Mathlib.Algebra.Homology.ConcreteCategory
import StacksFrontier.Algebra.Homology.TriangleOfSESHomology
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorExtendHomology

/-!
# Cohomology classes and representing cocycles

`IsClass S x h` says that the element `x` of the middle term of a short complex of modules is a
cycle with homology class `h`. The relation is transported through the identifications used to
compute cohomology in the derived category: maps of complexes, exact functors, extension by zero and
connecting maps. It is used to compute the Bockstein of Theorem II.3.8.3.1 on cochains.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.ADIV.PrimeComparison

universe v v' u w

section Short

variable {R : Type u} [CommRing R] (S : ShortComplex (ModuleCat.{v} R))

/-- The element `x` is a cycle with class `h`. -/
@[expose] def IsClass (x : S.X₂) (h : S.homology) : Prop :=
  ∃ z : S.cycles, S.iCycles z = x ∧ S.homologyπ z = h

variable {S}

theorem IsClass.exists_rep (h : S.homology) : ∃ x : S.X₂, IsClass S x h ∧ S.g x = 0 := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance h
  exact ⟨S.iCycles z, ⟨z, rfl, rfl⟩, ConcreteCategory.congr_hom S.iCycles_g z⟩

/-- A cycle has a class. -/
theorem IsClass.of_cycle {x : S.X₂} (hx : S.g x = 0) : ∃ h : S.homology, IsClass S x h := by
  let z : S.cycles := S.cyclesMk (C := ModuleCat.{v} R) x hx
  exact ⟨S.homologyπ z, z, S.i_cyclesMk (C := ModuleCat.{v} R) x hx, rfl⟩

theorem IsClass.unique {x : S.X₂} {h h' : S.homology} (H : IsClass S x h) (H' : IsClass S x h') :
    h = h' := by
  obtain ⟨z, hz, rfl⟩ := H
  obtain ⟨z', hz', rfl⟩ := H'
  rw [(ModuleCat.mono_iff_injective S.iCycles).mp inferInstance (hz.trans hz'.symm)]

theorem IsClass.map {S' : ShortComplex (ModuleCat.{v} R)} (φ : S ⟶ S') {x : S.X₂}
    {h : S.homology} (H : IsClass S x h) : IsClass S' (φ.τ₂ x) (ShortComplex.homologyMap φ h) := by
  obtain ⟨z, rfl, rfl⟩ := H
  exact ⟨ShortComplex.cyclesMap φ z,
    ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ) z,
    (ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ) z).symm⟩

theorem IsClass.iota {x : S.X₂} {h : S.homology} (H : IsClass S x h) :
    S.homologyι h = S.pOpcycles x := by
  obtain ⟨z, rfl, rfl⟩ := H
  exact ConcreteCategory.congr_hom S.homology_π_ι z

end Short

section Functor

variable {R : Type u} [CommRing R] {R' : Type w} [CommRing R']
  (F : ModuleCat.{v} R ⥤ ModuleCat.{v'} R') [F.Additive]

/-- An exact functor carries classes to classes along a natural family of maps `M → F M`. -/
theorem IsClass.functor [F.PreservesHomology] (S : ShortComplex (ModuleCat.{v} R))
    (φ : ∀ M : ModuleCat.{v} R, M → F.obj M)
    (hφ : ∀ {M N : ModuleCat.{v} R} (f : M ⟶ N) (m : M), F.map f (φ M m) = φ N (f m))
    {x : S.X₂} {h : S.homology} (H : IsClass S x h) {h' : (S.map F).homology}
    (H' : IsClass (S.map F) (φ S.X₂ x) h') : (S.mapHomologyIso F).hom h' = φ S.homology h := by
  obtain ⟨z, rfl, rfl⟩ := H
  obtain ⟨z', hz', rfl⟩ := H'
  have hi : (S.mapCyclesIso F).hom ≫ F.map S.iCycles = (S.map F).iCycles :=
    ShortComplex.mapCyclesIso_hom_iCycles S F
  have e : (S.mapCyclesIso F).hom z' = φ S.cycles z := by
    refine (ModuleCat.mono_iff_injective (F.map S.iCycles)).mp inferInstance ?_
    exact ((ConcreteCategory.congr_hom hi z').trans hz').trans (hφ S.iCycles z).symm
  refine (ConcreteCategory.congr_hom
    (Stacks.DerivedIndexing.homologyπ_mapHomologyIso_hom S F) z').trans ?_
  exact (congrArg (F.map S.homologyπ) e).trans (hφ S.homologyπ z)

end Functor

section Extend

variable {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{v} R) ℕ) (n : ℕ)

/-- Extension by zero and classes. -/
theorem IsClass.extend {x : (K.extend ComplexShape.embeddingUpNat).X (n : ℤ)}
    {h : (K.extend ComplexShape.embeddingUpNat).homology (n : ℤ)}
    (H : IsClass ((K.extend ComplexShape.embeddingUpNat).sc (n : ℤ)) x h) :
    IsClass (K.sc n) ((K.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom x)
      ((K.extendHomologyIso ComplexShape.embeddingUpNat (j := n) rfl).hom h) := by
  obtain ⟨z, rfl, rfl⟩ := H
  exact ⟨(K.extendCyclesIso ComplexShape.embeddingUpNat (j := n) rfl).hom z,
    ConcreteCategory.congr_hom (K.extendCyclesIso_hom_iCycles _ rfl) z,
    (ConcreteCategory.congr_hom (K.homologyπ_extendHomologyIso_hom _ rfl) z).symm⟩

end Extend

section Derived

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u} [CommRing R]

/-- The element `x` of a complex is a cocycle representing the class `γ` of cohomology in the
derived category. -/
@[expose] def Represents (C : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) (x : C.X n)
    (γ : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj (DerivedCategory.Q.obj C)) :
    Prop :=
  IsClass (C.sc n) x ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) n).hom.app C γ)

theorem Represents.exists_rep {C : CochainComplex (ModuleCat.{v} R) ℤ} {n : ℤ}
    (γ : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj (DerivedCategory.Q.obj C)) :
    ∃ x : C.X n, Represents C n x γ ∧ C.d n (n + 1) x = 0 := by
  obtain ⟨x, h, h'⟩ := IsClass.exists_rep (S := C.sc n)
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) n).hom.app C γ)
  refine ⟨x, h, ?_⟩
  have e : (ComplexShape.up ℤ).next n = n + 1 := (ComplexShape.up ℤ).next_eq' rfl
  rw [← C.d_comp_XIsoOfEq_hom e]
  exact (congrArg (C.XIsoOfEq e).hom h').trans (map_zero _)

theorem Represents.map {C C' : CochainComplex (ModuleCat.{v} R) ℤ} (f : C ⟶ C') {n : ℤ}
    {x : C.X n}
    {γ : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj (DerivedCategory.Q.obj C)}
    (h : Represents C n x γ) : Represents C' n (f.f n x)
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).map (DerivedCategory.Q.map f) γ) := by
  have h' := IsClass.map ((HomologicalComplex.shortComplexFunctor _ _ n).map f) h
  have e := ConcreteCategory.congr_hom
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) n).hom.naturality f) γ
  exact (congrArg (IsClass (C'.sc n) (f.f n x)) e).mpr h'

/-- The connecting map of a short exact sequence of complexes on representing cocycles. There is no
sign. -/
theorem Represents.connecting {S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ)}
    (hS : S.ShortExact) {n n' : ℤ} (hn : n + 1 = n') (h1 : (1 : ℤ) + n = n') (x₂ : S.X₂.X n)
    (x₁ : S.X₁.X n') (hx : S.f.f n' x₁ = S.X₂.d n n' x₂)
    {γ : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj (DerivedCategory.Q.obj S.X₃)}
    (h : Represents S.X₃ n (S.g.f n x₂) γ) :
    Represents S.X₁ n' x₁ ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).shiftMap
      (DerivedCategory.triangleOfSESδ hS) n n' h1 γ) := by
  have e := ConcreteCategory.congr_hom
    (DerivedCategory.homologySequenceδ_triangleOfSES hS n n' hn) γ
  refine (congrArg (IsClass (S.X₁.sc n') x₁) e).mp ?_
  obtain ⟨z, hz, hγ⟩ := h
  have hf := hS.mono_f
  have hd : (S.X₁.sc n').g x₁ = 0 := by
    refine (ModuleCat.mono_iff_injective (S.f.f ((ComplexShape.up ℤ).next n'))).mp inferInstance ?_
    refine Eq.trans ?_ (map_zero (S.f.f ((ComplexShape.up ℤ).next n')).hom).symm
    refine (ConcreteCategory.congr_hom (S.f.comm n' _) x₁).symm.trans ?_
    refine (congrArg (S.X₂.d n' _) hx).trans ?_
    exact ConcreteCategory.congr_hom (S.X₂.d_comp_d n n' _) x₂
  obtain ⟨h₁, z₁, hz₁, rfl⟩ := IsClass.of_cycle hd
  refine ⟨z₁, hz₁, ?_⟩
  refine (hS.δ_apply' (C := ModuleCat.{v} R) n n' hn (S.X₃.homologyπ n z)
    (S.X₂.pOpcycles n x₂) z₁ ?_ ?_).symm.trans ?_
  · refine (ConcreteCategory.congr_hom (HomologicalComplex.p_opcyclesMap S.g n) x₂).trans ?_
    refine (congrArg (S.X₃.pOpcycles n) hz.symm).trans ?_
    exact (ConcreteCategory.congr_hom (S.X₃.homology_π_ι n) z).symm
  · refine (ModuleCat.mono_iff_injective (S.X₂.iCycles n')).mp inferInstance ?_
    refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i S.f n') z₁).trans ?_
    refine (congrArg (S.f.f n') hz₁).trans (hx.trans ?_)
    exact (ConcreteCategory.congr_hom (S.X₂.pOpcycles_opcyclesToCycles_iCycles n n') x₂).symm
  · exact congrArg (hS.δ n n' hn) hγ

/-- An exact functor on representing cocycles, along a natural family of maps `M → F M`. -/
theorem Represents.functor {R' : Type w} [CommRing R']
    (F : ModuleCat.{v} R ⥤ ModuleCat.{v'} R') [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (φ : ∀ M : ModuleCat.{v} R, M → F.obj M)
    (hφ : ∀ {M N : ModuleCat.{v} R} (f : M ⟶ N) (m : M), F.map f (φ M m) = φ N (f m))
    {C : CochainComplex (ModuleCat.{v} R) ℤ} {n : ℤ} {x : C.X n}
    {γ : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj (DerivedCategory.Q.obj C)}
    (h : Represents C n x γ)
    {γ' : (DerivedCategory.homologyFunctor (ModuleCat.{v'} R') n).obj
      (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj C))}
    (h' : Represents ((F.mapHomologicalComplex (.up ℤ)).obj C) n (φ (C.X n) x) γ') :
    (F.mapDerivedCategoryHomologyIso n).hom.app (DerivedCategory.Q.obj C)
        ((DerivedCategory.homologyFunctor (ModuleCat.{v'} R') n).map
          (F.mapDerivedCategoryFactors.inv.app C) γ') = φ _ γ := by
  have e := ConcreteCategory.congr_hom (F.mapDerivedCategoryHomologyIso_hom_app_Q n C)
    ((DerivedCategory.homologyFunctor (ModuleCat.{v'} R') n).map
      (F.mapDerivedCategoryFactors.inv.app C) γ')
  have e₁ : (DerivedCategory.homologyFunctor (ModuleCat.{v'} R') n).map
      (F.mapDerivedCategoryFactors.hom.app C)
        ((DerivedCategory.homologyFunctor (ModuleCat.{v'} R') n).map
          (F.mapDerivedCategoryFactors.inv.app C) γ') = γ' :=
    ConcreteCategory.congr_hom (((DerivedCategory.homologyFunctor _ n).map_comp _ _).symm.trans
      ((congrArg (DerivedCategory.homologyFunctor _ n).map
        (F.mapDerivedCategoryFactors.inv_hom_id_app C)).trans
        ((DerivedCategory.homologyFunctor _ n).map_id _))) γ'
  have e₂ := IsClass.functor F (C.sc n) φ hφ h h'
  refine e.trans ((congrArg (fun t => F.map ((DerivedCategory.homologyFunctorFactors
    (ModuleCat.{v} R) n).inv.app C) ((C.sc n).mapHomologyIso F |>.hom
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v'} R') n).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj C) t))) e₁).trans ?_)
  refine (congrArg (F.map ((DerivedCategory.homologyFunctorFactors
    (ModuleCat.{v} R) n).inv.app C)) e₂).trans ((hφ _ _).trans (congrArg (φ _) ?_))
  exact ConcreteCategory.congr_hom ((DerivedCategory.homologyFunctorFactors
    (ModuleCat.{v} R) n).hom_inv_id_app C) γ

/-- A cocycle represents a class in the derived category. -/
theorem Represents.of_cocycle {C : CochainComplex (ModuleCat.{v} R) ℤ} {n : ℤ} {x : C.X n}
    (hx : C.d n (n + 1) x = 0) :
    ∃ γ : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj (DerivedCategory.Q.obj C),
      Represents C n x γ := by
  have e : n + 1 = (ComplexShape.up ℤ).next n := ((ComplexShape.up ℤ).next_eq' rfl).symm
  have h : (C.sc n).g x = 0 := by
    change C.d n ((ComplexShape.up ℤ).next n) x = 0
    rw [← C.d_comp_XIsoOfEq_hom e]
    exact (congrArg (C.XIsoOfEq e).hom hx).trans (map_zero _)
  obtain ⟨h', H⟩ := IsClass.of_cycle h
  refine ⟨(DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) n).inv.app C h', ?_⟩
  exact (congrArg (IsClass (C.sc n) x) (ConcreteCategory.congr_hom
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) n).inv_hom_id_app C) h')).mpr H

theorem Represents.unique {C : CochainComplex (ModuleCat.{v} R) ℤ} {n : ℤ} {x : C.X n}
    {γ γ' : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj (DerivedCategory.Q.obj C)}
    (h : Represents C n x γ) (h' : Represents C n x γ') : γ = γ' :=
  (ModuleCat.mono_iff_injective ((DerivedCategory.homologyFunctorFactors
    (ModuleCat.{v} R) n).hom.app C)).mp
      (@IsIso.mono_of_iso _ _ _ _ _
        ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) n).app C).isIso_hom)
        (IsClass.unique h h')

/-- The inverse form of `Represents.functor`. -/
theorem Represents.functor_inv {R' : Type w} [CommRing R']
    (F : ModuleCat.{v} R ⥤ ModuleCat.{v'} R') [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (φ : ∀ M : ModuleCat.{v} R, M → F.obj M)
    (hφ : ∀ {M N : ModuleCat.{v} R} (f : M ⟶ N) (m : M), F.map f (φ M m) = φ N (f m))
    {C : CochainComplex (ModuleCat.{v} R) ℤ} {n : ℤ} {x : C.X n}
    (hx : ((F.mapHomologicalComplex (.up ℤ)).obj C).d n (n + 1) (φ (C.X n) x) = 0)
    {γ : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj (DerivedCategory.Q.obj C)}
    (h : Represents C n x γ) :
    Represents ((F.mapHomologicalComplex (.up ℤ)).obj C) n (φ (C.X n) x)
      ((DerivedCategory.homologyFunctor (ModuleCat.{v'} R') n).map
        (F.mapDerivedCategoryFactors.hom.app C)
          ((F.mapDerivedCategoryHomologyIso n).inv.app (DerivedCategory.Q.obj C) (φ _ γ))) := by
  obtain ⟨γ', h'⟩ := Represents.of_cocycle hx
  rw [← h.functor F φ hφ h']
  have e₁ (y) := ConcreteCategory.congr_hom
    ((F.mapDerivedCategoryHomologyIso n).hom_inv_id_app (DerivedCategory.Q.obj C)) y
  have e₂ := ConcreteCategory.congr_hom
    (((DerivedCategory.homologyFunctor _ n).map_comp _ _).symm.trans
    ((congrArg (DerivedCategory.homologyFunctor (ModuleCat.{v'} R') n).map
      (F.mapDerivedCategoryFactors.inv_hom_id_app C)).trans
        ((DerivedCategory.homologyFunctor _ n).map_id _))) γ'
  refine (congrArg (Represents ((F.mapHomologicalComplex (.up ℤ)).obj C) n (φ (C.X n) x)) ?_).mp h'
  exact (e₂.symm.trans (congrArg ((DerivedCategory.homologyFunctor (ModuleCat.{v'} R') n).map
    (F.mapDerivedCategoryFactors.hom.app C)) (e₁ _).symm))

/-- The cohomology of a nonnegative complex in the larger universe, on representing cocycles. -/
theorem Represents.lifted (K : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)
    {x : ((((ModuleCat.uliftFunctor.{u + 1, u} R).mapHomologicalComplex (.up ℕ)).obj K).extend
      ComplexShape.embeddingUpNat).X (n : ℤ)}
    {γ : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} R) (n : ℤ)).obj
      (DerivedCategory.Q.obj ((((ModuleCat.uliftFunctor.{u + 1, u} R).mapHomologicalComplex
        (.up ℕ)).obj K).extend ComplexShape.embeddingUpNat))}
    (h : Represents _ (n : ℤ) x γ) :
    K.homologyι n ((HodgeTateChart.liftedHomology K n).hom γ).down =
      K.pOpcycles n (((((ModuleCat.uliftFunctor.{u + 1, u} R).mapHomologicalComplex
        (.up ℕ)).obj K).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom x).down := by
  let C := ((ModuleCat.uliftFunctor.{u + 1, u} R).mapHomologicalComplex (.up ℕ)).obj K
  let x' := (C.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom x
  have h₁ : IsClass (C.sc n) x' ((C.extendHomologyIso ComplexShape.embeddingUpNat (j := n) rfl).hom
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u + 1} R) (n : ℤ)).hom.app _ γ)) :=
    IsClass.extend C n h
  have hx : (K.sc n).g x'.down = 0 := by
    obtain ⟨z, hz, -⟩ := h₁
    refine congrArg ULift.down (show (C.sc n).g x' = 0 from ?_)
    rw [← hz]
    exact ConcreteCategory.congr_hom (C.sc n).iCycles_g z
  obtain ⟨w, hw⟩ := IsClass.of_cycle hx
  have e := IsClass.functor (ModuleCat.uliftFunctor.{u + 1, u} R) (K.sc n)
    (fun M m => ULift.up m) (fun _ _ => rfl) hw h₁
  exact (congrArg (fun t => K.homologyι n (ULift.down t)) e).trans hw.iota

end Derived

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
