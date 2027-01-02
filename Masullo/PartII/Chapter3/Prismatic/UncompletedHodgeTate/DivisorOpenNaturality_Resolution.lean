module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Etale
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Affine
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicPreservesHomology
import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology

/-! # Injective resolutions on all smooth schemes at once

Complete, Part II, §II.3.1.3, p. 176. An injective resolution of a complex of étale sheaves on all
smooth schemes computes its hypercohomology on every smooth scheme, with the pullbacks given by
restriction. If the cohomology sheaves have no higher cohomology on smooth affine schemes, then
the sections of the resolution over `Spec T` compute the given complex at `T`.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory Masullo.ADIV
open Masullo.ADII.Scholze (smoothAlgebras)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Adjoint

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {H : D ⥤ C} (adj : F ⊣ H) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The map of complexes adjoint to a map out of the image of a left adjoint. -/
private def adjointMap {ι : Type*} {c : ComplexShape ι} {P : HomologicalComplex C c}
    {I : HomologicalComplex D c} (w : (F.mapHomologicalComplex c).obj P ⟶ I) :
    P ⟶ (H.mapHomologicalComplex c).obj I where
  f i := adj.homEquiv _ _ (w.f i)
  comm' i j _ := by
    change adj.homEquiv _ _ (w.f i) ≫ H.map (I.d i j) = P.d i j ≫ adj.homEquiv _ _ (w.f j)
    rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left]
    exact congrArg (adj.homEquiv _ _) (w.comm i j)

private theorem adjoint_homology (S : ShortComplex C) (T : ShortComplex D) (w : S.map F ⟶ T)
    (u : S ⟶ T.map H) (hu : u.τ₂ = adj.homEquiv _ _ w.τ₂) [H.PreservesLeftHomologyOf T] :
    ShortComplex.homologyMap u ≫ (T.mapHomologyIso H).hom =
      adj.homEquiv _ _ ((S.mapHomologyIso F).inv ≫ ShortComplex.homologyMap w) := by
  have hc : ShortComplex.cyclesMap u ≫ (T.mapCyclesIso H).hom =
      adj.homEquiv _ _ ((S.mapCyclesIso F).inv ≫ ShortComplex.cyclesMap w) := by
    have : H.IsRightAdjoint := adj.isRightAdjoint
    have : Mono (H.map T.iCycles) := inferInstance
    rw [← cancel_mono (H.map T.iCycles), ← adj.homEquiv_naturality_right, Category.assoc,
      ShortComplex.mapCyclesIso_hom_iCycles, ShortComplex.cyclesMap_i, hu, Category.assoc,
      ShortComplex.cyclesMap_i, ← adj.homEquiv_naturality_left]
    refine congrArg (adj.homEquiv _ _) ?_
    rw [← Category.assoc]
    refine congrArg (fun t => t ≫ w.τ₂) ?_
    rw [Iso.eq_inv_comp]
    exact ShortComplex.mapCyclesIso_hom_iCycles S F
  rw [← cancel_epi S.homologyπ, ← adj.homEquiv_naturality_left, ← Category.assoc,
    ShortComplex.homologyπ_naturality, Category.assoc, Stacks.Homology.mapHomologyIso_homologyπ,
    ← Category.assoc, hc, ← adj.homEquiv_naturality_right]
  refine congrArg (adj.homEquiv _ _) ?_
  rw [Category.assoc, ← ShortComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  refine congrArg (fun t => t ≫ _) ?_
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact Stacks.Homology.mapHomologyIso_homologyπ S F

/-- Paper: Complete §II.3.1.3, p. 176. If the cohomology sheaves are acyclic for sections and have
the expected sections, then the sections of an injective resolution compute the given complex. -/
private theorem adjoint_quasiIso [EnoughInjectives D] [PreservesFiniteLimits H]
    {P : CochainComplex C ℕ} {I : CochainComplex D ℕ}
    (w : (F.mapHomologicalComplex (.up ℕ)).obj P ⟶ I) [QuasiIso w] (hI : ∀ a, Injective (I.X a))
    (ha : ∀ a, H.rightAcyclic (F.obj (P.homology a)))
    (hu : ∀ a, IsIso (adj.unit.app (P.homology a))) : QuasiIso (adjointMap adj w) := by
  have hh (a : ℕ) : H.rightAcyclic (I.homology a) :=
    (Functor.rightAcyclic _).prop_of_iso (((P.sc a).mapHomologyIso F).symm ≪≫
      asIso (HomologicalComplex.homologyMap w a)) (ha a)
  have hX (a : ℕ) : H.rightAcyclic (I.X a) := Functor.rightAcyclic_of_injective H _
  rw [quasiIso_iff]
  intro a
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := (H.rightAcyclic_cycles_and_preservesLeftHomologyOf_sc I hX hh a).2
  have h := adjoint_homology adj (P.sc a) (I.sc a)
    ((HomologicalComplex.shortComplexFunctor _ _ a).map w)
    ((HomologicalComplex.shortComplexFunctor _ _ a).map (adjointMap adj w)) rfl
  let v : F.obj (P.homology a) ≅ I.homology a := ((P.sc a).mapHomologyIso F).symm ≪≫
    asIso (HomologicalComplex.homologyMap w a)
  have h₁ : HomologicalComplex.homologyMap (adjointMap adj w) a ≫
      ((I.sc a).mapHomologyIso H).hom = adj.unit.app (P.homology a) ≫ H.map v.hom :=
    h.trans (adj.homEquiv_unit _ _ _)
  have := hu a
  have h₂ : IsIso (adj.unit.app (P.homology a) ≫ H.map v.hom) := inferInstance
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ inferInstance h₂ h₁

end Adjoint

section Existence

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E] [EnoughInjectives D]

/-- Paper: Complete §II.3.1.3, p. 176. Nonnegative complexes have nonnegative injective
resolutions. -/
theorem exists_injectiveComplex (K : CochainComplex D ℕ) :
    ∃ (I : CochainComplex D ℕ) (w : K ⟶ I), QuasiIso w ∧ ∀ a, Injective (I.X a) := by
  let e := ComplexShape.embeddingUpNat
  obtain ⟨L, -, hL⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 (K.extend e)
  let s : K.extend e ⟶ (L.cocomplex.restriction e).extend e :=
    L.ι ≫ (CochainComplex.extendRestrictionUpNatIso L.cocomplex).hom
  let k : K ⟶ L.cocomplex.restriction e := (e.extendFunctor D).preimage s
  refine ⟨L.cocomplex.restriction e, k, ?_, fun n => L.injective (n : ℤ)⟩
  apply (HomologicalComplex.quasiIso_extendMap_iff k e).mp
  rw [show HomologicalComplex.extendMap k e = s from (e.extendFunctor D).map_preimage s]
  exact inferInstanceAs (QuasiIso (L.ι ≫ _))

private theorem unit_injective (F : D ⥤ E) [F.Additive] (I : CochainComplex.Plus D)
    (hI : ∀ n, Injective (I.obj.X n)) : IsIso (F.rightDerivedFunctorPlusUnit.app I) := by
  obtain ⟨I, n, hn⟩ := I
  have : ∀ n, Injective (I.X n) := hI
  let L : CochainComplex (InjectiveObject D) ℤ :=
    HomologicalComplex.liftObjectProperty _ I inferInstance
  have hL : L.IsStrictlyGE n := by
    rwa [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι D)]
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι D).mapCochainComplexPlus.obj ⟨L, n, hL⟩)))

/-- Paper: Complete §II.3.1.3, p. 176. A nonnegative complex as an object of the bounded below
derived category. -/
@[expose] def natComplex {D : Type*} [Category* D] [Abelian D] (K : CochainComplex D ℕ) : Plus D :=
  Plus.Q.obj ⟨K.extend ComplexShape.embeddingUpNat, 0, inferInstance⟩

private theorem extend_injective (I : CochainComplex D ℕ) (hI : ∀ a, Injective (I.X a)) (n : ℤ) :
    Injective ((I.extend ComplexShape.embeddingUpNat).X n) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have := hI k
    exact Injective.of_iso (I.extendXIso ComplexShape.embeddingUpNat rfl).symm inferInstance
  · exact IsZero.injective (I.isZero_extend_X _ _ (fun i hi => hn (by
      rw [← hi]
      exact Int.natCast_nonneg i)))

/-- Paper: Complete §II.3.1.3, p. 176. An injective resolution computes the derived functor. -/
theorem injective_computes (F : D ⥤ E) [F.Additive] {K I : CochainComplex D ℕ} (w : K ⟶ I)
    (hw : QuasiIso w) (hI : ∀ a, Injective (I.X a)) (a : ℕ) :
    Nonempty ((Plus.homologyFunctor E (a : ℤ)).obj (F.rightDerivedFunctorPlus.obj (natComplex K)) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj I).homology a) := by
  let e := ComplexShape.embeddingUpNat
  let K' : CochainComplex.Plus D := ⟨K.extend e, 0, inferInstance⟩
  let I' : CochainComplex.Plus D := ⟨I.extend e, 0, inferInstance⟩
  let f : K' ⟶ I' := ObjectProperty.homMk (HomologicalComplex.extendMap w e)
  have h₁ : IsIso (Plus.Q.map f) := by
    have : IsIso (Plus.ι.map (Plus.Q.map f)) :=
      inferInstanceAs (IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap w e)))
    exact isIso_of_fully_faithful Plus.ι _
  have h₂ := unit_injective F I' (extend_injective I hI)
  let L := (F.mapHomologicalComplex (.up ℕ)).obj I
  exact ⟨(Plus.homologyFunctor E (a : ℤ)).mapIso (F.rightDerivedFunctorPlus.mapIso
      (@asIso _ _ _ _ (Plus.Q.map f) h₁) ≪≫ (asIso (F.rightDerivedFunctorPlusUnit.app I')).symm) ≪≫
    (DerivedCategory.homologyFunctorFactors E (a : ℤ)).app (F.mapCochainComplexPlus.obj I').obj ≪≫
    (HomologicalComplex.homologyFunctor E _ (a : ℤ)).mapIso (F.mapExtendIso I e) ≪≫
    L.extendHomologyIso e (j := a) (j' := (a : ℤ)) rfl⟩

/-- Paper: Complete §II.3.1.3, p. 176. An object in degree zero, in two presentations. -/
@[expose] def natComplexSingle {D : Type*} [Category* D] [Abelian D] (S : D) :
    natComplex ((CochainComplex.single₀ D).obj S) ≅ (Plus.singleFunctor D 0).obj S :=
  Plus.ι.preimageIso (DerivedCategory.Q.mapIso
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat S 0 0 rfl) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ D 0).app S).symm)

/-- Paper: Complete §II.3.1.3, p. 176. An exact functor acts on nonnegative complexes degreewise. -/
@[expose] def natComplexMap {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ) :
    Plus.Q.obj ⟨(F.mapHomologicalComplex (.up ℤ)).obj (K.extend ComplexShape.embeddingUpNat), 0,
      inferInstance⟩ ≅ natComplex ((F.mapHomologicalComplex (.up ℕ)).obj K) :=
  Plus.Q.mapIso (ObjectProperty.isoMk _ (F.mapExtendIso K ComplexShape.embeddingUpNat))

end Existence

section Basis

variable {k : Type} [CommRing k] (R : Type) [CommRing R]

local notation "V" => (ModuleCat R : Type 1)
local notation "J" => smoothTopology k
local notation "B" => ObjectProperty.FullSubcategory (smoothAlgebras k)

instance instOnBasisLimits : PreservesFiniteLimits (onBasis k R) :=
  inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J V ⋙
    (Functor.whiskeringLeft _ _ V).obj (smoothSpecOp k)))

instance instOnBasisAdditive : (onBasis k R).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Paper: Complete §II.3.1.3, p. 176. A rule on smooth algebras whose étale sheaf has the expected
sections over smooth affine schemes and no higher cohomology there. -/
@[expose] def IsAffineAcyclic (F : B ⥤ V) : Prop :=
  IsIso (sheafOfUnit R F) ∧ ∀ T : B,
    (sectionsAt ((smoothSpec k).obj (op T)) R).rightAcyclic ((sheafOf k R).obj F)

/-- Paper: Complete §II.3.1.3, p. 176. This property is invariant under isomorphism. -/
theorem IsAffineAcyclic.of_iso {F H : B ⥤ V} (e : F ≅ H) (h : IsAffineAcyclic R F) :
    IsAffineAcyclic R H := by
  refine ⟨?_, fun T => (Functor.rightAcyclic _).prop_of_iso ((sheafOf k R).mapIso e) (h.2 T)⟩
  have := h.1
  have h₁ := sheafOfUnit_naturality R e.hom
  have h₂ : IsIso (Functor.whiskerLeft (smoothSpecOp k) ((sheafOf k R).map e.hom).hom) :=
    ((sheafOf k R ⋙ onBasis k R).mapIso e).isIso_hom
  have h₃ : IsIso (e.hom ≫ sheafOfUnit R H) := by
    rw [h₁]
    exact IsIso.comp_isIso' this h₂
  exact IsIso.of_isIso_comp_left e.hom _

private theorem onBasis_acyclic (S : Sheaf J V)
    (hS : ∀ T : B, (sectionsAt ((smoothSpec k).obj (op T)) R).rightAcyclic S) :
    (onBasis k R).rightAcyclic S := by
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro i hi
  apply (IsZero.iff_id_eq_zero _).mpr
  apply NatTrans.ext
  funext T
  let E := (evaluation B V).obj T
  have hz : IsZero ((((onBasis k R) ⋙ E).rightDerived i).obj S) :=
    (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived
      (sectionsAt ((smoothSpec k).obj (op T)) R) S).mp (hS T) i hi
  obtain ⟨e⟩ := Stacks.Cohomology.rightDerived_comp_iso_of_preservesHomology (onBasis k R) E i S
  exact (hz.of_iso e).eq_of_src _ _

/-- Paper: Complete §II.3.1.3, p. 176. If the cohomology rules of a complex of rules `P` are quasi-
coherent, in the sense of `IsAffineAcyclic`, then an injective resolution of its complex of étale
sheaves has sections over smooth affine schemes which compute `P`. -/
theorem exists_basisResolution (P : CochainComplex (B ⥤ V) ℕ)
    (hP : ∀ a, IsAffineAcyclic R (P.homology a)) :
    ∃ (I : CochainComplex (Sheaf J V) ℕ)
      (w : ((sheafOf k R).mapHomologicalComplex (.up ℕ)).obj P ⟶ I)
      (u : P ⟶ ((onBasis k R).mapHomologicalComplex (.up ℕ)).obj I),
      QuasiIso w ∧ (∀ a, Injective (I.X a)) ∧ QuasiIso u ∧
      (∀ a, Injective ((onBasis k R).obj (I.X a))) ∧
      ∀ a, u.f a = sheafOfUnit R (P.X a) ≫ Functor.whiskerLeft (smoothSpecOp k) (w.f a).hom := by
  obtain ⟨I, w, hw, hI⟩ := exists_injectiveComplex
    (((sheafOf k R).mapHomologicalComplex (.up ℕ)).obj P)
  let adj := sheafOfAdjunction k R
  have hinj : (onBasis k R).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  refine ⟨I, w, adjointMap adj w, hw, hI, ?_, fun a => ?_, fun a => ?_⟩
  · refine adjoint_quasiIso adj w hI (fun a => onBasis_acyclic R _ (hP a).2) fun a => ?_
    have h : adj.unit.app (P.homology a) = sheafOfUnit R (P.homology a) := by
      refine (adj.homEquiv_id _).symm.trans ((sheafOfAdjunction_homEquiv R _ _ _).trans ?_)
      exact Category.comp_id _
    exact h ▸ (hP a).1
  · have := hI a
    exact (onBasis k R).injective_obj_of_injective this
  · exact sheafOfAdjunction_homEquiv R _ _ _

end Basis

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
