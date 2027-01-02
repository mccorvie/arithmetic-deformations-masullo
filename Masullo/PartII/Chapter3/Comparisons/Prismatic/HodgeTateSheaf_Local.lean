module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Cofiber
public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleDerivedFunctors
import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Local_Imports

/-!
# Descent of a reduced diagram

Complete, Theorem II.3.8.3.1, p. 209 (TeX 17346-17355).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Construction 4.9.

Let `S = R/d` with `d` a nonzerodivisor, and let `K` be a derived presheaf of `R`-modules on a
site which satisfies descent, in the sense of `IsLocalComplex`. `reduction_local` proves that
`S ⊗ᴸ K` satisfies descent as a derived presheaf of `S`-modules.

The restriction of `S ⊗ᴸ K` to `R` is the cone of multiplication by `d` on `K`, by
`reduction_triangle`, so it is local over `R`. To return to `S` we consider the fibre of the
derived sheafification unit over `S`. Its restriction is local and has zero sheafification, hence
is zero, and restriction of scalars detects zero objects.

`local_lower` treats the universe lift of the coefficient ring: the descent theorem for prismatic
sections is stated over `ULift R`, while the diagram of sections has coefficients in `R`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.DiagramExtension

open CategoryTheory CategoryTheory.Limits Pretriangulated
attribute [local instance] HasDerivedCategory.standard

section Closure
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (L : A ⥤ B) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- Local complexes are closed under isomorphism. -/
theorem local_of_iso {K K' : DerivedCategory A} (e : K ≅ K') (h : IsLocalComplex L K) :
    IsLocalComplex L K' := fun T hT g => by
  rw [← cancel_mono e.inv, zero_comp]
  exact h T hT _

private theorem killed_shift {T : DerivedCategory A} (h : IsZero (L.mapDerivedCategory.obj T))
    (n : ℤ) : IsZero (L.mapDerivedCategory.obj (T⟦n⟧)) :=
  ((shiftFunctor (DerivedCategory B) n).map_isZero h).of_iso
    ((L.mapDerivedCategory.commShiftIso n).app T)

/-- Local complexes are closed under shifts. -/
theorem local_shift {K : DerivedCategory A} (h : IsLocalComplex L K) (n : ℤ) :
    IsLocalComplex L (K⟦n⟧) := fun T hT g => by
  have := h (T⟦-n⟧) (killed_shift L hT (-n)) (g⟦-n⟧' ≫ (shiftShiftNeg K n).hom)
  have h₀ : g⟦-n⟧' = 0 := by
    rw [← cancel_mono (shiftShiftNeg K n).hom, this, zero_comp]
  exact (shiftFunctor (DerivedCategory A) (-n)).map_injective
    (h₀.trans (Functor.map_zero _ _ _).symm)

/-- The third term of a triangle is local if the first two are. -/
theorem local_cone (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _)
    (h₁ : IsLocalComplex L T.obj₁) (h₂ : IsLocalComplex L T.obj₂) :
    IsLocalComplex L T.obj₃ := fun W hW g => by
  obtain ⟨k, rfl⟩ := Triangle.coyoneda_exact₃ T hT g (local_shift L h₁ 1 W hW _)
  rw [h₂ W hW k, zero_comp]

/-- The first term of a triangle is local if the other two are. -/
theorem local_fibre (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _)
    (h₂ : IsLocalComplex L T.obj₂) (h₃ : IsLocalComplex L T.obj₃) :
    IsLocalComplex L T.obj₁ :=
  local_cone L _ (inv_rot_of_distTriang _ (inv_rot_of_distTriang _ hT))
    (local_shift L h₂ (-1)) (local_shift L h₃ (-1))

variable {A' B' : Type*} [Category* A'] [Category* B'] [Abelian A'] [Abelian B']
  (L' : A' ⥤ B') [L'.Additive] [PreservesFiniteLimits L'] [PreservesFiniteColimits L']

/-- A right adjoint preserves local complexes if its left adjoint preserves killed ones. -/
theorem local_rightAdjoint {F : DerivedCategory A ⥤ DerivedCategory A'}
    {G : DerivedCategory A' ⥤ DerivedCategory A} (a : F ⊣ G)
    (hF : ∀ T, IsZero (L.mapDerivedCategory.obj T) → IsZero (L'.mapDerivedCategory.obj (F.obj T)))
    {K : DerivedCategory A'} (h : IsLocalComplex L' K) : IsLocalComplex L (G.obj K) :=
  fun T hT _ => (a.homEquiv T K).symm.injective ((h _ (hF T hT) _).trans (h _ (hF T hT) _).symm)

private theorem zero_iff_homology {C : Type*} [Category* C] [Abelian C] (T : DerivedCategory C) :
    IsZero T ↔ ∀ n, IsZero ((DerivedCategory.homologyFunctor C n).obj T) := by
  refine ⟨fun h n => (DerivedCategory.homologyFunctor C n).map_isZero h, fun h => ?_⟩
  have : IsIso (0 : T ⟶ T) := (DerivedCategory.isIso_iff C _).mpr fun n =>
    ⟨0, (h n).eq_of_src _ _, (h n).eq_of_src _ _⟩
  exact (IsZero.iff_id_eq_zero T).mpr (isIsoZeroSelfEquiv T this)

private theorem killed_iff (T : DerivedCategory A) :
    IsZero (L.mapDerivedCategory.obj T) ↔
      ∀ n, IsZero (L.obj ((DerivedCategory.homologyFunctor A n).obj T)) := by
  rw [zero_iff_homology]
  exact forall_congr' fun n =>
    ((StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso L n).app T).isZero_iff

/-- Acyclicity after two exact functors may be tested on objects. -/
theorem killed_transport (G : A ⥤ A') [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (h : ∀ M, IsZero (L.obj M) ↔ IsZero (L'.obj (G.obj M)))
    (T : DerivedCategory A) :
    IsZero (L.mapDerivedCategory.obj T) ↔
      IsZero (L'.mapDerivedCategory.obj (G.mapDerivedCategory.obj T)) := by
  rw [killed_iff, killed_iff]
  exact forall_congr' fun n => (h _).trans (L'.mapIso
    ((StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso G n).app T)).isZero_iff.symm

/-- The derived functor of a faithful exact functor detects zero objects. -/
theorem zero_of_faithful [L.Faithful] (T : DerivedCategory A)
    (h : IsZero (L.mapDerivedCategory.obj T)) : IsZero T := by
  rw [killed_iff] at h
  rw [zero_iff_homology]
  intro n
  rw [IsZero.iff_id_eq_zero]
  exact L.map_injective ((h n).eq_of_src _ _)
end Closure

section Coefficients
variable {D : Type*} [Category* D] (J : GrothendieckTopology D)
  {M₁ M₂ : Type*} [Category* M₁] [Category* M₂] [Abelian M₁] [Abelian M₂]
  [HasSheafify J M₁] [HasSheafify J M₂] (F : M₁ ⥤ M₂) [F.Faithful] [F.Additive]
  [J.HasSheafCompose F] [J.PreservesSheafification F]

/-- A faithful change of coefficients that preserves sheafification detects the presheaves with
zero sheafification. -/
theorem sheaf_zero_iff (M : Dᵒᵖ ⥤ M₁) :
    IsZero ((presheafToSheaf J M₁).obj M) ↔ IsZero ((presheafToSheaf J M₂).obj (M ⋙ F)) := by
  have e := ((sheafComposeNatIso J F (sheafificationAdjunction J _)
    (sheafificationAdjunction J _)).app M).isZero_iff
  have : (sheafCompose J F).PreservesZeroMorphisms :=
    ⟨fun X Y => Sheaf.hom_ext (NatTrans.ext (funext fun _ => F.map_zero _ _))⟩
  refine Iff.trans ⟨(sheafCompose J F).map_isZero, fun h => ?_⟩ e.symm
  rw [IsZero.iff_id_eq_zero]
  exact (sheafCompose J F).map_injective (h.eq_of_src _ _)
end Coefficients

section Reduction
universe u
variable {D : Type (u+1)} [SmallCategory D] (J : GrothendieckTopology D)
  {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S) (d : R)

/-- Sheafification with small coefficients, in the ambient module universe. -/
theorem smallSheafify (R : Type u) [CommRing R] : HasSheafify J (ModuleCat.{u+1} R) :=
  Stacks.ConstantSheaf.hasSheafify_moduleCat_of_univLE.{u+1,u+1,u,u+1} J R

attribute [local instance] smallSheafify

/-- Restriction of scalars detects complexes with zero sheafification. -/
theorem restrict_killed_iff (T : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{u+1} S)) :
    IsZero ((presheafToSheaf J (ModuleCat.{u+1} S)).mapDerivedCategory.obj T) ↔
      IsZero ((presheafToSheaf J (ModuleCat.{u+1} R)).mapDerivedCategory.obj
        ((resDiagFunctor (D₀ := Dᵒᵖ) σ).mapDerivedCategory.obj T)) :=
  have := (ModuleCat.restrictCoextendScalarsAdj.{u+1,u,u} σ).isLeftAdjoint
  have := (ModuleCat.extendRestrictScalarsAdj.{u+1,u,u} σ).isRightAdjoint
  killed_transport _ _ _ (sheaf_zero_iff J (ModuleCat.restrictScalars.{u+1} σ)) T

/-- Derived reduction preserves complexes with zero sheafification. -/
theorem reduction_killed (hσ : Function.Surjective σ) (hk : RingHom.ker σ = Ideal.span {d})
    (hr : d ∈ nonZeroDivisors R)
    (T : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{u+1} R))
    (hT : IsZero ((presheafToSheaf J (ModuleCat.{u+1} R)).mapDerivedCategory.obj T)) :
    IsZero ((presheafToSheaf J (ModuleCat.{u+1} S)).mapDerivedCategory.obj
      ((extDiagram Dᵒᵖ σ).obj T)) := by
  rw [restrict_killed_iff J σ]
  obtain ⟨δ, h⟩ := reduction_triangle σ d hσ hk hr T
  exact Triangle.isZero₃_of_isZero₁₂ _
    ((presheafToSheaf J (ModuleCat.{u+1} R)).mapDerivedCategory.map_distinguished _ h) hT hT

/-- The restriction to `R` of the reduction of a local complex is local: it is the cone of
multiplication by `d`. -/
theorem restrict_reduction_local (hσ : Function.Surjective σ) (hk : RingHom.ker σ = Ideal.span {d})
    (hr : d ∈ nonZeroDivisors R)
    {K : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{u+1} R)}
    (h : IsLocalComplex (presheafToSheaf J (ModuleCat.{u+1} R)) K) :
    IsLocalComplex (presheafToSheaf J (ModuleCat.{u+1} R))
      ((resDiagFunctor (D₀ := Dᵒᵖ) σ).mapDerivedCategory.obj ((extDiagram Dᵒᵖ σ).obj K)) := by
  obtain ⟨δ, hd⟩ := reduction_triangle σ d hσ hk hr K
  exact local_cone _ _ hd h h

/-- Descent over the quotient ring may be tested after restriction of scalars. -/
theorem local_of_restrict (hσ : Function.Surjective σ) (hk : RingHom.ker σ = Ideal.span {d})
    (hr : d ∈ nonZeroDivisors R)
    {K : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{u+1} S)}
    (h : IsLocalComplex (presheafToSheaf J (ModuleCat.{u+1} R))
      ((resDiagFunctor (D₀ := Dᵒᵖ) σ).mapDerivedCategory.obj K)) :
    IsLocalComplex (presheafToSheaf J (ModuleCat.{u+1} S)) K := by
  let L := presheafToSheaf J (ModuleCat.{u+1} S)
  let a := derivedReflection (sheafificationAdjunction J (ModuleCat.{u+1} S))
  let V := (sheafToPresheaf J (ModuleCat.{u+1} S)).rightDerivedFunctor
  have hc : IsIso (a.counit.app (L.mapDerivedCategory.obj K)) := derivedReflection_counit _ _
  have hi : IsIso (L.mapDerivedCategory.map (a.unit.app K)) := by
    have : IsIso (L.mapDerivedCategory.map (a.unit.app K) ≫
        a.counit.app (L.mapDerivedCategory.obj K)) := by
      rw [show _ ≫ _ = 𝟙 _ from a.left_triangle_components K]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ (a.counit.app (L.mapDerivedCategory.obj K))
  have hv : IsLocalComplex L (V.obj (L.mapDerivedCategory.obj K)) :=
    local_of_derived_inclusion (sheafificationAdjunction J (ModuleCat.{u+1} S)) _
  have hv' := local_rightAdjoint (presheafToSheaf J (ModuleCat.{u+1} R)) L (extDiagramAdj Dᵒᵖ σ)
    (reduction_killed J σ d hσ hk hr) hv
  obtain ⟨F, f, g, ht⟩ := distinguished_cocone_triangle₁ (a.unit.app K)
  have hF : IsZero (L.mapDerivedCategory.obj F) :=
    Triangle.isZero₁_of_isIso₂ _ (L.mapDerivedCategory.map_distinguished _ ht) hi
  have hF' := local_fibre _ _
    ((resDiagFunctor (D₀ := Dᵒᵖ) σ).mapDerivedCategory.map_distinguished _ ht) h hv'
  have hz : IsZero ((resDiagFunctor (D₀ := Dᵒᵖ) σ).mapDerivedCategory.obj F) :=
    (IsZero.iff_id_eq_zero _).mpr (hF' _ ((restrict_killed_iff J σ F).mp hF) (𝟙 _))
  have : (resDiagFunctor (D₀ := Dᵒᵖ) σ).Faithful :=
    inferInstanceAs ((Functor.whiskeringRight Dᵒᵖ _ _).obj
      (ModuleCat.restrictScalars.{u+1} σ)).Faithful
  have hz' : IsZero F := zero_of_faithful _ F hz
  have hu : IsIso (a.unit.app K) := (Triangle.isZero₁_iff_isIso₂ _ ht).mp hz'
  exact local_of_iso L (asIso (a.unit.app K)).symm hv

/-- Paper: Theorem II.3.8.3.1, p. 209. Derived reduction along `R → S = R/d` preserves descent. -/
theorem reduction_local (hσ : Function.Surjective σ) (hk : RingHom.ker σ = Ideal.span {d})
    (hr : d ∈ nonZeroDivisors R)
    {K : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{u+1} R)}
    (h : IsLocalComplex (presheafToSheaf J (ModuleCat.{u+1} R)) K) :
    IsLocalComplex (presheafToSheaf J (ModuleCat.{u+1} S)) ((extDiagram Dᵒᵖ σ).obj K) :=
  local_of_restrict J σ d hσ hk hr (restrict_reduction_local J σ d hσ hk hr h)
end Reduction

section Lift
universe u
variable {D : Type (u+1)} [SmallCategory D] (J : GrothendieckTopology D) (R : Type u) [CommRing R]

attribute [local instance] smallSheafify

/-- Modules over the lifted ring and over `R` itself. -/
private def liftEquiv : ModuleCat.{u+1} (ULift.{u+1} R) ≌ ModuleCat.{u+1} R :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u,u+1,u+1}
    (ULift.ringEquiv.{u,u+1} (R := R)).symm

/-- The descent property passes from the lifted ring `ULift R` to `R` along the pointwise lowering
of scalars. Lowering has the pointwise raising of scalars as exact left adjoint, and raising
preserves complexes with zero sheafification because the underlying presheaves agree. -/
theorem local_lower {K : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{u+1} (ULift.{u+1} R))}
    (h : IsLocalComplex (presheafToSheaf J (ModuleCat.{u+1} (ULift.{u+1} R))) K) :
    IsLocalComplex (presheafToSheaf J (ModuleCat.{u+1} R))
      ((lowerDiagFunctor (D₀ := Dᵒᵖ) R).mapDerivedCategory.obj K) := by
  let e := liftEquiv R
  let E := e.congrRight (E := Dᵒᵖ)
  let a : E.inverse ⊣ lowerDiagFunctor (D₀ := Dᵒᵖ) R := E.symm.toAdjunction
  have ha : E.inverse.Additive := a.left_adjoint_additive
  have hl : PreservesFiniteLimits E.inverse := inferInstance
  have hc : PreservesFiniteColimits E.inverse := inferInstance
  have hf : e.inverse.Additive := inferInstanceAs (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv.{u,u+1} (R := R)).symm.symm.toRingHom).Additive
  refine local_rightAdjoint _ (presheafToSheaf J (ModuleCat.{u+1} (ULift.{u+1} R)))
    a.mapDerivedCategory (fun T => ?_) h
  exact (killed_transport _ _ E.inverse (sheaf_zero_iff J e.inverse) T).mp
end Lift

end Masullo.Foundations.PrismaticSite.DiagramExtension
end
end
