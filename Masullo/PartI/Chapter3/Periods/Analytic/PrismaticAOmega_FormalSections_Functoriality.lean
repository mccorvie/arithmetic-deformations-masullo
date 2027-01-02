module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_LocalizedDirect
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackFinal_Change

/-!
# Composition of pullbacks on formal sections

Paper: Complete, Theorem I.3.5.3.1, p. 102. The composition law for the geometric pullbacks on
formal sections of `AΩ` is reduced to two coherence laws for direct images: one for the
completed period complex before décalage, one for the comparison of décalage with direct images.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Stacks.DerivedFunctor Masullo.ADI.Scholze Analytification ProEtale
open PullbackClosure PullbackFinal ProperPullback
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued TensorProduct
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 10000] directSheafify

section Laws

variable {C B T : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (N : GrothendieckTopology T)
    (A : Type 1) [CommRing A] (x : A) (u : C ⥤ B) (v : B ⥤ T) (w : C ⥤ T)
    [u.IsContinuous J K] [v.IsContinuous K N] [w.IsContinuous J N]
    [RepresentablyFlat u] [RepresentablyFlat v] [RepresentablyFlat w] (e : u ⋙ v ≅ w)

/-- The comparison of décalage with direct images respects composition of site maps. -/
@[expose] def EtaPushComposition : Prop :=
  ∀ X : DerivedCategory (Sheaf N (ModuleCat.{1} A)),
    (sheafifiedEtaPush J N A x w).app X ≫
      (derivedPushTriangle J K N A u v w e).hom.app ((sheafifiedEta N A x).obj X) =
    (sheafifiedEta J A x).map ((derivedPushTriangle J K N A u v w e).hom.app X) ≫
      (sheafifiedEtaPush J K A x u).app ((derivedPush K N A v).obj X) ≫
        (derivedPush J K A u).map ((sheafifiedEtaPush K N A x v).app X)

/-- Compose two maps into direct images and apply décalage. -/
theorem etaPush_comp (h : EtaPushComposition J K N A x u v w e)
    {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    {Z : DerivedCategory (Sheaf N (ModuleCat.{1} A))}
    (f : X ⟶ (derivedPush J K A u).obj Y) (g : Y ⟶ (derivedPush K N A v).obj Z)
    (k : X ⟶ (derivedPush J N A w).obj Z)
    (hk : k ≫ (derivedPushTriangle J K N A u v w e).hom.app Z =
      f ≫ (derivedPush J K A u).map g) :
    sectionsMap J N A w ((sheafifiedEta J A x).map k ≫ (sheafifiedEtaPush J N A x w).app Z) =
      sectionsMap J K A u ((sheafifiedEta J A x).map f ≫ (sheafifiedEtaPush J K A x u).app Y) ≫
        sectionsMap K N A v
          ((sheafifiedEta K A x).map g ≫ (sheafifiedEtaPush K N A x v).app Z) := by
  rw [← sectionsMap_comp J K N A u v w e]
  apply congrArg (sectionsMap J N A w)
  have n : (sheafifiedEta J A x).map ((derivedPush J K A u).map g) ≫
      (sheafifiedEtaPush J K A x u).app ((derivedPush K N A v).obj Z) =
      (sheafifiedEtaPush J K A x u).app Y ≫
        (derivedPush J K A u).map ((sheafifiedEta K A x).map g) :=
    (sheafifiedEtaPush J K A x u).naturality g
  rw [← cancel_mono ((derivedPushTriangle J K N A u v w e).hom.app ((sheafifiedEta N A x).obj Z))]
  have t := (derivedPushTriangle J K N A u v w e).inv_hom_id_app ((sheafifiedEta N A x).obj Z)
  simp only [Category.assoc]
  erw [h Z, t, Category.comp_id, ← Category.assoc, ← Functor.map_comp, hk, Functor.map_comp,
    Functor.map_comp, Category.assoc, reassoc_of% n]

end Laws

section Paste

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (U : 𝒞 ⥤ 𝒟)

private theorem pasteTransfer {X₁ X₂ X₃ : 𝒞} {Y₁ Y₂ Y₃ : 𝒟} {i₁ : Y₁ ⟶ U.obj X₁}
    {i₂ : Y₂ ⟶ U.obj X₂} {i₃ : Y₃ ⟶ U.obj X₃} {k : Y₁ ⟶ Y₃} {f : Y₁ ⟶ Y₂} {g : Y₂ ⟶ Y₃}
    {k' : X₁ ⟶ X₃} {f' : X₁ ⟶ X₂} {g' : X₂ ⟶ X₃} (hk : k ≫ i₃ = i₁ ≫ U.map k')
    (hf : f ≫ i₂ = i₁ ≫ U.map f') (hg : g ≫ i₃ = i₂ ≫ U.map g') (h : k' = f' ≫ g') :
    k ≫ i₃ = (f ≫ g) ≫ i₃ := by
  rw [hk, h, U.map_comp, Category.assoc, hg, ← Category.assoc, ← Category.assoc, hf]

end Paste

section Formal

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} {r : W ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    (D : ModelCover p) (E : ModelCover q) (F : ModelCover r)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]
    [AlgebraicGeometry.IsSeparated r]

local notation "A" => (ULift (Ainf c) : Type 1)

/-- The direct image maps of completed period complexes respect composition of models. -/
@[expose] def PeriodPushComposition (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W) (hg : g ≫ r = q)
    (hfg : (f ≫ g) ≫ r = p) : Prop :=
  beforeEtaPush c D F (f ≫ g) hfg ≫
      (derivedPushTriangle (formalZariski r) (formalZariski q) (formalZariski p) A
        (formalOpenMap g hg) (formalOpenMap f hf) (formalOpenMap (f ≫ g) hfg)
        (Iso.refl _)).hom.app ((RνFormal A D).obj (formalPeriodComplex c D)) =
    beforeEtaPush c E F g hg ≫
      (derivedPush (formalZariski r) (formalZariski q) A (formalOpenMap g hg)).map
        (beforeEtaPush c D E f hf)

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. Pullbacks on formal sections compose, given the
two coherence laws for direct images. No comparison with prismatic cohomology is used. -/
theorem formalSections_pullback_comp_of_laws (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W)
    (hg : g ≫ r = q) (hfg : (f ≫ g) ≫ r = p)
    (h₁ : PeriodPushComposition c D E F f hf g hg hfg)
    (h₂ : EtaPushComposition (formalZariski r) (formalZariski q) (formalZariski p) A
      (periodMu c) (formalOpenMap g hg) (formalOpenMap f hf) (formalOpenMap (f ≫ g) hfg)
      (Iso.refl _)) :
    formalSections_pullback c D F (f ≫ g) hfg =
      formalSections_pullback c E F g hg ≫ formalSections_pullback c D E f hf := by
  let U := Functor.mapDerivedCategory (ModuleCat.restrictScalars.{1}
    (ULift.ringEquiv (R := Ainf c)).symm.toRingHom)
  have h : etaTransfer c D F (f ≫ g) hfg = etaTransfer c E F g hg ≫ etaTransfer c D E f hf :=
    etaPush_comp _ _ _ A (periodMu c) (formalOpenMap g hg) (formalOpenMap f hf)
      (formalOpenMap (f ≫ g) hfg) (Iso.refl _) h₂ _ _ _ h₁
  apply (cancel_mono (U.map (etaPresentation c D).hom)).mp
  have a := formalSections_pullback_transfer c D F (f ≫ g) hfg
  have b := formalSections_pullback_transfer c E F g hg
  have d := formalSections_pullback_transfer c D E f hf
  exact pasteTransfer U a b d h

/-- The identity law follows from the composition law once the pullback along the identity is
known to be invertible. -/
theorem formalSections_pullback_id_of_laws
    (hc : (𝟙 Y ≫ 𝟙 Y) ≫ p = p)
    (h₁ : PeriodPushComposition c D D D (𝟙 Y) (Category.id_comp p) (𝟙 Y) (Category.id_comp p) hc)
    (h₂ : EtaPushComposition (formalZariski p) (formalZariski p) (formalZariski p) A
      (periodMu c) (formalOpenMap (𝟙 Y) (Category.id_comp p))
      (formalOpenMap (𝟙 Y) (Category.id_comp p)) (formalOpenMap (𝟙 Y ≫ 𝟙 Y) hc) (Iso.refl _))
    (hi : IsIso (formalSections_pullback c D D (𝟙 Y) (Category.id_comp p))) :
    formalSections_pullback c D D (𝟙 Y) (Category.id_comp p) = 𝟙 _ := by
  have h := formalSections_pullback_comp_of_laws c D D D (𝟙 Y) (Category.id_comp p) (𝟙 Y)
    (Category.id_comp p) hc h₁ h₂
  have e : formalSections_pullback c D D (𝟙 Y ≫ 𝟙 Y) hc =
      formalSections_pullback c D D (𝟙 Y) (Category.id_comp p) := by
    congr 1
  rw [e] at h
  exact ((cancel_epi _).mp ((Category.comp_id _).trans h)).symm

local notation "base" E:max => Analytification.sp (algebraMap 𝒪[Cyclo.C c]
  (𝒪[Cyclo.C c] ⊗[ℤ] CommRingCat.carrier
    (ObjectProperty.FullSubcategory.obj (E : smoothZ.FullSubcategory))))

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. The composition law on smooth integral algebras,
in the form of `formalSections_pullback_comp`, given the two coherence laws. -/
theorem smooth_pullback_comp_of_laws {E B R : smoothZ.FullSubcategory} (u : E ⟶ B) (v : B ⟶ R)
    (hc : (smoothModelMap c v ≫ smoothModelMap c u) ≫ base E = base R)
    (h₁ : PeriodPushComposition c (smoothModel c R) (smoothModel c B) (smoothModel c E)
      (smoothModelMap c v) (smoothModelMap_over c v) (smoothModelMap c u)
      (smoothModelMap_over c u) hc)
    (h₂ : EtaPushComposition (formalZariski (base E)) (formalZariski (base B))
      (formalZariski (base R)) A (periodMu c)
      (formalOpenMap (smoothModelMap c u) (smoothModelMap_over c u))
      (formalOpenMap (smoothModelMap c v) (smoothModelMap_over c v))
      (formalOpenMap (smoothModelMap c v ≫ smoothModelMap c u) hc) (Iso.refl _)) :
    formalSections_pullback c (smoothModel c R) (smoothModel c E)
        (smoothModelMap c (u ≫ v)) (smoothModelMap_over c (u ≫ v)) =
      formalSections_pullback c (smoothModel c B) (smoothModel c E)
          (smoothModelMap c u) (smoothModelMap_over c u) ≫
        formalSections_pullback c (smoothModel c R) (smoothModel c B)
          (smoothModelMap c v) (smoothModelMap_over c v) := by
  have e : smoothModelMap c (u ≫ v) = smoothModelMap c v ≫ smoothModelMap c u := by
    erw [smoothModelMap, Functor.map_comp, smoothModelMap, smoothModelMap, ← sp_comp]
    rfl
  rw [← formalSections_pullback_comp_of_laws c (smoothModel c R) (smoothModel c B)
    (smoothModel c E) (smoothModelMap c v) (smoothModelMap_over c v) (smoothModelMap c u)
    (smoothModelMap_over c u) hc h₁ h₂]
  congr 1

end Formal

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
