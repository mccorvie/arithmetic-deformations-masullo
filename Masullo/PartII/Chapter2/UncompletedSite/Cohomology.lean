module

public import Masullo.Foundations.ChartSite.Cohomology
public import Masullo.PartII.Chapter2.UncompletedSite.RingSheaf

/-! # Derived sections, the Čech–Alexander diagram and the comparison with the derived limit (Lemma II.2.1.2.1, p. 159).

Part of `Masullo.PartII.Chapter2.UncompletedSite`. The declarations instantiate
`Masullo.Foundations.ChartSite.Cohomology` at the diagram of rings `levelFunctor f N k`. -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open TauCeti AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A]
variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

-- The instances of the generic site apply to every essentially small category. They get a low
-- priority here, so that elsewhere in Part II instance search still finds the same terms as
-- without them.
attribute [instance 10] Foundations.ChartSite.instHasSheafifyModule
  Foundations.ChartSite.instHasLimitsModule Foundations.ChartSite.instGrothendieckSheaf
  Foundations.ChartSite.instGrothendieckDiagram Foundations.ChartSite.instLimAdditive
  Foundations.ChartSite.instGlobalSectionsAdditive

section Derived

open Limits

attribute [local instance] HasDerivedCategory.standard

variable (A) {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u} C]

/-- Sheafification for `A`-modules on an essentially small site. -/
instance instHasSheafifyModule (J : GrothendieckTopology C) : HasSheafify J (ModuleCat.{u} A) :=
  Foundations.ChartSite.instHasSheafifyModule A J

/-- Limits of `A`-modules over an essentially small category. -/
instance instHasLimitsModule : HasLimitsOfShape C (ModuleCat.{u} A) :=
  Foundations.ChartSite.instHasLimitsModule A

/-- Sheaves of `A`-modules form a Grothendieck abelian category. -/
instance instGrothendieckSheaf (J : GrothendieckTopology C) :
    IsGrothendieckAbelian.{u} (Sheaf J (ModuleCat.{u} A)) :=
  Foundations.ChartSite.instGrothendieckSheaf A J

/-- Diagrams of `A`-modules form a Grothendieck abelian category. -/
instance instGrothendieckDiagram : IsGrothendieckAbelian.{u} (C ⥤ ModuleCat.{u} A) :=
  Foundations.ChartSite.instGrothendieckDiagram A

/-- Limits of `A`-modules are additive. -/
instance instLimAdditive : (lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A).Additive :=
  Foundations.ChartSite.instLimAdditive A

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Global sections of a sheaf of `A`-modules: the limit
of its values over the whole site (which need not have a final object). -/
@[expose] def globalSections (J : GrothendieckTopology C) :
    Sheaf J (ModuleCat.{u} A) ⥤ ModuleCat.{u} A :=
  Foundations.ChartSite.globalSections A J

/-- Global sections are additive. -/
instance instGlobalSectionsAdditive (J : GrothendieckTopology C) :
    (globalSections A J).Additive :=
  Foundations.ChartSite.instGlobalSectionsAdditive A J

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The derived global sections `RΓ` on bounded below
complexes of sheaves of `A`-modules. -/
@[expose] def derivedGlobalSections (J : GrothendieckTopology C) :
    DerivedCategory.Plus (Sheaf J (ModuleCat.{u} A)) ⥤ DerivedCategory.Plus (ModuleCat.{u} A) :=
  (globalSections A J).rightDerivedFunctorPlus

variable (C) in
/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The derived limit of bounded below complexes of
diagrams of `A`-modules. -/
@[expose] def derivedLimit :
    DerivedCategory.Plus (C ⥤ ModuleCat.{u} A) ⥤ DerivedCategory.Plus (ModuleCat.{u} A) :=
  (lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A).rightDerivedFunctorPlus

end Derived

/-- An `A`-algebra as a module by restriction of scalars along its structure map. -/
@[expose] def restrictSelf (B : CommAlgCat.{u} A) (φ : A →+* B) (h : φ = algebraMap A B) :
    (ModuleCat.restrictScalars φ).obj (ModuleCat.of B B) ⟶ ModuleCat.of A B :=
  Foundations.ChartSite.restrictSelf B φ h

/-- An affine scheme as an object of its own small étale site. -/
@[expose] def AffineEtale.whole (R : CommRingCat.{u}) : (Spec R).AffineEtale :=
  Foundations.ChartSite.AffineEtale.whole R

/-! ### The Čech–Alexander complexes of the presentations -/

section Normalization

open Masullo.ADIII

/-- The alternating sum of cofaces preserves normalized cochains. -/
theorem cofaceSum_mem (M : CosimplicialObject (ModuleCat.{u} A)) (a : ℕ) (x : M.obj (.mk a))
    (hx : x ∈ cosimplicialNormSubmodule M a) :
    cosimplicialCofaceSum M a x ∈ cosimplicialNormSubmodule M (a + 1) :=
  Foundations.ChartSite.cofaceSum_mem M a x hx

/-- The alternating sum of cofaces squares to zero. -/
theorem cofaceSum_cofaceSum (M : CosimplicialObject (ModuleCat.{u} A)) (a : ℕ)
    (x : M.obj (.mk a)) : cosimplicialCofaceSum M (a + 1) (cosimplicialCofaceSum M a x) = 0 :=
  Foundations.ChartSite.cofaceSum_cofaceSum M a x

/-- Maps of cosimplicial modules preserve normalized cochains. -/
theorem normMap_mem {M M' : CosimplicialObject (ModuleCat.{u} A)} (g : M ⟶ M') (a : ℕ)
    (x : M.obj (.mk a)) (hx : x ∈ cosimplicialNormSubmodule M a) :
    (g.app (.mk a)).hom x ∈ cosimplicialNormSubmodule M' a :=
  Foundations.ChartSite.normMap_mem g a x hx

/-- Maps of cosimplicial modules commute with the alternating sum of cofaces. -/
theorem normMap_cofaceSum {M M' : CosimplicialObject (ModuleCat.{u} A)} (g : M ⟶ M') (a : ℕ)
    (x : M.obj (.mk a)) : (g.app (.mk (a + 1))).hom (cosimplicialCofaceSum M a x) =
      cosimplicialCofaceSum M' a ((g.app (.mk a)).hom x) :=
  Foundations.ChartSite.normMap_cofaceSum g a x

variable {D : Type*} [Category* D]

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The totalization `Tot` of a diagram of
cosimplicial `A`-modules by normalized cochains, as a complex of diagrams. In degree `a` it is the
intersection of the kernels of the codegeneracies, with the alternating sum of the cofaces as
differential. -/
@[expose] def normalizedCochains (F : D ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    CochainComplex (D ⥤ ModuleCat.{u} A) ℕ :=
  Foundations.ChartSite.normalizedCochains F

end Normalization

section Cohomology

open Limits

attribute [local instance] HasDerivedCategory.standard

/-- An object as a complex in degree zero. -/
@[expose] def inDegreeZero {C : Type*} [Category* C] [Abelian C] (M : C) : CochainComplex.Plus C :=
  Foundations.ChartSite.inDegreeZero M

variable (f)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The diagram `(U, V, a, r) ↦ B^a_{U,V,r}` of
`A`-modules. -/
@[expose] def levelModules : (Chart f × SimplexCategory) × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A :=
  Foundations.ChartSite.levelModules (I := (Chart f × SimplexCategory) × ℕ+ᵒᵈ) (levelFunctor f N k)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. (II.1.6.1.1) The cosimplicial modules
`D^a_{U,V} = lim_r B^a_{U,V,r}`, functorially in `(U, V)`. -/
@[expose] def completedLevels : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A) :=
  Functor.curry.obj (Functor.curry.obj (levelModules f N k) ⋙ lim)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The diagram of complexes
`(U, V) ↦ C_{H_A,V}(Γ(U, O_U)) = Tot(D^•_{U,V})`, placed in nonnegative degrees. -/
@[expose] def cechDiagram : CochainComplex.Plus (Chart f ⥤ ModuleCat.{u} A) :=
  Foundations.ChartSite.cechDiagram (C := Chart f) (levelFunctor f N k)

/-- The complex `O_fac[0]`. -/
@[expose] def structureComplex :
    CochainComplex.Plus (Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A)) :=
  Foundations.ChartSite.structureComplex (levelFunctor f N k)

/-- Paper: Complete Definition II.2.1.1.1, p. 158. (II.2.1.1.1) The cohomology
`C_A^fac(X) = RΓ(𝒫_fac(X/A), O_fac)`. Deviation (generality): `f` is an arbitrary morphism to
`Spec (A/I)`; the paper takes `X` smooth over `A₀`, which is the hypothesis `[Smooth f]` of the
comparison theorems. -/
@[expose] def siteCohomology : DerivedCategory.Plus (ModuleCat.{u} A) :=
  (derivedGlobalSections A (EtaleChart.topology f N k)).obj
    (DerivedCategory.Plus.Q.obj (structureComplex f N k))

variable {f} in
/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The object `W = T_i` of the site. -/
@[expose] def EtaleChart.whole (i : Index f) : EtaleChart f N k :=
  Foundations.ChartSite.EtaleChart.whole (levelFunctor f N k) i

variable {f} in
/-- On `T_i` the structure map of `O_fac` is that of `B^a_{U,V,r}`. -/
theorem EtaleChart.scalars_whole (i : Index f) : EtaleChart.scalars N k (.whole N k i) =
    algebraMap A ((levelFunctor f N k).obj i) :=
  Foundations.ChartSite.EtaleChart.scalars_whole (levelFunctor f N k) i

variable {f} in
/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The identification
`Γ(T_i, O_fac) = B^a_{U,V,r}` of `A`-modules. -/
@[expose] def EtaleChart.sectionsWhole (i : Index f) :
    (EtaleChart.structureSheaf f N k).obj.obj (op (.whole N k i)) ⟶ (levelModules f N k).obj i :=
  Foundations.ChartSite.EtaleChart.sectionsWhole (levelFunctor f N k) i

variable {f} in
/-- The value in `B^a_{U,V,r}` of a global section of `O_fac`, i.e. of a degree-zero cochain of
`Γ(O_fac[0])`. -/
@[expose] def sectionAt (i : Index f) :
    ((globalSections A (EtaleChart.topology f N k)).mapCochainComplexPlus.obj
      (structureComplex f N k)).obj.X 0 ⟶ (levelModules f N k).obj i :=
  Foundations.ChartSite.sectionAt (levelFunctor f N k) i

variable {f} in
/-- The component in `B^0_{U,V,r}` of a degree-zero cochain in `lim_{(U,V)} C_{H_A,V}(Γ(U,
O_U))`. -/
@[expose] def cochainAt (C : Chart f) (r : ℕ+) :
    ((lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj
      (cechDiagram f N k)).obj.X 0 ⟶ (levelModules f N k).obj ((C, .mk 0), OrderDual.toDual r) :=
  Foundations.ChartSite.cochainAt (C := Chart f) (levelFunctor f N k) C r

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. First step of the proof: restriction to the charts
preserves injectives and the affine `T_i` have no higher cohomology, so `C_A^fac(X)` is the derived
limit of the rings `B^a_{U,V,r}` over all indices. The equivalence `e` is compatible with the
restriction `ν` of ordinary global sections to the `T_i`. -/
theorem sections_over_charts [Smooth f] :
    ∃ (ν : (globalSections A (EtaleChart.topology f N k)).mapCochainComplexPlus.obj
          (structureComplex f N k) ⟶
        (lim : (Index f ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj
          (inDegreeZero (levelModules f N k)))
      (e : siteCohomology f N k ≅ (derivedLimit A (Index f)).obj (DerivedCategory.Plus.Q.obj
        (inDegreeZero (levelModules f N k)))),
      (∀ i : Index f, ν.hom.f 0 ≫
          lim.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (levelModules f N k)).hom ≫
            limit.π (levelModules f N k) i = sectionAt N k i) ∧
      (globalSections A (EtaleChart.topology f N k)).rightDerivedFunctorPlusUnit.app _ ≫ e.hom =
        DerivedCategory.Plus.Q.map ν ≫
          (lim : (Index f ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _ :=
  Foundations.ChartSite.sections_over_charts (levelFunctor f N k)

end Cohomology

end Masullo.PartII.Chapter2
