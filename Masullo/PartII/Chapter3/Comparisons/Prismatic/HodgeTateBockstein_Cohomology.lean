module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Triangle

/-!
# The Bockstein on cohomology sheaves

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17346–17423).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Section 6.

`sheafBockstein` is the connecting map `Hʲ(K̄) ⟶ Hʲ⁺¹(K̄) ⊗ L` of the conormal triangle on
cohomology sheaves, as a map of sheaves of `S`-modules, and `sheafBocksteinLinear` is the same map
as a map of sheaves of `T`-modules. `moduleBockstein` is the connecting map
`Hʲ(T ⊗ᴸ RΓ_Δ(V)) ⟶ Hʲ⁺¹(T ⊗ᴸ RΓ_Δ(V)) ⊗ L` of the prismatic cohomology of a chart `V`.
`sheafBockstein_chart` proves that the maps from classes on charts to sections of the cohomology
sheaves carry one to the other, without a sign.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.DiagramExtension
open Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.Foundations.PrismaticSite.ContinuousForms (tensorFunctor tensorFunctor_isEquivalence)
open Masullo.ADIV.PrimeComparison.HodgeTateChart
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u
attribute [local instance] HasDerivedCategory.standard

section Modules

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (c : ConormalData R S T)

/-- The cohomology of the derived reduction of a complex. -/
@[expose] def reducedCohomology (K : DerivedCategory (ModuleCat.{u+1} R)) (j : ℕ) :
    ModuleCat.{u+1} T :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u+1} T) (j : ℤ)).obj
    ((totalDerivedExtensionScalars.{u,u,u+1} c.ρ).functor.obj K)

/-- The map of cohomology of derived reductions induced by a morphism. -/
@[expose] def reducedCohomologyMap {K K' : DerivedCategory (ModuleCat.{u+1} R)} (f : K ⟶ K')
    (j : ℕ) : reducedCohomology c K j ⟶ reducedCohomology c K' j :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u+1} T) (j : ℤ)).map
    ((totalDerivedExtensionScalars.{u,u,u+1} c.ρ).functor.map f)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The Bockstein `Hʲ(T ⊗ᴸ K) ⟶ Hʲ⁺¹(T ⊗ᴸ K) ⊗ L` of a
complex `K`: the connecting map of its conormal sequence. -/
@[expose] def moduleBockstein (hc : c.Principal) (K : DerivedCategory (ModuleCat.{u+1} R)) (j : ℕ) :
    (ModuleCat.restrictScalars.{u+1} c.τ).obj (reducedCohomology c K j) ⟶
      c.twist.obj (reducedCohomology c K (j + 1)) :=
  ((ModuleCat.restrictScalars.{u+1} c.τ).mapDerivedCategoryHomologyIso (j : ℤ)).inv.app
      ((totalDerivedExtensionScalars.{u,u,u+1} c.ρ).functor.obj K) ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) 0).shiftMap
      ((moduleData c hc).sequence.conn.app K) (j : ℤ) ((j + 1 : ℕ) : ℤ) (by lia) ≫
    (c.twist.mapDerivedCategoryHomologyIso ((j + 1 : ℕ) : ℤ)).hom.app
      ((totalDerivedExtensionScalars.{u,u,u+1} c.ρ).functor.obj K)

private theorem paste_natural {C : Type*} [Category* C] {a b d e a' b' d' e' : C}
    {i : a ⟶ b} {s : b ⟶ d} {h : d ⟶ e} {i' : a' ⟶ b'} {s' : b' ⟶ d'} {h' : d' ⟶ e'}
    {f : a ⟶ a'} {f₁ : b ⟶ b'} {f₂ : d ⟶ d'} {f₃ : e ⟶ e'} (h₁ : f ≫ i' = i ≫ f₁)
    (h₂ : f₁ ≫ s' = s ≫ f₂) (h₃ : f₂ ≫ h' = h ≫ f₃) :
    f ≫ i' ≫ s' ≫ h' = (i ≫ s ≫ h) ≫ f₃ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

/-- The Bockstein is natural in the complex. -/
theorem moduleBockstein_natural (hc : c.Principal) {K K' : DerivedCategory (ModuleCat.{u+1} R)}
    (f : K ⟶ K') (j : ℕ) :
    (ModuleCat.restrictScalars.{u+1} c.τ).map (reducedCohomologyMap c f j) ≫
        moduleBockstein c hc K' j =
      moduleBockstein c hc K j ≫ c.twist.map (reducedCohomologyMap c f (j + 1)) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) 0
  let g := (totalDerivedExtensionScalars.{u,u,u+1} c.ρ).functor.map f
  have hj : (1 : ℤ) + j = ((j + 1 : ℕ) : ℤ) := by lia
  have n := (moduleData c hc).sequence.conn.naturality f
  refine paste_natural
    (((ModuleCat.restrictScalars.{u+1} c.τ).mapDerivedCategoryHomologyIso (j : ℤ)).inv.naturality g)
    ?_ ((c.twist.mapDerivedCategoryHomologyIso ((j + 1 : ℕ) : ℤ)).hom.naturality g)
  exact (H.shiftMap_comp' _ _ _ _ hj).symm.trans ((congrArg (fun t => H.shiftMap
    (show ShiftedHom _ _ (1 : ℤ) from t) (j : ℤ) ((j + 1 : ℕ) : ℤ) hj) n).trans
      (H.shiftMap_comp _ _ _ _ hj))

end Modules

section Charts

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)
  {S T : Type u} [CommRing S] [CommRing T] (c : ConormalData P.obj.carrier S T)

/-- Classes of the reduced prismatic cohomology of a chart, as sections of the cohomology sheaf. -/
@[expose] def reducedClass (V : FormalEt X) (j : ℕ) :
    reducedCohomology c (RGammaDelta P V.obj) j ⟶
      ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u+1} T)) (j : ℤ)).obj
        (reducedSheaf X c.ρ)).obj.obj (op V) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u+1} T) (j : ℤ)).map (reducedComparison X c.ρ V) ≫
    (toCohomologySheaf X T (reducedSheaf X c.ρ) j).app (op V)

private theorem paste_restrict {C C' : Type*} [Category* C] [Category* C'] (H : C ⥤ C')
    {a b d e : C} {f g : C'} {x : a ⟶ b} {r : b ⟶ d} {p : a ⟶ e} {y : e ⟶ d} {t : H.obj d ⟶ f}
    {t' : H.obj b ⟶ g} {q : g ⟶ f} (h : x ≫ r = p ≫ y) (h' : H.map r ≫ t = t' ≫ q) :
    (H.map x ≫ t') ≫ q = H.map p ≫ H.map y ≫ t := by
  rw [Category.assoc, ← h', ← H.map_comp_assoc, h, H.map_comp_assoc]

/-- The classes are compatible with restriction between charts. -/
theorem reducedClass_restrict {V W : FormalEt X} (f : V ⟶ W) (j : ℕ) :
    reducedClass X c W j ≫
        ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u+1} T)) (j : ℤ)).obj
          (reducedSheaf X c.ρ)).obj.map f.op =
      reducedCohomologyMap c (deltaPullback P f.left) j ≫ reducedClass X c V j :=
  paste_restrict _ (reducedComparison_natural X c.ρ f) (toCohomologySheaf_restrict X T _ j f)

private theorem paste_class {C C' : Type*} [Category* C] [Category* C'] {H : C ⥤ C'}
    {a b d : C} {e f g h' : C'} {i : e ⟶ H.obj a} {i' : f ⟶ H.obj b} {x : e ⟶ f} {x' : a ⟶ b}
    {y : b ⟶ d} {t : H.obj d ⟶ g} {q : g ⟶ h'} {z : f ⟶ h'} (h₁ : x ≫ i' = i ≫ H.map x')
    (h₂ : i' ≫ H.map y ≫ t ≫ q = z) : x ≫ z = i ≫ H.map (x' ≫ y) ≫ t ≫ q := by
  rw [← h₂, reassoc_of% h₁, H.map_comp_assoc]

/-- A coefficient functor applied to the classes of a chart. -/
theorem reducedClass_change (Φ : ModuleCat.{u+1} T ⥤ ModuleCat.{u+1} S) [Φ.Additive]
    [Φ.IsRightAdjoint] [Φ.IsLeftAdjoint] (V : FormalEt X) (j : ℕ) :
    Φ.map (reducedClass X c V j) =
      (Φ.mapDerivedCategoryHomologyIso (j : ℤ)).inv.app
          ((totalDerivedExtensionScalars.{u,u,u+1} c.ρ).functor.obj (RGammaDelta P V.obj)) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) (j : ℤ)).map
          (coefComparison X c Φ V) ≫
        (toCohomologySheaf X S ((sheafCoef Φ (JEt X)).mapDerivedCategory.obj
          (reducedSheaf X c.ρ)) j).app (op V) ≫
        (cohomologyChange X Φ (reducedSheaf X c.ρ) j).hom.hom.app (op V) :=
  (Φ.map_comp _ _).trans (paste_class
    ((Φ.mapDerivedCategoryHomologyIso (j : ℤ)).inv.naturality (reducedComparison X c.ρ V))
    (toCohomologySheaf_change_app X Φ (reducedSheaf X c.ρ) j V))

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The Bockstein `Hʲ(K̄) ⟶ Hʲ⁺¹(K̄) ⊗ L` on cohomology
sheaves: the connecting map of the conormal triangle. -/
@[expose] def sheafBockstein (hc : c.Principal) (j : ℕ) :
    (sheafRestrict (JEt X) c.τ).obj
        ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u+1} T)) (j : ℤ)).obj
          (reducedSheaf X c.ρ)) ⟶
      (sheafCoef c.twist (JEt X)).obj
        ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u+1} T))
          ((j + 1 : ℕ) : ℤ)).obj (reducedSheaf X c.ρ)) :=
  (cohomologyChange X (ModuleCat.restrictScalars.{u+1} c.τ) (reducedSheaf X c.ρ) j).inv ≫
    DerivedCategory.HomologySequence.δ (conormalTriangle X c hc) (j : ℤ) ((j + 1 : ℕ) : ℤ)
      (by lia) ≫
    (cohomologyChange X c.twist (reducedSheaf X c.ρ) (j + 1)).hom

private theorem paste_bockstein {C : Type*} [Category* C] {a b d e f g h k m n o : C}
    {i : a ⟶ b} {x : b ⟶ d} {t : d ⟶ e} {q : e ⟶ f} {q' : f ⟶ e} {δ : e ⟶ g} {r : g ⟶ h}
    {s : d ⟶ k} {t' : k ⟶ g} {s' : b ⟶ m} {x' : m ⟶ k} {v : m ⟶ n} {v' : n ⟶ m} {z : n ⟶ o}
    {w : o ⟶ h} (hq : q ≫ q' = 𝟙 e) (h₁ : s ≫ t' = t ≫ δ) (h₂ : x ≫ s = s' ≫ x')
    (hv : v ≫ v' = 𝟙 m) (h₃ : z ≫ w = v' ≫ x' ≫ t' ≫ r) :
    (i ≫ x ≫ t ≫ q) ≫ q' ≫ δ ≫ r = (i ≫ s' ≫ v) ≫ z ≫ w := by
  simp only [Category.assoc, reassoc_of% hq, h₃, reassoc_of% hv, ← reassoc_of% h₂, reassoc_of% h₁]

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. On classes of the reduced prismatic cohomology of a
chart, the Bockstein of the cohomology sheaves is the Bockstein of the complex `RΓ_Δ(V)`. There is
no sign. -/
theorem sheafBockstein_chart (hc : c.Principal) (V : FormalEt X) (j : ℕ) :
    (ModuleCat.restrictScalars.{u+1} c.τ).map (reducedClass X c V j) ≫
        (sheafBockstein X c hc j).hom.app (op V) =
      moduleBockstein c hc (RGammaDelta P V.obj) j ≫
        c.twist.map (reducedClass X c V (j + 1)) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) 0
  have hj : (1 : ℤ) + j = ((j + 1 : ℕ) : ℤ) := by lia
  have hq := NatTrans.congr_app (congrArg InducedCategory.Hom.hom (cohomologyChange X
    (ModuleCat.restrictScalars.{u+1} c.τ) (reducedSheaf X c.ρ) j).hom_inv_id) (op V)
  have h₂ := (H.shiftMap_comp' (coefComparison X c (ModuleCat.restrictScalars.{u+1} c.τ) V)
    (ShiftedHom.map (conormalConnecting X c hc) (chartSections X S V)) _ _ hj).symm.trans
    ((congrArg (fun t => H.shiftMap (show ShiftedHom _ _ (1 : ℤ) from t) (j : ℤ)
      ((j + 1 : ℕ) : ℤ) hj) (conormalTriangle_chart X c hc V)).trans (H.shiftMap_comp _ _ _ _ hj))
  rw [reducedClass_change X c (ModuleCat.restrictScalars.{u+1} c.τ) V j]
  refine (paste_bockstein (w := 𝟙 _) hq
    (toCohomologySheaf_connecting X S (conormalTriangle X c hc) j V) h₂
    (Iso.hom_inv_id_app (c.twist.mapDerivedCategoryHomologyIso ((j + 1 : ℕ) : ℤ)) _)
    ((Category.comp_id _).trans (reducedClass_change X c c.twist V (j + 1)))).trans ?_
  exact congrArg (_ ≫ ·) (Category.comp_id _)

end Charts

section Linear

variable {S T : Type u} [CommRing S] [CommRing T]

/-- An `S`-linear map between `T`-modules is `T`-linear if `S → T` is surjective. -/
@[expose] def linearModule (τ : S →+* T) (hτ : Function.Surjective τ) {M N : ModuleCat.{u+1} T}
    (φ : (ModuleCat.restrictScalars.{u+1} τ).obj M ⟶ (ModuleCat.restrictScalars.{u+1} τ).obj N) :
    M ⟶ N :=
  ModuleCat.ofHom
    { toFun := fun x => φ.hom x
      map_add' := fun x y => map_add φ.hom x y
      map_smul' := fun t x => by
        obtain ⟨s, rfl⟩ := hτ t
        exact φ.hom.map_smul s x }

theorem linearModule_restrict (τ : S →+* T) (hτ : Function.Surjective τ)
    {M N : ModuleCat.{u+1} T}
    (φ : (ModuleCat.restrictScalars.{u+1} τ).obj M ⟶ (ModuleCat.restrictScalars.{u+1} τ).obj N) :
    (ModuleCat.restrictScalars.{u+1} τ).map (linearModule τ hτ φ) = φ := by rfl

variable {D : Type (u+1)} [SmallCategory D] (J : GrothendieckTopology D)

/-- An `S`-linear map between sheaves of `T`-modules is `T`-linear if `S → T` is surjective. -/
@[expose] def linearSheaf (τ : S →+* T) (hτ : Function.Surjective τ)
    {F G : Sheaf J (ModuleCat.{u+1} T)}
    (φ : (sheafRestrict J τ).obj F ⟶ (sheafRestrict J τ).obj G) : F ⟶ G where
  hom :=
    { app := fun V => linearModule τ hτ (φ.hom.app V)
      naturality := fun _ _ f => ModuleCat.hom_ext (LinearMap.ext fun x =>
        ConcreteCategory.congr_hom (φ.hom.naturality f) x) }

theorem linearSheaf_restrict (τ : S →+* T) (hτ : Function.Surjective τ)
    {F G : Sheaf J (ModuleCat.{u+1} T)}
    (φ : (sheafRestrict J τ).obj F ⟶ (sheafRestrict J τ).obj G) :
    (sheafRestrict J τ).map (linearSheaf J τ hτ φ) = φ := by rfl

instance tensorFunctor_isRightAdjoint (L : ModuleCat.{u} T) [Module.Invertible T L] :
    (tensorFunctor.{u} L).IsRightAdjoint := by
  have := tensorFunctor_isEquivalence L
  infer_instance

theorem ConormalData.quotient_surjective {R : Type u} [CommRing R] (c : ConormalData R S T) :
    Function.Surjective c.τ := by
  have h := c.surjective_quot
  rw [c.comp] at h
  exact Function.Surjective.of_comp h

end Linear

section LinearBockstein

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)
  {S T : Type u} [CommRing S] [CommRing T] (c : ConormalData P.obj.carrier S T)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The Bockstein on cohomology sheaves as a map of sheaves
of `T`-modules `Hʲ(K̄) ⟶ Hʲ⁺¹(K̄) ⊗_T L`. -/
@[expose] def sheafBocksteinLinear (hc : c.Principal) (j : ℕ) :
    (DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u+1} T)) (j : ℤ)).obj
        (reducedSheaf X c.ρ) ⟶
      (sheafCompose (JEt X) (tensorFunctor c.L)).obj
        ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u+1} T))
          ((j + 1 : ℕ) : ℤ)).obj (reducedSheaf X c.ρ)) :=
  linearSheaf (JEt X) c.τ c.quotient_surjective (sheafBockstein X c hc j)

theorem sheafBocksteinLinear_restrict (hc : c.Principal) (j : ℕ) :
    (sheafRestrict (JEt X) c.τ).map (sheafBocksteinLinear X c hc j) = sheafBockstein X c hc j := by
  rfl

/-- The Bockstein of a complex as a `T`-linear map `Hʲ(T ⊗ᴸ K) ⟶ Hʲ⁺¹(T ⊗ᴸ K) ⊗_T L`. -/
@[expose] def moduleBocksteinLinear {R : Type u} [CommRing R] (c : ConormalData R S T)
    (hc : c.Principal) (K : DerivedCategory (ModuleCat.{u+1} R)) (j : ℕ) :
    reducedCohomology c K j ⟶ (tensorFunctor c.L).obj (reducedCohomology c K (j + 1)) :=
  linearModule c.τ c.quotient_surjective (moduleBockstein c hc K j)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The `T`-linear form of `sheafBockstein_chart`. -/
theorem sheafBocksteinLinear_chart (hc : c.Principal) (V : FormalEt X) (j : ℕ) :
    reducedClass X c V j ≫ (sheafBocksteinLinear X c hc j).hom.app (op V) =
      moduleBocksteinLinear c hc (RGammaDelta P V.obj) j ≫
        (tensorFunctor c.L).map (reducedClass X c V (j + 1)) :=
  ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom (sheafBockstein_chart X c hc V j) x)

end LinearBockstein

section Presheaf

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)
  {S T : Type u} [CommRing S] [CommRing T] (c : ConormalData P.obj.carrier S T)

theorem sectionChange_twist_isIso (hc : c.Principal) (hX : SmoothPadic P X) (j : ℕ) :
    IsIso (sectionChange X c.twist (reducedSheaf X c.ρ) j) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun V => sectionChange_app_isIso X c.twist _ j V.unop
    (chartChange_twist_isIso X c hc hX V.unop)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The Bockstein `Hʲ(RΓ(V, K̄)) ⟶ Hʲ⁺¹(RΓ(V, K̄)) ⊗ L` on
derived sections of the reduced complex, as a map of presheaves on all étale charts of a smooth
target. In particular it commutes with restriction. -/
@[expose] def sectionBockstein (hc : c.Principal) (hX : SmoothPadic P X) (j : ℕ) :
    (diagCoef (ModuleCat.restrictScalars.{u+1} c.τ) (FormalEt X)ᵒᵖ).obj
        (sectionCohomology X T (reducedSheaf X c.ρ) j) ⟶
      (diagCoef c.twist (FormalEt X)ᵒᵖ).obj
        (sectionCohomology X T (reducedSheaf X c.ρ) (j + 1)) :=
  sectionChange X (ModuleCat.restrictScalars.{u+1} c.τ) (reducedSheaf X c.ρ) j ≫
    sectionShiftMap X S (conormalConnecting X c hc) j (j + 1) (by lia) ≫
    @inv _ _ _ _ (sectionChange X c.twist (reducedSheaf X c.ρ) (j + 1))
      (sectionChange_twist_isIso X c hc hX (j + 1))

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. On a chart, the Bockstein is the connecting map in the
long exact sequence of the derived sections of the conormal triangle, through the comparisons
`sectionChange` for restriction of scalars and for the conormal twist. -/
theorem sectionBockstein_connecting (hc : c.Principal) (hX : SmoothPadic P X) (j : ℕ)
    (V : FormalEt X) :
    (sectionBockstein X c hc hX j).app (op V) ≫
        (sectionChange X c.twist (reducedSheaf X c.ρ) (j + 1)).app (op V) =
      (sectionChange X (ModuleCat.restrictScalars.{u+1} c.τ) (reducedSheaf X c.ρ) j).app (op V) ≫
        DerivedCategory.HomologySequence.δ
          ((chartSections X S V).mapTriangle.obj (conormalTriangle X c hc))
          (j : ℤ) ((j + 1 : ℕ) : ℤ) (by lia) := by
  have hi := sectionChange_twist_isIso X c hc hX (j + 1)
  have h : sectionBockstein X c hc hX j ≫ sectionChange X c.twist (reducedSheaf X c.ρ) (j + 1) =
      sectionChange X (ModuleCat.restrictScalars.{u+1} c.τ) (reducedSheaf X c.ρ) j ≫
        sectionShiftMap X S (conormalConnecting X c hc) j (j + 1) (by lia) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))))
  exact NatTrans.congr_app h (op V)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The specialization of `toCohomologySheaf_connecting` to
the conormal triangle: the maps to the cohomology sheaves carry the Bockstein on derived sections
to the Bockstein on cohomology sheaves. -/
theorem sectionBockstein_toCohomologySheaf (hc : c.Principal) (hX : SmoothPadic P X) (j : ℕ) :
    sectionBockstein X c hc hX j ≫ (diagCoef c.twist (FormalEt X)ᵒᵖ).map
        (toCohomologySheaf X T (reducedSheaf X c.ρ) (j + 1)) =
      (diagCoef (ModuleCat.restrictScalars.{u+1} c.τ) (FormalEt X)ᵒᵖ).map
        (toCohomologySheaf X T (reducedSheaf X c.ρ) j) ≫ (sheafBockstein X c hc j).hom := by
  have hi := sectionChange_twist_isIso X c hc hX (j + 1)
  have h₁ := toCohomologySheaf_change X c.twist (reducedSheaf X c.ρ) (j + 1)
  have h₃ := toCohomologySheaf_change X (ModuleCat.restrictScalars.{u+1} c.τ)
    (reducedSheaf X c.ρ) j
  have hs := toCohomologySheaf_shiftMap X S (conormalConnecting X c hc) j (j + 1) (by lia)
  have hq := congrArg InducedCategory.Hom.hom (cohomologyChange X
    (ModuleCat.restrictScalars.{u+1} c.τ) (reducedSheaf X c.ρ) j).hom_inv_id
  rw [← h₁, ← h₃]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
  refine (congrArg (_ ≫ ·) (IsIso.inv_hom_id_assoc _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hq).trans (Category.id_comp _))).symm

private theorem paste_comparison {C C' : Type*} [Category* C] [Category* C'] (H : C ⥤ C')
    {a b d : C} {e f : C'} {i : e ⟶ H.obj a} {i' : f ⟶ H.obj b} {x : e ⟶ f} {x' : a ⟶ b}
    {y : b ⟶ d} {z : f ⟶ H.obj d} (h₁ : x ≫ i' = i ≫ H.map x') (h₂ : z = i' ≫ H.map y) :
    x ≫ z = i ≫ H.map (x' ≫ y) := by
  rw [h₂, reassoc_of% h₁, H.map_comp]

/-- `sectionChange` on classes of the reduced prismatic cohomology of a chart. -/
theorem sectionChange_comparison (Φ : ModuleCat.{u+1} T ⥤ ModuleCat.{u+1} S) [Φ.Additive]
    [Φ.IsRightAdjoint] [Φ.IsLeftAdjoint] (V : FormalEt X) (j : ℕ) :
    Φ.map ((DerivedCategory.homologyFunctor (ModuleCat.{u+1} T) (j : ℤ)).map
        (reducedComparison X c.ρ V)) ≫ (sectionChange X Φ (reducedSheaf X c.ρ) j).app (op V) =
      (Φ.mapDerivedCategoryHomologyIso (j : ℤ)).inv.app
          ((totalDerivedExtensionScalars.{u,u,u+1} c.ρ).functor.obj (RGammaDelta P V.obj)) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) (j : ℤ)).map
          (coefComparison X c Φ V) :=
  paste_comparison (DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) (j : ℤ))
    ((Φ.mapDerivedCategoryHomologyIso (j : ℤ)).inv.naturality (reducedComparison X c.ρ V))
    (sectionChange_app X Φ _ j V)

private theorem paste_section {C : Type*} [Category* C] {a b d e f g k m : C}
    {x : a ⟶ b} {z : b ⟶ d} {i : a ⟶ e} {y : e ⟶ d} {s : d ⟶ f} {s' : e ⟶ g} {y' : g ⟶ f}
    {v : g ⟶ k} {v' : k ⟶ g} {w : k ⟶ m} {r : m ⟶ f} {r' : f ⟶ m} (h₁ : x ≫ z = i ≫ y)
    (h₂ : y ≫ s = s' ≫ y') (h₃ : w ≫ r = v' ≫ y') (hv : v ≫ v' = 𝟙 g) (hr : r ≫ r' = 𝟙 m) :
    x ≫ z ≫ s ≫ r' = (i ≫ s' ≫ v) ≫ w := by
  have h : y' = v ≫ w ≫ r := by rw [h₃, reassoc_of% hv]
  rw [reassoc_of% h₁, reassoc_of% h₂, h]
  simp only [Category.assoc, hr, Category.comp_id]

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. On derived sections over a chart, the Bockstein is the
Bockstein of the prismatic cohomology of the chart. -/
theorem sectionBockstein_app (hc : c.Principal) (hX : SmoothPadic P X) (V : FormalEt X) (j : ℕ) :
    (ModuleCat.restrictScalars.{u+1} c.τ).map
        ((DerivedCategory.homologyFunctor (ModuleCat.{u+1} T) (j : ℤ)).map
          (reducedComparison X c.ρ V)) ≫ (sectionBockstein X c hc hX j).app (op V) =
      moduleBockstein c hc (RGammaDelta P V.obj) j ≫
        c.twist.map ((DerivedCategory.homologyFunctor (ModuleCat.{u+1} T) ((j + 1 : ℕ) : ℤ)).map
          (reducedComparison X c.ρ V)) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) 0
  have hj : (1 : ℤ) + j = ((j + 1 : ℕ) : ℤ) := by lia
  have hi := sectionChange_twist_isIso X c hc hX (j + 1)
  have h₂ := (H.shiftMap_comp' (coefComparison X c (ModuleCat.restrictScalars.{u+1} c.τ) V)
    (ShiftedHom.map (conormalConnecting X c hc) (chartSections X S V)) _ _ hj).symm.trans
    ((congrArg (fun t => H.shiftMap (show ShiftedHom _ _ (1 : ℤ) from t) (j : ℤ)
      ((j + 1 : ℕ) : ℤ) hj) (conormalTriangle_chart X c hc V)).trans (H.shiftMap_comp _ _ _ _ hj))
  exact paste_section (sectionChange_comparison X c (ModuleCat.restrictScalars.{u+1} c.τ) V j) h₂
    (sectionChange_comparison X c c.twist V (j + 1))
    (Iso.hom_inv_id_app (c.twist.mapDerivedCategoryHomologyIso ((j + 1 : ℕ) : ℤ)) _)
    (NatTrans.congr_app (IsIso.hom_inv_id
      (sectionChange X c.twist (reducedSheaf X c.ρ) (j + 1))) (op V))

end Presheaf

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
