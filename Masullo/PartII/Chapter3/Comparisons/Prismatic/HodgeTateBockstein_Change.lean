module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Homology
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Sections
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheafification_Sheaf

/-!
# Cohomology sheaves and changes of coefficients

Complete, Theorem II.3.8.3.1, pp. 209–210. Let `Φ` be an additive functor from `T`-modules to
`S`-modules with adjoints on both sides, such as restriction of scalars along `S → T`, possibly
preceded by the tensor product with an invertible module. `chartChange X Φ V` compares `Φ` of the
derived sections over a chart `V` with the derived sections of the complex obtained from `Φ`.
`toCohomologySheaf_change` proves that the canonical maps from cohomology of sections to cohomology
sheaves commute with `Φ`. For restriction of scalars `chartChange` is `chartScalars`, and the
result is `toCohomologySheaf_restrictScalars`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.DiagramExtension
open Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u
attribute [local instance] HasDerivedCategory.standard

section Site

variable {S T : Type u} [CommRing S] [CommRing T]

instance restrictScalars_isRightAdjoint (τ : S →+* T) :
    (ModuleCat.restrictScalars.{u+1} τ).IsRightAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{u+1,u,u} τ).isRightAdjoint

instance restrictScalars_isLeftAdjoint (τ : S →+* T) :
    (ModuleCat.restrictScalars.{u+1} τ).IsLeftAdjoint :=
  (ModuleCat.restrictCoextendScalarsAdj.{u+1,u,u} τ).isLeftAdjoint

variable (Φ : ModuleCat.{u+1} T ⥤ ModuleCat.{u+1} S) [Φ.Additive] [Φ.IsRightAdjoint]
  [Φ.IsLeftAdjoint]

section Diagram

variable (D₀ : Type (u+1)) [SmallCategory D₀]

/-- A coefficient functor on diagrams. -/
@[expose] def diagCoef : (D₀ ⥤ ModuleCat.{u+1} T) ⥤ (D₀ ⥤ ModuleCat.{u+1} S) :=
  (Functor.whiskeringRight D₀ _ _).obj Φ

omit [Φ.IsRightAdjoint] [Φ.IsLeftAdjoint] in
instance diagCoef_additive : (diagCoef Φ D₀).Additive where
  map_add := NatTrans.ext (funext fun _ => Φ.map_add)

omit [Φ.IsLeftAdjoint] [Φ.Additive] in
instance diagCoef_limits : PreservesFiniteLimits (diagCoef Φ D₀) := by
  have := ModuleCat.hasLimitsOfSize.{u+1,u+1,u+1} (R := T)
  unfold diagCoef
  infer_instance

omit [Φ.IsRightAdjoint] [Φ.Additive] in
instance diagCoef_colimits : PreservesFiniteColimits (diagCoef Φ D₀) := by
  unfold diagCoef
  infer_instance

variable {D₀}

/-- Evaluation at an index commutes with a coefficient functor. -/
@[expose] def evalCoef (i : D₀) : (diagCoef Φ D₀).mapDerivedCategory ⋙ evalDerived i ⟶
    evalDerived i ⋙ Φ.mapDerivedCategory :=
  square (T := diagCoef Φ D₀) (R := (evaluation D₀ (ModuleCat.{u+1} S)).obj i)
    (L := (evaluation D₀ (ModuleCat.{u+1} T)).obj i) (S := Φ)
    { app := fun M => 𝟙 (Φ.obj (M.obj i))
      naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }

instance evalCoef_isIso (i : D₀) : IsIso (evalCoef Φ i) :=
  @square_isIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (diagCoef Φ D₀)
    ((evaluation D₀ (ModuleCat.{u+1} S)).obj i) ((evaluation D₀ (ModuleCat.{u+1} T)).obj i) Φ
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun M =>
      inferInstanceAs (IsIso (𝟙 (Φ.obj (M.obj i)))))

end Diagram

section Sheaf

variable {D : Type (u+1)} [SmallCategory D] (J : GrothendieckTopology D)

/-- A coefficient functor on sheaves. -/
@[expose] def sheafCoef : Sheaf J (ModuleCat.{u+1} T) ⥤ Sheaf J (ModuleCat.{u+1} S) :=
  sheafCompose J Φ

instance sheafCoef_additive : (sheafCoef Φ J).Additive where
  map_add := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => Φ.map_add))

instance sheafCoef_limits : PreservesFiniteLimits (sheafCoef Φ J) := by
  have : (sheafCoef Φ J).IsRightAdjoint :=
    (Sheaf.adjunction J (Adjunction.ofIsRightAdjoint Φ)).isRightAdjoint
  infer_instance

instance sheafCoef_colimits : PreservesFiniteColimits (sheafCoef Φ J) := by
  have := (Adjunction.ofIsLeftAdjoint Φ).isRightAdjoint
  let t : Sheaf.composeAndSheafify J Φ ≅ sheafCoef Φ J :=
    Functor.isoWhiskerLeft (sheafCoef Φ J)
      (asIso (sheafificationAdjunction J (ModuleCat.{u+1} S)).counit)
  have := ((Sheaf.adjunction J (Adjunction.ofIsLeftAdjoint Φ)).ofNatIsoLeft t).isLeftAdjoint
  infer_instance

/-- Sheafification commutes with a coefficient functor. -/
@[expose] def sheafCoefIso : diagCoef Φ Dᵒᵖ ⋙ presheafToSheaf J (ModuleCat.{u+1} S) ≅
    presheafToSheaf J (ModuleCat.{u+1} T) ⋙ sheafCoef Φ J :=
  sheafComposeNatIso J Φ (sheafificationAdjunction J _) (sheafificationAdjunction J _)

/-- Derived sheafification commutes with a coefficient functor. -/
@[expose] def coefSquare : (diagCoef Φ Dᵒᵖ).mapDerivedCategory ⋙
    (presheafToSheaf J (ModuleCat.{u+1} S)).mapDerivedCategory ⟶
      (presheafToSheaf J (ModuleCat.{u+1} T)).mapDerivedCategory ⋙
        (sheafCoef Φ J).mapDerivedCategory :=
  square (T := diagCoef Φ Dᵒᵖ) (R := presheafToSheaf J (ModuleCat.{u+1} S))
    (L := presheafToSheaf J (ModuleCat.{u+1} T)) (S := sheafCoef Φ J) (sheafCoefIso Φ J).hom

instance coefSquare_isIso : IsIso (coefSquare Φ J) :=
  square_isIso (T := diagCoef Φ Dᵒᵖ) (R := presheafToSheaf J (ModuleCat.{u+1} S))
    (L := presheafToSheaf J (ModuleCat.{u+1} T)) (S := sheafCoef Φ J) (sheafCoefIso Φ J).hom

/-- The comparison of derived sections before and after a coefficient functor: the mate of
`coefSquare`. -/
@[expose] def sectionsCoef :
    (sheafToPresheaf J (ModuleCat.{u+1} T)).rightDerivedFunctor ⋙
        (diagCoef Φ Dᵒᵖ).mapDerivedCategory ⟶
      (sheafCoef Φ J).mapDerivedCategory ⋙
        (sheafToPresheaf J (ModuleCat.{u+1} S)).rightDerivedFunctor :=
  mateEquiv (derivedReflection (sheafificationAdjunction J (ModuleCat.{u+1} T)))
    (derivedReflection (sheafificationAdjunction J (ModuleCat.{u+1} S))) (coefSquare Φ J)

/-- The sheafification units are compatible with a coefficient functor. -/
theorem sectionsCoef_unit (K : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{u+1} T)) :
    (diagCoef Φ Dᵒᵖ).mapDerivedCategory.map
        ((derivedReflection (sheafificationAdjunction J (ModuleCat.{u+1} T))).unit.app K) ≫
      (sectionsCoef Φ J).app _ =
    (derivedReflection (sheafificationAdjunction J (ModuleCat.{u+1} S))).unit.app _ ≫
      (sheafToPresheaf J (ModuleCat.{u+1} S)).rightDerivedFunctor.map ((coefSquare Φ J).app K) :=
  unit_mateEquiv _ _ (coefSquare Φ J) K

theorem sectionsCoef_scalars (τ : S →+* T) :
    sectionsCoef (ModuleCat.restrictScalars.{u+1} τ) J = sectionsRestrict J τ := by rfl

/-- On sheaves the mate of `sheafCoefIso` is the identity. -/
theorem sheafCoefIso_mate (F : Sheaf J (ModuleCat.{u+1} T)) :
    (mateEquiv (sheafificationAdjunction J (ModuleCat.{u+1} T))
      (sheafificationAdjunction J (ModuleCat.{u+1} S)) (sheafCoefIso Φ J).hom).app F =
        𝟙 ((diagCoef Φ Dᵒᵖ).obj F.obj) := by
  let a := sheafificationAdjunction J (ModuleCat.{u+1} T)
  let a' := sheafificationAdjunction J (ModuleCat.{u+1} S)
  apply (a'.homEquiv _ _).symm.injective
  refine (a'.homEquiv_counit _ _ _).trans
    ((mateEquiv_counit a a' (sheafCoefIso Φ J).hom F).trans ?_)
  refine (Equiv.eq_symm_apply _).mpr ((a'.homEquiv_unit _ _ _).trans
    ((congrArg (fun t => a'.unit.app ((diagCoef Φ Dᵒᵖ).obj F.obj) ≫ t)
      ((sheafToPresheaf J (ModuleCat.{u+1} S)).map_comp _ _)).trans ?_))
  have h : a'.unit.app ((diagCoef Φ Dᵒᵖ).obj F.obj) ≫ (sheafToPresheaf J (ModuleCat.{u+1} S)).map
      ((sheafCoefIso Φ J).hom.app F.obj) = (diagCoef Φ Dᵒᵖ).map (a.unit.app F.obj) :=
    sheafComposeNatTrans_fac J Φ a a' F.obj
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact ((diagCoef Φ Dᵒᵖ).map_comp _ _).symm.trans ((congrArg (diagCoef Φ Dᵒᵖ).map
    (a.right_triangle_components F)).trans ((diagCoef Φ Dᵒᵖ).map_id _))

end Sheaf

end Site

section Charts

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)
  {S T : Type u} [CommRing S] [CommRing T]

section Functor

variable (Φ : ModuleCat.{u+1} T ⥤ ModuleCat.{u+1} S) [Φ.Additive] [Φ.IsRightAdjoint]
  [Φ.IsLeftAdjoint]

/-- The comparison of derived sections on a chart before and after a coefficient functor. -/
@[expose] def chartChange (V : FormalEt X) : chartSections X T V ⋙ Φ.mapDerivedCategory ⟶
    (sheafCoef Φ (JEt X)).mapDerivedCategory ⋙ chartSections X S V :=
  Functor.whiskerLeft (sheafToPresheaf (JEt X) (ModuleCat.{u+1} T)).rightDerivedFunctor
      (asIso (evalCoef Φ (D₀ := (FormalEt X)ᵒᵖ) (op V))).inv ≫
    Functor.whiskerRight (sectionsCoef Φ (JEt X)) (evalDerived (op V))

theorem chartChange_app (V : FormalEt X)
    (K : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u+1} T))) :
    (evalCoef Φ (D₀ := (FormalEt X)ᵒᵖ) (op V)).app _ ≫ (chartChange X Φ V).app K =
      (evalDerived (op V)).map ((sectionsCoef Φ (JEt X)).app K) :=
  ((asIso (evalCoef Φ (D₀ := (FormalEt X)ᵒᵖ) (op V))).app _).hom_inv_id_assoc _

/-- For restriction of scalars the comparison is `chartScalars`. -/
theorem chartChange_scalars (τ : S →+* T) (V : FormalEt X) :
    chartChange X (ModuleCat.restrictScalars.{u+1} τ) V = chartScalars X τ V := by rfl

variable (K : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u+1} T))) (j : ℕ)

/-- The cohomology sheaves of the complex obtained by a coefficient functor. -/
@[expose] def cohomologyChange :
    (DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u+1} S)) (j : ℤ)).obj
        ((sheafCoef Φ (JEt X)).mapDerivedCategory.obj K) ≅
      (sheafCoef Φ (JEt X)).obj
        ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u+1} T)) (j : ℤ)).obj K) :=
  ((sheafCoef Φ (JEt X)).mapDerivedCategoryHomologyIso (j : ℤ)).app K

/-- The comparison of the presheaves `V ↦ Hʲ(RΓ(V, K))` before and after a coefficient functor, on
all charts. -/
@[expose] def sectionChange : (diagCoef Φ (FormalEt X)ᵒᵖ).obj (sectionCohomology X T K j) ⟶
    sectionCohomology X S ((sheafCoef Φ (JEt X)).mapDerivedCategory.obj K) j :=
  (diagCoef Φ (FormalEt X)ᵒᵖ).map (sectionCohomologyIso X T K j).hom ≫
    ((diagCoef Φ (FormalEt X)ᵒᵖ).mapDerivedCategoryHomologyIso (j : ℤ)).inv.app _ ≫
    (DerivedCategory.homologyFunctor ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u+1} S) (j : ℤ)).map
      ((sectionsCoef Φ (JEt X)).app K) ≫
    (sectionCohomologyIso X S _ j).inv

private theorem change_paste {C : Type*} [Category* C] {a b c d g h k : C} {e : a ⟶ b} [IsIso e]
    {p : b ≅ c} {q : c ⟶ d} {r : a ⟶ g} {s : g ⟶ d} {s' : d ⟶ g} {t : g ⟶ h} {w : k ≅ h}
    {v : b ⟶ k} {z : a ⟶ k} (h₁ : e ≫ p.hom ≫ q = r ≫ s) (h₂ : s ≫ s' = 𝟙 g)
    (h₃ : z ≫ w.hom = r ≫ t) (h₄ : e ≫ v = z) : q ≫ s' ≫ t ≫ w.inv = p.inv ≫ v := by
  rw [← cancel_epi p.hom, ← cancel_epi e, p.hom_inv_id_assoc, h₄, reassoc_of% h₁,
    reassoc_of% h₂, ← reassoc_of% h₃, w.hom_inv_id, Category.comp_id]

/-- On a chart `V` the comparison is induced by `chartChange`. -/
theorem sectionChange_app (V : FormalEt X) : (sectionChange X Φ K j).app (op V) =
    (Φ.mapDerivedCategoryHomologyIso (j : ℤ)).inv.app ((chartSections X T V).obj K) ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) (j : ℤ)).map
        ((chartChange X Φ V).app K) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) (j : ℤ)
  let Y := (sheafToPresheaf (JEt X) (ModuleCat.{u+1} T)).rightDerivedFunctor.obj K
  let G := diagCoef Φ (FormalEt X)ᵒᵖ
  let E := (evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} S)).obj (op V)
  refine change_paste (e := H.map ((evalCoef Φ (D₀ := (FormalEt X)ᵒᵖ) (op V)).app Y))
    (p := (Φ.mapDerivedCategoryHomologyIso (j : ℤ)).app ((chartSections X T V).obj K))
    (w := (E.mapDerivedCategoryHomologyIso (j : ℤ)).app _)
    (s := E.map ((G.mapDerivedCategoryHomologyIso (j : ℤ)).hom.app Y))
    ((square_homology (T := G) (R := E)
      (L := (evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} T)).obj (op V)) (S := Φ) _ (j : ℤ)
      Y).trans (congrArg (_ ≫ ·) (Category.comp_id _))) ?_
    ((E.mapDerivedCategoryHomologyIso (j : ℤ)).hom.naturality ((sectionsCoef Φ (JEt X)).app K))
    ((H.map_comp _ _).symm.trans (congrArg H.map (chartChange_app X Φ V K)))
  exact (E.map_comp _ _).symm.trans ((congrArg E.map
    (Iso.hom_inv_id_app (G.mapDerivedCategoryHomologyIso (j : ℤ)) Y)).trans (E.map_id _))

private theorem assemble_change {C C' : Type*} [Category* C] [Category* C'] (G : C ⥤ C')
    {a b c : C} {d e f : C'} {x : a ⟶ b} {y : b ⟶ c} {w : d ≅ G.obj b} {m : d ⟶ e} {i : f ≅ e}
    {g : C'} {n₁ : e ⟶ g} {n₂ : g ⟶ G.obj c}
    (h : m ≫ n₁ ≫ n₂ = w.hom ≫ G.map y ≫ 𝟙 _) :
    (G.map x ≫ w.inv ≫ m ≫ i.inv) ≫ (i.hom ≫ n₁) ≫ n₂ = G.map (x ≫ y) := by
  simp only [Category.assoc, i.inv_hom_id_assoc, h, w.inv_hom_id_assoc, Category.comp_id,
    G.map_comp]

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The canonical maps from cohomology of derived sections
to cohomology sheaves commute with a change of coefficients. -/
theorem toCohomologySheaf_change :
    sectionChange X Φ K j ≫ toCohomologySheaf X S _ j ≫ (cohomologyChange X Φ K j).hom.hom =
      (diagCoef Φ (FormalEt X)ᵒᵖ).map (toCohomologySheaf X T K j) := by
  have h := underlyingHomology_square (sheafificationAdjunction (JEt X) (ModuleCat.{u+1} T))
    (sheafificationAdjunction (JEt X) (ModuleCat.{u+1} S)) (sheafCoefIso Φ (JEt X)).hom (j : ℤ) K
  let G := diagCoef Φ (FormalEt X)ᵒᵖ
  exact assemble_change G (w := (G.mapDerivedCategoryHomologyIso (j : ℤ)).app _)
    (h.trans (congrArg (fun t => _ ≫ _ ≫ t) (sheafCoefIso_mate Φ (JEt X) _)))

/-- The compatibility of `toCohomologySheaf_change` on a chart `V`. -/
theorem toCohomologySheaf_change_app (V : FormalEt X) :
    (Φ.mapDerivedCategoryHomologyIso (j : ℤ)).inv.app ((chartSections X T V).obj K) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) (j : ℤ)).map
          ((chartChange X Φ V).app K) ≫
        (toCohomologySheaf X S ((sheafCoef Φ (JEt X)).mapDerivedCategory.obj K) j).app (op V) ≫
          (cohomologyChange X Φ K j).hom.hom.app (op V) =
      Φ.map ((toCohomologySheaf X T K j).app (op V)) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (sectionChange_app X Φ K j V).symm).trans ?_)
  exact NatTrans.congr_app (toCohomologySheaf_change X Φ K j) (op V)

theorem sectionChange_app_isIso (V : FormalEt X) (h : IsIso ((chartChange X Φ V).app K)) :
    IsIso ((sectionChange X Φ K j).app (op V)) := by
  rw [sectionChange_app]
  exact IsIso.comp_isIso' ((Φ.mapDerivedCategoryHomologyIso (j : ℤ)).app _).isIso_inv
    (Functor.map_isIso _ _)

end Functor

section Scalars

variable (τ : S →+* T) (K : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u+1} T))) (j : ℕ)

/-- The cohomology sheaves of the restriction of scalars of a complex. -/
@[expose] def cohomologyRestrict :
    (DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u+1} S)) (j : ℤ)).obj
        ((sheafRestrict (JEt X) τ).mapDerivedCategory.obj K) ≅
      (sheafRestrict (JEt X) τ).obj
        ((DerivedCategory.homologyFunctor (Sheaf (JEt X) (ModuleCat.{u+1} T)) (j : ℤ)).obj K) :=
  ((sheafRestrict (JEt X) τ).mapDerivedCategoryHomologyIso (j : ℤ)).app K

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The restriction-of-scalars formula for the canonical
maps to cohomology sheaves. On every formal étale chart `V`, the map for the complex
`sheafRestrict K` of sheaves of `S`-modules, composed with `chartScalars`, is the restriction to
`S` of the map for the complex `K` of sheaves of `T`-modules. No flatness is assumed. -/
theorem toCohomologySheaf_restrictScalars (V : FormalEt X) :
    ((ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategoryHomologyIso (j : ℤ)).inv.app
          ((chartSections X T V).obj K) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) (j : ℤ)).map
          ((chartScalars X τ V).app K) ≫
        (toCohomologySheaf X S ((sheafRestrict (JEt X) τ).mapDerivedCategory.obj K) j).app (op V) ≫
          (cohomologyRestrict X τ K j).hom.hom.app (op V) =
      (ModuleCat.restrictScalars.{u+1} τ).map ((toCohomologySheaf X T K j).app (op V)) :=
  toCohomologySheaf_change_app X (ModuleCat.restrictScalars.{u+1} τ) K j V

end Scalars

end Charts

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
