module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_TowerComposition
public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Naturality
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialTower_Derived

/-!
# Identity and composition laws for changes of derived limits

Complete, Part II, Definition II.3.5.2.1, p. 187, and Theorem II.3.5.2.2, p. 188. The maps
`derivedChange` and `derivedTowerChange` change the index category and the ring. We show that two
successive changes along `w : K' ⥤ K`, `w' : K'' ⥤ K'` and `σ : R → S`, `τ : S → T` compose to the change
along `w''` and `ρ`, where `ρ = τ ∘ σ` and `w' ⋙ w ⟶ w''` is a natural transformation
(`derivedChange_comp`, `derivedTowerChange_comp`). The natural transformation is necessary, since the
transport of fibre charts is functorial only up to a natural isomorphism. The change along the identity
is the identity (`derivedChange_id`, `derivedTowerChange_id`).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SpecialTower

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.PartII.Chapter2 (limitRestriction)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule

section Paste

variable {D : Type*} [Category* D]

private theorem compose_paste {a b c d e f g h b' c' d' k b'' : D} {t₁ : a ⟶ b} {m : b ⟶ c}
    {r : c ⟶ d} {t₂ : d ⟶ e} {m₂ : e ⟶ f} {r₂ : f ⟶ g} {β : g ⟶ h} {t₂' : c ⟶ c'} {r' : c' ⟶ e}
    {m₂' : c' ⟶ d'} {r'' : d' ⟶ f} {l : d' ⟶ k} {r₃ : k ⟶ h} {t₂'' : b ⟶ b'} {m' : b' ⟶ c'}
    {t : a ⟶ b''} {q : b' ⟶ b''} {m'' : b'' ⟶ k}
    (h₁ : r ≫ t₂ = t₂' ≫ r') (h₂ : r' ≫ m₂ = m₂' ≫ r'') (h₃ : r'' ≫ r₂ ≫ β = l ≫ r₃)
    (h₄ : m ≫ t₂' = t₂'' ≫ m') (h₅ : (t₁ ≫ t₂'') ≫ q = t) (h₆ : m' ≫ m₂' ≫ l = q ≫ m'') :
    (t₁ ≫ m ≫ r) ≫ (t₂ ≫ m₂ ≫ r₂) ≫ β = t ≫ m'' ≫ r₃ := by
  have e₁ : (t₁ ≫ m ≫ r) ≫ (t₂ ≫ m₂ ≫ r₂) ≫ β = t₁ ≫ m ≫ (r ≫ t₂) ≫ m₂ ≫ r₂ ≫ β := by
    simp only [Category.assoc]
  have e₂ : t₁ ≫ m ≫ (t₂' ≫ r') ≫ m₂ ≫ r₂ ≫ β = t₁ ≫ (m ≫ t₂') ≫ (r' ≫ m₂) ≫ r₂ ≫ β := by
    simp only [Category.assoc]
  have e₃ : t₁ ≫ (t₂'' ≫ m') ≫ (m₂' ≫ r'') ≫ r₂ ≫ β =
      t₁ ≫ t₂'' ≫ m' ≫ m₂' ≫ r'' ≫ r₂ ≫ β := by simp only [Category.assoc]
  have e₄ : t₁ ≫ t₂'' ≫ m' ≫ m₂' ≫ l ≫ r₃ = t₁ ≫ t₂'' ≫ (m' ≫ m₂' ≫ l) ≫ r₃ := by
    simp only [Category.assoc]
  rw [e₁, h₁, e₂, h₄, h₂, e₃, h₃, e₄, h₆, ← h₅]
  simp only [Category.assoc]

private theorem counit_paste {a b c d : D} {t : a ⟶ b} {m : b ⟶ c} {r : c ⟶ d} {β : d ⟶ a}
    {l : c ⟶ a} {q : b ⟶ a} (h₁ : r ≫ β = l) (h₂ : m ≫ l = q) (h₃ : t ≫ q = 𝟙 a) :
    (t ≫ m ≫ r) ≫ β = 𝟙 a := by
  rw [Category.assoc, Category.assoc, h₁, h₂, h₃]

private theorem map_three {D' : Type*} [Category* D'] (V : D ⥤ D') {a b c d x : D} {i : a ⟶ b}
    {j : b ⟶ c} {k : c ⟶ d} {p : a ⟶ x} {q : x ⟶ d} (h : i ≫ j ≫ k = p ≫ q) :
    V.map i ≫ V.map j ≫ V.map k = V.map p ≫ V.map q := by
  rw [← V.map_comp, ← V.map_comp, ← V.map_comp, h]

private theorem triangle_π {a b c d x y z : D} {i : a ⟶ b} {j : b ⟶ c} {k : c ⟶ d} {π : d ⟶ x}
    {π' : c ⟶ y} {m : y ⟶ x} {π'' : b ⟶ y} {q : a ⟶ y} {r : a ⟶ z} {n : z ⟶ x} {l : z ⟶ d}
    (h₁ : k ≫ π = π' ≫ m) (h₂ : j ≫ π' = π'') (h₃ : i ≫ π'' = q) (h₄ : q ≫ m = r ≫ n)
    (h₅ : l ≫ π = n) : (i ≫ j ≫ k) ≫ π = (r ≫ l) ≫ π := by
  rw [Category.assoc, Category.assoc, h₁, ← Category.assoc j, h₂, ← Category.assoc, h₃, h₄,
    Category.assoc, h₅]

private theorem counit_π {a b c x y : D} {i : a ⟶ b} {k : b ⟶ c} {π : c ⟶ x} {π' : b ⟶ y}
    {m : y ⟶ x} {q : a ⟶ y} {r : a ⟶ c} (h₁ : k ≫ π = π' ≫ m) (h₂ : i ≫ π' = q)
    (h₃ : q ≫ m = r ≫ π) : (i ≫ k) ≫ π = r ≫ π := by
  rw [Category.assoc, h₁, ← Category.assoc, h₂, h₃]

private theorem map_expand {D' : Type*} [Category* D'] (V : D ⥤ D') {a b c d : D} (i : a ⟶ b)
    (j : b ⟶ c) (k : c ⟶ d) : V.map (i ≫ j ≫ k) = V.map i ≫ V.map j ≫ V.map k := by
  rw [V.map_comp, V.map_comp]

end Paste

section Rings

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable (σ : R →+* S) (τ : S →+* T) (ρ : R →+* T)

/-- Restriction of scalars along a composite, on bounded below derived categories. -/
@[expose] def scalarTriangle (h : τ.comp σ = ρ) :
    (ModuleCat.restrictScalars.{u} τ).mapDerivedCategoryPlus ⋙
        (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus ⟶
      (ModuleCat.restrictScalars.{u} ρ).mapDerivedCategoryPlus :=
  derivedComposite _ _ _ (restrictTriangle σ τ ρ h)

private theorem inverse_four {D : Type*} [Category* D] {a b c d x : D} {s : a ⟶ x} {p : a ⟶ b}
    {q : b ⟶ c} {m : c ⟶ d} {r : d ⟶ x} {q' : c ⟶ b} {p' : b ⟶ a}
    (h : s = p ≫ q ≫ m ≫ r) (h₁ : q' ≫ q = 𝟙 c) (h₂ : p' ≫ p = 𝟙 b) :
    q' ≫ p' ≫ s = m ≫ r := by
  rw [h, ← Category.assoc p', h₂, Category.id_comp, ← Category.assoc, h₁, Category.id_comp]

/-- The map `scalarTriangle` is the map `derivedTriangle` of `EtaleMixedReduction_Naturality`. -/
theorem scalarTriangle_hom (h : τ.comp σ = ρ) (Z : DerivedCategory.Plus (ModuleCat.{u} T)) :
    ((scalarTriangle σ τ ρ h).app Z).hom = (derivedTriangle σ τ ρ h).app Z.obj := by
  let t : (ModuleCat.restrictScalars.{u} τ).mapDerivedCategoryPlus ⋙
      (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus ⟶
        (ModuleCat.restrictScalars.{u} ρ).mapDerivedCategoryPlus :=
    { app := fun Z => ObjectProperty.homMk ((derivedTriangle σ τ ρ h).app Z.obj)
      naturality := fun _ _ z => ObjectProperty.hom_ext _ ((derivedTriangle σ τ ρ h).naturality z.hom) }
  suffices e : scalarTriangle σ τ ρ h = t from congrArg (fun a => (a.app Z).hom) e
  refine ext_onComplexes fun K => ?_
  let Uσ := ModuleCat.restrictScalars.{u} σ
  let Uτ := ModuleCat.restrictScalars.{u} τ
  have hK : (plusFactors Uσ).inv.app (Uτ.mapCochainComplexPlus.obj K) ≫
      Uσ.mapDerivedCategoryPlus.map ((plusFactors Uτ).inv.app K) ≫ t.app (Plus.Q.obj K) =
        Plus.Q.map ((restrictTriangle σ τ ρ h).mapCochainComplexPlus.app K) ≫
          (plusFactors (ModuleCat.restrictScalars.{u} ρ)).inv.app K :=
    ObjectProperty.hom_ext _ (inverse_four (derivedTriangle_Q σ τ ρ h K.obj)
      (Uσ.mapDerivedCategoryFactors.inv_hom_id_app _)
      ((Uσ.mapDerivedCategory.map_comp _ _).symm.trans ((congrArg Uσ.mapDerivedCategory.map
        (Uτ.mapDerivedCategoryFactors.inv_hom_id_app K.obj)).trans (Uσ.mapDerivedCategory.map_id _))))
  have h₀ := (derivedComposite_Q Uτ Uσ _ (restrictTriangle σ τ ρ h) K).trans hK.symm
  exact (cancel_epi (Uσ.mapDerivedCategoryPlus.map ((plusFactors Uτ).inv.app K))).mp
    ((cancel_epi ((plusFactors Uσ).inv.app (Uτ.mapCochainComplexPlus.obj K))).mp h₀)

/-- Restriction of scalars of towers along a composite, on bounded below derived categories. -/
@[expose] def towerTriangle (h : τ.comp σ = ρ) :
    (restrictTower τ).mapDerivedCategoryPlus ⋙ (restrictTower σ).mapDerivedCategoryPlus ⟶
      (restrictTower ρ).mapDerivedCategoryPlus :=
  derivedComposite _ _ _ ((Functor.whiskeringRight ℕ+ᵒᵈ _ _).map (restrictTriangle σ τ ρ h))

/-- Restriction of scalars along the identity. -/
@[expose] def restrictCounit (ε : R →+* R) (h : ε = RingHom.id R) :
    ModuleCat.restrictScalars.{u} ε ⟶ 𝟭 (ModuleCat.{u} R) where
  app M := ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u} ε).obj M) (Y := M)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => congrArg (fun s : R => s • (show M from x)) (RingHom.congr_fun h a) }
  naturality _ _ _ := rfl

/-- Restriction of scalars along the identity, on bounded below derived categories. -/
@[expose] def scalarCounit (ε : R →+* R) (h : ε = RingHom.id R) :
    (ModuleCat.restrictScalars.{u} ε).mapDerivedCategoryPlus ⟶ 𝟭 _ :=
  derivedCounit _ (restrictCounit ε h)

/-- Restriction of scalars of towers along the identity, on bounded below derived categories. -/
@[expose] def towerCounit (ε : R →+* R) (h : ε = RingHom.id R) :
    (restrictTower ε).mapDerivedCategoryPlus ⟶ 𝟭 _ :=
  derivedCounit _ ((Functor.whiskeringRight ℕ+ᵒᵈ _ _).map (restrictCounit ε h))

variable (K : Type v) [Category.{u} K]

/-- Restriction of scalars of diagrams along a composite. -/
@[expose] def diagramTriangle (h : τ.comp σ = ρ) :
    restrictDiagram τ K ⋙ restrictDiagram σ K ⟶ restrictDiagram ρ K :=
  (Functor.whiskeringRight K _ _).map (restrictTriangle σ τ ρ h)

/-- Restriction of scalars of diagrams along the identity. -/
@[expose] def diagramCounit (ε : R →+* R) (h : ε = RingHom.id R) :
    restrictDiagram ε K ⟶ 𝟭 (K ⥤ ModuleCat.{u} R) :=
  (Functor.whiskeringRight K _ _).map (restrictCounit ε h)

end Rings

section Index

variable {K K' K'' : Type v} [Category.{u} K] [Category.{u} K'] [Category.{u} K'']
variable (w : K' ⥤ K) (w' : K'' ⥤ K') (w'' : K'' ⥤ K) (R : Type u) [CommRing R]

/-- Restriction of diagrams along a composite of functors. -/
@[expose] def pullTriangle (α : w' ⋙ w ⟶ w'') :
    pullDiagram w R ⋙ pullDiagram w' R ⟶ pullDiagram w'' R :=
  (Functor.whiskeringLeft _ _ _).map α

/-- Restriction of diagrams along an endofunctor with a map to the identity. -/
@[expose] def pullCounit {w : K ⥤ K} (ι : w ⟶ 𝟭 K) : pullDiagram w R ⟶ 𝟭 (K ⥤ ModuleCat.{u} R) :=
  (Functor.whiskeringLeft _ _ _).map ι

variable {w w' w''}

/-- The natural transformation `α` at all orders. -/
@[expose] def orderTriangle (α : w' ⋙ w ⟶ w'') :
    Functor.prod w' (𝟭 ℕ+ᵒᵈ) ⋙ Functor.prod w (𝟭 ℕ+ᵒᵈ) ⟶ Functor.prod w'' (𝟭 ℕ+ᵒᵈ) where
  app x := (α.app x.1, 𝟙 x.2)
  naturality _ _ f := Prod.ext (α.naturality f.1) (Subsingleton.elim _ _)

/-- The natural transformation `ι` at all orders. -/
@[expose] def orderCounit {w : K ⥤ K} (ι : w ⟶ 𝟭 K) :
    Functor.prod w (𝟭 ℕ+ᵒᵈ) ⟶ 𝟭 (K × ℕ+ᵒᵈ) where
  app x := (ι.app x.1, 𝟙 x.2)
  naturality _ _ f := Prod.ext (ι.naturality f.1) (Subsingleton.elim _ _)

private theorem pre_triangle (α : w' ⋙ w ⟶ w'') [EssentiallySmall.{u} K] [EssentiallySmall.{u} K']
    [EssentiallySmall.{u} K''] (F : K ⥤ ModuleCat.{u} R) :
    (limit.pre F w ≫ limit.pre (w ⋙ F) w') ≫ lim.map (Functor.whiskerRight α F) =
      limit.pre F w'' := by
  refine limit.hom_ext fun k => ?_
  have h₁ := congrArg (limit.pre F w ≫ limit.pre (w ⋙ F) w' ≫ ·)
    (limMap_π (Functor.whiskerRight α F) k)
  have h₂ := congrArg (fun z => limit.pre F w ≫ z ≫ F.map (α.app k)) (limit.pre_π (w ⋙ F) w' k)
  have h₃ := congrArg (· ≫ F.map (α.app k)) (limit.pre_π F w (w'.obj k))
  have e₁ : ((limit.pre F w ≫ limit.pre (w ⋙ F) w') ≫ lim.map (Functor.whiskerRight α F)) ≫
      limit.π (w'' ⋙ F) k = limit.pre F w ≫ limit.pre (w ⋙ F) w' ≫
        lim.map (Functor.whiskerRight α F) ≫ limit.π (w'' ⋙ F) k := by
    simp only [Category.assoc]
  refine e₁.trans (h₁.trans (Eq.trans ?_ (h₂.trans ?_)))
  · simp only [Category.assoc]
    rfl
  · refine (Category.assoc _ _ _).symm.trans (h₃.trans ?_)
    exact (limit.w F (α.app k)).trans (limit.pre_π F w'' k).symm

private theorem pre_counit {w : K ⥤ K} (ι : w ⟶ 𝟭 K) [EssentiallySmall.{u} K]
    (F : K ⥤ ModuleCat.{u} R) :
    limit.pre F w ≫ lim.map (show w ⋙ F ⟶ F from Functor.whiskerRight ι F) = 𝟙 (limit F) := by
  refine limit.hom_ext fun k => ?_
  have h₁ := congrArg (limit.pre F w ≫ ·) (limMap_π (show w ⋙ F ⟶ F from Functor.whiskerRight ι F) k)
  have h₃ := congrArg (· ≫ F.map (ι.app k)) (limit.pre_π F w k)
  refine (Category.assoc _ _ _).trans (h₁.trans ?_)
  refine (Category.assoc _ _ _).symm.trans (h₃.trans ?_)
  exact (limit.w F (ι.app k)).trans (Category.id_comp _).symm

end Index

section Limits

variable {K K' K'' : Type v} [Category.{u} K] [Category.{u} K'] [Category.{u} K'']
  [EssentiallySmall.{u} K] [EssentiallySmall.{u} K'] [EssentiallySmall.{u} K'']
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T}

private theorem restrictLim_π (ε : R →+* S) (F : K ⥤ ModuleCat.{u} S) (k : K) :
    (restrictLim ε K).hom.app F ≫ limit.π (F ⋙ ModuleCat.restrictScalars.{u} ε) k =
      (ModuleCat.restrictScalars.{u} ε).map (limit.π F k) := by
  have := restrict_preservesLimits ε K
  exact preservesLimitIso_hom_π (ModuleCat.restrictScalars.{u} ε) F k

private theorem limit_triangle (h : τ.comp σ = ρ) (F : K ⥤ ModuleCat.{u} T) :
    (ModuleCat.restrictScalars.{u} σ).map ((restrictLim τ K).hom.app F) ≫
        (restrictLim σ K).hom.app ((restrictDiagram τ K).obj F) ≫
          lim.map ((diagramTriangle σ τ ρ K h).app F) =
      (restrictTriangle σ τ ρ h).app (limit F) ≫ (restrictLim ρ K).hom.app F := by
  refine limit.hom_ext fun k => ?_
  have h₁ := limMap_π ((diagramTriangle σ τ ρ K h).app F) k
  have h₂ := restrictLim_π σ ((restrictDiagram τ K).obj F) k
  have h₃ := congrArg (ModuleCat.restrictScalars.{u} σ).map (restrictLim_π τ F k)
  have h₄ := (restrictTriangle σ τ ρ h).naturality (limit.π F k)
  have h₅ := restrictLim_π ρ F k
  refine triangle_π h₁ h₂ (((ModuleCat.restrictScalars.{u} σ).map_comp _ _).symm.trans h₃) h₄ h₅

private theorem limit_counit {ε : R →+* R} (h : ε = RingHom.id R) (F : K ⥤ ModuleCat.{u} R) :
    (restrictLim ε K).hom.app F ≫ lim.map ((diagramCounit K ε h).app F) =
      (restrictCounit ε h).app (limit F) := by
  refine limit.hom_ext fun k => ?_
  have h₁ := limMap_π ((diagramCounit K ε h).app F) k
  have h₂ := restrictLim_π ε F k
  have h₃ := (restrictCounit ε h).naturality (limit.π F k)
  exact counit_π h₁ h₂ h₃

/-- Restriction of scalars of derived limits along two successive maps of rings. -/
theorem derivedRestrict_triangle (h : τ.comp σ = ρ) (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} T)) :
    derivedRestrict σ ((restrictDiagram τ K).mapCochainComplexPlus.obj L) ≫
        (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map (derivedRestrict τ L) ≫
          (scalarTriangle σ τ ρ h).app ((derivedLimit T K).obj (Plus.Q.obj L)) =
      (derivedLimit R K).map
          (Plus.Q.map ((diagramTriangle σ τ ρ K h).mapCochainComplexPlus.app L)) ≫
        derivedRestrict ρ L := by
  refine restrictDerived_triangle lim lim lim (restrictDiagram τ K) (restrictDiagram σ K)
    (restrictDiagram ρ K) _ _ _ (restrictLim τ K) (restrictLim σ K) (restrictLim ρ K)
    (limit_restrict_acyclic S T τ K) (limit_restrict_acyclic R S σ K)
    (limit_restrict_acyclic R T ρ K) ?_ (diagramTriangle σ τ ρ K h) (restrictTriangle σ τ ρ h)
    (limit_triangle h) _ (derivedComposite_Q _ _ _ _) L
  intro I hI
  subst h
  exact limit_restrict_acyclic R T (τ.comp σ) K I hI

/-- Restriction of scalars of derived limits along the identity. -/
theorem derivedRestrict_counit {ε : R →+* R} (h : ε = RingHom.id R)
    (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) :
    derivedRestrict ε L ≫ (scalarCounit ε h).app ((derivedLimit R K).obj (Plus.Q.obj L)) =
      (derivedLimit R K).map (Plus.Q.map ((diagramCounit K ε h).mapCochainComplexPlus.app L)) :=
  restrictDerived_counit lim (restrictDiagram ε K) _ (restrictLim ε K)
    (limit_restrict_acyclic R R ε K) (restrictCounit ε h) (diagramCounit K ε h) (limit_counit h) L

variable {w : K' ⥤ K} {w' : K'' ⥤ K'} {w'' : K'' ⥤ K}

private theorem derivedPull_comp (α : w' ⋙ w ⟶ w'') (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) :
    (derivedPull w L ≫ derivedPull w' ((pullDiagram w R).mapCochainComplexPlus.obj L)) ≫
        (derivedLimit R K'').map
          (Plus.Q.map ((pullTriangle w w' w'' R α).mapCochainComplexPlus.app L)) =
      derivedPull w'' L := by
  refine (congrArg (· ≫ (derivedLimit R K'').map
    (Plus.Q.map ((pullTriangle w w' w'' R α).mapCochainComplexPlus.app L)))
      (transfer_trans lim lim lim (pullDiagram w R) (pullDiagram w' R) (limitRestriction w)
        (limitRestriction w') L)).trans ?_
  refine (transfer_whisker lim lim (pullDiagram w R ⋙ pullDiagram w' R) (pullDiagram w'' R) _
    (pullTriangle w w' w'' R α) L).trans ?_
  refine congrArg (fun t => (transfer lim lim (pullDiagram w'' R) t).app L) ?_
  exact NatTrans.ext (funext fun F => pre_triangle R α F)

variable {L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
  {L' : CochainComplex.Plus (K' ⥤ ModuleCat.{u} S)} {L'' : CochainComplex.Plus (K'' ⥤ ModuleCat.{u} T)}

/-- Composition of changes of derived limits. Let `α : w' ⋙ w ⟶ w''`, and let the maps `s`, `s'` and
`s''` of complexes of diagrams be compatible with `α`. Then the change given by `s''` is the change
given by `s`, followed by the change given by `s'`. -/
theorem derivedChange_comp (h : τ.comp σ = ρ) (α : w' ⋙ w ⟶ w'')
    (s : (pullDiagram w R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram σ K').mapCochainComplexPlus.obj L')
    (s' : (pullDiagram w' S).mapCochainComplexPlus.obj L' ⟶
      (restrictDiagram τ K'').mapCochainComplexPlus.obj L'')
    (s'' : (pullDiagram w'' R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram ρ K'').mapCochainComplexPlus.obj L'')
    (e : (pullDiagram w' R).mapCochainComplexPlus.map s ≫
        (restrictDiagram σ K'').mapCochainComplexPlus.map s' ≫
          (diagramTriangle σ τ ρ K'' h).mapCochainComplexPlus.app L'' =
      (pullTriangle w w' w'' R α).mapCochainComplexPlus.app L ≫ s'') :
    derivedChange s ≫
        (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map (derivedChange s') ≫
          (scalarTriangle σ τ ρ h).app ((derivedLimit T K'').obj (Plus.Q.obj L'')) =
      derivedChange s'' := by
  let U := (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus
  refine (congrArg (fun z => derivedChange s ≫ z ≫
    (scalarTriangle σ τ ρ h).app ((derivedLimit T K'').obj (Plus.Q.obj L'')))
      (map_expand U (derivedPull w' L') _ (derivedRestrict τ L''))).trans ?_
  exact compose_paste (derivedRestrict_pull σ w' L') (derivedRestrict_naturality s').symm
    (derivedRestrict_triangle h L'') (derivedPull_naturality w' s) (derivedPull_comp α L)
    (map_three (Plus.Q ⋙ derivedLimit R K'') e)

/-- The change of derived limits along the identity is the identity. -/
theorem derivedChange_id {w : K ⥤ K} (ι : w ⟶ 𝟭 K) {ε : R →+* R} (h : ε = RingHom.id R)
    (s : (pullDiagram w R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram ε K).mapCochainComplexPlus.obj L)
    (e : s ≫ (diagramCounit K ε h).mapCochainComplexPlus.app L =
      (pullCounit R ι).mapCochainComplexPlus.app L) :
    derivedChange s ≫ (scalarCounit ε h).app ((derivedLimit R K).obj (Plus.Q.obj L)) = 𝟙 _ := by
  refine counit_paste (derivedRestrict_counit h L) (((Plus.Q ⋙ derivedLimit R K).map_comp _ _).symm.trans
    (congrArg (Plus.Q ⋙ derivedLimit R K).map e)) ?_
  refine (transfer_whisker lim lim (pullDiagram w R) (𝟭 _) _ (pullCounit R ι) L).trans ?_
  have hι : limitRestriction w ≫ Functor.whiskerRight (pullCounit R ι) lim =
      𝟙 (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R) :=
    NatTrans.ext (funext fun F => pre_counit R ι F)
  exact (congrArg (fun t => (transfer lim lim (𝟭 (K ⥤ ModuleCat.{u} R)) t).app L) hι).trans
    (transfer_refl lim L)

end Limits

section Towers

variable {K K' K'' : Type v} [Category.{u} K] [Category.{u} K'] [Category.{u} K'']
  [EssentiallySmall.{u} K] [EssentiallySmall.{u} K'] [EssentiallySmall.{u} K'']
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T}

/-- Restriction of scalars of derived towers along two successive maps of rings. -/
theorem derivedTowerRestrict_triangle (h : τ.comp σ = ρ)
    (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} T)) :
    derivedTowerRestrict σ ((restrictDiagram τ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj L) ≫
        (restrictTower σ).mapDerivedCategoryPlus.map (derivedTowerRestrict τ L) ≫
          (towerTriangle σ τ ρ h).app ((derivedTower K T).obj (Plus.Q.obj L)) =
      (derivedTower K R).map
          (Plus.Q.map ((diagramTriangle σ τ ρ (K × ℕ+ᵒᵈ) h).mapCochainComplexPlus.app L)) ≫
        derivedTowerRestrict ρ L := by
  refine restrictDerived_triangle (chartLimit K R) (chartLimit K S) (chartLimit K T)
    (restrictDiagram τ (K × ℕ+ᵒᵈ)) (restrictDiagram σ (K × ℕ+ᵒᵈ))
    (restrictDiagram ρ (K × ℕ+ᵒᵈ)) _ _ _ (restrictChartLimit τ K) (restrictChartLimit σ K)
    (restrictChartLimit ρ K) (chartLimit_restrict_acyclic τ) (chartLimit_restrict_acyclic σ)
    (chartLimit_restrict_acyclic ρ) ?_ (diagramTriangle σ τ ρ (K × ℕ+ᵒᵈ) h)
    ((Functor.whiskeringRight ℕ+ᵒᵈ _ _).map (restrictTriangle σ τ ρ h)) (fun M => ?_) _
    (derivedComposite_Q _ _ _ _) L
  · intro I hI
    subst h
    exact chartLimit_restrict_acyclic (τ.comp σ) I hI
  · exact NatTrans.ext (funext fun r => limit_triangle h (((towerRows K T).obj M).obj r))

/-- Restriction of scalars of derived towers along the identity. -/
theorem derivedTowerRestrict_counit {ε : R →+* R} (h : ε = RingHom.id R)
    (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)) :
    derivedTowerRestrict ε L ≫ (towerCounit ε h).app ((derivedTower K R).obj (Plus.Q.obj L)) =
      (derivedTower K R).map
        (Plus.Q.map ((diagramCounit (K × ℕ+ᵒᵈ) ε h).mapCochainComplexPlus.app L)) :=
  restrictDerived_counit (chartLimit K R) (restrictDiagram ε (K × ℕ+ᵒᵈ)) _ (restrictChartLimit ε K)
    (chartLimit_restrict_acyclic ε) ((Functor.whiskeringRight ℕ+ᵒᵈ _ _).map (restrictCounit ε h))
    (diagramCounit (K × ℕ+ᵒᵈ) ε h)
    (fun M => NatTrans.ext (funext fun r => limit_counit h (((towerRows K R).obj M).obj r))) L

variable {w : K' ⥤ K} {w' : K'' ⥤ K'} {w'' : K'' ⥤ K}

private theorem towerPull_comp (α : w' ⋙ w ⟶ w'')
    (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)) :
    (towerPull w L ≫ towerPull w'
        ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj L)) ≫
        (derivedTower K'' R).map (Plus.Q.map
          ((pullTriangle _ _ _ R (orderTriangle α)).mapCochainComplexPlus.app L)) =
      towerPull w'' L := by
  refine (congrArg (· ≫ (derivedTower K'' R).map (Plus.Q.map
      ((pullTriangle _ _ _ R (orderTriangle α)).mapCochainComplexPlus.app L)))
      (transfer_trans (chartLimit K R) (chartLimit K' R) (chartLimit K'' R)
        (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R) (pullDiagram (Functor.prod w' (𝟭 ℕ+ᵒᵈ)) R)
        (chartRestriction R w) (chartRestriction R w') L)).trans ?_
  refine (transfer_whisker (chartLimit K R) (chartLimit K'' R)
    (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R ⋙ pullDiagram (Functor.prod w' (𝟭 ℕ+ᵒᵈ)) R)
    (pullDiagram (Functor.prod w'' (𝟭 ℕ+ᵒᵈ)) R) _
    (pullTriangle _ _ _ R (orderTriangle α)) L).trans ?_
  refine congrArg (fun t => (transfer (chartLimit K R) (chartLimit K'' R)
    (pullDiagram (Functor.prod w'' (𝟭 ℕ+ᵒᵈ)) R) t).app L) ?_
  exact NatTrans.ext (funext fun F => NatTrans.ext (funext fun r =>
    pre_triangle R α (((towerRows K R).obj F).obj r)))

variable {L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)}
  {L' : CochainComplex.Plus (K' × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S)}
  {L'' : CochainComplex.Plus (K'' × ℕ+ᵒᵈ ⥤ ModuleCat.{u} T)}

/-- Composition of changes of derived towers, as in `derivedChange_comp`. -/
theorem derivedTowerChange_comp (h : τ.comp σ = ρ) (α : w' ⋙ w ⟶ w'')
    (s : (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram σ (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj L')
    (s' : (pullDiagram (Functor.prod w' (𝟭 ℕ+ᵒᵈ)) S).mapCochainComplexPlus.obj L' ⟶
      (restrictDiagram τ (K'' × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj L'')
    (s'' : (pullDiagram (Functor.prod w'' (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram ρ (K'' × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj L'')
    (e : (pullDiagram (Functor.prod w' (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.map s ≫
        (restrictDiagram σ (K'' × ℕ+ᵒᵈ)).mapCochainComplexPlus.map s' ≫
          (diagramTriangle σ τ ρ (K'' × ℕ+ᵒᵈ) h).mapCochainComplexPlus.app L'' =
      (pullTriangle _ _ _ R (orderTriangle α)).mapCochainComplexPlus.app L ≫ s'') :
    derivedTowerChange s ≫
        (restrictTower σ).mapDerivedCategoryPlus.map (derivedTowerChange s') ≫
          (towerTriangle σ τ ρ h).app ((derivedTower K'' T).obj (Plus.Q.obj L'')) =
      derivedTowerChange s'' := by
  let U := (restrictTower σ).mapDerivedCategoryPlus
  refine (congrArg (fun z => derivedTowerChange s ≫ z ≫
    (towerTriangle σ τ ρ h).app ((derivedTower K'' T).obj (Plus.Q.obj L'')))
      (map_expand U (towerPull w' L') _ (derivedTowerRestrict τ L''))).trans ?_
  exact compose_paste (derivedTowerRestrict_pull σ w' L') (derivedTowerRestrict_naturality s').symm
    (derivedTowerRestrict_triangle h L'') (towerPull_naturality w' s) (towerPull_comp α L)
    (map_three (Plus.Q ⋙ derivedTower K'' R) e)

/-- The change of derived towers along the identity is the identity. -/
theorem derivedTowerChange_id {w : K ⥤ K} (ι : w ⟶ 𝟭 K) {ε : R →+* R} (h : ε = RingHom.id R)
    (s : (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram ε (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj L)
    (e : s ≫ (diagramCounit (K × ℕ+ᵒᵈ) ε h).mapCochainComplexPlus.app L =
      (pullCounit R (orderCounit ι)).mapCochainComplexPlus.app L) :
    derivedTowerChange s ≫ (towerCounit ε h).app ((derivedTower K R).obj (Plus.Q.obj L)) = 𝟙 _ := by
  refine counit_paste (derivedTowerRestrict_counit h L)
    (((Plus.Q ⋙ derivedTower K R).map_comp _ _).symm.trans
      (congrArg (Plus.Q ⋙ derivedTower K R).map e)) ?_
  refine (transfer_whisker (chartLimit K R) (chartLimit K R)
    (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R) (𝟭 _) _ (pullCounit R (orderCounit ι)) L).trans ?_
  have hι : chartRestriction R w ≫ Functor.whiskerRight (pullCounit R (orderCounit ι))
      (chartLimit K R) = 𝟙 (chartLimit K R) :=
    NatTrans.ext (funext fun F => NatTrans.ext (funext fun r =>
      pre_counit R ι (((towerRows K R).obj F).obj r)))
  exact (congrArg (fun t => (transfer (chartLimit K R) (chartLimit K R)
    (𝟭 (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)) t).app L) hι).trans (transfer_refl (chartLimit K R) L)

end Towers

end Masullo.PartII.Chapter3.EtaleMixed.SpecialTower
