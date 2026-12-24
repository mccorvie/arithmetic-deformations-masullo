module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackClosure

/-!
# Coherence of derived direct images and global sections

Paper: Complete, Theorem I.3.5.3.1, p. 102. Compare derived composites
using the units on the homotopy category. This yields equalities of
derived morphisms for the two ways of taking global sections.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.PullbackFinal
open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard

section

variable {C D E A : Type 2} [Category.{1} C] [Category.{1} D] [Category.{1} E] [Category.{1} A]
    [Abelian C] [Abelian D] [Abelian E] [Abelian A] [IsGrothendieckAbelian.{1} C]
    [IsGrothendieckAbelian.{1} D] [IsGrothendieckAbelian.{1} E] [IsGrothendieckAbelian.{1} A]
    {F : C ⥤ D} {G : D ⥤ E} {K : C ⥤ E} {T : E ⥤ A} {I : D ⥤ A} {H : C ⥤ A}
    [F.Additive] [G.Additive] [K.Additive] [T.Additive] [I.Additive] [H.Additive]
    (f : F ⋙ G ≅ K) (g : G ⋙ T ≅ I) (t : K ⋙ T ≅ H) (c : F ⋙ I ≅ H)

local notation "R" F:max => totalRightDerived F
local notation "M" F:max => Functor.mapHomotopyCategory F (ComplexShape.up ℤ)
local notation "δ" e:max => derivedComposite _ _ _ e
local notation "u" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "d" e:max => Iso.inv (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ))

private theorem unitApp (X : HomotopyCategory C (.up ℤ)) :
    (u K).app X ≫ (δ f).app (Qh.obj X) =
      Qh.map ((d f).app X) ≫ (u G).app ((M F).obj X) ≫ (R G).map ((u F).app X) := by
  have h := NatTrans.congr_app (derivedComposite_unit F G K f) X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id] at h
  exact h

private theorem homotopyAssoc
    (h : ∀ X, t.inv.app X ≫ T.map (f.inv.app X) = c.inv.app X ≫ g.inv.app (F.obj X))
    (X : HomotopyCategory C (.up ℤ)) :
    (d t).app X ≫ (M T).map ((d f).app X) =
      (d c).app X ≫ (d g).app ((M F).obj X) := by
  obtain ⟨X⟩ := X
  let a := (Functor.mapHomologicalComplexCompIso t (.up ℤ)).inv.app X
  let b := (Functor.mapHomologicalComplexCompIso f (.up ℤ)).inv.app X
  let j := (Functor.mapHomologicalComplexCompIso c (.up ℤ)).inv.app X
  let k := (Functor.mapHomologicalComplexCompIso g (.up ℤ)).inv.app
    ((F.mapHomologicalComplex (.up ℤ)).obj X)
  let Q := HomotopyCategory.quotient A (.up ℤ)
  change Q.map a ≫ Q.map ((T.mapHomologicalComplex _).map b) = Q.map j ≫ Q.map k
  rw [← Q.map_comp, ← Q.map_comp]
  apply congrArg Q.map
  apply HomologicalComplex.Hom.ext
  funext i
  exact h (X.X i)

private theorem derivedAssocAux
    (h : ∀ X, t.inv.app X ≫ T.map (f.inv.app X) = c.inv.app X ≫ g.inv.app (F.obj X))
    (X : HomotopyCategory C (.up ℤ)) :
    (u H).app X ≫ (δ t).app (Qh.obj X) ≫ (R T).map ((δ f).app (Qh.obj X)) =
    (u H).app X ≫ (δ c).app (Qh.obj X) ≫ (δ g).app ((R F).obj (Qh.obj X)) := by
  have n : (u T).app ((M K).obj X) ≫ (R T).map (Qh.map ((d f).app X)) =
      Qh.map ((M T).map ((d f).app X)) ≫ (u T).app ((M G).obj ((M F).obj X)) :=
    ((u T).naturality _).symm
  have m : (R I).map ((u F).app X) ≫ (δ g).app ((R F).obj (Qh.obj X)) =
      (δ g).app (Qh.obj ((M F).obj X)) ≫ (R T).map ((R G).map ((u F).app X)) :=
    (δ g).naturality _
  erw [← Category.assoc, unitApp t, Category.assoc, Category.assoc,
    ← (R T).map_comp, unitApp f, (R T).map_comp, (R T).map_comp,
    ← Category.assoc ((u T).app _), n, ← Category.assoc, ← Category.assoc, ← Category.assoc (Qh.map _), ← Qh.map_comp,
    homotopyAssoc f g t c h, Qh.map_comp]
  conv_rhs =>
    erw [← Category.assoc, unitApp c, Category.assoc, Category.assoc, m,
      ← Category.assoc ((u I).app _), unitApp g]
  simp only [Category.assoc]

/-- The associativity square for the project's unbounded derived composition
maps, with no requirement that any of the four maps be invertible. -/
theorem derivedComposite_assoc
    (h : ∀ X, t.inv.app X ≫ T.map (f.inv.app X) = c.inv.app X ≫ g.inv.app (F.obj X))
    (X : DerivedCategory C) :
    (δ t).app X ≫ (R T).map ((δ f).app X) =
    (δ c).app X ≫ (δ g).app ((R F).obj X) := by
  have e : (δ t) ≫ Functor.whiskerRight (δ f) (R T) =
      (δ c) ≫ Functor.whiskerLeft (R F) (δ g) ≫ (Functor.associator _ _ _).inv := by
    apply Functor.rightDerived_ext _ (u H) (HomotopyCategory.quasiIso C (.up ℤ))
    apply NatTrans.ext
    funext Y
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Category.comp_id]
    exact derivedAssocAux f g t c h Y
  have a := NatTrans.congr_app e X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.comp_id] at a
  exact a

end

section
variable {C B D : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (N : GrothendieckTopology D)
    (A : Type 1) [CommRing A]

local instance sectionsGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

local instance sectionsLimits : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
  hasLimitsOfShape_of_essentiallySmall.{1} _ _

local instance sectionsAdditive :
    (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

local notation "Γ" J:max => (sheafToPresheaf J (ModuleCat A) ⋙ lim)

variable (u : C ⥤ B) (v : B ⥤ D) (w : C ⥤ D)
    [u.IsContinuous J K] [v.IsContinuous K N] [w.IsContinuous J N]
    [RepresentablyFlat u] [RepresentablyFlat v] [RepresentablyFlat w]

private def sectionsIso :
    u.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙ Γ J ≅ Γ K := by
  have : u.op.Initial := initial_of_representablyCoflat _
  exact Functor.isoWhiskerLeft (sheafToPresheaf K _) (Functor.Initial.limIso u.op)

private theorem sectionsIso_comp (e : u ⋙ v ≅ w) (X : Sheaf N (ModuleCat.{1} A)) :
    (sectionsIso J N A w).inv.app X ≫ (Γ J).map
      ((Functor.sheafPushforwardContinuousComp' e (ModuleCat.{1} A) J K N).inv.app X) =
      (sectionsIso K N A v).inv.app X ≫
      (sectionsIso J K A u).inv.app ((v.sheafPushforwardContinuous (ModuleCat.{1} A) K N).obj X) := by
  change limit.pre X.obj w.op ≫ lim.map _ =
    limit.pre X.obj v.op ≫ limit.pre (v.op ⋙ X.obj) u.op
  apply limit.hom_ext
  intro j
  erw [Category.assoc, limit.map_π, ← Category.assoc, limit.pre_π, Category.assoc,
    limit.pre_π, limit.pre_π]
  exact limit.w X.obj (e.hom.app j.unop).op

private def compareΓ :
    totalRightDerived (Γ K) ≅ derivedPush J K A u ⋙ totalRightDerived (Γ J) := by
  have := inverseImageLex J K A u
  let adj := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have := adj.isLeftAdjoint
  have := adj.left_adjoint_additive
  refine @asIso _ _ _ _ _ (derivedComposite_isIso _ _ _ (sectionsIso J K A u) ?_)
  intro I hI
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ adj I

private def identifyΓ : RΓ J A ≅ totalRightDerived (Γ J) :=
  eqToIso (RΓ_def J A)

/-- Direct image preserves derived global sections along a flat site map.
The comparison is oriented from the source sections to those of the pushforward. -/
def sectionsPush :
    RΓ K A ≅ derivedPush J K A u ⋙ RΓ J A :=
  identifyΓ K A ≪≫ compareΓ J K A u ≪≫
    Functor.isoWhiskerLeft (derivedPush J K A u) (identifyΓ J A).symm

/-- Taking global sections after a composite agrees with doing so in
two steps, via the same triangle used for formal inverse images. -/
theorem sectionsPush_comp (e : u ⋙ v ≅ w)
    (X : DerivedCategory (Sheaf N (ModuleCat.{1} A))) :
    (sectionsPush J N A w).hom.app X ≫ (RΓ J A).map
      ((derivedPushTriangle J K N A u v w e).hom.app X) =
    (sectionsPush K N A v).hom.app X ≫
      (sectionsPush J K A u).hom.app ((derivedPush K N A v).obj X) := by
  have h : (compareΓ J N A w).hom.app X ≫ (totalRightDerived (Γ J)).map
      ((derivedPushTriangle J K N A u v w e).hom.app X) =
      (compareΓ K N A v).hom.app X ≫
        (compareΓ J K A u).hom.app ((derivedPush K N A v).obj X) :=
    derivedComposite_assoc _ _ _ _ (sectionsIso_comp J K N A u v w e) X
  simp only [sectionsPush, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← (identifyΓ J A).inv.naturality, ← Category.assoc ((compareΓ J N A w).hom.app _),
    h, Category.assoc]
  rfl

/-- The unit equation of `sectionsPush` on the homotopy category: after the derived
units, it is restriction of limits along the initial functor `u.op` followed by the
derived unit of the direct image. -/
theorem sectionsPush_unit_app (X : HomotopyCategory (Sheaf K (ModuleCat.{1} A)) (.up ℤ)) :
    letI : u.op.Initial := initial_of_representablyCoflat _
    ((homotopyMap (Γ K)).totalRightDerivedUnit Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app X ≫
      (eqToIso (RΓ_def K A)).inv.app (Qh.obj X) ≫
      (sectionsPush J K A u).hom.app (Qh.obj X) ≫
      (eqToIso (RΓ_def J A)).hom.app ((derivedPush J K A u).obj (Qh.obj X)) =
    Qh.map ((Functor.mapHomotopyCategoryCompIso
        (Functor.isoWhiskerLeft (sheafToPresheaf K _) (Functor.Initial.limIso u.op) :
          u.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙ Γ J ≅ Γ K) (.up ℤ)).inv.app X) ≫
      ((homotopyMap (Γ J)).totalRightDerivedUnit Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app
        (((u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).mapHomotopyCategory (.up ℤ)).obj X) ≫
      (totalRightDerived (Γ J)).map
        (((homotopyMap (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)).totalRightDerivedUnit
          Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app X) := by
  have h := NatTrans.congr_app (derivedComposite_unit (u.sheafPushforwardContinuous
    (ModuleCat.{1} A) J K) (Γ J) (Γ K) (sectionsIso J K A u)) X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id] at h
  have hs : (sectionsPush J K A u).hom.app (Qh.obj X) =
      (eqToIso (RΓ_def K A)).hom.app (Qh.obj X) ≫
      (derivedComposite (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K) (Γ J) (Γ K)
        (sectionsIso J K A u)).app (Qh.obj X) ≫
      (eqToIso (RΓ_def J A)).inv.app ((derivedPush J K A u).obj (Qh.obj X)) := rfl
  have hc : ∀ {P Q R : DerivedCategory (ModuleCat.{1} A)} (a : P ⟶ R) (b : Q ≅ R),
      (a ≫ b.inv) ≫ b.hom = a := fun a b => by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hs]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  exact (congrArg (_ ≫ ·) (hc _ ((eqToIso (RΓ_def J A)).app _))).trans h

end

section

variable {C B D : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (N : GrothendieckTopology D)
    (A : Type 1) [CommRing A] (u : C ⥤ B) (v : B ⥤ D) (w : C ⥤ D)
    [u.IsContinuous J K] [v.IsContinuous K N] [w.IsContinuous J N]
    [RepresentablyFlat u] [RepresentablyFlat v] [RepresentablyFlat w]

/-- Global sections map associated to a morphism into a direct image. -/
@[expose] def sectionsMap {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    (f : X ⟶ (derivedPush J K A u).obj Y) :
    (RΓ J A).obj X ⟶ (RΓ K A).obj Y :=
  (RΓ J A).map f ≫ (sectionsPush J K A u).inv.app Y

/-- Composition on global sections for arbitrary direct image coefficient maps. -/
theorem sectionsMap_comp (e : u ⋙ v ≅ w)
    {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    {Z : DerivedCategory (Sheaf N (ModuleCat.{1} A))}
    (f : X ⟶ (derivedPush J K A u).obj Y) (g : Y ⟶ (derivedPush K N A v).obj Z) :
    sectionsMap J N A w (f ≫ (derivedPush J K A u).map g ≫
      (derivedPushTriangle J K N A u v w e).inv.app Z) =
    sectionsMap J K A u f ≫ sectionsMap K N A v g := by
  have n : (RΓ J A).map ((derivedPush J K A u).map g) ≫
      (sectionsPush J K A u).inv.app ((derivedPush K N A v).obj Z) =
      (sectionsPush J K A u).inv.app Y ≫ (RΓ K A).map g :=
    (sectionsPush J K A u).inv.naturality g
  unfold sectionsMap
  rw [← cancel_mono ((sectionsPush J N A w).hom.app Z ≫
    (RΓ J A).map ((derivedPushTriangle J K N A u v w e).hom.app Z))]
  conv_rhs => rw [sectionsPush_comp]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [← (RΓ J A).map_comp ((derivedPushTriangle J K N A u v w e).inv.app Z),
    Iso.inv_hom_id_app, (RΓ J A).map_id, Category.comp_id,
    ← Category.assoc ((sectionsPush J K A u).inv.app Y), ← n, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

local instance idEquivalence : (derivedPush J J A (𝟭 C)).IsEquivalence := by
  have := Functor.isEquivalence_of_iso (derivedPullId J A).symm
  exact (siteAdjunction J J A (𝟭 C)).isEquivalence_right_of_isEquivalence_left

/-- The identity coefficient map is uniquely normalized by the composition triangle. -/
def pushIdentity (X : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    X ≅ (derivedPush J J A (𝟭 C)).obj X :=
  (derivedPush J J A (𝟭 C)).preimageIso
    ((derivedPushTriangle J J J A (𝟭 C) (𝟭 C) (𝟭 C) (Iso.refl _)).app X)

/-- Identity on global sections for the identity coefficient comparison. -/
theorem sectionsMap_id (X : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    sectionsMap J J A (𝟭 C) (pushIdentity J A X).hom = 𝟙 _ := by
  let t := (pushIdentity J A X).hom
  have h : (derivedPush J J A (𝟭 C)).map t =
      (derivedPushTriangle J J J A (𝟭 C) (𝟭 C) (𝟭 C) (Iso.refl _)).hom.app X := by
    unfold t pushIdentity
    exact Functor.map_preimage _ _
  have e := sectionsMap_comp J J J A (𝟭 C) (𝟭 C) (𝟭 C) (Iso.refl _) t t
  rw [h, Iso.hom_inv_id_app, Category.comp_id] at e
  have : IsIso (sectionsMap J J A (𝟭 C) t) := by unfold sectionsMap t; infer_instance
  exact (cancel_epi (sectionsMap J J A (𝟭 C) t)).mp (e.symm.trans (Category.comp_id _).symm)

end

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L : C ⥤ D} {M : D ⥤ E} {N : C ⥤ E} {P : D ⥤ C} {Q : E ⥤ D} {R : E ⥤ C}

private theorem transposeComp (a : L ⊣ P) (b : M ⊣ Q) (d : N ⊣ R) (e : R ≅ Q ⋙ P)
    {X : C} {Y : D} {Z : E} (f : L.obj X ⟶ Y) (g : M.obj Y ⟶ Z) :
    d.homEquiv _ _ (((d.ofNatIsoRight e).leftAdjointUniq (a.comp b)).hom.app X ≫
      M.map f ≫ g) =
      a.homEquiv _ _ f ≫ P.map (b.homEquiv _ _ g) ≫ e.inv.app Z := by
  let d' := d.ofNatIsoRight e
  rw [← cancel_mono (e.hom.app Z), Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id, ← Adjunction.homEquiv_ofNatIsoRight_apply]
  change d'.homEquiv X Z ((d'.leftAdjointUniq (a.comp b)).hom.app X ≫ (M.map f ≫ g)) = _
  have h (k : (L ⋙ M).obj X ⟶ Z) : d'.homEquiv X Z ((d'.leftAdjointUniq (a.comp b)).hom.app X ≫ k) =
      (a.comp b).homEquiv X Z k := by
    rw [d'.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app]
    rfl
  rw [h, Adjunction.comp_homEquiv]
  dsimp only [Equiv.trans_apply]
  rw [b.homEquiv_naturality_left, a.homEquiv_naturality_right]

end

section

open Analytification PullbackClosure
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} {r : W ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    (D : ModelCover p) (E : ModelCover q) (F : ModelCover r)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]
    [AlgebraicGeometry.IsSeparated r]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "R" => Functor.mapDerivedCategory (ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := Ainf c)))))

/-- The map on formal sections defined by transposing a coefficient pullback
and then applying the canonical comparison for derived direct images. -/
@[expose] def formalSectionsMap (f : Y ⟶ Z) (hf : f ≫ q = p)
    (a : (formalPull A f hf).obj (AΩ_formal c E) ⟶ AΩ_formal c D) :
    formalSections c E ⟶ formalSections c D :=
  (R).map (sectionsMap (formalZariski q) (formalZariski p) A (formalOpenMap f hf)
    ((formalPullAdjunction A f hf).homEquiv _ _ a))

/-- The action on sections of the transpose of the identity coefficient map. -/
theorem formalSectionsMap_id :
    formalSectionsMap c D D (𝟙 Y) (Category.id_comp p)
      (((formalPullAdjunction A (𝟙 Y) (Category.id_comp p)).homEquiv _ _).symm
        (pushIdentity (formalZariski p) A (AΩ_formal c D)).hom) = 𝟙 _ := by
  unfold formalSectionsMap
  erw [Equiv.apply_symm_apply, sectionsMap_id]
  exact (R).map_id _

/-- The action on formal sections preserves composition of coefficient
pullbacks, with the exact composition constraint used on the formal sites. -/
theorem formalSectionsMap_comp
    (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W) (hg : g ≫ r = q) (hfg : (f ≫ g) ≫ r = p)
    (a : (formalPull A g hg).obj (AΩ_formal c F) ⟶ AΩ_formal c E)
    (b : (formalPull A f hf).obj (AΩ_formal c E) ⟶ AΩ_formal c D) :
    formalSectionsMap c D F (f ≫ g) hfg
      ((formalPullComp A f hf g hg).hom.app (AΩ_formal c F) ≫ (formalPull A f hf).map a ≫ b) =
      formalSectionsMap c E F g hg a ≫ formalSectionsMap c D E f hf b := by
  let e := derivedPushTriangle (formalZariski r) (formalZariski q) (formalZariski p) A
    (formalOpenMap g hg) (formalOpenMap f hf) (formalOpenMap (f ≫ g) hfg) (Iso.refl _)
  have h := transposeComp (formalPullAdjunction A g hg) (formalPullAdjunction A f hf)
    (formalPullAdjunction A (f ≫ g) hfg) e a b
  unfold formalSectionsMap
  erw [h, sectionsMap_comp, (R).map_comp]
  rfl

/-- Identify the existing pullback on formal sections once its map to the
inverse image has been computed in the direct image presentation. -/
theorem formalSections_pullback_eq (f : Y ⟶ Z) (hf : f ≫ q = p)
    (h : (formalPullSections A f hf).app (AΩ_formal c E) =
      sectionsMap (formalZariski q) (formalZariski p) A (formalOpenMap f hf)
        ((formalPullAdjunction A f hf).unit.app (AΩ_formal c E))) :
    formalSections_pullback c D E f hf =
      formalSectionsMap c D E f hf (AΩ_formal_pullback c D E f hf) := by
  unfold formalSections_pullback formalSectionsMap
  erw [formalSectionsToInverseImage_eq, h, Functor.comp_map, ← (R).map_comp,
    Adjunction.homEquiv_unit]
  apply congrArg (R).map
  unfold sectionsMap
  rw [(RΓ (formalZariski q) A).map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun z => (RΓ (formalZariski q) A).map
      ((formalPullAdjunction A f hf).unit.app (AΩ_formal c E)) ≫ z)
    ((sectionsPush (formalZariski q) (formalZariski p) A (formalOpenMap f hf)).inv.naturality
      (AΩ_formal_pullback c D E f hf)).symm

end

end Masullo.Foundations.PrismaticSite.AOmega.PullbackFinal
