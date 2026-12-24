module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullback

/-!
# Reindexing the complexes defining presheaf décalage

Paper: BMS, flat change of topos. Compute the comparison on cochain
complexes and descend the two coherence identities by localization.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.PullbackFinal
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard

section
variable {C D E : Type 2} [Category.{1} C] [Category.{1} D] [Category.{1} E]
    [Abelian C] [Abelian D] [Abelian E]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private theorem inverseSquare {S : Type*} [Category* S] {X Y Z V : S}
    (a : X ≅ Y) (b : Y ≅ Z) (c : X ≅ V) (d : V ≅ Z)
    (h : a.hom = c.hom ≫ d.hom ≫ b.inv) :
    b.inv ≫ a.inv = d.inv ≫ c.inv := by
  apply (Iso.inv_eq_inv (a ≪≫ b) (c ≪≫ d)).mpr
  rw [Iso.trans_hom, Iso.trans_hom, h, Category.assoc, Category.assoc, b.inv_hom_id,
    Category.comp_id]

private theorem exactUnit_comp (X : CochainComplex C ℤ) :
    (F ⋙ G).mapDerivedCategoryFactors.inv.app X ≫
      (Functor.mapDerivedCategoryCompIso F G).inv.app (Q.obj X) =
      G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj X) ≫
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app X) := by
  have hi : (Functor.mapHomologicalComplexCompIso (F := F) (G := G) (Iso.refl (F ⋙ G))
      (.up ℤ)).hom.app X = 𝟙 _ := by rfl
  refine inverseSquare ((Functor.mapDerivedCategoryCompIso F G).app (Q.obj X))
    ((F ⋙ G).mapDerivedCategoryFactors.app X)
    (G.mapDerivedCategory.mapIso (F.mapDerivedCategoryFactors.app X))
    (G.mapDerivedCategoryFactors.app ((F.mapHomologicalComplex (.up ℤ)).obj X)) ?_
  have h := Functor.mapDerivedCategoryCompIso_hom_app_Q_obj F G X
  erw [hi, Q.map_id, Category.id_comp] at h
  exact h

end

section
variable (C : Type 1) [Category.{0} C] (A : Type 1) [CommRing A] (x : A)

private def strictEta :
    CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ ⥤ CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ :=
  ((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} A)).obj
    AsSmall.down).mapHomologicalComplex (.up ℤ) ⋙
  etaDiagram (AsSmall.{1} Cᵒᵖ) x ⋙
  ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} A)).obj
    AsSmall.up).mapHomologicalComplex (.up ℤ)

private def etaFactor :
    Q ⋙ presheafEta C A x ≅
      strictEta C A x ⋙ Q := by
  let S := AsSmall.{1} Cᵒᵖ
  let F := (Functor.whiskeringLeft S Cᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
  let G := (Functor.whiskeringLeft Cᵒᵖ S (ModuleCat.{1} A)).obj AsSmall.up
  let t := Localization.fac _ (etaDiagram_inverts S x) Q
  exact Functor.isoWhiskerRight F.mapDerivedCategoryFactors
      (derivedEtaDiagram S x ⋙ G.mapDerivedCategory) ≪≫
    Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ))
      (Functor.isoWhiskerRight t G.mapDerivedCategory ≪≫
        Functor.isoWhiskerLeft (etaDiagram S x) G.mapDerivedCategoryFactors)

end

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] {F G : D ⥤ E}

private def descendIso (e : L ⋙ F ≅ L ⋙ G) : F ≅ G := by
  let V := (Functor.whiskeringLeft _ _ E).obj L
  have : V.Full := Localization.full_whiskeringLeft L W E
  have : V.Faithful := Localization.faithful_whiskeringLeft L W E
  exact V.preimageIso e

private theorem descendIso_app (e : L ⋙ F ≅ L ⋙ G) (X : C) :
    (descendIso L W e).hom.app (L.obj X) = e.hom.app X := by
  let V := (Functor.whiskeringLeft _ _ E).obj L
  have : V.Full := Localization.full_whiskeringLeft L W E
  exact NatTrans.congr_app (V.map_preimage (X := F) (Y := G) e.hom) X

end

section
variable {C B D : Type*} [Category* C] [Category* B] [Category* D]
  {E : C ⥤ C} {H : B ⥤ B} {K : D ⥤ D} {T : B ⥤ C} {V : D ⥤ B} {W : D ⥤ C}

/-- Pasting two squares computed on representatives cancels the
factorization isomorphism at the intermediate object. -/
private theorem pasteFactors (f : T ⋙ E ⟶ H ⋙ T) (g : V ⋙ H ⟶ K ⋙ V)
    (h : W ⋙ E ⟶ K ⋙ W) (δ : W ⟶ V ⋙ T)
    {Y Y' : D} {Z Z' : B} {X X' : C}
    (a : K.obj Y ≅ Y') (b : H.obj Z ≅ Z') (c : E.obj X ≅ X')
    (v : Z ≅ V.obj Y) (v' : Z' ≅ V.obj Y')
    (u : X ≅ T.obj Z) (u' : X' ≅ T.obj Z')
    (w : X ≅ W.obj Y) (w' : X' ≅ W.obj Y')
    (d : w.hom ≫ δ.app Y = u.hom ≫ T.map v.hom)
    (d' : w'.hom ≫ δ.app Y' = u'.hom ≫ T.map v'.hom)
    (hf : E.map u.hom ≫ f.app Z = c.hom ≫ u'.hom ≫ T.map b.inv)
    (hg : H.map v.hom ≫ g.app Y = b.hom ≫ v'.hom ≫ V.map a.inv)
    (hh : E.map w.hom ≫ h.app Y = c.hom ≫ w'.hom ≫ W.map a.inv) :
    h.app Y ≫ δ.app (K.obj Y) =
      E.map (δ.app Y) ≫ f.app (V.obj Y) ≫ T.map (g.app Y) := by
  have n : E.map (T.map v.hom) ≫ f.app (V.obj Y) = f.app Z ≫ T.map (H.map v.hom) :=
    f.naturality _
  have m : W.map a.inv ≫ δ.app (K.obj Y) = δ.app Y' ≫ T.map (V.map a.inv) :=
    δ.naturality _
  rw [← cancel_epi (E.map w.hom), ← Category.assoc, hh, Category.assoc, Category.assoc, m,
    ← Category.assoc w'.hom, d']
  conv_rhs =>
    rw [← Category.assoc, ← E.map_comp, d, E.map_comp, Category.assoc,
      ← Category.assoc (E.map (T.map _)), n, Category.assoc,
      ← Category.assoc, hf, ← T.map_comp, hg]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (T.map b.inv), ← T.map_comp b.inv b.hom, b.inv_hom_id, T.map_id, Category.id_comp]

end

section
variable {C B D : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} D]
    (A : Type 1) [CommRing A] (x : A) (u : C ⥤ B) (v : B ⥤ D)

local notation "R" u:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) (Functor.op u)
local notation "P" C:max => (Cᵒᵖ ⥤ (ModuleCat A : Type 2))
local notation "E" C:max => presheafEta C A x
local notation "T" u:max => Functor.mapDerivedCategory (R u)
local notation "k" u:max => Iso.symm (Functor.mapDerivedCategoryFactors (R u))
local notation "r" u:max => Functor.mapHomologicalComplex (R u) (ComplexShape.up ℤ)

private def strictChange :
    Q ⋙ T u ⋙ E C ≅ Q ⋙ E B ⋙ T u :=
  Functor.isoWhiskerRight (k u).symm (E C) ≪≫
    Functor.isoWhiskerLeft (r u) (etaFactor C A x) ≪≫
    Functor.isoWhiskerLeft (strictEta B A x) (k u) ≪≫
    Functor.isoWhiskerRight (etaFactor B A x).symm (T u)

/-- Reindexing décalage, induced by the identity of the two strict diagrams. -/
def etaChange : T u ⋙ E C ≅ E B ⋙ T u := by
  exact descendIso Q (HomologicalComplex.quasiIso (P B) (.up ℤ))
    (F := T u ⋙ E C) (G := E B ⋙ T u) (strictChange A x u)

private theorem etaChange_project (X : CochainComplex (P B) ℤ) :
    (E C).map ((k u).hom.app X) ≫ (etaChange A x u).hom.app (Q.obj X) =
      (etaFactor C A x).hom.app ((r u).obj X) ≫ (k u).hom.app ((strictEta B A x).obj X) ≫
        (T u).map ((etaFactor B A x).inv.app X) := by
  have hh : (etaChange A x u).hom.app (Q.obj X) = (strictChange A x u).hom.app X :=
    descendIso_app Q (HomologicalComplex.quasiIso (P B) (.up ℤ))
      (F := T u ⋙ E C) (G := E B ⋙ T u) (strictChange A x u) X
  rw [hh]
  change (E C).map ((k u).hom.app X) ≫ (E C).map ((k u).inv.app X) ≫
    ((etaFactor C A x).hom.app ((r u).obj X) ≫ (k u).hom.app ((strictEta B A x).obj X) ≫
        (T u).map ((etaFactor B A x).inv.app X)) = _
  rw [← Category.assoc, ← (E C).map_comp, Iso.hom_inv_id_app, (E C).map_id]
  exact Category.id_comp _

local notation "δ" => Iso.inv (Functor.mapDerivedCategoryCompIso (R v) (R u))

private theorem etaCompProject (X : CochainComplex (P D) ℤ) :
    let Y := Q.obj X
    (etaChange A x (u ⋙ v)).hom.app Y ≫ (δ).app ((E D).obj Y) =
      (E C).map ((δ).app Y) ≫ (etaChange A x u).hom.app ((T v).obj Y) ≫
        (T u).map ((etaChange A x v).hom.app Y) := by
  intro Y
  exact pasteFactors (etaChange A x u).hom (etaChange A x v).hom
    (etaChange A x (u ⋙ v)).hom (δ)
    ((etaFactor D A x).app X) ((etaFactor B A x).app ((r v).obj X))
    ((etaFactor C A x).app ((r u).obj ((r v).obj X)))
    ((k v).app X) ((k v).app ((strictEta D A x).obj X))
    ((k u).app ((r v).obj X)) ((k u).app ((strictEta B A x).obj ((r v).obj X)))
    ((k (u ⋙ v)).app X) ((k (u ⋙ v)).app ((strictEta D A x).obj X))
    (exactUnit_comp (R v) (R u) X) (exactUnit_comp (R v) (R u) ((strictEta D A x).obj X))
    (etaChange_project A x u ((r v).obj X)) (etaChange_project A x v X)
    (etaChange_project A x (u ⋙ v) X)

/-- The derived reindexing isomorphism agrees with the derived composition
comparison on every object, by localization of the strict diagram. -/
theorem etaChange_comp (Y : DerivedCategory (P D)) :
    (etaChange A x (u ⋙ v)).hom.app Y ≫ (δ).app ((E D).obj Y) =
      (E C).map ((δ).app Y) ≫ (etaChange A x u).hom.app ((T v).obj Y) ≫
        (T u).map ((etaChange A x v).hom.app Y) := by
  have h : (etaChange A x (u ⋙ v)).hom ≫ Functor.whiskerLeft (E D) (δ) =
      Functor.whiskerRight (δ) (E C) ≫ Functor.whiskerLeft (T v) (etaChange A x u).hom ≫
        Functor.whiskerRight (etaChange A x v).hom (T u) := by
    apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso (P D) (.up ℤ))
    intro X
    exact etaCompProject A x u v X
  exact NatTrans.congr_app h Y

/-- Identity for derived restriction, with Mathlib's normalization. -/
@[expose] def reindexId (C : Type 1) [Category.{0} C] :
    𝟭 (DerivedCategory (P C)) ≅ T (𝟭 C) :=
  (Functor.mapDerivedCategoryIdIso (P C)).symm

private theorem reindexId_project (X : CochainComplex (P C) ℤ) :
    (reindexId A C).hom.app (Q.obj X) = (k (𝟭 C)).hom.app X := by
  have hi : (Functor.mapHomologicalComplexIdIso (P C) (.up ℤ)).hom.app X = 𝟙 _ := by rfl
  have h := Functor.mapDerivedCategoryIdIso_hom_app X
  erw [hi, Q.map_id, Category.comp_id] at h
  exact (Iso.inv_eq_inv ((Functor.mapDerivedCategoryIdIso (P C)).app (Q.obj X))
    ((𝟭 (P C)).mapDerivedCategoryFactors.app X)).mpr h

private theorem etaIdProject (X : CochainComplex (P C) ℤ) :
    let Y := Q.obj X
    (E C).map ((reindexId A C).hom.app Y) ≫ (etaChange A x (𝟭 C)).hom.app Y =
      (reindexId A C).hom.app ((E C).obj Y) := by
  intro Y
  have n : (reindexId A C).hom.app (Q.obj ((strictEta C A x).obj X)) ≫
        (T (𝟭 C)).map ((etaFactor C A x).inv.app X) =
      (etaFactor C A x).inv.app X ≫ (reindexId A C).hom.app ((E C).obj Y) :=
    ((reindexId A C).hom.naturality _).symm
  unfold Y at *
  rw [reindexId_project] at n
  rw [reindexId_project, etaChange_project]
  erw [n, ← Category.assoc ((etaFactor C A x).hom.app _)]
  exact (congrArg (fun f => f ≫ (reindexId A C).hom.app ((E C).obj (Q.obj X)))
    ((etaFactor C A x).hom_inv_id_app X)).trans (Category.id_comp _)

/-- The comparison for the identity is induced by the derived unit itself. -/
theorem etaChange_id (Y : DerivedCategory (P C)) :
    (E C).map ((reindexId A C).hom.app Y) ≫ (etaChange A x (𝟭 C)).hom.app Y =
      (reindexId A C).hom.app ((E C).obj Y) := by
  have h : Functor.whiskerRight (reindexId A C).hom (E C) ≫ (etaChange A x (𝟭 C)).hom =
      Functor.whiskerLeft (E C) (reindexId A C).hom := by
    apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso (P C) (.up ℤ))
    intro X
    exact etaIdProject A x X
  exact NatTrans.congr_app h Y

end

end Masullo.Foundations.PrismaticSite.AOmega.PullbackFinal
