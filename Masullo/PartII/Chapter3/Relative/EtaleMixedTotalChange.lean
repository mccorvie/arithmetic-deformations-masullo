module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedVerticalTotal
public import Masullo.PartII.Chapter3.Relative.EtaleMixedHorizontalTotal
public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientForms_Chart
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-!
# Semilinear changes of the mixed total complex

Complete II.3.5.2.2, pp. 189–190. Form the map on each precision limit,
then use the coproduct injections in total degree. The two projection
squares can thus be tested on the original finite-level maps.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.TotalChange

open CategoryTheory CategoryTheory.Limits AffineCris HomologicalComplex₂ Preadditive
open ModuleCat (restrictScalars)
open scoped Simplicial
universe u
local notation "upN" => ComplexShape.up ℕ
local notation "Idx" => SimplexCategory × ℕᵒᵖ
attribute [local instance] cochainSigns ModuleCat.hasLimitsOfShape

section Towers

variable {V W : Type*} [Category* V] [Category* W]
  [HasLimitsOfShape ℕᵒᵖ V] [HasLimitsOfShape ℕᵒᵖ W]
  (F : W ⥤ V) [PreservesLimitsOfShape ℕᵒᵖ F]
  {X : ℕᵒᵖ ⥤ V} {Y : ℕᵒᵖ ⥤ W}

/-- The induced map into a preserved precision limit. -/
def towerMap (f : X ⟶ Y ⋙ F) : limit X ⟶ F.obj (limit Y) :=
  (isLimitOfPreserves F (limit.isLimit Y)).lift ⟨_, (limit.cone X).π ≫ f⟩

/-- Evaluation of the induced tower map at a single precision. -/
theorem towerMap_apply (f : X ⟶ Y ⋙ F) (k : ℕᵒᵖ) :
    towerMap F f ≫ F.map (limit.π Y k) = limit.π X k ≫ f.app k :=
  (isLimitOfPreserves F (limit.isLimit Y)).fac ⟨_, (limit.cone X).π ≫ f⟩ k

/-- Maps into the restricted limit agree if all their projections agree. -/
theorem tower_ext (Y : ℕᵒᵖ ⥤ W) {A : V} {f g : A ⟶ F.obj (limit Y)}
    (h : ∀ k, f ≫ F.map (limit.π Y k) = g ≫ F.map (limit.π Y k)) : f = g :=
  (isLimitOfPreserves F (limit.isLimit Y)).hom_ext h

private theorem tower_square {U : ℕᵒᵖ ⥤ V} {D : ℕᵒᵖ ⥤ W}
    (f : X ⟶ Y ⋙ F) (g : U ⟶ D ⋙ F) (a : X ⟶ U) (b : Y ⟶ D)
    (h : ∀ k, f.app k ≫ F.map (b.app k) = a.app k ≫ g.app k) :
    towerMap F f ≫ F.map (lim.map b) = lim.map a ≫ towerMap F g := by
  apply tower_ext F D
  intro k
  erw [Category.assoc, ← F.map_comp, limit.map_π b, F.map_comp, ← Category.assoc,
    towerMap_apply, Category.assoc, h, Category.assoc, towerMap_apply, ← Category.assoc (lim.map a),
    limit.map_π a, Category.assoc]

private theorem tower_compare {A : V} {B : W} (a : A ⟶ limit X) (b : B ⟶ limit Y)
    (m : A ⟶ F.obj B) (g : X ⟶ Y ⋙ F)
    (h : ∀ k, m ≫ F.map (b ≫ limit.π Y k) = (a ≫ limit.π X k) ≫ g.app k) :
    m ≫ F.map b = a ≫ towerMap F g := by
  apply tower_ext F Y
  intro k
  rw [Category.assoc, ← F.map_comp, h, Category.assoc, Category.assoc a (towerMap F g),
    towerMap_apply]

end Towers

section Cech

open AlgebraicTopology Stacks.CechPushforward

variable {V W : Type*} [Category* V] [Category* W] [Abelian V] [Abelian W]
  [HasLimitsOfShape ℕᵒᵖ V] [HasLimitsOfShape ℕᵒᵖ W]
  (F : W ⥤ V) [F.Additive] [PreservesLimitsOfShape ℕᵒᵖ F]
  {X : Idx ⥤ V} {Y : Idx ⥤ W} (f : X ⟶ Y ⋙ F)

private def onSimplices : Functor.curry.obj X ⋙ lim ⟶ (Functor.curry.obj Y ⋙ lim) ⋙ F where
  app q := towerMap F (Y := (Functor.curry.obj Y).obj q) ((Functor.curry.map f).app q)
  naturality i j a := by
    symm
    apply tower_square F _ _ ((Functor.curry.obj X).map a) ((Functor.curry.obj Y).map a)
    intro k
    exact (f.naturality ((a, 𝟙 k) : (i, k) ⟶ (j, k))).symm

private theorem alternating_comm {C : SimplexCategory ⥤ V} {D : SimplexCategory ⥤ W}
    (g : C ⟶ D ⋙ F) (n : ℕ) :
    g.app ⦋n⦌ ≫ F.map (((alternatingCofaceMapComplex W).obj D).d n (n+1)) =
      ((alternatingCofaceMapComplex V).obj C).d n (n+1) ≫ g.app ⦋n+1⦌ := by
  erw [alternatingCofaceMapComplex_obj_d, map_objD F D, ← alternatingCofaceMapComplex_obj_d]
  exact ((alternatingCofaceMapComplex V).map g).comm n (n+1)

/-- Čech–Alexander change of coefficients on a diagram of modules. -/
def cechMap : (cechAlexander V).obj X ⟶
    (F.mapHomologicalComplex upN).obj ((cechAlexander W).obj Y) :=
  CochainComplex.ofHom (fun n ↦ (onSimplices F f).app ⦋n⦌)
    (fun n ↦ (alternating_comm F (D := Functor.curry.obj Y ⋙ lim) (onSimplices F f) n).symm)

/-- Each component is given by the original diagram map at every precision. -/
theorem cechMap_apply (q : ℕ) (k : ℕᵒᵖ) :
    (cechMap F f).f q ≫ F.map (limit.π ((Functor.curry.obj Y).obj ⦋q⦌) k) =
      limit.π ((Functor.curry.obj X).obj ⦋q⦌) k ≫ f.app (⦋q⦌, k) :=
  towerMap_apply F (Y := (Functor.curry.obj Y).obj ⦋q⦌) ((Functor.curry.map f).app ⦋q⦌) k

private theorem cech_square {U : Idx ⥤ V} {D : Idx ⥤ W}
    (g : U ⟶ D ⋙ F) (a : X ⟶ U) (b : Y ⟶ D)
    (h : ∀ i, f.app i ≫ F.map (b.app i) = a.app i ≫ g.app i) (q : ℕ) :
    (cechMap F f).f q ≫ F.map (((cechAlexander W).map b).f q) =
      ((cechAlexander V).map a).f q ≫ (cechMap F g).f q :=
  tower_square F (Y := (Functor.curry.obj Y).obj ⦋q⦌) (D := (Functor.curry.obj D).obj ⦋q⦌)
    ((Functor.curry.map f).app ⦋q⦌) ((Functor.curry.map g).app ⦋q⦌)
    ((Functor.curry.map a).app ⦋q⦌) ((Functor.curry.map b).app ⦋q⦌) (fun k ↦ h (⦋q⦌, k))

end Cech

section Total

variable {V W : Type*} [Category* V] [Category* W] [Abelian V] [Abelian W]

-- As in Masullo.GeneralBases.Sec5, with form degree first.
private theorem total_ι_d [HasCountableCoproducts V] (B : HomologicalComplex₂ V upN upN)
    (p q n : ℕ) (h : p + q = n) (h₁ : p + 1 + q = n + 1) (h₂ : p + (q + 1) = n + 1) :
    B.ιTotal upN p q n h ≫ (B.total upN).d n (n+1) =
      (B.d p (p+1)).f q ≫ B.ιTotal upN (p+1) q (n+1) h₁ +
        ComplexShape.ε₂ upN upN upN (p, q) •
          ((B.X p).d q (q+1) ≫ B.ιTotal upN p (q+1) (n+1) h₂) := by
  rw [HomologicalComplex₂.total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel p (p+1) from rfl) q (n+1) h₁,
    B.d₂_eq upN p (show (upN).Rel q (q+1) from rfl) (n+1) h₂]
  exact congrArg (fun x ↦ x + _) (one_smul ℤˣ _)

variable [HasCountableCoproducts V] [HasCountableCoproducts W]
  (F : W ⥤ V) [F.Additive] (B : HomologicalComplex₂ V upN upN)
  (C : HomologicalComplex₂ W upN upN)
  (g : ∀ p, B.X p ⟶ (F.mapHomologicalComplex upN).obj (C.X p))

private def component (n : ℕ) : (B.total upN).X n ⟶ F.obj ((C.total upN).X n) :=
  B.totalDesc (c₁₂ := upN) (fun p q h ↦ (g p).f q ≫ F.map (C.ιTotal upN p q n h))

private theorem ι_component (p q n : ℕ) (h : p + q = n) :
    B.ιTotal upN p q n h ≫ component F B C g n =
      (g p).f q ≫ F.map (C.ιTotal upN p q n h) :=
  ι_totalDesc _ _ _ _ _

private theorem component_comm
    (hg : ∀ p q, (g p).f q ≫ F.map ((C.d p (p+1)).f q) =
      (B.d p (p+1)).f q ≫ (g (p+1)).f q) (n : ℕ) :
    (B.total upN).d n (n+1) ≫ component F B C g (n+1) =
      component F B C g n ≫ F.map ((C.total upN).d n (n+1)) := by
  apply total.hom_ext
  intro p q h
  change p + q = n at h
  have h₁ : p + 1 + q = n + 1 := by omega
  have h₂ : p + (q + 1) = n + 1 := by omega
  have hd : (g p).f q ≫ F.map ((C.X p).d q (q+1)) =
      (B.X p).d q (q+1) ≫ (g p).f (q+1) := (g p).comm _ _
  rw [← Category.assoc, total_ι_d B p q n h h₁ h₂, add_comp, Linear.units_smul_comp,
    Category.assoc, Category.assoc ((B.X p).d _ _), ι_component, ι_component,
    ← Category.assoc (B.ιTotal _ _ _ _ _), ι_component, Category.assoc, ← F.map_comp,
    total_ι_d C p q n h h₁ h₂, F.map_add, F.map_units_smul, F.map_comp, F.map_comp,
    comp_add, Linear.comp_units_smul, ← Category.assoc ((g p).f q), hg,
    ← Category.assoc ((g p).f q), hd, Category.assoc, Category.assoc ((B.X p).d _ _)]

end Total

section Pasting

variable {V W : Type*} [Category* V] [Category* W] (F : W ⥤ V)
  {A B : V} {C D E H : W}

private theorem paste (i : A ⟶ B) (m : B ⟶ F.obj C) (x : A ⟶ F.obj D)
    (j : D ⟶ C) (t : C ⟶ E) (h : i ≫ m = x ≫ F.map j) :
    i ≫ m ≫ F.map t = x ≫ F.map (j ≫ t) := by
  rw [← Category.assoc, h, Category.assoc, F.map_comp]

private theorem paste_comp (i : A ⟶ B) (m : B ⟶ F.obj C) (x : A ⟶ F.obj D)
    (j : D ⟶ C) (t : C ⟶ E) (y : D ⟶ H) (k : H ⟶ E)
    (h : i ≫ m = x ≫ F.map j) (ht : j ≫ t = y ≫ k) :
    i ≫ m ≫ F.map t = (x ≫ F.map y) ≫ F.map k := by
  rw [paste F i m x j t h, ht, F.map_comp, Category.assoc]

private theorem paste_limit (i : A ⟶ B) (m : A ⟶ F.obj C) (x : B ⟶ F.obj D)
    (j : C ⟶ D) (t : C ⟶ E) (y : D ⟶ H) (k : E ⟶ H)
    (h : m ≫ F.map j = i ≫ x) (ht : t ≫ k = j ≫ y) :
    (m ≫ F.map t) ≫ F.map k = i ≫ x ≫ F.map y := by
  rw [Category.assoc, ← F.map_comp, ht, F.map_comp, ← Category.assoc, h, Category.assoc]

private theorem paste_slot {L : V} (m : A ⟶ F.obj C) (i : A ⟶ B) (j : C ⟶ D)
    (x : B ⟶ F.obj D) (y : B ⟶ L) (z : D ⟶ H) (t : L ⟶ F.obj H)
    (h : m ≫ F.map j = i ≫ x) (ht : x ≫ F.map z = y ≫ t) :
    m ≫ F.map (j ≫ z) = (i ≫ y) ≫ t := by
  rw [F.map_comp, ← Category.assoc, h, Category.assoc, ht, Category.assoc]

end Pasting

section Change

open VerticalTotal

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  (σ : R →+* S) (τ : S →+* T)
  {Z : Idx ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
  {Y : Idx ⥤ CochainComplex (ModuleCat.{u} S) ℕ}
  {U : Idx ⥤ CochainComplex (ModuleCat.{u} T) ℕ}
variable (f : Z ⟶ Y ⋙ (restrictScalars.{u} σ).mapHomologicalComplex upN)

/-- Apply the Čech–Alexander construction in every complex degree. -/
@[expose] def bicomplex (Z : Idx ⥤ CochainComplex (ModuleCat.{u} R) ℕ) :
    HomologicalComplex₂ (ModuleCat.{u} R) upN upN :=
  ((cechAlexander _).mapHomologicalComplex upN).obj (degreewise.obj Z)

/-- The semilinear map of diagrams read in degree p. -/
@[expose] def inDegree (p : ℕ) :
    (degreewise.obj Z).X p ⟶ (degreewise.obj Y).X p ⋙ (restrictScalars.{u} σ) :=
  Functor.whiskerRight f (HomologicalComplex.eval _ upN p)

private theorem comm (p q : ℕ) :
    (cechMap (restrictScalars.{u} σ) (inDegree σ f p)).f q ≫
        (restrictScalars.{u} σ).map (((bicomplex Y).d p (p+1)).f q) =
      ((bicomplex Z).d p (p+1)).f q ≫ (cechMap (restrictScalars.{u} σ) (inDegree σ f (p+1))).f q :=
  cech_square (restrictScalars.{u} σ) (inDegree σ f p) (inDegree σ f (p+1))
    ((degreewise.obj Z).d p (p+1)) ((degreewise.obj Y).d p (p+1))
    (fun i ↦ (f.app i).comm p (p+1)) q

/-- Paper: Complete II.3.5.2.2, pp. 189–190. Change the base ring in
the mixed total complex using the given semilinear maps at finite levels. -/
def map : (totalAlexander _).obj (degreewise.obj Z) ⟶
    ((restrictScalars.{u} σ).mapHomologicalComplex upN).obj ((totalAlexander _).obj (degreewise.obj Y)) :=
  CochainComplex.ofHom
    (component (restrictScalars.{u} σ) (bicomplex Z) (bicomplex Y)
      (fun p ↦ cechMap (restrictScalars.{u} σ) (inDegree σ f p)))
    (component_comm (restrictScalars.{u} σ) (bicomplex Z) (bicomplex Y)
      (fun p ↦ cechMap (restrictScalars.{u} σ) (inDegree σ f p))
      (comm σ f))

/-- The map preserves each summand, acting through its precision limit. -/
theorem map_apply (p q n : ℕ) (h : p + q = n) :
    (bicomplex Z).ιTotal upN p q n h ≫ (map σ f).f n =
      (cechMap (restrictScalars.{u} σ) (inDegree σ f p)).f q ≫
        (restrictScalars.{u} σ).map ((bicomplex Y).ιTotal upN p q n h) :=
  ι_component (restrictScalars.{u} σ) (bicomplex Z) (bicomplex Y)
      (fun i ↦ cechMap (restrictScalars.{u} σ) (inDegree σ f i)) p q n h

/-- On the summand (p,q), projection to precision k is the given degree-p map. -/
theorem summand_π (p q : ℕ) (k : ℕᵒᵖ) :
    (cechMap (restrictScalars.{u} σ) (inDegree σ f p)).f q ≫
        (restrictScalars.{u} σ).map (limit.π ((Functor.curry.obj ((degreewise.obj Y).X p)).obj ⦋q⦌) k) =
      limit.π ((Functor.curry.obj ((degreewise.obj Z).X p)).obj ⦋q⦌) k ≫
        (f.app (⦋q⦌, k)).f p :=
  cechMap_apply (restrictScalars.{u} σ) (inDegree σ f p) q k

private theorem summand_id (Z : Idx ⥤ CochainComplex (ModuleCat.{u} R) ℕ) (p q : ℕ) :
    (cechMap (restrictScalars.{u} (RingHom.id R))
      (inDegree (RingHom.id R) (Z := Z) (Y := Z) (𝟙 Z) p)).f q = 𝟙 _ := by
  apply tower_ext (restrictScalars.{u} (RingHom.id R))
    ((Functor.curry.obj ((degreewise.obj Z).X p)).obj ⦋q⦌)
  intro k
  erw [summand_π, Category.id_comp]
  exact Category.comp_id _

/-- Identity substitutions give the identity on the total complex. -/
theorem map_id (Z : Idx ⥤ CochainComplex (ModuleCat.{u} R) ℕ) :
    map (RingHom.id R) (Z := Z) (Y := Z) (𝟙 Z) = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply total.hom_ext (K := bicomplex Z) (c₁₂ := upN)
  intro p q h
  erw [map_apply, summand_id, Category.id_comp]

variable (g : Y ⟶ U ⋙ (restrictScalars.{u} τ).mapHomologicalComplex upN)

private theorem summand_comp (p q : ℕ) :
    (cechMap (restrictScalars.{u} (τ.comp σ))
      (inDegree (τ.comp σ) (Y := U)
        (f ≫ Functor.whiskerRight g ((restrictScalars.{u} σ).mapHomologicalComplex upN)) p)).f q =
      (cechMap (restrictScalars.{u} σ) (inDegree σ f p)).f q ≫
        (restrictScalars.{u} σ).map ((cechMap (restrictScalars.{u} τ) (inDegree τ g p)).f q) := by
  apply tower_ext (restrictScalars.{u} (τ.comp σ))
    ((Functor.curry.obj ((degreewise.obj U).X p)).obj ⦋q⦌)
  intro k
  refine (summand_π (τ.comp σ) (Y := U)
    (f ≫ Functor.whiskerRight g ((restrictScalars σ).mapHomologicalComplex upN))
    p q k).trans ?_
  exact (paste_limit (restrictScalars.{u} σ) _ _ _ _ _ _ _
    (summand_π σ f p q k) (summand_π τ g p q k)).symm

/-- Successive substitutions agree with the change along the composite ring map. -/
theorem map_comp :
    map (τ.comp σ) (Y := U)
        (f ≫ Functor.whiskerRight g ((restrictScalars.{u} σ).mapHomologicalComplex upN)) =
      map σ f ≫ ((restrictScalars.{u} σ).mapHomologicalComplex upN).map (map τ g) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply total.hom_ext (K := bicomplex Z) (c₁₂ := upN)
  intro p q h
  refine (map_apply (τ.comp σ) (Y := U)
    (f ≫ Functor.whiskerRight g ((restrictScalars σ).mapHomologicalComplex upN))
    p q n h).trans ?_
  rw [summand_comp σ τ f g]
  exact (paste_comp (restrictScalars.{u} σ) _ _ _ _ _ _ _
    (map_apply σ f p q n h) (map_apply τ g p q n h)).symm

private theorem compare {A : CochainComplex (ModuleCat.{u} R) ℕ}
    {B : CochainComplex (ModuleCat.{u} S) ℕ}
    (a : (totalAlexander _).obj (degreewise.obj Z) ⟶ A)
    (b : (totalAlexander _).obj (degreewise.obj Y) ⟶ B)
    (u : A ⟶ ((restrictScalars.{u} σ).mapHomologicalComplex upN).obj B)
    (h : ∀ p q n (e : p + q = n),
      (cechMap (restrictScalars.{u} σ) (inDegree σ f p)).f q ≫
          (restrictScalars.{u} σ).map ((bicomplex Y).ιTotal upN p q n e ≫ b.f n) =
        ((bicomplex Z).ιTotal upN p q n e ≫ a.f n) ≫ u.f n) :
    map σ f ≫ ((restrictScalars.{u} σ).mapHomologicalComplex upN).map b = a ≫ u := by
  apply HomologicalComplex.hom_ext
  intro n
  apply total.hom_ext (K := bicomplex Z) (c₁₂ := upN)
  intro p q e
  exact (paste (restrictScalars.{u} σ) _ _ _ _ (b.f n) (map_apply σ f p q n e)).trans
    ((h p q n e).trans (Category.assoc _ _ _))

private theorem compare_slot {A : CochainComplex (ModuleCat.{u} R) ℕ}
    {B : CochainComplex (ModuleCat.{u} S) ℕ}
    (a : (totalAlexander _).obj (degreewise.obj Z) ⟶ A)
    (b : (totalAlexander _).obj (degreewise.obj Y) ⟶ B)
    (u : A ⟶ ((restrictScalars.{u} σ).mapHomologicalComplex upN).obj B) (k : ℕᵒᵖ)
    (v : Z.obj (⦋0⦌, k) ⟶ A) (w : Y.obj (⦋0⦌, k) ⟶ B)
    (ha : ∀ p, (bicomplex Z).ιTotal upN p 0 p rfl ≫ a.f p =
      limit.π (Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ (degreewise.obj Z).X p) k ≫ v.f p)
    (hb : ∀ p, (bicomplex Y).ιTotal upN p 0 p rfl ≫ b.f p =
      limit.π (Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ (degreewise.obj Y).X p) k ≫ w.f p)
    (za : ∀ p q n (e : p + (q+1) = n), (bicomplex Z).ιTotal upN p (q+1) n e ≫ a.f n = 0)
    (zb : ∀ p q n (e : p + (q+1) = n), (bicomplex Y).ιTotal upN p (q+1) n e ≫ b.f n = 0)
    (h : f.app (⦋0⦌, k) ≫ ((restrictScalars.{u} σ).mapHomologicalComplex upN).map w = v ≫ u) :
    map σ f ≫ ((restrictScalars.{u} σ).mapHomologicalComplex upN).map b = a ≫ u := by
  apply compare σ f a b u
  intro p q n e
  cases q with
  | zero =>
    have eq : p = n := e
    subst eq
    erw [hb, ha]
    exact paste_slot (restrictScalars.{u} σ) _ _ _ ((f.app (⦋0⦌, k)).f p) (v.f p) (w.f p) (u.f p)
      (summand_π σ f p 0 k) (HomologicalComplex.congr_hom h p)
  | succ q =>
    erw [zb, za, Functor.map_zero, comp_zero, zero_comp]
    rfl

/-- The two summand formulas for a projection to a simplex-zero tower. -/
private def IsSlot
    (Z : Idx ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (X : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (a : (totalAlexander _).obj (degreewise.obj Z) ⟶ limit X)
    (v : ∀ k, Z.obj (⦋0⦌, k) ⟶ X.obj k) : Prop :=
  ∀ k, (∀ p, (bicomplex Z).ιTotal upN p 0 p rfl ≫ (a ≫ limit.π X k).f p =
      limit.π (Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ (degreewise.obj Z).X p) k ≫ (v k).f p) ∧
    (∀ p q n (e : p + (q+1) = n),
      (bicomplex Z).ιTotal upN p (q+1) n e ≫ (a ≫ limit.π X k).f n = 0)

private theorem compare_towers {X : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
    {W : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} S) ℕ}
    {a : (totalAlexander _).obj (degreewise.obj Z) ⟶ limit X}
    {b : (totalAlexander _).obj (degreewise.obj Y) ⟶ limit W}
    {v : ∀ k, Z.obj (⦋0⦌, k) ⟶ X.obj k} {w : ∀ k, Y.obj (⦋0⦌, k) ⟶ W.obj k}
    (g : X ⟶ W ⋙ (restrictScalars.{u} σ).mapHomologicalComplex upN) (ha : IsSlot Z X a v) (hb : IsSlot Y W b w)
    (h : ∀ k, f.app (⦋0⦌, k) ≫
          ((restrictScalars.{u} σ).mapHomologicalComplex upN).map (w k) = v k ≫ g.app k) :
    map σ f ≫ ((restrictScalars.{u} σ).mapHomologicalComplex upN).map b = a ≫ towerMap ((restrictScalars.{u} σ).mapHomologicalComplex upN) g :=
  tower_compare ((restrictScalars.{u} σ).mapHomologicalComplex upN) a b (map σ f) g fun k ↦
    compare_slot σ f (a ≫ limit.π X k) (b ≫ limit.π W k) (g.app k) k (v k) (w k)
      (ha k).1 (hb k).1 (ha k).2 (hb k).2 (h k)

end Change

section Horizontal

open VerticalForms

variable {A B : DividedPowerRing.{u}} {S : CrisBase A} {T : CrisBase B}
  [Algebra.FiniteType A S.R] [Algebra.FiniteType B T.R] (σ : A →+* B)
  {N : Idx ⥤ Cris S} {M : Idx ⥤ Cris T}
  (f : N ⋙ D S ⟶ (M ⋙ D T) ⋙ (restrictScalars.{u} σ).mapHomologicalComplex upN)
  (g : N ⋙ rings S ⟶ (M ⋙ rings T) ⋙ (restrictScalars.{u} σ))

/-- The horizontal and vertical presentations of the complex of diagrams
have the same terms and differentials, even before taking limits. -/
theorem K_eq (N : Idx ⥤ Cris S) :
    HorizontalTotal.K N = VerticalTotal.degreewise.obj (N ⋙ D S) := rfl

/-- Paper: Complete II.3.5.2.2, pp. 189–190, and GB (6.2.3), p. 33.
Compatibility of the underlying ring maps with evaluation in form degree
zero suffices for the semilinear square of the horizontal projection. -/
theorem horizontal
    (h : ∀ i, (f.app i).f 0 ≫ (restrictScalars.{u} σ).map (((evaluation T).app (M.obj i)).f 0) =
      ((evaluation S).app (N.obj i)).f 0 ≫ g.app i) :
    map σ f ≫ ((restrictScalars.{u} σ).mapHomologicalComplex upN).map (HorizontalTotal.projection M) =
      HorizontalTotal.projection N ≫ cechMap (restrictScalars.{u} σ) g := by
  apply compare σ f (HorizontalTotal.projection N) (HorizontalTotal.projection M)
  intro p q n e
  cases p with
  | zero =>
    have eq : q = n := (Nat.zero_add q).symm.trans e
    subst eq
    erw [HorizontalTotal.projection_zero M, HorizontalTotal.projection_zero N]
    apply cech_square (restrictScalars.{u} σ) (inDegree σ f 0) g
      (HorizontalTotal.zeroIso N).hom (HorizontalTotal.zeroIso M).hom
    intro i
    rw [HorizontalTotal.zeroIso_apply, HorizontalTotal.zeroIso_apply]
    exact h i
  | succ p =>
    erw [HorizontalTotal.projection_succ M p q n e, HorizontalTotal.projection_succ N p q n e,
      Functor.map_zero, comp_zero, zero_comp]
    rfl

end Horizontal

section Vertical

open VerticalForms VerticalTotal AffineCris.HorizontalForms

variable {A B : DividedPowerRing.{u}} {S : CrisBase A} {T : CrisBase B}
  [Algebra.FiniteType A S.R] [Algebra.FiniteType B T.R] (σ : A →+* B)
  {P : CrystalPresentation S} {Q : CrystalPresentation T}
  (f : levels P.π P.surjective ⋙ D S ⟶ (levels Q.π Q.surjective ⋙ D T) ⋙
    (restrictScalars.{u} σ).mapHomologicalComplex upN)
  (g : P.factorialTower ⋙ D S ⟶ (Q.factorialTower ⋙ D T) ⋙
    (restrictScalars.{u} σ).mapHomologicalComplex upN)

private theorem projection_isSlot (P : CrystalPresentation S) :
    IsSlot (levels P.π P.surjective ⋙ D S) (P.factorialTower ⋙ D S) (projection P)
      (fun k ↦ (D S).map ((oneSlotIso P).hom.app k)) := by
  intro k
  unfold bicomplex
  exact ⟨projection_zero P k, projection_succ P k⟩

/-- Paper: Complete II.3.5.2.2, pp. 189–190, and GB §6.3, pp. 39–41.
A square at simplex zero through the one-slot identifications gives the
semilinear square on the completed complexes. -/
theorem vertical
    (h : ∀ k, f.app (⦋0⦌, k) ≫ ((restrictScalars.{u} σ).mapHomologicalComplex upN).map ((D T).map ((oneSlotIso Q).hom.app k)) =
      (D S).map ((oneSlotIso P).hom.app k) ≫ g.app k) :
    map σ f ≫ ((restrictScalars.{u} σ).mapHomologicalComplex upN).map (projection Q) =
      projection P ≫ towerMap ((restrictScalars.{u} σ).mapHomologicalComplex upN) g :=
  compare_towers σ f g (projection_isSlot P) (projection_isSlot Q) h

end Vertical

section Chart

open AlgebraicGeometry Masullo.PartII.Chapter2 AmbientForms
attribute [local instance] CrisNerve.finiteType

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]
  (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+)

/-- Paper: Complete II.3.5.2.2, p. 189. The ring projection for the polynomial
presentation is a quasi-isomorphism over the truncated base. -/
theorem polynomial_horizontal_quasiIso :
    QuasiIso (HorizontalTotal.projection
      (HorizontalForms.levels (polynomial M a n).π (polynomial M a n).surjective)) :=
  HorizontalTotal.projection_quasiIso (polynomial M a n).π (polynomial M a n).surjective

/-- Paper: Complete II.3.5.2.2, p. 189. From the same total complex, the
one-slot projection to completed forms is a quasi-isomorphism. -/
theorem polynomial_vertical_quasiIso :
    QuasiIso (VerticalTotal.projection (polynomial M a n)) :=
  VerticalTotal.projection_quasiIso (polynomial M a n)

end Chart

end Masullo.PartII.Chapter3.EtaleMixed.TotalChange
