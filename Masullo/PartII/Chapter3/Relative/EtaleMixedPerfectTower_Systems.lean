module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Limit
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Change

/-!
# Identity and composition for the relative complexes before completion

Complete, Part II, Definition II.3.5.2.1, p. 187, and Theorem II.3.5.2.2, p. 188. The complexes of a
system of levels are functorial in `c = (U, V, a)`.

* `scalarCounit_isIso`, `scalarTriangle_counit_right`, `scalarTriangle_counit_left`: the unit laws for
  restriction of scalars on derived categories.
* `derived_comp`, `derived_id`: the laws for changes of Čech data. The index functors need only be
  compared by a natural transformation.
* `transportComp`, `transportId`: the transport of fibre charts for a composite and for the identity.
* `baseChange_comp`, `baseChange_id`: the laws for the maps of the complexes of a system for `c → c'`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PerfectTower

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.PartII.Chapter2 (Chart)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open scoped CategoryTheory.Prod

universe u v

attribute [local instance] HasDerivedCategory.standard

/-! ### The unit laws for restriction of scalars -/

section Paste

variable {T : Type*} [Category* T]

private theorem isIso_last {a b c : T} {i : a ⟶ b} {j : b ⟶ c} {k : a ⟶ c} (h : i ≫ j = k)
    (hi : IsIso i) (hk : IsIso k) : IsIso j := by
  subst h
  exact IsIso.of_isIso_comp_left i j

private theorem isIso_transport {a b c d : T} {i : a ⟶ b} {j : b ⟶ d} {k : a ⟶ c} {l : c ⟶ d}
    (h : i ≫ j = k ≫ l) (hi : IsIso i) (hk : IsIso k) (hl : IsIso l) : IsIso j :=
  isIso_last h hi (IsIso.comp_isIso' hk hl)

private theorem cancel_two {a b c d : T} {i : a ⟶ b} {j : b ⟶ c} {s r : c ⟶ d} (hi : IsIso i)
    (hj : IsIso j) (h : i ≫ j ≫ s = i ≫ j ≫ r) : s = r :=
  (cancel_epi j).mp ((cancel_epi i).mp h)

end Paste

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Restriction of scalars along the identity is isomorphic to the identity on derived categories. -/
theorem scalarCounit_isIso {ε : R →+* R} (h : ε = RingHom.id R)
    (Z : DerivedCategory.Plus (ModuleCat.{u} R)) : IsIso ((scalarCounit ε h).app Z) := by
  have hQ (K : CochainComplex.Plus (ModuleCat.{u} R)) :
      IsIso ((scalarCounit ε h).app (Plus.Q.obj K)) := by
    have h₁ : IsIso (((restrictCounit ε h).mapCochainComplexPlus.app K).hom) :=
      @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n =>
        (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id
    have h₂ : IsIso (Plus.Q.map ((restrictCounit ε h).mapCochainComplexPlus.app K)) :=
      Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _
        (@quasiIso_of_isIso _ _ _ _ _ _ _ _ h₁ _ _ :
          QuasiIso ((restrictCounit ε h).mapCochainComplexPlus.app K).hom)
    exact isIso_last (derivedCounit_Q _ (restrictCounit ε h) K) (NatIso.inv_app_isIso _ K) h₂
  have : Plus.Q.EssSurj (C := CochainComplex.Plus (ModuleCat.{u} R)) :=
    Localization.essSurj Plus.Q (CochainComplex.Plus.quasiIso _)
  let e := Plus.Q.objObjPreimageIso Z
  exact isIso_transport ((scalarCounit ε h).naturality e.hom) (Functor.map_isIso _ _)
    (hQ _) (e.isIso_hom)

/-- The composite of restriction of scalars along `σ` with the one along the identity of the target. -/
theorem scalarTriangle_counit_right (σ : R →+* S) {ε : S →+* S} (h : ε = RingHom.id S)
    (h' : ε.comp σ = σ) (Z : DerivedCategory.Plus (ModuleCat.{u} S)) :
    (scalarTriangle σ ε σ h').app Z =
      (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map ((scalarCounit ε h).app Z) := by
  let U := ModuleCat.restrictScalars.{u} σ
  let V := ModuleCat.restrictScalars.{u} ε
  refine congrArg (fun a => a.app Z) (ext_onComplexes (s := scalarTriangle σ ε σ h')
    (r := Functor.whiskerRight (scalarCounit ε h) U.mapDerivedCategoryPlus) fun K => ?_)
  refine cancel_two (NatIso.inv_app_isIso (plusFactors U) (V.mapCochainComplexPlus.obj K))
    (@Functor.map_isIso _ _ _ _ _ _ U.mapDerivedCategoryPlus _ (NatIso.inv_app_isIso (plusFactors V) K))
      ((derivedComposite_Q V U U (restrictTriangle σ ε σ h') K).trans (Eq.symm ?_))
  refine (congrArg ((plusFactors U).inv.app (V.mapCochainComplexPlus.obj K) ≫ ·)
    ((U.mapDerivedCategoryPlus.map_comp _ _).symm.trans (congrArg U.mapDerivedCategoryPlus.map
      (derivedCounit_Q V (restrictCounit ε h) K)))).trans ?_
  exact ((plusFactors U).inv.naturality ((restrictCounit ε h).mapCochainComplexPlus.app K)).symm

/-- The composite of restriction of scalars along `σ` with the one along the identity of the source. -/
theorem scalarTriangle_counit_left (σ : R →+* S) {ε : R →+* R} (h : ε = RingHom.id R)
    (h' : σ.comp ε = σ) (Z : DerivedCategory.Plus (ModuleCat.{u} S)) :
    (scalarTriangle ε σ σ h').app Z =
      (scalarCounit ε h).app ((ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.obj Z) := by
  let U := ModuleCat.restrictScalars.{u} σ
  let V := ModuleCat.restrictScalars.{u} ε
  refine congrArg (fun a => a.app Z) (ext_onComplexes (s := scalarTriangle ε σ σ h')
    (r := Functor.whiskerLeft U.mapDerivedCategoryPlus (scalarCounit ε h)) fun K => ?_)
  refine cancel_two (NatIso.inv_app_isIso (plusFactors V) (U.mapCochainComplexPlus.obj K))
    (@Functor.map_isIso _ _ _ _ _ _ V.mapDerivedCategoryPlus _ (NatIso.inv_app_isIso (plusFactors U) K))
      ((derivedComposite_Q U V U (restrictTriangle ε σ σ h') K).trans (Eq.symm ?_))
  refine (congrArg ((plusFactors V).inv.app (U.mapCochainComplexPlus.obj K) ≫ ·)
    ((scalarCounit ε h).naturality ((plusFactors U).inv.app K))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (plusFactors U).inv.app K)
    (derivedCounit_Q V (restrictCounit ε h) (U.mapCochainComplexPlus.obj K)))

section Project

variable {R : Type u} [CommRing R] {K : Type v} [Category.{u} K]
variable (D : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} R)

private theorem natural_paste {E : Type*} [Category* E] {a b c x y z p q : E} {m : a ⟶ x}
    {e : a ⟶ b} {e' : x ⟶ y} {n : b ⟶ y} {s : b ⟶ p} {s' : y ⟶ q} {l : p ⟶ q} {π : p ⟶ c}
    {π' : q ⟶ z} {k : c ⟶ z} (h₁ : m ≫ e' = e ≫ n) (h₂ : n ≫ s' = s ≫ l) (h₃ : l ≫ π' = π ≫ k) :
    m ≫ e' ≫ s' ≫ π' = (e ≫ s ≫ π) ≫ k := by
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc n, h₂, Category.assoc, h₃]
  simp only [Category.assoc]

/-- The coordinates of the Čech diagram are natural in the chart. -/
theorem projectDegree_naturality {k k' : K} (t : k ⟶ k') (b : ℕ) (r : ℕ+ᵒᵈ) :
    ((cechDiagram D).obj.X (b : ℤ)).map t ≫ projectDegree D k' b r =
      projectDegree D k b r ≫ (levelModules D).map
        (((t ×ₘ 𝟙 (SimplexCategory.mk b)) ×ₘ 𝟙 r) :
          ((k, SimplexCategory.mk b), r) ⟶ ((k', SimplexCategory.mk b), r)) := by
  refine natural_paste (((normalizedCochains (completedLevels D)).extendXIso
    ComplexShape.embeddingUpNat (i := b) (i' := (b : ℤ)) rfl).hom.naturality t)
    (l := ((completedLevels D).map t).app (.mk b)) (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)) ?_
  exact (curry_projection (levelModules D)
    ((t, 𝟙 _) : (k, SimplexCategory.mk b) ⟶ (k', SimplexCategory.mk b)) (𝟙 r)).symm

end Project

section Change

variable {A : Type u} [CommRing A]
variable {K K' K'' : Type v} [Category.{u} K] [Category.{u} K'] [Category.{u} K'']
variable {B B' B'' : CommAlgCat.{u} A}
variable {F : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {F' : (K' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {F'' : (K'' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {c : BaseCone B F} {c' : BaseCone B' F'} {c'' : BaseCone B'' F''}

section Comp

variable (s : CechChange c c') (s' : CechChange c' c'') (s'' : CechChange c c'')
variable (α : s'.index ⋙ s.index ⟶ s''.index)

/-- The ring homomorphisms of two changes compose. -/
theorem ringHom_comp (hσ : s.scalars ≫ s'.scalars = s''.scalars) :
    s'.ringHom.comp s.ringHom = s''.ringHom :=
  congrArg (fun t : B ⟶ B'' => t.hom.toRingHom) hσ

private theorem cochains_comp (hσ : s.scalars ≫ s'.scalars = s''.scalars)
    (hm : ∀ i : (K'' × SimplexCategory) × ℕ+ᵒᵈ,
      s.map.app ((s'.index.obj i.1.1, i.1.2), i.2) ≫ s'.map.app i =
        F.map ((α.app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2) ≫ s''.map.app i) :
    (pullDiagram s'.index B).mapCochainComplexPlus.map s.cochains ≫
        (restrictDiagram s.ringHom K'').mapCochainComplexPlus.map s'.cochains ≫
          (diagramTriangle s.ringHom s'.ringHom s''.ringHom K''
            (ringHom_comp s s' s'' hσ)).mapCochainComplexPlus.app (cechDiagram (algebraOver c'')) =
      (pullTriangle s.index s'.index s''.index B α).mapCochainComplexPlus.app
        (cechDiagram (algebraOver c)) ≫ s''.cochains := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
  rcases lt_or_ge n 0 with hn | hn
  · exact ((pullDiagram s'.index B).map_isZero ((pullDiagram s.index B).map_isZero
      (CechChange.cechDiagram_isZero c n hn))).eq_of_src _ _
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  refine CechChange.projectDegree_ext c'' k b fun r => ?_
  have h₁ := ConcreteCategory.congr_hom (s'.cochains_project k b r)
    ((s.cochains.hom.f (b : ℤ)).app (s'.index.obj k) x)
  have h₂ := ConcreteCategory.congr_hom (s.cochains_project (s'.index.obj k) b r) x
  have h₃ := ConcreteCategory.congr_hom (hm ((k, .mk b), r))
    (projectDegree (algebraOver c) (s.index.obj (s'.index.obj k)) b r x)
  have h₄ := ConcreteCategory.congr_hom (s''.cochains_project k b r)
    (((cechDiagram (algebraOver c)).obj.X (b : ℤ)).map (α.app k) x)
  have h₅ := ConcreteCategory.congr_hom (projectDegree_naturality (algebraOver c) (α.app k) b r) x
  exact (h₁.trans (congrArg (s'.map.app ((k, .mk b), r)).hom h₂)).trans
    (h₃.trans (h₄.trans (congrArg (s''.map.app ((k, .mk b), r)).hom h₅)).symm)

variable [EssentiallySmall.{u} K] [EssentiallySmall.{u} K'] [EssentiallySmall.{u} K'']

/-- Composition of changes of Čech data, on derived limits. The index functors are compared by the
natural transformation `α`. -/
theorem derived_comp (hσ : s.scalars ≫ s'.scalars = s''.scalars)
    (hm : ∀ i : (K'' × SimplexCategory) × ℕ+ᵒᵈ,
      s.map.app ((s'.index.obj i.1.1, i.1.2), i.2) ≫ s'.map.app i =
        F.map ((α.app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2) ≫ s''.map.app i) :
    s.derived ≫ (ModuleCat.restrictScalars.{u} s.ringHom).mapDerivedCategoryPlus.map s'.derived ≫
        (scalarTriangle s.ringHom s'.ringHom s''.ringHom (ringHom_comp s s' s'' hσ)).app
          ((Foundations.ChartSite.derivedLimit B'' K'').obj
            (DerivedCategory.Plus.Q.obj (cechDiagram (algebraOver c'')))) = s''.derived :=
  derivedChange_comp (ringHom_comp s s' s'' hσ) α s.cochains s'.cochains s''.cochains
    (cochains_comp s s' s'' α hσ hm)

end Comp

section Id

variable (s : CechChange c c) (ι : s.index ⟶ 𝟭 K)

/-- The ring homomorphism of a change with the identity on the base ring. -/
theorem ringHom_id (hσ : s.scalars = 𝟙 B) : s.ringHom = RingHom.id B :=
  congrArg (fun t : B ⟶ B => t.hom.toRingHom) hσ

private theorem cochains_id (hσ : s.scalars = 𝟙 B)
    (hm : ∀ i : (K × SimplexCategory) × ℕ+ᵒᵈ,
      s.map.app i = F.map ((ι.app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2)) :
    s.cochains ≫ (diagramCounit K s.ringHom (ringHom_id s hσ)).mapCochainComplexPlus.app
        (cechDiagram (algebraOver c)) =
      (pullCounit B ι).mapCochainComplexPlus.app (cechDiagram (algebraOver c)) := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
  rcases lt_or_ge n 0 with hn | hn
  · exact ((pullDiagram s.index B).map_isZero (CechChange.cechDiagram_isZero c n hn)).eq_of_src _ _
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  refine CechChange.projectDegree_ext c k b fun r => ?_
  have h₁ := ConcreteCategory.congr_hom (s.cochains_project k b r) x
  have h₂ := ConcreteCategory.congr_hom (hm ((k, .mk b), r))
    (projectDegree (algebraOver c) (s.index.obj k) b r x)
  have h₃ := ConcreteCategory.congr_hom (projectDegree_naturality (algebraOver c) (ι.app k) b r) x
  exact h₁.trans (h₂.trans h₃.symm)

variable [EssentiallySmall.{u} K]

/-- A change of Čech data which is the identity up to `ι` gives the identity of the derived limit. -/
theorem derived_id (hσ : s.scalars = 𝟙 B)
    (hm : ∀ i : (K × SimplexCategory) × ℕ+ᵒᵈ,
      s.map.app i = F.map ((ι.app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2)) :
    s.derived ≫ (scalarCounit s.ringHom (ringHom_id s hσ)).app
        ((Foundations.ChartSite.derivedLimit B K).obj
          (DerivedCategory.Plus.Q.obj (cechDiagram (algebraOver c)))) = 𝟙 _ :=
  derivedChange_id ι (ringHom_id s hσ) s.cochains (cochains_id s ι hσ hm)

end Id

end Change

section Transport

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) {C D E : Chart g}

/-- The maps of affine schemes in `transportComp` lie over `X_U`. -/
theorem transportComp_w (t : C ⟶ D) (t' : D ⟶ E) {R : CommRingCat.{u}}
    (w : Spec R ⟶ pullback f E.U.hom) :
    Spec.map (𝟙 R) ≫ (w ≫ fibreSourceMap f t') ≫ fibreSourceMap f t =
      w ≫ fibreSourceMap f (t ≫ t') := by
  rw [Spec.map_id, Category.id_comp, Category.assoc, fibreSourceMap_comp]

/-- The maps of affine schemes in `transportId` lie over `X_U`. -/
theorem transportId_w {R : CommRingCat.{u}} (w : Spec R ⟶ pullback f C.U.hom) :
    Spec.map (𝟙 R) ≫ w ≫ fibreSourceMap f (𝟙 C) = w := by
  rw [Spec.map_id, Category.id_comp, fibreSourceMap_id, Category.comp_id]

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The transport of fibre charts along `t` and `t'` is
the transport along the composite. On the rings of the fibre charts the comparison is the identity. -/
@[expose] def transportComp (t : C ⟶ D) (t' : D ⟶ E) :
    transport f t' ⋙ transport f t ⟶ transport f (t ≫ t') where
  app W :=
    { base := MorphismProperty.CostructuredArrow.homMk (𝟙 W.U.left.unop).op trivial
        (transportComp_w f t t' W.U.hom)
      labels := fun _ h => h }
  naturality _ _ h := Chart.Hom.ext (MorphismProperty.CostructuredArrow.Hom.ext
    ((Category.id_comp h.base.left).trans (Category.comp_id h.base.left).symm))

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The transport of fibre charts along the identity is
the identity. -/
@[expose] def transportId (C : Chart g) : transport f (𝟙 C) ⟶ 𝟭 _ where
  app W :=
    { base := MorphismProperty.CostructuredArrow.homMk (𝟙 W.U.left.unop).op trivial
        (transportId_w f W.U.hom)
      labels := fun _ h => h }
  naturality _ _ h := Chart.Hom.ext (MorphismProperty.CostructuredArrow.Hom.ext
    ((Category.id_comp h.base.left).trans (Category.comp_id h.base.left).symm))

/-- The comparison `transportComp` on the mixed charts. -/
theorem transportComp_lift (t : C ⟶ D) (t' : D ⟶ E) (W : Chart (fibreStructure f E)) :
    (transportLift f t).app ((transport f t').obj W) ≫ (transportLift f t').app W =
      (fibreInclusion f C).map ((transportComp f t t').app W) ≫
        (transportLift f (t ≫ t')).app W :=
  MixedChart.hom_ext (Category.id_comp (t ≫ t')).symm rfl

/-- The comparison `transportId` on the mixed charts. -/
theorem transportId_lift (C : Chart g) (W : Chart (fibreStructure f C)) :
    (transportLift f (𝟙 C)).app W = (fibreInclusion f C).map ((transportId f C).app W) :=
  MixedChart.hom_ext rfl rfl

end Transport

section Systems

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}
variable {C D E : Chart g} {a a' a'' : SimplexCategory}

section BaseChange

variable (S : LevelSystem g f)

/-- The maps of the rings of the base charts compose. -/
theorem ringMap_comp (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    S.ringMap t θ ≫ S.ringMap t' θ' = S.ringMap (t ≫ t') (θ ≫ θ') :=
  (S.baseLimit.map_comp (t ×ₘ θ) (t' ×ₘ θ')).symm

/-- The map of the ring of a base chart for the identity. -/
theorem ringMap_id (C : Chart g) (a : SimplexCategory) : S.ringMap (𝟙 C) (𝟙 a) = 𝟙 (S.ring C a) :=
  S.baseLimit.map_id (C, a)

/-- The ring homomorphisms of the base charts compose. -/
theorem ringMap_ringHom_comp (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    (S.ringMap t' θ').hom.toRingHom.comp (S.ringMap t θ).hom.toRingHom =
      (S.ringMap (t ≫ t') (θ ≫ θ')).hom.toRingHom :=
  congrArg (fun z : S.ring C a ⟶ S.ring E a'' => z.hom.toRingHom) (ringMap_comp S t t' θ θ')

/-- The ring homomorphism of a base chart for the identity. -/
theorem ringMap_ringHom_id (C : Chart g) (a : SimplexCategory) :
    (S.ringMap (𝟙 C) (𝟙 a)).hom.toRingHom = RingHom.id (S.ring C a) :=
  congrArg (fun z : S.ring C a ⟶ S.ring C a => z.hom.toRingHom) (ringMap_id S C a)

private theorem baseChangeData_comp (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'')
    (i : (Chart (fibreStructure f E) × SimplexCategory) × ℕ+ᵒᵈ) :
    (S.baseChangeData t θ).map.app (((transport f t').obj i.1.1, i.1.2), i.2) ≫
        (S.baseChangeData t' θ').map.app i =
      (S.levels C a).map (((transportComp f t t').app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2) ≫
        (S.baseChangeData (t ≫ t') (θ ≫ θ')).map.app i := by
  refine (S.total.map_comp _ _).symm.trans (Eq.trans (congrArg S.total.map ?_)
    (S.total.map_comp _ _))
  exact Prod.ext (Prod.ext (Prod.ext (transportComp_lift f t t' i.1.1)
    (Category.id_comp (θ ≫ θ')).symm) rfl) rfl

private theorem baseChangeData_id (C : Chart g) (a : SimplexCategory)
    (i : (Chart (fibreStructure f C) × SimplexCategory) × ℕ+ᵒᵈ) :
    (S.baseChangeData (𝟙 C) (𝟙 a)).map.app i =
      (S.levels C a).map (((transportId f C).app i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2) :=
  congrArg S.total.map (Prod.ext (Prod.ext (Prod.ext (transportId_lift f C i.1.1) rfl) rfl) rfl)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The maps of the complexes of a system for `c → c'` and
`c' → c''` compose to the map for `c → c''`. -/
theorem baseChange_comp (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    S.baseChange t θ ≫
        (ModuleCat.restrictScalars.{u} (S.ringMap t θ).hom.toRingHom).mapDerivedCategoryPlus.map
          (S.baseChange t' θ') ≫
        (scalarTriangle _ _ _ (ringMap_ringHom_comp S t t' θ θ')).app (S.complex E a'') =
      S.baseChange (t ≫ t') (θ ≫ θ') :=
  derived_comp (S.baseChangeData t θ) (S.baseChangeData t' θ') (S.baseChangeData (t ≫ t') (θ ≫ θ'))
    (transportComp f t t') (ringMap_comp S t t' θ θ') (baseChangeData_comp S t t' θ θ')

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The map of the complexes of a system for the identity
of `c` is the identity. -/
theorem baseChange_id (C : Chart g) (a : SimplexCategory) :
    S.baseChange (𝟙 C) (𝟙 a) ≫
      (scalarCounit _ (ringMap_ringHom_id S C a)).app (S.complex C a) = 𝟙 (S.complex C a) :=
  derived_id (S.baseChangeData (𝟙 C) (𝟙 a)) (transportId f C) (ringMap_id S C a)
    (baseChangeData_id S C a)

end BaseChange

end Systems

end Masullo.PartII.Chapter3.EtaleMixed.PerfectTower
