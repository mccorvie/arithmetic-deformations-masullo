module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Masullo.Foundations.ChartSite.Topology

/-!
# The structure sheaf of the site of étale charts

Étale descent of the rings `Γ(W, O_W)` and of the action of `A`, and essential smallness of the site
when the index category is essentially small. Generic form of Complete, Part II,
Definition II.2.1.1.1, p. 158.
-/

public section
noncomputable section

namespace Masullo.Foundations.ChartSite

open AlgebraicGeometry CategoryTheory Opposite

universe u v

variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I]
variable (D : I ⥤ CommAlgCat.{u} A)

section RingSheaf

/-- Rings may be glued elementwise (no size restriction). -/
private theorem csite_ringSheaf_of_elements {C : Type*} [Category* C]
    (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ RingCat.{u})
    (h : Presieve.IsSheaf J (P ⋙ forget RingCat)) : Presheaf.IsSheaf J P := by
  intro E X S hS s hs
  have H := h S hS
  let x (e : E) : Presieve.FamilyOfElements (P ⋙ forget RingCat) S.arrows :=
    fun _ f hf => RingCat.Hom.hom (s f hf) e
  have hx (e : E) : (x e).Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).2
    intro U V f g hf
    exact ConcreteCategory.congr_hom (hs.to_sieveCompatible f g hf) e
  let a (e : E) : P.obj (op X) := H.amalgamate (x e) (hx e)
  have ha {U : C} (f : U ⟶ X) (hf : S f) (e : E) :
      (P.map f.op).hom (a e) = (s f hf : E ⟶ P.obj _).hom e :=
    H.valid_glue (hx e) f hf
  have hext {y z : P.obj (op X)} (h : ∀ ⦃U : C⦄ (f : U ⟶ X), S f →
      (P.map f.op).hom y = (P.map f.op).hom z) : y = z := H.isSeparatedFor.ext h
  let l : E →+* P.obj (op X) :=
    { toFun := a
      map_one' := hext fun U f hf => by simp only [ha f hf, map_one]
      map_zero' := hext fun U f hf => by simp only [ha f hf, map_zero]
      map_mul' := fun y z => hext fun U f hf => by simp only [map_mul, ha f hf]
      map_add' := fun y z => hext fun U f hf => by simp only [map_add, ha f hf] }
  refine ⟨RingCat.ofHom l, fun U f hf => RingCat.hom_ext (RingHom.ext (ha f hf)), fun t ht => ?_⟩
  refine RingCat.hom_ext (RingHom.ext fun e => hext fun U f hf => ?_)
  exact (ConcreteCategory.congr_hom (ht f hf) e).trans (ha f hf e).symm

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}

/-- A compatible action of the constant ring `A` on a presheaf of rings. -/
structure ScalarAction (A : Type u) [CommRing A] (O : Cᵒᵖ ⥤ RingCat.{u}) where
  hom (Y : Cᵒᵖ) : A →+* O.obj Y
  map {Y Y' : Cᵒᵖ} (g : Y ⟶ Y') : (O.map g).hom.comp (hom Y) = hom Y'

/-- The presheaf of `A`-modules underlying a presheaf of `O`-modules. -/
@[expose] def ScalarAction.presheaf {O : Cᵒᵖ ⥤ RingCat.{u}} (φ : ScalarAction A O) :
    PresheafOfModules.{u} O ⥤ Cᵒᵖ ⥤ ModuleCat.{u} A where
  obj M :=
    { obj := fun Y => (ModuleCat.restrictScalars (φ.hom Y)).obj (M.obj Y)
      map := fun {Y Y'} g => ModuleCat.ofHom
        (X := (ModuleCat.restrictScalars (φ.hom Y)).obj (M.obj Y))
        (Y := (ModuleCat.restrictScalars (φ.hom Y')).obj (M.obj Y'))
        { toFun := fun x => M.map g x
          map_add' := fun x y => map_add (M.map g).hom x y
          map_smul' := fun a x => (M.map_smul g (φ.hom Y a) x).trans
            (congrArg (fun t => t • (M.map g x : M.obj Y')) (RingHom.congr_fun (φ.map g) a)) }
      map_id := fun Y => ModuleCat.hom_ext (LinearMap.ext fun x =>
        ConcreteCategory.congr_hom (M.presheaf.map_id Y) x)
      map_comp := fun g h => ModuleCat.hom_ext (LinearMap.ext fun x =>
        ConcreteCategory.congr_hom (M.presheaf.map_comp g h) x) }
  map t :=
    { app := fun Y => (ModuleCat.restrictScalars (φ.hom Y)).map (t.app Y)
      naturality := fun Y Y' g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        PresheafOfModules.naturality_apply t g x) }

/-- The sheaf of `A`-modules underlying a sheaf of `O`-modules. -/
@[expose] def ScalarAction.sheaf {O : Sheaf J RingCat.{u}} (φ : ScalarAction A O.obj) :
    SheafOfModules.{u} O ⥤ Sheaf J (ModuleCat.{u} A) where
  obj M := ⟨φ.presheaf.obj M.val, Presheaf.isSheaf_of_isSheaf_comp _ _
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) M.isSheaf⟩
  map t := ObjectProperty.homMk (φ.presheaf.map t.val)

/-- Passing to the underlying sheaf of `A`-modules is additive. -/
instance instAdditiveScalarSheaf {O : Sheaf J RingCat.{u}} (φ : ScalarAction A O.obj) :
    φ.sheaf.Additive where

end RingSheaf

namespace EtaleChart

/-- Paper: Complete Definition II.2.1.1.1, p. 158. "By étale descent on each `T_i`, `O_fac` is a
sheaf." Here `O_fac` is the presheaf `(i, W) ↦ Γ(W, O_W)` of a generic diagram `D`. -/
theorem sections_isSheaf :
    Presheaf.IsSheaf (topology D) (sections D ⋙ forget₂ CommRingCat RingCat) :=
  csite_ringSheaf_of_elements _ _ (isSheaf_of_atIndex (P := sections D ⋙ forget CommRingCat)
    fun _ => affineEtaleRings_isSheaf _)

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The structure sheaf `O_fac` as a sheaf of
rings. -/
@[expose] def ringSheaf : Sheaf (topology D) RingCat.{u} :=
  ⟨sections D ⋙ forget₂ CommRingCat RingCat, sections_isSheaf D⟩

private theorem csite_preimage_comp_eq {R R' B B' : CommRingCat.{u}} {h : Spec B ⟶ Spec R}
    {h' : Spec B' ⟶ Spec R'} {r : B ⟶ B'} {s : R ⟶ R'} (w : Spec.map r ≫ h = h' ≫ Spec.map s) :
    Spec.preimage h ≫ r = s ≫ Spec.preimage h' := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage, w]

/-- The structure map `A → D i → Γ(W, O_W)`. -/
@[expose] def scalars (Y : EtaleChart D) : A →+* Y.W.left.unop :=
  (Spec.preimage Y.W.hom).hom.comp (algebraMap A (D.obj Y.index))

variable {D} in
/-- The structure maps from `A` are compatible with restriction. -/
theorem scalars_comp {Y' Y : EtaleChart D} (g : Y' ⟶ Y) :
    g.pullback.hom.comp (scalars D Y) = scalars D Y' := by
  have h : Spec.preimage Y.W.hom ≫ g.pullback =
      CommRingCat.ofHom (D.map g.indices).hom.toRingHom ≫
        Spec.preimage Y'.W.hom := csite_preimage_comp_eq g.w
  refine RingHom.ext fun a => ?_
  refine (ConcreteCategory.congr_hom h (algebraMap A _ a)).trans ?_
  exact congrArg (Spec.preimage Y'.W.hom).hom ((D.map g.indices).hom.commutes a)

/-- The ring `A` acts on the structure sheaf. -/
@[expose] def scalarAction : ScalarAction A (ringSheaf D).obj where
  hom Y := scalars D Y.unop
  map g := scalars_comp g.unop

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The structure sheaf `O_fac` as a sheaf of
`A`-modules. -/
@[expose] def structureSheaf : Sheaf (topology D) (ModuleCat.{u} A) :=
  (scalarAction D).sheaf.obj (SheafOfModules.unit _)

end EtaleChart

/-! ### Essential smallness -/

private theorem csite_essentiallySmall_of_representatives {C : Type*} [Category.{u} C]
    (S : Type u) (s : S → C) (h : ∀ c, ∃ x, Nonempty (c ≅ s x)) : EssentiallySmall.{u} C := by
  rw [essentiallySmall_iff]
  refine ⟨small_of_surjective (f := fun x => toSkeleton (s x)) fun y => ?_, inferInstance⟩
  obtain ⟨x, ⟨e⟩⟩ := h ((fromSkeleton C).obj y)
  exact ⟨x, toSkeleton_eq_iff.mpr ⟨e.symm⟩⟩

namespace EtaleChart

variable {D}

private theorem csite_specMap_id_comp {R : CommRingCat.{u}} {T : Scheme.{u}} (g : Spec R ⟶ T) :
    Spec.map (𝟙 R) ≫ g = g := by rw [Spec.map_id, Category.id_comp]

private theorem csite_transport_cancel {i i' : I} (e : i ≅ i') {T : Scheme.{u}}
    (g : T ⟶ chartScheme D i) :
    (g ≫ chartSchemeMap D e.inv) ≫ chartSchemeMap D e.hom = g := by
  rw [Category.assoc, ← chartSchemeMap_comp, e.hom_inv_id, chartSchemeMap_id, Category.comp_id]

private def csite_transportHom {i i' : I} (e : i ≅ i') {R : CommRingCat.{u}}
    (g : Spec R ⟶ chartScheme D i) [Etale g] [Etale (g ≫ chartSchemeMap D e.inv)] :
    Hom (⟨i, .mk g⟩ : EtaleChart D) ⟨i', .mk (g ≫ chartSchemeMap D e.inv)⟩ :=
  ⟨e.inv, 𝟙 R, csite_specMap_id_comp (g ≫ chartSchemeMap D e.inv)⟩

private def csite_transportInv {i i' : I} (e : i ≅ i') {R : CommRingCat.{u}}
    (g : Spec R ⟶ chartScheme D i) [Etale g] [Etale (g ≫ chartSchemeMap D e.inv)] :
    Hom (⟨i', .mk (g ≫ chartSchemeMap D e.inv)⟩ : EtaleChart D) ⟨i, .mk g⟩ :=
  ⟨e.hom, 𝟙 R, (csite_specMap_id_comp g).trans (csite_transport_cancel e g).symm⟩

private def csite_transportIso {i i' : I} (e : i ≅ i') {R : CommRingCat.{u}}
    (g : Spec R ⟶ chartScheme D i) [Etale g] [Etale (g ≫ chartSchemeMap D e.inv)] :
    (⟨i, .mk g⟩ : EtaleChart D) ≅ ⟨i', .mk (g ≫ chartSchemeMap D e.inv)⟩ where
  hom := csite_transportHom e g
  inv := csite_transportInv e g
  hom_inv_id := Hom.ext e.hom_inv_id (Category.id_comp (𝟙 R))
  inv_hom_id := Hom.ext e.inv_hom_id (Category.id_comp (𝟙 R))

end EtaleChart

variable {D} in
/-- The site is essentially small if the index category is. -/
instance instEssentiallySmallEtaleChart [EssentiallySmall.{u} I] :
    EssentiallySmall.{u} (EtaleChart D) := by
  let e := equivSmallModel.{u} I
  refine csite_essentiallySmall_of_representatives
    (Σ i : SmallModel.{u} I, SmallModel.{u} (chartScheme D (e.inverse.obj i)).AffineEtale)
    (fun x => ⟨_, (equivSmallModel.{u} _).inverse.obj x.2⟩) fun Y => ?_
  let t := e.unitIso.app Y.index
  have : Etale Y.W.hom := Y.W.prop
  have : Etale (Y.W.hom ≫ chartSchemeMap D t.inv) := inferInstance
  let W := Scheme.AffineEtale.mk (Y.W.hom ≫ chartSchemeMap D t.inv)
  exact ⟨⟨_, (equivSmallModel.{u} _).functor.obj W⟩, ⟨EtaleChart.csite_transportIso t Y.W.hom ≪≫
    (EtaleChart.atIndex D _).mapIso ((equivSmallModel.{u} _).unitIso.app W)⟩⟩

end Masullo.Foundations.ChartSite
