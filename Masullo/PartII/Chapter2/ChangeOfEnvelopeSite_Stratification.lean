module

public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Crystals
public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Systems

/-!
# Stratifications and connections under an isomorphism of diagrams of rings

Complete, Part II, Corollary II.1.4.1.3, p. 147: "In either case the identifications are compatible
with substitutions and give the same site, crystals and comparison maps", for the equivalences of
Proposition II.2.2.1.1, p. 160, and Theorem II.2.2.2.2, p. 162.

For a diagram `D` of `A`-algebras on the indices `((U, V), [a], r)`, a crystal on the site of `D`
has values `M_{U,V,a,r}` on the whole charts `Spec D_{U,V,a,r}`, hence a stratified system
(`stratificationOf D`) and a system with connection (`connectionOf D`). For the diagram
`B^a_{U,V,r}` of Chapter 2 these are `facStratification` and `facConnection`. An isomorphism
`e : D ≅ D'` carries one construction to the other, with the isomorphisms `ε` and the operators `∇`.
In particular the two theorems hold for every diagram isomorphic to that of Chapter 2.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory ModuleCat
open Masullo.Foundations Masullo.PartII.Chapter2 DegreeZeroSystem

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (D : Index f ⥤ CommAlgCat.{u} A)

/-! ### The rings and the whole charts -/

section Rings

/-- The maps of whole charts preserve identities. -/
theorem wholeMapOf_id (i : Index f) : ChartSite.EtaleChart.wholeMap D (𝟙 i) = 𝟙 _ :=
  ChartSite.EtaleChart.Hom.ext rfl
    (congrArg (fun t => CommRingCat.ofHom (CommAlgCat.Hom.hom t).toRingHom) (D.map_id i))

/-- The maps of whole charts compose. -/
theorem wholeMapOf_comp {i j l : Index f} (g : i ⟶ j) (h : j ⟶ l) :
    ChartSite.EtaleChart.wholeMap D (g ≫ h) =
      ChartSite.EtaleChart.wholeMap D h ≫ ChartSite.EtaleChart.wholeMap D g :=
  ChartSite.EtaleChart.Hom.ext rfl
    (congrArg (fun t => CommRingCat.ofHom (CommAlgCat.Hom.hom t).toRingHom) (D.map_comp g h))

/-- The whole charts `i ↦ (i, Spec D_i)` of the site of `D`, as a functor. -/
@[expose] def wholeDiagramOf : (Index f)ᵒᵖ ⥤ ChartSite.EtaleChart D where
  obj i := ChartSite.EtaleChart.whole D i.unop
  map g := ChartSite.EtaleChart.wholeMap D g.unop
  map_id i := wholeMapOf_id D i.unop
  map_comp g h := wholeMapOf_comp D h.unop g.unop

/-- The whole charts indexed by `((U, V, r), [a])`. -/
@[expose] def levelSiteOf : ((Chart f × ℕ+ᵒᵈ) × SimplexCategory)ᵒᵖ ⥤ ChartSite.EtaleChart D :=
  (levelReindex f).op ⋙ wholeDiagramOf D

/-- Paper: Complete §II.2.2.1, p. 160, for a general diagram `D`. The diagram of rings
`((U, V, r), [a]) ↦ D_{U,V,a,r}`. -/
@[expose] def levelRingsOf : (((Chart f × ℕ+ᵒᵈ) × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u} :=
  (levelSiteOf D).op ⋙ ChartSite.EtaleChart.sections D

/-- For the diagram of Chapter 2 these are the rings `levelRings`. -/
theorem levelRingsOf_levelFunctor (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice) :
    levelRingsOf (levelFunctor f N k) = levelRings f N k := by rfl

variable {D} {D' : Index f ⥤ CommAlgCat.{u} A}

/-- The isomorphism of the diagrams of rings `((U, V, r), [a]) ↦ D_{U,V,a,r}` given by `e`. -/
@[expose] def levelRingsIso (e : D ≅ D') : levelRingsOf D ≅ levelRingsOf D' where
  hom := {
    app := fun c => CommRingCat.ofHom
      (e.hom.app ((levelReindex f).obj c.unop.unop)).hom.toRingHom
    naturality := fun _ _ g => congrArg
      (fun t => CommRingCat.ofHom (CommAlgCat.Hom.hom t).toRingHom)
        (e.hom.naturality ((levelReindex f).map g.unop.unop)) }
  inv := {
    app := fun c => CommRingCat.ofHom
      (e.inv.app ((levelReindex f).obj c.unop.unop)).hom.toRingHom
    naturality := fun _ _ g => congrArg
      (fun t => CommRingCat.ofHom (CommAlgCat.Hom.hom t).toRingHom)
        (e.inv.naturality ((levelReindex f).map g.unop.unop)) }
  hom_inv_id := NatTrans.ext (funext fun c => congrArg
    (fun t => CommRingCat.ofHom (CommAlgCat.Hom.hom t).toRingHom)
      (e.hom_inv_id_app ((levelReindex f).obj c.unop.unop)))
  inv_hom_id := NatTrans.ext (funext fun c => congrArg
    (fun t => CommRingCat.ofHom (CommAlgCat.Hom.hom t).toRingHom)
      (e.inv_hom_id_app ((levelReindex f).obj c.unop.unop)))

end Rings

/-! ### The stratification and the connection of a crystal -/

section Functors

/-- Paper: Complete Proposition II.2.2.1.1, p. 160, for a general diagram `D`. Restriction of
modules on the site of `D` to the whole charts. -/
@[expose] def restrictOf : ChartModules D ⥤ PresheafOfModulesOfCommRing.{u} (levelRingsOf D) :=
  PresheafOfModules.pushforward₀OfCommRingCat (levelSiteOf D) (ChartSite.EtaleChart.sections D)

/-- Restriction to the whole charts is a tensor functor. -/
instance instMonoidalRestrictOf : (restrictOf D).Monoidal :=
  inferInstanceAs (PresheafOfModules.pushforward₀OfCommRingCat (levelSiteOf D)
    (ChartSite.EtaleChart.sections D)).Monoidal

/-- A crystal restricts to a finite cartesian module on the diagram of rings. -/
theorem restrictOf_finiteCartesian {M : ChartModules D} (hM : IsCrystal D M) :
    Cosimplicial.IsCartesian (levelRingsOf D) ((restrictOf D).obj M) :=
  ⟨fun _ => hM.2.1 _, fun g =>
    (ADIV.chartPullback_pushforward₀ (ChartSite.EtaleChart.sections D) (levelSiteOf D) M g).symm ▸
      hM.2.2 ((levelSiteOf D).op.map g)⟩

/-- Paper: Complete Proposition II.2.2.1.1, p. 160, for a general diagram `D`. Crystals as cartesian
modules over the diagram of rings. -/
@[expose] def toCartesianOf : (IsCrystal D).FullSubcategory ⥤
    (Cosimplicial.IsCartesian (levelRingsOf D)).FullSubcategory :=
  (Cosimplicial.IsCartesian (levelRingsOf D)).lift ((IsCrystal D).ι ⋙ restrictOf D) fun M =>
    restrictOf_finiteCartesian D M.property

/-- The restriction of crystals to cartesian modules is a tensor functor. -/
instance instMonoidalToCartesianOf : (toCartesianOf D).Monoidal :=
  liftMonoidal (Cosimplicial.IsCartesian (levelRingsOf D)) ((IsCrystal D).ι ⋙ restrictOf D)
    fun M => restrictOf_finiteCartesian D M.property

/-- Paper: Complete Proposition II.2.2.1.1, p. 160, for a general diagram `D`. The system of modules
with the isomorphism `ε : p₁^*N → p₀^*N` of a crystal. -/
@[expose] def stratificationOf : (IsCrystal D).FullSubcategory ⥤
    (IsStratified (levelRingsOf D)).FullSubcategory :=
  toCartesianOf D ⋙ stratification (levelRingsOf D)

/-- The functor to stratified systems is a tensor functor. -/
instance instMonoidalStratificationOf : (stratificationOf D).Monoidal :=
  inferInstanceAs ((toCartesianOf D ⋙ stratification (levelRingsOf D)).Monoidal)

/-- Paper: Complete Theorem II.2.2.2.2, p. 162, for a general diagram `D`. The system of modules
with the connection `∇v = ε(1 ⊗_{p₁} v) - 1 ⊗_{p₀} v` of a crystal. -/
@[expose] def connectionOf : (IsCrystal D).FullSubcategory ⥤
    (IsConnectionSystem (levelRingsOf D)).FullSubcategory :=
  stratificationOf D ⋙ stratifiedToConnection (levelRingsOf D)

/-- The functor to systems with connection is a tensor functor. -/
instance instMonoidalConnectionOf : (connectionOf D).Monoidal :=
  inferInstanceAs ((stratificationOf D ⋙ stratifiedToConnection (levelRingsOf D)).Monoidal)

/-- For the diagram of Chapter 2 the functor is `facStratification`. -/
theorem stratificationOf_levelFunctor (N : ADIV.AllOrders.Normalized G)
    (k : ADIV.AllOrders.Choice) :
    stratificationOf (levelFunctor f N k) = facStratification f N k := by rfl

/-- For the diagram of Chapter 2 the functor is `facConnection`. -/
theorem connectionOf_levelFunctor (N : ADIV.AllOrders.Normalized G)
    (k : ADIV.AllOrders.Choice) : connectionOf (levelFunctor f N k) = facConnection f N k := by rfl

end Functors

/-! ### The comparison -/

section Comparison

variable {D} {D' : Index f ⥤ CommAlgCat.{u} A}

/-- The map `M(Spec D_i) → M(Spec D'_i)` of the values of a module on the whole charts: restriction
along `Spec D'_i ≅ Spec D_i`. -/
@[expose] def restrictIsoApp (e : D ≅ D') (M : ChartModules D)
    (c : (((Chart f × ℕ+ᵒᵈ) × SimplexCategory)ᵒᵖ)ᵒᵖ) :
    ((restrictOf D).obj M).obj c ⟶ ((scalarsChange (levelRingsIso e)).obj
      ((restrictOf D').obj ((modulesMap e).obj M))).obj c :=
  M.map (wholeIso e ((levelReindex f).obj c.unop.unop)).hom.op

/-- The maps of values on the whole charts are isomorphisms. -/
theorem restrictIsoApp_isIso (e : D ≅ D') (M : ChartModules D)
    (c : (((Chart f × ℕ+ᵒᵈ) × SimplexCategory)ᵒᵖ)ᵒᵖ) : IsIso (restrictIsoApp e M c) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  let i := wholeIso e ((levelReindex f).obj c.unop.unop)
  exact Function.bijective_iff_has_inverse.2 ⟨fun x => M.map i.inv.op x,
    map_map_of_comp_eq_id M i.inv_hom_id, map_map_of_comp_eq_id M i.hom_inv_id⟩

/-- Paper: Complete Corollary II.1.4.1.3, p. 147: "the identifications are compatible with
substitutions". The values of a module on the whole charts of the two sites, as modules over the
diagram of rings `D_{U,V,a,r}`. -/
@[expose] def restrictIso (e : D ≅ D') (M : ChartModules D) :
    (restrictOf D).obj M ≅ (scalarsChange (levelRingsIso e)).obj
      ((restrictOf D').obj ((modulesMap e).obj M)) :=
  PresheafOfModules.isoMk (fun c => @asIso _ _ _ _ (restrictIsoApp e M c)
    (restrictIsoApp_isIso e M c)) fun c c' g => by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      refine (M.map_comp_apply ((levelSiteOf D).op.map g)
        (wholeIso e ((levelReindex f).obj c'.unop.unop)).hom.op x).symm.trans ?_
      refine Eq.trans ?_ (M.map_comp_apply
        (wholeIso e ((levelReindex f).obj c.unop.unop)).hom.op
          ((chartsMap e).map ((levelSiteOf D').map g.unop)).op x)
      exact M.congr_map_apply (congrArg Quiver.Hom.op
        (wholeIso_natural e ((levelReindex f).map g.unop.unop)).symm) x

/-- The isomorphism `restrictIso` is restriction along `Spec D'_i ≅ Spec D_i`. -/
theorem restrictIso_apply (e : D ≅ D') (M : ChartModules D)
    (c : (((Chart f × ℕ+ᵒᵈ) × SimplexCategory)ᵒᵖ)ᵒᵖ) (x : ((restrictOf D).obj M).obj c) :
    (restrictIso e M).hom.app c x =
      M.map (wholeIso e ((levelReindex f).obj c.unop.unop)).hom.op x := by rfl

/-- The isomorphisms `restrictIso` are natural. -/
theorem restrictIso_natural (e : D ≅ D') {M M' : ChartModules D} (φ : M ⟶ M') :
    (restrictOf D).map φ ≫ (restrictIso e M').hom = (restrictIso e M).hom ≫
      (scalarsChange (levelRingsIso e)).map ((restrictOf D').map ((modulesMap e).map φ)) :=
  PresheafOfModules.hom_ext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (PresheafOfModules.naturality_apply φ
      (wholeIso e ((levelReindex f).obj c.unop.unop)).hom.op x).symm)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the cartesian modules of
Proposition II.2.2.1.1, p. 160. The cartesian module of a crystal does not depend on the diagram. -/
@[expose] def toCartesianIso (e : D ≅ D') : toCartesianOf D ≅
    crystalsMap e ⋙ toCartesianOf D' ⋙ cartesianChange (levelRingsIso e) :=
  NatIso.ofComponents
    (fun M => (Cosimplicial.IsCartesian (levelRingsOf D)).isoMk (restrictIso e M.obj))
    fun φ => ObjectProperty.hom_ext _ (restrictIso_natural e φ.hom)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147: "the same ... crystals", for the equivalence of
Proposition II.2.2.1.1, p. 160. The stratified system of a crystal does not depend on the diagram:
on the modules `N_{U,V,r} = M(Spec D_{U,V,0,r})` the isomorphism is restriction along
`Spec D'_i ≅ Spec D_i`, and it carries `ε` to `ε`. -/
@[expose] def stratificationIso (e : D ≅ D') : stratificationOf D ≅
    crystalsMap e ⋙ stratificationOf D' ⋙ stratifiedChange (levelRingsIso e) :=
  Functor.isoWhiskerRight (toCartesianIso e) (stratification (levelRingsOf D)) ≪≫
    Functor.isoWhiskerLeft (crystalsMap e ⋙ toCartesianOf D')
      (stratificationChange (levelRingsIso e))

/-- The isomorphism of stratified systems on the modules `N_{U,V,r}`. -/
theorem stratificationIso_apply (e : D ≅ D') (M : (IsCrystal D).FullSubcategory)
    (c : Chart f × ℕ+ᵒᵈ) (v : ((stratificationOf D).obj M).obj.system.value c) :
    component ((stratificationIso e).hom.app M).hom.hom c v =
      M.obj.map (wholeIso e ((levelReindex f).obj (c, SimplexCategory.mk 0))).hom.op v := by rfl

/-- The map `N_{U,V,r} → N'_{U,V,r}` of the values of a crystal on the whole charts
`Spec D_{U,V,0,r}` and `Spec D'_{U,V,0,r}` of the two sites, semilinear over
`D_{U,V,0,r} ≅ D'_{U,V,0,r}`. -/
@[expose] def wholeValue (e : D ≅ D') (M : (IsCrystal D).FullSubcategory) (c : Chart f × ℕ+ᵒᵈ) :
    ((stratificationOf D).obj M).obj.system.value c →ₛₗ[degChange (levelRingsIso e) c 0]
      ((stratificationOf D').obj ((crystalsMap e).obj M)).obj.system.value c where
  toFun v := M.obj.map (wholeIso e ((levelReindex f).obj (c, SimplexCategory.mk 0))).hom.op v
  map_add' := map_add (M.obj.map
    (wholeIso e ((levelReindex f).obj (c, SimplexCategory.mk 0))).hom.op).hom
  map_smul' b v := M.obj.map_smul
    (wholeIso e ((levelReindex f).obj (c, SimplexCategory.mk 0))).hom.op b v

/-- The map of values is bijective. -/
theorem wholeValue_bijective (e : D ≅ D') (M : (IsCrystal D).FullSubcategory)
    (c : Chart f × ℕ+ᵒᵈ) : Function.Bijective (wholeValue e M c) := by
  let i := wholeIso e ((levelReindex f).obj (c, SimplexCategory.mk 0))
  exact Function.bijective_iff_has_inverse.2 ⟨fun x => M.obj.map i.inv.op x,
    map_map_of_comp_eq_id M.obj i.inv_hom_id, map_map_of_comp_eq_id M.obj i.hom_inv_id⟩

/-- The map `p_i^*N_{U,V,r} → p_i^*N'_{U,V,r}` of the two scalar extensions, `b ⊗ v ↦ e(b) ⊗ v`. -/
@[expose] def wholePull (e : D ≅ D') (M : (IsCrystal D).FullSubcategory) (c : Chart f × ℕ+ᵒᵈ)
    (i : Fin 2) : Pull (posMap (levelRingsOf D) c 1 i)
        (((stratificationOf D).obj M).obj.system.value c) →ₛₗ[degChange (levelRingsIso e) c 1]
      Pull (posMap (levelRingsOf D') c 1 i)
        (((stratificationOf D').obj ((crystalsMap e).obj M)).obj.system.value c) :=
  pullSquare (degChange (levelRingsIso e) c 1) (degChange_posMap (levelRingsIso e) c 1 i)
    (wholeValue e M c)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the isomorphism `ε` of
Proposition II.2.2.1.1, p. 160. The identification of the values of a crystal on the whole charts
of the two sites carries `ε : p₁^*N → p₀^*N` to `ε' : p₁^*N' → p₀^*N'`. -/
theorem wholePull_stratification (e : D ≅ D') (M : (IsCrystal D).FullSubcategory)
    (c : Chart f × ℕ+ᵒᵈ) (x : Pull (posMap (levelRingsOf D) c 1 1)
      (((stratificationOf D).obj M).obj.system.value c)) :
    wholePull e M c 0 (((stratificationOf D).obj M).obj.map c x) =
      ((stratificationOf D').obj ((crystalsMap e).obj M)).obj.map c (wholePull e M c 1 x) := by
  let β := levelRingsIso e
  let Y := ((stratificationOf D').obj ((crystalsMap e).obj M)).obj
  let φ := ((stratificationIso e).hom.app M).hom
  have h (i : Fin 2) (y : Pull (posMap (levelRingsOf D) c 1 i)
      (((stratificationOf D).obj M).obj.system.value c)) :
      pullTo β Y.system c 1 i (pullMap _ (component φ.hom c) y) = wholePull e M c i y :=
    pullSquare_of_comp (degChange β c 1) (degChange_posMap β c 1 i) (wholeValue e M c)
      (valueTo β Y.system c) (component φ.hom c) (fun _ => rfl) y
  refine (h 0 _).symm.trans ?_
  refine (congrArg (pullTo β Y.system c 1 0)
    (congrArg (fun t => t.hom x) (φ.comm c)).symm).trans ?_
  refine (transportChange_map β Y c _).trans ?_
  exact congrArg (Y.map c) (h 1 x)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the connection of Theorem II.2.2.2.2, p. 162.
The identification of the values of a crystal on the whole charts of the two sites carries
`∇v = ε(1 ⊗_{p₁} v) - 1 ⊗_{p₀} v` to `∇'v`, as elements of `p₀^*N'`. -/
theorem wholePull_connection (e : D ≅ D') (M : (IsCrystal D).FullSubcategory)
    (c : Chart f × ℕ+ᵒᵈ) (v : ((connectionOf D).obj M).obj.system.value c) :
    wholePull e M c 0 (idealIncl (posMap (levelRingsOf D) c 1 0) _ _
      (((connectionOf D).obj M).obj.nabla c v)) =
    idealIncl (posMap (levelRingsOf D') c 1 0) _ _
      (((connectionOf D').obj ((crystalsMap e).obj M)).obj.nabla c (wholeValue e M c v)) := by
  refine (congrArg (wholePull e M c 0)
    (Transport.incl_operator ((stratificationOf D).obj M).obj c v)).trans ?_
  refine Eq.trans ?_ (Transport.incl_operator
    ((stratificationOf D').obj ((crystalsMap e).obj M)).obj c (wholeValue e M c v)).symm
  refine (map_sub (wholePull e M c 0) _ _).trans (congrArg₂ (· - ·) ?_ (pullSquare_gen _ _ _ v))
  exact (wholePull_stratification e M c _).trans (congrArg _ (pullSquare_gen _ _ _ v))

end Comparison

/-! ### The equivalences for the diagrams isomorphic to that of Chapter 2 -/

section Equivalences

variable {D} (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Proposition II.2.2.1.1, p. 160. For every
diagram `D` isomorphic to `B^a_{U,V,r}` the crystals on the site of `D` are equivalent to the
stratified systems over the rings `D_{U,V,a,r}`. -/
theorem stratificationOf_equivalence [Smooth f] (e : D ≅ levelFunctor f N k) :
    (stratificationOf D).IsEquivalence := by
  have h₁ : (stratificationOf (levelFunctor f N k)).IsEquivalence :=
    facStratification_equivalence f N k
  have h₂ : (stratificationOf (levelFunctor f N k) ⋙
      stratifiedChange (levelRingsIso e)).IsEquivalence := Functor.isEquivalence_trans _ _
  have h₃ : (crystalsMap e ⋙ stratificationOf (levelFunctor f N k) ⋙
      stratifiedChange (levelRingsIso e)).IsEquivalence := Functor.isEquivalence_trans _ _
  exact Functor.isEquivalence_of_iso (stratificationIso e).symm

/-- Every transport over the rings of a diagram isomorphic to that of Chapter 2 is invertible. -/
theorem levelRingsOf_transport_isIso [Smooth f] (e : D ≅ levelFunctor f N k)
    (Y : Transport (levelRingsOf D)) (c : Chart f × ℕ+ᵒᵈ) : IsIso (Y.map c) :=
  (transportChange_isIso_iff (levelRingsIso e).symm Y c).1
    (levelRings_transport_isIso f N k ((transportChange (levelRingsIso e).symm).obj Y) c)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Theorem II.2.2.2.2, p. 162. For every diagram
`D` isomorphic to `B^a_{U,V,r}` the crystals on the site of `D` are equivalent to the systems of
modules with integrable connection over the rings `D_{U,V,a,r}`. -/
theorem connectionOf_equivalence [Smooth f] (e : D ≅ levelFunctor f N k) :
    (connectionOf D).IsEquivalence := by
  have h₁ := stratificationOf_equivalence N k e
  have h₂ : (stratifiedToConnection (levelRingsOf D)).IsEquivalence :=
    stratifiedToConnection_isEquivalence fun Y c => levelRingsOf_transport_isIso N k e Y c
  exact Functor.isEquivalence_trans (stratificationOf D) (stratifiedToConnection (levelRingsOf D))

end Equivalences

end Masullo.PartII.Chapter2.ChangeOfEnvelope
