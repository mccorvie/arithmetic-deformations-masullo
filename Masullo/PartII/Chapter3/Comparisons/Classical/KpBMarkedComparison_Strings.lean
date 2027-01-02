module

public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBMarkedComparison_Semilinear
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.NerveRoos
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Lift

/-!
# String cochains and the nerve of a weakly initial object

Complete, Theorem II.3.8.4.1, p. 211; BS Construction 4.17, p. 42; Stacks, Tag 07JM.

Let `E` be a diagram of algebras on a category with a weakly initial object `x` whose finite
copowers form a cosimplicial object `F`. The total complex of the strings of the whole category and
that of the cosimplicial algebra `F ⋙ E` both map to the total complex of strings with roots at
`x`. Both maps are quasi-isomorphisms of cosimplicial algebras, and both commute with every
semilinear endomorphism of `E`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.KpBMarked

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Masullo.Roos
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.FibreEval NerveRoos ChaoticNerve
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

local notation "ι" => ComplexShape.embeddingUpNat

variable {R : Type u} [CommRing R] {T : Type (u+1)} [SmallCategory T]
  (E : T ⥤ CommAlgCat.{u} R) {F : SimplexCategory ⥤ T}

/-- Restrict string cochains to strings with a root at `x`. -/
@[expose] def rootStrings (x : T) : replacement E ⟶ replacement (unroot x ⋙ E) where
  app _ := CommAlgCat.ofHom
    { toFun := fun y s => y (s ⋙ unroot x)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- Evaluate a cochain of the nerve on rooted strings. -/
@[expose] def nerveStrings (hF : IsNerve F) :
    lifted (underlying (F ⋙ E)) ⟶ underlying (replacement (unroot (F.obj ⦋0⦌) ⋙ E)) where
  app m := ModuleCat.ofHom
    (X := (lifted (underlying (F ⋙ E))).obj m)
    (Y := (underlying (replacement (unroot (F.obj ⦋0⦌) ⋙ E))).obj m)
    { toFun := fun y s => (E.map (glue hF m s)).hom y.down
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  naturality m n θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => funext fun s => ?_)
    have h := congrArg (fun k => (E.map k).hom y.down) (map_glue hF θ s)
    have h₁ := ConcreteCategory.congr_hom (E.map_comp (F.map θ) (glue hF n s)) y.down
    have h₂ := ConcreteCategory.congr_hom (E.map_comp
      (glue hF m (θ.toOrderHom.monotone.functor ⋙ s)) ((unroot _).map
        (s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m.len))))))) y.down
    exact h₁.symm.trans (h.trans h₂)

section Quasi

variable (R) in
/-- Modules over the lifted ring, as modules over the ring. -/
private def lower : ModuleCat.{u+1} (ULift.{u+1} R) ⥤ ModuleCat.{u+1} R :=
  ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv : ULift.{u+1} R ≃+* R).symm.toRingHom

private instance lower_additive : (lower R).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars.{u+1} _).Additive

private instance lower_limits : PreservesFiniteLimits (lower R) :=
  inferInstanceAs (PreservesFiniteLimits (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv : ULift.{u+1} R ≃+* R).symm.toRingHom))

private instance lower_colimits : PreservesFiniteColimits (lower R) :=
  inferInstanceAs (PreservesFiniteColimits (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv : ULift.{u+1} R ≃+* R).symm.toRingHom))

/-- The diagram of lifted modules. -/
private def raised : T ⥤ ModuleCat.{u+1} (ULift.{u+1} R) := E ⋙ modules R ⋙ raiseModules R

private def liftAll : underlying (replacement E) ⟶ cosimp (raised E) ⋙ lower R where
  app a := ModuleCat.ofHom (X := (underlying (replacement E)).obj a)
    (Y := (cosimp (raised E) ⋙ lower R).obj a)
    { toFun := fun x s => ULift.up (x s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem liftAll_isIso : IsIso (liftAll E) := by
  have (a : SimplexCategory) : IsIso ((liftAll E).app a) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨fun x y h => funext fun s => congrArg ULift.down (congrFun h s),
      fun y => ⟨fun s => (y s).down, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

private def liftNerve (F : SimplexCategory ⥤ T) :
    lifted (underlying (F ⋙ E)) ⟶ (F ⋙ raised E) ⋙ lower R where
  app a := ModuleCat.ofHom (X := (lifted (underlying (F ⋙ E))).obj a)
    (Y := ((F ⋙ raised E) ⋙ lower R).obj a)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem liftNerve_isIso (F : SimplexCategory ⥤ T) : IsIso (liftNerve E F) := by
  have (a : SimplexCategory) : IsIso ((liftNerve E F).app a) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact Function.bijective_id
  exact NatIso.isIso_of_isIso_app _

private theorem quasiIso_lower {M N : CosimplicialObject (ModuleCat.{u+1} R)}
    {M' N' : CosimplicialObject (ModuleCat.{u+1} (ULift.{u+1} R))} (g : M ⟶ N) (h : M' ⟶ N')
    (t : M ⟶ M' ⋙ lower R) (s : N ⟶ N' ⋙ lower R) (ht : IsIso t) (hs : IsIso s)
    (e : g ≫ s = t ≫ Functor.whiskerRight h (lower R))
    (hh : QuasiIso ((alternatingCofaceMapComplex _).map h)) :
    QuasiIso ((cochains _).map g) := by
  have h₁ : QuasiIso ((cochains _).map h) := (quasiIso_extendMap_iff _ ι).mpr hh
  have h₂ : QuasiIso (((lower R).mapHomologicalComplex (.up ℤ)).map ((cochains _).map h)) :=
    quasiIso_map_of_preservesHomology _ _
  have h₃ := twisted_isIso (lower R) t
  have h₄ := twisted_isIso (lower R) s
  have : QuasiIso ((cochains _).map g ≫ twisted (lower R) s) := by
    rw [twisted_natural (lower R) e]
    infer_instance
  exact quasiIso_of_comp_right _ (twisted (lower R) s)

/-- Restriction to rooted strings is a quasi-isomorphism if the root is weakly initial. -/
theorem rootStrings_quasiIso {x : T} (h : ∀ c, Nonempty (x ⟶ c)) :
    QuasiIso ((testCochains R).map (rootStrings E x)) := by
  exact quasiIso_lower (Functor.whiskerRight (rootStrings E x) _)
    (Masullo.Foundations.PrismaticSite.roosPullCosimp (unroot x) (𝟙 (unroot x ⋙ raised E)))
    (liftAll E) (liftAll (unroot x ⋙ E)) (liftAll_isIso E) (liftAll_isIso _)
    (NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
    (rootRoos_quasiIso (raised E) h)

/-- Evaluation of the nerve on rooted strings is a quasi-isomorphism. -/
theorem nerveStrings_quasiIso (hF : IsNerve F) :
    QuasiIso ((cochains _).map (nerveStrings E hF)) := by
  exact quasiIso_lower (nerveStrings E hF) (nerveMap hF (raised E))
    (liftNerve E F) (liftAll (unroot (F.obj ⦋0⦌) ⋙ E)) (liftNerve_isIso E F) (liftAll_isIso _)
    (NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
    (nerveRoos_quasiIso (raised E) hF)

end Quasi

section Comparison

/-- The total complex of all strings, as the total complex of rooted strings. -/
@[expose] def rootIso {x : T} (h : ∀ c, Nonempty (x ⟶ c)) :
    (total R).obj (replacement E) ≅ (total R).obj (replacement (unroot x ⋙ E)) :=
  @asIso _ _ _ _ ((total R).map (rootStrings E x))
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (rootStrings_quasiIso E h))

/-- The cochains of the lifted nerve, as the total complex of rooted strings. -/
@[expose] def nerveIso (hF : IsNerve F) :
    DerivedCategory.Q.obj ((cochains _).obj (lifted (underlying (F ⋙ E)))) ≅
      (total R).obj (replacement (unroot (F.obj ⦋0⦌) ⋙ E)) :=
  @asIso _ _ _ _ (DerivedCategory.Q.map ((cochains _).map (nerveStrings E hF)))
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (nerveStrings_quasiIso E hF))

/-- Paper: BS Construction 4.17, p. 42. The total complex of the strings of a category is the
alternating complex of the nerve of a weakly initial object. -/
@[expose] def stringsIso (hF : IsNerve F) :
    (total R).obj (replacement E) ≅ (raise R).obj (affineComplex (F ⋙ E)) :=
  rootIso E hF.weak ≪≫ (nerveIso E hF).symm ≪≫ liftCochains (underlying (F ⋙ E))

/-- The comparison is the span of the two evaluations on rooted strings. -/
theorem stringsIso_hom (hF : IsNerve F) :
    (stringsIso E hF).hom ≫ (liftCochains (underlying (F ⋙ E))).inv ≫
        DerivedCategory.Q.map ((cochains _).map (nerveStrings E hF)) =
      (total R).map (rootStrings E (F.obj ⦋0⦌)) := by
  change (_ ≫ (nerveIso E hF).inv ≫ (liftCochains _).hom) ≫ (liftCochains _).inv ≫
    (nerveIso E hF).hom = _
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end Comparison

section Semilinear

private theorem span_square {𝒟 : Type*} [Category* 𝒟] (V : 𝒟 ⥤ 𝒟) {X Y N L : 𝒟} (r : X ≅ Y)
    (n : N ≅ Y) (l : N ≅ L) {a : X ⟶ V.obj X} {b : Y ⟶ V.obj Y} {c : N ⟶ V.obj N}
    {d : L ⟶ V.obj L} (h₁ : r.hom ≫ b = a ≫ V.map r.hom) (h₂ : n.hom ≫ b = c ≫ V.map n.hom)
    (h₃ : l.hom ≫ d = c ≫ V.map l.hom) :
    a ≫ V.map (r ≪≫ n.symm ≪≫ l).hom = (r ≪≫ n.symm ≪≫ l).hom ≫ d := by
  have h₄ : b ≫ V.map n.inv = n.inv ≫ c := by
    rw [Iso.eq_inv_comp, reassoc_of% h₂, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₁, reassoc_of% h₄, h₃]

variable {E} {σ : R →+* R}
  (φ : E ⋙ modules R ⟶ (E ⋙ modules R) ⋙ ModuleCat.restrictScalars.{u} σ)

/-- A semilinear endomorphism of a diagram acts on every string in its last value. -/
@[expose] def stringTwist : underlying (replacement E) ⟶
    underlying (replacement E) ⋙ ModuleCat.restrictScalars.{u+1} σ where
  app a := ModuleCat.ofHom (X := (underlying (replacement E)).obj a)
    (Y := (underlying (replacement E) ⋙ ModuleCat.restrictScalars.{u+1} σ).obj a)
    { toFun := fun y s => (φ.app (s.obj (Fin.last a.len))).hom (y s)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  naturality a b θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => funext fun s => ?_)
    exact ConcreteCategory.congr_hom (φ.naturality (s.map (homOfLE
      (Fin.le_last (θ.toOrderHom (Fin.last a.len)))))) (y (θ.toOrderHom.toFunctor ⋙ s))

/-- A semilinear endomorphism of a diagram, on the values of a cosimplicial object. -/
@[expose] def nerveTwist (F : SimplexCategory ⥤ T) : underlying (F ⋙ E) ⟶
    underlying (F ⋙ E) ⋙ ModuleCat.restrictScalars.{u} σ :=
  Functor.whiskerLeft F φ

/-- The comparison between strings and the nerve commutes with semilinear endomorphisms. -/
theorem stringsIso_twist (hF : IsNerve F) :
    totalSemilinear (replacement E) σ (stringTwist φ) ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (stringsIso E hF).hom =
      (stringsIso E hF).hom ≫ (raise R).map
        (derivedTwist (ModuleCat.restrictScalars.{u} σ) (nerveTwist φ F)) ≫
          (restrictRaise σ).hom.app _ := by
  let V := ModuleCat.restrictScalars.{u+1} σ
  let ψ : (unroot (F.obj ⦋0⦌) ⋙ E) ⋙ modules R ⟶
      ((unroot (F.obj ⦋0⦌) ⋙ E) ⋙ modules R) ⋙ ModuleCat.restrictScalars.{u} σ :=
    Functor.whiskerLeft (unroot (F.obj ⦋0⦌)) φ
  have h₁ : (rootIso E hF.weak).hom ≫ derivedTwist V (stringTwist ψ) =
      derivedTwist V (stringTwist φ) ≫ V.mapDerivedCategory.map (rootIso E hF.weak).hom :=
    derivedTwist_natural V (g := Functor.whiskerRight (rootStrings E (F.obj ⦋0⦌)) _)
      (h := Functor.whiskerRight (rootStrings E (F.obj ⦋0⦌)) _)
      (NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
  have h₂ : (nerveIso E hF).hom ≫ derivedTwist V (stringTwist ψ) =
      derivedTwist V (liftTwist (nerveTwist φ F)) ≫
        V.mapDerivedCategory.map (nerveIso E hF).hom :=
    derivedTwist_natural V (g := nerveStrings E hF) (h := nerveStrings E hF)
      (NatTrans.ext (funext fun m => ModuleCat.hom_ext (LinearMap.ext fun y =>
        funext fun s => ConcreteCategory.congr_hom (φ.naturality (glue hF m s)) y.down)))
  rw [totalSemilinear_eq]
  exact span_square V.mapDerivedCategory (rootIso E hF.weak) (nerveIso E hF)
    (liftCochains (underlying (F ⋙ E))) h₁ h₂ (liftCochains_twist (nerveTwist φ F))

end Semilinear

end Masullo.ADIV.PrimeComparison.KpBMarked
