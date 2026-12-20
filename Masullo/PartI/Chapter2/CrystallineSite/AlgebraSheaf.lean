module

public import Masullo.Foundations.ChartSite.RingSheaf

/-!
# The structure sheaf of a site of étale charts as a sheaf of algebras

For a diagram `D` of `A`-algebras the rings `Γ(W, O_W)` are `A`-algebras through
`A → D i → Γ(W, O_W)`. "Ordinary étale descent makes `O_{q,X}` a sheaf of `ℋ`-algebras" (Complete
§I.2.1.1, p. 55). Only `Masullo.Foundations.ChartSite` is used; the diagram `D` is arbitrary.
-/

public section
noncomputable section
namespace Masullo.Foundations.ChartSite.EtaleChart

open AlgebraicGeometry CategoryTheory Opposite

universe u v

variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I]
variable (D : I ⥤ CommAlgCat.{u} A)

/-- Paper: Complete Definition I.2.1.1.1, p. 55. The ring `Γ(W, O_W)` as an `A`-algebra. -/
@[expose] def algebraObj (Y : EtaleChart D) : CommAlgCat.{u} A :=
  letI := (scalars D Y).toAlgebra
  CommAlgCat.of A Y.W.left.unop

/-- The structure map of `Γ(W, O_W)` is `A → D i → Γ(W, O_W)`. -/
theorem algebraMap_algebraObj (Y : EtaleChart D) :
    algebraMap A (algebraObj D Y) = scalars D Y := by rfl

/-- Paper: Complete Definition I.2.1.1.1, p. 55, equation (I.2.1.1.5). The presheaf of `A`-algebras
`(i, W) ↦ Γ(W, O_W)`. -/
@[expose] def algebraSections : (EtaleChart D)ᵒᵖ ⥤ CommAlgCat.{u} A where
  obj Y := algebraObj D Y.unop
  map {Y Y'} g := CommAlgCat.ofHom (R := A) (X := (algebraObj D Y.unop : Type u))
    (Y := (algebraObj D Y'.unop : Type u))
    (show algebraObj D Y.unop →ₐ[A] algebraObj D Y'.unop from
      { g.unop.pullback.hom with commutes' := RingHom.congr_fun (scalars_comp g.unop) })
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The rings underlying the presheaf of algebras are the rings `Γ(W, O_W)`. -/
theorem algebraSections_forget :
    algebraSections D ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u} = sections D := by rfl

/-- The presheaf of rings underlying the presheaf of algebras is the structure sheaf. -/
theorem algebraSections_ringSheaf :
    (algebraSections D ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) ⋙
      forget₂ CommRingCat.{u} RingCat.{u} = (ringSheaf D).obj := by rfl

/-- The presheaf of `A`-modules underlying the presheaf of algebras. -/
@[expose] def algebraModules : (EtaleChart D)ᵒᵖ ⥤ ModuleCat.{u} A :=
  algebraSections D ⋙ forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ _ (ModuleCat.{u} A)

/-- The identification of `A`-modules between `Γ(W, O_W)` as a value of `algebraModules` and as a
value of `structureSheaf D`: the identity map. -/
@[expose] def algebraModulesObjIso (Y : EtaleChart D) :
    (algebraModules D).obj (op Y) ≅ (structureSheaf D).obj.obj (op Y) where
  hom := ModuleCat.ofHom (X := (algebraObj D Y : Type u))
    (Y := (structureSheaf D).obj.obj (op Y))
    { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  inv := ModuleCat.ofHom (X := (structureSheaf D).obj.obj (op Y))
    (Y := (algebraObj D Y : Type u))
    { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The `A`-modules underlying `algebraSections` are those of the sheaf of `A`-modules
`structureSheaf D`. -/
@[expose] def algebraModulesIso : algebraModules D ≅ (structureSheaf D).obj :=
  NatIso.ofComponents (fun Y => algebraModulesObjIso D Y.unop) (fun _ => rfl)

/-- The identification of `A`-modules is the identity on elements of `Γ(W, O_W)`. -/
theorem algebraModulesIso_apply (Y : EtaleChart D) (x : Y.W.left.unop) :
    (algebraModulesIso D).hom.app (op Y) x = x := by rfl

/-- Paper: Complete §I.2.1.1, p. 55. The presheaf of `A`-algebras `(i, W) ↦ Γ(W, O_W)` satisfies étale
descent, as a presheaf of `A`-modules. -/
theorem algebraModules_isSheaf : Presheaf.IsSheaf (topology D) (algebraModules D) :=
  (Presheaf.isSheaf_of_iso_iff (algebraModulesIso D)).mpr (structureSheaf D).property

/-- A presheaf of `A`-algebras is a sheaf as soon as its underlying presheaf of rings is: a compatible
family of algebra maps `E → P(Y)` glues, by the ring-level gluing, to a ring map which is automatically
`A`-linear by separatedness. -/
theorem isSheaf_of_isSheaf_rings {R : Type u} [CommRing R] {C : Type*} [Category* C]
    (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ CommAlgCat.{u} R)
    (h : Presheaf.IsSheaf J ((P ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) ⋙
      forget₂ CommRingCat.{u} RingCat.{u})) : Presheaf.IsSheaf J P := by
  intro E X Sv hS s hs
  let Fr := (P ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) ⋙ forget₂ CommRingCat.{u} RingCat.{u}
  let x : Presieve.FamilyOfElements (Fr ⋙ coyoneda.obj (Opposite.op (RingCat.of E))) Sv.arrows :=
    fun Y f hf => RingCat.ofHom (s f hf).hom.toRingHom
  have hx : x.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hg
    have := hs g₁ g₂ h₁ h₂ hg
    exact RingCat.hom_ext (RingHom.ext fun e => by
      exact congrArg (fun t : E ⟶ P.obj (Opposite.op Z) => t.hom e) this)
  obtain ⟨l, hl, hu⟩ := h (RingCat.of E) Sv hS x hx
  have hcomm : ∀ r : R, l.hom (algebraMap R E r) = algebraMap R (P.obj (Opposite.op X)) r := by
    intro r
    have hsep := (h (RingCat.of R) Sv hS).isSeparatedFor
    have := hsep.ext (t₁ := RingCat.ofHom (l.hom.comp (algebraMap R E)))
      (t₂ := RingCat.ofHom (algebraMap R (P.obj (Opposite.op X)))) ?_
    · exact congrArg (fun t : RingCat.of R ⟶ _ => t.hom r) this
    · intro Y f hf
      refine RingCat.hom_ext (RingHom.ext fun r => ?_)
      have e1 : (P.map f.op).hom (l.hom (algebraMap R E r)) = (s f hf).hom (algebraMap R E r) :=
        congrArg (fun t => t.hom (algebraMap R E r)) (hl f hf)
      exact e1.trans (((s f hf).hom.commutes r).trans ((P.map f.op).hom.commutes r).symm)
  let L : E ⟶ P.obj (Opposite.op X) := CommAlgCat.ofHom
    { l.hom with commutes' := hcomm }
  refine ⟨L, fun Y f hf => ?_, fun y hy => ?_⟩
  · exact CommAlgCat.hom_ext (AlgHom.ext fun e => congrArg (fun t => t.hom e) (hl f hf))
  · have := hu (RingCat.ofHom y.hom.toRingHom) (fun Y f hf =>
      RingCat.hom_ext (RingHom.ext fun e => congrArg (fun t : E ⟶ P.obj (Opposite.op Y) => t.hom e) (hy f hf)))
    exact CommAlgCat.hom_ext (AlgHom.ext fun e => congrArg (fun t => t.hom e) this)

/-- Paper: Complete Definition I.2.1.1.1, p. 55. "Ordinary étale descent makes `O_{q,X}` a sheaf of
`ℋ`-algebras": the presheaf of `A`-algebras `(i, W) ↦ Γ(W, O_W)` is a sheaf with values in the category
of `A`-algebras. -/
theorem algebraSections_isSheaf : Presheaf.IsSheaf (topology D) (algebraSections D) :=
  isSheaf_of_isSheaf_rings _ _ (ringSheaf D).property

end Masullo.Foundations.ChartSite.EtaleChart
