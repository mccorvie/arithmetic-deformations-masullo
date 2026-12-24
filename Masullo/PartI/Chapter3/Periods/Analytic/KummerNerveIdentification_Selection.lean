module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Powers

/-!
# Maps of the actual fibre powers

Every function on vertex sets gives a pro-étale morphism, represented
on the common index by the corresponding finite maps. The integral
presheaf takes this morphism to the colimit of the finite pullbacks.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
    {X : C} {Y : (objects S).FullSubcategory} {f : Y ⟶ (ν S).obj X}
    {V : Stages Y.obj ℕᵒᵖ} {a : V.F ⟶ (baseStages X).F} {k l : ℕ}

namespace PowerPresentation

variable (A : PowerPresentation S f V a k) (B : PowerPresentation S f V a l)
    (σ : Fin (k+1) → Fin (l+1))

/-- Select the specified vertices in a finite chart. -/
def pick (i : ℕᵒᵖ) : B.W.F.obj i ⟶ A.W.F.obj i :=
  (A.finitePower i _ (fun t => (B.leg (σ t)).app i)).choose

theorem pick_leg (i : ℕᵒᵖ) (t : Fin (k+1)) :
    A.pick B σ i ≫ (A.leg t).app i = (B.leg (σ t)).app i :=
  (A.finitePower i _ (fun t => (B.leg (σ t)).app i)).choose_spec.1 t

/-- Vertex selection commutes with the transition maps. -/
@[expose] def selectStages : B.W.F ⟶ A.W.F where
  app := A.pick B σ
  naturality i j g := by
    apply (A.finitePower j).ext
    intro t
    rw [Category.assoc, pick_leg, Category.assoc, (A.leg t).naturality,
      ← Category.assoc, pick_leg, (B.leg _).naturality]

private def selectCone : Cone (A.W.F ⋙ constPro C) :=
  Cone.mk _ (B.W.π ≫ Functor.whiskerRight (A.selectStages B σ) (constPro C))

/-- The actual pro-étale map, defined on a common presentation. -/
def select : B.Z ⟶ A.Z :=
  ObjectProperty.homMk (A.W.lim.lift (A.selectCone B σ))

theorem represents_select : B.W.Represents A.W (A.select B σ).hom (A.selectStages B σ) :=
  fun i => A.W.lim.fac (A.selectCone B σ) i

/-- In particular an injection skipping a vertex is the Čech face. -/
theorem select_proj (t : Fin (k+1)) :
    A.select B σ ≫ A.proj t = B.proj (σ t) := by
  apply (objects S).ι.map_injective
  apply V.lim.hom_ext
  intro i
  change ((A.select B σ).hom ≫ (A.proj t).hom) ≫ V.π.app i =
    (B.proj (σ t)).hom ≫ V.π.app i
  rw [Category.assoc, A.represents, ← Category.assoc, A.represents_select, B.represents,
    Category.assoc, ← Functor.map_comp]
  exact congrArg (fun r => B.W.π.app i ≫ (constPro C).map r) (A.pick_leg B σ i t)

end PowerPresentation

section
variable {Z : (objects S).FullSubcategory} (A : Stages Y.obj ℕᵒᵖ) (B : Stages Z.obj ℕᵒᵖ)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0})

private def stageSections : Cocone (A.F.rightOp ⋙ Γ) :=
  let e : (A.F.rightOp ⋙ Ind.yoneda).op ⋙ Pro.extend Γ.rightOp ≅ A.F ⋙ Γ.rightOp :=
    Functor.isoWhiskerLeft A.F (Pro.extendConst Γ.rightOp)
  coconeUnopOfCone ((Cone.postcompose e.hom).obj
    ((Pro.extend Γ.rightOp).mapCone (Cone.mk _ A.π)))

/-- The section maps induced by the projections of a pro-object. -/
def sectionLeg (n : ℕ) : Γ.obj (op (A.F.obj (op n))) ⟶ (integralPresheaf S Γ).obj (op Y) :=
  (stageSections A Γ).ι.app n

/-- The colimit leg is restriction along the projection to the finite stage. -/
theorem sectionLeg_def (n : ℕ) :
    sectionLeg A Γ n =
      ((Pro.extend Γ.rightOp).map (A.π.app (op n)) ≫
        (Pro.extendConst Γ.rightOp).hom.app (A.F.obj (op n))).unop := by rfl

theorem sectionLeg_nat (r : Z ⟶ Y) (t : B.F ⟶ A.F) (h : B.Represents A r.hom t) (n : ℕ) :
    sectionLeg A Γ n ≫ (integralPresheaf S Γ).map r.op =
      Γ.map (t.app (op n)).op ≫ sectionLeg B Γ n := by
  let G := Pro.extend Γ.rightOp
  let e := (Pro.extendConst Γ.rightOp).hom
  apply Quiver.Hom.op_inj
  change G.map r.hom ≫ (G.map (A.π.app (op n)) ≫ e.app _) =
    (G.map (B.π.app (op n)) ≫ e.app _) ≫ Γ.rightOp.map (t.app (op n))
  rw [← Category.assoc, ← G.map_comp, h, G.map_comp, Category.assoc, Category.assoc]
  exact congrArg (G.map _ ≫ ·) (e.naturality (t.app (op n)))

private def stageColimit : IsColimit (stageSections A Γ) := by
  let t : Cocone (A.F.rightOp ⋙ Ind.yoneda) := coconeUnopOfCone (Cone.mk _ A.π)
  have ht : IsColimit t := isColimitCoconeUnopOfCone _ A.lim
  let c := (Pro.extend Γ.rightOp).mapCone t.op
  let e : (A.F.rightOp ⋙ Ind.yoneda).op ⋙ Pro.extend Γ.rightOp ≅ A.F ⋙ Γ.rightOp :=
    Functor.isoWhiskerLeft A.F (Pro.extendConst Γ.rightOp)
  have hc : IsLimit ((Cone.postcompose e.hom).obj c) :=
    (IsLimit.postcomposeHomEquiv e c).symm (Pro.isLimitOfPresentation Γ.rightOp
      (U := A.F.rightOp) ht)
  exact isColimitCoconeUnopOfCone _ hc

/-- Descent from injective finite-level maps with exhaustive images. -/
def unionSections {R : Type} [CommRing R]
    (u : ∀ n : ℕ, Γ.obj (op (A.F.obj (op n))) →+* R)
    (h : ∀ {m n : ℕ} (g : m ⟶ n) x, u n (Γ.map (A.F.map g.op).op x) = u m x)
    (hi : ∀ n, Function.Injective (u n)) (hs : ∀ x, ∃ n y, u n y = x) :
    (integralPresheaf S Γ).obj (op Y) ≃+* R := by
  let t : Cocone (A.F.rightOp ⋙ Γ) :=
    { pt := CommRingCat.of R
      ι := { app := fun n => CommRingCat.ofHom (u n)
             naturality := fun _ _ g => CommRingCat.hom_ext (RingHom.ext (h g)) } }
  have ht : IsColimit t := by
    apply isColimitOfReflects (forget CommRingCat)
    apply Types.FilteredColimit.isColimitOf
    · intro x
      obtain ⟨n,y,hy⟩ := hs x
      exact ⟨n,y,hy.symm⟩
    · intro i j x y e
      refine ⟨max i j, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), ?_⟩
      exact hi _ ((h (homOfLE (le_max_left i j)) x).trans
        (e.trans (h (homOfLE (le_max_right i j)) y).symm))
  exact ((stageColimit A Γ).coconePointUniqueUpToIso ht).commRingCatIsoToRingEquiv

theorem unionSections_leg {R : Type} [CommRing R]
    (u : ∀ n : ℕ, Γ.obj (op (A.F.obj (op n))) →+* R)
    (h : ∀ {m n : ℕ} (g : m ⟶ n) x, u n (Γ.map (A.F.map g.op).op x) = u m x)
    (hi : ∀ n, Function.Injective (u n)) (hs : ∀ x, ∃ n y, u n y = x)
    (n : ℕ) (x : Γ.obj (op (A.F.obj (op n)))) :
    unionSections A Γ u h hi hs (sectionLeg A Γ n x) = u n x := by
  let t : Cocone (A.F.rightOp ⋙ Γ) :=
    { pt := CommRingCat.of R
      ι := { app := fun n => CommRingCat.ofHom (u n)
             naturality := fun _ _ g => CommRingCat.hom_ext (RingHom.ext (h g)) } }
  exact ConcreteCategory.congr_hom ((stageColimit A Γ).fac t n) x

end

end Masullo.Foundations.PrismaticSite.AOmega
