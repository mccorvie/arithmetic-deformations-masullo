module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPolynomialChange_Powers

/-!
# Changing the chosen affine crystalline nerve

The isomorphisms to the explicit tensor envelopes need not be identities.
Conjugation gives the maps on the actual thickenings in the site.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PolynomialChange

open CategoryTheory AffineCris VerticalTotal JointForms VerticalForms
open scoped Simplicial

universe u

local notation "Idx" => SimplexCategory × ℕᵒᵖ

variable {A C : DividedPowerRing.{u}} {S : CrisBase A} {U : CrisBase C}
  [Algebra.FiniteType A S.R] [Algebra.FiniteType C U.R]
  {c : BaseMap S U} {P : CrystalPresentation S} {Q : CrystalPresentation U}
  (p : Change c P Q)

/-- The diagram of thickenings underlying the chosen affine crystalline nerve. -/
@[expose] def thickenings (P : CrystalPresentation S) : Idx ⥤ Cris S :=
  (exists_nerve S P.π P.surjective).choose

/-- Comparison with the diagram whose objects are explicit tensor envelopes. -/
@[expose] def toLevels (P : CrystalPresentation S) :
    thickenings P ≅ HorizontalForms.levels P.π P.surjective :=
  (thickenings P).isoCopyObj (fun i ↦ level S P.π P.surjective i.1.len i.2.unop)
    (nerveIsoLevel S P.π P.surjective)

local notation "obj(" T "," i ")" => Functor.obj (thickenings T) i
local notation "atLevel(" i ")" => Change.level (power p (𝟙 (Prod.fst i))) (Opposite.unop (Prod.snd i))

/-- The map on the ring of a site object. -/
@[expose] def siteMap (i : Idx) : (obj(P,i)).B →+* (obj(Q,i)).B :=
  ((toLevels Q).inv.app i).hom.toRingHom.comp
    ((atLevel(i)).comp ((toLevels P).hom.app i).hom.toRingHom)

theorem siteMap_pd (i : Idx) :
    (obj(P,i)).B.dividedPowers.IsDPMorphism (obj(Q,i)).B.dividedPowers (siteMap p i) :=
  ((toLevels Q).inv.app i).pd.comp _ (((power p (𝟙 i.1)).level_pd i.2.unop).comp _
    ((toLevels P).hom.app i).pd)

theorem siteMap_base (i : Idx) (a : A) :
    siteMap p i (algebraMap A (obj(P,i)).B a) = algebraMap C (obj(Q,i)).B (c.σ a) := by
  let u := ((toLevels P).hom.app i).hom
  let v := ((toLevels Q).inv.app i).hom
  exact (congrArg (v.toRingHom.comp atLevel(i)) (u.commutes a)).trans
    ((congrArg v ((power p (𝟙 i.1)).level_base i.2.unop a)).trans (v.commutes _))

/-- On each labelled vertex the change is the prescribed polynomial map. -/
theorem siteMap_factor (i : Idx) (j : Fin (i.1.len+1)) (x : P.P) :
    siteMap p i (nerveFactor S P.π P.surjective i j x) =
      nerveFactor U Q.π Q.surjective i j (p.hom x) := by
  let e := (toLevels P).app i
  let y := factor S P.π P.surjective i.1.len i.2.unop j x
  let v := ((toLevels Q).inv.app i).hom
  exact (congrArg (v.toRingHom.comp atLevel(i))
    (congrArg (fun f ↦ Cris.Hom.hom f y) e.inv_hom_id)).trans
      (congrArg v (power_factor p (𝟙 i.1) i.2.unop j x))

/-- Naturality on the actual rings, including arrows changing both indices. -/
theorem siteMap_natural {i j : Idx} (t : i ⟶ j) :
    (siteMap p j).comp ((thickenings P).map t).hom.toRingHom =
      ((thickenings Q).map t).hom.toRingHom.comp (siteMap p i) := by
  refine RingHom.ext fun x ↦ ?_
  let v := ((toLevels Q).inv.app j).hom
  let y := ((toLevels P).hom.app i).hom x
  exact (congrArg (v.toRingHom.comp atLevel(j))
    (congrArg (fun f ↦ Cris.Hom.hom f x) ((toLevels P).hom.naturality t))).trans
    ((congrArg v (RingHom.congr_fun (power_natural p t) y)).trans
      (congrArg (fun f ↦ Cris.Hom.hom f (atLevel(i) y)) ((toLevels Q).inv.naturality t)))

/-- The actual site rings viewed as small modules. -/
@[expose] def siteRings : thickenings P ⋙ rings S ⟶
    thickenings Q ⋙ rings U ⋙ ModuleCat.restrictScalars c.σ where
  app i := ModuleCat.ofHom (X := (rings S).obj (obj(P,i)))
    (Y := (ModuleCat.restrictScalars c.σ).obj ((rings U).obj (obj(Q,i))))
    { toFun := siteMap p i
      map_add' := map_add _
      map_smul' := fun a (x : (obj(P,i)).B) ↦ by
        change siteMap p i (a • x) = c.σ a • siteMap p i x
        rw [Algebra.smul_def, map_mul, siteMap_base, Algebra.smul_def] }
  naturality _ _ t := ModuleCat.hom_ext (LinearMap.ext (RingHom.congr_fun (siteMap_natural p t)))

/-- The change of the complexes on the actual objects, over the source PD base. -/
@[expose] def siteForms : thickenings P ⋙ D S ⟶
    thickenings Q ⋙ D U ⋙ JointForms.restrict c.σ where
  app i := forms c.σ (siteMap p i) (siteMap_pd p i) (siteMap_base p i)
  naturality i j t := forms_square c.σ ((thickenings P).map t) ((thickenings Q).map t)
    (siteMap_pd p i) (siteMap_base p i) (siteMap_pd p j) (siteMap_base p j)
    (siteMap_natural p t)

theorem siteForms_word (i : Idx) {k : ℕ} (m : (obj(P,i)).B) (w : Fin k → (obj(P,i)).B) :
    ((siteForms p).app i).f k (word (obj(P,i)) m w) =
      word (obj(Q,i)) (siteMap p i m) (siteMap p i ∘ w) :=
  forms_apply (X := obj(P,i)) (Y := obj(Q,i)) _ _ (siteMap_pd p i) (siteMap_base p i) m w

/-- Comparison with the explicit tensor envelopes intertwines the two ring maps. -/
theorem siteMap_toLevels (i : Idx) :
    (atLevel(i)).comp ((toLevels P).hom.app i).hom.toRingHom =
      ((toLevels Q).hom.app i).hom.toRingHom.comp (siteMap p i) := by
  let e := (toLevels Q).app i
  exact RingHom.ext fun x ↦ (congrArg
    (fun f ↦ Cris.Hom.hom f (atLevel(i) (((toLevels P).hom.app i).hom x))) e.inv_hom_id).symm

/-- The comparison also intertwines the two changes on forms. -/
theorem siteForms_toLevels (i : Idx) :
    (D S).map ((toLevels P).hom.app i) ≫ (powerForms p).app i =
      (siteForms p).app i ≫ (JointForms.restrict c.σ).map ((D U).map ((toLevels Q).hom.app i)) :=
  forms_square c.σ ((toLevels P).hom.app i) ((toLevels Q).hom.app i)
    (siteMap_pd p i) (siteMap_base p i) ((power p (𝟙 i.1)).level_pd i.2.unop)
    ((power p (𝟙 i.1)).level_base i.2.unop) (siteMap_toLevels p i)

/-- The induced map on the closed quotient is the original pullback. -/
theorem siteMap_over (i : Idx) (x : (obj(P,i)).B) :
    (obj(Q,i)).augmentation (siteMap p i x) = c.closed ((obj(P,i)).augmentation x) := by
  let u := (toLevels P).hom.app i
  let v := (toLevels Q).inv.app i
  exact (AlgHom.congr_fun v.over (atLevel(i) (u.hom x))).trans
    (((power p (𝟙 i.1)).level_over i.2.unop (u.hom x)).trans
      (congrArg c.closed (AlgHom.congr_fun u.over x)))

/-- Read the unique slot after identifying the actual site object with its tensor envelope. -/
@[expose] def readZero (P : CrystalPresentation S) (k : ℕᵒᵖ) :
    obj(P,(⦋0⦌, k)) ⟶ P.fiber k.unop :=
  (toLevels P).hom.app (⦋0⦌, k) ≫ readSlot P k

/-- The change on the actual zero-simplex agrees with the one-block PD map. -/
theorem siteMap_zero (k : ℕᵒᵖ) :
    (p.level k.unop).comp (readZero P k).hom.toRingHom =
      (readZero Q k).hom.toRingHom.comp (siteMap p (⦋0⦌, k)) := by
  let u := (toLevels P).hom.app (⦋0⦌, k)
  exact RingHom.ext fun x ↦ (RingHom.congr_fun (oneSlot p k) (u.hom x)).trans
    (congrArg (readSlot Q k).hom (RingHom.congr_fun (siteMap_toLevels p (⦋0⦌, k)) x))

/-- The zero-simplex comparison on complexes is natural over a changing PD base. -/
theorem siteForms_zero (k : ℕᵒᵖ) :
    (D S).map (readZero P k) ≫ p.levels.app k =
      (siteForms p).app (⦋0⦌, k) ≫ (JointForms.restrict c.σ).map ((D U).map (readZero Q k)) :=
  forms_square c.σ (readZero P k) (readZero Q k) (siteMap_pd p _) (siteMap_base p _)
    (p.level_pd k.unop) (p.level_base k.unop) (siteMap_zero p k)

section Laws

variable {E : DividedPowerRing.{u}} {V : CrisBase E} [Algebra.FiniteType E V.R]
  {T : CrystalPresentation V} {d : BaseMap U V} {b : BaseMap S V}

/-- A change fixing the original presentation fixes the actual site rings. -/
theorem siteMap_id {c₀ : BaseMap S S} (p₀ : Change c₀ P P)
    (h : ∀ x, p₀.hom x = x) (i : Idx) : siteMap p₀ i = RingHom.id _ := by
  let e := (toLevels P).app i
  have hl := level_id (power p₀ (𝟙 i.1)) (RingHom.congr_fun (power_id p₀ h i.1)) i.2.unop
  exact RingHom.ext fun x ↦ (congrArg e.inv.hom (RingHom.congr_fun hl (e.hom.hom x))).trans
    (congrArg (fun f ↦ Cris.Hom.hom f x) e.hom_inv_id)

/-- The actual PD ring maps compose over successive changes of base. -/
theorem siteMap_comp (v : Change d Q T) (w : Change b P T)
    (h : ∀ x, v.hom (p.hom x) = w.hom x) (i : Idx) :
    (siteMap v i).comp (siteMap p i) = siteMap w i := by
  have hp := power_comp p v w h (𝟙 i.1) (𝟙 i.1)
  rw [Category.id_comp] at hp
  have hl := level_comp (power p (𝟙 i.1)) (power v (𝟙 i.1)) (power w (𝟙 i.1))
    (RingHom.congr_fun hp) i.2.unop
  let u := ((toLevels T).inv.app i).hom
  exact RingHom.ext fun x ↦ (congrArg (u.toRingHom.comp ((power v (𝟙 i.1)).level i.2.unop))
    (RingHom.congr_fun (siteMap_toLevels p i) x).symm).trans
    (congrArg u (RingHom.congr_fun hl (((toLevels P).hom.app i).hom x)))

/-- Identity on every degree, expressed on elements to avoid transports
between scalar restrictions along equal ring maps. -/
theorem siteForms_id {c₀ : BaseMap S S} (p₀ : Change c₀ P P)
    (h : ∀ x, p₀.hom x = x) (i : Idx) (k : ℕ) (x : ((D S).obj (obj(P,i))).X k) :
    ((siteForms p₀).app i).f k x = x := by
  refine DFunLike.congr_fun (Slot.word_ext (structureCrystal S) (obj(P,i)) k
    (f := (((siteForms p₀).app i).f k).hom.toAddMonoidHom)
    (g := AddMonoidHom.id _) ?_) x
  intro m w
  exact (siteForms_word p₀ i m w).trans
    (congrArg₂ (word (obj(P,i))) (RingHom.congr_fun (siteMap_id p₀ h i) m)
      (funext fun l ↦ RingHom.congr_fun (siteMap_id p₀ h i) (w l)))

/-- Composition on all forms, including sums of words. -/
theorem siteForms_comp (v : Change d Q T) (w : Change b P T)
    (h : ∀ x, v.hom (p.hom x) = w.hom x) (i : Idx) (k : ℕ)
    (x : ((D S).obj (obj(P,i))).X k) :
    ((siteForms v).app i).f k (((siteForms p).app i).f k x) =
      ((siteForms w).app i).f k x := by
  refine DFunLike.congr_fun (Slot.word_ext (structureCrystal S) (obj(P,i)) k
    (f := (((siteForms v).app i).f k).hom.toAddMonoidHom.comp
      (((siteForms p).app i).f k).hom.toAddMonoidHom)
    (g := (((siteForms w).app i).f k).hom.toAddMonoidHom) ?_) x
  intro m z
  have he := RingHom.congr_fun (siteMap_comp p v w h i)
  exact (congrArg (((siteForms v).app i).f k) (siteForms_word p i m z)).trans
    ((siteForms_word v i _ _).trans ((congrArg₂ (word (obj(T,i))) (he m)
      (funext fun l ↦ he (z l))).trans (siteForms_word w i m z).symm))

end Laws
end Masullo.PartII.Chapter3.EtaleMixed.PolynomialChange
