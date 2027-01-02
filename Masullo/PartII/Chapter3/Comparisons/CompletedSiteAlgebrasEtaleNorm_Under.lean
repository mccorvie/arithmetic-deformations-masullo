module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Cochains
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsPassage

/-!
# Cochains on the strings under a chart

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). Let `G` be a diagram of modules on
`C × Δ`. For an object `c` of `C` consider the cochains on the strings `i₀ → ⋯ → iₙ` of `C × Δ`
together with a map from `c` to the first component of `i₀`, with values in `G(iₙ)`. They form a
cosimplicial diagram on `C`, whose limit is the cosimplicial module of cochains on strings. The last
vertices of the simplices of a string give a map `[n] → aₙ`, and so a map from `G(c, [n])` to
these cochains (`toUnder`), natural in `c` and in `n`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open StringCobar PrimewiseComparisonUncompleted
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {C : Type (u + 1)} [Category.{u} C]

/-- The last vertices of the simplices of a string, moved to the last simplex. -/
@[expose] def lastVertices {n : ℕ} (σ : Fin (n + 1) ⥤ C × SimplexCategory) :
    ⦋n⦌ ⟶ (σ.obj (Fin.last n)).2 :=
  SimplexCategory.Hom.mk
    { toFun := fun i => (σ.map (homOfLE (Fin.le_last i))).2.toOrderHom (Fin.last _)
      monotone' := fun i j h => by
        have e : σ.map (homOfLE (Fin.le_last i)) =
            σ.map (homOfLE h) ≫ σ.map (homOfLE (Fin.le_last j)) := by
          rw [← σ.map_comp]
          rfl
        have e' := congrArg (fun q => q.2.toOrderHom (Fin.last _)) e
        refine (le_of_eq e').trans ?_
        exact (σ.map (homOfLE (Fin.le_last j))).2.toOrderHom.monotone (Fin.le_last _) }

theorem lastVertices_apply {n : ℕ} (σ : Fin (n + 1) ⥤ C × SimplexCategory) (i : Fin (n + 1)) :
    (lastVertices σ).toOrderHom i =
      (σ.map (homOfLE (Fin.le_last i))).2.toOrderHom (Fin.last _) := by rfl

/-- The last vertices of a string obtained from another one by a map of simplices. -/
theorem lastVertices_map {m n : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (σ : Fin (n + 1) ⥤ C × SimplexCategory) :
    θ ≫ lastVertices σ = lastVertices (θ.toOrderHom.monotone.functor ⋙ σ) ≫
      (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m))))).2 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  have h : σ.map (homOfLE (Fin.le_last (θ.toOrderHom i))) =
      σ.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last i))) ≫
        σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m)))) := by
    rw [← σ.map_comp]
    rfl
  exact congrArg (fun q => q.2.toOrderHom (Fin.last _)) h

variable (G : C × SimplexCategory ⥤ ModuleCat.{u + 1} A)

/-- The families on strings `i₀ → ⋯ → iₙ` with a map from `c` to the first component of `i₀`, with
values in `G(iₙ)`, as a diagram in `c`. -/
@[expose] def underObj (n : ℕ) : C ⥤ ModuleCat.{u + 1} A :=
  coRep (S := Fin (n + 1) ⥤ C × SimplexCategory) (fun σ => (σ.obj 0).1)
    (fun σ => G.obj (σ.obj (Fin.last n)))

/-- The value of a family at a string under `c`. -/
@[expose] def underEv {n : ℕ} {c : C} (σ : Fin (n + 1) ⥤ C × SimplexCategory)
    (g : c ⟶ (σ.obj 0).1) :
    (underObj G n).obj c →ₗ[A] G.obj (σ.obj (Fin.last n)) :=
  evₗ (j := fun σ : Fin (n + 1) ⥤ C × SimplexCategory => (σ.obj 0).1) σ g

variable {G} in
theorem underObj_ext {n : ℕ} {c : C} {x y : (underObj G n).obj c}
    (H : ∀ σ g, underEv G σ g x = underEv G σ g y) : x = y := coRep_ext H

theorem underEv_map {n : ℕ} {c c' : C} (h : c ⟶ c') (x : (underObj G n).obj c)
    (σ : Fin (n + 1) ⥤ C × SimplexCategory) (g : c' ⟶ (σ.obj 0).1) :
    underEv G σ g (((underObj G n).map h).hom x) = underEv G σ (h ≫ g) x := by rfl

/-- The cosimplicial structure on families, at one object. -/
@[expose] def underMapApp {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (c : C) :
    (underObj G m).obj c →ₗ[A] (underObj G n).obj c :=
  LinearMap.pi fun σ => LinearMap.pi fun g =>
    (G.map (σ.map (homOfLE (Fin.le_last (θ (Fin.last m)))))).hom.comp
      (underEv G (θ.monotone.functor ⋙ σ) (g ≫ (σ.map (homOfLE (Fin.zero_le (θ 0)))).1))

theorem underEv_mapApp {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) {c : C}
    (x : (underObj G m).obj c) (σ : Fin (n + 1) ⥤ C × SimplexCategory) (g : c ⟶ (σ.obj 0).1) :
    underEv G σ g (underMapApp G θ c x) =
      (G.map (σ.map (homOfLE (Fin.le_last (θ (Fin.last m)))))).hom
        (underEv G (θ.monotone.functor ⋙ σ)
          (g ≫ (σ.map (homOfLE (Fin.zero_le (θ 0)))).1) x) := by rfl

/-- The cosimplicial structure on families. -/
@[expose] def underMap {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) :
    underObj G m ⟶ underObj G n where
  app c := ModuleCat.ofHom (underMapApp G θ c)
  naturality c c' h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => underObj_ext fun σ g => ?_)
    change underEv G σ g (underMapApp G θ c' (((underObj G m).map h).hom x)) =
      underEv G σ (h ≫ g) (underMapApp G θ c x)
    rw [underEv_mapApp, underEv_mapApp, underEv_map, Category.assoc]

/-- The cochains on strings under the objects of `C`, as a cosimplicial diagram on `C`. -/
@[expose] def underCosimp : CosimplicialObject (C ⥤ ModuleCat.{u + 1} A) where
  obj a := underObj G a.len
  map θ := underMap G θ.toOrderHom
  map_id a := by
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
      underObj_ext fun σ g => ?_))
    change (G.map (σ.map (𝟙 (Fin.last a.len)))).hom
      (underEv G σ (g ≫ (σ.map (𝟙 (0 : Fin (a.len + 1)))).1) x) = underEv G σ g x
    rw [σ.map_id, σ.map_id, G.map_id]
    exact congrArg (fun t => underEv G σ t x) (Category.comp_id g)
  map_comp {a b d} θ η := by
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
      underObj_ext fun σ g => ?_))
    let i := θ.toOrderHom (Fin.last a.len)
    let j := homOfLE (Fin.le_last (η.toOrderHom (Fin.last b.len)))
    let r := η.toOrderHom.monotone.functor.map (homOfLE (Fin.le_last i))
    let s := homOfLE (Fin.zero_le (η.toOrderHom 0))
    let t := η.toOrderHom.monotone.functor.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
    let y := underEv G (c := c) ((θ ≫ η).toOrderHom.monotone.functor ⋙ σ)
    change (G.map (σ.map (r ≫ j))).hom (y (g ≫ (σ.map (s ≫ t)).1) x) =
      (G.map (σ.map j)).hom ((G.map (σ.map r)).hom (y ((g ≫ (σ.map s).1) ≫ (σ.map t).1) x))
    rw [σ.map_comp, σ.map_comp, G.map_comp]
    exact congrArg (fun q => (G.map (σ.map j)).hom ((G.map (σ.map r)).hom (y q x)))
      (Category.assoc _ _ _).symm

/-- The value of `G` at `(c, [n])`, moved along the last vertices of the strings under `c`. -/
@[expose] def toUnderApp (n : ℕ) (c : C) : G.obj (c, ⦋n⦌) →ₗ[A] (underObj G n).obj c :=
  LinearMap.pi fun σ => LinearMap.pi fun g =>
    (G.map (X := (c, ⦋n⦌)) (Y := σ.obj (Fin.last n))
      (g ≫ (σ.map (homOfLE (Fin.zero_le (Fin.last n)))).1, lastVertices σ)).hom

theorem underEv_toUnderApp (n : ℕ) (c : C) (x : G.obj (c, ⦋n⦌))
    (σ : Fin (n + 1) ⥤ C × SimplexCategory)
    (g : c ⟶ (σ.obj 0).1) : underEv G σ g (toUnderApp G n c x) =
      (G.map (X := (c, ⦋n⦌)) (Y := σ.obj (Fin.last n))
        (g ≫ (σ.map (homOfLE (Fin.zero_le (Fin.last n)))).1, lastVertices σ)).hom x := by rfl

private theorem map_eq {i j k j' : C × SimplexCategory} {f : i ⟶ j} {g : j ⟶ k}
    {f' : i ⟶ j'} {g' : j' ⟶ k}
    (h₁ : f.1 ≫ g.1 = f'.1 ≫ g'.1) (h₂ : f.2 ≫ g.2 = f'.2 ≫ g'.2) (x : G.obj i) :
    (G.map g).hom ((G.map f).hom x) = (G.map g').hom ((G.map f').hom x) := by
  have h : f ≫ g = f' ≫ g' := Prod.ext h₁ h₂
  exact ConcreteCategory.congr_hom ((G.map_comp f g).symm.trans
    ((congrArg G.map h).trans (G.map_comp f' g'))) x

private theorem paste_four {D : Type*} [Category* D] {v w x y z : D} (a : v ⟶ w) (b : w ⟶ x)
    (c : x ⟶ y) (d : y ⟶ z) : a ≫ b ≫ c ≫ d = ((a ≫ b) ≫ c) ≫ d := by
  rw [Category.assoc, Category.assoc]

/-- The comparison of `G(c, [n])` with the cochains on strings under `c`, natural in the chart and
in the simplicial degree. -/
@[expose] def toUnder : (Functor.curry.obj G).flip ⟶ underCosimp G where
  app a :=
    { app := fun c => ModuleCat.ofHom (toUnderApp G a.len c)
      naturality := fun c c' h => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => underObj_ext fun σ g => ?_)
        have e : (show ((c, a) : C × SimplexCategory) ⟶ (c', a) from (h, 𝟙 a)) ≫
            (show ((c', a) : C × SimplexCategory) ⟶ σ.obj (Fin.last a.len) from
              (g ≫ (σ.map (homOfLE (Fin.zero_le (Fin.last a.len)))).1, lastVertices σ)) =
            ((h ≫ g) ≫ (σ.map (homOfLE (Fin.zero_le (Fin.last a.len)))).1, lastVertices σ) :=
          Prod.ext (Category.assoc _ _ _).symm (Category.id_comp _)
        exact ConcreteCategory.congr_hom ((G.map_comp _ _).symm.trans (congrArg G.map e)) x }
  naturality a b θ := by
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
      underObj_ext fun σ g => ?_))
    refine map_eq G (f := (show ((c, a) : C × SimplexCategory) ⟶ (c, b) from (𝟙 c, θ))) ?_
      (lastVertices_map θ σ) x
    refine (Category.id_comp _).trans ?_
    have h : σ.map (homOfLE (Fin.zero_le (Fin.last b.len))) =
        σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
          σ.map (homOfLE (θ.toOrderHom.monotone (Fin.zero_le (Fin.last a.len)))) ≫
            σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len)))) := by
      rw [← σ.map_comp, ← σ.map_comp]
      rfl
    refine (congrArg (fun q => g ≫ q.1) h).trans ?_
    exact paste_four g _ _ _

section Limit

/-- A cochain on strings, as a constant family on the strings under `c`. -/
@[expose] def underLeg (c : C) :
    chartStrings G ⟶ underCosimp G ⋙ (evaluation C (ModuleCat.{u + 1} A)).obj c where
  app a := ModuleCat.ofHom (Y := (underObj G a.len).obj c)
    { toFun := fun x σ _ => x σ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- The cochains on strings with the constant families. -/
@[expose] def underCone (n : ℕ) : Cone (underObj G n) where
  pt := (chartStrings G).obj ⦋n⦌
  π :=
    { app := fun c => (underLeg G c).app ⦋n⦌
      naturality := fun _ _ _ => rfl }

/-- The cochains on strings are the limit of the cochains on strings under the objects of `C`. -/
@[expose] def underConeIsLimit (n : ℕ) : IsLimit (underCone G n) where
  lift s := ModuleCat.ofHom (Y := (chartStrings G).obj ⦋n⦌)
    { toFun := fun a σ => underEv G σ (𝟙 _) ((s.π.app (σ.obj 0).1).hom a)
      map_add' := fun a b => funext fun σ => by
        rw [map_add, map_add]
        rfl
      map_smul' := fun a b => funext fun σ => by
        rw [map_smul, map_smul]
        rfl }
  fac s c := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => underObj_ext fun σ g => ?_)
    have h := (congrArg (fun z : s.pt ⟶ _ => underEv G σ (𝟙 (σ.obj 0).1) (z.hom a)) (s.w g)).symm
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · exact congrArg (fun h => underEv G σ h ((s.π.app c).hom a)) (Category.comp_id g)
  uniq s m hm := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun σ => ?_)
    exact congrArg (fun z : s.pt ⟶ _ => underEv G σ (𝟙 (σ.obj 0).1) (z.hom a)) (hm (σ.obj 0).1)

end Limit

section Change
variable {G} {D : C × SimplexCategory ⥤ ModuleCat.{u + 1} A} (t : G ⟶ D)

/-- Functoriality in the diagram `G`. -/
@[expose] def underChange : underCosimp G ⟶ underCosimp D where
  app a :=
    { app := fun c => ModuleCat.ofHom (X := (underObj G a.len).obj c)
        (Y := (underObj D a.len).obj c)
        { toFun := fun x σ g => (t.app _).hom (x σ g)
          map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
          map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul _ _ _ }
      naturality := fun _ _ _ => rfl }
  naturality i j θ := by
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
      funext fun σ => funext fun g => ?_))
    exact ConcreteCategory.congr_hom (t.naturality
      (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last i.len)))))) _

/-- A map of diagrams, at every object and in every simplicial degree. -/
@[expose] def flipMap : (Functor.curry.obj G).flip ⟶ (Functor.curry.obj D).flip :=
  { app := fun a =>
      { app := fun c => t.app (c, a)
        naturality := fun _ _ _ => t.naturality _ }
    naturality := fun _ _ _ => NatTrans.ext (funext fun _ => t.naturality _) }

/-- The comparison with cochains on strings under the charts is natural in the diagram. -/
theorem toUnder_natural : toUnder G ≫ underChange t = flipMap t ≫ toUnder D := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun c => ModuleCat.hom_ext
    (LinearMap.ext fun x => underObj_ext fun σ g => ?_)))
  exact ConcreteCategory.congr_hom (t.naturality _) x

/-- The constant families are natural in the diagram. -/
theorem underLeg_natural (c : C) : stringMap t ≫ underLeg D c =
    underLeg G c ≫ Functor.whiskerRight (underChange t) ((evaluation C _).obj c) := by rfl

end Change

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
