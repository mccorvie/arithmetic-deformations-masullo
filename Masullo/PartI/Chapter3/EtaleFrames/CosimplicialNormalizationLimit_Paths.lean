module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Diagram
public import Mathlib.CategoryTheory.Elements

/-!
# The total complex of a simplex, as a functor

A simplex of the differential graded nerve is a coherent diagram on a finite ordinal. Its total
complex is a functor on the category of simplices of the nerve, with values in complexes and
strict maps.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve
open CochainComplex CochainComplex.HomComplex

namespace Masullo.Complete.EInfinity.Holim

variable (R : Type) [CommRing R]

/-- The simplices of the differential graded nerve of the K-injective complexes. -/
abbrev Cell : Type 1 := (dgNerve R (KInj R)).Elements

variable {R}

section Carry

/-- Transport of elements along an equality of complexes. -/
@[expose] def carry {X Y : KInj R} (e : X = Y) (d : ℤ) : X.obj.X d →ₗ[R] Y.obj.X d :=
  e ▸ LinearMap.id

theorem carry_rfl {X : KInj R} (e : X = X) (d : ℤ) (x : X.obj.X d) : carry e d x = x := rfl

theorem carry_carry {X Y Z : KInj R} (e : X = Y) (e' : Y = Z) (d : ℤ) (x : X.obj.X d) :
    carry e' d (carry e d x) = carry (e.trans e') d x := by
  subst e e'
  rfl

theorem carry_heq {X Y : KInj R} (e : X = Y) (d : ℤ) (x : X.obj.X d) : carry e d x ≍ x := by
  subst e
  rfl

end Carry

namespace Diagram

variable {J : Type} [Category.{0} J]

theorem coh_heq {n : ℕ} {x y : Simplex R (KInj R) n} (h : x = y) (i j : Fin (n + 1))
    (S : Finset (Fin (n + 1))) (d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    x.coh i j S d hij hS hd ≍ y.coh i j S d hij hS hd := by
  subst h
  rfl

theorem comap_ofSimplex {m n : ℕ} (x : Simplex R (KInj R) n) (α : Fin (m + 1) →o Fin (n + 1)) :
    (ofSimplex x).comap α.monotone.functor = ofSimplex (x.map α) := by
  have h : ∀ {k : ℕ} (κ : ComposableArrows (Fin (m + 1)) k),
      ((ofSimplex x).comap α.monotone.functor).coh κ = (ofSimplex (x.map α)).coh κ := by
    intro k κ
    have e : (x.map α).map (vertices κ) = x.map (α.comp (vertices κ)) := x.map_map α (vertices κ)
    refine Eq.trans (x.map_coh (α.comp (vertices κ))).symm (Eq.trans ?_
      ((x.map α).map_coh (vertices κ)))
    funext i j S d hij hS hd
    exact eq_of_heq (coh_heq e.symm i j S d hij hS hd)
  unfold comap ofSimplex
  congr 1
  funext k κ
  exact h κ

theorem lim_eqToHom {D D' : Diagram R J} (h : D = D') (m : ℤ) (c : D.system.total m)
    {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ) :
    (((eqToHom (congrArg (fun D : Diagram R J ↦ D.system.lim) h)).f m).hom c :
        D'.system.total m).val k κ j S d =
      carry (congrArg (fun D : Diagram R J ↦ D.X (κ.obj j)) h) d (c.val k κ j S d) := by
  subst h
  rfl

end Diagram

namespace Cell

/-- The simplex of a cell. -/
abbrev simplex (p : Cell R) : Simplex R (KInj R) p.obj.unop.len := p.val

/-- The map of vertices of a morphism of cells. -/
abbrev vert {p q : Cell R} (f : p ⟶ q) :
    Fin (q.obj.unop.len + 1) →o Fin (p.obj.unop.len + 1) := f.hom.unop.toOrderHom

theorem simplex_map {p q : Cell R} (f : p ⟶ q) : p.simplex.map (vert f) = q.simplex := f.map_val

theorem obj_eq {p q : Cell R} (f : p ⟶ q) (i : Fin (q.obj.unop.len + 1)) :
    p.simplex.obj (vert f i) = q.simplex.obj i :=
  congrArg (fun x : Simplex R (KInj R) q.obj.unop.len ↦ x.obj i) (simplex_map f)

/-- The coherent diagram of a cell. -/
abbrev diagram (p : Cell R) : Diagram R (Fin (p.obj.unop.len + 1)) := .ofSimplex p.simplex

theorem diagram_eq {p q : Cell R} (f : p ⟶ q) :
    p.diagram.comap (vert f).monotone.functor = q.diagram :=
  (Diagram.comap_ofSimplex p.simplex (vert f)).trans (congrArg Diagram.ofSimplex (simplex_map f))

/-- The map of total complexes of a morphism of cells. -/
@[expose] def pathMap {p q : Cell R} (f : p ⟶ q) : p.diagram.system.lim ⟶ q.diagram.system.lim :=
  p.diagram.system.restrict (vert f).monotone.functor ≫
    eqToHom (congrArg (fun D : Diagram R _ ↦ D.system.lim) (diagram_eq f))

theorem pathMap_val {p q : Cell R} (f : p ⟶ q) (m : ℤ) (c : p.diagram.system.total m)
    {k : ℕ} (κ : ComposableArrows (Fin (q.obj.unop.len + 1)) k) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (d : ℤ) :
    (((pathMap f).f m).hom c : q.diagram.system.total m).val k κ j S d =
      carry (obj_eq f (κ.obj j)) d (c.val k (κ ⋙ (vert f).monotone.functor) j S d) :=
  Diagram.lim_eqToHom (diagram_eq f) m _ κ j S d

/-- The total complex of a cell, a functor on the category of cells. -/
@[expose] def path : Cell R ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj p := p.diagram.system.lim
  map f := pathMap f
  map_id p := by
    ext m c
    refine System.total_ext _ fun k κ j S d _ _ ↦ ?_
    exact pathMap_val (𝟙 p) m c κ j S d
  map_comp {p q r} f g := by
    ext m c
    refine System.total_ext _ fun k κ j S d _ _ ↦ ?_
    refine (pathMap_val (f ≫ g) m c κ j S d).trans (Eq.symm ?_)
    refine (pathMap_val g m _ κ j S d).trans ?_
    refine (congrArg _ (pathMap_val f m c (κ ⋙ (vert g).monotone.functor) j S d)).trans ?_
    exact carry_carry _ _ _ _

end Cell

end Masullo.Complete.EInfinity.Holim
