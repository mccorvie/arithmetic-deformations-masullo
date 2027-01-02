module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_ArrowDescent

/-!
# Triangles of coherent diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. Represent a composite and both its
factors by a single diagram, retaining all three faces.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorDescent.Strings

open CategoryTheory SSet SSet.HomotopyCategory
open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable {K Q : SSet.{1}} {F G H : K ⟶ Q}

section

private theorem split_simplex {X : SSet.{1}} (t : X _⦋2⦌) :
    ∃ (x y z : X _⦋0⦌) (a : Edge x y) (b : Edge y z) (d : Edge x z)
      (w : Edge.CompStruct a b d), w.simplex = t := by
  let a := Edge.mk' (X.δ 2 t)
  let b := Edge.mk' (X.δ 0 t)
  have h : X.δ 1 (X.δ 0 t) = X.δ 0 (X.δ 2 t) :=
    congrArg (fun f : X _⦋2⦌ ⟶ X _⦋0⦌ => f t)
      (X.δ_comp_δ (i := 0) (j := 1) (by decide)).symm
  let d : Edge (X.δ 1 (X.δ 2 t)) (X.δ 0 (X.δ 0 t)) :=
    Edge.mk (X.δ 1 t)
      (congrArg (fun f : X _⦋2⦌ ⟶ X _⦋0⦌ => f t) (X.δ_comp_δ_self (i := 1)))
      (congrArg (fun f : X _⦋2⦌ ⟶ X _⦋0⦌ => f t) (X.δ_comp_δ_self (i := 0)).symm)
  exact ⟨_, _, _, a, b.ofEq h rfl, d, ⟨t, rfl, rfl, rfl⟩, rfl⟩

private theorem composition_simplex {X : SSet.{1}} [Quasicategory X] {x y z : X _⦋0⦌}
    {a : Edge x y} {b : Edge y z} {d : Edge x z}
    (h : homMk a ≫ homMk b = homMk d) : Nonempty (Edge.CompStruct a b d) := by
  have w := a.compStruct b
  obtain ⟨v⟩ := (homMk_eq_homMk_iff _ _).mp ((homMk_comp_homMk w).symm.trans h)
  exact ⟨.ofTruncated (Truncated.Edge.assoc (Edge.CompStruct.idComp a).toTruncated
    w.toTruncated v.toTruncated)⟩

end

/-- A triangle of diagrams, viewed as one diagram of triangles. -/
@[expose] def triangles (s : ((ihom K).obj Q) _⦋2⦌) : K ⟶ (ihom Δ[2]).obj Q :=
  ihomSwapEquiv K Δ[2] Q (SSet.yonedaEquiv.symm s)

theorem triangles_face (s : ((ihom K).obj Q) _⦋2⦌) (i : Fin 3)
    (e : Edge pt(F) pt(G)) (hi : ((ihom K).obj Q).δ i s = e.edge) :
    triangles s ≫ (pre (stdSimplex.δ i)).app Q = arrows e := by
  rw [triangles, ← ihomSwapEquiv_comp]
  change ihomSwapEquiv K Δ[1] Q
    (SSet.stdSimplex.map (SimplexCategory.δ i) ≫ SSet.yonedaEquiv.symm s) = _
  rw [yonedaEquiv_symm_naturality_left]
  change ihomSwapEquiv _ _ _ (SSet.yonedaEquiv.symm (((ihom K).obj Q).δ i s)) = _
  rw [hi, ihomSwapEquiv_apply, arrows, ihomEdgeEquiv_apply_h]

theorem triangles_surjective (u : K ⟶ (ihom Δ[2]).obj Q) :
    ∃ (A B C : K ⟶ Q) (a : Edge pt(A) pt(B)) (b : Edge pt(B) pt(C))
      (d : Edge pt(A) pt(C)) (w : Edge.CompStruct a b d), triangles w.simplex = u := by
  obtain ⟨y, rfl⟩ := (ihomSwapEquiv K Δ[2] Q).surjective u
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective y
  obtain ⟨x, y, z, a, b, d, w, hw⟩ := split_simplex s
  obtain ⟨A, rfl⟩ := (ihomObj₀Equiv K Q).symm.surjective x
  obtain ⟨B, rfl⟩ := (ihomObj₀Equiv K Q).symm.surjective y
  obtain ⟨C, rfl⟩ := (ihomObj₀Equiv K Q).symm.surjective z
  exact ⟨A, B, C, a, b, d, w, congrArg triangles hw⟩

section

private theorem triangle_vertex (s : ((ihom K).obj Q) _⦋2⦌) (i : Fin 3)
    (e : Edge pt(F) pt(G)) (hi : ((ihom K).obj Q).δ i s = e.edge) (j : Fin 2) :
    triangles s ≫ evalAt ((stdSimplex.δ i).app _ (stdSimplex.obj₀Equiv.symm j)) Q =
      arrows e ≫ evalAt (stdSimplex.obj₀Equiv.symm j) Q := by
  rw [← triangles_face s i e hi, triangles, ← ihomSwapEquiv_comp,
    ihomSwapEquiv_evalAt, ihomSwapEquiv_evalAt]
  rfl

variable {C D : Type 1} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)
variable [Quasicategory Q] {A B T : nerve C ⟶ Q}

private theorem triangles_invert {a : Edge pt(A) pt(B)} {b : Edge pt(B) pt(T)}
    {d : Edge pt(A) pt(T)} (w : Edge.CompStruct a b d)
    (hA : Inverts P A) (hB : Inverts P B) (hT : Inverts P T) :
    Inverts P (triangles w.simplex) := by
  intro x y f hf
  apply (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr
  intro v
  have transfer {J : nerve C ⟶ Q} (hJ : Inverts P J) (k : (Δ[2] : SSet.{1}) _⦋0⦌)
      (hk : triangles w.simplex ≫ evalAt k Q = J) :
      (((nerve.edgeMk f).map (triangles w.simplex)).map (evalAt k Q)).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq (e' := (nerve.edgeMk f).map J)
      (congrArg (fun l => l.app (op ⦋1⦌) (nerve.edgeMk f).edge) hk)).mpr (hJ f hf)
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i
  · exact transfer hA _ ((triangle_vertex _ 2 a w.d₂ 0).trans (arrows_source a))
  · exact transfer hB _ ((triangle_vertex _ 2 a w.d₂ 1).trans (arrows_target a))
  · exact transfer hT _ ((triangle_vertex _ 0 b w.d₀ 1).trans (arrows_target b))

end

variable {C D : Type 1} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)
variable {A B T : nerve C ⟶ Q}

theorem face_along {s : ((ihom (nerve C)).obj Q) _⦋2⦌}
    {t : ((ihom (nerve D)).obj Q) _⦋2⦌}
    (h : Equivalent _ (triangles s) (nerveMap P ≫ triangles t))
    (i : Fin 3) {U V : nerve D ⟶ Q} (a : Edge pt(A) pt(B)) (b : Edge pt(U) pt(V))
    (ha : ((ihom (nerve C)).obj Q).δ i s = a.edge)
    (hb : ((ihom (nerve D)).obj Q).δ i t = b.edge) :
    Equivalent _ (arrows a) (nerveMap P ≫ arrows b) := by
  rw [← triangles_face s i a ha, ← triangles_face t i b hb, ← Category.assoc]
  obtain ⟨m, hm⟩ := h
  let f := (pre (stdSimplex.δ i)).app Q
  have e (F : nerve C ⟶ (ihom Δ[2]).obj Q) :
      ((ihom (nerve C)).map f).app _ pt(F) = pt(F ≫ f) :=
    (Equiv.eq_symm_apply _).mpr (by rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply])
  exact ⟨(m.map ((ihom _).map f)).ofEq (e _) (e _),
    (Edge.isEquivalence_ofEq_iff _ _).mpr (hm.map _)⟩

/-- Descend a prescribed triangle as a single family, retaining a common
equivalence of diagrams for all three edges. -/
theorem descend_triangle [Quasicategory Q] (hc : ∀ n : ℕ, Nonempty (Contraction P n))
    (a : Edge pt(A) pt(B)) (b : Edge pt(B) pt(T)) (d : Edge pt(A) pt(T))
    (h : homMk a ≫ homMk b = homMk d)
    (hA : Inverts P A) (hB : Inverts P B) (hT : Inverts P T) :
    ∃ (U V W : nerve D ⟶ Q) (l : Edge pt(U) pt(V)) (r : Edge pt(V) pt(W))
      (m : Edge pt(U) pt(W)) (s : Edge.CompStruct a b d) (t : Edge.CompStruct l r m),
      Equivalent _ (triangles s.simplex) (nerveMap P ≫ triangles t.simplex) := by
  obtain ⟨s⟩ := composition_simplex h
  obtain ⟨u, hu⟩ := descend_relative P _ (triangles_invert P s hA hB hT) hc
  obtain ⟨U, V, W, l, r, m, t, rfl⟩ := triangles_surjective u
  exact ⟨U, V, W, l, r, m, s, t, hu⟩

end Masullo.Complete.EInfinity.OperatorDescent.Strings
