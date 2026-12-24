module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Reduction
import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Filtered_Imports

/-! # Descent from finite sets of generators

For Complete III.4.4.1.1, p. 337. Flatness and the equations on points of
the reduced chart can be checked on a cofinal system of finite presentations.
-/

public section
noncomputable section
namespace Masullo.ADIII.HTPresentation

open CategoryTheory Limits SimplexCategory
open scoped Classical TensorProduct Simplicial

variable {O T R : Type} [CommRing O] [CommRing T] [Algebra O T]

private def carrier (T : Type) [CommRing T] : CommAlgCat.{0} T ⥤ Type :=
  (commAlgCatEquivUnder (CommRingCat.of T)).functor ⋙ Under.forget _ ⋙ forget CommRingCat

section Flat

variable {D : Finset R ⥤ CommAlgCat.{0} T} {c : Cocone D}

private theorem liftRelation (hc : IsColimit ((carrier T).mapCocone c))
    {ι : Type} [Fintype ι] (f : ι → T) (x : ι → c.pt) (r : T)
    (h : ∑ i, f i • x i = algebraMap T c.pt r) :
    ∃ (V : Finset R) (y : ι → D.obj V), (∀ i, (c.ι.app V).hom (y i) = x i) ∧
      ∑ i, f i • y i = algebraMap T (D.obj V) r := by
  have h₀ (i : ι) : ∃ (j : Finset R) (u : D.obj j), (c.ι.app j).hom u = x i :=
    Types.jointly_surjective_of_isColimit hc (x i)
  choose j u hu using h₀
  let U := Finset.univ.biUnion j
  let m (i : ι) : j i ⟶ U := homOfLE (Finset.subset_biUnion_of_mem j (Finset.mem_univ i))
  let w (i : ι) : D.obj U := (D.map (m i)).hom (u i)
  have hw (i : ι) : (c.ι.app U).hom (w i) = x i :=
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (c.w (m i))) _).trans (hu i)
  have he : (c.ι.app U).hom (∑ i, f i • w i) = (c.ι.app U).hom (algebraMap T (D.obj U) r) := by
    simp only [map_sum, map_smul, hw, h, AlgHom.commutes]
    rfl
  obtain ⟨V, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc (i := U)
    (∑ i, f i • w i : D.obj U) (algebraMap T (D.obj U) r)).mp he
  refine ⟨V, fun i => (D.map g).hom (w i), fun i => ?_, ?_⟩
  · exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (c.w g)) _).trans (hw i)
  · change (D.map g).hom (∑ i, f i • w i) = (D.map g).hom (algebraMap T (D.obj U) r) at hg
    simpa only [map_sum, map_smul, AlgHom.commutes] using hg

private theorem flatLimit (hc : IsColimit ((carrier T).mapCocone c))
    (hf : ∀ U, Module.FaithfullyFlat T (D.obj U)) : Module.FaithfullyFlat T c.pt := by
  refine (Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top T c.pt).mpr ⟨?_, ?_⟩
  · apply Module.Flat.of_forall_isTrivialRelation
    intro l f x h
    obtain ⟨U, y, hy, he⟩ := liftRelation hc f x 0 (h.trans (map_zero _).symm)
    rw [map_zero] at he
    have := hf U
    obtain ⟨k, a, z, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
      (f := f) (x := y) he
    refine ⟨k, a, fun j => (c.ι.app U).hom (z j), fun i => ?_, ha⟩
    simp only [← hy, hz, map_sum, map_smul]
  · intro I hI
    have hh : (1 : c.pt) ∈ I • Submodule.span T (Set.range (id : c.pt → c.pt)) := by
      rw [Set.range_id, Submodule.span_univ, hI]
      exact Submodule.mem_top
    obtain ⟨a, ha, he⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum I id _).mp hh
    have hs : ∑ i : a.support, a i.val • i.val = algebraMap T c.pt 1 := by
      rw [map_one]
      exact (Finset.sum_attach a.support (fun i => a i • i)).trans he
    obtain ⟨U, y, -, hy⟩ := liftRelation hc _ _ 1 hs
    rw [map_one] at hy
    have hm : (1 : D.obj U) ∈ I • (⊤ : Submodule T (D.obj U)) :=
      hy ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (ha i.val) Submodule.mem_top
    apply ((Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top T _).mp (hf U)).2 I
    rw [Ideal.smul_top_eq_map] at hm ⊢
    exact (Submodule.restrictScalars_eq_top_iff _ _ _).mpr ((Ideal.eq_top_iff_one _).mpr hm)

end Flat

section Reduction

variable {S : Type} [CommRing S] (f : S →+* O)

/-- Extension of a cosimplicial algebra map to the fibre. -/
@[expose] def reduceMap {X Y : SimplexCategory ⥤ CommAlgCat.{0} S} (u : X ⟶ Y) :
    reduce f X ⟶ reduce f Y :=
  let : Algebra S O := f.toAlgebra
  Functor.whiskerRight u (htAlgebraBaseChange S O)

/-- The scalar extension of a map acts on representatives by the original map. -/
theorem reduceMap_red {X Y : SimplexCategory ⥤ CommAlgCat.{0} S} (u : X ⟶ Y)
    (n : SimplexCategory) (x : X.obj n) :
    ((reduceMap f u).app n).hom (red f X n x) = red f Y n ((u.app n).hom x) := by
  let : Algebra S O := f.toAlgebra
  exact Algebra.TensorProduct.map_tmul (AlgHom.id O O) (u.app n).hom 1 x

variable [Algebra S O]

private def tensorHom (A : CommAlgCat.{0} S) (Z : CommAlgCat.{0} O) :
    letI : Algebra S Z := Algebra.compHom Z (algebraMap S O)
    ((htAlgebraBaseChange S O).obj A ⟶ Z) ≃ (A ⟶ CommAlgCat.of S Z) :=
  let : Algebra S Z := Algebra.compHom Z (algebraMap S O)
  have : IsScalarTower S O Z := .of_algebraMap_eq' rfl
  (ConcreteCategory.homEquiv (C := CommAlgCat O)
    (X := (htAlgebraBaseChange S O).obj A) (Y := Z)).trans
    ((Algebra.TensorProduct.liftEquivRight S O A Z).symm.trans
      (ConcreteCategory.homEquiv (C := CommAlgCat S)
        (X := A) (Y := CommAlgCat.of S Z)).symm)

private theorem tensorHom_comp {A B : CommAlgCat.{0} S} {Z : CommAlgCat.{0} O}
    (u : A ⟶ B) (g : (htAlgebraBaseChange S O).obj B ⟶ Z) :
    tensorHom A Z ((htAlgebraBaseChange S O).map u ≫ g) = u ≫ tensorHom B Z g := by
  apply CommAlgCat.hom_ext
  ext a
  change g.hom ((Algebra.TensorProduct.map (AlgHom.id O O) u.hom) (1 ⊗ₜ[S] a)) =
    g.hom (1 ⊗ₜ[S] u.hom a)
  exact congrArg g.hom (Algebra.TensorProduct.map_tmul _ _ _ _)

private theorem tensorColimit {J : Type} [SmallCategory J] {D : J ⥤ CommAlgCat.{0} S}
    {c : Cocone D} (hc : IsColimit c) :
    Nonempty (IsColimit ((htAlgebraBaseChange S O).mapCocone c)) := by
  let F := htAlgebraBaseChange S O
  let t (s : Cocone (D ⋙ F)) : Cocone D := {
    pt := let : Algebra S s.pt := Algebra.compHom s.pt (algebraMap S O)
          CommAlgCat.of S s.pt
    ι := {
      app := fun j => tensorHom (D.obj j) s.pt (s.ι.app j)
      naturality := fun i j u => by
        rw [← tensorHom_comp]
        exact (congrArg (tensorHom _ _) (s.w u)).trans (Category.comp_id _).symm } }
  refine ⟨{ desc := fun s => (tensorHom c.pt s.pt).symm (hc.desc (t s))
            fac := fun s j => ?_
            uniq := fun s m hm => ?_ }⟩
  · apply (tensorHom _ _).injective
    rw [Functor.mapCocone_ι_app, tensorHom_comp, Equiv.apply_symm_apply]
    exact hc.fac (t s) j
  · apply (tensorHom _ _).injective
    rw [Equiv.apply_symm_apply]
    refine hc.uniq (t s) _ fun j => ?_
    rw [← tensorHom_comp]
    exact congrArg (tensorHom _ _) (hm j)

end Reduction

section Points

variable {l : ℕ} {π : O} {d : ℕ → ℕ}

private theorem edge_map {X Y : SimplexCategory ⥤ CommAlgCat.{0} T}
    (u : X ⟶ Y) (x : Fin l → X.obj ⦋1⦌) (y : Fin l → Y.obj ⦋1⦌)
    (hx : ∀ i, (u.app ⦋1⦌).hom (x i) = y i) {n : ℕ} (j : Fin n) (i : Fin l) :
    (u.app ⦋n⦌).hom (edge X x j i) = edge Y y j i :=
  (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (u.naturality (mkOfSucc j))) (x i)).trans
    (congrArg (Y.map (mkOfSucc j)).hom (hx i))

private theorem framedLimit {D : Finset R ⥤ SimplexCategory ⥤ CommAlgCat.{0} T} (c : Cocone D)
    (hc : ∀ n, IsColimit (((evaluation _ _).obj n).mapCocone c))
    (x : ∀ U, Fin l → (D.obj U).obj ⦋1⦌) (y : Fin l → c.pt.obj ⦋1⦌)
    (hx : ∀ {U V} (u : U ⟶ V) i, ((D.map u).app ⦋1⦌).hom (x U i) = x V i)
    (hy : ∀ U i, ((c.ι.app U).app ⦋1⦌).hom (x U i) = y i)
    (h : ∀ U, Framed π d (D.obj U) (x U)) : Framed π d c.pt y := by
  intro C hC
  refine ⟨fun φ i => ?_, fun n f z hz => ?_⟩
  · rw [← hy ∅ i]
    exact (h ∅ C hC).1 ((c.ι.app ∅).app ⦋1⦌ ≫ φ) i
  let b (U : Finset R) (k : Fin (n+1)) := (c.ι.app U).app ⦋0⦌ ≫ f k
  have hp (U : Finset R) := (h U C hC).2 n (b U) z hz
  choose φ hφ hu using hp
  have hnat {U V : Finset R} (u : U ⟶ V) : (D.map u).app ⦋n⦌ ≫ φ V = φ U := by
    apply hu
    refine ⟨fun k => ?_, fun j i => ?_⟩
    · have he : (D.map u).app ⦋0⦌ ≫ (c.ι.app V).app ⦋0⦌ = (c.ι.app U).app ⦋0⦌ :=
        congrArg (fun w => w.app ⦋0⦌) (c.w u)
      rw [vertex, ← Category.assoc, NatTrans.naturality, Category.assoc, ← vertex,
        (hφ V).1]
      dsimp only [b]
      rw [← Category.assoc, he]
    · exact (congrArg (φ V).hom (edge_map (D.map u) _ _ (hx u) j i)).trans ((hφ V).2 j i)
  let s : Cocone (D ⋙ (evaluation _ _).obj ⦋n⦌) := {
    pt := C
    ι := {
      app := φ
      naturality := fun _ _ u => by
        exact (hnat u).trans (Category.comp_id _).symm } }
  let ψ := (hc ⦋n⦌).desc s
  have he (U : Finset R) : (c.ι.app U).app ⦋n⦌ ≫ ψ = φ U := (hc ⦋n⦌).fac s U
  refine ⟨ψ, ⟨fun k => ?_, fun j i => ?_⟩, ?_⟩
  · apply (hc ⦋0⦌).hom_ext
    intro U
    change (c.ι.app U).app ⦋0⦌ ≫ (vertex c.pt ⦋n⦌ k ≫ ψ) = (c.ι.app U).app ⦋0⦌ ≫ f k
    rw [vertex, ← Category.assoc]
    refine (congrArg (· ≫ ψ) ((c.ι.app U).naturality (const _ _ k)).symm).trans ?_
    rw [Category.assoc, he]
    exact (hφ U).1 k
  · refine (congrArg ψ.hom (edge_map (c.ι.app ∅) _ _ (hy ∅) j i).symm).trans ?_
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (he ∅)) _).trans ((hφ ∅).2 j i)
  · rintro θ ⟨hf, hw⟩
    apply (hc ⦋n⦌).hom_ext
    intro U
    change (c.ι.app U).app ⦋n⦌ ≫ θ = (c.ι.app U).app ⦋n⦌ ≫ ψ
    rw [he]
    apply hu
    refine ⟨fun k => ?_, fun j i => ?_⟩
    · rw [vertex, ← Category.assoc, NatTrans.naturality, Category.assoc]
      exact congrArg ((c.ι.app U).app ⦋0⦌ ≫ ·) (hf k)
    · exact (congrArg θ.hom (edge_map (c.ι.app U) _ _ (hy U) j i)).trans (hw j i)

end Points

section Transport

variable {S : Type} [CommRing S] {f : S →+* O}

private def chartMap {X Y : SimplexCategory ⥤ CommAlgCat.{0} O}
    {a : Chart X T} {b : Chart Y T} (u : X ⟶ Y)
    (h : ∀ t, (u.app ⦋0⦌).hom (a.base t) = b.base t) : a.diagram ⟶ b.diagram where
  app n :=
    let : Algebra T (X.obj n) := (a.action n).toRingHom.toAlgebra
    let : Algebra T (Y.obj n) := (b.action n).toRingHom.toAlgebra
    CommAlgCat.ofHom {
      toRingHom := (u.app n).hom.toRingHom
      commutes' := fun t =>
        (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (u.naturality (const _ _ 0)))
          (a.base t)).trans (congrArg (vertex Y n 0).hom (h t)) }
  naturality _ _ θ := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (u.naturality θ)) x)

variable {D : Finset R ⥤ SimplexCategory ⥤ CommAlgCat.{0} S} (c : Cocone D)
    (a : ∀ U, Chart (reduce f (D.obj U)) T) (b : Chart (reduce f c.pt) T)

private theorem applyEq {X Y : SimplexCategory ⥤ CommAlgCat.{0} O} {u v : X ⟶ Y}
    (h : u = v) (n : SimplexCategory) (x : X.obj n) : (u.app n).hom x = (v.app n).hom x :=
  congrArg (fun m => (m.app n).hom x) h

private def chartSystem (ha : ∀ {U V} (u : U ⟶ V) t,
    ((reduceMap f (D.map u)).app ⦋0⦌).hom ((a U).base t) = (a V).base t) :
    Finset R ⥤ SimplexCategory ⥤ CommAlgCat.{0} T where
  obj U := (a U).diagram
  map u := chartMap (reduceMap f (D.map u)) (ha u)
  map_id U := by
    have h : reduceMap f (D.map (𝟙 U)) = 𝟙 _ := by
      rw [D.map_id]
      let : Algebra S O := f.toAlgebra
      exact Functor.whiskerRight_id' _
    exact NatTrans.ext (funext fun n => CommAlgCat.hom_ext (AlgHom.ext fun x =>
      applyEq h n x))
  map_comp u v := by
    have h : reduceMap f (D.map (u ≫ v)) = reduceMap f (D.map u) ≫ reduceMap f (D.map v) := by
      rw [D.map_comp]
      let : Algebra S O := f.toAlgebra
      exact Functor.whiskerRight_comp _ _ _
    exact NatTrans.ext (funext fun n => CommAlgCat.hom_ext (AlgHom.ext fun x =>
      applyEq h n x))

private def chartCocone (ha : ∀ {U V} (u : U ⟶ V) t,
      ((reduceMap f (D.map u)).app ⦋0⦌).hom ((a U).base t) = (a V).base t)
    (hb : ∀ U t, ((reduceMap f (c.ι.app U)).app ⦋0⦌).hom ((a U).base t) = b.base t) :
    Cocone (chartSystem a ha) where
  pt := b.diagram
  ι := {
    app := fun U => chartMap (reduceMap f (c.ι.app U)) (hb U)
    naturality := fun U V u => by
      have h : reduceMap f (D.map u) ≫ reduceMap f (c.ι.app V) = reduceMap f (c.ι.app U) := by
        rw [← c.w u]
        let : Algebra S O := f.toAlgebra
        exact (Functor.whiskerRight_comp _ _ _).symm
      refine Eq.trans ?_ (Category.comp_id _).symm
      exact NatTrans.ext (funext fun n => CommAlgCat.hom_ext (AlgHom.ext fun x =>
        applyEq h n x)) }

/-- A compatible family of charts on a filtered system of finite presentations
induces the same description on the reduced colimit. -/
theorem filteredChart {l : ℕ} {π : O} {d : ℕ → ℕ} (hc : IsColimit c)
    (ha : ∀ {U V} (u : U ⟶ V) t,
      ((reduceMap f (D.map u)).app ⦋0⦌).hom ((a U).base t) = (a V).base t)
    (hb : ∀ U t, ((reduceMap f (c.ι.app U)).app ⦋0⦌).hom ((a U).base t) = b.base t)
    (x : ∀ U, Fin l → (reduce f (D.obj U)).obj ⦋1⦌) (y : Fin l → (reduce f c.pt).obj ⦋1⦌)
    (hx : ∀ {U V} (u : U ⟶ V) i, ((reduceMap f (D.map u)).app ⦋1⦌).hom (x U i) = x V i)
    (hy : ∀ U i, ((reduceMap f (c.ι.app U)).app ⦋1⦌).hom (x U i) = y i)
    (hv : ∀ U, Module.FaithfullyFlat T ((a U).diagram.obj ⦋0⦌))
    (h : ∀ U, Framed π d (a U).diagram (x U)) :
    Module.FaithfullyFlat T (b.diagram.obj ⦋0⦌) ∧ Framed π d b.diagram y := by
  let t := chartCocone c a b ha hb
  let ev (n : SimplexCategory) := (evaluation SimplexCategory (CommAlgCat.{0} T)).obj n
  have ht (n : SimplexCategory) : Nonempty (IsColimit ((carrier T).mapCocone ((ev n).mapCocone t))) := by
    let : Algebra S O := f.toAlgebra
    let ev' := (evaluation SimplexCategory (CommAlgCat.{0} S)).obj n
    obtain ⟨h₁⟩ := tensorColimit (O := O) (isColimitOfPreserves ev' hc)
    have : PreservesColimitsOfShape (Finset R) (carrier O) := by unfold carrier; infer_instance
    exact ⟨isColimitOfPreserves (carrier O) h₁⟩
  refine ⟨flatLimit (c := (ev ⦋0⦌).mapCocone t) (ht _).some hv,
    framedLimit t ?_ x y hx hy h⟩
  intro n
  have : PreservesColimitsOfShape (Finset R) (carrier T) := by unfold carrier; infer_instance
  have : (carrier T).ReflectsIsomorphisms := by unfold carrier; infer_instance
  have : ReflectsColimitsOfShape (Finset R) (carrier T) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact isColimitOfReflects (carrier T) (ht n).some

end Transport

end Masullo.ADIII.HTPresentation
