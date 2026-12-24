module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SiteTest
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Masullo.PartIII.Chapter4.LubinTateSite_Charts_Imports

/-! Complete Proposition III.4.2.2.2, pp. 314–315. Čech tests on the affine
étale basis. The intersection and boundary arguments adapt Part I,
EtaleDescent.Sheaves.CechAffine, to arbitrary affine bases. -/

noncomputable section
namespace Masullo.ADIII.LubinTateCharts

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Descent
open scoped Simplicial

private def realize : FormalCoproduct.{0} CommRingCat.{0}ᵒᵖ ⥤ Scheme.{0} :=
  (FormalCoproduct.eval _ _).obj Scheme.Spec

private structure Cover (A : CommRingCat.{0}) (I : Type) where
  B : I → CommRingCat.{0}
  f : ∀ i, Spec (B i) ⟶ Spec A
  etale : ∀ i, Etale (f i)
  cover : ∀ x : Spec A, ∃ i, x ∈ Set.range (f i)

namespace Cover
variable {A : CommRingCat.{0}} {I : Type} (C : Cover A I)

section Intersections

/-- Each nonempty tuple represents a fibre product in schemes, with an
actual smooth coordinate ring. The lifting property tests arbitrary schemes. -/
private structure Intersection {n : ℕ} (s : Fin (n + 1) → I) where
  ring : CommRingCat.{0}
  base : Spec ring ⟶ Spec A
  etale : Etale base
  π : ∀ j, Spec ring ⟶ Spec (C.B (s j))
  fac : ∀ j, π j ≫ C.f (s j) = base
  lift : ∀ {T : Scheme.{0}} (x : T ⟶ Spec A) (g : ∀ j, T ⟶ Spec (C.B (s j))),
    (∀ j, g j ≫ C.f (s j) = x) → ∃ l : T ⟶ Spec ring, ∀ j, l ≫ π j = g j
  ext : ∀ {T : Scheme.{0}} (l r : T ⟶ Spec ring), (∀ j, l ≫ π j = r ≫ π j) → l = r

private def single (s : Fin 1 → I) : C.Intersection s where
  ring := C.B (s 0)
  base := C.f (s 0)
  etale := C.etale _
  π := Fin.cases (𝟙 _) (fun i => Fin.elim0 i)
  fac j := by rw [Fin.eq_zero j, Fin.cases_zero, Category.id_comp]
  lift _ g _ := ⟨g 0, fun j => by rw [Fin.eq_zero j, Fin.cases_zero, Category.comp_id]⟩
  ext _ _ h := by simpa only [Fin.cases_zero, Category.comp_id] using h 0

variable {C} {n : ℕ}

/-- Adjoin the first factor by a binary pullback. -/
private def cons (s : Fin (n + 2) → I) (P : C.Intersection (fun j => s j.succ)) :
    C.Intersection s := by
  let X := pullback (C.f (s 0)) P.base
  let a := pullback.fst (C.f (s 0)) P.base
  let b := pullback.snd (C.f (s 0)) P.base
  have hP := P.etale
  have ha : Etale a := inferInstance
  have hf := C.etale (s 0)
  have hp : Etale (a ≫ C.f (s 0)) := inferInstance
  let R := Γ(X, ⊤)
  let e : Spec R ≅ X := X.isoSpec.symm
  have hab : a ≫ C.f (s 0) = b ≫ P.base := pullback.condition
  refine
    { ring := R
      base := e.hom ≫ a ≫ C.f (s 0)
      etale := inferInstance
      π := Fin.cases (e.hom ≫ a) (fun j => e.hom ≫ b ≫ P.π j)
      fac := ?_
      lift := ?_
      ext := ?_ }
  · intro j
    cases j using Fin.cases with
    | zero => rw [Fin.cases_zero, Category.assoc]
    | succ j => rw [Fin.cases_succ, Category.assoc, Category.assoc, P.fac, hab]
  · intro T x g h
    obtain ⟨l, hl⟩ := P.lift x (fun j => g j.succ) (fun j => h j.succ)
    have hl' : l ≫ P.base = x := by
      rw [← P.fac 0, ← Category.assoc, hl, h]
    have w : g 0 ≫ C.f (s 0) = l ≫ P.base := (h 0).trans hl'.symm
    refine ⟨pullback.lift (g 0) l w ≫ e.inv, fun j => ?_⟩
    cases j using Fin.cases with
    | zero => rw [Fin.cases_zero, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
    | succ j =>
      rw [Fin.cases_succ, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
        pullback.lift_snd, hl]
  · intro T l r h
    apply (cancel_mono e.hom).mp
    apply pullback.hom_ext
    · simpa only [Fin.cases_zero, Category.assoc] using h 0
    · apply P.ext
      intro j
      simpa only [Fin.cases_succ, Category.assoc] using h j.succ

variable (C)

private def inter : ∀ (n : ℕ) (s : Fin (n + 1) → I), C.Intersection s
  | 0, s => C.single s
  | n + 1, s => cons s (inter n (fun j => s j.succ))

end Intersections

section Simplicial

variable {m n k : ℕ}

/-- Reindexing a tuple projects to, permutes or repeats its factors. -/
private def reindex (u : Fin (m + 1) → Fin (n + 1)) (s : Fin (n + 1) → I) :
    op (C.inter n s).ring ⟶ op (C.inter m (s ∘ u)).ring :=
  Scheme.Spec.preimage ((C.inter m (s ∘ u)).lift (C.inter n s).base
    (fun j => (C.inter n s).π (u j)) (fun j => (C.inter n s).fac (u j))).choose

private theorem reindex_π (u : Fin (m + 1) → Fin (n + 1)) (s : Fin (n + 1) → I)
    (j : Fin (m + 1)) :
    Scheme.Spec.map (C.reindex u s) ≫ (C.inter m (s ∘ u)).π j = (C.inter n s).π (u j) := by
  rw [reindex, Functor.map_preimage]
  exact ((C.inter m (s ∘ u)).lift (C.inter n s).base
    (fun i => (C.inter n s).π (u i)) (fun i => (C.inter n s).fac (u i))).choose_spec j

private theorem reindex_base (u : Fin (m + 1) → Fin (n + 1)) (s : Fin (n + 1) → I) :
    Scheme.Spec.map (C.reindex u s) ≫ (C.inter m (s ∘ u)).base = (C.inter n s).base := by
  rw [← (C.inter m (s ∘ u)).fac 0, ← Category.assoc, reindex_π]
  exact (C.inter n s).fac (u 0)

private theorem reindex_id (s : Fin (n + 1) → I) : C.reindex id s = 𝟙 _ := by
  apply Scheme.Spec.map_injective
  rw [CategoryTheory.Functor.map_id]
  apply (C.inter n s).ext
  intro j
  rw [Category.id_comp]
  exact C.reindex_π id s j

private theorem reindex_comp (u : Fin (m + 1) → Fin (n + 1)) (v : Fin (k + 1) → Fin (m + 1))
    (s : Fin (n + 1) → I) :
    C.reindex (u ∘ v) s = C.reindex u s ≫ C.reindex v (s ∘ u) := by
  apply Scheme.Spec.map_injective
  rw [Functor.map_comp]
  apply (C.inter k (s ∘ (u ∘ v))).ext
  intro j
  rw [Category.assoc, reindex_π]
  exact ((congrArg (Scheme.Spec.map (C.reindex u s) ≫ ·) (C.reindex_π v (s ∘ u) j)).trans
    (C.reindex_π u s (v j))).symm

private def level (n : ℕ) : FormalCoproduct.{0} CommRingCat.{0}ᵒᵖ :=
  ⟨Fin (n + 1) → I, fun s => op (C.inter n s).ring⟩

private def nerve : SimplicialObject (FormalCoproduct.{0} CommRingCat.{0}ᵒᵖ) where
  obj a := C.level a.unop.len
  map θ := ⟨fun s => s ∘ θ.unop.toOrderHom, C.reindex θ.unop.toOrderHom⟩
  map_id a := by
    refine FormalCoproduct.hom_ext rfl ?_
    intro s
    exact (Category.comp_id (C.reindex id s)).trans (C.reindex_id s)
  map_comp θ ψ := by
    refine FormalCoproduct.hom_ext rfl ?_
    intro s
    exact (Category.comp_id _).trans (C.reindex_comp θ.unop.toOrderHom ψ.unop.toOrderHom s)

private def incl (s : Fin (n + 1) → I) :
    Spec (C.inter n s).ring ⟶ realize.obj (C.level n) :=
  Sigma.ι (fun t : Fin (n + 1) → I => Spec (C.inter n t).ring) s

private def transition {a b : SimplexCategory} (θ : a ⟶ b) :
    realize.obj (C.level b.len) ⟶ realize.obj (C.level a.len) :=
  realize.map (C.nerve.map θ.op)

private theorem incl_map {a b : SimplexCategory} (θ : a ⟶ b) (s : Fin (b.len + 1) → I) :
    C.incl s ≫ C.transition θ =
      Scheme.Spec.map (C.reindex θ.toOrderHom s) ≫ C.incl (s ∘ θ.toOrderHom) :=
  Sigma.ι_comp_desc _ _

private def augLevel (n : ℕ) : realize.obj (C.level n) ⟶ Spec A :=
  Sigma.desc fun s : Fin (n + 1) → I => (C.inter n s).base

private theorem incl_aug (s : Fin (n + 1) → I) : C.incl s ≫ C.augLevel n = (C.inter n s).base :=
  Sigma.ι_comp_desc _ _

private theorem map_aug {a b : SimplexCategory} (θ : a ⟶ b) :
    C.transition θ ≫ C.augLevel a.len = C.augLevel b.len := by
  apply Sigma.hom_ext
  intro (s : Fin (b.len + 1) → I)
  change C.incl s ≫ _ ≫ _ = C.incl s ≫ _
  rw [← Category.assoc, incl_map, Category.assoc, incl_aug, incl_aug, reindex_base]

private def aug : C.nerve ⋙ realize ⟶ (SimplicialObject.const Scheme).obj (Spec A) where
  app a := C.augLevel a.unop.len
  naturality _ _ θ := (C.map_aug θ.unop).trans (Category.comp_id _).symm

private theorem aug_etale (n : ℕ) : Etale (C.augLevel n) := by
  let : IsZariskiLocalAtSource (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{0}) (Q := @RingHom.Etale)
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale)
    (fun s : Fin (n + 1) → I => (C.inter n s).etale)

end Simplicial

section Vertices

variable {n : ℕ} {T : Scheme.{0}}

private def start (i : I) : Spec (C.B i) ⟶ realize.obj (C.level 0) :=
  C.incl (fun _ : Fin 1 => i)

private theorem start_aug (i : I) : C.start i ≫ C.augLevel 0 = C.f i :=
  C.incl_aug (fun _ : Fin 1 => i)

private def vertex (j : Fin (n + 1)) :
    realize.obj (C.level n) ⟶ realize.obj (C.level 0) :=
  C.transition (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)

private theorem incl_vertex (s : Fin (n + 1) → I) (j : Fin (n + 1)) :
    C.incl s ≫ C.vertex j = (C.inter n s).π j ≫ C.start (s j) := by
  let u : Fin 1 → Fin (n + 1) := fun _ => j
  have h := C.reindex_π u s 0
  change Scheme.Spec.map (C.reindex u s) ≫ 𝟙 _ = (C.inter n s).π j at h
  rw [Category.comp_id] at h
  exact (C.incl_map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) s).trans (h =≫ C.start (s j))

private theorem map_vertex {a b : SimplexCategory} (θ : a ⟶ b) (j : Fin (a.len + 1)) :
    C.transition θ ≫ C.vertex j = C.vertex (θ.toOrderHom j) := by
  let v := SimplexCategory.const ⦋0⦌ a j
  change realize.map (C.nerve.map θ.op) ≫ realize.map (C.nerve.map v.op) = _
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
  rfl

private instance incl_isOpenImmersion (s : Fin (n + 1) → I) : IsOpenImmersion (C.incl s) :=
  inferInstanceAs (IsOpenImmersion
    (Sigma.ι (fun t : Fin (n + 1) → I => Spec (C.inter n t).ring) s))

private theorem mem_component (f : T ⟶ realize.obj (C.level n)) (t : T) :
    ∃ s : Fin (n + 1) → I, f t ∈ Set.range (C.incl s) := by
  obtain ⟨⟨s, z⟩, hz⟩ := (sigmaMk (fun s : Fin (n + 1) → I =>
    Spec (C.inter n s).ring)).surjective (f t)
  exact ⟨s, z, (sigmaMk_mk _ _ _).symm.trans hz⟩

/-- Near any point, finitely many maps into a disjoint union each land
in one summand. They may land in different summands. -/
private theorem local_components {J : Type} [Finite J]
    (f : J → (T ⟶ realize.obj (C.level n))) (t : T) :
    ∃ O : T.Opens, t ∈ O ∧ ∀ j, ∃ (s : Fin (n + 1) → I)
      (g : O.toScheme ⟶ Spec (C.inter n s).ring), g ≫ C.incl s = O.ι ≫ f j := by
  choose s hs using fun j => C.mem_component (f j) t
  let U := fun j => f j ⁻¹ᵁ (C.incl (s j)).opensRange
  let O : T.Opens := ⨅ j, U j
  refine ⟨O, ?_, fun j => ?_⟩
  · change t ∈ (O : Set T)
    rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    exact hs
  · have hsub : Set.range (O.ι ≫ f j) ⊆ Set.range (C.incl (s j)) := by
      rintro _ ⟨o, rfl⟩
      have ho : O.ι o ∈ (O : Set T) := Scheme.Opens.range_ι O ▸ ⟨o, rfl⟩
      exact (iInf_le U j) ho
    exact ⟨s j, IsOpenImmersion.lift _ _ hsub, IsOpenImmersion.lift_fac _ _ _⟩

private theorem start_index (t : T) {i i' : I} (g : T ⟶ Spec (C.B i))
    (g' : T ⟶ Spec (C.B i')) (h : g ≫ C.start i = g' ≫ C.start i') : i = i' := by
  have he := congrArg (fun f : T ⟶ _ => f t) h
  have hs := (sigmaι_eq_iff (fun s : Fin 1 → I => Spec (C.inter 0 s).ring)
    (fun _ => i) (fun _ => i') (g t) (g' t)).mp he
  exact congrArg (fun y => y.fst 0) hs

private theorem component_ext (t : T) {s s' : Fin (n + 1) → I}
    (g : T ⟶ Spec (C.inter n s).ring) (g' : T ⟶ Spec (C.inter n s').ring)
    (h : ∀ j, (g ≫ C.incl s) ≫ C.vertex j = (g' ≫ C.incl s') ≫ C.vertex j) :
    g ≫ C.incl s = g' ≫ C.incl s' := by
  have hj (j : Fin (n + 1)) :
      (g ≫ (C.inter n s).π j) ≫ C.start (s j) =
        (g' ≫ (C.inter n s').π j) ≫ C.start (s' j) := by
    simpa only [Category.assoc, incl_vertex] using h j
  have he : s = s' := funext fun j => C.start_index t _ _ (hj j)
  subst s'
  have eq : g = g' := by
    apply (C.inter n s).ext
    intro j
    have : IsOpenImmersion (C.start (s j)) := C.incl_isOpenImmersion (fun _ : Fin 1 => s j)
    exact (cancel_mono (C.start (s j))).mp (hj j)
  rw [eq]

/-- The vertices jointly determine a map into a Čech level, even when
the source does not lie in a single summand. -/
private theorem vertex_ext (g g' : T ⟶ realize.obj (C.level n))
    (h : ∀ j, g ≫ C.vertex j = g' ≫ C.vertex j) : g = g' := by
  let f : Bool → (T ⟶ realize.obj (C.level n)) := fun b => if b then g else g'
  choose O ht H using fun t => C.local_components f t
  have hO : ⨆ t, O t = ⊤ := by
    apply top_unique
    intro t _
    exact (le_iSup O t) (ht t)
  apply (T.openCoverOfIsOpenCover O hO).hom_ext
  intro (t : T)
  obtain ⟨s, l, hl⟩ := H t true
  obtain ⟨s', l', hl'⟩ := H t false
  change l ≫ C.incl s = (O t).ι ≫ g at hl
  change l' ≫ C.incl s' = (O t).ι ≫ g' at hl'
  change (O t).ι ≫ g = (O t).ι ≫ g'
  rw [← hl, ← hl']
  obtain ⟨u, -⟩ : t ∈ Set.range (O t).ι := by rw [Scheme.Opens.range_ι]; exact ht t
  apply C.component_ext u
  intro j
  rw [hl, hl', Category.assoc, Category.assoc, h]

end Vertices

section Lifts

variable {n : ℕ} {T : Scheme.{0}}

private theorem local_starts (f : Fin (n + 1) → (T ⟶ realize.obj (C.level 0))) (t : T) :
    ∃ O : T.Opens, t ∈ O ∧ ∀ j, ∃ (i : I) (g : O.toScheme ⟶ Spec (C.B i)),
      g ≫ C.start i = O.ι ≫ f j := by
  obtain ⟨O, ht, h⟩ := C.local_components f t
  refine ⟨O, ht, fun j => ?_⟩
  obtain ⟨s, g, hg⟩ := h j
  obtain ⟨i, rfl⟩ : ∃ i, s = fun _ => i :=
    ⟨s 0, funext fun k => congrArg s (Fin.eq_zero k)⟩
  exact ⟨i, g, hg⟩

/-- Over one open neighbourhood, lift all the prescribed vertices using
the fibre product of the selected components. -/
private theorem lift_vertices (x : T ⟶ Spec A)
    (f : Fin (n + 1) → (T ⟶ realize.obj (C.level 0)))
    (hf : ∀ j, f j ≫ C.augLevel 0 = x) (t : T) :
    ∃ O : T.Opens, t ∈ O ∧ ∃ z : O.toScheme ⟶ realize.obj (C.level n),
      z ≫ C.augLevel n = O.ι ≫ x ∧ ∀ j, z ≫ C.vertex j = O.ι ≫ f j := by
  obtain ⟨O, ht, h⟩ := C.local_starts f t
  choose s g hg using h
  have hbase (j) : g j ≫ C.f (s j) = O.ι ≫ x := by
    rw [← C.start_aug, ← Category.assoc, hg, Category.assoc, hf]
  obtain ⟨l, hl⟩ := (C.inter n s).lift _ g hbase
  refine ⟨O, ht, l ≫ C.incl s, ?_, fun j => ?_⟩
  · rw [Category.assoc, incl_aug, ← (C.inter n s).fac 0, ← Category.assoc, hl, hbase]
  · rw [Category.assoc, incl_vertex, ← Category.assoc, hl, hg]

/-- At degree zero the local lift uses the pullback of a covering member. -/
private theorem lift_point (x : T ⟶ Spec A) (t : T) :
    ∃ (V : Scheme.{0}) (p : V ⟶ T), Etale p ∧ t ∈ Set.range p ∧
      ∃ z : V ⟶ realize.obj (C.level 0), z ≫ C.augLevel 0 = p ≫ x := by
  obtain ⟨i, hi⟩ := C.cover (x t)
  have := C.etale i
  refine ⟨pullback x (C.f i), pullback.fst _ _, inferInstance, ?_,
    pullback.snd _ _ ≫ C.start i, ?_⟩
  · rw [Scheme.Pullback.range_fst]
    exact hi
  · rw [Category.assoc, start_aug, pullback.condition]

private theorem global_lift (x : T ⟶ Spec A)
    (f : Fin (n + 1) → (T ⟶ realize.obj (C.level 0)))
    (hf : ∀ j, f j ≫ C.augLevel 0 = x) :
    ∃! z : T ⟶ realize.obj (C.level n),
      z ≫ C.augLevel n = x ∧ ∀ j, z ≫ C.vertex j = f j := by
  choose O ht z hz hv using C.lift_vertices x f hf
  have hO : ⨆ t, O t = ⊤ := by
    apply top_unique
    intro t _
    exact (le_iSup O t) (ht t)
  let W := T.openCoverOfIsOpenCover O hO
  have h (i j : T) : pullback.fst (W.f i) (W.f j) ≫ z i =
      pullback.snd (W.f i) (W.f j) ≫ z j := by
    apply C.vertex_ext
    intro k
    erw [Category.assoc, Category.assoc, hv, hv]
    exact (pullback.condition_assoc (f := W.f i) (g := W.f j) (f k))
  let l := W.glueMorphisms z h
  have e (t : T) : W.f t ≫ l = z t := W.ι_glueMorphisms z h t
  have hπ (j) : l ≫ C.vertex j = f j := by
    apply W.hom_ext
    intro t
    erw [← Category.assoc, e]
    exact hv t j
  refine ⟨l, ⟨?_, hπ⟩, fun y hy ↦ C.vertex_ext y l fun j ↦ (hy.2 j).trans (hπ j).symm⟩
  apply W.hom_ext
  intro t
  erw [← Category.assoc, e]
  exact hz t

end Lifts

section Matching

variable {n : ℕ} {T V : Scheme.{0}}

/-- In positive dimension every vertex lies in the boundary. -/
private def bdVertex (i : Fin (n + 2)) : (SSet.boundary (n + 1) : SSet).obj (op ⦋0⦌) :=
  ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i), by
    change ¬ Function.Surjective (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).toOrderHom
    obtain ⟨j, hj⟩ := exists_ne i
    intro hs
    obtain ⟨k, hk⟩ := hs j
    exact hj hk.symm⟩

private theorem bd_vertex_map {a : SimplexCategory}
    (y : (SSet.boundary (n + 1) : SSet).obj (op a)) (j : Fin (a.len + 1)) :
    (SSet.boundary (n + 1) : SSet).map (SimplexCategory.const ⦋0⦌ a j).op y =
      bdVertex ((SSet.stdSimplex.objEquiv y.val).toOrderHom j) := by
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  exact SimplexCategory.const_comp ⦋0⦌ (SSet.stdSimplex.objEquiv y.val) j

private theorem boundary_vertex
    (b : (SSet.boundary (n + 1) : SSet) ⟶ (C.nerve ⋙ realize ⋙ coyoneda.obj (op T)))
    {a : SimplexCategory} (y : (SSet.boundary (n + 1) : SSet).obj (op a))
    (j : Fin (a.len + 1)) :
    b.app (op a) y ≫ C.vertex j =
      b.app (op ⦋0⦌) (bdVertex ((SSet.stdSimplex.objEquiv y.val).toOrderHom j)) := by
  rw [← bd_vertex_map]
  exact (NatTrans.naturality_apply b (SimplexCategory.const ⦋0⦌ a j).op y).symm

private theorem extends_boundary
    (b : (SSet.boundary (n + 1) : SSet) ⟶ (C.nerve ⋙ realize ⋙ coyoneda.obj (op T)))
    (p : V ⟶ T) (z : V ⟶ realize.obj (C.level (n + 1)))
    (hz : ∀ j, z ≫ C.vertex j = p ≫ b.app (op ⦋0⦌) (bdVertex j)) :
    (SSet.boundary (n + 1)).ι ≫
      (SSet.yonedaEquiv.symm z : Δ[n + 1] ⟶ (C.nerve ⋙ realize ⋙ coyoneda.obj (op V))) =
        b ≫ Functor.whiskerLeft (C.nerve ⋙ realize) (coyoneda.map p.op) := by
  apply SSet.hom_ext
  rintro ⟨a⟩
  apply ConcreteCategory.hom_ext
  intro y
  change z ≫ C.transition (SSet.stdSimplex.objEquiv y.val) = p ≫ b.app (op a) y
  apply C.vertex_ext
  intro j
  rw [Category.assoc, map_vertex, hz]
  exact ((Category.assoc p _ _).trans (p ≫= C.boundary_vertex b y j)).symm

private theorem simplex_over (z : V ⟶ realize.obj (C.level n)) (x : V ⟶ Spec A)
    (hz : z ≫ C.augLevel n = x) :
    (SSet.yonedaEquiv.symm z : Δ[n] ⟶ (C.nerve ⋙ realize ⋙ coyoneda.obj (op V))) ≫
      Functor.whiskerRight C.aug (coyoneda.obj (op V)) = SSet.const x := by
  apply SSet.hom_ext
  intro a
  apply ConcreteCategory.hom_ext
  intro y
  change (z ≫ C.transition (SSet.stdSimplex.objEquiv y)) ≫ C.augLevel a.unop.len = x ≫ 𝟙 _
  rw [Category.assoc, map_aug, hz, Category.comp_id]

private theorem matching (T : Scheme.{0}) (n : ℕ)
    (b : (SSet.boundary n : SSet) ⟶ (C.nerve ⋙ realize ⋙ coyoneda.obj (op T)))
    (x : T ⟶ Spec A)
    (hb : b ≫ Functor.whiskerRight C.aug (coyoneda.obj (op T)) = SSet.const x) (t : T) :
    ∃ (V : Scheme.{0}) (p : V ⟶ T), Etale p ∧ t ∈ Set.range p ∧
      ∃ s : Δ[n] ⟶ (C.nerve ⋙ realize ⋙ coyoneda.obj (op V)),
        (SSet.boundary n).ι ≫ s =
          b ≫ Functor.whiskerLeft (C.nerve ⋙ realize) (coyoneda.map p.op) ∧
        s ≫ Functor.whiskerRight C.aug (coyoneda.obj (op V)) = SSet.const (p ≫ x) := by
  cases n with
  | zero =>
    obtain ⟨V, p, hp, ht, z, hz⟩ := C.lift_point x t
    refine ⟨V, p, hp, ht, SSet.yonedaEquiv.symm z, ?_, C.simplex_over z _ hz⟩
    apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro y
    have he : (SSet.boundary 0).obj a = ∅ := by rw [SSet.boundary_zero, Subfunctor.bot_obj]
    exact (Set.notMem_empty y.val (he ▸ y.property)).elim
  | succ n =>
    let f : Fin (n + 2) → (T ⟶ realize.obj (C.level 0)) :=
      fun j => b.app (op ⦋0⦌) (bdVertex j)
    have hf (j) : f j ≫ C.augLevel 0 = x :=
      (congrArg (fun φ => φ.app (op ⦋0⦌) (bdVertex j)) hb).trans (Category.comp_id x)
    obtain ⟨O, ht, z, hz, hv⟩ := C.lift_vertices x f hf t
    refine ⟨O, O.ι, inferInstance, ?_, SSet.yonedaEquiv.symm z,
      C.extends_boundary b O.ι z hv, C.simplex_over z _ hz⟩
    rw [Scheme.Opens.range_ι]
    exact ht

end Matching
end Cover

variable {Y : Scheme.{0}} {X : Y.AffineEtale}

/-- Realize a family of charts by its disjoint union. -/
@[expose] public def charts (Y : Scheme.{0}) :
    FormalCoproduct.{0} Y.AffineEtale ⥤ Scheme.{0} :=
  (FormalCoproduct.eval _ _).obj
    (Scheme.AffineEtale.Spec Y ⋙ Scheme.Etale.forget Y ⋙ Over.forget Y)

/-- Paper: Complete Proposition III.4.2.2.2, p. 315. The test, realized
on schemes, is an étale hypercover of its chart. -/
public structure Realization (T : SiteTest X) where
  aug : T.U ⋙ charts Y ⟶ (SimplicialObject.const Scheme).obj (Scheme.Spec.obj X.left)
  projection : ∀ (n : SimplexCategory) (i : (T.U.obj (op n)).I),
    Sigma.ι (fun j ↦ Scheme.Spec.obj ((T.U.obj (op n)).obj j).left) i ≫ aug.app (op n) =
      Scheme.Spec.map (T.π n i).left
  etale : ∀ n, Etale (aug.app (op ⦋n⦌))
  matching : ∀ (V : Scheme.{0}) (n : ℕ)
    (b : (SSet.boundary n : SSet) ⟶ (T.U ⋙ charts Y ⋙ coyoneda.obj (op V)))
    (x : V ⟶ Scheme.Spec.obj X.left),
    b ≫ Functor.whiskerRight aug (coyoneda.obj (op V)) = SSet.const x →
    ∀ t : V, ∃ (W : Scheme.{0}) (p : W ⟶ V), Etale p ∧ t ∈ Set.range p ∧
      ∃ s : Δ[n] ⟶ (T.U ⋙ charts Y ⋙ coyoneda.obj (op W)),
        (SSet.boundary n).ι ≫ s = b ≫ Functor.whiskerLeft (T.U ⋙ charts Y) (coyoneda.map p.op) ∧
        s ≫ Functor.whiskerRight aug (coyoneda.obj (op W)) = SSet.const (p ≫ x)

/-- The simplices of the realized test are determined by their vertices over the chart. -/
@[expose] public def Realization.IsCech {T : SiteTest X} (D : Realization T) : Prop :=
  let U := T.U ⋙ charts Y
  ∀ (V : Scheme.{0}) (n : SimplexCategory) (x : V ⟶ Scheme.Spec.obj X.left)
    (a : Fin (n.len + 1) → (V ⟶ U.obj (op ⦋0⦌))),
    (∀ i, a i ≫ D.aug.app (op ⦋0⦌) = x) →
    ∃! b : V ⟶ U.obj (op n), b ≫ D.aug.app (op n) = x ∧
      ∀ i, b ≫ U.map (SimplexCategory.const ⦋0⦌ n i).op = a i

namespace Cover

variable {I : Type} (C : Cover X.left.unop I)

private def chart {n : ℕ} (s : Fin (n + 1) → I) : Y.AffineEtale :=
  MorphismProperty.CostructuredArrow.mk (A := op (C.inter n s).ring) ⊤ ((C.inter n s).base ≫ X.hom)
    (@Etale.etale_comp _ _ (C.inter n s).base _ X.hom (C.inter n s).etale X.prop)

private def chartMap {m n : ℕ} (u : Fin (m + 1) → Fin (n + 1)) (s : Fin (n + 1) → I) :
    C.chart (X := X) s ⟶ C.chart (X := X) (s ∘ u) :=
  MorphismProperty.CostructuredArrow.homMk (C.reindex u s) trivial
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.hom) (C.reindex_base u s)))

private def diagram : SimplicialObject (FormalCoproduct.{0} Y.AffineEtale) where
  obj a := ⟨Fin (a.unop.len + 1) → I, C.chart (X := X)⟩
  map θ := ⟨fun s ↦ s ∘ θ.unop.toOrderHom, C.chartMap (X := X) θ.unop.toOrderHom⟩
  map_id _ := FormalCoproduct.hom_ext rfl fun s ↦
    (Category.comp_id _).trans (MorphismProperty.CostructuredArrow.Hom.ext (C.reindex_id s))
  map_comp θ ψ := FormalCoproduct.hom_ext rfl fun s ↦
    (Category.comp_id _).trans (MorphismProperty.CostructuredArrow.Hom.ext
      (C.reindex_comp θ.unop.toOrderHom ψ.unop.toOrderHom s))

private def test : SiteTest X where
  U := C.diagram (X := X)
  π n s := MorphismProperty.CostructuredArrow.homMk (Scheme.Spec.preimage (C.inter n.len s).base)
    trivial (congrArg (· ≫ X.hom) (Scheme.Spec.map_preimage _))
  comm {a b} θ i := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Scheme.Spec.map_injective
    change Scheme.Spec.map (C.reindex θ.toOrderHom i ≫ Scheme.Spec.preimage _) =
      Scheme.Spec.map (Scheme.Spec.preimage _)
    erw [Functor.map_comp]
    exact (congrArg (Scheme.Spec.map (C.reindex θ.toOrderHom i) ≫ ·)
      (Scheme.Spec.map_preimage (X := op (C.inter a.len (i ∘ θ.toOrderHom)).ring) (Y := X.left)
        (C.inter a.len (i ∘ θ.toOrderHom)).base)).trans ((C.reindex_base θ.toOrderHom i).trans
        (Scheme.Spec.map_preimage (X := op (C.inter b.len i).ring) (Y := X.left) _).symm)

private def realization : Realization (C.test (X := X)) where
  aug := C.aug
  projection n i := by
    refine (C.incl_aug (n := n.len) i).trans ?_
    symm
    exact Scheme.Spec.map_preimage (X := op (C.inter n.len i).ring) (Y := X.left) _
  etale := C.aug_etale
  matching := C.matching

end Cover

private theorem exists_chart_over_point (S : Sieve X) (hS : S ∈ Scheme.AffineEtale.topology Y X)
    (x : Scheme.Spec.obj X.left) :
    ∃ (V : Y.AffineEtale) (f : V ⟶ X), S f ∧ x ∈ Set.range (Scheme.Spec.map f.left) := by
  have h := (Functor.IsDenseSubsite.coverPreserving (Scheme.AffineEtale.topology Y)
    Y.smallEtaleTopology (Scheme.AffineEtale.Spec Y)).cover_preserve hS
  obtain ⟨W, _, _, hW⟩ := (Scheme.mem_smallGrothendieckTopology (P := @Etale) _ _).mp h
  obtain ⟨j, u, hu⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).mp W.mem₀).1 x
  let : Category.{0} (MorphismProperty.Over @Etale ⊤ Y) :=
    inferInstanceAs (Category Y.Etale)
  obtain ⟨V, f, a, hf, ha⟩ := hW _ _ ⟨j⟩
  have e : W.f j = a.left ≫ Scheme.Spec.map f.left :=
    (Scheme.Etale.forget Y ⋙ Over.forget Y).congr_map ha
  rw [e] at hu
  exact ⟨V, f, hf, a.left u, hu⟩

/-- Paper: Complete Proposition III.4.2.2.2, p. 315. A covering sieve
contains the vertices of a Čech test finite in each degree. -/
public theorem finite_test (S : Sieve X) (hS : S ∈ Scheme.AffineEtale.topology Y X) :
    ∃ (T : SiteTest X) (D : Realization T), T.Refines S ∧ (∀ n, Finite (T.U.obj n).I) ∧ D.IsCech := by
  choose V p hp hcov using exists_chart_over_point S hS
  have he (x) : Etale (Scheme.Spec.map (p x).left) :=
    inferInstanceAs (Etale ((Scheme.AffineEtale.Spec Y).map (p x)).left)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.range (Scheme.Spec.map (p x).left))
    (fun x ↦ (Scheme.Spec.map (p x).left).isOpenMap.isOpen_range) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hcov x⟩)
  let C : Cover X.left.unop t :=
    { B i := (V i.val).left.unop
      f i := Scheme.Spec.map (p i.val).left
      etale i := he _
      cover x := by
        obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
        exact ⟨⟨i, hi⟩, hx⟩ }
  refine ⟨C.test, C.realization, ?_, fun n ↦ inferInstanceAs (Finite (Fin (n.unop.len + 1) → t)),
    fun _ n ↦ C.global_lift (n := n.len)⟩
  intro s
  let i := (s 0).val
  let b : ((C.test (X := X)).U.obj (op ⦋0⦌)).obj s ⟶ V i :=
    MorphismProperty.CostructuredArrow.homMk (𝟙 (V i).left) trivial
      (by erw [Scheme.Spec.map_id, Category.id_comp]; exact (p i).w.symm)
  have e : b ≫ p i = (C.test (X := X)).π ⦋0⦌ s := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact (Category.id_comp (p i).left).trans (Scheme.Spec.preimage_map (p i).left).symm
  rw [← e]
  exact S.downward_closed (hp i) b

end Masullo.ADIII.LubinTateCharts
