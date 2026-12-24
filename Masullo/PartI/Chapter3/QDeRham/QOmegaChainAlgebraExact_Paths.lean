module

public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Fibrations
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Paths_Imports

/-!
# Path objects for positive commutative ℐ-algebras

Take the algebra total of functions from the simplicial interval.
Contraction of that interval proves invariance on the singleton.
Projectivity of the weights gives joint surjectivity of the endpoints
at every nonempty level, even for unbounded input complexes.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.QOmegaAlgebra.Spans

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Scholze
  Masullo.ADII.Higher Higher.Weighted Higher.IAlgebra Higher.ChainAlgebra AlgebraicTopology
  CochainComplex.HomComplex
open scoped Simplicial

local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "Cx" => CochainComplex (ModuleCat Habiro : Type 1) ℤ
local notation "WH" => RelativeAlgebra.weakEquivalences Habiro
local notation "FI" => (FintypeCat : Type 1)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "Δ" => SimplexCategory
local notation "v(" n "," i ")" => SimplexCategory.const n ⦋1⦌ i

section
variable (A : CA)

private def paths : Δ ⥤ CA where
  obj n := product (fun _ : n ⟶ ⦋1⦌ => A)
  map f := productLift _ (fun u => productπ _ (f ≫ u))
  map_id n := product_hom_ext _ (fun i => by rw [productLift_π, Category.id_comp, Category.id_comp])
  map_comp _ _ := by rfl

private def pathFunctor : CA ⥤ Δ ⥤ CA where
  obj := paths
  map f := {
    app n := productMap (fun _ => f)
    naturality _ _ _ := by rfl }
  map_id _ := by apply NatTrans.ext; funext n; rfl
  map_comp _ _ := by apply NatTrans.ext; funext n; rfl

private def endpt (i : Fin 2) : pathFunctor ⟶ Functor.const Δ where
  app A := {
    app n := productπ _ v(n,i)
    naturality _ _ _ := by rfl }
  naturality A B f := by
    apply NatTrans.ext
    funext n
    exact productMap_π (fun _ => f) v(n,i)

private def sectionMap : Functor.const Δ ⟶ pathFunctor where
  app A := {
    app n := productLift _ (fun _ => 𝟙 _)
    naturality _ _ _ := by rfl }
  naturality _ _ _ := by apply NatTrans.ext; funext n; rfl

private theorem end_section (i : Fin 2) :
    sectionMap.app A ≫ (endpt i).app A = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  rfl

private def meet {n : Δ} (s t : n ⟶ ⦋1⦌) : n ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk (s.toOrderHom ⊓ t.toOrderHom)

private def contract {n : Δ} (s : n ⟶ ⦋1⦌) : (paths A).obj n ⟶ (paths A).obj n :=
  productLift _ (fun t => productπ _ (meet s t))

private theorem contract_nat {m n : Δ} (f : m ⟶ n) (s : n ⟶ ⦋1⦌) :
    (paths A).map f ≫ contract A s = contract A (f ≫ s) ≫ (paths A).map f := by
  apply product_hom_ext
  intro t
  rfl

private theorem contract_zero (n : Δ) :
    contract A v(n,0) = ((endpt 0).app A ≫ sectionMap.app A).app n := by
  apply product_hom_ext
  intro t
  have he : meet v(n,0) t = v(n,0) := by
    ext i
    exact inf_eq_left.mpr (Fin.zero_le _)
  change productπ (fun _ : n ⟶ ⦋1⦌ => A) (meet _ t) = _
  rw [he]
  rfl

private theorem contract_one (n : Δ) : contract A v(n,1) = 𝟙 _ := by
  apply product_hom_ext
  intro t
  have he : meet v(n,1) t = t := by
    ext i
    exact inf_eq_right.mpr (Fin.le_last _)
  change productπ (fun _ : n ⟶ ⦋1⦌ => A) (meet _ t) = _
  rw [he]
  rfl

private theorem contract_weak :
    QuasiIso ((total (simplexChains Habiro)).map (Functor.whiskerRight (sectionMap.app A) (Ev))) := by
  let f := Functor.whiskerRight (sectionMap.app A) (Ev)
  let g := Functor.whiskerRight ((endpt 0).app A) (Ev)
  refine quasiIso_total_map_of_alternatingHomotopy f g ?_ ?_
  · have e : f ≫ g = 𝟙 _ := by
      rw [← Functor.whiskerRight_comp, end_section, Functor.whiskerRight_id']
    exact Homotopy.ofEq (by rw [← Functor.map_comp, e, CategoryTheory.Functor.map_id])
  · apply Classical.choice
    rw [← Functor.map_comp, ← (alternatingCofaceMapComplex _).map_id]
    apply homotopic_alternatingCofaceMapComplex_map
    refine Relation.EqvGen.rel _ _ ⟨fun _ t => (Ev).map (contract A (SSet.stdSimplex.objEquiv t)),
      ?_, ?_, ?_⟩
    · intro n m k t
      simpa only [Functor.map_comp] using! congrArg (Ev).map (contract_nat A k (SSet.stdSimplex.objEquiv t))
    · intro n
      exact (congrArg (Ev).map (contract_zero A n)).trans ((Ev).map_comp _ _)
    · intro n
      exact (congrArg (Ev).map (contract_one A n)).trans ((Ev).map_id _)

end

section
local notation "Mod" => (ModuleCat Habiro : Type 1)
variable {M N : Δ ⥤ Mod} (u v : M ⟶ N)

private def pairDiagram (N : Δ ⥤ Mod) : Δ ⥤ Mod where
  obj a := ModuleCat.of Habiro (N.obj a × N.obj a)
  map k := ModuleCat.ofHom ((N.map k).hom.prodMap (N.map k).hom)
  map_id a := by rw [N.map_id]; rfl
  map_comp f g := by rw [N.map_comp]; rfl

private def pairMap : M ⟶ pairDiagram N where
  app a := ModuleCat.ofHom ((u.app a).hom.prod (v.app a).hom)
  naturality _ _ k := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Prod.ext (ConcreteCategory.congr_hom (u.naturality k) x)
      (ConcreteCategory.congr_hom (v.naturality k) x))

private theorem lift_pairs
    (hs : ∀ a (x y : N.obj a), ∃ z : M.obj a, u.app a z = x ∧ v.app a z = y)
    {P : Δ ⥤ Mod} [Projective P] (x y : P ⟶ N) :
    ∃ z : P ⟶ M, z ≫ u = x ∧ z ≫ v = y := by
  have : Epi (pairMap u v) := (NatTrans.epi_iff_epi_app _).mpr fun a =>
    (ModuleCat.epi_iff_surjective _).mpr fun w => by
      obtain ⟨z, hz, hw⟩ := hs a w.1 w.2
      exact ⟨z, Prod.ext hz hw⟩
  obtain ⟨z, h⟩ := Projective.factors (pairMap x y) (pairMap u v)
  refine ⟨z, NatTrans.ext (funext fun a => ?_), NatTrans.ext (funext fun a => ?_)⟩
  · exact ModuleCat.hom_ext (LinearMap.ext fun t =>
      congrArg Prod.fst (ConcreteCategory.congr_hom (NatTrans.congr_app h a) t))
  · exact ModuleCat.hom_ext (LinearMap.ext fun t =>
      congrArg Prod.snd (ConcreteCategory.congr_hom (NatTrans.congr_app h a) t))

variable {X Y : Δ ⥤ Cx} (f g : X ⟶ Y)

private theorem lift_total
    (hs : ∀ a q (x y : (Y.obj a).X q), ∃ z, (f.app a).f q z = x ∧ (g.app a).f q z = y)
    (K : CochainComplex (Δ ⥤ Mod) ℤ) (hp : ∀ n, Projective (K.X n)) (n : ℤ)
    (x y : ((total K).obj Y).X n) :
    ∃ z, ((total K).map f).f n z = x ∧ ((total K).map g).f n z = y := by
  let T := transpose Habiro
  have hi (p q : ℤ) (h : p + n = q) : ∃ z : K.X p ⟶ (T.obj X).X q,
      z ≫ (T.map f).f q = Cochain.v x p q h ∧ z ≫ (T.map g).f q = Cochain.v y p q h :=
    lift_pairs _ _ (fun a => hs a q) _ _
  choose z hz hw using hi
  refine ⟨Cochain.mk z, ?_, ?_⟩
  · apply Cochain.ext
    intro p q h
    exact (total_map_f_v K f n _ p q h).trans (hz p q h)
  · apply Cochain.ext
    intro p q h
    exact (total_map_f_v K g n _ p q h).trans (hw p q h)

private theorem path_surj (A : CA) (I : FI) (a : Δ) (q : ℤ) (x y : (A.level I).X q) :
    ∃ z, (((endpt 0).app A).app a |>.app I).f q z = x ∧
      (((endpt 1).app A).app a |>.app I).f q z = y := by
  classical
  have h : v(a,1) ≠ v(a,0) := fun e =>
    (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun k : a ⟶ ⦋1⦌ => k.toOrderHom 0) e)
  let z (u : a ⟶ ⦋1⦌) := if u = v(a,0) then x else y
  exact ⟨z, ite_eq_left rfl, ite_eq_right h⟩

end

private structure Interval where
  Q : CA ⥤ CA
  P : CA ⥤ CA
  η : 𝟭 CA ⟶ Q
  s : Q ⟶ P
  a : P ⟶ Q
  b : P ⟶ Q
  weak : ∀ X, (WH) (η.app X)
  const : ∀ X, (WH) (s.app X)
  left : ∀ X, s.app X ≫ a.app X = 𝟙 _
  right : ∀ X, s.app X ≫ b.app X = 𝟙 _
  lift : ∀ X (I : FI), Nonempty I → ∀ n (x y : ((Q.obj X).level I).X n),
    ∃ z, ((a.app X).app I).f n z = x ∧ ((b.app X).app I).f n z = y

section
variable (D : WeightDiagram (CommRingCat.of Habiro)) (O : D.toSimplexWeights.Operations)

private def unit (ho : D.PreservesConstants O) :
    𝟭 (CA) ⟶ Functor.const Δ ⋙ D.toSimplexWeights.functor O where
  app A := {
    app I := D.constantLevel A I
    natural u := D.constantLevel_rename A u
    unit := ho.unit A
    mul := ho.mul A }
  naturality A B f := by
    apply ChainAlgebra.Hom.ext
    funext I
    exact (constComparison (D.ε I)).naturality (f.app I)

private def interval (ho : D.PreservesConstants O) : Interval where
  Q := Functor.const Δ ⋙ D.toSimplexWeights.functor O
  P := pathFunctor ⋙ D.toSimplexWeights.functor O
  η := unit D O ho
  s := Functor.whiskerRight sectionMap (D.toSimplexWeights.functor O)
  a := Functor.whiskerRight (endpt 0) (D.toSimplexWeights.functor O)
  b := Functor.whiskerRight (endpt 1) (D.toSimplexWeights.functor O)
  weak X := D.quasiIso_constantLevel X oneI ⟨0⟩
  const X := (D.quasiIso_map_iff oneI ⟨0⟩ _).mpr (contract_weak X)
  left X := by
    erw [Functor.whiskerRight_app, Functor.whiskerRight_app,
      ← Functor.map_comp, end_section, CategoryTheory.Functor.map_id]
    rfl
  right X := by
    erw [Functor.whiskerRight_app, Functor.whiskerRight_app,
      ← Functor.map_comp, end_section, CategoryTheory.Functor.map_id]
    rfl
  lift X I hi n x y := lift_total
    (Functor.whiskerRight ((endpt 0).app X) (SimplexWeights.coefficients I))
    (Functor.whiskerRight ((endpt 1).app X) (SimplexWeights.coefficients I))
    (path_surj X I) (D.K I) (D.projective I hi) n x y

private theorem interval_of_products (P : D.Products)
    (hn : P.Compatible) (hu : P.Unital) (hc : P.Symmetric) (ha : P.Associative)
    (hK : ∀ I, (D.K I).IsStrictlyLE 0) (he : P.Augmented) :
    Nonempty Interval :=
  ⟨interval D _ (P.preservesConstants hn hu hc ha hK he)⟩

private theorem exists_interval : Nonempty Interval := by
  let R := CommRingCat.of Habiro
  let o : Cell.Orders := fun I => by
    letI : Fintype I := FintypeCat.fintype
    exact LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let P := Cell.products R o
  refine interval_of_products (Cell.diagram R o) P
    (P.compatible_iff.mpr ?_) (P.unital_iff.mpr ?_) (P.symmetric_iff.mpr ?_)
    (P.associative_iff.mpr ?_) (Cell.diagram_bounded R o) (P.augmented_iff.mpr ?_)
  · exact fun {_ _ _ _} => Cell.products_compatible_apply R o
  · exact Cell.products_unital_explicit R o
  · exact Cell.products_symmetric R o
  · exact Cell.products_associative R o
  · exact Cell.products_augmented R o

end

private theorem weak_level {X Y : CA} {f : X ⟶ Y} (hf : WH f) (I : FI) (hI : Nonempty I) :
    QuasiIso (f.app I) := by
  let i : oneI ↪ I := ⟨fun _ => hI.some, fun _ _ _ => Subsingleton.elim _ _⟩
  have := X.positive i ⟨0⟩
  rw [← quasiIso_iff_comp_left (X.rename i), f.natural]
  exact quasiIso_comp _ _ (hφ := hf) (hφ' := Y.positive i ⟨0⟩)

private theorem retract {X Y : CA} {s : X ⟶ Y} {a : Y ⟶ X}
    (hs : WH s) (e : s ≫ a = 𝟙 _) : WH a := by
  have : QuasiIso ((Ev).map s) := hs
  change QuasiIso ((Ev).map a)
  rw [← quasiIso_iff_comp_left ((Ev).map s), ← Functor.map_comp, e, (Ev).map_id]
  infer_instance

private theorem trivial_b (D : Interval) (A : CA) : Trivial (D.b.app A) := by
  intro I hi
  refine ⟨weak_level (retract (D.const A) (D.right A)) I hi, fun n y => ?_⟩
  obtain ⟨z, -, hz⟩ := D.lift A I hi n y y
  exact ⟨z, hz⟩

section
variable {J : Type 1} [Category.{0} J]
local notation "W" => diagramEquivalences (WH) J

private theorem compW {A B C : J ⥤ CA} {u : A ⟶ B} {v : B ⟶ C} (hu : W u) (hv : W v) :
    W (u ≫ v) := fun j => quasiIso_comp _ _ (hφ := hu j) (hφ' := hv j)

private theorem cancelW {A B C : J ⥤ CA} {u : A ⟶ B} {v : B ⟶ C}
    (h : W (u ≫ v)) (hv : W v) : W u := by
  intro j
  have : QuasiIso ((Ev).map (v.app j)) := hv j
  exact (quasiIso_iff_comp_right _ ((Ev).map (v.app j))).mp (h j)

private theorem weak_trivial {A B : J ⥤ CA} {g : B ⟶ A} (hg : ∀ j, Trivial (g.app j)) : W g :=
  fun j => (hg j oneI ⟨0⟩).1

private theorem lifts_trivial {A B : J ⥤ CA} {g : B ⟶ A} (hg : ∀ j, Trivial (g.app j)) :
    Lifts (W) g := by
  intro X f
  obtain ⟨D, i, k, h, hi, -⟩ := pull f g hg
  exact ⟨D, i, k, weak_trivial hi, h⟩

private theorem endpoints (D : Interval) (C : J ⥤ CA) :
    (W).Q.map (Functor.whiskerLeft C D.a) = (W).Q.map (Functor.whiskerLeft C D.b) := by
  let s := Functor.whiskerLeft C D.s
  have h : W s := fun j => D.const (C.obj j)
  have := (W).Q_inverts _ h
  apply (cancel_epi ((W).Q.map s)).mp
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (W).Q.map (NatTrans.ext (funext fun j =>
    (D.left (C.obj j)).trans (D.right (C.obj j)).symm))

/-- Replace a weak map into the base by a map surjective in positive
levels over the constant total of the base. -/
private theorem replace_weak (D : Interval) {B C : J ⥤ CA} (w : B ⟶ C) (hw : W w) :
    ∃ (Z : J ⥤ CA) (l : Z ⟶ B) (r : Z ⟶ C ⋙ D.Q), (∀ j, Trivial (r.app j)) ∧
      (∀ j, Trivial (l.app j)) ∧
      (∃ i : B ⟶ Z, i ≫ l = 𝟙 B ∧ i ≫ r = w ≫ Functor.whiskerLeft C D.η) ∧
      (W).Q.map r = (W).Q.map (l ≫ w ≫ Functor.whiskerLeft C D.η) := by
  let e := Functor.whiskerLeft C D.η
  let a := Functor.whiskerLeft C D.a
  let b := Functor.whiskerLeft C D.b
  have he : W e := fun _ => D.weak _
  have ha : W a := fun _ => retract (D.const _) (D.left _)
  have hb (j) : Trivial (b.app j) := trivial_b D _
  obtain ⟨Z, l, t, h, hl, lift, hp⟩ := pull (w ≫ e) b hb
  have ht : W (t ≫ b) := h ▸ compW (weak_trivial hl) (compW hw he)
  have hr := compW (cancelW ht (weak_trivial hb)) ha
  refine ⟨Z, l, t ≫ a, ?_, hl, ?_, ?_⟩
  · intro j I hi
    refine ⟨weak_level (hr j) I hi, fun n x => ?_⟩
    obtain ⟨z, hz, hy⟩ := D.lift (C.obj j) I hi n x 0
    obtain ⟨y, -, ey⟩ := hp j I n 0 z ((map_zero _).trans hy.symm)
    refine ⟨y, ?_⟩
    exact (congrArg ((a.app j).app I |>.f n) ey).trans hz
  · let s := Functor.whiskerLeft C D.s
    have hb' : s ≫ b = 𝟙 _ := NatTrans.ext (funext fun _ => D.right _)
    have ha' : s ≫ a = 𝟙 _ := NatTrans.ext (funext fun _ => D.left _)
    obtain ⟨i, hi, hit⟩ := lift (𝟙 _) ((w ≫ e) ≫ s) (by
      rw [Category.id_comp, Category.assoc, hb', Category.comp_id])
    exact ⟨i, hi, by rw [← Category.assoc, hit, Category.assoc, ha', Category.comp_id]⟩
  · erw [h, Functor.map_comp, Functor.map_comp _ t, endpoints D C]

/-- A weak map and the identity of its target admit factorizations through
the same comparison map, using only sections of trivial maps and trivial maps. -/
public theorem generate {B C : J ⥤ CA} (w : B ⟶ C) (hw : W w) :
    ∃ (Y : J ⥤ CA) (e : C ⟶ Y),
      (∃ (P : J ⥤ CA) (l : P ⟶ C) (r : P ⟶ Y) (i : C ⟶ P),
        (∀ j, Trivial (l.app j)) ∧ (∀ j, Trivial (r.app j)) ∧ i ≫ l = 𝟙 C ∧ i ≫ r = e) ∧
      ∃ (P : J ⥤ CA) (l : P ⟶ B) (r : P ⟶ Y) (i : B ⟶ P),
        (∀ j, Trivial (l.app j)) ∧ (∀ j, Trivial (r.app j)) ∧ i ≫ l = 𝟙 B ∧ i ≫ r = w ≫ e := by
  obtain ⟨D⟩ := exists_interval
  obtain ⟨Z, l, r, hr, hl, ⟨i, hil, hir⟩, -⟩ := replace_weak D w hw
  obtain ⟨T, p, q, hq, hp, ⟨k, hkp, hkq⟩, -⟩ := replace_weak D (𝟙 C) (fun _ => quasiIso_of_isIso _)
  exact ⟨_, _, ⟨T, p, q, k, hp, hq, hkp, hkq.trans (Category.id_comp _)⟩,
    Z, l, r, i, hl, hr, hil, hir⟩

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. Replace a cospan of
algebra diagrams by a span, using paths and pullbacks in positive levels. -/
public theorem squares : Squares (W) := by
  obtain ⟨D⟩ := exists_interval
  intro A B C f w hw
  let e := Functor.whiskerLeft C D.η
  obtain ⟨Z, l, r, hr, -, -, er⟩ := replace_weak D w hw
  obtain ⟨T, i, k, hik, hi, -⟩ := pull (f ≫ e) r hr
  refine ⟨T, i, k ≫ l, weak_trivial hi, lifts_trivial hi, ?_⟩
  have he : W e := fun _ => D.weak _
  have := (W).Q_inverts _ he
  apply (cancel_mono ((W).Q.map e)).mp
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hik, Functor.map_comp, er]
  erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc]

end
end Masullo.Complete.CrystallineSite.QOmegaAlgebra.Spans
