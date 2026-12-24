module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Coproduct
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Generators

/-!
# The all-arity simplicial action on the actual replacement

The operation for every permutation word is a map of unbounded complexes.
The coproduct universal property and homogeneous generation reduce the
action laws to the formulas on labelled external products.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Limits MonoidalCategory HomologicalComplex Masullo.ADII.Higher
  BarrattEccles Labelled Equiv Opposite
open scoped Mixed Simplicial TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R} {s t : SimplexCategory}
  {r m : ℕ} {k : Fin r → ℕ}

/-- Interpret an element in a level as a coefficient. -/
@[expose] def asCoeff (A : ChainAlgebra R) (I : FintypeCat.{0})
    (x : Element (R := R) (A.level I)) : Coeff A I := ⟨x.deg,x.val⟩

section Linearization

private theorem linearize (A : ChainAlgebra R) {U : Type} (I : Fin r → FintypeCat.{0})
    (e : ∀ i, I i → U) :
    ∃ (J : FintypeCat.{0}) (a : J → U)
      (f : many (fun i ↦ A.level (I i)) ⟶ A.level J), ∀ x : ∀ i, Coeff A (I i),
        fold (fun i ↦ ⟨I i, e i, x i⟩) (List.finRange r) =
          (⟨J,a,asCoeff A J ((Element.pack fun i ↦ (x i).elem).map f)⟩ : Labelled A U) := by
  induction r with
  | zero =>
    refine ⟨FintypeCat.of (Fin 0), Fin.elim0, unitChain A, fun x ↦ ?_⟩
    erw [Element.pack, unitChain_one]
    rfl
  | succ r ih =>
    obtain ⟨J,a,f,h⟩ := ih (fun i ↦ I i.succ) (fun i ↦ e i.succ)
    refine ⟨FintypeCat.of (Sum (I 0) J), Sum.elim (e 0) a,
      (𝟙 _ ⊗ₘ f) ≫ mulChain A (I 0) J, fun x ↦ ?_⟩
    rw [List.finRange_succ, fold, fold_map, h (fun i ↦ x i.succ)]
    erw [Element.pack, Element.map_comp, Element.tensor]
    let y := asCoeff A J ((Element.pack fun i : Fin r ↦ (x i.succ).elem).map f)
    have he := mulChain_pair A (I 0) J (x 0) y
    exact congrArg (fun z ↦ Labelled.mk (FintypeCat.of (Sum (I 0) J))
      (Sum.elim (e 0) a) (asCoeff A _ z)) he.symm

variable (A) {F : Fin r → Flag s} {w : Fin (s.len+1) → Perm (Fin r)}
  {G : Flag s} (L : Flag.Layout F w G)

private theorem linearize_layout :
    ∃ f : many (fun i ↦ A.level (F i).start) ⟶ A.level G.start,
      ∀ x : ∀ i, Coeff A (F i).start,
        (Element.pack (fun i ↦ (x i).elem)).map f = (L.aggregate x).elem := by
  obtain ⟨J,a,f,h⟩ := linearize A (fun i ↦ (F i).start) (fun i ↦ L.leg i)
  have he (x : ∀ i, Coeff A (F i).start) :
      fold (L.input x) (List.finRange r) =
        (⟨J,a,asCoeff A J ((Element.pack fun i ↦ (x i).elem).map f)⟩ : Labelled A G.start) := h x
  have ha : Function.Injective a := by
    let x : ∀ i, Coeff A (F i).start := fun _ ↦ ⟨0,0⟩
    have hx := L.label_injective x
    rw [he x] at hx
    exact hx
  refine ⟨f ≫ A.rename (I := J) (J := G.start) ⟨a,ha⟩, fun x ↦ ?_⟩
  unfold Flag.Layout.aggregate
  simp only [he]
  rfl

/-- The external product as a chain map on any tuple of flag summands. -/
def external (L : Flag.Layout F w G) :
    many (fun i ↦ A.level (F i).start) ⟶ A.level G.start :=
  (linearize_layout A L).choose

theorem external_pack (x : ∀ i, Coeff A (F i).start) :
    (Element.pack fun i ↦ (x i).elem).map (external A L) = (L.aggregate x).elem :=
  (linearize_layout A L).choose_spec x

end Linearization

variable (A) (a : («EΣ» r).obj (op s))

/-- Operation of one simplex on the entire tensor of rows. -/
def rowAction : many (fun _ : Fin r ↦ row A s) ⟶ row A s :=
  Cofan.IsColimit.desc
    (Distribution.power (ι A (s := s)) (coproductIsCoproduct _) r) fun F ↦
      external A (Flag.layout F (word _ _ a)) ≫ ι A _

theorem rowAction_ι (F : Fin r → Flag s) :
    manyMap (fun i ↦ ι A (F i)) ≫ rowAction A a =
      external A (Flag.layout F (word _ _ a)) ≫ ι A _ :=
  Cofan.IsColimit.fac (Distribution.power (ι A (s := s)) (coproductIsCoproduct _) r)
    (fun F ↦ external A (Flag.layout F (word _ _ a)) ≫ ι A _) F

/-- Homogeneous element in the indicated coproduct summand. -/
@[expose] def insert (F : Flag s) (x : Coeff A F.start) : Element (R := R) (row A s) :=
  x.elem.map (ι A F)

theorem rowAction_pack (F : Fin r → Flag s) (x : ∀ i, Coeff A (F i).start) :
    (Element.pack fun i ↦ insert A (F i) (x i)).map (rowAction A a) =
      insert A (Flag.collect F (word _ _ a)) ((Flag.layout F (word _ _ a)).aggregate x) := by
  unfold insert
  rw [← Element.pack_map, ← Element.map_comp, rowAction_ι, Element.map_comp, external_pack]

theorem rowAction_layout {F : Fin r → Flag s} {G : Flag s} (L : Flag.Layout F (word _ _ a) G)
    (x : ∀ i, Coeff A (F i).start) :
    (Element.pack fun i ↦ insert A (F i) (x i)).map (rowAction A a) = insert A G (L.aggregate x) := by
  have h := L.unique (Flag.layout F _)
  subst G
  rw [rowAction_pack, L.aggregate_unique x (Flag.layout F _)]

theorem rows_ext {Y : CochainComplex (ModuleCat.{0} R) ℤ}
    {f g : many (fun _ : Fin r ↦ row A s) ⟶ Y}
    (h : ∀ (F : Fin r → Flag s) (x : ∀ i, Coeff A (F i).start),
      (Element.pack fun i ↦ insert A (F i) (x i)).map f =
        (Element.pack fun i ↦ insert A (F i) (x i)).map g) : f = g := by
  refine Cofan.IsColimit.hom_ext
    (Distribution.power (ι A (s := s)) (coproductIsCoproduct _) r) _ _ fun F ↦ ?_
  change manyMap (fun i ↦ ι A (F i)) ≫ f = manyMap (fun i ↦ ι A (F i)) ≫ g
  refine Element.pack_generates.ext fun x ↦ ?_
  rw [Element.map_comp, Element.map_comp, Element.pack_map]
  exact h F (fun i ↦ asCoeff A _ (x i))

theorem insert_restrict (g : t ⟶ s) (G : Flag s) (x : Coeff A G.start) :
    (insert A G x).map (restrict A g) =
      insert A (G.pull g) (x.rename (J := (G.pull g).start)
        (G.arrow (Fin.zero_le (g.toOrderHom 0)))) := by
  unfold insert
  rw [← Element.map_comp, ι_restrict]; rfl

theorem rowAction_restrict (g : t ⟶ s) :
    rowAction A a ≫ restrict A g =
      manyMap (fun _ : Fin r ↦ restrict A g) ≫ rowAction A ((«EΣ» r).map g.op a) := by
  refine rows_ext A fun F x ↦ ?_
  rw [Element.map_comp, rowAction_pack, insert_restrict, Element.map_comp, Element.pack_map,
    Flag.Layout.aggregate_pull]
  simp only [insert_restrict]
  exact (rowAction_layout A ((«EΣ» r).map g.op a)
    ((Flag.layout F (word _ _ a)).pull g) _).symm

theorem insert_map {A : ChainAlgebra R} (f : A ⟶ B) (G : Flag s) (x : Coeff A G.start) :
    (insert A G x).map (rowMap f s) = insert B G (x.map f) := by
  unfold insert
  rw [← Element.map_comp, ι_rowMap]; rfl

theorem rowAction_natural {A : ChainAlgebra R} (f : A ⟶ B) :
    rowAction A a ≫ rowMap f s =
      manyMap (fun _ : Fin r ↦ rowMap f s) ≫ rowAction B a := by
  refine rows_ext A fun F x ↦ ?_
  rw [Element.map_comp, rowAction_pack, insert_map, Element.map_comp, Element.pack_map,
    Flag.Layout.aggregate_natural]
  simp only [insert_map, rowAction_pack]

theorem rowAction_unit :
    rowAction A ((word _ (op s)).symm (fun _ ↦ (1 : Perm (Fin 1)))) =
      (ρ_ (row A s)).hom := by
  refine rows_ext A fun F x ↦ ?_
  have hf : F = fun _ ↦ F 0 := funext fun i ↦ congrArg F (Subsingleton.elim _ _)
  generalize F 0 = G at hf
  subst F
  have hx : x = fun _ ↦ x 0 := funext fun i ↦ congrArg x (Subsingleton.elim i 0)
  generalize x 0 = y at hx
  subst x
  erw [rowAction_layout A ((word _ (op s)).symm (fun _ ↦ (1 : Perm (Fin 1))))
    (Flag.singleton G) (fun _ ↦ y), Flag.Layout.aggregate_unit]
  let z := insert A G y
  change z = (z.pair (Element.one R)).map (ρ_ (row A s)).hom
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (ι_rightUnitor_hom_f (row A s) z.deg)) (z.val ⊗ₜ[R] (1:R))
  have hu : z.pair (Element.one R) =
      ⟨z.deg, ιTensorObj (row A s) _ z.deg 0 _ (add_zero _) (z.val ⊗ₜ[R] (1:R))⟩ := by
    have aux (n : ℤ) (e : z.deg+(Element.one R).deg = n) :
        z.pair (Element.one R) =
          ⟨n, ιTensorObj (row A s) (𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ)) _ _ n e (z.val ⊗ₜ[R] (Element.one R).val)⟩ := by subst n; rfl
    exact aux _ (add_zero _)
  rw [hu]
  exact (congrArg (Element.mk z.deg) (he.trans (one_smul R z.val))).symm

end Masullo.Complete.EInfinity.InjectionBar
