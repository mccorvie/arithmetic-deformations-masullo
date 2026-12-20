module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Diagram

/-! Complete, Part II, §§II.1.6.1–II.1.6.2, p. 155, as used in §II.3.1.1, p. 173.

The filtered colimit of the Čech–Alexander algebras over the finite generating sets, as a functor
of the smooth algebra, and the complexes of normalized cochains. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate

open CategoryTheory Limits Masullo.ADIV

variable {A : Type} [CommRing A] {G : AllOrders.Prism A}

/-- Paper: Complete §II.1.6.2, p. 155. Any two finite generating sets have a common enlargement,
and a smooth algebra has at least one. -/
theorem generatingSet_filtered (R : SmoothAlg G) : IsFiltered (GeneratingSet R) := by
  classical
  let _ : Algebra.Smooth (A ⧸ G.I) R.obj := R.property
  obtain ⟨v, hv⟩ := (inferInstance : Algebra.FiniteType (A ⧸ G.I) R.obj).out
  refine { nonempty := ⟨⟨v, hv⟩⟩, cocone_objs := ?_, cocone_maps := ?_ }
  · intro V W
    have hle : V.val ⊆ V.val ∪ W.val := Finset.subset_union_left
    let Z : GeneratingSet R := ⟨V.val ∪ W.val,
      top_unique (V.property.symm.trans_le (Algebra.adjoin_mono hle))⟩
    exact ⟨Z, homOfLE hle, homOfLE Finset.subset_union_right, trivial⟩
  · intro V W f g
    exact ⟨W, 𝟙 W, Subsingleton.elim _ _⟩

/-- Paper: Complete §II.1.6.2, p. 155. For `f : R → R'` and `V` there is a generating set
`V' ⊇ f(V)`. -/
theorem exists_target {R R' : SmoothAlg G} (f : R ⟶ R') (V : GeneratingSet R) :
    ∃ W : GeneratingSet R', ∀ v ∈ V.val, f.hom.hom v ∈ W.val := by
  classical
  let _ := generatingSet_filtered R'
  obtain ⟨W⟩ := IsFiltered.nonempty (C := GeneratingSet R')
  have hle : (W.val : Set R'.obj) ⊆ (W.val ∪ V.val.image f.hom.hom : Finset R'.obj) :=
    Finset.coe_subset.mpr Finset.subset_union_left
  exact ⟨⟨W.val ∪ V.val.image f.hom.hom,
    top_unique (W.property.symm.trans_le (Algebra.adjoin_mono hle))⟩,
    fun v hv => Finset.mem_union_right _ (Finset.mem_image_of_mem f.hom.hom hv)⟩

variable (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The algebras `D^•_{U,V}` of a fixed `R`, over
the poset of generating sets. -/
@[expose] def stages (R : SmoothAlg G) :
    GeneratingSet R ⥤ CosimplicialObject (CommAlgCat.{0} A) :=
  Pair.inclusion R ⋙ fixedAlgebra N k

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The cosimplicial algebra `colim_V D^•_{U,V}`.
By exactness of filtered colimits its normalized cochains are `C_{H_A}(R) = colim_V C_{H_A,V}(R)`. -/
@[expose] def colimitObj (R : SmoothAlg G) : CosimplicialObject (CommAlgCat.{0} A) :=
  colimit (stages N k R)

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The map from the algebra of one generating set
to the colimit. -/
@[expose] def toColimit (R : SmoothAlg G) (V : GeneratingSet R) :
    (fixedAlgebra N k).obj ⟨R, V⟩ ⟶ colimitObj N k R :=
  colimit.ι (stages N k R) V

private theorem toColimit_w {C : Pair G} {R : SmoothAlg G} {W Z : GeneratingSet R}
    (g : C ⟶ ⟨R, W⟩) (j : W ⟶ Z) (g' : C ⟶ ⟨R, Z⟩) (h : g'.base = g.base) :
    (fixedAlgebra N k).map g ≫ toColimit N k R W =
      (fixedAlgebra N k).map g' ≫ toColimit N k R Z := by
  have h1 : g' = g ≫ (Pair.inclusion R).map j :=
    Pair.Hom.ext (h.trans (Category.comp_id _).symm)
  have h2 : (fixedAlgebra N k).map ((Pair.inclusion R).map j) ≫ toColimit N k R Z =
      toColimit N k R W := colimit.w (stages N k R) j
  have h3 : (fixedAlgebra N k).map (g ≫ (Pair.inclusion R).map j) =
      (fixedAlgebra N k).map g ≫ (fixedAlgebra N k).map ((Pair.inclusion R).map j) :=
    (fixedAlgebra N k).map_comp g ((Pair.inclusion R).map j)
  rw [h1]
  exact ((congrArg (· ≫ toColimit N k R Z) h3).trans ((Category.assoc _ _ _).trans
    (congrArg ((fixedAlgebra N k).map g ≫ ·) h2))).symm

private theorem toColimit_independent {C : Pair G} {R : SmoothAlg G} {W W' : GeneratingSet R}
    (g : C ⟶ ⟨R, W⟩) (g' : C ⟶ ⟨R, W'⟩) (h : g.base = g'.base) :
    (fixedAlgebra N k).map g ≫ toColimit N k R W =
      (fixedAlgebra N k).map g' ≫ toColimit N k R W' := by
  let _ := generatingSet_filtered R
  let j := IsFiltered.leftToMax W W'
  let j' := IsFiltered.rightToMax W W'
  exact (toColimit_w N k g j (g ≫ (Pair.inclusion R).map j) (Category.comp_id _)).trans
    (toColimit_w N k g' j' (g ≫ (Pair.inclusion R).map j)
      ((Category.comp_id _).trans h)).symm

/-- Paper: Complete §II.1.6.2, p. 155. A map `f : R → R'` induces a map of the colimits,
independent of the choice of `V' ⊇ f(V)`. -/
theorem exists_colimitMap {R R' : SmoothAlg G} (f : R ⟶ R') :
    ∃! η : colimitObj N k R ⟶ colimitObj N k R',
      ∀ (V : GeneratingSet R) (W : GeneratingSet R') (h : ∀ v ∈ V.val, f.hom.hom v ∈ W.val),
        toColimit N k R V ≫ η =
          (fixedAlgebra N k).map (⟨f, h⟩ : Pair.Hom ⟨R, V⟩ ⟨R', W⟩) ≫ toColimit N k R' W := by
  classical
  let W := fun V => (exists_target f V).choose
  let hW := fun V => (exists_target f V).choose_spec
  let g := fun V => (⟨f, hW V⟩ : Pair.Hom ⟨R, V⟩ ⟨R', W V⟩)
  let c : Cocone (stages N k R) :=
    { pt := colimitObj N k R'
      ι :=
        { app := fun V => (fixedAlgebra N k).map (g V) ≫ toColimit N k R' (W V)
          naturality := fun V V' i => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine (Category.assoc _ _ _).symm.trans ?_
            refine (congrArg (· ≫ toColimit N k R' (W V'))
              ((fixedAlgebra N k).map_comp ((Pair.inclusion R).map i) (g V')).symm).trans ?_
            exact toColimit_independent N k ((Pair.inclusion R).map i ≫ g V') (g V)
              (Category.id_comp _) } }
  refine ⟨colimit.desc (stages N k R) c, fun V Z h => ?_, fun η hη => ?_⟩
  · exact (colimit.ι_desc c V).trans (toColimit_independent N k (g V) _ rfl)
  · exact colimit.hom_ext fun V => (hη V (W V) (hW V)).trans (colimit.ι_desc c V).symm

/-- Paper: Complete §II.1.6.2, p. 155. The map of colimits induced by `f`. -/
@[expose] def colimitMap {R R' : SmoothAlg G} (f : R ⟶ R') :
    colimitObj N k R ⟶ colimitObj N k R' := (exists_colimitMap N k f).exists.choose

/-- Paper: Complete §II.1.6.2, p. 155. The induced map is the substitution on every generating
set. -/
theorem toColimit_map {R R' : SmoothAlg G} (f : R ⟶ R') (V : GeneratingSet R)
    (W : GeneratingSet R') (h : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) :
    toColimit N k R V ≫ colimitMap N k f =
      (fixedAlgebra N k).map (⟨f, h⟩ : Pair.Hom ⟨R, V⟩ ⟨R', W⟩) ≫ toColimit N k R' W :=
  (exists_colimitMap N k f).exists.choose_spec V W h

/-- The maps of colimits preserve identities. -/
theorem colimitMap_id (R : SmoothAlg G) : colimitMap N k (𝟙 R) = 𝟙 _ := by
  refine colimit.hom_ext fun V => ?_
  refine (toColimit_map N k (𝟙 R) V V fun _ h => h).trans ?_
  refine (congrArg (· ≫ toColimit N k R V) ((fixedAlgebra N k).map_id ⟨R, V⟩)).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The maps of colimits compose. -/
theorem colimitMap_comp {R R' R'' : SmoothAlg G} (f : R ⟶ R') (g : R' ⟶ R'') :
    colimitMap N k (f ≫ g) = colimitMap N k f ≫ colimitMap N k g := by
  refine colimit.hom_ext fun V => ?_
  obtain ⟨W, hW⟩ := exists_target f V
  obtain ⟨Z, hZ⟩ := exists_target g W
  let u : (⟨R, V⟩ : Pair G) ⟶ ⟨R', W⟩ := ⟨f, hW⟩
  let v : (⟨R', W⟩ : Pair G) ⟶ ⟨R'', Z⟩ := ⟨g, hZ⟩
  have h1 : toColimit N k R V ≫ colimitMap N k f =
      (fixedAlgebra N k).map u ≫ toColimit N k R' W := toColimit_map N k f V W hW
  have h2 : toColimit N k R' W ≫ colimitMap N k g =
      (fixedAlgebra N k).map v ≫ toColimit N k R'' Z := toColimit_map N k g W Z hZ
  have h3 : toColimit N k R V ≫ colimitMap N k (f ≫ g) =
      (fixedAlgebra N k).map (u ≫ v) ≫ toColimit N k R'' Z :=
    toColimit_map N k (f ≫ g) V Z _
  have h4 : (fixedAlgebra N k).map (u ≫ v) =
      (fixedAlgebra N k).map u ≫ (fixedAlgebra N k).map v := (fixedAlgebra N k).map_comp u v
  refine h3.trans ((congrArg (· ≫ toColimit N k R'' Z) h4).trans ?_)
  refine ((Category.assoc _ _ _).trans (congrArg ((fixedAlgebra N k).map u ≫ ·) h2.symm)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ colimitMap N k g) h1.symm).trans (Category.assoc _ _ _))

/-- Paper: Complete Equation (II.1.6.1.1) and §II.1.6.2, p. 155. The cosimplicial algebra
`colim_V D^•_{U,V}` as a functor of the smooth algebra `R`. -/
@[expose] def colimitAlgebra : SmoothAlg G ⥤ CosimplicialObject (CommAlgCat.{0} A) where
  obj := colimitObj N k
  map := colimitMap N k
  map_id := colimitMap_id N k
  map_comp := colimitMap_comp N k

/-! ### Normalized cochains -/

/-- A diagram of nonnegative complexes as a complex of diagrams. -/
@[expose] def complexOfDiagrams {D V : Type*} [Category* D] [Category* V] [Preadditive V]
    (F : D ⥤ CochainComplex V ℕ) : CochainComplex (D ⥤ V) ℕ where
  X n := F ⋙ HomologicalComplex.eval _ _ n
  d i j := Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j)
  shape i j h := NatTrans.ext (funext fun x => (F.obj x).shape i j h)
  d_comp_d' i j l _ _ := NatTrans.ext (funext fun x => (F.obj x).d_comp_d i j l)

/-- The value of the complex of diagrams at an object. -/
theorem complexOfDiagrams_X {D V : Type*} [Category* D] [Category* V] [Preadditive V]
    (F : D ⥤ CochainComplex V ℕ) (n : ℕ) (x : D) :
    ((complexOfDiagrams F).X n).obj x = (F.obj x).X n := by rfl

variable (A) in
/-- The underlying cosimplicial `A`-module of a cosimplicial `A`-algebra. -/
@[expose] def underlyingModule :
    CosimplicialObject (CommAlgCat.{0} A) ⥤ CosimplicialObject (ModuleCat.{0} A) :=
  (Functor.whiskeringRight _ _ _).obj
    (forget₂ (CommAlgCat.{0} A) (AlgCat.{0} A) ⋙ forget₂ (AlgCat.{0} A) (ModuleCat.{0} A))

variable (A) in
/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The totalization `Tot` of a cosimplicial
`A`-algebra by normalized cochains, in nonnegative degrees. -/
@[expose] def cochainsNat :
    CosimplicialObject (CommAlgCat.{0} A) ⥤ CochainComplex (ModuleCat.{0} A) ℕ :=
  HomologicalComplex.asFunctor (Chapter2.normalizedCochains (underlyingModule A))

variable (A) in
/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The totalization as a complex indexed by the
integers, zero in negative degrees. -/
@[expose] def cochains :
    CosimplicialObject (CommAlgCat.{0} A) ⥤ CochainComplex (ModuleCat.{0} A) ℤ :=
  cochainsNat A ⋙ ComplexShape.embeddingUpNat.extendFunctor _

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The element of the cosimplicial algebra in
degree `n` underlying a normalized cochain of degree `n`. -/
@[expose] def cochainValue (B : CosimplicialObject (CommAlgCat.{0} A)) (n : ℕ) :
    ((cochains A).obj B).X (n : ℤ) →ₗ[A] B.obj (.mk n) :=
  (ADIII.cosimplicialNormSubmodule ((underlyingModule A).obj B) n).subtype ∘ₗ
    (((cochainsNat A).obj B).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom.hom

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. A normalized cochain is determined by its
underlying element. -/
theorem cochainValue_injective (B : CosimplicialObject (CommAlgCat.{0} A)) (n : ℕ) :
    Function.Injective (cochainValue B n) := by
  refine (Submodule.subtype_injective _).comp ?_
  exact ((((cochainsNat A).obj B).extendXIso ComplexShape.embeddingUpNat (i := n)
    (i' := (n : ℤ)) rfl).toLinearEquiv).injective

end Masullo.PartII.Chapter3.UncompletedHodgeTate
