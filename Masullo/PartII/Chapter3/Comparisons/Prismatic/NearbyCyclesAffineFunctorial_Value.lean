module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Fibre

/-!
# Additive functors and finite fibres

Used for Complete, Theorem II.3.8.4.1, p. 211. An additive functor commutes with the mapping cones
which define `finiteFibre`. The isomorphism `fibreValue` is explicit. It is natural in the map, in the
functor and in the coefficients, and it is compatible with the sections `finiteSection`.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyRoof

open CategoryTheory Category Limits CochainComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

section Cones

private theorem cone_ext {X Y W : CochainComplex C ℤ} {r : X ⟶ Y} {f g : W ⟶ mappingCone r}
    (h₁ : ∀ n, f.f n ≫ (mappingCone.fst r).val.v n (n + 1) rfl =
      g.f n ≫ (mappingCone.fst r).val.v n (n + 1) rfl)
    (h₂ : ∀ n, f.f n ≫ (mappingCone.snd r).v n n (add_zero n) =
      g.f n ≫ (mappingCone.snd r).v n n (add_zero n)) : f = g :=
  HomologicalComplex.hom_ext _ _ fun n =>
    (mappingCone.ext_to_iff r n (n + 1) rfl _ _).mpr ⟨h₁ n, h₂ n⟩

private def coneIso {X Y X' Y' : CochainComplex C ℤ} (r : X ⟶ Y) (r' : X' ⟶ Y') (a : X ≅ X')
    (b : Y ≅ Y') (h : r ≫ b.hom = a.hom ≫ r') : mappingCone r ≅ mappingCone r' where
  hom := mappingCone.map r r' a.hom b.hom h
  inv := mappingCone.map r' r a.inv b.inv (by rw [Iso.eq_inv_comp, ← assoc, ← h, assoc,
    Iso.hom_inv_id, comp_id])
  hom_inv_id := by
    rw [← mappingCone.map_comp]
    simp only [Iso.hom_inv_id]
    exact mappingCone.map_id _
  inv_hom_id := by
    rw [← mappingCone.map_comp]
    simp only [Iso.inv_hom_id]
    exact mappingCone.map_id _

variable (E E' : C ⥤ D) [E.Additive] [E'.Additive]

local notation "Ê" => E.mapHomologicalComplex (ComplexShape.up ℤ)

private theorem map_fst {X Y : CochainComplex C ℤ} (r : X ⟶ Y) (n : ℤ) :
    (mappingCone.mapHomologicalComplexIso r E).hom.f n ≫
        (mappingCone.fst ((Ê).map r)).val.v n (n + 1) rfl =
      E.map ((mappingCone.fst r).val.v n (n + 1) rfl) := by
  dsimp [mappingCone.mapHomologicalComplexIso]
  simp [mappingCone.mapHomologicalComplexXIso_eq r E n (n + 1) rfl]

private theorem map_snd {X Y : CochainComplex C ℤ} (r : X ⟶ Y) (n : ℤ) :
    (mappingCone.mapHomologicalComplexIso r E).hom.f n ≫
        (mappingCone.snd ((Ê).map r)).v n n (add_zero n) =
      E.map ((mappingCone.snd r).v n n (add_zero n)) := by
  dsimp [mappingCone.mapHomologicalComplexIso]
  simp [mappingCone.mapHomologicalComplexXIso_eq r E n (n + 1) rfl]

private theorem map_scalar (m : ℕ) (X : CochainComplex C ℤ) : (Ê).map (m • 𝟙 X) = m • 𝟙 ((Ê).obj X) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

private theorem scalar_square (m : ℕ) (X : CochainComplex C ℤ) :
    (Ê).map (m • 𝟙 X) ≫ (Iso.refl ((Ê).obj X)).hom =
      (Iso.refl ((Ê).obj X)).hom ≫ (m • 𝟙 ((Ê).obj X)) := by
  rw [map_scalar]
  exact (comp_id _).trans (id_comp _).symm

/-- An additive functor commutes with the reduction of a complex modulo `m`. -/
def scalarValue (m : ℕ) (X : CochainComplex C ℤ) :
    (Ê).obj (mappingCone (m • 𝟙 X)) ≅ mappingCone (m • 𝟙 ((Ê).obj X)) :=
  mappingCone.mapHomologicalComplexIso (m • 𝟙 X) E ≪≫
    coneIso _ _ (Iso.refl _) (Iso.refl _) (scalar_square E m X)

theorem scalarValue_fst (m : ℕ) (X : CochainComplex C ℤ) (n : ℤ) :
    (scalarValue E m X).hom.f n ≫ (mappingCone.fst (m • 𝟙 ((Ê).obj X))).val.v n (n + 1) rfl =
      E.map ((mappingCone.fst (m • 𝟙 X)).val.v n (n + 1) rfl) := by
  refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (coneMap_fst_v _ _ _ _ (scalar_square E m X) n _ rfl)).trans ?_)
  exact (assoc _ _ _).symm.trans ((comp_id _).trans (map_fst E _ n))

theorem scalarValue_snd (m : ℕ) (X : CochainComplex C ℤ) (n : ℤ) :
    (scalarValue E m X).hom.f n ≫ (mappingCone.snd (m • 𝟙 ((Ê).obj X))).v n n (add_zero n) =
      E.map ((mappingCone.snd (m • 𝟙 X)).v n n (add_zero n)) := by
  refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (coneMap_snd_v _ _ _ _ (scalar_square E m X) n)).trans ?_)
  exact (assoc _ _ _).symm.trans ((comp_id _).trans (map_snd E _ n))

/-- Maps of reductions whose components are natural commute with `scalarValue`. -/
private theorem scalarValue_map {X Y : CochainComplex C ℤ} (k m : ℕ) (a b : X ⟶ Y)
    (h : (k • 𝟙 X) ≫ b = a ≫ (m • 𝟙 Y)) (h' : (k • 𝟙 _) ≫ (Ê).map b = (Ê).map a ≫ (m • 𝟙 _)) :
    (Ê).map (mappingCone.map _ _ a b h) ≫ (scalarValue E m Y).hom =
      (scalarValue E k X).hom ≫ mappingCone.map _ _ ((Ê).map a) ((Ê).map b) h' := by
  apply cone_ext <;> intro n
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (scalarValue_fst E m Y n)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (coneMap_fst_v _ _ _ _ h' n _ rfl)).symm.trans
      (assoc _ _ _).symm)
    refine (E.map_comp _ _).symm.trans ((congrArg E.map (coneMap_fst_v _ _ _ _ h n _ rfl)).trans ?_)
    exact (E.map_comp _ _).trans ((congrArg (· ≫ _) (scalarValue_fst E k X n)).symm.trans (assoc _ _ _))
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (scalarValue_snd E m Y n)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (coneMap_snd_v _ _ _ _ h' n)).symm.trans (assoc _ _ _).symm)
    refine (E.map_comp _ _).symm.trans ((congrArg E.map (coneMap_snd_v _ _ _ _ h n)).trans ?_)
    exact (E.map_comp _ _).trans ((congrArg (· ≫ _) (scalarValue_snd E k X n)).symm.trans (assoc _ _ _))

theorem scalarValue_reduce (m : ℕ) {X Y : CochainComplex C ℤ} (a : X ⟶ Y) :
    (Ê).map (reduceMap m a) ≫ (scalarValue E m Y).hom =
      (scalarValue E m X).hom ≫ reduceMap m ((Ê).map a) :=
  scalarValue_map E m m a a _ _

theorem scalarValue_coeffStep (p m : ℕ) (X : CochainComplex C ℤ) :
    (Ê).map (coeffStep p m X) ≫ (scalarValue E m X).hom =
      (scalarValue E (m * p) X).hom ≫ coeffStep p m ((Ê).obj X) := by
  have h : ((m * p) • 𝟙 ((Ê).obj X)) ≫ (Ê).map (𝟙 X) = (Ê).map (p • 𝟙 X) ≫ (m • 𝟙 ((Ê).obj X)) := by
    rw [map_scalar, CategoryTheory.Functor.map_id, comp_id, Preadditive.nsmul_comp, id_comp, smul_smul,
      Nat.mul_comm]
  refine (scalarValue_map E (m * p) m (p • 𝟙 X) (𝟙 X) _ h).trans (congrArg (_ ≫ ·) ?_)
  unfold coeffStep
  congr 1
  · exact map_scalar E p X
  · exact CategoryTheory.Functor.map_id _ _

variable {E E'}

theorem scalarValue_functor (η : E ⟶ E') (m : ℕ) (X : CochainComplex C ℤ) :
    (NatTrans.mapHomologicalComplex η (.up ℤ)).app (mappingCone (m • 𝟙 X)) ≫ (scalarValue E' m X).hom =
      (scalarValue E m X).hom ≫ reduceMap m ((NatTrans.mapHomologicalComplex η (.up ℤ)).app X) := by
  apply cone_ext <;> intro n
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (scalarValue_fst E' m X n)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (coneMap_fst_v _ _ _ _ _ n _ rfl)).symm.trans (assoc _ _ _).symm)
    exact (η.naturality _).symm.trans ((congrArg (· ≫ _) (scalarValue_fst E m X n)).symm.trans (assoc _ _ _))
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (scalarValue_snd E' m X n)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (coneMap_snd_v _ _ _ _ _ n)).symm.trans (assoc _ _ _).symm)
    exact (η.naturality _).symm.trans ((congrArg (· ≫ _) (scalarValue_snd E m X n)).symm.trans (assoc _ _ _))

variable (E)

private def doubleValue (m : ℕ) {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    (Ê).obj (mappingCone (reduceMap m f)) ≅ mappingCone (reduceMap m ((Ê).map f)) :=
  mappingCone.mapHomologicalComplexIso (reduceMap m f) E ≪≫
    coneIso _ _ (scalarValue E m X) (scalarValue E m Y) (scalarValue_reduce E m f)

private theorem doubleValue_fst (m : ℕ) {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (n : ℤ) :
    (doubleValue E m f).hom.f n ≫ (mappingCone.fst (reduceMap m ((Ê).map f))).val.v n (n + 1) rfl =
      E.map ((mappingCone.fst (reduceMap m f)).val.v n (n + 1) rfl) ≫
        (scalarValue E m X).hom.f (n + 1) := by
  refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (coneMap_fst_v _ _ _ _ (scalarValue_reduce E m f) n _ rfl)).trans ?_)
  exact (assoc _ _ _).symm.trans (congrArg (· ≫ _) (map_fst E _ n))

private theorem doubleValue_snd (m : ℕ) {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (n : ℤ) :
    (doubleValue E m f).hom.f n ≫ (mappingCone.snd (reduceMap m ((Ê).map f))).v n n (add_zero n) =
      E.map ((mappingCone.snd (reduceMap m f)).v n n (add_zero n)) ≫ (scalarValue E m Y).hom.f n := by
  refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (coneMap_snd_v _ _ _ _ (scalarValue_reduce E m f) n)).trans ?_)
  exact (assoc _ _ _).symm.trans (congrArg (· ≫ _) (map_snd E _ n))

private theorem doubleValue_map (k m : ℕ) {X Y X' Y' : CochainComplex C ℤ} (f : X ⟶ Y) (g : X' ⟶ Y')
    (a : mappingCone (k • 𝟙 X) ⟶ mappingCone (m • 𝟙 X'))
    (b : mappingCone (k • 𝟙 Y) ⟶ mappingCone (m • 𝟙 Y')) (h : reduceMap k f ≫ b = a ≫ reduceMap m g)
    (a' : mappingCone (k • 𝟙 ((Ê).obj X)) ⟶ mappingCone (m • 𝟙 ((Ê).obj X')))
    (b' : mappingCone (k • 𝟙 ((Ê).obj Y)) ⟶ mappingCone (m • 𝟙 ((Ê).obj Y')))
    (h' : reduceMap k ((Ê).map f) ≫ b' = a' ≫ reduceMap m ((Ê).map g))
    (ha : (Ê).map a ≫ (scalarValue E m X').hom = (scalarValue E k X).hom ≫ a')
    (hb : (Ê).map b ≫ (scalarValue E m Y').hom = (scalarValue E k Y).hom ≫ b') :
    (Ê).map (mappingCone.map _ _ a b h) ≫ (doubleValue E m g).hom =
      (doubleValue E k f).hom ≫ mappingCone.map _ _ a' b' h' := by
  apply cone_ext <;> intro n
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (doubleValue_fst E m g n)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (coneMap_fst_v _ _ _ _ h' n _ rfl)).symm.trans
      (assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (doubleValue_fst E k f n)).symm.trans (assoc _ _ _))
    refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((E.map_comp _ _).symm.trans
      ((congrArg E.map (coneMap_fst_v _ _ _ _ h n _ rfl)).trans (E.map_comp _ _)))).trans ?_)
    exact (assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg (fun z => z.f (n + 1)) ha)).trans
      (assoc _ _ _).symm)
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (doubleValue_snd E m g n)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (coneMap_snd_v _ _ _ _ h' n)).symm.trans (assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (doubleValue_snd E k f n)).symm.trans (assoc _ _ _))
    refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((E.map_comp _ _).symm.trans
      ((congrArg E.map (coneMap_snd_v _ _ _ _ h n)).trans (E.map_comp _ _)))).trans ?_)
    exact (assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg (fun z => z.f n) hb)).trans
      (assoc _ _ _).symm)

variable {E}

private theorem doubleValue_functor (η : E ⟶ E') (m : ℕ) {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    (h : reduceMap m ((Ê).map f) ≫ reduceMap m ((NatTrans.mapHomologicalComplex η (.up ℤ)).app Y) =
      reduceMap m ((NatTrans.mapHomologicalComplex η (.up ℤ)).app X) ≫
        reduceMap m ((E'.mapHomologicalComplex (.up ℤ)).map f)) :
    (NatTrans.mapHomologicalComplex η (.up ℤ)).app (mappingCone (reduceMap m f)) ≫
        (doubleValue E' m f).hom = (doubleValue E m f).hom ≫ mappingCone.map _ _ _ _ h := by
  apply cone_ext <;> intro n
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (doubleValue_fst E' m f n)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (coneMap_fst_v _ _ _ _ h n _ rfl)).symm.trans
      (assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (doubleValue_fst E m f n)).symm.trans (assoc _ _ _))
    refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) (η.naturality _).symm).trans ?_)
    exact (assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg (fun z => z.f (n + 1))
      (scalarValue_functor η m X))).trans (assoc _ _ _).symm)
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (doubleValue_snd E' m f n)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (coneMap_snd_v _ _ _ _ h n)).symm.trans (assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (doubleValue_snd E m f n)).symm.trans (assoc _ _ _))
    refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) (η.naturality _).symm).trans ?_)
    exact (assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg (fun z => z.f n)
      (scalarValue_functor η m Y))).trans (assoc _ _ _).symm)

end Cones

section Fibres

variable (E E' : C ⥤ D) [E.Additive] [E'.Additive]

local notation "Ê" => E.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "s" => CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)
local notation "s'" => CategoryTheory.shiftFunctor (CochainComplex D ℤ) (-1 : ℤ)

/-- An additive functor commutes with the finite fibre of a map of complexes. -/
def fibreValue (m : ℕ) {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    (Ê).obj (finiteFibre m f) ≅ finiteFibre m ((Ê).map f) :=
  ((Ê).commShiftIso (-1 : ℤ)).app _ ≪≫ (s').mapIso (doubleValue E m f)

private theorem shifted {K L : CochainComplex C ℤ} {K' L' : CochainComplex D ℤ} (z : K ⟶ L)
    (k : (Ê).obj K ⟶ K') (l : (Ê).obj L ⟶ L') (z' : K' ⟶ L') (h : (Ê).map z ≫ l = k ≫ z') :
    (Ê).map ((s).map z) ≫ ((Ê).commShiftIso (-1 : ℤ)).hom.app L ≫ (s').map l =
      (((Ê).commShiftIso (-1 : ℤ)).hom.app K ≫ (s').map k) ≫ (s').map z' := by
  have n := ((Ê).commShiftIso (-1 : ℤ)).hom.naturality z
  refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans ?_)
  refine (assoc _ _ _).trans (Eq.trans ?_ (assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (((s').map_comp _ _).symm.trans ((congrArg (s').map h).trans ((s').map_comp _ _)))

/-- The isomorphism `fibreValue` is natural in the map of complexes. -/
theorem fibreValue_square (m : ℕ) {X Y X' Y' : CochainComplex C ℤ} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ g)
    (h' : (Ê).map f ≫ (Ê).map b = (Ê).map a ≫ (Ê).map g) :
    (Ê).map (fibreSquare m a b h) ≫ (fibreValue E m g).hom =
      (fibreValue E m f).hom ≫ fibreSquare m ((Ê).map a) ((Ê).map b) h' :=
  shifted E _ _ _ _ (doubleValue_map E m m f g _ _ _ _ _ _ (scalarValue_reduce E m a)
    (scalarValue_reduce E m b))

/-- The isomorphism `fibreValue` is compatible with reduction of the coefficients. -/
theorem fibreValue_step (p m : ℕ) {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    (Ê).map (finiteFibreStep p m f) ≫ (fibreValue E m f).hom =
      (fibreValue E (m * p) f).hom ≫ finiteFibreStep p m ((Ê).map f) :=
  shifted E _ _ _ _ (doubleValue_map E (m * p) m f f _ _ _ _ _ (reduceMap_step p m ((Ê).map f))
    (scalarValue_coeffStep E p m X) (scalarValue_coeffStep E p m Y))

variable {E E'}

/-- The isomorphism `fibreValue` is natural in the functor. -/
theorem fibreValue_functor (η : E ⟶ E') (m : ℕ) {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    (h : (Ê).map f ≫ (NatTrans.mapHomologicalComplex η (.up ℤ)).app Y =
      (NatTrans.mapHomologicalComplex η (.up ℤ)).app X ≫ (E'.mapHomologicalComplex (.up ℤ)).map f) :
    (NatTrans.mapHomologicalComplex η (.up ℤ)).app (finiteFibre m f) ≫ (fibreValue E' m f).hom =
      (fibreValue E m f).hom ≫ fibreSquare m ((NatTrans.mapHomologicalComplex η (.up ℤ)).app X)
        ((NatTrans.mapHomologicalComplex η (.up ℤ)).app Y) h := by
  have d := doubleValue_functor η m f ((reduceMap_comp m _ _).symm.trans
    ((congrArg (reduceMap m) h).trans (reduceMap_comp m _ _)))
  have c : (NatTrans.mapHomologicalComplex η (.up ℤ)).app ((s).obj (mappingCone (reduceMap m f))) ≫
      ((E'.mapHomologicalComplex (.up ℤ)).commShiftIso (-1 : ℤ)).hom.app _ =
      ((Ê).commShiftIso (-1 : ℤ)).hom.app _ ≫
        (s').map ((NatTrans.mapHomologicalComplex η (.up ℤ)).app _) :=
    HomologicalComplex.hom_ext _ _ fun n => (comp_id _).trans (id_comp _).symm
  refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) c).trans ?_)
  refine (assoc _ _ _).trans (Eq.trans ?_ (assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (((s').map_comp _ _).symm.trans ((congrArg (s').map d).trans ((s').map_comp _ _)))

variable (E)

private theorem fibreValue_fst (m : ℕ) {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (q : ℤ) :
    (fibreValue E m f).hom.f q ≫ (mappingCocone.fst (reduceMap m ((Ê).map f))).f q =
      E.map ((mappingCocone.fst (reduceMap m f)).f q) ≫ (scalarValue E m X).hom.f q := by
  have e : q + -1 + 1 = q := by lia
  have d (n : ℤ) (e : n + 1 = q) :
      (doubleValue E m f).hom.f n ≫ (mappingCone.fst (reduceMap m ((Ê).map f))).val.v n q e =
        E.map ((mappingCone.fst (reduceMap m f)).val.v n q e) ≫ (scalarValue E m X).hom.f q := by
    subst e
    exact doubleValue_fst E m f n
  rw [cocone_fst _ q e, cocone_fst _ q e]
  exact (congrArg (· ≫ _) (id_comp _)).trans (d (q + -1) e)

private theorem fibreValue_snd (m : ℕ) {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (q : ℤ) :
    (fibreValue E m f).hom.f q ≫ (mappingCocone.snd (reduceMap m ((Ê).map f))).v q (q + -1) rfl =
      E.map ((mappingCocone.snd (reduceMap m f)).v q (q + -1) rfl) ≫
        (scalarValue E m Y).hom.f (q + -1) := by
  rw [cocone_snd, cocone_snd]
  exact (congrArg (· ≫ _) (id_comp _)).trans (doubleValue_snd E m f (q + -1))

/-- The isomorphism `fibreValue` respects the sections given by invariant elements. -/
theorem fibreValue_section (m : ℕ) {X Y Z : CochainComplex C ℤ} (z : Z ⟶ X) (f : X ⟶ Y)
    (hz : z ≫ f = 0) (hz' : (Ê).map z ≫ (Ê).map f = 0) :
    (Ê).map (finiteSection m z f hz) ≫ (fibreValue E m f).hom =
      (scalarValue E m Z).hom ≫ finiteSection m ((Ê).map z) ((Ê).map f) hz' := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  apply cocone_ext (reduceMap m ((Ê).map f))
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibreValue_fst E m f q)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (mappingCocone.lift_f_fst_f _ _ _ _ q)).symm.trans
      (assoc _ _ _).symm)
    refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((E.map_comp _ _).symm.trans
      (congrArg E.map (mappingCocone.lift_f_fst_f _ _ _ _ q)))).trans ?_)
    exact congrArg (fun z => z.f q) (scalarValue_reduce E m z)
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibreValue_snd E m f q)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (mappingCocone.lift_f_snd_v _ _ _ _ q _ rfl)).symm.trans
      (assoc _ _ _).symm)
    refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((E.map_comp _ _).symm.trans
      (congrArg E.map (mappingCocone.lift_f_snd_v _ _ _ _ q _ rfl)))).trans ?_)
    simp

end Fibres

end Masullo.Foundations.PrismaticSite.NearbyRoof
