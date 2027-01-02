module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Unit

/-!
# Maps of finite fibres

Used for Complete, Theorem II.3.8.4.1, p. 211. The complex `finiteFibre m f` is the fibre of a map
of complexes `f` after derived reduction modulo `m`. A commutative square of complexes induces a map
of finite fibres. This is strictly functorial, and strictly compatible with the reduction of
coefficients `finiteFibreStep` and with the sections `finiteSection`.

We give two criteria for such a map to be a quasi-isomorphism: both sides of the square are
quasi-isomorphisms, or the square adds the identity of a complex as a direct summand.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyRoof

open CategoryTheory Category Limits CochainComplex Pretriangulated

variable {C : Type*} [Category* C] [Abelian C]
variable {A B A' B' A'' B'' : CochainComplex C ℤ}

section Reduce

theorem reduceMap_comp (m : ℕ) (f : A ⟶ B) (g : B ⟶ A') :
    reduceMap m (f ≫ g) = reduceMap m f ≫ reduceMap m g := by
  unfold reduceMap
  rw [← mappingCone.map_comp]

theorem reduceMap_id (m : ℕ) (A : CochainComplex C ℤ) : reduceMap m (𝟙 A) = 𝟙 _ := by
  unfold reduceMap
  exact mappingCone.map_id _

theorem reduceMap_add (m : ℕ) (f g : A ⟶ B) :
    reduceMap m (f + g) = reduceMap m f + reduceMap m g := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  simp [reduceMap, mappingCone.map]

theorem quasiIso_reduceMap (m : ℕ) (f : A ⟶ B) (hf : QuasiIso f) : QuasiIso (reduceMap m f) := by
  have e := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  exact isIso₃_of_isIso₁₂
    (DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap (m • 𝟙 A) (m • 𝟙 B) f f (by
      rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, id_comp, comp_id])))
    (DerivedCategory.mappingCone_triangle_distinguished _)
    (DerivedCategory.mappingCone_triangle_distinguished _) e e

end Reduce

section Square

/-- The map of finite fibres induced by a commutative square. -/
@[expose] def fibreSquare (m : ℕ) {f : A ⟶ B} {g : A' ⟶ B'} (a : A ⟶ A') (b : B ⟶ B')
    (h : f ≫ b = a ≫ g) : finiteFibre m f ⟶ finiteFibre m g :=
  (mappingCone.map (reduceMap m f) (reduceMap m g) (reduceMap m a) (reduceMap m b)
    ((reduceMap_comp m f b).symm.trans ((congrArg (reduceMap m) h).trans (reduceMap_comp m a g))))⟦(-1 : ℤ)⟧'

variable {f : A ⟶ B} {g : A' ⟶ B'} {k : A'' ⟶ B''}

theorem fibreSquare_id (m : ℕ) (f : A ⟶ B) (h : f ≫ 𝟙 B = 𝟙 A ≫ f) :
    fibreSquare m (𝟙 A) (𝟙 B) h = 𝟙 _ := by
  unfold fibreSquare
  refine (congrArg (fun z => z⟦(-1 : ℤ)⟧') (?_ : _ = 𝟙 _)).trans (CategoryTheory.Functor.map_id _ _)
  simp only [reduceMap_id]
  exact mappingCone.map_id _

theorem fibreSquare_comp (m : ℕ) (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ g)
    (a' : A' ⟶ A'') (b' : B' ⟶ B'') (h' : g ≫ b' = a' ≫ k)
    (h'' : f ≫ b ≫ b' = (a ≫ a') ≫ k) :
    fibreSquare m a b h ≫ fibreSquare m a' b' h' = fibreSquare m (a ≫ a') (b ≫ b') h'' := by
  refine ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map_comp _ _).symm.trans
    (congrArg (fun z => z⟦(-1 : ℤ)⟧') ?_)
  rw [← mappingCone.map_comp]
  simp only [reduceMap_comp]

/-- Two composites of squares with the same sides give the same map. -/
theorem fibreSquare_comm (m : ℕ) {A₁ B₁ : CochainComplex C ℤ} {l : A₁ ⟶ B₁}
    {a : A ⟶ A'} {b : B ⟶ B'} (h : f ≫ b = a ≫ g) {a' : A' ⟶ A''} {b' : B' ⟶ B''}
    (h' : g ≫ b' = a' ≫ k) {c : A ⟶ A₁} {d : B ⟶ B₁} (e : f ≫ d = c ≫ l)
    {c' : A₁ ⟶ A''} {d' : B₁ ⟶ B''} (e' : l ≫ d' = c' ≫ k) (ha : a ≫ a' = c ≫ c')
    (hb : b ≫ b' = d ≫ d') :
    fibreSquare m a b h ≫ fibreSquare m a' b' h' = fibreSquare m c d e ≫ fibreSquare m c' d' e' := by
  have h₁ : f ≫ b ≫ b' = (a ≫ a') ≫ k := by rw [← assoc, h, assoc, h', assoc]
  have h₂ : f ≫ d ≫ d' = (c ≫ c') ≫ k := by rw [← assoc, e, assoc, e', assoc]
  rw [fibreSquare_comp m a b h a' b' h' h₁, fibreSquare_comp m c d e c' d' e' h₂]
  simp only [ha, hb]

/-- The map of finite fibres is compatible with reduction of the coefficients. -/
theorem fibreSquare_step (p m : ℕ) (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ g) :
    fibreSquare (m * p) a b h ≫ finiteFibreStep p m g =
      finiteFibreStep p m f ≫ fibreSquare m a b h := by
  let s := CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)
  refine (s.map_comp _ _).symm.trans ((congrArg (fun z => z⟦(-1 : ℤ)⟧') ?_).trans (s.map_comp _ _))
  rw [← mappingCone.map_comp, ← mappingCone.map_comp]
  simp only [reduceMap_step]

/-- The first component of a map of mapping cones. -/
theorem coneMap_fst_v {X Y X' Y' : CochainComplex C ℤ} (r : X ⟶ Y) (r' : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (h : r ≫ b = a ≫ r') (n q : ℤ) (e : n + 1 = q) :
    (mappingCone.map r r' a b h).f n ≫ (mappingCone.fst r').val.v n q e =
      (mappingCone.fst r).val.v n q e ≫ a.f q := by
  rw [mappingCone.ext_from_iff _ q n e]
  simp [mappingCone.map]

/-- The second component of a map of mapping cones. -/
theorem coneMap_snd_v {X Y X' Y' : CochainComplex C ℤ} (r : X ⟶ Y) (r' : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (h : r ≫ b = a ≫ r') (n : ℤ) :
    (mappingCone.map r r' a b h).f n ≫ (mappingCone.snd r').v n n (add_zero n) =
      (mappingCone.snd r).v n n (add_zero n) ≫ b.f n := by
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  simp [mappingCone.map]

/-- The first component of the cocone is that of the shifted cone. -/
theorem cocone_fst {X Y : CochainComplex C ℤ} (r : X ⟶ Y) (q : ℤ) (e : q + -1 + 1 = q) :
    (mappingCocone.fst r).f q = (mappingCone.fst r).val.v (q + -1) q e := by
  simp [mappingCocone.fst, HomComplex.Cochain.leftShift_v (n := 1) _ _ _ _ _ q _ (q + -1) e]
  rfl

/-- The second component of the cocone is that of the shifted cone. -/
theorem cocone_snd {X Y : CochainComplex C ℤ} (r : X ⟶ Y) (q : ℤ) :
    (mappingCocone.snd r).v q (q + -1) rfl = (mappingCone.snd r).v (q + -1) (q + -1) (add_zero _) := by
  refine (HomComplex.Cochain.leftShift_v (mappingCone.snd r) (-1) (-1) (zero_add _) q (q + -1) rfl
    (q + -1) (add_zero (q + -1))).trans ?_
  simp [Int.negOnePow_even 2 ⟨1, rfl⟩]

private theorem coneMap_fst {X Y X' Y' : CochainComplex C ℤ} (r : X ⟶ Y) (r' : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (h : r ≫ b = a ≫ r') (q : ℤ) :
    ((mappingCone.map r r' a b h)⟦(-1 : ℤ)⟧').f q ≫ (mappingCocone.fst r').f q =
      (mappingCocone.fst r).f q ≫ a.f q := by
  have e : q + -1 + 1 = q := by lia
  rw [cocone_fst r q e, cocone_fst r' q e]
  exact coneMap_fst_v r r' a b h (q + -1) q e

private theorem coneMap_snd {X Y X' Y' : CochainComplex C ℤ} (r : X ⟶ Y) (r' : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (h : r ≫ b = a ≫ r') (q : ℤ) :
    ((mappingCone.map r r' a b h)⟦(-1 : ℤ)⟧').f q ≫ (mappingCocone.snd r').v q (q + -1) rfl =
      (mappingCocone.snd r).v q (q + -1) rfl ≫ b.f (q + -1) := by
  rw [cocone_snd r q, cocone_snd r' q]
  exact coneMap_snd_v r r' a b h (q + -1)

/-- Two maps to a mapping cocone agree if their two components agree. -/
theorem cocone_ext {X Y W : CochainComplex C ℤ} (r : X ⟶ Y) {q : ℤ}
    {x y : W.X q ⟶ (mappingCocone r).X q}
    (h₁ : x ≫ (mappingCocone.fst r).f q = y ≫ (mappingCocone.fst r).f q)
    (h₂ : x ≫ (mappingCocone.snd r).v q (q + -1) rfl = y ≫ (mappingCocone.snd r).v q (q + -1) rfl) :
    x = y := by
  rw [← comp_id x, ← comp_id y, ← mappingCocone.id_X r q (q + -1) rfl, Preadditive.comp_add,
    Preadditive.comp_add, reassoc_of% h₁, reassoc_of% h₂]

/-- The map of finite fibres is compatible with strictly invariant sections. -/
theorem finiteSection_square (m : ℕ) {Z : CochainComplex C ℤ} (z : Z ⟶ A) (hz : z ≫ f = 0)
    (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ g) (z' : Z ⟶ A') (hz' : z' ≫ g = 0)
    (e : z ≫ a = z') :
    finiteSection m z f hz ≫ fibreSquare m a b h = finiteSection m z' g hz' := by
  subst e
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  apply cocone_ext (reduceMap m g)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coneMap_fst _ _ _ _ _ q)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (mappingCocone.lift_f_fst_f _ _ _ _ q)).trans ?_)
    refine Eq.trans ?_ (mappingCocone.lift_f_fst_f _ _ _ _ q).symm
    exact congrArg (fun w => w.f q) (reduceMap_comp m z a).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coneMap_snd _ _ _ _ _ q)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (mappingCocone.lift_f_snd_v _ _ _ _ q _ rfl)).trans ?_)
    refine Eq.trans ?_ (mappingCocone.lift_f_snd_v _ _ _ _ q _ rfl).symm
    simp

/-- Precomposition of an invariant section. -/
theorem finiteSection_precomp {K L Z Z' : CochainComplex C ℤ} (m : ℕ) (s : Z' ⟶ Z) (z : Z ⟶ K)
    (f : K ⟶ L) (hz : z ≫ f = 0) (hz' : (s ≫ z) ≫ f = 0) :
    reduceMap m s ≫ finiteSection m z f hz = finiteSection m (s ≫ z) f hz' := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  apply cocone_ext (reduceMap m f)
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (mappingCocone.lift_f_fst_f _ _ _ _ q)).trans ?_)
    refine Eq.trans ?_ (mappingCocone.lift_f_fst_f _ _ _ _ q).symm
    exact congrArg (fun w => w.f q) (reduceMap_comp m s z).symm
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (mappingCocone.lift_f_snd_v _ _ _ _ q _ rfl)).trans ?_)
    refine Eq.trans ?_ (mappingCocone.lift_f_snd_v _ _ _ _ q _ rfl).symm
    simp

end Square

section QuasiIso

variable {f : A ⟶ B} {g : A' ⟶ B'}

private theorem shift_quasiIso {X Y : CochainComplex C ℤ} (r : X ⟶ Y) (h : QuasiIso r) (n : ℤ) :
    QuasiIso (r⟦n⟧') := by
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  have e := (DerivedCategory.Q.commShiftIso (C := CochainComplex C ℤ) n).hom.naturality r
  have h' : IsIso (DerivedCategory.Q.map (r⟦n⟧') ≫ (DerivedCategory.Q.commShiftIso n).hom.app Y) := by
    refine (congrArg (fun z => IsIso z) e).mpr ?_
    have : IsIso ((DerivedCategory.Q.map r)⟦n⟧') := inferInstance
    exact IsIso.comp_isIso' inferInstance this
  exact IsIso.of_isIso_comp_right _ ((DerivedCategory.Q.commShiftIso n).hom.app Y)

/-- It is enough that the two sides are quasi-isomorphisms after derived reduction. -/
theorem quasiIso_fibreSquare_of_reduce (m : ℕ) (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ g)
    (ha : QuasiIso (reduceMap m a)) (hb : QuasiIso (reduceMap m b)) :
    QuasiIso (fibreSquare m a b h) := by
  have ea := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ha
  have eb := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hb
  refine shift_quasiIso _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp ?_) (-1)
  exact isIso₃_of_isIso₁₂
    (DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap _ _ (reduceMap m a) (reduceMap m b)
      ((reduceMap_comp m f b).symm.trans ((congrArg (reduceMap m) h).trans (reduceMap_comp m a g)))))
    (DerivedCategory.mappingCone_triangle_distinguished _)
    (DerivedCategory.mappingCone_triangle_distinguished _) ea eb

/-- A square whose two sides are quasi-isomorphisms induces a quasi-isomorphism. -/
theorem quasiIso_fibreSquare (m : ℕ) (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ g)
    (ha : QuasiIso a) (hb : QuasiIso b) : QuasiIso (fibreSquare m a b h) :=
  quasiIso_fibreSquare_of_reduce m a b h (quasiIso_reduceMap m a ha) (quasiIso_reduceMap m b hb)

theorem fibreSquare_add (m : ℕ) (a a' : A ⟶ A') (b b' : B ⟶ B') (h : f ≫ b = a ≫ g)
    (h' : f ≫ b' = a' ≫ g) (h'' : f ≫ (b + b') = (a + a') ≫ g) :
    fibreSquare m (a + a') (b + b') h'' = fibreSquare m a b h + fibreSquare m a' b' h' := by
  refine Eq.trans ?_ ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map_add)
  refine congrArg (fun z => z⟦(-1 : ℤ)⟧') (HomologicalComplex.hom_ext _ _ fun n => ?_)
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  simp [reduceMap_add, mappingCone.map]

/-- The finite fibre of an identity is acyclic. -/
theorem isZero_finiteFibre_id (m : ℕ) (A : CochainComplex C ℤ) :
    IsZero (DerivedCategory.Q.obj (finiteFibre m (𝟙 A))) := by
  have h : IsZero (DerivedCategory.Q.obj (mappingCone (reduceMap m (𝟙 A)))) := by
    have hi : IsIso (DerivedCategory.Q.map (reduceMap m (𝟙 A))) := by
      rw [reduceMap_id]
      infer_instance
    exact Triangle.isZero₃_of_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished _) hi
  exact (Functor.map_isZero (CategoryTheory.shiftFunctor _ (-1 : ℤ)) h).of_iso
    ((DerivedCategory.Q.commShiftIso (-1 : ℤ)).app _)

/-- If a square has a retraction, and the complementary idempotent factors through the identity
of a complex, then it induces a quasi-isomorphism of finite fibres. -/
theorem quasiIso_fibreSquare_of_summand (m : ℕ) (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ g)
    (r : A' ⟶ A) (s : B' ⟶ B) (h' : g ≫ s = r ≫ f) (hr : a ≫ r = 𝟙 _) (hs : b ≫ s = 𝟙 _)
    {K : CochainComplex C ℤ} (c : A' ⟶ K) (d : B' ⟶ K) (k : g ≫ d = c ≫ 𝟙 K)
    (c' : K ⟶ A') (d' : K ⟶ B') (k' : 𝟙 K ≫ d' = c' ≫ g)
    (ha : r ≫ a + c ≫ c' = 𝟙 _) (hb : s ≫ b + d ≫ d' = 𝟙 _) : QuasiIso (fibreSquare m a b h) := by
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  let Q := DerivedCategory.Q (C := C)
  have e₁ : fibreSquare m a b h ≫ fibreSquare m r s h' = 𝟙 _ := by
    have t : f ≫ b ≫ s = (a ≫ r) ≫ f := by rw [hr, hs, id_comp, comp_id]
    rw [fibreSquare_comp m a b h r s h' t]
    simp only [hr, hs]
    exact fibreSquare_id m f _
  have t₁ : g ≫ s ≫ b = (r ≫ a) ≫ g := by rw [← assoc, h', assoc, h, assoc]
  have t₂ : g ≫ d ≫ d' = (c ≫ c') ≫ g := by rw [← assoc, k, comp_id, assoc, ← k', id_comp]
  have e₂ : fibreSquare m r s h' ≫ fibreSquare m a b h +
      fibreSquare m c d k ≫ fibreSquare m c' d' k' = 𝟙 _ := by
    rw [fibreSquare_comp m r s h' a b h t₁, fibreSquare_comp m c d k c' d' k' t₂,
      ← fibreSquare_add m _ _ _ _ t₁ t₂ (by rw [Preadditive.comp_add, t₁, t₂, Preadditive.add_comp])]
    simp only [ha, hb]
    exact fibreSquare_id m g _
  refine ⟨Q.map (fibreSquare m r s h'), ?_, ?_⟩
  · rw [← Q.map_comp, e₁, Q.map_id]
  · have z : Q.map (fibreSquare m c d k ≫ fibreSquare m c' d' k') = 0 := by
      rw [Q.map_comp, (isZero_finiteFibre_id m K).eq_of_tgt (Q.map (fibreSquare m c d k)) 0, zero_comp]
    have q := congrArg Q.map e₂
    rw [Q.map_add, z, add_zero, Q.map_comp, Q.map_id] at q
    exact q

end QuasiIso

end Masullo.Foundations.PrismaticSite.NearbyRoof
