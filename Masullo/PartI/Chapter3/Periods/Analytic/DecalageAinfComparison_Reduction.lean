module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Derived
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.Linear

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Pretriangulated DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] (f : A)

section Reduction

variable (K : (CochainComplex (ModuleCat.{u} A) ℤ))

@[expose] public def reductionD (i : ℤ) :
    (K.X i × K.X (i+1)) →ₗ[A] (K.X (i+1) × K.X (i+1+1)) where
  toFun z := (K.d i (i+1) z.1 - f • z.2, -K.d (i+1) (i+1+1) z.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, Prod.mk_add_mk,
      neg_add, add_sub_add_comm]
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Prod.smul_mk,
      smul_neg, smul_sub, smul_comm f r]

public theorem reductionD_sq (i : ℤ) :
    ModuleCat.ofHom (reductionD f K i) ≫ ModuleCat.ofHom (reductionD f K (i+1)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (K.d (i+1) (i+1+1) (K.d i (i+1) x.1 - f • x.2) -
    f • (-K.d (i+1) (i+1+1) x.2), -K.d _ (i+1+1+1) (-K.d (i+1) (i+1+1) x.2)) = (0,0)
  rw [map_sub, map_smul, map_neg, smul_neg, K.d_comp_d_apply, K.d_comp_d_apply]
  simp

/-- The two-term Koszul reduction, with differential (dx − fy, −dy).
For a regular f this uses the resolution A → A of A/f with differential −f. -/
@[expose] public def koszulModObj : (CochainComplex (ModuleCat.{u} A) ℤ) :=
  CochainComplex.of (fun i => ModuleCat.of A (K.X i × K.X (i+1)))
    (fun i => ModuleCat.ofHom (reductionD f K i)) (reductionD_sq f K)

public theorem koszulMod_d (i : ℤ) (z : K.X i × K.X (i+1)) :
    (koszulModObj f K).d i (i+1) z =
      (K.d i (i+1) z.1 - f • z.2, -K.d (i+1) (i+1+1) z.2) := by
  exact ConcreteCategory.congr_hom (CochainComplex.of_d
    (fun j => ModuleCat.of A (K.X j × K.X (j+1)))
    (fun j => ModuleCat.ofHom (reductionD f K j)) i) z

@[expose] public def reductionMap {L : (CochainComplex (ModuleCat.{u} A) ℤ)}
    (g : K ⟶ L) : koszulModObj f K ⟶ koszulModObj f L where
  f i := ModuleCat.ofHom ((g.f i).hom.prodMap (g.f (i+1)).hom)
  comm' := by
    rintro i _ rfl
    simp only [koszulModObj, CochainComplex.of_d]
    apply ConcreteCategory.hom_ext
    intro z
    apply Prod.ext
    · change L.d i (i+1) (g.f i z.1) - f • g.f (i+1) z.2 = g.f (i+1) (K.d i (i+1) z.1 - f • z.2)
      rw [map_sub, map_smul, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, g.comm]
    · change -L.d (i+1) (i+1+1) (g.f (i+1) z.2) = g.f (i+1+1) (-K.d (i+1) (i+1+1) z.2)
      rw [map_neg, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, g.comm]

/-- The Koszul reduction on strict complexes. -/
@[expose] public def koszulModComplex :
    (CochainComplex (ModuleCat.{u} A) ℤ) ⥤ (CochainComplex (ModuleCat.{u} A) ℤ) where
  obj := koszulModObj f
  map {X} := reductionMap f X
  map_id _ := rfl
  map_comp _ _ := rfl

public theorem koszulMod_map {L : (CochainComplex (ModuleCat.{u} A) ℤ)}
    (g : K ⟶ L) (i : ℤ) (z : K.X i × K.X (i+1)) :
    ((koszulModComplex f).map g).f i z = (g.f i z.1, g.f (i+1) z.2) := rfl

private def redIn : K ⟶ koszulModObj f K where
  f i := ModuleCat.ofHom (LinearMap.inl A _ _)
  comm' := by
    rintro i _ rfl
    simp only [koszulModObj, CochainComplex.of_d]
    apply ConcreteCategory.hom_ext
    intro x
    change (K.d i (i+1) x - f • 0, -K.d (i+1) (i+1+1) 0) = (K.d i (i+1) x, (0 : K.X (i+1+1)))
    rw [smul_zero, map_zero, neg_zero, sub_zero]

private def redOut : koszulModObj f K ⟶ K⟦(1 : ℤ)⟧ where
  f i := ModuleCat.ofHom (LinearMap.snd A _ _)
  comm' := by
    rintro i _ rfl
    simp only [koszulModObj, CochainComplex.of_d, shiftFunctor_obj_d',
      Int.negOnePow_one, Units.neg_smul, one_smul]
    rfl

private def redSeq : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ) :=
  ShortComplex.mk (redIn f K) (redOut f K) (by ext; rfl)

private theorem redExact : (redSeq f K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  apply ModuleCat.shortComplex_shortExact
  · intro z
    change z.2 = 0 ↔ ∃ y : K.X i, (y, (0 : K.X (i+1))) = z
    exact ⟨fun h => ⟨z.1,Prod.ext rfl h.symm⟩, by rintro ⟨y,rfl⟩; rfl⟩
  · exact fun x y h => congrArg Prod.fst h
  · exact fun y => ⟨(0,y),rfl⟩

private theorem redInverts :
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ)).IsInvertedBy (koszulModComplex f ⋙ Q) := by
  intro X Y g hg
  change QuasiIso g at hg
  let a : redSeq f X ⟶ redSeq f Y :=
    { τ₁ := g
      τ₂ := reductionMap f X g
      τ₃ := g⟦(1 : ℤ)⟧'
      comm₁₂ := by
        ext i x
        exact Prod.ext rfl (map_zero (g.f (i+1)).hom).symm
      comm₂₃ := by ext; rfl }
  exact isIso₂_of_isIso₁₃ (triangleOfSES.map (redExact f X) (redExact f Y) a)
    (triangleOfSES_distinguished _) (triangleOfSES_distinguished _)
    (show IsIso (Q.map g) by infer_instance)
    (show IsIso (Q.map (g⟦(1 : ℤ)⟧')) by infer_instance)

end Reduction

/-- Derived reduction via the two-term Koszul complex of f. -/
public def koszulMod : (DerivedCategory (ModuleCat.{u} A)) ⥤ (DerivedCategory (ModuleCat.{u} A)) :=
  Localization.lift _ (redInverts f) Q

/-- The natural computation of reduction before localization. -/
public def koszulModFactors : Q ⋙ koszulMod f ≅ koszulModComplex f ⋙ Q :=
  Localization.fac _ (redInverts f) Q

/-- The functor computing cohomology after derived reduction. -/
public def modHomology (i : ℤ) : (DerivedCategory (ModuleCat.{u} A)) ⥤ (ModuleCat.{u} A) :=
  koszulMod f ⋙ (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i)

/-- The natural computation of cohomology after reduction. -/
public def modHomologyFactors (i : ℤ) :
    Q ⋙ modHomology f i ≅
      koszulModComplex f ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (.up ℤ) i :=
  Functor.isoWhiskerRight (koszulModFactors f) ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i)) ≪≫
    Functor.isoWhiskerLeft (koszulModComplex f) (homologyFunctorFactors _ i)

section ReductionTriangle

variable (K : (CochainComplex (ModuleCat.{u} A) ℤ))

private def redSplitting (i : ℤ) :
    ((redSeq f K).map (HomologicalComplex.eval _ _ i)).Splitting where
  r := ModuleCat.ofHom (LinearMap.fst A (K.X i) (K.X (i+1)))
  s := ModuleCat.ofHom (LinearMap.inr A (K.X i) (K.X (i+1)))
  f_r := rfl
  s_g := rfl
  id := by
    apply ConcreteCategory.hom_ext
    intro z
    exact Prod.ext (add_zero z.1) (zero_add z.2)

private theorem redConnecting :
    homOfDegreewiseSplit (redSeq f K) (redSplitting f K) = -(f • 𝟙 K)⟦(1 : ℤ)⟧' := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [homOfDegreewiseSplit_f]
  apply ConcreteCategory.hom_ext
  intro x
  change ((koszulModObj f K).d i (i+1) (0,x)).1 = -(f • (x : K.X (i+1)))
  rw [koszulMod_d, map_zero, zero_sub]
  rfl

private theorem reduction_distinguished :
    Q.mapTriangle.obj (Triangle.mk (f • 𝟙 K) (redIn f K) (redOut f K)) ∈ distTriang _ := by
  let T := Triangle.mk (f • 𝟙 K) (redIn f K) (redOut f K)
  have h : T.rotate = triangleOfDegreewiseSplit (redSeq f K) (redSplitting f K) := by
    unfold triangleOfDegreewiseSplit
    rw [redConnecting]
    rfl
  rw [rotate_distinguished_triangle, rotate_distinguished_triangle, rotate_distinguished_triangle]
  refine isomorphic_distinguished _ (mappingCone_triangle_distinguished
    (homOfDegreewiseSplit (redSeq f K) (redSplitting f K))) _
    ((rotate _).mapIso ((rotate _).mapIso (Q.mapTriangleRotateIso.app T) ≪≫
      Q.mapTriangleRotateIso.app T.rotate) ≪≫ Q.mapTriangleRotateIso.app T.rotate.rotate ≪≫
      Q.mapTriangle.mapIso ?_)
  change T.rotate.rotate.rotate ≅ _
  rw [h]
  exact triangleOfDegreewiseSplitRotateRotateIso (redSeq f K) (redSplitting f K)

/-- Koszul reduction is the third object in the multiplication triangle. -/
public theorem koszulMod_triangle (X : (DerivedCategory (ModuleCat.{u} A))) :
    ∃ (a : X ⟶ (koszulMod f).obj X) (b : (koszulMod f).obj X ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (f • 𝟙 X) a b ∈ distTriang _ := by
  let K := Q.objPreimage X
  let e : X ≅ Q.obj K := (Q.objObjPreimageIso X).symm
  let v : (koszulMod f).obj X ≅ Q.obj (koszulModObj f K) :=
    (koszulMod f).mapIso e ≪≫ (koszulModFactors f).app K
  let b : Q.obj (koszulModObj f K) ⟶ (Q.obj K)⟦(1 : ℤ)⟧ :=
    Q.map (redOut f K) ≫ (Q.commShiftIso (1 : ℤ)).hom.app K
  refine ⟨e.hom ≫ Q.map (redIn f K) ≫ v.inv, v.hom ≫ b ≫ e.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ (reduction_distinguished f K) _
      (Triangle.isoMk _ _ e e v ?_ ?_ ?_)⟩
  · change (f • 𝟙 X) ≫ e.hom = e.hom ≫ Q.map (f • 𝟙 K)
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id]
  · change (e.hom ≫ Q.map (redIn f K) ≫ v.inv) ≫ v.hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · change (v.hom ≫ b ≫ e.inv⟦(1 : ℤ)⟧') ≫ e.hom⟦(1 : ℤ)⟧' = v.hom ≫ b
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

end ReductionTriangle

section Classes

variable (K : (CochainComplex (ModuleCat.{u} A) ℤ)) (i : ℤ)

private def redEmbedding : etaTerm f K i →ₗ[A] (koszulModObj f K).X i :=
  (etaTerm f K i).subtype

private theorem redClosed (z : etaTerm f K i) : (koszulModObj f K).d i (i+1) z.val = 0 := by
  rw [koszulMod_d, z.property.1, z.property.2, sub_self, neg_zero]
  rfl

/-- Pairs in η are cocycles of the derived reduction. -/
public def reductionClass : etaTerm f K i →ₗ[A] (koszulModObj f K).homology i :=
  (koszulModObj f K).moduleCatHomologyClass (next ℤ i) (redEmbedding f K i)
    (redClosed f K i)

public theorem reductionClass_surj : Function.Surjective (reductionClass f K i) := by
  apply HomologicalComplex.moduleCatHomologyClass_surjective
  intro z hz
  have hz' := (koszulMod_d f K i z).symm.trans hz
  exact ⟨⟨z, sub_eq_zero.mp (congrArg Prod.fst hz'), neg_eq_zero.mp (congrArg Prod.snd hz')⟩,rfl⟩

public theorem reductionClass_zero (z : etaTerm f K (i+1)) :
    reductionClass f K (i+1) z = 0 ↔
      ∃ (a : K.X i) (b : K.X (i+1)), K.d i (i+1) a - f • b = z.val.1 ∧
        -K.d (i+1) (i+1+1) b = z.val.2 := by
  refine Iff.trans ((koszulModObj f K).moduleCatHomologyClass_eq_zero_iff (next ℤ (i+1))
    (redEmbedding f K (i+1)) (redClosed f K (i+1))
    (show (ComplexShape.up ℤ).prev (i+1) = i by simp) z) ?_
  constructor
  · rintro ⟨w,hw⟩
    have e := (koszulMod_d f K i w).symm.trans hw
    exact ⟨w.1,w.2,congrArg Prod.fst e,congrArg Prod.snd e⟩
  · rintro ⟨a,b,ha,hb⟩
    exact ⟨(a,b), (koszulMod_d f K i (a,b)).trans (Prod.ext ha hb)⟩

public theorem reductionClass_map {L : (CochainComplex (ModuleCat.{u} A) ℤ)} (g : K ⟶ L) (z : etaTerm f K i) :
    HomologicalComplex.homologyMap ((koszulModComplex f).map g) i (reductionClass f K i z) =
      reductionClass f L i (etaMap f g i z) :=
  HomologicalComplex.homologyMap_moduleCatHomologyClass (next ℤ i)
    (K := koszulModObj f K) (redEmbedding f K i) (redClosed f K i) (reductionMap f K g)
    (redEmbedding f L i) (redClosed f L i) (etaMap f g i) (fun _ => rfl) z

end Classes

end Masullo.Foundations.PrismaticSite.AOmega
