module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsRealize

/-!
# Maps from an extension of scalars to cochains on strings

Complete, Theorem II.3.7.1.2, pp. 202–203 (setup). Restriction of scalars commutes with the complex
of cochains on strings (`restrictedStrings`). For a flat map `φ : A → S`, a universal map from
cochains on strings over `A` to the restriction of an object `Y` over `S`, and a map of diagrams
`O ⟶ res D`, there is a unique corresponding map from `Y` to the cochains on strings of `D`, and it
is the totalization of the termwise adjoint map (`exists_stringMap`). A class in degree zero of a
complex of cochains on strings is determined by its values at the vertices (`stringTotal_hom_ext`).
-/

public section
noncomputable section

namespace Masullo.ADIV.StringCobar

open CategoryTheory CategoryTheory.Limits
open Masullo.ADIV.PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard

universe u

section Projections

open HomologicalComplex CompletedSupplements

variable {A : Type u} [CommRing A] {K P : CochainComplex (ModuleCat.{u + 1} A) ℕ}
  {M M' : ModuleCat.{u + 1} A}

/-- The projection in degree zero after a map of complexes. -/
theorem projection_pre (g : K ⟶ P) (r : P.X 0 ⟶ M) :
    DerivedCategory.Q.map (extendMap g ComplexShape.embeddingUpNat) ≫
      degreeZeroProjection (K := P) r = degreeZeroProjection (K := K) (g.f 0 ≫ r) := by
  simp only [degreeZeroProjection, ← Functor.map_comp, ← Category.assoc, ← extendMap_comp]
  congr 3
  apply (CochainComplex.toSingle₀Equiv _ _).injective
  rfl

private theorem csa_single (g : M ⟶ M') :
    extendMap ((single _ (.up ℕ) 0).map g) ComplexShape.embeddingUpNat ≫
    (extendSingleIso ComplexShape.embeddingUpNat M' 0 0 rfl).hom =
    (extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl).hom ≫ (single _ (.up ℤ) 0).map g := by
  apply to_single_hom_ext
  rw [comp_f, comp_f, extendMap_f _ ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl]
  simp only [extendSingleIso_hom_f, single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

/-- The projection in degree zero followed by a map of modules. -/
theorem projection_post (x : K.X 0 ⟶ M) (g : M ⟶ M') :
    degreeZeroProjection (K := K) x ≫ (DerivedCategory.singleFunctor _ 0).map g =
      degreeZeroProjection (K := K) (x ≫ g) := by
  have h := csa_single g
  unfold degreeZeroProjection
  rw [← DerivedCategory.Q_map_single_map, ← Functor.map_comp, Category.assoc, ← h,
    ← Category.assoc, ← extendMap_comp]
  congr 3
  apply (CochainComplex.toSingle₀Equiv _ _).injective
  rfl

/-- The projection in degree zero of a class in degree zero. -/
theorem class_projection (m : M ⟶ K.X 0) (hm : m ≫ K.d 0 1 = 0) (r : K.X 0 ⟶ M') :
    degreeZeroClass m hm ≫ degreeZeroProjection r =
      (DerivedCategory.singleFunctor _ 0).map (m ≫ r) := by
  have h : extendMap ((CochainComplex.fromSingle₀Equiv K M).symm ⟨m, hm⟩)
        ComplexShape.embeddingUpNat ≫ extendMap ((CochainComplex.toSingle₀Equiv K M').symm r)
          ComplexShape.embeddingUpNat =
      extendMap ((single _ (.up ℕ) 0).map (m ≫ r)) ComplexShape.embeddingUpNat := by
    rw [← extendMap_comp]
    congr 1
    apply (CochainComplex.toSingle₀Equiv _ _).injective
    simp only [CochainComplex.toSingle₀Equiv_apply, comp_f,
      CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
    exact congrArg (· ≫ r) (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero m hm)
  unfold degreeZeroClass degreeZeroProjection
  rw [← DerivedCategory.Q_map_single_map, ← Functor.map_comp, Category.assoc, reassoc_of% h,
    csa_single, Iso.inv_hom_id_assoc]

end Projections

section Detection

variable {A : Type u} [CommRing A] {L : Type (u + 1)} [Category.{u} L]

private theorem csa_lift {C : Type*} [Category* C] [Abelian C] {K K' : CochainComplex C ℤ}
    [K.IsKProjective] (a : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj K') :
    ∃ z : K ⟶ K', DerivedCategory.Q.map z = a := by
  let e := DerivedCategory.quotientCompQhIso C
  obtain ⟨z, hz⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K _).surjective
    (e.hom.app K ≫ a ≫ e.inv.app K')
  obtain ⟨z, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective z
  refine ⟨z, ?_⟩
  have n := e.hom.naturality z
  have hz' : (HomotopyCategory.quotient C (.up ℤ) ⋙ DerivedCategory.Qh).map z = _ := hz
  rw [hz'] at n
  simp only [Category.assoc, Iso.inv_hom_id_app] at n
  exact ((cancel_epi (e.hom.app K)).mp n).symm.trans (Category.comp_id _)

private theorem csa_const (s : Fin 1 ⥤ L) : s = (Functor.const (Fin 1)).obj (s.obj 0) := by
  refine CategoryTheory.Functor.ext (fun a => by fin_cases a; rfl) ?_
  intro a b f
  fin_cases a; fin_cases b
  rw [Subsingleton.elim f (𝟙 _)]
  simp

private theorem csa_vertex {G : L ⥤ ModuleCat.{u + 1} A} (x : (chartStrings G).obj (.mk 0))
    (h : ∀ i, x ((Functor.const (Fin 1)).obj i) = 0) : x = 0 := by
  refine funext fun s => ?_
  have e := csa_const s
  generalize s.obj 0 = i at e
  subst e
  exact h i

/-- A class in degree zero of a complex of cochains on strings is determined by its values at the
vertices. -/
theorem stringTotal_hom_ext {M : ModuleCat.{u + 1} A} [Projective M] {G : L ⥤ ModuleCat.{u + 1} A}
    {a b : (DerivedCategory.singleFunctor _ 0).obj M ⟶ (stringTotal A).obj (chartStrings G)}
    (h : ∀ i, a ≫ stringVertex G i = b ≫ stringVertex G i) : a = b := by
  refine sub_eq_zero.mp ?_
  have h' (i : L) : (a - b) ≫ stringVertex G i = 0 := by
    rw [Preadditive.sub_comp, h i, sub_self]
  generalize a - b = c at h'
  let P : CochainComplex (ModuleCat.{u + 1} A) ℤ := (HomologicalComplex.single (ModuleCat.{u + 1} A) (.up ℤ) 0).obj M
  let K := (AlgebraicTopology.alternatingCofaceMapComplex _).obj (chartStrings G)
  have : ∀ n, Projective (P.X n) := fun n => by
    by_cases hn : n = 0
    · subst n
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).symm ‹_›
    · exact Projective.of_iso (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n hn).isoZero.symm
        inferInstance
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P 0
  obtain ⟨z, rfl⟩ := csa_lift (K := P) (K' := K.extend ComplexShape.embeddingUpNat) c
  suffices hz : z = 0 by exact (congrArg DerivedCategory.Q.map hz).trans (Functor.map_zero _ _ _)
  let e := K.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
  apply HomologicalComplex.from_single_hom_ext
  have hz₀ : z.f 0 ≫ e.hom = 0 → z.f 0 = 0 := fun h => (cancel_mono e.hom).mp (h.trans zero_comp.symm)
  refine hz₀ (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  refine csa_vertex (G := G) _ fun i => ?_
  let v : K.X 0 ⟶ G.obj i := ModuleCat.ofHom (X := (chartStrings G).obj (.mk 0)) (Y := G.obj i)
    { toFun := fun x => x ((Functor.const (Fin 1)).obj i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨y, hy⟩ := (HomologicalComplex.single (ModuleCat.{u + 1} A) (.up ℤ) 0).map_surjective
    (z ≫ projectionMap v)
  have hy₀ : (DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0).map y = 0 :=
    ((congrArg DerivedCategory.Q.map hy).trans (DerivedCategory.Q.map_comp _ _)).trans (h' i)
  have hy₁ : y = 0 := (DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0).map_injective
    (hy₀.trans (Functor.map_zero _ _ _).symm)
  have hz : z ≫ projectionMap v = 0 := hy.symm.trans ((congrArg _ hy₁).trans (Functor.map_zero _ _ _))
  have h₀ : z.f 0 ≫ e.hom ≫ v ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (G.obj i)).inv = 0 :=
    (congrArg (z.f 0 ≫ ·) (projectionMap_zero v)).symm.trans (HomologicalComplex.congr_hom hz 0)
  have h₁ : (z.f 0 ≫ e.hom) ≫ v = 0 := by
    refine (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (G.obj i)).inv).mp ?_
    exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (h₀.trans zero_comp.symm))
  exact ConcreteCategory.congr_hom h₁ x

end Detection

section Generic

private theorem csa_paste {C C' : Type*} [Category* C] [Category* C'] (V : C' ⥤ C) {K M M₁ M₂ M₃ : C}
    {Y Y' T E : C'} (x : K ⟶ V.obj Y) (e : Y ⟶ Y') (σ : K ⟶ M) (u : M ⟶ M₁) (r : M₁ ⟶ V.obj Y')
    (a : Y' ⟶ T) (d : T ⟶ E) (w : M₁ ⟶ M₂) (r' : M₂ ⟶ V.obj T) (j : M ⟶ M₃) (c : M₃ ⟶ M₂)
    (he : x ≫ V.map e = σ ≫ u ≫ r) (h₁ : w ≫ r' = r ≫ V.map a) (h₃ : u ≫ w = j ≫ c) :
    x ≫ V.map (e ≫ a ≫ d) = σ ≫ j ≫ (c ≫ r') ≫ V.map d := by
  rw [V.map_comp, V.map_comp, reassoc_of% he, ← reassoc_of% h₁, reassoc_of% h₃]
  simp only [Category.assoc]

variable {A S : Type u} [CommRing A] [CommRing S] (φ : A →+* S)
  {L L' : Type (u + 1)} [Category.{u} L] [Category.{u} L'] {O : L ⥤ ModuleCat.{u + 1} A}
  {D : L ⥤ ModuleCat.{u + 1} S} {D' : L' ⥤ ModuleCat.{u + 1} S}

variable (D) in
/-- Restriction of scalars on cochains on strings is termwise. -/
@[expose] def stringRestrict : chartStrings (D ⋙ (ModuleCat.restrictScalars.{u + 1} φ)) ≅ chartStrings D ⋙ (ModuleCat.restrictScalars.{u + 1} φ) :=
  NatIso.ofComponents (fun a => Iso.refl ((chartStrings (D ⋙ (ModuleCat.restrictScalars.{u + 1} φ))).obj a)) fun _ => rfl

variable (D) in
/-- The complex of cochains on strings, with scalars restricted. -/
@[expose] def restrictedStrings : (stringTotal A).obj (chartStrings (D ⋙ (ModuleCat.restrictScalars.{u + 1} φ))) ≅
    (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.obj ((stringTotal S).obj (chartStrings D)) :=
  (stringTotal A).mapIso (stringRestrict φ D) ≪≫ realizeIso (ModuleCat.restrictScalars.{u + 1} φ) (chartStrings D)

/-- Restriction of scalars commutes with restriction of strings. -/
theorem restrictedStrings_pull (v : L' ⥤ L) (a : v ⋙ D ⟶ D') :
    (restrictedStrings φ D).hom ≫ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map ((stringTotal S).map (stringPull v a)) =
      (stringTotal A).map (stringPull v (Functor.whiskerRight a (ModuleCat.restrictScalars.{u + 1} φ))) ≫
        (restrictedStrings φ D').hom := by
  have h := realizeIso_naturality (ModuleCat.restrictScalars.{u + 1} φ) (stringPull v a)
  have h' : stringPull (G := D ⋙ (ModuleCat.restrictScalars.{u + 1} φ)) (G' := D' ⋙ (ModuleCat.restrictScalars.{u + 1} φ)) v (Functor.whiskerRight a (ModuleCat.restrictScalars.{u + 1} φ)) ≫
      (stringRestrict φ D').hom =
      (stringRestrict φ D).hom ≫ Functor.whiskerRight (stringPull v a) (ModuleCat.restrictScalars.{u + 1} φ) := rfl
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) (((stringTotal A).map_comp _ _).symm.trans ?_)
  exact (congrArg (stringTotal A).map h'.symm).trans ((stringTotal A).map_comp _ _)

/-- Restriction of scalars commutes with the projection to a vertex. -/
theorem restrictedStrings_vertex (i : L) :
    (restrictedStrings φ D).hom ≫ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map (stringVertex D i) ≫
      ((ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategorySingleFunctor 0).hom.app (D.obj i) = stringVertex (D ⋙ (ModuleCat.restrictScalars.{u + 1} φ)) i := by
  have h := realizeIso_projection φ (chartStrings D) (M := D.obj i) (ModuleCat.ofHom
    (X := (chartStrings D).obj (.mk 0)) (Y := D.obj i)
    { toFun := fun x => x ((Functor.const (Fin 1)).obj i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  exact (projection_pre ((AlgebraicTopology.alternatingCofaceMapComplex _).map
    (stringRestrict φ D).hom) _).trans rfl

/-- The map from an extension of scalars to a complex of cochains on strings which is adjoint to a
map of diagrams. -/
theorem exists_stringMap (hφ : φ.Flat) (j : O ⟶ D ⋙ (ModuleCat.restrictScalars.{u + 1} φ))
    {K : DerivedCategory (ModuleCat.{u + 1} A)} {Y E : DerivedCategory (ModuleCat.{u + 1} S)}
    (x : K ⟶ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.obj Y) (hx : UniversalMap (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory x) (σ : K ≅ (stringTotal A).obj (chartStrings O))
    (d : (stringTotal S).obj (chartStrings D) ≅ E) :
    ∃ t : Y ⟶ E, x ≫ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map t = σ.hom ≫ (stringTotal A).map (stringMap j) ≫
        (restrictedStrings φ D).hom ≫ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map d.hom ∧
      ∃ e : Y ≅ (stringTotal S).obj (chartStrings O ⋙ ModuleCat.extendScalars.{u, u, u + 1} φ),
        t = e.hom ≫ (stringTotal S).map (adjointStrings φ j) ≫ d.hom := by
  obtain ⟨_, _, _⟩ := extendScalars_exact.{u, u + 1} φ hφ
  let ad := ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} φ
  have h := universalMap_strings ad (chartStrings O)
  obtain ⟨e, he⟩ := hx.iso (h.iso_comp σ)
  refine ⟨_, ?_, e, rfl⟩
  have h₁ := realizeIso_naturality (ModuleCat.restrictScalars.{u + 1} φ) (adjointStrings φ j)
  have h₂ : unitStrings ad (chartStrings O) ≫ Functor.whiskerRight (adjointStrings φ j) (ModuleCat.restrictScalars.{u + 1} φ) =
      stringMap j ≫ (stringRestrict φ D).hom := by
    refine NatTrans.ext (funext fun a => ?_)
    exact (ad.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have h₃ := ((stringTotal A).map_comp _ _).symm.trans
    ((congrArg (stringTotal A).map h₂).trans ((stringTotal A).map_comp _ _))
  exact csa_paste _ _ _ _ _ _ _ _ _ _ _ _ he h₁ h₃

end Generic

end Masullo.ADIV.StringCobar
