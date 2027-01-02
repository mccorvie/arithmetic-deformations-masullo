module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateMayerVietoris
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Cocycles
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard

open HodgeTateBockstein

variable {D : Type (u + 1)} [SmallCategory D] {J : GrothendieckTopology D}
  {S : Type u} [CommRing S] {W V₀ V₁ V₀₁ : D}
  {f₀ : V₀ ⟶ W} {f₁ : V₁ ⟶ W} {a : V₀₁ ⟶ V₀} {b : V₀₁ ⟶ V₁}

local notation "ev" => evaluation Dᵒᵖ (ModuleCat S)
local notation "E" V => Functor.mapHomologicalComplex (Functor.obj ev (op V)) (ComplexShape.up ℤ)
local notation "R" V => evalDerived (R := S) (op V)

section Calculation

/-- A pair of local sections in one degree of the middle complex. -/
private def pairAt {A B : CochainComplex (ModuleCat.{u + 1} S) ℤ} (i : ℤ) (x : A.X i) (y : B.X i) :
    (A ⊞ B).X i :=
  (biprod.inl : A ⟶ A ⊞ B).f i x + (biprod.inr : B ⟶ A ⊞ B).f i y

private theorem pair_d {A B : CochainComplex (ModuleCat.{u + 1} S) ℤ} (i j : ℤ) (x : A.X i) (y : B.X i) :
    (A ⊞ B).d i j (pairAt i x y) = pairAt j (A.d i j x) (B.d i j y) := by
  rw [pairAt, map_add]
  exact congrArg₂ (· + ·)
    (ConcreteCategory.congr_hom ((biprod.inl : A ⟶ A ⊞ B).comm i j) x)
    (ConcreteCategory.congr_hom ((biprod.inr : B ⟶ A ⊞ B).comm i j) y)

private theorem pair_lift {A B C : CochainComplex (ModuleCat.{u + 1} S) ℤ} (f : C ⟶ A) (g : C ⟶ B)
    (i : ℤ) (x : C.X i) : (biprod.lift f g).f i x = pairAt i (f.f i x) (g.f i x) := by
  have e : biprod.lift f g = f ≫ biprod.inl + g ≫ biprod.inr := by
    apply biprod.hom_ext <;> simp
  rw [e]
  rfl

private theorem pair_diff {A B C : CochainComplex (ModuleCat.{u + 1} S) ℤ} (f : A ⟶ C) (g : B ⟶ C)
    (i : ℤ) (x : A.X i) (y : B.X i) :
    (biprod.snd ≫ g - biprod.fst ≫ f : A ⊞ B ⟶ C).f i (pairAt i x y) = g.f i y - f.f i x := by
  let m : A ⊞ B ⟶ C := biprod.snd ≫ g - biprod.fst ≫ f
  have e : biprod.inl ≫ m = -f := by simp [m]
  have d : biprod.inr ≫ m = g := by simp [m]
  rw [pairAt, map_add]
  exact (congrArg₂ (· + ·)
    (ConcreteCategory.congr_hom (congrArg (fun t : A ⟶ C => t.f i) e) x)
    (ConcreteCategory.congr_hom (congrArg (fun t : B ⟶ C => t.f i) d) y)).trans
      (neg_add_eq_sub _ _)

private theorem shift_cancel {A B C D : DerivedCategory (ModuleCat.{u + 1} S)} (f : A ⟶ B)
    (g : B ⟶ C⟦(1 : ℤ)⟧) (i : D ≅ C) :
    (homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap (f ≫ g ≫ i.inv⟦(1 : ℤ)⟧') 1 2 rfl ≫
        (homologyFunctor (ModuleCat.{u + 1} S) 2).map i.hom =
      (homologyFunctor (ModuleCat.{u + 1} S) 1).map f ≫ (homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap g 1 2 rfl := by
  let H := homologyFunctor (ModuleCat.{u + 1} S) 0
  refine (H.shiftMap_comp _ _ 1 2 rfl).symm.trans ?_
  rw [Category.assoc, Category.assoc g, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
  exact H.shiftMap_comp' _ _ 1 2 rfl

private theorem boundary_model (h : TwoCharts J f₀ f₁ a b)
    {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))} (hx : h.Resolved X)
    {K : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ} (e : X ≅ Q.obj K) (hK : (h.sequence K).ShortExact) :
    h.boundaryOne hx ≫ (homologyFunctor (ModuleCat.{u + 1} S) 2).map (atModel e W).hom =
      (homologyFunctor (ModuleCat.{u + 1} S) 1).map (atModel e V₀₁).hom ≫
        (homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap (triangleOfSESδ hK) 1 2 rfl := by
  unfold boundaryOne
  rw [h.boundary_def hx e hK]
  exact shift_cancel (atModel e V₀₁).hom (triangleOfSESδ hK) (atModel e W)

/-- The degree-one boundary takes a difference of restrictions to the common
differential of the lifts. -/
theorem boundaryOne_cocycle (h : TwoCharts J f₀ f₁ a b)
    {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))} (hx : h.Resolved X)
    {K : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ} (e : X ≅ Q.obj K) (hK : (h.sequence K).ShortExact)
    (z : (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((R V₀₁).obj X))
    (x : (K.X 1).obj (op V₀)) (y : (K.X 1).obj (op V₁)) (t : (K.X 2).obj (op W))
    (hx₀ : (K.X 2).map f₀.op t = (K.d 1 2).app (op V₀) x)
    (hx₁ : (K.X 2).map f₁.op t = (K.d 1 2).app (op V₁) y)
    (hz : HodgeTateBockstein.Represents ((E V₀₁).obj K) 1
      ((K.X 1).map b.op y - (K.X 1).map a.op x)
      ((homologyFunctor (ModuleCat.{u + 1} S) 1).map (atModel e V₀₁).hom z)) :
    HodgeTateBockstein.Represents ((E W).obj K) 2 t
      ((homologyFunctor (ModuleCat.{u + 1} S) 2).map (atModel e W).hom (h.boundaryOne hx z)) := by
  refine (congrArg (HodgeTateBockstein.Represents ((E W).obj K) 2 t)
    (ConcreteCategory.congr_hom (h.boundary_model hx e hK) z)).mpr ?_
  let A := (E V₀).obj K
  let B := (E V₁).obj K
  refine HodgeTateBockstein.Represents.connecting hK (n := 1) (n' := 2) rfl rfl
    (pairAt (A := A) (B := B) 1 x y) t ?_ ?_
  · dsimp only [sequence]
    erw [pair_lift, pair_d]
    exact congrArg₂ (pairAt (A := A) (B := B) 2) hx₀ hx₁
  · dsimp only [sequence]
    erw [pair_diff (A := A) (B := B)]
    exact hz

end Calculation

section Shift

variable {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
  [HasDerivedCategory C] [HasDerivedCategory B]

/-- Shift in the projective-line edge, written out as in `edgeIso_def`. -/
@[expose] def unshift (G : DerivedCategory C ⥤ DerivedCategory B) [G.CommShift ℤ]
    (F : C) (i j : ℤ) (ij : -1 + i = j) :
    (homologyFunctor B i).obj (G.obj ((singleFunctor C 1).obj F)) ≅
      (homologyFunctor B j).obj (G.obj ((singleFunctor C 0).obj F)) :=
  (homologyFunctor B i).mapIso (G.mapIso (((singleFunctors C).shiftIso (-1) 1 0
    (neg_add_cancel 1)).symm.app F) ≪≫ (G.commShiftIso (-1)).app _) ≪≫
      ((homologyFunctor B 0).shiftIso (-1) i j ij).app _

/-- Realize the shifted object on the shifted complex. -/
@[expose] def shiftModel (G : DerivedCategory C ⥤ DerivedCategory B) [G.CommShift ℤ]
    {F : C} {K : CochainComplex B ℤ} (e : G.obj ((singleFunctor C 0).obj F) ≅ Q.obj K) :
    G.obj ((singleFunctor C 1).obj F) ≅ Q.obj (K⟦(-1 : ℤ)⟧) :=
  G.mapIso (((singleFunctors C).shiftIso (-1) 1 0 (neg_add_cancel 1)).symm.app F) ≪≫
    (G.commShiftIso (-1)).app _ ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso e ≪≫
      ((Q.commShiftIso (-1 : ℤ)).app K).symm

private theorem shift_factor (T : B ⥤ (ModuleCat.{u + 1} S)) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] (K : CochainComplex B ℤ) :
    ShiftedHom.map ((Q.commShiftIso (-1 : ℤ)).hom.app K) T.mapDerivedCategory ≫
      (T.mapDerivedCategoryFactors.hom.app K)⟦(-1 : ℤ)⟧' =
    T.mapDerivedCategoryFactors.hom.app (K⟦(-1 : ℤ)⟧) ≫
      ShiftedHom.map (((T.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (-1)).hom.app K) Q := by
  have h := ShiftedHom.map_naturality (M := ℤ) (a := -1) (X := K⟦(-1 : ℤ)⟧) (Y := K)
    (𝟙 _) T.mapDerivedCategoryFactors.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map] at h
  simpa only [ShiftedHom.map, CategoryTheory.Functor.map_id, Category.id_comp] using h

private theorem shift_compare (G : DerivedCategory C ⥤ DerivedCategory B) [G.CommShift ℤ]
    (T : B ⥤ (ModuleCat.{u + 1} S)) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {F : C} {K : CochainComplex B ℤ} (e : G.obj ((singleFunctor C 0).obj F) ≅ Q.obj K)
    (i j : ℤ) (ij : -1 + i = j) :
    (unshift (G ⋙ T.mapDerivedCategory) F i j ij).hom ≫
      (homologyFunctor (ModuleCat.{u + 1} S) j).map (T.mapDerivedCategory.map e.hom ≫
        T.mapDerivedCategoryFactors.hom.app K) =
    (homologyFunctor (ModuleCat.{u + 1} S) i).map (T.mapDerivedCategory.map (shiftModel G e).hom ≫
      T.mapDerivedCategoryFactors.hom.app (K⟦(-1 : ℤ)⟧)) ≫
      (homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap
        (ShiftedHom.map (((T.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (-1)).hom.app K) Q)
        i j ij := by
  let H := homologyFunctor (ModuleCat.{u + 1} S) 0
  let d := ((singleFunctors C).shiftIso (-1) 1 0 (neg_add_cancel 1)).symm.app F
  refine (H.shiftMap_comp ((G ⋙ T.mapDerivedCategory).map d.hom ≫
    ((G ⋙ T.mapDerivedCategory).commShiftIso (-1)).hom.app _) _ i j ij).symm.trans ?_
  refine Eq.trans ?_ (H.shiftMap_comp' _ _ i j ij)
  congr 1
  rw [Category.assoc _ (T.mapDerivedCategoryFactors.hom.app _), ← shift_factor]
  simp only [Functor.comp_map, Functor.commShiftIso_comp_hom_app, shiftModel, Iso.trans_hom,
    Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv, ShiftedHom.map,
    Functor.map_comp, Category.assoc, d]
  erw [← T.mapDerivedCategory.map_comp_assoc ((Q.commShiftIso (-1 : ℤ)).inv.app K),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    (T.mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.naturality_assoc e.hom]
  rfl

end Shift

section ShiftCocycle

private theorem shift_class {A B : CochainComplex (ModuleCat.{u + 1} S) ℤ} (m : A ⟶ B⟦(-1 : ℤ)⟧)
    (i j : ℤ) (ij : -1 + i = j) (x : A.X i)
    (z : (homologyFunctor (ModuleCat.{u + 1} S) i).obj (Q.obj A)) (hz : HodgeTateBockstein.Represents A i x z) :
    HodgeTateBockstein.Represents B j
      (((CochainComplex.shiftEval (ModuleCat.{u + 1} S) (-1) i j ij).hom.app B) (m.f i x))
      ((homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap (ShiftedHom.map m Q) i j ij z) := by
  have h := IsClass.map ((CochainComplex.shiftShortComplexFunctorIso (ModuleCat.{u + 1} S) (-1) i j ij).hom.app B)
    (IsClass.map ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u + 1} S) _ i).map m) hz)
  unfold HodgeTateBockstein.Represents
  rw [shiftMap_homologyFunctor_map_Q m i j ij]
  have e := ConcreteCategory.congr_hom ((homologyFunctorFactors (ModuleCat.{u + 1} S) j).inv_hom_id_app B)
  have eq := CochainComplex.ShiftSequence.shiftIso_hom_app (C := (ModuleCat.{u + 1} S)) (-1) i j ij B
  dsimp only [Functor.shiftMap]
  erw [eq]
  exact (congrArg (IsClass (B.sc j) _) (e _)).mpr h

end ShiftCocycle

section Sign

local instance evalShift (U : D) : (R U).CommShift ℤ :=
  inferInstanceAs (((evaluation Dᵒᵖ (ModuleCat.{u + 1} S)).obj (op U)).mapDerivedCategory.CommShift ℤ)

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  (G : DerivedCategory C ⥤ DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))) [G.CommShift ℤ]

/-- On a sheaf shifted into degree one the section boundary has representative
`-d g` after the shift in the edge map. The middle term of the shift of the short
complex contributes no further sign. -/
theorem boundaryOne_unshift (h : TwoCharts J f₀ f₁ a b)
    {F : C} {K : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ}
    (e : G.obj ((singleFunctor C 0).obj F) ≅ Q.obj K)
    (hx : h.Resolved (G.obj ((singleFunctor C 1).obj F)))
    (hk : (h.sequence (K⟦(-1 : ℤ)⟧)).ShortExact)
    (z : (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((G ⋙ R V₀₁).obj ((singleFunctor C 1).obj F)))
    (x : (K.X 0).obj (op V₀)) (y : (K.X 0).obj (op V₁)) (t : (K.X 1).obj (op W))
    (hx₀ : (K.X 1).map f₀.op t = (K.d 0 1).app (op V₀) x)
    (hx₁ : (K.X 1).map f₁.op t = (K.d 0 1).app (op V₁) y)
    (hz : HodgeTateBockstein.Represents ((E V₀₁).obj (K⟦(-1 : ℤ)⟧)) 1
      ((K.X 0).map b.op y - (K.X 0).map a.op x)
      ((homologyFunctor (ModuleCat.{u + 1} S) 1).map (atModel (shiftModel G e) V₀₁).hom z)) :
    HodgeTateBockstein.Represents ((E W).obj K) 1 (-t)
      ((homologyFunctor (ModuleCat.{u + 1} S) 1).map (atModel e W).hom
        ((unshift (G ⋙ R W) F 2 1 rfl).hom (h.boundaryOne hx z))) := by
  have hd : (K⟦(-1 : ℤ)⟧).d 1 2 = - K.d 0 1 := by
    rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_neg, Int.negOnePow_one,
      Units.neg_smul, one_smul]
    rfl
  have hu := h.boundaryOne_cocycle hx (shiftModel G e) hk z x y (-t)
    (by rw [hd]; exact (map_neg _ t).trans (congrArg Neg.neg hx₀))
    (by rw [hd]; exact (map_neg _ t).trans (congrArg Neg.neg hx₁)) hz
  refine (congrArg (HodgeTateBockstein.Represents ((E W).obj K) 1 (-t))
    (ConcreteCategory.congr_hom (shift_compare G ((ev).obj (op W)) e 2 1 rfl)
      (h.boundaryOne hx z))).mpr ?_
  exact shift_class (((E W).commShiftIso (-1)).hom.app K) 2 1 rfl (-t) _ hu

end Sign

section Coefficient

open CochainComplex

/-- The coefficient sequence on sections when the quotient is resolved by
the shifted positive tail. The cone surjects by minus the first projection. -/
theorem cone_shortExact {A B : CochainComplex (ModuleCat.{u + 1} S) ℤ} (ι : A ⟶ B) :
    (mappingCone.triangleRotateShortComplex ι).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    fun n => (mappingCone.triangleRotateShortComplexSplitting ι n).shortExact

/-- The coefficient snake takes the class of the quotient section `t` to
`-ι t`. This uses the actual projection and differential of the cone. -/
theorem coefficient_cocycle {A B : CochainComplex (ModuleCat.{u + 1} S) ℤ} (ι : A ⟶ B)
    (t : A.X 1) (q : (homologyFunctor (ModuleCat.{u + 1} S) 0).obj (Q.obj (A⟦(1 : ℤ)⟧)))
    (ht : HodgeTateBockstein.Represents (A⟦(1 : ℤ)⟧) 0 t q) :
    HodgeTateBockstein.Represents B 1 (-(ι.f 1 t))
      ((homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap (triangleOfSESδ (cone_shortExact ι)) 0 1 rfl q) := by
  let T := mappingCone.triangleRotateShortComplex ι
  let σ := mappingCone.triangleRotateShortComplexSplitting ι
  have hs : T.g.f 0 ((σ 0).s t) = t := ConcreteCategory.congr_hom (σ 0).s_g t
  have hc : (A⟦(1 : ℤ)⟧).d 0 1 t = 0 := by
    obtain ⟨z, hz, -⟩ := ht
    exact (congrArg ((A⟦(1 : ℤ)⟧).d 0 1) hz.symm).trans
      (ConcreteCategory.congr_hom ((A⟦(1 : ℤ)⟧).iCycles_d 0 1) z)
  refine HodgeTateBockstein.Represents.connecting (cone_shortExact ι)
    (n := 0) (n' := 1) rfl rfl ((σ 0).s t) _ ?_ ?_
  · have eq : (σ 0).s ≫ T.X₂.d 0 1 ≫ (σ 1).r = -ι.f 1 :=
      mappingCone.cocycleOfDegreewiseSplit_triangleRotateShortComplexSplitting_v ι 0
    have hg : (σ 0).s ≫ T.X₂.d 0 1 ≫ T.g.f 1 = T.X₃.d 0 1 := by
      rw [← T.g.comm, ← Category.assoc]
      exact (congrArg (· ≫ _) (σ 0).s_g).trans (Category.id_comp _)
    have he : (-ι.f 1) ≫ T.f.f 1 = ((σ 0).s ≫ T.X₂.d 0 1 : T.X₃.X 0 ⟶ T.X₂.X 1) -
        (T.X₃.d 0 1 ≫ (σ 1).s : T.X₃.X 0 ⟶ T.X₂.X 1) := by
      have hr : (σ 1).r ≫ T.f.f 1 = 𝟙 (T.X₂.X 1) - (T.g.f 1 ≫ (σ 1).s : T.X₂.X 1 ⟶ T.X₂.X 1) := (σ 1).r_f
      erw [← eq, Category.assoc, Category.assoc, hr, Preadditive.comp_sub,
        Preadditive.comp_sub, Category.comp_id, reassoc_of% hg]
    refine (ConcreteCategory.congr_hom he t).trans ?_
    exact sub_eq_self.mpr ((congrArg (σ 1).s hc).trans (map_zero _))
  · exact (congrArg (fun x => HodgeTateBockstein.Represents (A⟦(1 : ℤ)⟧) 0 x q) hs).mpr ht

end Coefficient

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
