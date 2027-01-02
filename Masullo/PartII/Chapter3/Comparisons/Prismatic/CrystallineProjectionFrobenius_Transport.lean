module

public import Masullo.Foundations.PrismaticSite.BaseChange

/-!
# Composition of semilinear arrows through the universe change
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite TauCeti
open Masullo.Foundations.ChartSite
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

namespace Semilinear
section Associativity
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

local notation:max "d" F:arg => CategoryTheory.Functor.mapDerivedCategory F
local notation:max "μ" F:arg G:arg => CategoryTheory.Functor.mapDerivedCategoryCompIso F G
local notation:max "fac" F:arg => CategoryTheory.Functor.mapDerivedCategoryFactors F

private theorem comp_Q (K : CochainComplex A ℤ) :
    (μ F G).hom.app (Q.obj K) =
      (d G).map ((fac F).hom.app K) ≫
        (fac G).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (fac (F ⋙ G)).inv.app K := by
  have hi : (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K = 𝟙 _ := by
    ext n : 1
    rfl
  erw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, hi,
    Q.map_id, Category.id_comp]

private theorem coherence (X : DerivedCategory A) :
    (d H).map ((μ F G).hom.app X) ≫ (μ (F ⋙ G) H).hom.app X =
    (μ G H).hom.app ((d F).obj X) ≫ (μ F (G ⋙ H)).hom.app X := by
  let l := Functor.whiskerRight (μ F G).hom (d H) ≫ (μ (F ⋙ G) H).hom
  let r := Functor.whiskerLeft (d F) (μ G H).hom ≫ (μ F (G ⋙ H)).hom
  suffices l = r from NatTrans.congr_app this X
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ)) fun K => ?_
  have hn := (μ G H).hom.naturality ((fac F).hom.app K)
  dsimp only [Functor.comp_map] at hn
  dsimp only [l, r, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  erw [comp_Q F G, comp_Q (F ⋙ G) H, comp_Q F (G ⋙ H), ← Category.assoc _ ((d (G ⋙ H)).map _),
    ← hn, comp_Q G H, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [← Functor.map_comp_assoc _ ((fac (F ⋙ G)).inv.app _), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end Associativity

universe v w x y z
section Arrows

variable {A : Type w} {B : Type x} {C : Type y} {D : Type z}
  [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  (f : A →+* B) (g : B →+* C) (h : C →+* D)
  {W : DerivedCategory (ModuleCat.{v} A)} {X : DerivedCategory (ModuleCat.{v} B)}
  {Y : DerivedCategory (ModuleCat.{v} C)} {Z : DerivedCategory (ModuleCat.{v} D)}

/-- Composition of derived semilinear maps, landing in the single restriction
along the composite ring homomorphism. -/
@[expose] def comp
    (a : W ⟶ (ModuleCat.restrictScalars.{v} f).mapDerivedCategory.obj X)
    (b : X ⟶ (ModuleCat.restrictScalars.{v} g).mapDerivedCategory.obj Y) :
    W ⟶ (ModuleCat.restrictScalars.{v} (g.comp f)).mapDerivedCategory.obj Y :=
  a ≫ (ModuleCat.restrictScalars.{v} f).mapDerivedCategory.map b ≫
    (Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{v} g)
      (ModuleCat.restrictScalars.{v} f)).hom.app Y

private theorem assoc
    (a : W ⟶ (ModuleCat.restrictScalars.{v} f).mapDerivedCategory.obj X)
    (b : X ⟶ (ModuleCat.restrictScalars.{v} g).mapDerivedCategory.obj Y)
    (c : Y ⟶ (ModuleCat.restrictScalars.{v} h).mapDerivedCategory.obj Z) :
    comp (g.comp f) h (comp f g a b) c = comp f (h.comp g) a (comp g h b c) := by
  let F := ModuleCat.restrictScalars.{v} f
  let G := ModuleCat.restrictScalars.{v} g
  let H := ModuleCat.restrictScalars.{v} h
  have hn := (G.mapDerivedCategoryCompIso F).hom.naturality c
  dsimp only [Functor.comp_map] at hn
  unfold comp
  erw [Category.assoc, Category.assoc, ← Category.assoc _ ((ModuleCat.restrictScalars.{v}
    (g.comp f)).mapDerivedCategory.map c), ← hn, Category.assoc,
    ← coherence H G F Z, F.mapDerivedCategory.map_comp, F.mapDerivedCategory.map_comp,
    Category.assoc, Category.assoc]
  rfl

end Arrows

section Lift
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  (f : A →+* B) (g : B →+* C)
  {X : DerivedCategory (ModuleCat.{u+1} (ULift.{u+1} A))}
  {Y : DerivedCategory (ModuleCat.{u+1} (ULift.{u+1} B))}
  {Z : DerivedCategory (ModuleCat.{u+1} (ULift.{u+1} C))}

/-- Transport a semilinear map from lifted modules back to the original rings. -/
@[expose] def down
    (a : X ⟶ (ModuleCat.restrictScalars.{u+1} f.ulift.{u+1,u+1}).mapDerivedCategory.obj Y) :
    (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := A)).symm.toRingHom).mapDerivedCategory.obj X ⟶
    (ModuleCat.restrictScalars.{u+1} f).mapDerivedCategory.obj
      ((ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := B)).symm.toRingHom).mapDerivedCategory.obj Y) :=
  (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := A)).symm.toRingHom).mapDerivedCategory.map a ≫
    (Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{u+1} f.ulift.{u+1,u+1})
      (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := A)).symm.toRingHom)).hom.app Y ≫
    (Functor.mapDerivedCategoryCompIso
      (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := B)).symm.toRingHom)
      (ModuleCat.restrictScalars.{u+1} f)).inv.app Y

private theorem down_spec
    (a : X ⟶ (ModuleCat.restrictScalars.{u+1} f.ulift.{u+1,u+1}).mapDerivedCategory.obj Y) :
    comp f (ULift.ringEquiv.{u,u+1} (R := B)).symm.toRingHom (down f a) (𝟙 _) =
      comp (ULift.ringEquiv.{u,u+1} (R := A)).symm.toRingHom f.ulift (𝟙 _) a := by
  unfold down
  unfold comp
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

/-- Transport commutes with semilinear composition, including the localization isomorphisms. -/
theorem down_comp
    (a : X ⟶ (ModuleCat.restrictScalars.{u+1} f.ulift.{u+1,u+1}).mapDerivedCategory.obj Y)
    (b : Y ⟶ (ModuleCat.restrictScalars.{u+1} g.ulift.{u+1,u+1}).mapDerivedCategory.obj Z) :
    comp f g (down f a) (down g b) =
      down (g.comp f) (comp f.ulift g.ulift a b) := by
  have e : comp (g.comp f) (ULift.ringEquiv.{u,u+1} (R := C)).symm.toRingHom
      (comp f g (down f a) (down g b)) (𝟙 _) =
      comp (g.comp f) (ULift.ringEquiv.{u,u+1} (R := C)).symm.toRingHom
        (down (g.comp f) (comp f.ulift g.ulift a b)) (𝟙 _) := by
    erw [assoc, down_spec g, ← assoc f (ULift.ringEquiv.{u,u+1} (R := B)).symm.toRingHom, down_spec f,
      assoc (ULift.ringEquiv.{u,u+1} (R := A)).symm.toRingHom, down_spec (g.comp f)]
    rfl
  unfold comp at e
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at e
  exact (cancel_mono ((Functor.mapDerivedCategoryCompIso
      (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := C)).symm.toRingHom)
    (ModuleCat.restrictScalars.{u+1} (g.comp f))).hom.app Z)).mp e

/-- Equal ring maps and equal underlying semilinear arrows give equal transports. -/
theorem down_congr {k : A →+* B} (e : f = k)
    {a : X ⟶ (ModuleCat.restrictScalars.{u+1} f.ulift.{u+1,u+1}).mapDerivedCategory.obj Y}
    {b : X ⟶ (ModuleCat.restrictScalars.{u+1} k.ulift.{u+1,u+1}).mapDerivedCategory.obj Y}
    (h : HEq a b) : HEq (down f a) (down k b) := by
  subst k
  rw [eq_of_heq h]

end Lift
section Square

variable {A B : Type u} [CommRing A] [CommRing B]
  (f : A →+* B) (σ : A →+* A) (τ : B →+* B)

/-- Interchange the restrictions to the source and along Frobenius.
Only the equality of the composite ring maps is needed. -/
@[expose] def square (h : f.comp σ = τ.comp f) :
    (ModuleCat.restrictScalars.{v} f).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{v} σ).mapDerivedCategory ≅
    (ModuleCat.restrictScalars.{v} τ).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{v} f).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    eqToIso (congrArg (fun k => (ModuleCat.restrictScalars.{v} k).mapDerivedCategory) h) ≪≫
    (Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{v} τ)
      (ModuleCat.restrictScalars.{v} f)).symm

private theorem cast_map {g : A →+* B} (h : f = g)
    {X : DerivedCategory (ModuleCat.{v} A)} {Y : DerivedCategory (ModuleCat.{v} B)}
    {a : X ⟶ (ModuleCat.restrictScalars.{v} f).mapDerivedCategory.obj Y}
    {b : X ⟶ (ModuleCat.restrictScalars.{v} g).mapDerivedCategory.obj Y}
    (e : HEq a b) :
    a ≫ (eqToIso (congrArg (fun k => (ModuleCat.restrictScalars.{v} k).mapDerivedCategory) h)).hom.app Y = b := by
  subst g
  exact (Category.comp_id _).trans (eq_of_heq e)

/-- A square expressed by equality over the common composite is the
usual twisted naturality square. -/
theorem square_of_comp (h : f.comp σ = τ.comp f)
    {X : DerivedCategory (ModuleCat.{v} A)} {Y : DerivedCategory (ModuleCat.{v} B)}
    (a : X ⟶ (ModuleCat.restrictScalars.{v} σ).mapDerivedCategory.obj X)
    (b : Y ⟶ (ModuleCat.restrictScalars.{v} τ).mapDerivedCategory.obj Y)
    (r : X ⟶ (ModuleCat.restrictScalars.{v} f).mapDerivedCategory.obj Y)
    (e : HEq (comp σ f a r) (comp f τ r b)) :
    a ≫ (ModuleCat.restrictScalars.{v} σ).mapDerivedCategory.map r ≫
      (square f σ τ h).hom.app Y = r ≫ (ModuleCat.restrictScalars.{v} f).mapDerivedCategory.map b := by
  have w := cast_map (f.comp σ) h (a := comp σ f a r) (b := comp f τ r b) e
  dsimp only [square, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  erw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    Category.assoc a _ ((Functor.mapDerivedCategoryCompIso _ _).hom.app _), w]
  unfold comp
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end Square
section Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
  (adj : L ⊣ R) {U : C ⥤ C} {V : D ⥤ D} (s : R ⋙ U ⟶ V ⋙ R)
  {X Y : C} {Z : D}

private def extendAlong (a : X ⟶ U.obj X) : L.obj X ⟶ V.obj (L.obj X) :=
  (adj.homEquiv _ _).symm (a ≫ U.map (adj.unit.app X) ≫ s.app (L.obj X))

private theorem transpose (a : X ⟶ U.obj X) (b : Z ⟶ V.obj Z) (r : L.obj X ⟶ Z)
    (e : a ≫ U.map (adj.homEquiv _ _ r) ≫ s.app Z = adj.homEquiv _ _ r ≫ R.map b) :
    extendAlong adj s a ≫ V.map r = r ≫ b := by
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right, ← e]
  unfold extendAlong
  rw [Equiv.apply_symm_apply, adj.homEquiv_unit, Functor.map_comp]
  have hn := s.naturality r
  dsimp only [Functor.comp_map] at hn
  rw [Category.assoc, Category.assoc, ← hn, Category.assoc]

private theorem extendAlong_map (a : X ⟶ U.obj X) (b : Y ⟶ U.obj Y) (r : X ⟶ Y)
    (e : r ≫ b = a ≫ U.map r) :
    L.map r ≫ extendAlong adj s b = extendAlong adj s a ≫ V.map (L.map r) := by
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  unfold extendAlong
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc, e]
  have hn := s.naturality (L.map r)
  have hu := adj.unit.naturality r
  dsimp only [Functor.comp_map, Functor.id_map] at hn hu
  rw [Category.assoc, ← Functor.map_comp_assoc, hu, Functor.map_comp,
    Category.assoc, Category.assoc, Category.assoc, hn]

end Adjunction

section Extension
open CochainComplex.DerivedExtensionScalars

variable {B S : Type u} [CommRing B] [CommRing S]
  (f : B →+* S) (σ : B →+* B) (τ : S →+* S)
  {K M : DerivedCategory (ModuleCat.{u+1} B)} {N : DerivedCategory (ModuleCat.{u+1} S)}

/-- Paper: Complete II.3.8.2.1, p. 208. Extend a specified semilinear endomorphism
along a commuting square of ring maps by the derived unit and transposition. -/
@[expose] def extend (h : f.comp σ = τ.comp f)
    (a : K ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj K) :
    (totalDerivedExtensionScalars.{u,u,u+1} f).functor.obj K ⟶
      (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.obj
        ((totalDerivedExtensionScalars.{u,u,u+1} f).functor.obj K) :=
  ((totalDerivedExtensionScalars.{u,u,u+1} f).adjunction.homEquiv _ _).symm
    (a ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map
      ((totalDerivedExtensionScalars.{u,u,u+1} f).adjunction.unit.app K) ≫
      (square f σ τ h).hom.app _)

/-- Extension commutes with maps intertwining the specified actions. -/
theorem extend_map (h : f.comp σ = τ.comp f)
    (a : K ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj K)
    (b : M ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj M)
    (r : K ⟶ M) (e : r ≫ b = a ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map r) :
    (totalDerivedExtensionScalars.{u,u,u+1} f).functor.map r ≫ extend f σ τ h b = extend f σ τ h a ≫
      (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.map
        ((totalDerivedExtensionScalars.{u,u,u+1} f).functor.map r) :=
  extendAlong_map (totalDerivedExtensionScalars.{u,u,u+1} f).adjunction
    (square f σ τ h).hom a b r e

/-- The transpose of a semilinear restriction square intertwines the extended action. -/
theorem extend_transpose (h : f.comp σ = τ.comp f)
    (a : K ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj K)
    (b : N ⟶ (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.obj N)
    (r : (totalDerivedExtensionScalars.{u,u,u+1} f).functor.obj K ⟶ N)
    (e : let adj := (totalDerivedExtensionScalars.{u,u,u+1} f).adjunction
         a ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (adj.homEquiv _ _ r) ≫
           (square f σ τ h).hom.app N =
         adj.homEquiv _ _ r ≫ (ModuleCat.restrictScalars.{u+1} f).mapDerivedCategory.map b) :
    extend f σ τ h a ≫ (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.map r = r ≫ b :=
  transpose (totalDerivedExtensionScalars.{u,u,u+1} f).adjunction (square f σ τ h).hom a b r e

end Extension
end Semilinear
end Masullo.Foundations.PrismaticSite
