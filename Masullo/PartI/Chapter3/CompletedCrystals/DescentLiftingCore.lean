module

public import Masullo.PartI.Chapter3.CompletedCrystals.CartesianModules
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! Lifting descent data along a morphism of complete cosimplicial rings. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory Opposite AlgebraicTopology
local notation "S" => Polynomial ℤ
local notation "Δ" => SimplexCategory
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

section ExtensionRingHelpers
open ModuleCat
open scoped ChangeOfRings TensorProduct
variable {A₁ A₂ A₃ A₄ : Type} [CommRing A₁] [CommRing A₂] [CommRing A₃] [CommRing A₄]

private theorem ext_ext_hom_ext (φ : A₁ →+* A₂) (a' : A₂ →+* A₄) {M : ModuleCat.{0} A₁}
    {N : ModuleCat.{0} A₄} {α β : (extendScalars a').obj ((extendScalars φ).obj M) ⟶ N}
    (h : ∀ x : M, α ((1 : A₄) ⊗ₜ[A₂, a'] ((1 : A₂) ⊗ₜ[A₁, φ] x)) =
      β ((1 : A₄) ⊗ₜ[A₂, a'] ((1 : A₂) ⊗ₜ[A₁, φ] x))) : α = β := by
  apply ((extendRestrictScalarsAdj a').homEquiv _ _).injective
  apply ExtendScalars.hom_ext
  intro x
  exact h x

private theorem adj_symm_apply (φ : A₁ →+* A₂) {M : ModuleCat.{0} A₁} {N : ModuleCat.{0} A₂}
    (g : M ⟶ (restrictScalars φ).obj N) (x : M) :
    ((extendRestrictScalarsAdj φ).homEquiv _ _).symm g ((1 : A₂) ⊗ₜ[A₁, φ] x) = g x := by
  exact congrArg (fun k => k x) (Equiv.apply_symm_apply ((extendRestrictScalarsAdj φ).homEquiv M N) g)

private noncomputable def bcInner (φ : A₁ →+* A₂) (ψ : A₃ →+* A₄) (a : A₁ →+* A₃) (a' : A₂ →+* A₄)
    (h : ψ.comp a = a'.comp φ) {M : ModuleCat.{0} A₁} {N : ModuleCat.{0} A₃}
    (m : M ⟶ (restrictScalars a).obj N) :
    M ⟶ (restrictScalars φ).obj ((restrictScalars a').obj ((extendScalars ψ).obj N)) :=
  m ≫ (restrictScalars a).map ((extendRestrictScalarsAdj ψ).unit.app N) ≫
    (restrictScalarsComp' a ψ (a'.comp φ) h.symm).inv.app _ ≫
    (restrictScalarsComp' φ a' _ rfl).hom.app _

private theorem bcInner_apply (φ : A₁ →+* A₂) (ψ : A₃ →+* A₄) (a : A₁ →+* A₃) (a' : A₂ →+* A₄)
    (h : ψ.comp a = a'.comp φ) {M : ModuleCat.{0} A₁} {N : ModuleCat.{0} A₃}
    (m : M ⟶ (restrictScalars a).obj N) (x : M) :
    bcInner φ ψ a a' h m x = (1 : A₄) ⊗ₜ[A₃, ψ] (m x : N) := rfl

private noncomputable def bcMap (φ : A₁ →+* A₂) (ψ : A₃ →+* A₄) (a : A₁ →+* A₃) (a' : A₂ →+* A₄)
    (h : ψ.comp a = a'.comp φ) {M : ModuleCat.{0} A₁} {N : ModuleCat.{0} A₃}
    (m : M ⟶ (restrictScalars a).obj N) :
    (extendScalars φ).obj M ⟶ (restrictScalars a').obj ((extendScalars ψ).obj N) :=
  ((extendRestrictScalarsAdj φ).homEquiv _ _).symm (bcInner φ ψ a a' h m)

private theorem bcMap_apply (φ : A₁ →+* A₂) (ψ : A₃ →+* A₄) (a : A₁ →+* A₃) (a' : A₂ →+* A₄)
    (h : ψ.comp a = a'.comp φ) {M : ModuleCat.{0} A₁} {N : ModuleCat.{0} A₃}
    (m : M ⟶ (restrictScalars a).obj N) (x : M) :
    bcMap φ ψ a a' h m ((1 : A₂) ⊗ₜ[A₁, φ] x) = (1 : A₄) ⊗ₜ[A₃, ψ] (m x : N) :=
  adj_symm_apply _ _ _

private theorem eqToHom_ext_apply {k k' : A₁ →+* A₄} (e : k = k') (M : ModuleCat.{0} A₁) (x : M) :
    eqToHom (congrArg (fun k => (extendScalars k).obj M) e) ((1 : A₄) ⊗ₜ[A₁, k] x) =
      (1 : A₄) ⊗ₜ[A₁, k'] x := by
  subst e; rfl

private theorem bcMap_cartesian (φ : A₁ →+* A₂) (ψ : A₃ →+* A₄) (a : A₁ →+* A₃) (a' : A₂ →+* A₄)
    (h : ψ.comp a = a'.comp φ) {M : ModuleCat.{0} A₁} {N : ModuleCat.{0} A₃}
    (m : M ⟶ (restrictScalars a).obj N)
    (hm : IsIso (((extendRestrictScalarsAdj a).homEquiv _ _).symm m)) :
    IsIso (((extendRestrictScalarsAdj a').homEquiv _ _).symm (bcMap φ ψ a a' h m)) := by
  have key : ((extendRestrictScalarsAdj a').homEquiv _ _).symm (bcMap φ ψ a a' h m) =
      (extendScalarsComp φ a').inv.app M ≫
      eqToHom (congrArg (fun k => (extendScalars k).obj M) h.symm) ≫
      (extendScalarsComp a ψ).hom.app M ≫
      (extendScalars ψ).map (((extendRestrictScalarsAdj a).homEquiv _ _).symm m) := by
    apply ext_ext_hom_ext
    intro x
    refine (adj_symm_apply a' _ _).trans ((bcMap_apply φ ψ a a' h m x).trans ?_)
    have h1 : (extendScalarsComp φ a').inv.app M
        ((1 : A₄) ⊗ₜ[A₂, a'] ((1 : A₂) ⊗ₜ[A₁, φ] x)) = (1 : A₄) ⊗ₜ[A₁, a'.comp φ] x :=
      (congrArg ((extendScalarsComp φ a').inv.app M)
        (extendScalarsComp_hom_app_one_tmul φ a' M x)).symm.trans
        (Iso.hom_inv_id_apply ((extendScalarsComp φ a').app M) _)
    have h2 := (congrArg ((extendScalarsComp a ψ).hom.app M) ((congrArg
        (eqToHom (congrArg (fun k => (extendScalars k).obj M) h.symm)) h1).trans
        (eqToHom_ext_apply h.symm M x))).trans (extendScalarsComp_hom_app_one_tmul a ψ M x)
    have h3 := congrArg
      ((extendScalars ψ).map (((extendRestrictScalarsAdj a).homEquiv _ _).symm m)) h2
    refine Eq.trans ?_ h3.symm
    exact congrArg (fun z : N => (1 : A₄) ⊗ₜ[A₃, ψ] z) (adj_symm_apply a m x).symm
  rw [key]
  infer_instance
private theorem bcMap_comp_apply {A₅ A₆ : Type} [CommRing A₅] [CommRing A₆]
    (φ : A₁ →+* A₂) (ψ : A₃ →+* A₄) (χ : A₅ →+* A₆) (a : A₁ →+* A₃) (a' : A₂ →+* A₄)
    (b : A₃ →+* A₅) (b' : A₄ →+* A₆) (c' : A₂ →+* A₆)
    (h : ψ.comp a = a'.comp φ) (k : χ.comp b = b'.comp ψ) (hc : c' = b'.comp a')
    {M : ModuleCat.{0} A₁} {N : ModuleCat.{0} A₃} {P : ModuleCat.{0} A₅}
    (m : M ⟶ (restrictScalars a).obj N) (n : N ⟶ (restrictScalars b).obj P) (x : M) :
    (bcMap φ ψ a a' h m ≫ (restrictScalars a').map (bcMap ψ χ b b' k n) ≫
      (restrictScalarsComp' a' b' c' hc).inv.app _) ((1 : A₂) ⊗ₜ[A₁, φ] x) =
      (1 : A₆) ⊗ₜ[A₅, χ] (n (m x) : P) :=
  (congrArg (bcMap ψ χ b b' k n) (bcMap_apply φ ψ a a' h m x)).trans (bcMap_apply ψ χ b b' k n _)

private theorem adj_symm_unit_isIso (φ : A₁ →+* A₂) (M : ModuleCat.{0} A₁) :
    IsIso (((extendRestrictScalarsAdj φ).homEquiv M ((extendScalars φ).obj M)).symm
      ((extendRestrictScalarsAdj φ).unit.app M)) := by
  rw [← Adjunction.homEquiv_id, Equiv.symm_apply_apply]
  infer_instance

private theorem bcMap_natural (φ : A₁ →+* A₂) (ψ : A₃ →+* A₄) (a : A₁ →+* A₃) (a' : A₂ →+* A₄)
    (h : ψ.comp a = a'.comp φ) {M M' : ModuleCat.{0} A₁} {N N' : ModuleCat.{0} A₃}
    (m : M ⟶ (restrictScalars a).obj N) (m' : M' ⟶ (restrictScalars a).obj N')
    (p : M ⟶ M') (q : N ⟶ N') (hpq : ∀ x, q (m x) = m' (p x)) :
    bcMap φ ψ a a' h m ≫ (restrictScalars a').map ((extendScalars ψ).map q) =
      (extendScalars φ).map p ≫ bcMap φ ψ a a' h m' := by
  apply ExtendScalars.hom_ext
  intro x
  exact (congrArg ((extendScalars ψ).map q) (bcMap_apply φ ψ a a' h m x)).trans
    ((congrArg (fun z : N' => (1 : A₄) ⊗ₜ[A₃, ψ] z) (hpq x)).trans
      (bcMap_apply φ ψ a a' h m' (p x)).symm)

private theorem abs_hom_ext (a : A₁ →+* A₃) {M : ModuleCat.{0} A₁} {M' N' : ModuleCat.{0} A₃}
    (m : M ⟶ (restrictScalars a).obj M')
    (hm : IsIso (((extendRestrictScalarsAdj a).homEquiv _ _).symm m)) {l₁ l₂ : M' ⟶ N'}
    (h : ∀ x : M, l₁ (m x) = l₂ (m x)) : l₁ = l₂ := by
  refine (cancel_epi (((extendRestrictScalarsAdj a).homEquiv _ _).symm m)).mp ?_
  apply ExtendScalars.hom_ext
  intro x
  exact (congrArg l₁ (adj_symm_apply a m x)).trans ((h x).trans
    (congrArg l₂ (adj_symm_apply a m x)).symm)

/-- Transport of a module map along cartesian identifications. -/
private noncomputable def absTransport (a : A₁ →+* A₃) {M N : ModuleCat.{0} A₁}
    {M' N' : ModuleCat.{0} A₃} (m : M ⟶ (restrictScalars a).obj M')
    (n : N ⟶ (restrictScalars a).obj N')
    (hm : IsIso (((extendRestrictScalarsAdj a).homEquiv _ _).symm m)) (l : M ⟶ N) : M' ⟶ N' :=
  inv (((extendRestrictScalarsAdj a).homEquiv _ _).symm m) ≫ (extendScalars a).map l ≫
    ((extendRestrictScalarsAdj a).homEquiv _ _).symm n

private theorem absTransport_apply (a : A₁ →+* A₃) {M N : ModuleCat.{0} A₁}
    {M' N' : ModuleCat.{0} A₃} (m : M ⟶ (restrictScalars a).obj M')
    (n : N ⟶ (restrictScalars a).obj N')
    (hm : IsIso (((extendRestrictScalarsAdj a).homEquiv _ _).symm m)) (l : M ⟶ N) (x : M) :
    absTransport a m n hm l (m x) = n (l x) := by
  have h1 : inv (((extendRestrictScalarsAdj a).homEquiv _ _).symm m) (m x) =
      (1 : A₃) ⊗ₜ[A₁, a] x := by
    rw [← adj_symm_apply a m x]
    exact congrArg (fun k => k ((1 : A₃) ⊗ₜ[A₁, a] x))
      (IsIso.hom_inv_id (((extendRestrictScalarsAdj a).homEquiv _ _).symm m))
  exact (congrArg (fun y => ((extendScalars a).map l ≫
    ((extendRestrictScalarsAdj a).homEquiv _ _).symm n) y) h1).trans (adj_symm_apply a n (l x))

private theorem idUnit_isIso (k : A₁ →+* A₁) (hk : k = RingHom.id A₁) (X : ModuleCat.{0} A₁) :
    IsIso (((extendRestrictScalarsAdj k).homEquiv X X).symm
      ((restrictScalarsId' k hk).inv.app X)) := by
  subst hk
  have e : ((extendRestrictScalarsAdj (RingHom.id A₁)).homEquiv X X).symm
      ((restrictScalarsId' (RingHom.id A₁) rfl).inv.app X) = (extendScalarsId A₁).hom.app X :=
    (Equiv.symm_apply_eq _).mpr (homEquiv_extendScalarsId X).symm
  rw [e]
  infer_instance

end ExtensionRingHelpers

section ExtensionHelpers
open ModuleCat
open scoped ChangeOfRings TensorProduct
variable {C : Type*} [Category* C] {B B' : Cᵒᵖ ⥤ CommRingCat.{0}}

private theorem nat_hom (f : B ⟶ B') {t u : Cᵒᵖ} (g : t ⟶ u) :
    (f.app u).hom.comp (B.map g).hom = (B'.map g).hom.comp (f.app t).hom := by
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, f.naturality]

private theorem pm_map_id_apply (M : PresheafOfModulesOfCommRing.{0} B) (t : Cᵒᵖ) (x : M.obj t) :
    M.map (𝟙 t) x = x := by
  simp only [PresheafOfModules.map_id]
  rfl

private theorem pm_map_comp_apply (M : PresheafOfModulesOfCommRing.{0} B) {t u v : Cᵒᵖ} (g : t ⟶ u)
    (g' : u ⟶ v) (x : M.obj t) : M.map (g ≫ g') x = M.map g' (M.map g x) :=
  PresheafOfModules.map_comp_apply M g g' x

private noncomputable def extObj (f : B ⟶ B') (M : PresheafOfModulesOfCommRing.{0} B) :
    PresheafOfModulesOfCommRing.{0} B' :=
  PresheafOfModulesOfCommRing.mk (fun t => (extendScalars (f.app t).hom).obj (M.obj t))
    (fun {t u} g => bcMap (f.app t).hom (f.app u).hom (B.map g).hom (B'.map g).hom
      (nat_hom f g) (M.map g))
    (fun t => by
      apply ExtendScalars.hom_ext
      intro x
      exact (bcMap_apply _ _ _ _ _ _ x).trans (congrArg
        (fun z : M.obj t => (1 : B'.obj t) ⊗ₜ[B.obj t, (f.app t).hom] z) (pm_map_id_apply M t x)))
    (fun {t u v} g g' => by
      apply ExtendScalars.hom_ext
      intro x
      exact (bcMap_apply _ _ _ _ _ _ x).trans ((congrArg
        (fun z : M.obj v => (1 : B'.obj v) ⊗ₜ[B.obj v, (f.app v).hom] z)
          (pm_map_comp_apply M g g' x)).trans (bcMap_comp_apply _ _ _ _ _ _ _ _ _ _ _ _ _ x).symm))

private theorem extObj_cart (f : B ⟶ B') (M : Cart B) : finiteCartesian B' (extObj f M.obj) := by
  refine ⟨fun t u g => ?_, fun t => ⟨?_, ?_⟩⟩
  · exact bcMap_cartesian _ _ _ _ (nat_hom f g) (M.obj.map g) (M.property.1 g)
  · let := (f.app t).hom.toAlgebra
    have := (M.property.2 t).1
    exact (inferInstance : Module.Finite (B'.obj t) (B'.obj t ⊗[B.obj t] M.obj.obj t))
  · let := (f.app t).hom.toAlgebra
    have := (M.property.2 t).2
    exact (inferInstance : Module.Projective (B'.obj t) (B'.obj t ⊗[B.obj t] M.obj.obj t))

private noncomputable def extHom (f : B ⟶ B') {M N : PresheafOfModulesOfCommRing.{0} B} (g : M ⟶ N) :
    extObj f M ⟶ extObj f N :=
  PresheafOfModulesOfCommRing.homMk (fun t => (extendScalars (f.app t).hom).map (g.app t))
    (fun k =>
      bcMap_natural _ _ _ _ _ _ _ _ _ (fun x => PresheafOfModules.naturality_apply g k x))

private noncomputable def extFunctor (f : B ⟶ B') : Cart B ⥤ Cart B' where
  obj M := ⟨extObj f M.obj, extObj_cart f M⟩
  map g := ObjectProperty.homMk (extHom f g.hom)
  map_id M := by
    ext1
    apply PresheafOfModules.hom_ext
    intro t
    exact (extendScalars (f.app t).hom).map_id _
  map_comp g g' := by
    ext1
    apply PresheafOfModules.hom_ext
    intro t
    exact (extendScalars (f.app t).hom).map_comp _ _

end ExtensionHelpers

section Extension
variable {C : Type*} [Category* C] {B B' : Cᵒᵖ ⥤ CommRingCat.{0}}

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Extension of cartesian data along a ring map
is prescribed by the natural maps on sections, whose adjoints must be
isomorphisms at every simplex. -/
structure Extension (f : B ⟶ B') where
  push : Cart B ⥤ Cart B'
  unit (M : Cart B) (t : Cᵒᵖ) :
    M.obj.obj t ⟶ (ModuleCat.restrictScalars (f.app t).hom).obj ((push.obj M).obj.obj t)
  baseChange (M t) : IsIso (((ModuleCat.extendRestrictScalarsAdj (f.app t).hom).homEquiv
    _ _).symm (unit M t))
  natural (M) {t u : Cᵒᵖ} (g : t ⟶ u) (x : M.obj.obj t) :
    (push.obj M).obj.map g (unit M t x) = unit M u (M.obj.map g x)
  on_maps {M N : Cart B} (g : M ⟶ N) (t) (x : M.obj.obj t) :
    (push.map g).hom.app t (unit M t x) = unit N t (g.hom.app t x)

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Degreewise scalar extension of finite
projectives gives the specified functor. -/
theorem exists_extension (f : B ⟶ B') : Nonempty (Extension f) := by
  refine ⟨{ push := extFunctor f,
             unit := fun M t => (ModuleCat.extendRestrictScalarsAdj (f.app t).hom).unit.app (M.obj.obj t),
             baseChange := fun M t => ?_,
             natural := fun M {t u} g x => ?_,
             on_maps := fun {M N} g t x => ?_ }⟩
  · exact adj_symm_unit_isIso _ _
  · exact bcMap_apply _ _ _ _ _ _ x
  · rfl


end Extension

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Regard a cosimplicial ring as a presheaf on
the opposite simplex category. -/
@[expose] def onNerve (B : Δ ⥤ CommRingCat.{0}) := (opOpEquivalence Δ).functor ⋙ B

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. The reduced ring at each vertex is the
quotient by the distinguished parameter. -/
@[expose] def reducedRing (B : CommAlgCat.{0} S) : CommRingCat.{0} :=
  CommRingCat.of (B ⧸ Ideal.span {algebraMap S B h})

section ReductionHelpers

private theorem reduction_le {B C : CommAlgCat.{0} S} (f : B ⟶ C) :
    Ideal.span {algebraMap S B h} ≤ (Ideal.span {algebraMap S C h}).comap f.hom.toRingHom := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.subset_span (by simp)

end ReductionHelpers

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Each algebra morphism acts on the quotient
modulo h by sending a representative to its image. -/
theorem exists_reduction : ∃ (r : CommAlgCat.{0} S ⥤ CommRingCat.{0})
    (e : ∀ B, r.obj B ≅ reducedRing B), ∀ {B C : CommAlgCat.{0} S} (f : B ⟶ C) (b : B),
    (e C).hom (r.map f ((e B).inv (Ideal.Quotient.mk _ b))) = Ideal.Quotient.mk _ (f b) := by
  refine ⟨{ obj := reducedRing
            map := fun f => CommRingCat.ofHom (Ideal.quotientMap _ f.hom.toRingHom (reduction_le f))
            map_id := ?_, map_comp := ?_ }, fun B => Iso.refl _, ?_⟩
  · intro B
    ext x
    rfl
  · intro B C D f g
    ext x
    rfl
  · intro B C f b
    rfl

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Reduction of the cosimplicial ring and its map degree by degree. -/
def reduction := exists_reduction.choose

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. The selected reduction has the usual quotient
map on every representative, naturally in the algebra. -/
theorem reduction_spec : ∃ e : ∀ B, reduction.obj B ≅ reducedRing B,
    ∀ {B C : CommAlgCat.{0} S} (f : B ⟶ C) (b : B),
      (e C).hom (reduction.map f ((e B).inv (Ideal.Quotient.mk _ b))) = Ideal.Quotient.mk _ (f b) :=
  exists_reduction.choose_spec

variable {B B' : Δ ⥤ CommRingCat.{0}}

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. The cosimplicial internal Hom has module
maps in each degree. Its cofaces and degeneracies are extension of maps
using both cartesian identifications. -/
structure HomDiagram (M N : Cart (onNerve B)) where
  groups : Δ ⥤ AddCommGrpCat.{0}
  value (t : Δ) : groups.obj t ≃+ (M.obj.obj (op (op t)) ⟶ N.obj.obj (op (op t)))
  transport {t u : Δ} (f : t ⟶ u) (l : groups.obj t) (x : M.obj.obj (op (op t))) :
    value u (groups.map f l) (M.obj.map f.op.op x) = N.obj.map f.op.op (value t l x)

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Testing the Čech map in degrees zero, one
and two uses the cochain map induced by actual scalar extension on internal Hom. -/
@[expose] def LowDegrees {f : B ⟶ B'}
    (P : Extension (Functor.whiskerLeft (opOpEquivalence Δ).functor f)) : Prop :=
  ∀ M N : Cart (onNerve B), ∃ (U : HomDiagram M N) (V : HomDiagram (P.push.obj M) (P.push.obj N))
    (φ : U.groups ⟶ V.groups),
    (∀ (t : Δ) (l : U.groups.obj t) (x : M.obj.obj (op (op t))),
      V.value t (φ.app t l) (P.unit M (op (op t)) x) = P.unit N (op (op t)) (U.value t l x)) ∧
    ∀ j : Fin 3, IsIso ((HomologicalComplex.homologyFunctor _ (.up ℕ) j.val).map
      ((alternatingCofaceMapComplex AddCommGrpCat).map φ))

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Completeness and injectivity of multiplication
by h are required at every vertex of both nerves. -/
@[expose] def CompleteRegular (B : Δ ⥤ CommAlgCat.{0} S) : Prop :=
  ∀ t, let A := B.obj t
    IsAdicComplete (Ideal.span {algebraMap S A h}) A ∧ Function.Injective (algebraMap S A h * ·)

section HomDiagramHelpers

/-- The transport of module maps along the cofaces and codegeneracies of a cartesian module. -/
private noncomputable def homTransport {B₀ : Δ ⥤ CommRingCat.{0}} (M N : Cart (onNerve B₀))
    {t u : Δ} (f : t ⟶ u) :
    (M.obj.obj (op (op t)) ⟶ N.obj.obj (op (op t))) →+
      (M.obj.obj (op (op u)) ⟶ N.obj.obj (op (op u))) where
  toFun l := absTransport _ (M.obj.map f.op.op) (N.obj.map f.op.op) (M.property.1 f.op.op) l
  map_zero' := abs_hom_ext _ (M.obj.map f.op.op) (M.property.1 f.op.op) (fun x =>
    (absTransport_apply _ _ _ _ 0 x).trans (map_zero (N.obj.map f.op.op).hom))
  map_add' l₁ l₂ := abs_hom_ext _ (M.obj.map f.op.op) (M.property.1 f.op.op) (fun x =>
    (absTransport_apply _ _ _ _ (l₁ + l₂) x).trans ((map_add (N.obj.map f.op.op).hom (l₁ x) (l₂ x)).trans
      (congrArg₂ (· + ·) (absTransport_apply _ _ _ _ l₁ x).symm
        (absTransport_apply _ _ _ _ l₂ x).symm)))

private theorem homTransport_apply {B₀ : Δ ⥤ CommRingCat.{0}} (M N : Cart (onNerve B₀))
    {t u : Δ} (f : t ⟶ u) (l : M.obj.obj (op (op t)) ⟶ N.obj.obj (op (op t)))
    (x : M.obj.obj (op (op t))) :
    homTransport M N f l (M.obj.map f.op.op x) = N.obj.map f.op.op (l x) :=
  absTransport_apply _ _ _ _ _ x

/-- The cosimplicial abelian group of module maps between two cartesian modules. -/
private noncomputable def homGroups {B₀ : Δ ⥤ CommRingCat.{0}} (M N : Cart (onNerve B₀)) :
    Δ ⥤ AddCommGrpCat.{0} where
  obj t := AddCommGrpCat.of (M.obj.obj (op (op t)) ⟶ N.obj.obj (op (op t)))
  map f := AddCommGrpCat.ofHom (homTransport M N f)
  map_id t := by
    ext1
    refine AddMonoidHom.ext (fun l => ?_)
    refine abs_hom_ext _ (M.obj.map (𝟙 t).op.op) (M.property.1 (𝟙 t).op.op) (fun x => ?_)
    exact (homTransport_apply M N (𝟙 t) l x).trans ((pm_map_id_apply N.obj _ (l x)).trans
      (congrArg l (pm_map_id_apply M.obj _ x)).symm)
  map_comp {t u v} f g := by
    ext1
    refine AddMonoidHom.ext (fun l => ?_)
    refine abs_hom_ext _ (M.obj.map (f ≫ g).op.op) (M.property.1 (f ≫ g).op.op) (fun x => ?_)
    refine (homTransport_apply M N (f ≫ g) l x).trans ?_
    have hM := pm_map_comp_apply M.obj f.op.op g.op.op x
    have hN := pm_map_comp_apply N.obj f.op.op g.op.op (l x)
    refine hN.trans (Eq.trans ?_ (congrArg (homTransport M N g (homTransport M N f l)) hM).symm)
    exact (congrArg (N.obj.map g.op.op) (homTransport_apply M N f l x)).symm.trans
      (homTransport_apply M N g (homTransport M N f l) (M.obj.map f.op.op x)).symm

/-- The internal Hom diagram built from cartesian transport. -/
private noncomputable def homDiagram {B₀ : Δ ⥤ CommRingCat.{0}} (M N : Cart (onNerve B₀)) :
    HomDiagram M N where
  groups := homGroups M N
  value _ := AddEquiv.refl _
  transport f l x := homTransport_apply M N f l x

/-- Scalar extension along a ring map that is the identity on every vertex. -/
private noncomputable def idExtension {B₀ : Δ ⥤ CommRingCat.{0}} (f₀ : B₀ ⟶ B₀)
    (hf : ∀ t, (f₀.app t).hom = RingHom.id _) :
    Extension (Functor.whiskerLeft (opOpEquivalence Δ).functor f₀) where
  push := 𝟭 _
  unit M t := (ModuleCat.restrictScalarsId' _ (hf _)).inv.app (M.obj.obj t)
  baseChange _ _ := idUnit_isIso _ _ _
  natural _ _ _ _ _ := rfl
  on_maps _ _ _ := rfl

private theorem idExtension_isEquivalence {B₀ : Δ ⥤ CommRingCat.{0}} (f₀ : B₀ ⟶ B₀)
    (hf : ∀ t, (f₀.app t).hom = RingHom.id _) : (idExtension f₀ hf).push.IsEquivalence :=
  inferInstanceAs (𝟭 _).IsEquivalence

private theorem idExtension_lowDegrees {B₀ : Δ ⥤ CommRingCat.{0}} (f₀ : B₀ ⟶ B₀)
    (hf : ∀ t, (f₀.app t).hom = RingHom.id _) : LowDegrees (idExtension f₀ hf) := by
  intro M N
  exact ⟨homDiagram M N, homDiagram M N, 𝟙 _, fun _ _ _ => rfl, fun _ => inferInstance⟩

end HomDiagramHelpers

section PointHelpers

private theorem h_ne_zero : (h : S) ≠ 0 := by
  have : (h : S) = Polynomial.X - Polynomial.C 1 := by rw [Polynomial.C_1]; rfl
  rw [this]
  exact Polynomial.X_sub_C_ne_zero 1

private theorem point_regular :
    Function.Injective (algebraMap S (AdicCompletion (Ideal.span (Set.singleton h)) S) h * ·) := by
  have hreg : IsSMulRegular S h := fun x y hxy => mul_left_cancel₀ h_ne_zero hxy
  exact (hreg.of_flat :
    IsSMulRegular (AdicCompletion (Ideal.span (Set.singleton h)) S) (algebraMap S _ h))

private theorem point_complete :
    IsAdicComplete (Ideal.span {algebraMap S (AdicCompletion (Ideal.span (Set.singleton h)) S) h})
      (AdicCompletion (Ideal.span (Set.singleton h)) S) := by
  have hfg : (Ideal.span (Set.singleton h) : Ideal S).FG := ⟨{h}, by simp; rfl⟩
  have h2 : IsAdicComplete ((Ideal.span (Set.singleton h)).map
      (algebraMap S (AdicCompletion (Ideal.span (Set.singleton h)) S)))
      (AdicCompletion (Ideal.span (Set.singleton h)) S) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete hfg)
  have hs : Set.singleton h = {h} := rfl
  rwa [Ideal.map_span, hs, Set.image_singleton] at h2

private theorem point_quotient_nontrivial :
    Nontrivial (S ⧸ (Ideal.span (Set.singleton h) : Ideal S) ^ 1) := by
  rw [Ideal.Quotient.nontrivial_iff, pow_one]
  intro htop
  have hu : IsUnit (h : S) := Ideal.span_singleton_eq_top.mp htop
  have hu' := hu.map (Polynomial.evalRingHom (1 : ℤ))
  have : Polynomial.evalRingHom (1 : ℤ) (h : S) = 0 := by
    simp [h]
  rw [this] at hu'
  exact not_isUnit_zero hu'

private theorem point_nontrivial :
    Nontrivial (reduction.obj (CommAlgCat.of S (AdicCompletion (Ideal.span (Set.singleton h)) S))) := by
  obtain ⟨e, -⟩ := reduction_spec
  let I : Ideal S := Ideal.span (Set.singleton h)
  have := point_quotient_nontrivial
  have hker : Ideal.span {algebraMap S (AdicCompletion I S) h} ≤
      RingHom.ker (AdicCompletion.evalₐ I 1).toRingHom := by
    have hz : AdicCompletion.evalₐ I 1 (algebraMap S (AdicCompletion I S) h) = 0 := by
      rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, pow_one]
      exact Ideal.subset_span rfl
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact hz
  let ψ : reducedRing (CommAlgCat.of S (AdicCompletion I S)) →+* S ⧸ I ^ 1 :=
    Ideal.Quotient.lift _ (AdicCompletion.evalₐ I 1).toRingHom (fun a ha => hker ha)
  exact (ψ.comp (e _).hom.hom).domain_nontrivial

end PointHelpers

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. The constant nonzero completed base with its
identity map satisfies all lifting hypotheses, including the internal Hom test. -/
theorem lifting_point_witness : ∃ (A : CommAlgCat.{0} S)
    (_ : A ≃ₐ[S] AdicCompletion (Ideal.span (Set.singleton h)) S),
    let C := (Functor.const Δ).obj A
    CompleteRegular C ∧ ∃ P : Extension (Functor.whiskerLeft (opOpEquivalence Δ).functor
      (Functor.whiskerRight (𝟙 C) reduction)), P.push.IsEquivalence ∧ LowDegrees P ∧
      Nontrivial (reduction.obj A) := by
  refine ⟨CommAlgCat.of S (AdicCompletion (Ideal.span (Set.singleton h)) S), AlgEquiv.refl, ?_⟩
  intro C
  refine ⟨fun _ => ⟨point_complete, point_regular⟩, idExtension _ (fun t => ?_),
    idExtension_isEquivalence _ _, idExtension_lowDegrees _ _, point_nontrivial⟩
  rw [Functor.whiskerRight_app, NatTrans.id_app, CategoryTheory.Functor.map_id]
  rfl

end Masullo.ADII.Site.Lifting
