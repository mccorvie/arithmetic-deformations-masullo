module

public import Masullo.PartI.Chapter2.CrystallineSite
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.CompletedComparison
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.SiteComparison
import Masullo.PartI.Chapter3.QDeRham.CompletedCrisComparison_Imports

/-!
# The completed structure sheaf on `Cris_q(X)` and the Taylor comparison

Complete, Part I, Proposition I.3.2.1.3 and Definition I.3.2.1.2, p. 84, with the equation (I.3.2.1.1)
defining `Ô_{q,X}`. On the current-edition site `CrisQ X` (`Masullo.Complete.CrystallineSite`):

* `quotientSheaf X s`, `completedSheaf X`, `completionSheafMap X`: the quotient sheaves `O_{q,X}/h^s`,
  the completed structure sheaf `Ô_{q,X}` and the map `O_{q,X} → Ô_{q,X}`;
* `completedSiteCohomology X`, `completionMap X`: `RΓ(Cris_q(X), Ô_{q,X})` and the map induced by
  `O_{q,X} → Ô_{q,X}`;
* `qOmega`: the intrinsic `q`-de Rham complex `qΩ_A` of Definition I.3.2.1.2;
* `completedSiteCohomology_isCompletion`: the map `RΓ(O_{q,X}) → RΓ(Ô_{q,X})` is a derived `h`-adic
  completion ("derived sections commute with limits and finite cofibres", p. 84);
* `completedSiteCohomology_iso` and `completedSiteCohomology_affine`: the first equivalence of
  (I.3.2.1.4), clause `c1`; `completedSiteCohomology_natural` and `completedSiteCohomology_natural_mul`:
  its naturality, clause `c2`, relative to the natural functors of `comparison_natural_mul`.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.Crystals Masullo.ADII.Hab.TaylorNatural

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "D" => DerivedCategory (ModuleCat Habiro)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

variable (X : SmSch)

/-! ### The completed structure sheaf -/

/-- Paper: Complete Equation (I.3.2.1.1), p. 83. Multiplication by `h ^ s` on a sheaf of `ℋ`-modules
on `Cris_q(X)`, with `h = q - 1`. -/
@[expose] def hPowMul (s : ℕ) (F : Sheaf (topology X) (ModuleCat.{0} Habiro)) : F ⟶ F :=
  (H ^ s) • 𝟙 F

/-- On each object of the site, `hPowMul` is multiplication by `h ^ s`. -/
theorem hPowMul_app (s : ℕ) (F : Sheaf (topology X) (ModuleCat.{0} Habiro)) (W : (CrisQ X)ᵒᵖ) :
    (hPowMul X s F).hom.app W = (H ^ s) • 𝟙 (F.obj.obj W) := by rfl

/-- Paper: Complete Equation (I.3.2.1.1), p. 83. The quotient sheaf `O_{q,X}/h^s`: the cokernel of
multiplication by `h ^ s` on the structure sheaf, in the abelian category of sheaves of `ℋ`-modules
(the sheafification of the presheaf quotient). -/
@[expose] def quotientSheaf (s : ℕ) : Sheaf (topology X) (ModuleCat.{0} Habiro) :=
  cokernel (hPowMul X s (structureSheaf X))

/-- Multiplication by `h ^ (s + 1)` is multiplication by `h` followed by multiplication by `h ^ s`. -/
theorem hPowMul_succ (s : ℕ) :
    hPowMul X (s + 1) (structureSheaf X) =
      hPowMul X 1 (structureSheaf X) ≫ hPowMul X s (structureSheaf X) := by
  simp only [hPowMul, pow_one, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  rw [pow_succ]

/-- The quotient maps `O_{q,X} → O_{q,X}/h^s`. -/
@[expose] def quotientProjection (s : ℕ) : structureSheaf X ⟶ quotientSheaf X s :=
  cokernel.π (hPowMul X s (structureSheaf X))

/-- The quotient map kills the image of multiplication by `h ^ s`. -/
theorem hPowMul_quotientProjection (s : ℕ) :
    hPowMul X s (structureSheaf X) ≫ quotientProjection X s = 0 :=
  cokernel.condition _

/-- Paper: Complete Equation (I.3.2.1.1), p. 83. The transition map `O_{q,X}/h^{s+1} → O_{q,X}/h^s`,
induced by the identity of `O_{q,X}`. -/
@[expose] def quotientSheafMap (s : ℕ) : quotientSheaf X (s + 1) ⟶ quotientSheaf X s :=
  cokernel.desc _ (quotientProjection X s) (by
    rw [hPowMul_succ, Category.assoc, hPowMul_quotientProjection, comp_zero])

/-- The transition map commutes with the projections from `O_{q,X}`. -/
theorem quotientProjection_quotientSheafMap (s : ℕ) :
    quotientProjection X (s + 1) ≫ quotientSheafMap X s = quotientProjection X s :=
  cokernel.π_desc _ _ _

/-- Paper: Complete Equation (I.3.2.1.1), p. 83. The tower `s ↦ O_{q,X}/h^s` of quotient sheaves. -/
@[expose] def quotientTower : ℕᵒᵖ ⥤ Sheaf (topology X) (ModuleCat.{0} Habiro) :=
  Functor.ofOpSequence (X := fun s => quotientSheaf X s) (quotientSheafMap X)

/-- The transition map of the tower from `s + 1` to `s` is `quotientSheafMap`. -/
theorem quotientTower_map_succ (s : ℕ) :
    (quotientTower X).map (homOfLE (s.le_add_right 1)).op = quotientSheafMap X s :=
  Functor.ofOpSequence_map_homOfLE_succ _ s

/-- Paper: Complete Equation (I.3.2.1.1), p. 83. The completed structure sheaf
`Ô_{q,X} = lim_s O_{q,X}/h^s`, the limit being taken in the category of sheaves of `ℋ`-modules.

Deviation: the manuscript defines `Ô_{q,X} = R lim_s (O_{q,X} /ᴸ h^s)` and then proves in Lemma
I.3.2.1.1 (`1:lem:s2-nil`, p. 83) that the derived limit is the ordinary limit of the quotient sheaves
`O_{q,X}/h^s`, concentrated in degree zero. We take this ordinary limit as the definition, so the
identification of the derived limit with `completedSheaf X` is the content of that lemma and is not
asserted here. -/
@[expose] def completedSheaf : Sheaf (topology X) (ModuleCat.{0} Habiro) :=
  limit (quotientTower X)

/-- The projection `Ô_{q,X} → O_{q,X}/h^s`. -/
@[expose] def completedProjection (s : ℕ) : completedSheaf X ⟶ quotientSheaf X s :=
  limit.π (quotientTower X) ⟨s⟩

/-- The cone on the tower of quotient sheaves with vertex `O_{q,X}`, with components the quotient
maps. -/
@[expose] def completionCone : Cone (quotientTower X) :=
  Cone.mk (structureSheaf X)
    (NatTrans.ofOpSequence (F := (Functor.const ℕᵒᵖ).obj (structureSheaf X))
      (G := quotientTower X) (fun s => quotientProjection X s) (fun s => by
        rw [Functor.const_obj_map, quotientTower_map_succ]
        exact (Category.id_comp (quotientProjection X s)).trans
          (quotientProjection_quotientSheafMap X s).symm))

/-- Paper: Complete Equation (I.3.2.1.1), p. 83. The map `O_{q,X} → Ô_{q,X}`, with components the
quotient maps. -/
@[expose] def completionSheafMap : structureSheaf X ⟶ completedSheaf X :=
  limit.lift (quotientTower X) (completionCone X)

/-- The component of the map `O_{q,X} → Ô_{q,X}` at `s` is the quotient map. -/
theorem completionSheafMap_completedProjection (s : ℕ) :
    completionSheafMap X ≫ completedProjection X s = quotientProjection X s :=
  limit.lift_π (completionCone X) (op s)

section DerivedCompletion
open CategoryTheory.Pretriangulated

section TowerComparison

-- Identify the counit on objects in degree zero first. Right acyclicity then gives
-- the same bijection for every source in the unbounded derived category.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
local notation "I" => DerivedCategory.singleFunctor A 0
local notation "J" => DerivedCategory.singleFunctor B 0
local notation "L" => F.mapDerivedCategory

private theorem ccc357_congr {X Y : Sort*} {f g : X → Y} (hg : Function.Bijective g)
    (h : ∀ x, f x = g x) : Function.Bijective f := (funext h : f = g).symm ▸ hg

variable [EnoughInjectives A] [EnoughInjectives B] [G.Additive]

private theorem ccc357_heart (adj : F ⊣ G) (Q : B) (X : A) :
    Function.Bijective (fun f : (I).obj X ⟶ (I).obj (G.obj Q) =>
      (L).map f ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj Q) ≫
      (J).map (adj.counit.app Q)) := by
  let t := F.mapDerivedCategorySingleFunctor 0
  let e := (adj.homEquiv X Q).symm.trans
    ((Functor.FullyFaithful.ofFullyFaithful (J)).homEquiv.trans
      ((t.app X).symm.homCongr (Iso.refl _)))
  have hi : Function.Bijective ((I).map : (X ⟶ G.obj Q) → _) :=
    ⟨(I).map_injective, (I).map_surjective⟩
  apply (Function.Bijective.of_comp_iff _ hi).mp
  refine ccc357_congr e.bijective fun f => ?_
  have hn : (L).map ((I).map f) ≫ t.hom.app (G.obj Q) =
      t.hom.app X ≫ (J).map (F.map f) := t.hom.naturality f
  let q := adj.counit.app Q
  exact (Category.assoc _ (t.hom.app (G.obj Q)) ((J).map q)).symm.trans
    ((congrArg (· ≫ (J).map q) hn).trans ((Category.assoc _ _ _).trans
      ((congrArg (t.hom.app X ≫ ·) (((J).map_comp _ _).symm.trans
        (congrArg (J).map (adj.homEquiv_counit X Q f).symm))).trans
          (congrArg (t.hom.app X ≫ ·) (Category.comp_id _).symm))))

private theorem ccc357_adj (adj : F ⊣ G) (Q : B) (hQ : G.rightAcyclic Q)
    (Z : DerivedCategory A) :
    Function.Bijective (fun f : Z ⟶ (I).obj (G.obj Q) =>
      (L).map f ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj Q) ≫
      (J).map (adj.counit.app Q)) := by
  let V := (DerivedCategory.Plus.singleFunctor B 0).obj Q
  let E := fun X => adj.unboundedHomEquiv X V
  let M := (I).obj (G.obj Q)
  let p : (L).obj M ⟶ V.obj := (F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj Q) ≫
    (J).map (adj.counit.app Q)
  let a := E M p
  let d : (G.rightDerivedFunctorPlus.obj V).obj ≅ M := DerivedCategory.Plus.ι.mapIso
    (Stacks.Cohomology.AffineComparison.rightDerivedFunctorPlusObjSingleIso G Q hQ)
  have h : Function.Bijective (fun f : M ⟶ M => f ≫ a) := by
    have eq : (fun f : M ⟶ M => f ≫ a) = E M ∘ (fun f => (L).map f ≫ p) := by
      funext f
      exact (adj.unboundedHomEquiv_naturality_left f V p).symm
    rw [eq]
    exact (E M).bijective.comp (ccc357_heart adj Q _)
  obtain ⟨b, hb : b ≫ a = d.inv⟩ := h.surjective d.inv
  have ha : IsIso a := by
    refine ⟨d.hom ≫ b, h.injective ?_, by rw [Category.assoc, hb, d.hom_inv_id]⟩
    exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (d.hom ≫ ·) hb).trans d.hom_inv_id))).trans
        ((Category.comp_id a).trans (Category.id_comp a).symm))
  apply (Function.Bijective.of_comp_iff' (E Z).bijective _).mp
  exact ccc357_congr ((isIso_iff_yoneda_map_bijective a).mp ha Z)
    (fun f => adj.unboundedHomEquiv_naturality_left f V p)

end

section
variable {C : Type*} [Category* C] [Abelian C]
local notation "I" => DerivedCategory.singleFunctor C 0
local notation "J" => DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "Δ" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)
local notation "L" => Functor.mapDerivedCategory (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)

private theorem ccc357_bij {A B E Z : DerivedCategory C}
    {u : A ⟶ B} {v : B ⟶ E} {w : E ⟶ A⟦(1 : ℤ)⟧}
    (hd : Triangle.mk u v w ∈ distTriang _) (h : ∀ f : Z ⟶ A, f = 0)
    (h' : ∀ f : Z ⟶ A⟦(1 : ℤ)⟧, f = 0) :
    Function.Bijective (fun f : Z ⟶ B => f ≫ v) := by
  constructor
  · intro x y he
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ hd (x - y)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.mpr he))
    exact sub_eq_zero.mp (hf.trans (by rw [h f, zero_comp]))
  · intro z
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ hd z (h' _)
    exact ⟨f, hf.symm⟩

-- Factor through the image once, both for the cone and for acyclicity of the cokernel.
private theorem ccc357_imageSequences {A B E : C} (m : A ⟶ B) (q : B ⟶ E)
    (hz : m ≫ q = 0) (hc : IsColimit (CokernelCofork.ofπ q hz)) :
    ∃ (e : A ⟶ kernel q) (hk : kernel.ι m ≫ e = 0), e ≫ kernel.ι q = m ∧
      (ShortComplex.mk (kernel.ι m) e hk).ShortExact ∧ (ShortComplex.kernelSequence q).ShortExact := by
  let e := kernel.lift q m hz
  have he : Epi e := ((ShortComplex.mk m q hz).exact_of_g_is_cokernel hc).epi_kernelLift
  have hq : Epi q := epi_of_isColimit_cofork hc
  have hk : kernel.ι m ≫ e = 0 := by
    rw [← cancel_mono (kernel.ι q), Category.assoc, kernel.lift_ι, kernel.condition, zero_comp]
  let S := ShortComplex.mk (kernel.ι m) e hk
  let φ : S ⟶ ShortComplex.kernelSequence m :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι q)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp m).trans (kernel.lift_ι q m hz).symm)
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 (kernel m)))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 A))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι q))
  have hs : S.ShortExact := ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr (ShortComplex.kernelSequence_exact m))
    (inferInstanceAs (Mono (kernel.ι m))) he
  have ht : (ShortComplex.kernelSequence q).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact q)
      (inferInstanceAs (Mono (kernel.ι q))) hq
  exact ⟨e, hk, kernel.lift_ι _ _ _, hs, ht⟩

-- The octahedron compares the cone of m to its cokernel. The remaining term is
-- the shifted kernel, which will be invisible to maps from constant diagrams.
private theorem ccc357_cone {A B E : C} (m : A ⟶ B) (q : B ⟶ E)
    (hz : m ≫ q = 0) (hc : IsColimit (CokernelCofork.ofπ q hz)) :
    ∃ (K : DerivedCategory C) (v : (I).obj B ⟶ K)
      (w : K ⟶ ((I).obj A)⟦(1 : ℤ)⟧) (a : K ⟶ (I).obj E),
      Triangle.mk ((I).map m) v w ∈ distTriang _ ∧ v ≫ a = (I).map q ∧
      ∀ (Z : DerivedCategory C),
        (∀ f : Z ⟶ ((I).obj (kernel m))⟦(1 : ℤ)⟧, f = 0) →
        (∀ f : Z ⟶ (((I).obj (kernel m))⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧, f = 0) →
        Function.Bijective (fun f : Z ⟶ K => f ≫ a) := by
  obtain ⟨e, _, he, hs, ht⟩ := ccc357_imageSequences m q hz hc
  obtain ⟨K, v, w, hd⟩ := distinguished_cocone_triangle ((I).map m)
  have hfac : (I).map e ≫ (I).map (kernel.ι q) = (I).map m :=
    ((I).map_comp _ _).symm.trans (congrArg (I).map he)
  let o := Triangulated.someOctahedron hfac (rot_of_distTriang _ hs.singleTriangle_distinguished)
    ht.singleTriangle_distinguished hd
  exact ⟨K, v, w, o.m₃, hd, o.comm₃, fun _ => ccc357_bij o.mem⟩

private theorem ccc357_represent {O M : C} {T Q : ℕᵒᵖ ⥤ C}
    (m : T ⟶ (Δ).obj O) (q : (Δ).obj O ⟶ Q) (hz : m ≫ q = 0)
    (hc : IsColimit (CokernelCofork.ofπ q hz))
    (p : (Δ).obj M ⟶ Q) (i : O ⟶ M) (hi : (Δ).map i ≫ p = q)
    (hk : ∀ Z : DerivedCategory C,
      (∀ f : (L).obj Z ⟶ ((J).obj (kernel m))⟦(1 : ℤ)⟧, f = 0) ∧
      (∀ f : (L).obj Z ⟶ (((J).obj (kernel m))⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧, f = 0))
    (hp : ∀ Z : DerivedCategory C, Function.Bijective
      (fun f : Z ⟶ (I).obj M => (L).map f ≫ ((Δ).mapDerivedCategorySingleFunctor 0).hom.app M ≫
        (J).map p)) :
    ∃ (K : DerivedCategory (ℕᵒᵖ ⥤ C)) (v : (J).obj ((Δ).obj O) ⟶ K)
      (w : K ⟶ ((J).obj T)⟦(1 : ℤ)⟧) (π : (L).obj ((I).obj M) ⟶ K),
      Triangle.mk ((J).map m) v w ∈ distTriang _ ∧
      (L).map ((I).map i) ≫ π = ((Δ).mapDerivedCategorySingleFunctor 0).hom.app O ≫ v ∧
      ∀ Z : DerivedCategory C, Function.Bijective
        (fun f : Z ⟶ (I).obj M => (L).map f ≫ π) := by
  obtain ⟨K, v, w, a, hd, hv, ha⟩ := ccc357_cone m q hz hc
  have hb (Z : DerivedCategory C) := ha ((L).obj Z) (hk Z).1 (hk Z).2
  let t := ((Δ).mapDerivedCategorySingleFunctor 0).hom
  obtain ⟨π, hπ⟩ := (hb ((I).obj M)).surjective (t.app M ≫ (J).map p)
  refine ⟨K, v, w, π, hd, ?_, fun Z => ?_⟩
  · apply (hb ((I).obj O)).injective
    have hn : (L).map ((I).map i) ≫ t.app M = t.app O ≫ (J).map ((Δ).map i) :=
      t.naturality i
    exact (Category.assoc _ π a).trans (((congrArg ((L).map ((I).map i) ≫ ·) hπ).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (J).map p) hn).trans
      ((Category.assoc _ _ _).trans (congrArg (t.app O ≫ ·)
        (((J).map_comp _ _).symm.trans (congrArg (J).map hi))))))).trans
      ((congrArg (t.app O ≫ ·) hv.symm).trans (Category.assoc _ _ _).symm))
  · have eq (f : Z ⟶ (I).obj M) : ((L).map f ≫ π) ≫ a =
        (L).map f ≫ t.app M ≫ (J).map p :=
      (Category.assoc _ π a).trans (congrArg ((L).map f ≫ ·) hπ)
    constructor
    · intro x y he
      exact (hp Z).injective ((eq x).symm.trans ((congrArg (· ≫ a) he).trans (eq y)))
    · intro y
      obtain ⟨f, hf⟩ := (hp Z).surjective (y ≫ a)
      exact ⟨f, (hb Z).injective ((eq f).trans hf)⟩

private theorem ccc357_shift {Y : DerivedCategory (ℕᵒᵖ ⥤ C)}
    (h : ∀ Z : DerivedCategory C, ∀ f : (L).obj Z ⟶ Y, f = 0)
    (Z : DerivedCategory C) (g : (L).obj Z ⟶ Y⟦(1 : ℤ)⟧) : g = 0 := by
  let adj := (shiftEquiv' (DerivedCategory (ℕᵒᵖ ⥤ C)) (-1) 1 (by decide)).toAdjunction
  obtain ⟨f, hf⟩ := (adj.homEquiv ((L).obj Z) Y).surjective g
  let e := ((L).commShiftIso (-1 : ℤ)).app Z
  have he : f = 0 := (cancel_epi e.hom).mp ((h _ (e.hom ≫ f)).trans comp_zero.symm)
  rw [← hf, he, Adjunction.homEquiv_apply, Functor.map_zero, comp_zero]

variable [HasLimitsOfShape ℕᵒᵖ C] [EnoughInjectives C] [EnoughInjectives (ℕᵒᵖ ⥤ C)]
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

private theorem ccc357_derived {O : C} {T Q : ℕᵒᵖ ⥤ C}
    (m : T ⟶ (Δ).obj O) (q : (Δ).obj O ⟶ Q) (hz : m ≫ q = 0)
    (hc : IsColimit (CokernelCofork.ofπ q hz))
    (i : O ⟶ limit Q) (hi : ∀ n, i ≫ limit.π Q n = q.app n)
    (hk : lim.rightAcyclic (kernel m)) (hk0 : IsZero (limit (kernel m)))
    (hq : lim.rightAcyclic Q) :
    ∃ (K : DerivedCategory (ℕᵒᵖ ⥤ C)) (v : (J).obj ((Δ).obj O) ⟶ K)
      (w : K ⟶ ((J).obj T)⟦(1 : ℤ)⟧) (π : (L).obj ((I).obj (limit Q)) ⟶ K),
      Triangle.mk ((J).map m) v w ∈ distTriang _ ∧
      (L).map ((I).map i) ≫ π = ((Δ).mapDerivedCategorySingleFunctor 0).hom.app O ≫ v ∧
      ∀ Z : DerivedCategory C, Function.Bijective
        (fun f : Z ⟶ (I).obj (limit Q) => (L).map f ≫ π) := by
  let a : Δ ⊣ lim := constLimAdj
  have hv (Z : DerivedCategory C) (f : (L).obj Z ⟶ (J).obj (kernel m)) : f = 0 := by
    obtain ⟨g, hg⟩ := (ccc357_adj a _ hk Z).surjective f
    have hg0 : g = 0 := ((I).map_isZero hk0).eq_of_tgt _ _
    simp only [← hg, hg0, Functor.map_zero, zero_comp]
  exact ccc357_represent m q hz hc (a.counit.app Q) i (NatTrans.ext (funext hi))
    (fun Z => ⟨ccc357_shift hv Z, ccc357_shift (ccc357_shift hv) Z⟩)
    (ccc357_adj a Q hq)

end

-- On abelian groups the Milnor sequence compares a limit of complexes with
-- two exact products. We apply it to sections of an injective tower resolution.
section
universe u
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
section

private def ccc357_towerTerms : (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ Discrete ℕ ⥤ AddCommGrpCat.{u} where
  obj F := Discrete.functor fun n ↦ F.obj (op n)
  map f := Discrete.natTrans fun n ↦ f.app (op n.as)

private instance ccc357_towerTermsAdditive : ccc357_towerTerms.{u}.Additive where
  map_add := rfl

private def ccc357_towerProduct : (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u} :=
  ccc357_towerTerms ⋙ lim

private instance ccc357_towerProductAdditive : ccc357_towerProduct.{u}.Additive where
  map_add := by
    intro F G f g
    apply limit.hom_ext
    intro n
    dsimp only [ccc357_towerProduct, Functor.comp_map]
    refine Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ _).symm
    simp only [lim_map, limMap_π, Preadditive.comp_add, Functor.map_add, NatTrans.app_add]

private def ccc357_towerLimitToProduct :
    (lim (J := ℕᵒᵖ) (C := AddCommGrpCat.{u})) ⟶ ccc357_towerProduct.{u} where
  app F := Pi.lift fun n : ℕ ↦ limit.π F (op n)
  naturality F G f := Pi.hom_ext _ _ fun n ↦ by
    change (lim.map f ≫ Pi.lift (fun i : ℕ ↦ limit.π G (op i))) ≫ Pi.π _ n =
      (Pi.lift (fun i : ℕ ↦ limit.π F (op i)) ≫ Limits.Pi.map (fun i : ℕ ↦ f.app (op i))) ≫ Pi.π _ n
    simp only [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Pi.map_π, lim_map, limMap_π]

private def ccc357_towerProductDifference : ccc357_towerProduct.{u} ⟶ ccc357_towerProduct where
  app F := F.towerDifference
  naturality _ _ f := (Functor.towerDifference_naturality f).symm

private def ccc357_towerExactSequence (K : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
    ShortComplex (CochainComplex AddCommGrpCat.{u} ℕ) :=
  ShortComplex.mk ((ccc357_towerLimitToProduct.{u}.mapHomologicalComplex upN).app K)
    ((ccc357_towerProductDifference.mapHomologicalComplex upN).app K) (by
      apply HomologicalComplex.hom_ext
      intro j
      exact (K.X j).lift_π_app_towerDifference (limit.cone _))

private theorem ccc357_towerExactSequence_shortExact (K : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (h : ∀ j, Epi (K.X j).towerDifference) : (ccc357_towerExactSequence K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  have hk := Functor.isLimitKernelForkOfIsLimit (limit.isLimit (K.X j))
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hk)
    (mono_of_isLimit_fork hk) (h j)

private theorem ccc357_towerProduct_quasiIso {K L : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) [QuasiIso f] : QuasiIso ((ccc357_towerProduct.mapHomologicalComplex upN).map f) := by
  let T := ccc357_towerTerms.{u}
  have hT : QuasiIso ((T.mapHomologicalComplex upN).map f) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).2
    intro n
    exact HomologicalComplex.quasiIso_map_of_preservesHomology f ((evaluation _ _).obj (op n.as))
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    ((T.mapHomologicalComplex upN).map f) lim

private theorem ccc357_towerLimit_quasiIso {K L : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) [QuasiIso f] (hK : ∀ j, Epi (K.X j).towerDifference)
    (hL : ∀ j, Epi (L.X j).towerDifference) :
    QuasiIso ((lim.mapHomologicalComplex upN).map f) := by
  let φ : ccc357_towerExactSequence K ⟶ ccc357_towerExactSequence L :=
    { τ₁ := (lim.mapHomologicalComplex upN).map f
      τ₂ := (ccc357_towerProduct.mapHomologicalComplex upN).map f
      τ₃ := (ccc357_towerProduct.mapHomologicalComplex upN).map f
      comm₁₂ := (ccc357_towerLimitToProduct.{u}.mapHomologicalComplex upN).naturality f
      comm₂₃ := (ccc357_towerProductDifference.mapHomologicalComplex upN).naturality f }
  let O := HomologicalComplex.opFunctor AddCommGrpCat.{u} upN
  have hp := ccc357_towerProduct_quasiIso f
  apply (HomologicalComplex.quasiIso_opFunctor_map_iff _).1
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ (O.mapShortComplex.map (ShortComplex.opMap φ))
    ((ccc357_towerExactSequence_shortExact L hL).op.map_of_exact O)
    ((ccc357_towerExactSequence_shortExact K hK).op.map_of_exact O)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)

end

section

private theorem ccc357_towerDifference_epi {T : ℕᵒᵖ ⥤ AddCommGrpCat.{u}}
    (h : Function.Surjective (fun x : ∀ n : ℕ, T.obj (op n) ↦
      fun n ↦ x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1)))) :
    Epi T.towerDifference := by
  let M := fun n : ℕ ↦ T.obj (op n)
  let e := Concrete.productEquiv M
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro y
  obtain ⟨x, hx⟩ := h (e y)
  refine ⟨e.symm x, e.injective ?_⟩
  funext n
  rw [Concrete.productEquiv_apply_apply, ← congrFun hx n]
  have hd := ConcreteCategory.congr_hom (T.towerDifference_π n) (e.symm x)
  change Pi.π M n (T.towerDifference (e.symm x)) =
    x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1))
  change Pi.π M n (T.towerDifference (e.symm x)) =
    Pi.π M n (e.symm x) - T.map (homOfLE (Nat.le_succ n)).op
      (Pi.π M (n+1) (e.symm x)) at hd
  have hπ (i : ℕ) : Pi.π M i (e.symm x) = x i := Concrete.productEquiv_symm_apply_π M x i
  rw [hπ n, hπ (n+1)] at hd
  exact hd

private theorem ccc357_towerInjectiveTransition {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] (I : ℕᵒᵖ ⥤ A) [Injective I] (n : ℕ) :
    IsSplitEpi (I.map (homOfLE (Nat.le_succ n)).op) := by
  let f : op (n+1) ⟶ op n := (homOfLE (Nat.le_succ n)).op
  let M := I.obj (op n)
  let E := fun a : ℕᵒᵖ ↦ (evaluationLeftAdjoint A a).obj M
  let i : E (op n) ⟶ E (op (n+1)) :=
    { app a := Sigma.map' (fun g : op n ⟶ a ↦ f ≫ g) (fun _ ↦ 𝟙 M)
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint, Category.assoc] }
  have (a : ℕᵒᵖ) : Mono (i.app a) :=
    MonoCoprod.mono_map'_of_injective (fun _ ↦ M) (fun g : op n ⟶ a ↦ f ≫ g)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have : Mono i := NatTrans.mono_of_mono_app _
  let j : E (op n) ⟶ I :=
    { app a := Sigma.desc fun g ↦ I.map g
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint] }
  let r := Injective.factorThru j i
  let t := Sigma.ι (fun _ : op (n+1) ⟶ op (n+1) ↦ M) (𝟙 _)
  refine ⟨⟨t ≫ r.app _, (Category.assoc _ _ _).trans
    ((t ≫= (r.naturality f).symm).trans ?_)⟩⟩
  let rn : (∐ fun _ : op (n+1) ⟶ op n ↦ M) ⟶ M := r.app (op n)
  have h := Sigma.ι (fun _ : op n ⟶ op n ↦ M) (𝟙 _) ≫=
    congr_app (Injective.comp_factorThru j i) (op n)
  change Sigma.ι _ (𝟙 (op n)) ≫ Sigma.map' (fun g : op n ⟶ op n ↦ f ≫ g) (fun _ ↦ 𝟙 M) ≫ rn =
    Sigma.ι _ (𝟙 (op n)) ≫ Sigma.desc (fun g : op n ⟶ op n ↦ I.map g) at h
  simp only [Sigma.ι_comp_map'_assoc, Category.comp_id, Category.id_comp, Sigma.ι_comp_desc] at h
  change Sigma.ι _ (𝟙 (op (n+1))) ≫ Sigma.desc (fun g : op (n+1) ⟶ op (n+1) ↦
    Sigma.ι _ (g ≫ f)) ≫ rn = _
  rw [Sigma.ι_comp_desc_assoc, Category.id_comp]
  exact h.trans (I.map_id _)

private theorem ccc357_evaluationTower_preservesInjectives {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] [AB4OfSize.{0} A] (n : ℕᵒᵖ) :
    ((evaluation ℕᵒᵖ A).obj n).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint A n).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (j : ℕᵒᵖ) : Mono (((evaluationLeftAdjoint A n).map f).app j) := by
      let J := Discrete (n ⟶ j)
      let g := (Functor.const J).map f
      have : Mono g := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := J) (C := A)).map g))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight A n)

private def ccc357_evaluationTowerResolution {A : Type*} [Category* A] [Abelian A]
    [HasLimitsOfShape (Discrete ℕ) A] [HasCoproducts.{0} A] [AB4OfSize.{0} A]
    {T : ℕᵒᵖ ⥤ A} (I : InjectiveResolution T) (n : ℕᵒᵖ) :
    InjectiveResolution (T.obj n) := by
  let E := (evaluation ℕᵒᵖ A).obj n
  have := ccc357_evaluationTower_preservesInjectives (A := A) n
  refine
    { cocomplex := (E.mapHomologicalComplex upN).obj I.cocomplex
      ι := ((HomologicalComplex.singleMapHomologicalComplex E upN 0).app T).inv ≫
        (E.mapHomologicalComplex upN).map I.ι
      injective := fun j ↦ E.injective_obj_of_injective (I.injective j)
      quasiIso := ?_ }
  have : QuasiIso ((E.mapHomologicalComplex upN).map I.ι) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology I.ι E
  infer_instance

private theorem ccc357_mapResolution_quasiIsoAt_zero {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] {X : A} (I : InjectiveResolution X)
    (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T] :
    QuasiIsoAt ((T.mapHomologicalComplex upN).map I.ι) 0 := by
  rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
  · exact (ShortComplex.exact_and_mono_f_iff_f_is_kernel _).mpr
      ⟨KernelFork.mapIsLimit _ I.isLimitKernelFork T⟩
  · exact T.map_zero _ _
  · exact T.map_zero _ _
  · change T.map (I.cocomplex.d 0 0) = 0
    rw [HomologicalComplex.shape _ _ _ (by simp), T.map_zero]

end

section

private theorem ccc357_mapResolution_quasiIso {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] {X : A} (I : InjectiveResolution X)
    (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T]
    (h : ∀ j, 0 < j → IsZero (((T.mapHomologicalComplex upN).obj I.cocomplex).homology j)) :
    QuasiIso ((T.mapHomologicalComplex upN).map I.ι) := by
  constructor
  intro j
  rcases j with _ | j
  · exact ccc357_mapResolution_quasiIsoAt_zero I T
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    have hz := T.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 X (j+1) (Nat.succ_ne_zero _))
    have hs := ShortComplex.isZero_homology_of_isZero_X₂
      (((T.mapHomologicalComplex upN).obj ((CochainComplex.single₀ _).obj X)).sc (j+1)) hz
    exact isIso_of_source_target_iso_zero _ hs.isoZero (h (j+1) (Nat.succ_pos _)).isoZero

private theorem ccc357_sectionsOfTowerResolution {A : Type*} [Category* A] [Abelian A]
    [HasLimitsOfShape ℕᵒᵖ A] [HasLimitsOfShape (Discrete ℕ) A]
    [HasCoproducts.{0} A] [AB4OfSize.{0} A]
    (G : ℕᵒᵖ ⥤ A) (I : InjectiveResolution G) (T : A ⥤ AddCommGrpCat.{u})
    [T.Additive] [PreservesFiniteLimits T] [PreservesLimitsOfShape ℕᵒᵖ T]
    (hlim : Epi (G ⋙ T).towerDifference)
    (hH : ∀ n (J : InjectiveResolution (G.obj n)) j, 0 < j →
      IsZero (((T.mapHomologicalComplex upN).obj J.cocomplex).homology j))
    (k : ℕ) (hk : 0 < k) :
    IsZero (((T.mapHomologicalComplex upN).obj ((lim.mapHomologicalComplex upN).obj
      I.cocomplex)).homology k) := by
  let W := (Functor.whiskeringRight ℕᵒᵖ A AddCommGrpCat.{u}).obj T
  let K := (W.mapHomologicalComplex upN).obj ((CochainComplex.single₀ _).obj G)
  let L := (W.mapHomologicalComplex upN).obj I.cocomplex
  let f : K ⟶ L := (W.mapHomologicalComplex upN).map I.ι
  have : QuasiIso f := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).2
    intro n
    let E := (evaluation ℕᵒᵖ A).obj n
    let e := (HomologicalComplex.singleMapHomologicalComplex E upN 0).app G
    let J := ccc357_evaluationTowerResolution I n
    have hq := ccc357_mapResolution_quasiIso J T (hH n J)
    let U := T.mapHomologicalComplex upN
    have hq' : QuasiIso (U.map e.hom ≫ U.map J.ι) := quasiIso_comp _ _
    rw [← U.map_comp] at hq'
    have he : e.hom ≫ J.ι = (E.mapHomologicalComplex upN).map I.ι :=
      e.hom_inv_id_assoc _
    rw [he] at hq'
    exact hq'
  have hK (j : ℕ) : Epi (K.X j).towerDifference := by
    rcases j with _ | j
    · exact hlim
    · have hz := W.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 G (j+1) (Nat.succ_ne_zero _))
      exact (ccc357_towerProduct.map_isZero hz).epi _
  have hL (j : ℕ) : Epi (L.X j).towerDifference := by
    have := I.injective j
    have (n : ℕ) : IsSplitEpi ((L.X j).map (homOfLE (Nat.le_succ n)).op) := by
      have := ccc357_towerInjectiveTransition (I.cocomplex.X j) n
      exact inferInstanceAs (IsSplitEpi (T.map ((I.cocomplex.X j).map (homOfLE (Nat.le_succ n)).op)))
    have := (L.X j).isSplitEpi_towerDifference
      (fun n ↦ section_ ((L.X j).map (homOfLE (Nat.le_succ n)).op)) (fun _ ↦ IsSplitEpi.id _)
    infer_instance
  have hf := ccc357_towerLimit_quasiIso f hK hL
  have hz := (lim (J := ℕᵒᵖ) (C := AddCommGrpCat.{u})).map_isZero (show IsZero (K.X k) from W.map_isZero
      (HomologicalComplex.isZero_single_obj_X upN 0 G k (Nat.ne_of_gt hk)))
  have hs : IsZero (((lim.mapHomologicalComplex upN).obj K).homology k) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ hz
  let e := preservesLimitNatIso (J := ℕᵒᵖ) T
  let e' := (NatIso.mapHomologicalComplex e upN).app I.cocomplex
  exact (hs.of_iso (asIso (HomologicalComplex.homologyMap
    ((lim.mapHomologicalComplex upN).map f) k)).symm).of_iso
      ((HomologicalComplex.homologyFunctor _ _ k).mapIso e')

end

-- Sectionwise vanishing gives vanishing of presheaf homology. Exact
-- sheafification and the counit then give vanishing of sheaf homology.
section
variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {R : Type} [CommRing R]
    {J : GrothendieckTopology C}

private theorem ccc357_detect (K : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℕ) (k : ℕ)
    (h : ∀ W : Cᵒᵖ, IsZero (((((sheafToPresheaf J (ModuleCat.{0} R) ⋙
      (evaluation _ _).obj W) ⋙ forget₂ _ AddCommGrpCat.{0}).mapHomologicalComplex upN).obj K).homology k)) :
    IsZero (K.homology k) := by
  let F := sheafToPresheaf J (ModuleCat.{0} R)
  let G := presheafToSheaf J (ModuleCat.{0} R)
  let P := (F.mapHomologicalComplex upN).obj K
  have hp : IsZero (P.homology k) := by
    refine (CategoryTheory.Functor.isZero_iff _).mpr (fun W => ?_)
    let E := (evaluation Cᵒᵖ (ModuleCat.{0} R)).obj W ⋙ (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
    have hz : IsZero (E.obj (P.homology k)) :=
      (h W).of_iso (ShortComplex.mapHomologyIso (P.sc k) E).symm
    rw [IsZero.iff_id_eq_zero]
    apply (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).map_injective
    exact hz.eq_of_src _ _
  let e : F ⋙ G ≅ 𝟭 _ := asIso (sheafificationAdjunction J (ModuleCat.{0} R)).counit
  let u := NatIso.mapHomologicalComplex e upN ≪≫ Functor.mapHomologicalComplexIdIso _ upN
  have hz : IsZero (((G.mapHomologicalComplex upN).obj P).homology k) :=
    (G.map_isZero hp).of_iso (ShortComplex.mapHomologyIso (P.sc k) G)
  exact hz.of_iso ((HomologicalComplex.homologyFunctor _ upN k).mapIso (u.app K)).symm

private theorem ccc357_acyclic [EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{0} R))]
    (T : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{0} R))
    (hd : ∀ W : Cᵒᵖ, Function.Surjective
      (fun x : ∀ n : ℕ, (T.obj (op n)).obj.obj W => fun n =>
        x n - (T.map (homOfLE (Nat.le_succ n)).op).hom.app W (x (n+1))))
    (ha : ∀ W : Cᵒᵖ, ∀ n, ((sheafToPresheaf J (ModuleCat.{0} R) ⋙ (evaluation _ _).obj W) ⋙
      forget₂ _ AddCommGrpCat.{0}).rightAcyclic (T.obj n)) :
    lim.rightAcyclic T := by
  apply (CategoryTheory.rightAcyclic_iff_isZero_rightDerived lim T).mpr
  intro k hk
  let I := InjectiveResolution.of T
  refine (I.isoRightDerivedObj lim k).isZero_iff.mpr (ccc357_detect _ k (fun W => ?_))
  let E := (sheafToPresheaf J (ModuleCat.{0} R) ⋙ (evaluation _ _).obj W) ⋙
    forget₂ _ AddCommGrpCat.{0}
  refine ccc357_sectionsOfTowerResolution T I E (ccc357_towerDifference_epi (T := T ⋙ E) (hd W)) ?_ k hk
  intro n P j hj
  exact (P.isoRightDerivedObj E j).isZero_iff.mp
    ((CategoryTheory.rightAcyclic_iff_isZero_rightDerived E _).mp (ha W n) j hj)
end
end

-- Solve the Milnor difference equation recursively for surjective transitions
-- and by a finite geometric sum for the torsion kernels.
section
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
variable {R : Type} [CommRing R]

private theorem ccc357_diff {M : ℕ → Type} [∀ n, AddCommGroup (M n)]
    (d : ∀ n, M (n+1) → M n) (hd : ∀ n, Function.Surjective (d n)) :
    Function.Surjective (fun x : ∀ n, M n => fun n => x n - d n (x (n+1))) := by
  intro b
  choose s hs using hd
  let x : ∀ n, M n := Nat.rec (motive := M) 0 (fun n a => s n (a - b n))
  refine ⟨x, funext fun n => ?_⟩
  exact (congrArg (x n - ·) (hs n (x n - b n))).trans (sub_sub_cancel _ _)

private theorem ccc357_solve (t : R) (M : ModuleCat.{0} R) (r : ℕ)
    (ht : ∀ k : ℕ, ∀ b : M, t ^ k • b = 0 → t ^ r • b = 0)
    (x : ℕ → M) (hx : ∀ s, t ^ s • x s = 0) :
    ∃ y : ℕ → M, (∀ s, t ^ s • y s = 0) ∧ ∀ s, y s - t • y (s+1) = x s := by
  let y (s : ℕ) := ∑ j ∈ Finset.range r, t ^ j • x (s+j)
  have hy (s : ℕ) : t ^ s • y s = 0 := by
    dsimp only [y]
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_smul, ← pow_add, hx]
  refine ⟨y, hy, fun s => ?_⟩
  have hsum := (Finset.sum_range_succ (fun j => t ^ j • x (s+j)) r).symm.trans
    (Finset.sum_range_succ' (fun j => t ^ j • x (s+j)) r)
  rw [ht _ _ (hx _), add_zero, pow_zero, one_smul, add_zero] at hsum
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm (x s)]
  refine hsum.trans (congrArg (· + x s) ?_)
  dsimp only [y]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ', smul_smul, Nat.add_right_comm s 1 j, Nat.add_assoc]

private theorem ccc357_points (t : R) (M : ModuleCat.{0} R) (r : ℕ)
    (ht : ∀ k : ℕ, ∀ b : M, t ^ k • b = 0 → t ^ r • b = 0)
    (K : ℕ → ModuleCat.{0} R) (i : ∀ n, K n ⟶ M)
    (a : ℕ → (M ⟶ M)) (ha : ∀ n, ∀ x : M, a n x = t ^ n • x)
    (d : ∀ n, K (n+1) ⟶ K n) (hd : ∀ n, d n ≫ i n = i (n+1) ≫ a 1)
    (hz : ∀ n, i n ≫ a n = 0) (hi : ∀ n, IsLimit (KernelFork.ofι (i n) (hz n))) :
    Function.Surjective (fun x : ∀ n, K n => fun n => x n - d n (x (n+1))) ∧
    ∀ x : ∀ n, K n, (∀ n, d n (x (n+1)) = x n) → ∀ n, x n = 0 := by
  have hin (n : ℕ) := (ModuleCat.mono_iff_injective (i n)).mp (mono_of_isLimit_fork (hi n))
  have hker (n : ℕ) (b : K n) : t ^ n • i n b = 0 :=
    (ha _ _).symm.trans (ConcreteCategory.congr_hom (hz n) b)
  have hstep (n : ℕ) (b : K (n+1)) : i n (d n b) = t • i (n+1) b := by
    exact (ConcreteCategory.congr_hom (hd n) b).trans
      ((ha 1 _).trans (congrArg (· • i (n+1) b) (pow_one t)))
  constructor
  · intro b
    obtain ⟨y, hy, he⟩ := ccc357_solve t M r ht (fun n => i n (b n)) (fun n => hker n _)
    have lift (n : ℕ) : ∃ z : K n, i n z = y n :=
      (ShortComplex.moduleCat_exact_iff (ShortComplex.mk (i n) (a n) (hz n))).mp
        (ShortComplex.exact_of_f_is_kernel _ (hi n)) (y n) ((ha n _).trans (hy n))
    choose z h using lift
    refine ⟨z, funext fun n => hin n ?_⟩
    exact (map_sub (i n).hom (z n) (d n (z (n+1)))).trans
      ((congrArg₂ (· - ·) (h n) ((hstep n _).trans (congrArg (t • ·) (h (n+1))))).trans (he n))
  · intro x hx n
    have iter (k : ℕ) : i n (x n) = t ^ k • i (n+k) (x (n+k)) := by
      induction k with
      | zero => rw [pow_zero, one_smul, add_zero]
      | succ k ih =>
        refine ih.trans ?_
        rw [← hx (n+k), hstep, smul_smul, pow_succ, Nat.add_assoc]
    exact hin n (((iter r).trans (ht _ _ (hker _ _))).trans (map_zero (i n).hom).symm)

section
variable {A : Type*} [Category* A] [Abelian A] {O : A}
local notation "Seq" => (Functor.const ℕᵒᵖ : A ⥤ ℕᵒᵖ ⥤ A)
private theorem ccc357_at (a : ℕ → (O ⟶ O))
    (m : Functor.ofOpSequence (X := fun _ => O) (fun _ => a 1) ⟶ (Seq).obj O)
    (hm : ∀ n, m.app (op n) = a n)
    (E : A ⥤ ModuleCat.{0} R) [E.Additive] [PreservesFiniteLimits E]
    (t : R) (ha : ∀ n, ∀ x : E.obj O, E.map (a n) x = t ^ n • x)
    (r : ℕ) (ht : ∀ k : ℕ, ∀ b : E.obj O, t ^ k • b = 0 → t ^ r • b = 0) :
    Function.Surjective (fun x : ∀ n : ℕ, E.obj ((kernel m).obj (op n)) => fun n =>
      x n - E.map ((kernel m).map (homOfLE (Nat.le_succ n)).op) (x (n+1))) ∧
    ∀ x : ∀ n : ℕ, E.obj ((kernel m).obj (op n)),
      (∀ n, E.map ((kernel m).map (homOfLE (Nat.le_succ n)).op) (x (n+1)) = x n) →
      ∀ n, x n = 0 := by
  let F := fun n : ℕ => (evaluation ℕᵒᵖ A).obj (op n) ⋙ E
  let i := fun n : ℕ => (F n).map (kernel.ι m)
  have hz (n : ℕ) : i n ≫ (F n).map m = 0 :=
    ((F n).map_comp _ _).symm.trans ((congrArg (F n).map (kernel.condition m)).trans
      ((F n).map_zero _ _))
  refine ccc357_points t (E.obj O) r ht (fun n => (F n).obj (kernel m)) i
    (fun n => (F n).map m) ?_ (fun n => E.map ((kernel m).map (homOfLE (Nat.le_succ n)).op))
    ?_ hz (fun n => isLimitForkMapOfIsLimit' (F n) (kernel.condition m) (kernelIsKernel m))
  · intro n x
    exact (congrArg (fun f => E.map f x) (hm n)).trans (ha n x)
  · intro n
    let u : op (n+1) ⟶ op n := (homOfLE (Nat.le_add_right n 1)).op
    let g : (kernel m).obj (op (n+1)) ⟶ O := (kernel.ι m).app (op (n+1))
    let v : (kernel m).obj (op n) ⟶ O := (kernel.ι m).app (op n)
    have step : (Functor.ofOpSequence (X := fun _ => O) (fun _ => a 1)).map u =
        m.app (op 1) :=
      (Functor.ofOpSequence_map_homOfLE_succ (X := fun _ => O) (fun _ => a 1) n).trans
        (hm 1).symm
    have h : (kernel m).map u ≫ v = g ≫ m.app (op 1) :=
      ((kernel.ι m).naturality u).trans (congrArg (fun f : O ⟶ O => g ≫ f) step)
    exact (E.map_comp ((kernel m).map u) v).symm.trans
      ((congrArg E.map h).trans (E.map_comp g (m.app (op 1))))

private theorem ccc357_coker [EnoughInjectives A] (a : O ⟶ O)
    (E : A ⥤ AddCommGrpCat.{0}) [E.Additive] [PreservesFiniteLimits E]
    (ho : E.rightAcyclic O) (hker : E.rightAcyclic (kernel a)) :
    E.rightAcyclic (cokernel a) ∧ Epi (E.map (cokernel.π a)) := by
  obtain ⟨_, _, _, hs, ht⟩ := ccc357_imageSequences a (cokernel.π a) (cokernel.condition a)
    (cokernelIsCokernel a)
  have h := (E.rightAcyclic_and_shortExact_map_of_shortExact _ hs).2.1 hker ho
  have g := (E.rightAcyclic_and_shortExact_map_of_shortExact _ ht).2.1 h.1 ho
  exact ⟨g.1, g.2.epi_g⟩

end
end

-- Complete, Lemma I.3.2.1.1, p. 83. Modulo h, the factor d r acts by r!.
-- Cancel it modulo each power of h before passing to the flat étale chart.
section ChartTorsion
open scoped Pointwise TensorProduct
local notation "S" => Polynomial ℤ

private theorem ccc357_d_at_one {Q : Type} [CommRing Q] (f : S →+* Q)
    (hf : f h = 0) (r : ℕ) : f (d r) = (r.factorial : Q) := by
  have hq : f Polynomial.X = 1 := sub_eq_zero.mp (by
    rwa [h, map_sub, map_one] at hf)
  rw [d_eq_prod, map_prod, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [qInt_eq_sum, map_sum, map_pow, hq, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_one]

private theorem ccc357_d_cancel {B Q : Type} [CommRing B] [CommRing Q] [Algebra ℚ Q]
    (f : S →+* B) (g : B →+* Q) (hg : ∀ x, g x = 0 ↔ f h ∣ x)
    (r : ℕ) (x : B) (hx : f h ∣ f (d r) * x) : f h ∣ x := by
  have hu : IsUnit ((g.comp f) (d r)) := by
    rw [ccc357_d_at_one _ ((hg _).mpr (dvd_refl _))]
    simpa only [map_natCast] using
      (Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r) :
        (r.factorial : ℚ) ≠ 0)).map (algebraMap ℚ Q)
  apply (hg _).mp
  apply hu.mul_left_cancel
  rw [RingHom.comp_apply, ← map_mul, mul_zero]
  exact (hg _).mpr hx

private theorem ccc357_cancel_pow {B : Type} [CommRing B] {t b : B}
    (ht : IsLeftRegular t) (hb : ∀ x, t ∣ b * x → t ∣ x) (k : ℕ) (x : B)
    (hx : t ^ k ∣ b * x) : t ^ k ∣ x := by
  induction k generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    obtain ⟨y, rfl⟩ := hb x ((dvd_pow_self t (Nat.succ_ne_zero k)).trans hx)
    rw [pow_succ', mul_left_comm, ht.dvd_cancel_left] at hx
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y hx)

private theorem ccc357_cancel_G {B : Type} [CommRing B] (t b : B) (F : Ideal B)
    (r k : ℕ) (ht : IsLeftRegular t) (hF : t ^ r ∈ F)
    (hb : ∀ y : B, t ∣ b * y → t ∣ y)
    {x : B} (hx : t ^ k * x ∈ b • F) : t ^ r * x ∈ b • F := by
  obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [smul_eq_mul] at hy
  obtain ⟨z, hz⟩ := ccc357_cancel_pow ht hb k y ⟨x, hy⟩
  have he : x = b * z := by
    apply IsLeftRegular.pow k ht
    change t ^ k * x = t ^ k * (b * z)
    rw [← hy, hz, mul_left_comm b]
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨t ^ r * z, Ideal.mul_mem_right z F hF, ?_⟩
  rw [smul_eq_mul, he, mul_left_comm b]

private theorem ccc357_fractional {e : ℕ} {A : Type} [CommRing A] [Algebra S A]
    (U : ToricPresentation e A) (r k : ℕ) (x : U.toAmbient.Bf U.J)
    (hx : parameter (U.toAmbient.Bf U.J) ^ k * x ∈ U.fractional.G r) :
    parameter (U.toAmbient.Bf U.J) ^ r * x ∈ U.fractional.G r := by
  cases r with
  | zero => exact Submodule.mem_top
  | succ n =>
    let P := MvPolynomial (Fin e) S
    let B := U.toAmbient.Bf U.J
    have hp : ∃ m : ℕ, Nonempty (MvPolynomial (Fin m) S ≃ₐ[S] P) :=
      ⟨e, ⟨AlgEquiv.refl⟩⟩
    let f := (algebraMap P B).comp (algebraMap S P)
    obtain ⟨j, hj, -⟩ := local_integral_fiber_embedding U.toPresentation hp
    obtain ⟨i⟩ := local_integral_fiber U.toPresentation hp
    let g := (j.comp i.toRingHom).comp (reduction B 1)
    have hg (y : B) : g y = 0 ↔ f h ∣ y := by
      dsimp only [g, RingHom.comp_apply]
      rw [map_eq_zero_iff j hj, map_eq_zero_iff i.toRingHom i.injective]
      change Ideal.Quotient.mk (level (f h) 1) y = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one, Ideal.mem_span_singleton]
    exact ccc357_cancel_G (f h) (f (d (n+1))) _ (n+1) k
      (local_h_regular_B U.toPresentation hp) (h_pow_mem_F U.fractional _)
      (ccc357_d_cancel f g hg _) hx

private theorem ccc357_quot {B : Type} [CommRing B] (I : Ideal B) (t : B) (r k : ℕ)
    (hI : ∀ y, t ^ k * y ∈ I → t ^ r * y ∈ I) (x : B ⧸ I)
    (hx : Ideal.Quotient.mk I t ^ k * x = 0) : Ideal.Quotient.mk I t ^ r * x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  exact hI y hx

private theorem ccc357_chart {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
    (i : Index R) (k : ℕ) (x : i.ring) (hx : i.scalarS h ^ k * x = 0) :
    i.scalarS h ^ i.chart.r.val * x = 0 := by
  exact ccc357_quot _ _ _ _ (ccc357_fractional i.presentation i.chart.r.val k) x hx

private theorem ccc357_flat {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Flat) (t : A) (k r : ℕ) (hk : ∀ x : A, t ^ k * x = 0 → t ^ r * x = 0)
    (x : B) (hx : f t ^ k * x = 0) : f t ^ r * x = 0 := by
  let := f.toAlgebra
  let : Module.Flat A B := hf
  have he : ∑ _ : Unit, t ^ k • x = 0 := by
    rw [Fintype.sum_unique, Algebra.smul_def, map_pow]
    exact hx
  obtain ⟨m, a, y, ha, hy⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit => t ^ k) (x := fun _ => x) he
  suffices t ^ r • x = 0 by
    rw [Algebra.smul_def, map_pow] at this
    exact this
  have hxsum : x = ∑ j, a () j • y j := ha ()
  rw [hxsum, Finset.smul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_smul, hk _ (by simpa only [Fintype.sum_unique] using hy j), zero_smul]

private theorem ccc357_chartTorsion {X : Descent.smoothSchemes.FullSubcategory} (W : CrisQ X)
    (k : ℕ) (x : (structureAlgebras X).obj (op W))
    (hx : algebraMap Habiro ((structureAlgebras X).obj (op W)) (ofS h) ^ k * x = 0) :
    algebraMap Habiro ((structureAlgebras X).obj (op W)) (ofS h) ^ W.idx.chart.r.val * x = 0 := by
  have hf : (Spec.preimage W.W.hom).hom.Flat := by
    exact Flat.SpecMap_iff.mp ((Spec.map_preimage W.W.hom).symm ▸
      (Etale.iff_flat_and_formallyUnramified.mp (W.W.prop : Etale W.W.hom)).1)
  rw [structureAlgebras_algebraMap, proj_ofS, Index.scalarLevel_mk] at hx ⊢
  exact ccc357_flat _ hf _ _ _ (ccc357_chart W.idx k) x hx

end ChartTorsion

section
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

private theorem ccc357_limit_zero {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C]
    {R : Type} [CommRing R] {J : GrothendieckTopology C}
    (T : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{0} R))
    (h : ∀ W : Cᵒᵖ, ∀ x : ∀ n : ℕ, (T.obj (op n)).obj.obj W,
      (∀ n, (T.map (homOfLE (Nat.le_succ n)).op).hom.app W (x (n+1)) = x n) →
      ∀ n, x n = 0) : IsZero (limit T) := by
  rw [IsZero.iff_id_eq_zero]
  apply limit.hom_ext
  intro n
  rw [Category.id_comp, zero_comp]
  refine Sheaf.hom_ext (NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun b => ?_)))
  let E := sheafToPresheaf J (ModuleCat.{0} R) ⋙ (evaluation _ _).obj W
  refine h W (fun i => E.map (limit.π T (op i)) b) (fun i => ?_) n.unop
  let f := (homOfLE (Nat.le_succ i)).op
  exact ConcreteCategory.congr_hom (((E.map_comp (limit.π T (op (i+1))) (T.map f)).symm).trans
    (congrArg E.map (limit.w T f))) b

private theorem ccc357_bound {B : Type} [CommRing B] [Algebra Habiro B]
    {M : ModuleCat.{0} Habiro} (e : ModuleCat.of Habiro B ≅ M)
    (r : ℕ) (hB : ∀ k : ℕ, ∀ b : B, algebraMap Habiro B (ofS h) ^ k * b = 0 →
      algebraMap Habiro B (ofS h) ^ r * b = 0)
    (k : ℕ) (b : M) (hb : H ^ k • b = 0) : H ^ r • b = 0 := by
  have hs (j : ℕ) : e.inv (H ^ j • b) = algebraMap Habiro B (ofS h) ^ j * e.inv b := by
    refine (map_smul e.inv.hom (H ^ j) b).trans ?_
    exact (Algebra.smul_def (H ^ j) (e.inv b : B)).trans
      (congrArg (· * (e.inv b : B)) (map_pow (algebraMap Habiro B) (ofS h) j))
  apply (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  exact (hs r).trans ((hB k _ ((hs k).symm.trans ((congrArg e.inv hb).trans
    (map_zero e.inv.hom)))).trans (map_zero e.inv.hom).symm)

private def ccc357_sections (W : (CrisQ X)ᵒᵖ) :=
  (sheafToPresheaf (topology X) (ModuleCat.{0} Habiro) ⋙ (evaluation _ _).obj W) ⋙
    forget₂ (ModuleCat.{0} Habiro) AddCommGrpCat.{0}

private instance ccc357_limSections (W : (CrisQ X)ᵒᵖ) :
    PreservesFiniteLimits (ccc357_sections X W) := by
  dsimp only [ccc357_sections]
  infer_instance

private theorem ccc357_kernelSections (W : (CrisQ X)ᵒᵖ) (n : ℕ) :
    (ccc357_sections X W).rightAcyclic (kernel (hPowMul X n (structureSheaf X))) :=
  ChartSite.kernel_mul_structureSheaf_rightAcyclic (diagram X) W.unop (H ^ n)

private theorem ccc357_quotient
    [EnoughInjectives (ℕᵒᵖ ⥤ Sheaf (topology X) (ModuleCat.{0} Habiro))] :
    lim.rightAcyclic (quotientTower X) := by
  have hc (W) (n : ℕ) := ccc357_coker (hPowMul X n (structureSheaf X))
    (ccc357_sections X W) (ChartSite.structureSheaf_rightAcyclic (diagram X) W.unop)
    (ccc357_kernelSections X W n)
  refine ccc357_acyclic _ ?_ (fun W n => (hc W n.unop).1)
  intro W
  refine ccc357_diff (M := fun n => ((quotientTower X).obj (op n)).obj.obj W)
    (fun n => ((quotientTower X).map (homOfLE (Nat.le_succ n)).op).hom.app W) (fun n => ?_)
  let E := ccc357_sections X W
  have hp : Epi (E.map (quotientProjection X n)) := (hc W n).2
  have hf : E.map (quotientProjection X (n+1)) ≫ E.map (quotientSheafMap X n) =
      E.map (quotientProjection X n) := (E.map_comp _ _).symm.trans
        (congrArg E.map (quotientProjection_quotientSheafMap X n))
  rw [quotientTower_map_succ]
  exact (AddCommGrpCat.epi_iff_surjective (E.map (quotientSheafMap X n))).mp (epi_of_epi_fac hf)

private theorem ccc357_kernel
    [EnoughInjectives (ℕᵒᵖ ⥤ Sheaf (topology X) (ModuleCat.{0} Habiro))]
    (m : Functor.ofOpSequence (X := fun _ => structureSheaf X)
      (fun _ => hPowMul X 1 (structureSheaf X)) ⟶ (Functor.const ℕᵒᵖ).obj (structureSheaf X))
    (hm : ∀ n, m.app (op n) = hPowMul X n (structureSheaf X)) :
    lim.rightAcyclic (kernel m) ∧ IsZero (limit (kernel m)) := by
  let E := fun W : (CrisQ X)ᵒᵖ =>
    sheafToPresheaf (topology X) (ModuleCat.{0} Habiro) ⋙ (evaluation _ _).obj W
  have hx (W : (CrisQ X)ᵒᵖ) :=
    ccc357_at (fun n => hPowMul X n (structureSheaf X)) m hm (E W) H (fun _ _ => rfl)
      W.unop.idx.chart.r.val (ccc357_bound (B := (structureAlgebras X).obj W)
        ((structureSheafIso X).app W) _ (ccc357_chartTorsion W.unop))
  refine ⟨ccc357_acyclic _ (fun W => (hx W).1) ?_, ccc357_limit_zero _ (fun W => (hx W).2)⟩
  intro W n
  let P := (evaluation ℕᵒᵖ (Sheaf (topology X) (ModuleCat.{0} Habiro))).obj n
  refine (ccc357_sections X W).rightAcyclic.prop_of_iso (PreservesKernel.iso P m).symm ?_
  have he : P.map m = hPowMul X n.unop (structureSheaf X) := hm n.unop
  exact Eq.mpr (congrArg (fun f : structureSheaf X ⟶ structureSheaf X =>
    (ccc357_sections X W).rightAcyclic (kernel f)) he) (ccc357_kernelSections X W n.unop)

end

end TowerComparison

/-- Paper: Complete Lemma I.3.2.1.1 (`1:lem:s2-nil`), p. 83, and Equation (I.3.2.1.1).
The derived inverse limit `R lim_s (O_{q,X} /ᴸ h^s)` of the derived quotients in the diagram
category `ℕᵒᵖ ⥤ ShX` is represented by the ordinary limit `completedSheaf X` concentrated in
degree zero, with unit `completionSheafMap X`. -/
theorem completedSheaf_derived :
    let ShX := Sheaf (topology X) (ModuleCat.{0} Habiro)
    let O := structureSheaf X
    let Δ₀ : ShX ⥤ ℕᵒᵖ ⥤ ShX := Functor.const _
    let T := Functor.ofOpSequence (X := fun _ => O) (fun _ => hPowMul X 1 O)
    let m : T ⟶ Δ₀.obj O := NatTrans.ofOpSequence (fun s => hPowMul X s O)
      (fun s => by
        rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.const_obj_map]
        exact (hPowMul_succ X s).symm.trans (Category.comp_id _).symm)
    let I := DerivedCategory.singleFunctor ShX 0
    let J := DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ ShX) 0
    let Δd := Δ₀.mapDerivedCategory
    ∃ (K : DerivedCategory (ℕᵒᵖ ⥤ ShX)) (v : J.obj (Δ₀.obj O) ⟶ K)
      (w : K ⟶ (J.obj T)⟦(1 : ℤ)⟧) (π : Δd.obj (I.obj (completedSheaf X)) ⟶ K),
      Triangle.mk (J.map m) v w ∈ distTriang _ ∧
      Δd.map (I.map (completionSheafMap X)) ≫ π =
        (Δ₀.mapDerivedCategorySingleFunctor 0).hom.app O ≫ v ∧
      ∀ Z : DerivedCategory ShX, Function.Bijective
        (fun f : Z ⟶ I.obj (completedSheaf X) => Δd.map f ≫ π) := by
  intro ShX O Δ₀ T m I J Δd
  have : EnoughInjectives (ℕᵒᵖ ⥤ ShX) := Masullo.ADIV.CoefficientReduction.enoughDiagrams
  let q := (completionCone X).π
  have hz : m ≫ q = 0 := NatTrans.ext (funext fun n => hPowMul_quotientProjection X n.unop)
  let hc : IsColimit (CokernelCofork.ofπ q hz) :=
    evaluationJointlyReflectsColimits _ (fun n =>
      (isColimitMapCoconeCoforkEquiv' ((evaluation ℕᵒᵖ ShX).obj n) hz).symm
        (cokernelIsCokernel (hPowMul X n.unop O)))
  have hK := ccc357_kernel X m (fun _ => rfl)
  exact ccc357_derived m q hz hc (completionSheafMap X)
    (fun n => completionSheafMap_completedProjection X n.unop) hK.1 hK.2
    (ccc357_quotient X)

end DerivedCompletion

/-! ### Cohomology of the completed structure sheaf -/

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The cohomology `RΓ(Cris_q(X), Ô_{q,X})` of the
completed structure sheaf, in the derived category of `ℋ`-modules: the derived functor of global
sections on sheaves of `ℋ`-modules on `CrisQ X`, applied to `Ô_{q,X}` in degree zero. -/
@[expose] def completedSiteCohomology : DerivedCategory.Plus (ModuleCat Habiro) :=
  (ChartSite.derivedGlobalSections Habiro (topology X)).obj
    (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero (completedSheaf X)))

/-- The cohomology of the completed structure sheaf is that of the sheaf `completedSheaf X` in
degree zero. -/
theorem completedSiteCohomology_def : completedSiteCohomology X =
    (ChartSite.derivedGlobalSections Habiro (topology X)).obj
      (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero (completedSheaf X))) := by rfl

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The map `RΓ(Cris_q(X), O_{q,X}) → RΓ(Cris_q(X),
Ô_{q,X})` induced by `O_{q,X} → Ô_{q,X}`. -/
@[expose] def completionMap : cohomology X ⟶ completedSiteCohomology X :=
  (ChartSite.derivedGlobalSections Habiro (topology X)).map
    (DerivedCategory.Plus.Q.map (ObjectProperty.homMk
      ((CochainComplex.singleFunctor (Sheaf (topology X) (ModuleCat.{0} Habiro)) 0).map
        (completionSheafMap X))))

section CompletionTests
open Pretriangulated

private theorem ccc324_shift_cancel {C : Type*} [Category* C] [Abelian C]
    {N A B : DerivedCategory C} (p : A ⟶ B)
    (h : ∀ f : N⟦(-1 : ℤ)⟧ ⟶ A, f ≫ p = 0 → f = 0)
    (g : N ⟶ A⟦(1 : ℤ)⟧) (hg : g ≫ p⟦(1 : ℤ)⟧' = 0) : g = 0 := by
  let adj := (shiftEquiv' (DerivedCategory C) (-1) 1 (by decide)).toAdjunction
  obtain ⟨f, hf⟩ := (adj.homEquiv N A).surjective g
  have hp : f ≫ p = 0 := by
    apply (adj.homEquiv N B).injective
    rw [adj.homEquiv_naturality_right, hf, Adjunction.homEquiv_apply, Functor.map_zero, comp_zero]
    exact hg
  rw [← hf, h f hp, Adjunction.homEquiv_apply, Functor.map_zero, comp_zero]


/- On towers, twisting each transition by a and taking the successor tower give two
exact functors. Their natural maps to the identity test the completion on objects where
a is invertible and on objects killed by a², respectively. -/
section Towers
variable {R : Type} [CommRing R] {C : Type*} [Category* C] [Abelian C] [Linear R C]
local notation "Tw" => (ℕᵒᵖ ⥤ C)
local notation "Δ" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)
local notation "L" => Functor.mapDerivedCategory (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)
local notation "J" => DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "st(" n ")" => Quiver.Hom.op (homOfLE (Nat.le_add_right n 1))

private def ccc324_reindex (a : R) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ k (n+1)) : Tw ⥤ Tw where
  obj X := Functor.ofOpSequence (X := fun n => X.obj (op (k n)))
    (fun n => a • X.map (homOfLE (hk n)).op)
  map {X Y} f := NatTrans.ofOpSequence (fun n => f.app (op (k n))) (fun n => by
    erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ,
      Linear.smul_comp, Linear.comp_smul, f.naturality]
    rfl)
  map_id _ := NatTrans.ext (funext fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => rfl)

private instance ccc324_add (a : R) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ k (n+1)) :
    (ccc324_reindex (C := C) a k hk).Additive where
  map_add := by intros; exact NatTrans.ext (funext fun _ => rfl)

private instance ccc324_lim (a : R) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ k (n+1)) :
    PreservesFiniteLimits (ccc324_reindex (C := C) a k hk) where
  preservesFiniteLimits S _ _ := preservesLimitsOfShape_of_evaluation _ _ fun i =>
    inferInstanceAs (PreservesLimitsOfShape S ((evaluation ℕᵒᵖ C).obj (op (k i.unop))))

private instance ccc324_colim (a : R) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ k (n+1)) :
    PreservesFiniteColimits (ccc324_reindex (C := C) a k hk) where
  preservesFiniteColimits S _ _ := preservesColimitsOfShape_of_evaluation _ _ fun i =>
    inferInstanceAs (PreservesColimitsOfShape S ((evaluation ℕᵒᵖ C).obj (op (k i.unop))))

private def ccc324_twist (a : R) : ccc324_reindex (C := C) a id (fun n => Nat.le_succ n) ⟶ 𝟭 Tw where
  app X := NatTrans.ofOpSequence (fun n => a ^ n • 𝟙 (X.obj (op n))) (fun n => by
    dsimp only [ccc324_reindex, Functor.id_obj]
    erw [Functor.ofOpSequence_map_homOfLE_succ, Linear.comp_smul, Category.comp_id,
      Linear.smul_comp, Category.id_comp, smul_smul, pow_succ])
  naturality X Y f := NatTrans.ext (funext fun i => by
    exact (Linear.comp_smul _ _ _ _ (a ^ i.unop) _).trans
      ((congrArg (a ^ i.unop • ·) (Category.comp_id (f.app i))).trans
        ((congrArg (a ^ i.unop • ·) (Category.id_comp (f.app i)).symm).trans
          (Linear.smul_comp _ _ _ _ _ _).symm)))

private def ccc324_step (R : Type) [CommRing R] [Linear R C] :
    ccc324_reindex (C := C) (1 : R) Nat.succ (fun n => Nat.le_succ (n+1)) ⟶ 𝟭 Tw where
  app X := NatTrans.ofOpSequence (fun n => X.map st(n)) (fun n => by
    dsimp only [ccc324_reindex, Functor.id_obj]
    erw [Functor.ofOpSequence_map_homOfLE_succ, one_smul]
    rfl)
  naturality X Y f := NatTrans.ext (funext fun i => (f.naturality st(i.unop)).symm)

private def ccc324_derive {F : Tw ⥤ Tw} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (t : F ⟶ 𝟭 Tw) : F.mapDerivedCategory ⟶ 𝟭 _ :=
  t.mapDerivedCategory ≫ (Functor.mapDerivedCategoryIdIso Tw).hom

private theorem ccc324_single {F : Tw ⥤ Tw} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (t : F ⟶ 𝟭 Tw) (M : Tw) :
    (ccc324_derive t).app ((J).obj M) =
      (F.mapDerivedCategorySingleFunctor 0).hom.app M ≫ (J).map (t.app M) := by
  rw [ccc324_derive, NatTrans.comp_app, NatTrans.mapDerivedCategory_app_singleFunctor_obj,
    Functor.mapDerivedCategoryIdIso_hom_app_singleFunctor_obj, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app]
  exact congrArg ((F.mapDerivedCategorySingleFunctor 0).hom.app M ≫ ·) (Category.comp_id _)

private theorem ccc324_iso {F : Tw ⥤ Tw} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (t : F ⟶ 𝟭 Tw) (Z : DerivedCategory C)
    (h : ∀ K : CochainComplex C ℤ, (DerivedCategory.Q.obj K ≅ Z) → IsIso (DerivedCategory.Q.map
      ((t.mapHomologicalComplex (.up ℤ)).app (((Δ).mapHomologicalComplex (.up ℤ)).obj K)))) :
    IsIso ((ccc324_derive t).app ((L).obj Z)) := by
  let K := DerivedCategory.Q.objPreimage Z
  let e := ((L).mapIso (DerivedCategory.Q.objObjPreimageIso Z)).symm ≪≫
    (Δ).mapDerivedCategoryFactors.app K
  have hi := h K (DerivedCategory.Q.objObjPreimageIso Z)
  rw [← isIso_comp_right_iff _ ((𝟭 _).map e.hom), ← (ccc324_derive t).naturality e.hom,
    isIso_comp_left_iff]
  dsimp only [Functor.comp_obj]
  rw [ccc324_derive, NatTrans.comp_app, NatTrans.mapDerivedCategory_app_Q_obj]
  infer_instance

private theorem ccc324_twist_iso (a : R) (Z : DerivedCategory C) (h : IsIso (a • 𝟙 Z)) :
    IsIso ((ccc324_derive (ccc324_twist a)).app ((L).obj Z)) := by
  apply ccc324_iso
  intro K e
  · have hi : IsIso (a • 𝟙 (DerivedCategory.Q.obj K)) := by
      rw [← isIso_comp_right_iff _ e.hom, Linear.smul_comp, Category.id_comp,
        ← Category.comp_id e.hom, ← Linear.comp_smul]
      infer_instance
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_iff_evaluation]
    intro i
    suffices QuasiIso (a ^ i.unop • 𝟙 K) from this
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, CategoryTheory.Functor.map_id]
    induction i.unop with
    | zero => rw [pow_zero, one_smul]; infer_instance
    | succ n ih =>
      have heq : a ^ (n+1) • 𝟙 (DerivedCategory.Q.obj K) =
          (a ^ n • 𝟙 (DerivedCategory.Q.obj K)) ≫ (a • 𝟙 _) := by
        rw [Linear.smul_comp, Category.id_comp, smul_smul, pow_succ]
      rw [heq]
      infer_instance

private theorem ccc324_step_iso (R : Type) [CommRing R] [Linear R C] (Z : DerivedCategory C) :
    IsIso ((ccc324_derive (ccc324_step R)).app ((L).obj Z)) := by
  apply ccc324_iso
  intro K e
  let u := ((ccc324_step R).mapHomologicalComplex (.up ℤ)).app
    (((Δ).mapHomologicalComplex (.up ℤ)).obj K)
  suffices IsIso u from DerivedCategory.Q.map_isIso u
  suffices ∀ n, IsIso (u.f n) from HomologicalComplex.Hom.isIso_of_components u
  intro i
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  exact fun j => inferInstanceAs (IsIso (𝟙 (K.X i)))

/-- If t is invertible at Z, the two factorizations of t give an inverse on Hom from Z. -/
private theorem ccc324_transfer {F : Tw ⥤ Tw} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (t : F ⟶ 𝟭 Tw)
    {T M : Tw} (m : T ⟶ M) (l : F.obj M ⟶ T)
    (hl : l ≫ m = t.app M) (hr : F.map m ≫ l = t.app T)
    {Z : DerivedCategory Tw} (hi : IsIso ((ccc324_derive t).app Z)) :
    Function.Bijective (fun f : Z ⟶ (J).obj T => f ≫ (J).map m) := by
  let U := F.mapDerivedCategory
  let s := ccc324_derive t
  let d := (F.mapDerivedCategorySingleFunctor 0).hom.app M ≫ (J).map l
  have hd : d ≫ (J).map m = s.app ((J).obj M) := by
    dsimp only [d,s]
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hl, ccc324_single]
  have he : U.map ((J).map m) ≫ d = s.app ((J).obj T) := by
    have hn : U.map ((J).map m) ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app M =
        (F.mapDerivedCategorySingleFunctor 0).hom.app T ≫ (J).map (F.map m) :=
      (F.mapDerivedCategorySingleFunctor 0).hom.naturality m
    dsimp only [d,s]
    rw [← Category.assoc, hn, Category.assoc, ← CategoryTheory.Functor.map_comp, hr, ccc324_single]
  constructor
  · intro x y h
    have hx (f : Z ⟶ (J).obj T) : s.app Z ≫ f = U.map (f ≫ (J).map m) ≫ d :=
      (s.naturality f).symm.trans (by rw [U.map_comp, Category.assoc, he])
    exact (cancel_epi (s.app Z)).mp ((hx x).trans
      ((congrArg (fun b => U.map b ≫ d) h).trans (hx y).symm))
  · intro y
    refine ⟨inv (s.app Z) ≫ U.map y ≫ d, ?_⟩
    have hn : U.map y ≫ s.app ((J).obj M) = s.app Z ≫ y := s.naturality y
    exact (Category.assoc _ _ _).trans (by
      rw [Category.assoc, hd, hn, IsIso.inv_hom_id_assoc])

private theorem ccc324_twist_bij (a : R) (O : C) (Z : DerivedCategory C) (hi : IsIso (a • 𝟙 Z)) :
    let T := Functor.ofOpSequence (X := fun _ => O) (fun _ => a • 𝟙 O)
    ∀ m : T ⟶ (Δ).obj O, (∀ n : ℕ, m.app (op n) = a ^ n • 𝟙 O) →
      Function.Bijective (fun f : (L).obj Z ⟶ (J).obj T => f ≫ (J).map m) := by
  intro T m hm
  let F := ccc324_reindex (C := C) a id (fun n => Nat.le_succ n)
  let l : F.obj ((Δ).obj O) ⟶ T := NatTrans.ofOpSequence (fun _ => 𝟙 O) (fun n => by
    dsimp only [F, ccc324_reindex, T]
    erw [Functor.ofOpSequence_map_homOfLE_succ]
    exact (Category.comp_id (a • 𝟙 O)).trans (Category.id_comp _).symm)
  exact ccc324_transfer (ccc324_twist a) m l
    (NatTrans.ext (funext fun i => (Category.id_comp (m.app i)).trans (hm i.unop)))
    (NatTrans.ext (funext fun i => (Category.comp_id (m.app i)).trans (hm i.unop)))
    (ccc324_twist_iso a Z hi)

/-- Successor reindexing is invertible on constant diagrams. On the multiplication
tower the same transition is divisible by a, hence so is every map from a constant
diagram. Iterating twice suffices for a source killed by a². -/
private theorem ccc324_step_zero (a : R) (O : C) (Z : DerivedCategory C)
    (hz : a ^ 2 • 𝟙 Z = 0) :
    let T := Functor.ofOpSequence (X := fun _ => O) (fun _ => a • 𝟙 O)
    ∀ f : (L).obj Z ⟶ (J).obj T, f = 0 := by
  intro T
  let F := ccc324_reindex (C := C) (1 : R) Nat.succ (fun n => Nat.le_succ (n+1))
  let t := ccc324_step (C := C) R
  let l : F.obj T ⟶ T := NatTrans.ofOpSequence (fun _ => 𝟙 O) (fun n => by
    dsimp only [F, ccc324_reindex, T]
    erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ,
      one_smul]
    exact (Category.comp_id (a • 𝟙 O)).trans (Category.id_comp _).symm)
  have ht : t.app T = a • l :=
    NatTrans.ext (funext fun i => Functor.ofOpSequence_map_homOfLE_succ _ i.unop)
  let d := (F.mapDerivedCategorySingleFunctor 0).hom.app T ≫ (J).map l
  have hd : (ccc324_derive t).app ((J).obj T) = a • d := by
    rw [ccc324_single, ht, Functor.map_smul, Linear.comp_smul]
  let s := (ccc324_derive t).app ((L).obj Z)
  have hs : IsIso s := ccc324_step_iso R Z
  have div (f : (L).obj Z ⟶ (J).obj T) :
      ∃ g : (L).obj Z ⟶ (J).obj T, f = a • g := by
    refine ⟨inv s ≫ F.mapDerivedCategory.map f ≫ d, ?_⟩
    have hn : F.mapDerivedCategory.map f ≫ (ccc324_derive t).app ((J).obj T) =
        s ≫ f := (ccc324_derive t).naturality f
    rw [← Linear.comp_smul, ← Linear.comp_smul, ← hd, hn, IsIso.inv_hom_id_assoc]
  intro f
  obtain ⟨g, rfl⟩ := div f
  obtain ⟨b, rfl⟩ := div g
  have : (Δ).Linear R := ⟨fun _ _ => rfl⟩
  have h := congrArg (L).map hz
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
  rw [smul_smul, ← pow_two, ← Category.id_comp b, ← Linear.smul_comp, h, zero_comp]

private def ccc324_adj : (evaluation ℕᵒᵖ C).obj (op 0) ⊣ (Δ) where
  unit :=
    { app := fun X =>
        { app := fun i => X.map (homOfLE (Nat.zero_le i.unop)).op
          naturality := fun i j f => by
            exact (X.map_comp f (homOfLE (Nat.zero_le j.unop)).op).symm.trans
              ((congrArg X.map (Subsingleton.elim _ (homOfLE (Nat.zero_le i.unop)).op)).trans
                (Category.comp_id _).symm) }
      naturality := fun X Y f => NatTrans.ext (funext fun i =>
        (f.naturality (homOfLE (Nat.zero_le i.unop)).op).symm) }
  counit := (Functor.constCompEvaluationObj C (op 0)).inv
  left_triangle_components X := (Category.comp_id _).trans (X.map_id (op 0))
  right_triangle_components Y := NatTrans.ext (funext fun _ => Category.id_comp _)

private theorem ccc324_const_bij [EnoughInjectives C] (Z : DerivedCategory C) (O : C) :
    Function.Bijective ((L).map : (Z ⟶ (DerivedCategory.singleFunctor C 0).obj O) → _) := by
  have : (Δ).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms ccc324_adj
  exact (Δ).mapDerivedCategory_map_bijective_of_isGE Z _ 0

private theorem ccc324_shift_inj {X Y : DerivedCategory Tw} (p : X ⟶ Y)
    (Z : DerivedCategory C)
    (h : ∀ f : (L).obj (Z⟦(-1 : ℤ)⟧) ⟶ X, f ≫ p = 0 → f = 0)
    (x : (L).obj Z ⟶ X⟦(1 : ℤ)⟧) (hx : x ≫ p⟦(1 : ℤ)⟧' = 0) :
    x = 0 := by
  refine ccc324_shift_cancel p ?_ x hx
  intro f hf
  let e := ((L).commShiftIso (-1 : ℤ)).app Z
  exact (cancel_epi e.hom).mp ((h (e.hom ≫ f)
    ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) hf).trans comp_zero))).trans
      comp_zero.symm)

private theorem ccc324_orth {X Y K : DerivedCategory Tw} {p : X ⟶ Y} {v : Y ⟶ K}
    {w : K ⟶ X⟦(1 : ℤ)⟧} (hd : Triangle.mk p v w ∈ distTriang _)
    (Z : DerivedCategory C)
    (h : Function.Surjective (fun f : (L).obj Z ⟶ X => f ≫ p))
    (h' : Function.Injective (fun f : (L).obj (Z⟦(-1 : ℤ)⟧) ⟶ X => f ≫ p))
    (g : (L).obj Z ⟶ K) : g = 0 := by
  have hw : g ≫ w = 0 := by
    apply ccc324_shift_inj p Z (fun f hf => h' (a₁ := f) (a₂ := 0) (hf.trans zero_comp.symm))
    exact (Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) (comp_distTriang_mor_zero₃₁ _ hd)).trans comp_zero)
  obtain ⟨b,hb⟩ := Triangle.coyoneda_exact₃ _ hd g hw
  obtain ⟨f,hf⟩ := h b
  have e : f ≫ p = b := hf
  have hp : p ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hd
  rw [hb, Triangle.mk_mor₂, ← e, Category.assoc, hp, comp_zero]

private theorem ccc324_test_bij {X Y K : DerivedCategory Tw} {p : X ⟶ Y} {v : Y ⟶ K}
    {w : K ⟶ X⟦(1 : ℤ)⟧} (hd : Triangle.mk p v w ∈ distTriang _)
    (Z : DerivedCategory C) (h : ∀ f : (L).obj Z ⟶ X, f = 0)
    (h' : ∀ f : (L).obj (Z⟦(-1 : ℤ)⟧) ⟶ X, f = 0) :
    Function.Bijective (fun f : (L).obj Z ⟶ Y => f ≫ v) := by
  constructor
  · intro x y he
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ hd (x - y)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.mpr he))
    exact sub_eq_zero.mp (hf.trans (by rw [h f, zero_comp]))
  · intro z
    have hw := ccc324_shift_inj p Z (fun f _ => h' f) (z ≫ w)
      ((Category.assoc _ _ _).trans
        ((congrArg (z ≫ ·) (comp_distTriang_mor_zero₃₁ _ hd)).trans comp_zero))
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ hd z hw
    exact ⟨f, hf.symm⟩

private theorem ccc324_square_shift (a : R) {Z : DerivedCategory C} (h : a ^ 2 • 𝟙 Z = 0) :
    a ^ 2 • 𝟙 (Z⟦(-1 : ℤ)⟧) = 0 := by
  simpa only [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] using
    congrArg (shiftFunctor (DerivedCategory C) (-1 : ℤ)).map h

private theorem ccc324_square_compare
    {A B : DerivedCategory C} {Y K : DerivedCategory Tw} (i : A ⟶ B)
    (e : (L).obj A ≅ Y) (v : Y ⟶ K) (π : (L).obj B ⟶ K)
    (hi : (L).map i ≫ π = e.hom ≫ v)
    (Z : DerivedCategory C)
    (hπ : Function.Bijective (fun f : Z ⟶ B => (L).map f ≫ π))
    (hv : Function.Bijective (fun f : (L).obj Z ⟶ Y => f ≫ v))
    (ha : Function.Bijective ((L).map : (Z ⟶ A) → _)) :
    Function.Bijective (fun f : Z ⟶ A => f ≫ i) := by
  have hb : Function.Bijective (fun f : (L).obj Z ⟶ (L).obj A => f ≫ e.hom) :=
    ⟨fun _ _ he => (cancel_mono _).mp he, fun g =>
      ⟨g ≫ e.inv, (Category.assoc _ _ _).trans
        ((congrArg (g ≫ ·) e.inv_hom_id).trans (Category.comp_id _))⟩⟩
  have he (f : Z ⟶ A) : (L).map (f ≫ i) ≫ π = ((L).map f ≫ e.hom) ≫ v := by
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hi, Category.assoc]
  constructor
  · intro x y h
    exact ha.injective (hb.injective (hv.injective
      ((he x).symm.trans ((congrArg (fun b => (L).map b ≫ π) h).trans (he y)))))
  · intro y
    obtain ⟨x,hx⟩ := (hv.surjective.comp (hb.surjective.comp ha.surjective)) ((L).map y ≫ π)
    exact ⟨x, hπ.injective ((he x).trans hx)⟩

/-- Apply the two tests to the distinguished triangle in the category of diagrams.
The unit equation identifies the specific map inducing the second bijection. -/
private theorem ccc324_sheaf [EnoughInjectives C] (a : R) (O M : C) (i : O ⟶ M)
    (b : O ⟶ O) (hb : b = a • 𝟙 O) :
    let T := Functor.ofOpSequence (X := fun _ => O) (fun _ => b)
    let I := DerivedCategory.singleFunctor C 0
    ∀ (m : T ⟶ (Δ).obj O), (∀ n : ℕ, m.app (op n) = a ^ n • 𝟙 O) →
    ∀ (K : DerivedCategory Tw) (v : (J).obj ((Δ).obj O) ⟶ K)
      (w : K ⟶ ((J).obj T)⟦(1 : ℤ)⟧) (π : (L).obj (I.obj M) ⟶ K),
      Triangle.mk ((J).map m) v w ∈ distTriang _ →
      (L).map (I.map i) ≫ π = ((Δ).mapDerivedCategorySingleFunctor 0).hom.app O ≫ v →
      (∀ Z : DerivedCategory C, Function.Bijective (fun f : Z ⟶ I.obj M => (L).map f ≫ π)) →
      (∀ Z : DerivedCategory C, IsIso (a • 𝟙 Z) → ∀ g : Z ⟶ I.obj M, g = 0) ∧
      (∀ Z : DerivedCategory C, a ^ 2 • 𝟙 Z = 0 →
        Function.Bijective (fun g : Z ⟶ I.obj O => g ≫ I.map i)) := by
  subst b
  intro T I m hm K v w π hd hi hπ
  constructor
  · intro Z hZ g
    have hs : IsIso (a • 𝟙 (Z⟦(-1 : ℤ)⟧)) := by
      simpa only [Functor.map_smul, CategoryTheory.Functor.map_id] using
        (inferInstance : IsIso ((shiftFunctor (DerivedCategory C) (-1 : ℤ)).map (a • 𝟙 Z)))
    apply (hπ Z).injective
    exact (ccc324_orth hd Z (ccc324_twist_bij a O Z hZ m hm).surjective
      (ccc324_twist_bij a O _ hs m hm).injective ((L).map g ≫ π)).trans
        ((congrArg (· ≫ π) ((L).map_zero Z (I.obj M))).trans zero_comp).symm
  · intro Z hZ
    exact ccc324_square_compare (I.map i) (((Δ).mapDerivedCategorySingleFunctor 0).app O)
      v π hi Z (hπ Z) (ccc324_test_bij hd Z (ccc324_step_zero a O Z hZ)
        (ccc324_step_zero a O _ (ccc324_square_shift a hZ))) (ccc324_const_bij Z O)
end Towers

section Sections

private theorem ccc324_sq (h : Habiro) {X Z : D} {g : X ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hd : Triangle.mk (h • 𝟙 X) g w ∈ distTriang D) :
    h ^ 2 • 𝟙 Z = 0 := by
  have hg : (h • 𝟙 X) ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hd
  have hw : w ≫ (shiftFunctor D (1 : ℤ)).map (h • 𝟙 X) = 0 :=
    comp_distTriang_mor_zero₃₁ _ hd
  rw [Linear.smul_comp, Category.id_comp] at hg
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id] at hw
  have he : g ≫ (h • 𝟙 Z) = 0 := by rw [Linear.comp_smul, Category.comp_id, hg]
  obtain ⟨a, ha⟩ := Triangle.yoneda_exact₃ _ hd (h • 𝟙 Z) he
  have ha' : h • 𝟙 Z = w ≫ a := ha
  rw [pow_two, mul_smul, ha', ← Linear.smul_comp, hw, zero_comp]

/-- Testing maps out of objects killed by h² detects equivalences modulo h,
since the cone of multiplication by h is itself killed by h². -/
private theorem ccc324_criterion {A B : D} (i : A ⟶ B)
    (h : ∀ Z : D, H ^ 2 • 𝟙 Z = 0 → Function.Bijective (fun f : Z ⟶ A => f ≫ i)) :
    IsIso ((derivedReduction H).map i) := by
  obtain ⟨W,v,w,hd⟩ := distinguished_cocone_triangle i
  have hz (Z : D) (hZ : H ^ 2 • 𝟙 Z = 0) (g : Z ⟶ W) : g = 0 := by
    have hw : g ≫ w = 0 := by
      refine ccc324_shift_cancel i (fun x hx => ?_) _ ?_
      · exact (h _ (ccc324_square_shift H hZ)).injective (a₁ := x) (a₂ := 0)
          (hx.trans zero_comp.symm)
      · have he : w ≫ i⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hd
        rw [Category.assoc, he, comp_zero]
    obtain ⟨y,hy⟩ := Triangle.coyoneda_exact₃ _ hd g hw
    obtain ⟨x,hx⟩ := (h Z hZ).surjective y
    have he : i ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hd
    have hxy : x ≫ i = y := hx
    rw [hy, Triangle.mk_mor₂, ← hxy, Category.assoc, he, comp_zero]
  apply (isIso_derivedReduction_map_iff hd
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mpr
  obtain ⟨Z,p,d,ht⟩ := distinguished_cocone_triangle₁ (H • 𝟙 W)
  have hs := ccc324_sq H (rot_of_distTriang _ ht)
  have hp : p = 0 := hz Z (by
    apply (shiftFunctor D (1 : ℤ)).map_injective
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero]
    exact hs) p
  apply (Triangle.isZero₁_iff_isIso₂ _ ht).mp
  obtain ⟨x,hx⟩ := Triangle.coyoneda_exact₁ _ ht (𝟙 (Z⟦(1 : ℤ)⟧))
    (by rw [Triangle.mk_mor₁, hp, Functor.map_zero, comp_zero])
  rw [IsZero.iff_id_eq_zero]
  apply (shiftFunctor D (1 : ℤ)).map_injective
  rw [Triangle.mk_obj₁, CategoryTheory.Functor.map_id, Functor.map_zero, hx, hz _ hs x, zero_comp]

section MilnorCompletion
open CategoryTheory.Pretriangulated CochainComplex.DerivedTensor
local notation "P(" M ")" => (∏ᶜ fun _ : ℕ => M)
local notation "pr(" M "," i ")" => Pi.π (fun _ : ℕ => M) i

private theorem ccc324_reduced_diff (G : D ⥤ D) [G.Additive] (M : D)
    (hz : G.map (H • 𝟙 P(M)) = 0) : IsIso (G.map (oneSubSmulShift M H)) := by
  let s : P(M) ⟶ P(M) := Pi.lift fun n => pr(M, n + 1)
  have he : oneSubSmulShift M H = 𝟙 P(M) - (H • 𝟙 P(M)) ≫ s := by
    apply Pi.hom_ext
    intro n
    rw [oneSubSmulShift_π, Preadditive.sub_comp, Category.id_comp,
      Linear.smul_comp, Category.id_comp, Linear.smul_comp, Pi.lift_comp_π]
  rw [he, G.map_sub, G.map_id, G.map_comp, hz, zero_comp, sub_zero]
  infer_instance

private theorem ccc324_invertible {M W : D} {p : W ⟶ P(M)} {δ : P(M) ⟶ W⟦(1 : ℤ)⟧}
    (hd : Triangle.mk p (oneSubSmulShift M H) δ ∈ distTriang D) :
    IsIso (H • 𝟙 (W⟦(1 : ℤ)⟧)) := by
  let T := canonicalDerivedTensorProduct Habiro
  let N := (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {H}))
  let G := T.tensor.flip.obj N
  let := T.commShift_left N
  have := T.exact_left N
  exact (isIso_derivedReduction_map_iff (rot_of_distTriang _ hd)
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mp
      (ccc324_reduced_diff G M (derivedReduction_map_scalar H _))

/-- The fibre of the product difference is h-invertible. Orthogonality to
h-invertible objects therefore forces this fibre to vanish. -/
private theorem ccc324_of_orthogonal (Y : D)
    (h : ∀ Z : D, IsIso (H • 𝟙 Z) → ∀ g : Z ⟶ Y, g = 0) :
    IsDerivedCompleteAt Y H := by
  obtain ⟨L, q, d, hL⟩ := distinguished_cocone_triangle₁ (oneSubSmulShift Y H)
  have hL' := ccc324_invertible hL
  have hL₀ : IsIso (H • 𝟙 L) := by
    have : IsIso ((shiftFunctor D (1 : ℤ)).map (H • 𝟙 L)) := by
      rwa [Functor.map_smul, CategoryTheory.Functor.map_id]
    exact isIso_of_reflects_iso _ (shiftFunctor D (1 : ℤ))
  have hq : q = 0 := Pi.hom_ext _ _ fun n =>
    (h _ hL₀ (q ≫ pr(Y, n))).trans zero_comp.symm
  apply (Triangle.isZero₁_iff_isIso₂ _ hL).mp
  obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₁ _ hL (𝟙 (L⟦(1 : ℤ)⟧))
    (by rw [Triangle.mk_mor₁, hq, Functor.map_zero, comp_zero])
  have hx0 : x = 0 := Pi.hom_ext _ _ fun n =>
    (h _ hL' (x ≫ pr(Y, n))).trans zero_comp.symm
  rw [IsZero.iff_id_eq_zero]
  apply (shiftFunctor D (1 : ℤ)).map_injective
  rw [Triangle.mk_obj₁, CategoryTheory.Functor.map_id, Functor.map_zero, hx, hx0, zero_comp]

end MilnorCompletion

/-- Transport the tests through the derived adjunction, allowing unbounded sources. -/
private theorem ccc324_global {C : Type*} [Category* C] [Abelian C] [Linear Habiro C]
    [EnoughInjectives C] {F : ModuleCat.{0} Habiro ⥤ C} {G : C ⥤ ModuleCat.{0} Habiro}
    [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Linear Habiro] (adj : F ⊣ G) {A B : DerivedCategory.Plus C} (i : A ⟶ B)
    (h : (∀ Z : DerivedCategory C, IsIso (H • 𝟙 Z) → ∀ g : Z ⟶ B.obj, g = 0) ∧
      (∀ Z : DerivedCategory C, H ^ 2 • 𝟙 Z = 0 →
        Function.Bijective (fun g : Z ⟶ A.obj => g ≫ i.hom))) :
    IsDerivedCompleteAt (G.rightDerivedFunctorPlus.obj B).obj H ∧
      IsIso ((derivedReduction H).map (G.rightDerivedFunctorPlus.map i).hom) := by
  constructor
  · apply ccc324_of_orthogonal
    intro Z hZ g
    have hi : IsIso (H • 𝟙 (F.mapDerivedCategory.obj Z)) := by
      simpa only [Functor.map_smul, CategoryTheory.Functor.map_id] using
        (inferInstance : IsIso (F.mapDerivedCategory.map (H • 𝟙 Z)))
    apply (adj.unboundedHomEquiv Z B).symm.injective
    rw [h.1 _ hi ((adj.unboundedHomEquiv Z B).symm g),
      h.1 _ hi ((adj.unboundedHomEquiv Z B).symm 0)]
  · apply ccc324_criterion
    intro Z hZ
    have hz := congrArg F.mapDerivedCategory.map hZ
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] at hz
    let e := adj.unboundedHomEquiv Z A
    let e' := adj.unboundedHomEquiv Z B
    have hf : (fun f : Z ⟶ (G.rightDerivedFunctorPlus.obj A).obj =>
        f ≫ (G.rightDerivedFunctorPlus.map i).hom) =
        e' ∘ (fun g : F.mapDerivedCategory.obj Z ⟶ A.obj => g ≫ i.hom) ∘ e.symm := by
      funext f
      exact ((adj.unboundedHomEquiv_naturality_right Z i (e.symm f)).trans
        (congrArg (· ≫ (G.rightDerivedFunctorPlus.map i).hom) (e.apply_symm_apply f))).symm
    rw [hf]
    exact e'.bijective.comp ((h.2 _ hz).comp e.symm.bijective)

private theorem ccc324_linear {R : Type} [CommRing R] {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear R A] [Linear R B]
    {F : A ⥤ B} {G : B ⥤ A} [G.Linear R] (adj : F ⊣ G) : F.Linear R := by
  rw [Functor.linear_iff]
  intro X r
  apply (adj.homEquiv X (F.obj X)).injective
  have hn := adj.homEquiv_naturality_left (r • 𝟙 X) (𝟙 (F.obj X))
  rw [Category.comp_id, Linear.smul_comp, Category.id_comp] at hn
  rw [hn, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_smul, Linear.comp_smul]

private theorem ccc324_sections {C : Type*} [Category.{0} C] [EssentiallySmall.{0} C]
    (J : GrothendieckTopology C)
    {A B : Sheaf J (ModuleCat.{0} Habiro)} (i : A ⟶ B)
    (h : let I := DerivedCategory.singleFunctor (Sheaf J (ModuleCat.{0} Habiro)) 0
         (∀ Z : DerivedCategory (Sheaf J (ModuleCat.{0} Habiro)),
           IsIso (H • 𝟙 Z) → ∀ g : Z ⟶ I.obj B, g = 0) ∧
         (∀ Z : DerivedCategory (Sheaf J (ModuleCat.{0} Habiro)), H ^ 2 • 𝟙 Z = 0 →
           Function.Bijective (fun g : Z ⟶ I.obj A => g ≫ I.map i))) :
    let G := ChartSite.derivedGlobalSections Habiro J
    let u : DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero A) ⟶
        DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero B) :=
      DerivedCategory.Plus.Q.map (ObjectProperty.homMk
        ((CochainComplex.singleFunctor (Sheaf J (ModuleCat.{0} Habiro)) 0).map i))
    IsDerivedCompleteAt (G.obj (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero B))).obj H ∧
      IsIso ((derivedReduction H).map (G.map u).hom) := by
  intro G u
  let F := Functor.const Cᵒᵖ (C := ModuleCat.{0} Habiro) ⋙ presheafToSheaf J _
  have : (sheafToPresheaf J (ModuleCat.{0} Habiro)).Linear Habiro := ⟨fun _ _ => rfl⟩
  have : (presheafToSheaf J (ModuleCat.{0} Habiro)).Linear Habiro :=
    ccc324_linear (sheafificationAdjunction J _)
  have : (Functor.const Cᵒᵖ (C := ModuleCat.{0} Habiro)).Linear Habiro := ⟨fun _ _ => rfl⟩
  let adj : F ⊣ ChartSite.globalSections Habiro J :=
    (constLimAdj (J := Cᵒᵖ) (C := ModuleCat.{0} Habiro)).comp (sheafificationAdjunction J _)
  have : F.Linear Habiro := inferInstanceAs
    ((Functor.const Cᵒᵖ ⋙ presheafToSheaf J (ModuleCat.{0} Habiro)).Linear Habiro)
  exact ccc324_global adj u h

end Sections
end CompletionTests

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, first comparison (proof). "Derived sections commute
with limits and finite cofibres. Thus we can first compute sections of `O_{q,X}` ... and then complete
at `h`": the map `RΓ(Cris_q(X), O_{q,X}) → RΓ(Cris_q(X), Ô_{q,X})` exhibits the target as the derived
`h`-adic completion of the source. Equivalently, the target is derived `h`-complete and the map is an
isomorphism after derived reduction modulo `h`, since `Ô_{q,X} ⊗ᴸ ℋ/h = O_{q,X} ⊗ᴸ ℋ/h`.

This holds for every smooth `X`, affine or not. -/
theorem completedSiteCohomology_isCompletion :
    IsDerivedCompleteAt (DerivedCategory.Plus.ι.obj (completedSiteCohomology X)) H ∧
      IsIso ((derivedReduction H).map (DerivedCategory.Plus.ι.map (completionMap X))) := by
  let O := structureSheaf X
  let T := Functor.ofOpSequence (X := fun _ => O) (fun _ => hPowMul X 1 O)
  let m : T ⟶ (Functor.const ℕᵒᵖ).obj O := NatTrans.ofOpSequence (fun s => hPowMul X s O)
    (fun s => by
      rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (hPowMul_succ X s).symm.trans (Category.comp_id _).symm)
  obtain ⟨K,v,w,π,hd,hi,hπ⟩ := completedSheaf_derived X
  exact ccc324_sections (topology X) (completionSheafMap X)
    (ccc324_sheaf H _ _ (completionSheafMap X) (hPowMul X 1 (structureSheaf X))
      (by rw [hPowMul, pow_one]) m (fun _ => rfl) K v w π hd hi hπ)

/-! ### The intrinsic `q`-de Rham complex -/

/-- Paper: Complete Definition I.3.2.1.2, p. 84, equation (I.3.2.1.2). The intrinsic `q`-de Rham
complex `qΩ_A = R lim_s (C_ℋ(A) ⊗ᴸ_ℋ S/(h^s))` of a smooth `ℤ`-algebra `A`, the derived `h`-adic
completion of `C_ℋ(A)`, as a functor of `A`. -/
@[expose] def qOmega : SmoothZ ⥤ D := habiroCohomology ⋙ taylorCompletionFunctor

/-- `qΩ_A` is the derived `h`-adic completion of `C_ℋ(A)`. -/
theorem qOmega_def : qOmega = habiroCohomology ⋙ taylorCompletionFunctor := by rfl

/-! ### The first equivalence of (I.3.2.1.4) -/

/-- A map `f : K → Y` to a derived `h`-complete object which is an isomorphism modulo `h` identifies
`Y` with the derived `h`-adic completion of `K`; given any `ε : K ≅ E` the identification
`Y ≅ T E` is unique with `f ≫ φ = ε ≫ unit`. -/
theorem existsUnique_iso_taylorCompletion {K Y : D} (f : K ⟶ Y) (hY : IsDerivedCompleteAt Y H)
    (hf : IsIso ((derivedReduction H).map f)) (E : D) (ε : K ≅ E) :
    ∃! φ : Y ≅ taylorCompletionFunctor.obj E,
      f ≫ φ.hom = ε.hom ≫ taylorCompletionUnit.app E := by
  have hTE : IsDerivedCompleteAt (taylorCompletionFunctor.obj E) H :=
    taylorCompletion_complete (isTaylorCompletion_obj E) _ (Ideal.mem_span_singleton_self _)
  have hb := bijective_precomp_of_taylor_reduction hf hTE
  have hbY := bijective_precomp_of_taylor_reduction hf hY
  obtain ⟨g, hg⟩ := hb.surjective (ε.hom ≫ taylorCompletionUnit.app E)
  obtain ⟨k, hk⟩ := (taylorCompletionUnit_bijective E hY).surjective (ε.inv ≫ f)
  change f ≫ g = ε.hom ≫ taylorCompletionUnit.app E at hg
  change taylorCompletionUnit.app E ≫ k = ε.inv ≫ f at hk
  have h1 : k ≫ g = 𝟙 _ := by
    apply (taylorCompletionUnit_bijective E hTE).injective
    change taylorCompletionUnit.app E ≫ k ≫ g = taylorCompletionUnit.app E ≫ 𝟙 _
    rw [← Category.assoc, hk, Category.assoc, hg, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp, Category.comp_id]
  have h2 : g ≫ k = 𝟙 _ := by
    apply hbY.injective
    change f ≫ g ≫ k = f ≫ 𝟙 _
    rw [← Category.assoc, hg, Category.assoc, hk, ← Category.assoc, Iso.hom_inv_id,
      Category.id_comp, Category.comp_id]
  refine ⟨⟨g, k, h2, h1⟩, hg, fun φ' hφ' => ?_⟩
  exact Iso.ext (hb.injective (hφ'.trans hg.symm))

/-- Paper: Complete Proposition I.3.2.1.3, p. 84 (consequence of the proof for arbitrary smooth
scheme `X`; the printed first equivalence is affine). If `ε : RΓ(Cris_q(X), O_{q,X}) ≅ E` is any identification of the uncompleted cohomology
with an object `E` of `D(ℋ)`, there is a unique isomorphism `RΓ(Cris_q(X), Ô_{q,X}) ≅ E^` with the
derived `h`-adic completion of `E` compatible with the maps `O_{q,X} → Ô_{q,X}` and `E → E^`. -/
theorem completedSiteCohomology_iso (E : D)
    (ε : DerivedCategory.Plus.ι.obj (cohomology X) ≅ E) :
    ∃! φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology X) ≅
        taylorCompletionFunctor.obj E,
      DerivedCategory.Plus.ι.map (completionMap X) ≫ φ.hom =
        ε.hom ≫ taylorCompletionUnit.app E :=
  existsUnique_iso_taylorCompletion _ (completedSiteCohomology_isCompletion X).1
    (completedSiteCohomology_isCompletion X).2 E ε

variable {X}

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, first equivalence of (I.3.2.1.4), clause `c1`:
`RΓ(Cris_q(Spec A), Ô_{q,Spec A}) ≃ qΩ_A` for a smooth `ℤ`-algebra `A`, where `X` is any scheme with
`X ≅ Spec A`. The equivalence is compatible with the identification
`RΓ(Cris_q(Spec A), O_{q,Spec A}) ≃ C_ℋ(A)` of Theorem I.2.1.2.1: the square formed by the maps
`O_{q,X} → Ô_{q,X}` and `C_ℋ(A) → qΩ_A` commutes. -/
theorem completedSiteCohomology_affine (A : SmoothZ) (e : X.obj ≅ Spec A.obj) :
    ∃ (ε : DerivedCategory.Plus.ι.obj (cohomology X) ≅ habiroCohomology.obj A)
      (φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology X) ≅ qOmega.obj A),
      DerivedCategory.Plus.ι.map (completionMap X) ≫ φ.hom =
        ε.hom ≫ taylorCompletionUnit.app (habiroCohomology.obj A) := by
  obtain ⟨ε₀⟩ := cohomology_affine A e
  let ε := ε₀ ≪≫ (Masullo.Complete.UncompletedCrystalline.strictIso.app A).symm
  exact ⟨ε, (completedSiteCohomology_iso X _ ε).exists.choose,
    (completedSiteCohomology_iso X _ ε).exists.choose_spec⟩

variable (X)

/-! ### Naturality -/

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2` ("natural equivalences"). Suppose the
affine uncompleted cohomology is given functorially: `F₀ : SmoothZ ⥤ D(ℋ)` with identifications
`s₀ A : RΓ(Cris_q(Spec A), O_{q,Spec A}) ≃ F₀ A` and a natural equivalence `e₀ : F₀ ≃ C_ℋ` (as for
`F₀ = Spec ⋙ K ⋙ L` of `comparison_natural_mul`). Then the completed cohomology is functorial too,
the functor `G = F₀ ⋙ (derived h-adic completion)`, in such a way that

* `s A : RΓ(Cris_q(Spec A), Ô_{q,Spec A}) ≃ G A` are compatible with the maps from the uncompleted
  cohomology, `u : F₀ ⟶ G` being the completion unit;
* `e : G ≃ qΩ` is a natural equivalence of functors on smooth `ℤ`-algebras, and is the completion of
  `e₀`: `u ≫ e = e₀ ≫ (C_ℋ → qΩ)`. -/
theorem completedSiteCohomology_natural (F₀ : SmoothZ ⥤ D)
    (s₀ : ∀ A : SmoothZ, DerivedCategory.Plus.ι.obj (cohomology (smoothSpec.obj (op A))) ≅
      F₀.obj A)
    (e₀ : F₀ ≅ habiroCohomology) :
    ∃ (G : SmoothZ ⥤ D) (u : F₀ ⟶ G)
      (s : ∀ A : SmoothZ,
        DerivedCategory.Plus.ι.obj (completedSiteCohomology (smoothSpec.obj (op A))) ≅ G.obj A)
      (e : G ≅ qOmega),
      (∀ A : SmoothZ, DerivedCategory.Plus.ι.map (completionMap (smoothSpec.obj (op A))) ≫
          (s A).hom = (s₀ A).hom ≫ u.app A) ∧
      u ≫ e.hom = e₀.hom ≫ Functor.whiskerLeft habiroCohomology taylorCompletionUnit := by
  refine ⟨F₀ ⋙ taylorCompletionFunctor, Functor.whiskerLeft F₀ taylorCompletionUnit,
    fun A => (completedSiteCohomology_iso (smoothSpec.obj (op A)) _ (s₀ A)).exists.choose,
    Functor.isoWhiskerRight e₀ taylorCompletionFunctor,
    fun A => (completedSiteCohomology_iso (smoothSpec.obj (op A)) _ (s₀ A)).exists.choose_spec,
    ?_⟩
  ext A
  exact (taylorCompletionUnit.naturality (e₀.hom.app A)).symm

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2`, with Theorem I.2.1.2.1. Suppose given
the natural comparison of `comparison_natural_mul`: a functor `F = K ⋙ L : SmSchᵒᵖ ⥤ D(ℋ)` and
identifications `s X : RΓ(Cris_q(X), O_{q,X}) ≃ F X` for all smooth `X`. Then there is a unique family
of identifications `RΓ(Cris_q(X), Ô_{q,X}) ≃ (F ⋙ completion) X` compatible with the maps from the
uncompleted cohomology: the completed cohomology is the derived `h`-adic completion of the natural
functor `F`, and so inherits the pullbacks of `F ⋙ completion`. -/
theorem completedSiteCohomology_natural_mul (F : SmSchᵒᵖ ⥤ D)
    (s : ∀ Y : SmSch, DerivedCategory.Plus.ι.obj (cohomology Y) ≅ F.obj (op Y)) :
    ∃! t : ∀ Y : SmSch, DerivedCategory.Plus.ι.obj (completedSiteCohomology Y) ≅
        (F ⋙ taylorCompletionFunctor).obj (op Y),
      ∀ Y : SmSch, DerivedCategory.Plus.ι.map (completionMap Y) ≫ (t Y).hom =
        (s Y).hom ≫ taylorCompletionUnit.app (F.obj (op Y)) :=
  ⟨fun Y => (completedSiteCohomology_iso Y _ (s Y)).exists.choose,
    fun Y => (completedSiteCohomology_iso Y _ (s Y)).exists.choose_spec,
    fun _ ht' => funext fun Y =>
      (completedSiteCohomology_iso Y _ (s Y)).unique (ht' Y)
        (completedSiteCohomology_iso Y _ (s Y)).exists.choose_spec⟩

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2`, with Theorem I.2.1.2.1 (p. 55). The
natural comparison `comparison_natural_mul` supplies a functor `F = K ⋙ L : SmSchᵒᵖ ⥤ D(ℋ)`, the
cohomology of `Cris_q(X)` being its value at `X` (`s X`). The completed cohomology is then identified
with the value of `F ⋙ completion` at `X`, compatibly with the completion maps. -/
theorem completedSiteCohomology_comparison :
    ∃ (F : SmSchᵒᵖ ⥤ D)
      (s : ∀ Y : SmSch, DerivedCategory.Plus.ι.obj (cohomology Y) ≅ F.obj (op Y))
      (t : ∀ Y : SmSch, DerivedCategory.Plus.ι.obj (completedSiteCohomology Y) ≅
        (F ⋙ taylorCompletionFunctor).obj (op Y)),
      ∀ Y : SmSch, DerivedCategory.Plus.ι.map (completionMap Y) ≫ (t Y).hom =
        (s Y).hom ≫ taylorCompletionUnit.app (F.obj (op Y)) := by
  obtain ⟨K, L, -, s, -⟩ := comparison_natural_mul
  obtain ⟨t, ht, -⟩ := completedSiteCohomology_natural_mul (K ⋙ L) s
  exact ⟨K ⋙ L, s, t, ht⟩

section PullbackNaturality
open Masullo.ADII.Scholze

section AffineUnits

private theorem ccc306_unit_iso (A : SmoothZ) (hu : QuasiIso (habiroCohomologyComplexUnit.app A)) :
    IsIso (habiroCohomologyUnit.app A) := by
  rw [← isIso_comp_right_iff _ (Masullo.Complete.UncompletedCrystalline.strictIso.hom.app A),
    ← NatTrans.comp_app, Masullo.Complete.UncompletedCrystalline.strictIso_fac]
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ (habiroCohomologyComplexUnit.app A)).mpr hu

end AffineUnits

/-- Paper: Complete Proposition I.3.2.1.3 (`1:prop:hab-taylor`, `1:eq:taylor-cohomology`), p. 84,
clause `c2` (naturality for the fixed Chapter 2 pullbacks). Choosing the natural comparison data
`(K, L, hL, s, p)` of Theorem I.2.1.2.1 (`comparison_natural_mul`) once, the affine evaluation
`e₀ : smoothSpec.rightOp ⋙ (K ⋙ L) ≅ habiroCohomology` is pinned on whole charts by `p`, the
unique compatible family `t` transports the completed pullbacks to `completedSiteCohomology`, and
the resulting affine functor `smoothSpec.rightOp ⋙ G` is naturally isomorphic to `qOmega` via
`t ≫ completion(e₀)`. -/
theorem completedSiteCohomology_pullbacks :
    let c := comparison_natural_mul
    let K := c.choose
    let L := c.choose_spec.choose
    let d := c.choose_spec.choose_spec
    let hL := d.choose
    let s := d.choose_spec.choose
    let p := d.choose_spec.choose_spec.choose_spec.choose
    let F := K ⋙ L
    ∃ (e₀ : smoothSpec.rightOp ⋙ F ≅ habiroCohomology)
      (t : ∀ Y : SmSch, DerivedCategory.Plus.ι.obj (completedSiteCohomology Y) ≅
        (F ⋙ taylorCompletionFunctor).obj (op Y)),
      (∀ A : SmoothZ, e₀.hom.app A =
        L.map (p (smoothSpec.obj (op A)) (ChartSite.AffineEtale.whole A.obj)) ≫
        hL.hom.app ((Hab.commonFunctor habiroData ⋙ RelativeAlgebra.functor Habiro).obj A) ≫
        DerivedCategory.Q.map ((RelativeAlgebra.toAlternating Habiro).app
          ((Hab.commonFunctor habiroData).obj A)) ≫
        habiroCohomologyUnit.app A) ∧
      (∀ Y : SmSch, DerivedCategory.Plus.ι.map (completionMap Y) ≫ (t Y).hom =
        (s Y).hom ≫ taylorCompletionUnit.app (F.obj (op Y))) ∧
      let G := (F ⋙ taylorCompletionFunctor).copyObj
        (fun Y => DerivedCategory.Plus.ι.obj (completedSiteCohomology Y.unop))
        (fun Y => (t Y.unop).symm)
      ∃ φ : smoothSpec.rightOp ⋙ G ≅ qOmega, ∀ A : SmoothZ,
        φ.hom.app A = (t (smoothSpec.obj (op A))).hom ≫
          taylorCompletionFunctor.map (e₀.hom.app A) := by
  intro c K L d hL s p F
  have hp := d.choose_spec.choose_spec.choose_spec.choose_spec
  let N := Hab.commonFunctor habiroData
  let B := N ⋙ RelativeAlgebra.functor Habiro
  let α : smoothSpec.rightOp ⋙ K ⟶ B ⋙ (RelativeAlgebra.weakEquivalences Habiro).Q :=
    { app := fun A => p (smoothSpec.obj (op A)) (ChartSite.AffineEtale.whole A.obj)
      naturality := fun A A' f =>
        hp.2.2.2.2 (smoothSpec.obj (op A)) (smoothSpec.obj (op A')) (smoothSpec.map f.op)
          (ChartSite.AffineEtale.whole A.obj) (ChartSite.AffineEtale.whole A'.obj) f
          ((Category.comp_id (Spec.map f.hom)).trans (Category.id_comp _).symm) }
  have hα : IsIso α := (NatTrans.isIso_iff_isIso_app α).mpr fun A =>
    hp.2.1 (smoothSpec.obj (op A)) (ChartSite.AffineEtale.whole A.obj)
      (inferInstance : IsIso (𝟙 (Spec A.obj)))
  let β := Functor.whiskerLeft N
    (Functor.whiskerRight (RelativeAlgebra.toAlternating Habiro) DerivedCategory.Q)
  have hβ : IsIso β := (NatTrans.isIso_iff_isIso_app β).mpr fun A =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ ((RelativeAlgebra.toAlternating Habiro).app
      (N.obj A))).mpr
      (RelativeAlgebra.quasiIso_toAlternating_app Habiro (N.obj A))
  have hu : IsIso habiroCohomologyUnit :=
    (NatTrans.isIso_iff_isIso_app habiroCohomologyUnit).mpr fun A =>
      ccc306_unit_iso A (hp.2.2.1 A)
  let u := @asIso _ _ _ _ habiroCohomologyUnit hu
  let e₀ : smoothSpec.rightOp ⋙ F ≅ habiroCohomology :=
    Functor.isoWhiskerRight (asIso α) L ≪≫
      (Functor.isoWhiskerLeft B hL ≪≫ (asIso β ≪≫ u))
  obtain ⟨t, ht, -⟩ := completedSiteCohomology_natural_mul F s
  refine ⟨e₀, t, fun _ => rfl, ht, ?_⟩
  let i := (F ⋙ taylorCompletionFunctor).isoCopyObj
    (fun Y => DerivedCategory.Plus.ι.obj (completedSiteCohomology Y.unop))
    (fun Y => (t Y.unop).symm)
  exact ⟨Functor.isoWhiskerLeft smoothSpec.rightOp i.symm ≪≫
    Functor.isoWhiskerRight e₀ taylorCompletionFunctor, fun _ => rfl⟩

end PullbackNaturality

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Joint non-vacuity of the hypotheses of
`completedSiteCohomology_natural`: one functor `F₀`, identifications `s₀ A` for every smooth
`ℤ`-algebra `A`, and a natural isomorphism `F₀ ≅ habiroCohomology` simultaneously. -/
theorem completedSiteCohomology_natural_joint :
    ∃ (F₀ : SmoothZ ⥤ D)
      (_ : ∀ A : SmoothZ, DerivedCategory.Plus.ι.obj
        (cohomology (smoothSpec.obj (op A))) ≅ F₀.obj A),
      Nonempty (F₀ ≅ habiroCohomology) := by
  refine ⟨habiroCohomology, fun A =>
    (cohomology_affine (X := smoothSpec.obj (op A)) A (Iso.refl _)).some ≪≫
      (habiroCohomologyComplex_comparison.exists.choose.app A).symm, ⟨Iso.refl _⟩⟩

/-! ### Non-vacuity -/

/-- Joint non-vacuity of clause `c1` at `X = Spec(ℤ)`: there is a nonzero smooth `ℤ`-algebra `A` with
`Spec ℤ ≅ Spec A`, the hypotheses and conclusion of `completedSiteCohomology_affine` hold there (with
the iso of the uncompleted cohomology with `C_ℋ(A)` and the completed one with `qΩ_A`, compatible with
the completion maps), and the site has objects over `Spec ℤ` with nonzero structure ring in every
degree. -/
theorem completedSiteCohomology_specZ_joint :
    ∃ A : SmoothZ, Nontrivial A.obj ∧ Nonempty (specZ.obj ≅ Spec A.obj) ∧
      (∃ (ε : DerivedCategory.Plus.ι.obj (cohomology specZ) ≅ habiroCohomology.obj A)
        (φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology specZ) ≅ qOmega.obj A),
        DerivedCategory.Plus.ι.map (completionMap specZ) ≫ φ.hom =
          ε.hom ≫ taylorCompletionUnit.app (habiroCohomology.obj A)) ∧
      ∀ a : SimplexCategory, ∃ W : CrisQ specZ, W.idx.a = a ∧
        Nontrivial ((structureAlgebras specZ).obj (op W)) := by
  obtain ⟨⟨A, hA, ⟨e⟩⟩, -⟩ := specZ_joint
  refine ⟨A, hA, ⟨e⟩, completedSiteCohomology_affine A e, fun a => ?_⟩
  obtain ⟨W, -, -, h3, -, h5⟩ := specZ_object a 1
  exact ⟨W, h3, h5⟩

end Masullo.Complete.CrystallineSite
