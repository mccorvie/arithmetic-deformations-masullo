module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_BaseChange

/-!
# Naturality of the reduction comparison in the base chart

Complete, Part II, proof of Theorem II.3.5.2.2, p. 189. The isomorphism

`C_{H_A,c}(X/Y) ⊗ᴸ_A A₀ → Rlim_{(W,Q)} Tot_b lim_r L/(r! H^{[r]})`

commutes with the maps for `c → c'` (`reductionComparison_baseChange`). Both sides are regarded as
complexes over `A₀`. So the comparison is one natural map, and not a choice of an isomorphism for
every `c`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open Masullo.PartII.Chapter2

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "resc" σ:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ)
  (ComplexShape.up ℤ)

local notation "resd" σ:max => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)

section Triangle

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable (α : R →+* S) (β : S →+* T) (γ : R →+* T)

/-- Restriction of scalars along a composite of ring maps. -/
@[expose] def restrictTriangle (h : β.comp α = γ) :
    ModuleCat.restrictScalars.{u} β ⋙ ModuleCat.restrictScalars.{u} α ⟶
      ModuleCat.restrictScalars.{u} γ where
  app M := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars.{u} α).obj ((ModuleCat.restrictScalars.{u} β).obj M))
    (Y := (ModuleCat.restrictScalars.{u} γ).obj M)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => congrArg (fun s : T => s • (show M from x)) (RingHom.congr_fun h a) }
  naturality _ _ _ := rfl

private def triangleQ (h : β.comp α = γ) :
    DerivedCategory.Q ⋙ (resd β) ⋙ (resd α) ⟶ DerivedCategory.Q ⋙ (resd γ) :=
  Functor.whiskerRight (ModuleCat.restrictScalars.{u} β).mapDerivedCategoryFactors.hom (resd α) ≫
    Functor.whiskerLeft (resc β) (ModuleCat.restrictScalars.{u} α).mapDerivedCategoryFactors.hom ≫
    Functor.whiskerRight (NatTrans.mapHomologicalComplex (restrictTriangle α β γ h) (.up ℤ))
      DerivedCategory.Q ≫
    (ModuleCat.restrictScalars.{u} γ).mapDerivedCategoryFactors.inv

/-- Restriction of scalars along a composite of ring maps, in the derived category. -/
def derivedTriangle (h : β.comp α = γ) : (resd β) ⋙ (resd α) ⟶ (resd γ) :=
  letI _i₁ : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} T) (.up ℤ))
      (DerivedCategory.Q ⋙ (resd β) ⋙ (resd α)) ((resd β) ⋙ (resd α)) := ⟨Iso.refl _⟩
  letI _i₂ : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} T) (.up ℤ))
      (DerivedCategory.Q ⋙ (resd γ)) (resd γ) := ⟨Iso.refl _⟩
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} T) (.up ℤ)) _ _ _ _ (triangleQ α β γ h)

/-- On complexes `derivedTriangle` is the identity in every degree. -/
theorem derivedTriangle_Q (h : β.comp α = γ) (K : CochainComplex (ModuleCat.{u} T) ℤ) :
    (derivedTriangle α β γ h).app (DerivedCategory.Q.obj K) =
      (resd α).map ((ModuleCat.restrictScalars.{u} β).mapDerivedCategoryFactors.hom.app K) ≫
        (ModuleCat.restrictScalars.{u} α).mapDerivedCategoryFactors.hom.app ((resc β).obj K) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (restrictTriangle α β γ h) (.up ℤ)).app K) ≫
        (ModuleCat.restrictScalars.{u} γ).mapDerivedCategoryFactors.inv.app K := by
  let i₁ : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} T) (.up ℤ))
      (DerivedCategory.Q ⋙ (resd β) ⋙ (resd α)) ((resd β) ⋙ (resd α)) := ⟨Iso.refl _⟩
  let i₂ : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} T) (.up ℤ))
      (DerivedCategory.Q ⋙ (resd γ)) (resd γ) := ⟨Iso.refl _⟩
  refine (Localization.liftNatTrans_app DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} T) (.up ℤ)) _ _ _ _
      (triangleQ α β γ h) K).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

end Triangle

section Coherence

variable {A A₀ R R' S S' : Type u} [CommRing A] [CommRing A₀] [CommRing R] [CommRing R']
  [CommRing S] [CommRing S']
variable (α : A →+* R) (t : R →+* R') (α' : A →+* R') (σ : A →+* A₀) (ρ : R →+* S) (ρ' : R' →+* S')
variable (s : S →+* S') (β : A₀ →+* S) (β' : A₀ →+* S')

private theorem left_calc {D : Type*} [Category* D] {a b c d e f g h i k : D}
    {T : a ⟶ b} {z : b ⟶ c} {u : b ⟶ d} {u' : a ⟶ e} {T' : e ⟶ d} {m₁ : e ⟶ f} {m₂ : f ⟶ g}
    {q : g ⟶ h} {n : h ⟶ d} {n' : d ⟶ h} {q' : h ⟶ i} {x : i ⟶ k} {y : k ⟶ c}
    (hz : z = u ≫ n' ≫ q' ≫ x ≫ y) (hT : T ≫ u = u' ≫ T') (hT' : T' = m₁ ≫ m₂ ≫ q ≫ n)
    (hn : n ≫ n' = 𝟙 _) : T ≫ z = u' ≫ m₁ ≫ m₂ ≫ (q ≫ q') ≫ x ≫ y := by
  rw [hz, ← Category.assoc, hT, hT']
  simp only [Category.assoc]
  rw [← Category.assoc n, hn, Category.id_comp]

private theorem right_calc {D D₀ E : Type*} [Category* D] [Category* D₀] [Category* E] (U : D ⥤ E)
    (V : D₀ ⥤ E) {a b c d e f : D} {a' b' c' d' z' : D₀} {x y y' z : E} {P : a ⟶ f} {m₁ : a ⟶ b}
    {m₂ : b ⟶ c} {q₁ : c ⟶ d} {n : d ⟶ e} {r : e ⟶ f} {r' : f ⟶ e} {n' : e ⟶ d}
    {C : U.obj f ⟶ V.obj a'} {C' : U.obj e ⟶ V.obj b'} {T : a' ⟶ d'} {k : a' ⟶ b'} {l : b' ⟶ c'}
    {l' : c' ⟶ b'} {q₃ : c' ⟶ z'} {o : z' ⟶ d'} {v : U.obj d ⟶ x} {q₂ : x ⟶ y} {w : y ⟶ V.obj c'}
    {v' : U.obj c ⟶ y'} {q₁' : y' ⟶ x} {w' : z ⟶ V.obj z'} {q₃' : y ⟶ z}
    (hP : P = m₁ ≫ m₂ ≫ q₁ ≫ n ≫ r) (hC : C ≫ V.map k = U.map r' ≫ C')
    (hC' : C' = U.map n' ≫ v ≫ q₂ ≫ w ≫ V.map l') (hT : T = k ≫ l ≫ q₃ ≫ o)
    (hr : r ≫ r' = 𝟙 _) (hn : n ≫ n' = 𝟙 _) (hl : l' ≫ l = 𝟙 _)
    (h₁ : U.map q₁ ≫ v = v' ≫ q₁') (h₃ : w ≫ V.map q₃ = q₃' ≫ w') :
    U.map P ≫ C ≫ V.map T = U.map m₁ ≫ U.map m₂ ≫ v' ≫ (q₁' ≫ q₂ ≫ q₃') ≫ w' ≫ V.map o := by
  have e₁ : U.map r ≫ U.map r' = 𝟙 _ := by rw [← U.map_comp, hr, U.map_id]
  have e₂ : U.map n ≫ U.map n' = 𝟙 _ := by rw [← U.map_comp, hn, U.map_id]
  have e₃ : V.map l' ≫ V.map l = 𝟙 _ := by rw [← V.map_comp, hl, V.map_id]
  rw [hP, hT]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc C, hC, hC']
  simp only [Category.assoc]
  rw [← Category.assoc (U.map r), e₁, Category.id_comp, ← Category.assoc (U.map n), e₂,
    Category.id_comp, ← Category.assoc (V.map l'), e₃, Category.id_comp,
    ← Category.assoc (U.map q₁), h₁, ← Category.assoc w, h₃]
  simp only [Category.assoc]

/-- The two ways of passing from `(R', ρ')` to `A₀` agree: restriction of scalars along a composite is
compatible with the comparisons for commutative squares of rings. -/
theorem derived_coherence (h : t.comp α = α') (h' : s.comp β = β') (w : ρ.comp α = β.comp σ)
    (w' : ρ'.comp α' = β'.comp σ) (e : ρ'.comp t = s.comp ρ)
    (Y : DerivedCategory (ModuleCat.{u} S')) :
    (derivedTriangle α t α' h).app ((resd ρ').obj Y) ≫
        (exactSquare _ _ _ _ (restrictSquare α' σ ρ' β' w')).app Y =
      (resd α).map ((exactSquare _ _ _ _ (restrictSquare t ρ ρ' s e)).app Y) ≫
        (exactSquare _ _ _ _ (restrictSquare α σ ρ β w)).app ((resd s).obj Y) ≫
          (resd σ).map ((derivedTriangle β s β' h').app Y) := by
  let L := Functor.whiskerLeft (resd ρ') (derivedTriangle α t α' h) ≫
    exactSquare _ _ _ _ (restrictSquare α' σ ρ' β' w')
  let T := Functor.whiskerRight (exactSquare _ _ _ _ (restrictSquare t ρ ρ' s e)) (resd α) ≫
    Functor.whiskerLeft (resd s) (exactSquare _ _ _ _ (restrictSquare α σ ρ β w)) ≫
      Functor.whiskerRight (derivedTriangle β s β' h') (resd σ)
  suffices hLT : L = T from NatTrans.congr_app hLT Y
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} S') (.up ℤ)) fun K => ?_
  let Fα := (ModuleCat.restrictScalars.{u} α).mapDerivedCategoryFactors
  let Fα' := (ModuleCat.restrictScalars.{u} α').mapDerivedCategoryFactors
  let Fβ := (ModuleCat.restrictScalars.{u} β).mapDerivedCategoryFactors
  let Fρ := (ModuleCat.restrictScalars.{u} ρ).mapDerivedCategoryFactors
  let Fρ' := (ModuleCat.restrictScalars.{u} ρ').mapDerivedCategoryFactors
  let Fs := (ModuleCat.restrictScalars.{u} s).mapDerivedCategoryFactors
  let Fσ := (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryFactors
  have l := left_calc
    (exactSquare_Q _ _ _ _ (restrictSquare α' σ ρ' β' w') K)
    ((derivedTriangle α t α' h).naturality (Fρ'.hom.app K)).symm
    (derivedTriangle_Q α t α' h ((resc ρ').obj K)) (Fα'.inv_hom_id_app _)
  have r := right_calc (resd α) (resd σ) (exactSquare_Q _ _ _ _ (restrictSquare t ρ ρ' s e) K)
    ((exactSquare _ _ _ _ (restrictSquare α σ ρ β w)).naturality (Fs.hom.app K)).symm
    (exactSquare_Q _ _ _ _ (restrictSquare α σ ρ β w) ((resc s).obj K))
    (derivedTriangle_Q β s β' h' K)
    (((resd ρ).map_comp _ _).symm.trans ((congrArg (resd ρ).map (Fs.inv_hom_id_app K)).trans
      ((resd ρ).map_id _))) (Fρ.inv_hom_id_app _) (Fβ.inv_hom_id_app _)
    (Fα.hom.naturality (squareComplex _ _ _ _ (restrictSquare t ρ ρ' s e) K))
    (Fσ.inv.naturality
      ((NatTrans.mapHomologicalComplex (restrictTriangle β s β' h') (.up ℤ)).app K)).symm
  refine l.trans (Eq.trans ?_ r.symm)
  refine congrArg (fun z => _ ≫ _ ≫ _ ≫ z ≫ _ ≫ _) ?_
  refine (DerivedCategory.Q.map_comp _ _).symm.trans (Eq.trans ?_
    (((congrArg (_ ≫ ·) (DerivedCategory.Q.map_comp _ _).symm)).trans
      (DerivedCategory.Q.map_comp _ _).symm).symm)
  exact congrArg DerivedCategory.Q.map (HomologicalComplex.hom_ext _ _ fun n => rfl)

private theorem change_calc {D E E₀ F : Type*} [Category* D] [Category* E] [Category* E₀]
    [Category* F] (U : D ⥤ F) (V : E ⥤ F) (W : E₀ ⥤ F) {x x' y k l : D} {a b : E} {c d e : E₀}
    {i : x ⟶ x'} {φ' : x' ⟶ y} {q : y ⟶ k} {m : U.obj x' ⟶ V.obj a} {ψ : a ⟶ b}
    {m' : U.obj y ⟶ V.obj b} {z : V.obj b ⟶ W.obj e} {C : U.obj k ⟶ W.obj d} {o : d ⟶ e}
    {φ : x ⟶ l} {r : l ⟶ k} {C₀ : U.obj l ⟶ W.obj c} {y₀ : c ⟶ d}
    (hm : U.map φ' ≫ m' = m ≫ V.map ψ) (hz : m' ≫ z = U.map q ≫ C ≫ W.map o)
    (hx : i ≫ φ' ≫ q = φ ≫ r) (hC : U.map r ≫ C = C₀ ≫ W.map y₀) :
    (U.map i ≫ m) ≫ V.map ψ ≫ z = (U.map φ ≫ C₀) ≫ W.map (y₀ ≫ o) := by
  have e₁ : (U.map i ≫ m) ≫ V.map ψ ≫ z = U.map i ≫ (m ≫ V.map ψ) ≫ z := by
    simp only [Category.assoc]
  have e₂ : U.map i ≫ U.map φ' ≫ U.map q = U.map φ ≫ U.map r := by
    rw [← U.map_comp, ← U.map_comp, hx, U.map_comp]
  have e₃ : U.map i ≫ (U.map φ' ≫ m') ≫ z = (U.map i ≫ U.map φ' ≫ U.map q) ≫ C ≫ W.map o := by
    rw [Category.assoc, hz]
    simp only [Category.assoc]
  rw [e₁, ← hm, e₃, e₂, Category.assoc, ← Category.assoc (U.map r), hC, W.map_comp]
  simp only [Category.assoc]

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map `squareTranspose` commutes with a change of the
rings `R` and `S`, for maps of complexes over the changes of rings. -/
theorem squareTranspose_change (h : t.comp α = α') (h' : s.comp β = β') (w : ρ.comp α = β.comp σ)
    (w' : ρ'.comp α' = β'.comp σ) (e : ρ'.comp t = s.comp ρ)
    {P : DerivedCategory (ModuleCat.{u} R)} {P' : DerivedCategory (ModuleCat.{u} R')}
    {Q : DerivedCategory (ModuleCat.{u} S)} {Q' : DerivedCategory (ModuleCat.{u} S')}
    (φ : P ⟶ (resd ρ).obj Q) (φ' : P' ⟶ (resd ρ').obj Q') (x : P ⟶ (resd t).obj P')
    (y : Q ⟶ (resd s).obj Q') (H : x ≫ (resd t).map φ' ≫
      (exactSquare _ _ _ _ (restrictSquare t ρ ρ' s e)).app Q' = φ ≫ (resd ρ).map y) :
    (totalDerivedExtensionScalars.{u, u, 0} σ).functor.map
        ((resd α).map x ≫ (derivedTriangle α t α' h).app P') ≫ squareTranspose α' σ ρ' β' w' φ' =
      squareTranspose α σ ρ β w φ ≫ (resd β).map y ≫ (derivedTriangle β s β' h').app Q' := by
  unfold squareTranspose
  rw [← scalarTranspose_precomp]
  refine Eq.trans (congrArg (scalarTranspose σ) ?_) (scalarTranspose_postcomp σ _ _)
  exact change_calc (resd α) (resd α') (resd σ) ((derivedTriangle α t α' h).naturality φ')
    (derived_coherence α t α' σ ρ ρ' s β β' h h' w w' e Q') H
    ((exactSquare _ _ _ _ (restrictSquare α σ ρ β w)).naturality y)

end Coherence

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
variable {C D : Chart g} {a a' : SimplexCategory}

omit [Smooth g] in
/-- Paper: Complete Definition II.3.5.2.1, p. 187. The map `C_{H_A,c}(X/Y) → C_{H_A,c'}(X/Y)` in the
derived category of `A`-modules. -/
@[expose] def scalarBaseChange (t : C ⟶ D) (θ : a ⟶ a') :
    (resd (algebraMap A (baseRing N k C a))).obj (relativeComplex f N k C a).obj ⟶
      (resd (algebraMap A (baseRing N k D a'))).obj (relativeComplex f N k D a').obj :=
  (resd (algebraMap A (baseRing N k C a))).map (relativeBaseChange f N k t θ).hom ≫
    (derivedTriangle _ (baseMap N k t θ).hom.toRingHom _
      (RingHom.ext (baseMap N k t θ).hom.commutes)).app (relativeComplex f N k D a').obj

/-- The maps `A₀ → D̂_c → D̂_{c'}` and `A₀ → D̂_{c'}` agree. -/
theorem specialScalars_baseMap (t : C ⟶ D) (θ : a ⟶ a') :
    (specialBaseMap f t θ).hom.toRingHom.comp (specialScalars f C a) = specialScalars f D a' :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun d =>
    (congrArg (specialBaseMap f t θ).hom (specialScalars_mk f C a d)).trans
      (((specialBaseMap f t θ).hom.commutes d).trans (specialScalars_mk f D a' d).symm))

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map of the complexes of the special fibre for
`c → c'` in the derived category of `A₀`-modules. -/
@[expose] def specialScalarBaseChange (t : C ⟶ D) (θ : a ⟶ a') :
    (resd (specialScalars f C a)).obj (specialComplex f C a).obj ⟶
      (resd (specialScalars f D a')).obj (specialComplex f D a').obj :=
  (resd (specialScalars f C a)).map (specialBaseChange f t θ).hom ≫
    (derivedTriangle _ (specialBaseMap f t θ).hom.toRingHom _
      (specialScalars_baseMap f t θ)).app (specialComplex f D a').obj

/-- Paper: Complete Theorem II.3.5.2.2, p. 188, and Definition II.3.5.2.1, p. 187. The comparison
`C_{H_A,c}(X/Y) ⊗ᴸ_A A₀ → Rlim_{(W,Q)} Tot_b lim_r L/(r! H^{[r]})` commutes with the maps for `c → c'`, for
all arrows of base charts and all maps of the simplicial degrees `a`. -/
theorem reductionComparison_baseChange (t : C ⟶ D) (θ : a ⟶ a') :
    (totalDerivedExtensionScalars.{u, u, 0} (Ideal.Quotient.mk G.I)).functor.map
        (scalarBaseChange f N k t θ) ≫ reductionComparison f N k D a' =
      reductionComparison f N k C a ≫ specialScalarBaseChange f t θ :=
  squareTranspose_change _ _ _ _ _ _ _ _ _ _ (specialScalars_baseMap f t θ) _ _
    (specialRing_square f N k t θ) _ _ _ _
    (congrArg (fun z => z.hom) (complexReduction_baseChange f N k t θ))

end Masullo.PartII.Chapter3.EtaleMixed
