module

public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.DirectImage
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.FormalSite_Imports
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE
import StacksFrontier.Homology.Injectives.KInjective.FunctorialResolution

/-! Complete §III.4.2.4.3, pp. 323–324. The formal fibre and its completed deformation and crystalline complexes. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct

section SpecialFibreComparison

attribute [local instance] HasDerivedCategory.standard
open scoped Simplicial

/-! #### Scalar extension for the derived special fibre

For a square of coefficient rings we compare the two extensions after restriction
to the constant coefficients. On modules killed by the parameter the comparison
is invertible, by reduction to constant terms. This suffices on the homology of
the cone of multiplication by the parameter. -/

section DiscCoefficients

open ModuleCat

variable {A B R T : Type 1} [CommRing A] [CommRing B] [CommRing R] [CommRing T]

private def scalarUnit (f : A →+* B) (N : ModuleCat.{1} A) (x : N) :
    (extendScalars f).obj N :=
  (extendRestrictScalarsAdj.{1} f).unit.app N x

private theorem scalarUnit_add (f : A →+* B) (N : ModuleCat.{1} A) (x y : N) :
    scalarUnit f N (x + y) = scalarUnit f N x + scalarUnit f N y :=
  map_add ((extendRestrictScalarsAdj.{1} f).unit.app N).hom x y

private theorem scalarUnit_smul (f : A →+* B) (N : ModuleCat.{1} A) (r : A) (x : N) :
    scalarUnit f N (r • x) = f r • scalarUnit f N x :=
  map_smul ((extendRestrictScalarsAdj.{1} f).unit.app N).hom r x

private theorem scalarUnit_map (f : A →+* B) {N P : ModuleCat.{1} A} (u : N ⟶ P) (x : N) :
    (extendScalars f).map u (scalarUnit f N x) = scalarUnit f P (u x) :=
  (ConcreteCategory.congr_hom ((extendRestrictScalarsAdj.{1} f).unit.naturality u) x).symm

private theorem scalarUnit_ext {f : A →+* B} {N : ModuleCat.{1} A} {P : ModuleCat.{1} B}
    {u v : (extendScalars f).obj N ⟶ P}
    (h : ∀ x, u (scalarUnit f N x) = v (scalarUnit f N x)) : u = v := by
  apply (extendRestrictScalarsAdj.{1} f).homEquiv N P |>.injective
  exact ModuleCat.hom_ext (LinearMap.ext h)

private theorem scalarUnit_lift {f : A →+* B} {N : ModuleCat.{1} A} {P : ModuleCat.{1} B}
    (u : N ⟶ (restrictScalars f).obj P) (x : N) :
    ((extendRestrictScalarsAdj.{1} f).homEquiv N P).symm u (scalarUnit f N x) = u x :=
  ConcreteCategory.congr_hom (((extendRestrictScalarsAdj.{1} f).homEquiv N P).apply_symm_apply u) x

variable (i : A →+* R) (j : B →+* T) (f : A →+* B) (g : R →+* T)

private def discMapUnit (comm : ∀ a, g (i a) = j (f a)) (N : ModuleCat.{1} R) :
    (restrictScalars i).obj N ⟶
      (restrictScalars f).obj ((restrictScalars j).obj ((extendScalars g).obj N)) :=
  ModuleCat.ofHom (X := (restrictScalars i).obj N)
    (Y := (restrictScalars f).obj ((restrictScalars j).obj ((extendScalars g).obj N)))
    { toFun := scalarUnit g N
      map_add' := scalarUnit_add g N
      map_smul' := fun a x ↦
        (scalarUnit_smul g N (i a) x).trans
          (congrArg (fun t ↦ t • scalarUnit g N x) (comm a)) }

private def discMapComponent (comm : ∀ a, g (i a) = j (f a)) (N : ModuleCat.{1} R) :
    (extendScalars f).obj ((restrictScalars i).obj N) ⟶
      (restrictScalars j).obj ((extendScalars g).obj N) :=
  ((extendRestrictScalarsAdj.{1} f).homEquiv _ _).symm (discMapUnit i j f g comm N)

private theorem discMapComponent_unit (comm : ∀ a, g (i a) = j (f a)) (N : ModuleCat.{1} R)
    (x : (restrictScalars i).obj N) :
    discMapComponent i j f g comm N (scalarUnit f _ x) = scalarUnit g N x :=
  scalarUnit_lift (discMapUnit i j f g comm N) x

private def discComparison (comm : ∀ a, g (i a) = j (f a)) :
    restrictScalars.{1} i ⋙ extendScalars f ⟶ extendScalars g ⋙ restrictScalars j where
  app := discMapComponent i j f g comm
  naturality N P u := by
    apply scalarUnit_ext (f := f)
    intro x
    change discMapComponent i j f g comm P
      ((extendScalars f).map ((restrictScalars i).map u) (scalarUnit f _ x)) =
        (extendScalars g).map u (discMapComponent i j f g comm N (scalarUnit f _ x))
    rw [scalarUnit_map, discMapComponent_unit, discMapComponent_unit]
    exact (scalarUnit_map g u x).symm

private theorem smul_of_mod (i : A →+* R) (p : R →+* A) {t : R}
    (hd : ∀ r, t ∣ r - i (p r)) (N : ModuleCat.{1} R)
    (ht : ∀ x : N, t • x = 0) (r : R) (x : N) :
    r • x = i (p r) • x := by
  obtain ⟨y, hy⟩ := hd r
  rw [← sub_eq_zero, ← sub_smul, hy, mul_comm, mul_smul, ht, smul_zero]

private theorem extend_killed {N : ModuleCat.{1} R} {t : R} (ht : ∀ x : N, t • x = 0)
    (y : (extendScalars g).obj N) : g t • y = 0 := by
  have h : g t • 𝟙 ((extendScalars g).obj N) = 0 := by
    apply scalarUnit_ext
    intro x
    change g t • scalarUnit g N x = 0
    rw [← scalarUnit_smul, ht]
    exact map_zero ((extendRestrictScalarsAdj.{1} g).unit.app N).hom
  exact ConcreteCategory.congr_hom h y

private theorem restrictedUnit_ext (q : T →+* B) {t : R} (hd : ∀ r, g t ∣ r - j (q r))
    (N : ModuleCat.{1} R) (ht : ∀ x : N, t • x = 0)
    {P : ModuleCat.{1} B} {u v : (restrictScalars j).obj ((extendScalars g).obj N) ⟶ P}
    (h : ∀ x, u (scalarUnit g N x) = v (scalarUnit g N x)) : u = v := by
  let E := (extendScalars g).obj N
  let lift (w : (restrictScalars j).obj E ⟶ P) : E ⟶ (restrictScalars q).obj P :=
    ModuleCat.ofHom (X := E) (Y := (restrictScalars q).obj P)
      { toFun := fun x ↦ w x
        map_add' := fun x y ↦ map_add w.hom x y
        map_smul' := fun r x ↦
          (congrArg (fun z : E ↦ w z) (smul_of_mod j q hd E (extend_killed g ht) r x)).trans
            (w.hom.map_smul (q r) x) }
  have he : lift u = lift v := scalarUnit_ext h
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ ConcreteCategory.congr_hom he x)

-- Use p and q to let the two power series rings act via their constant terms.
-- The reverse map is determined by the scalar extension unit for f.
private theorem discComparison_iso (comm : ∀ a, g (i a) = j (f a))
    (p : R →+* A) (q : T →+* B) (comm' : ∀ r, q (g r) = f (p r))
    (hj : ∀ b, q (j b) = b) {t : R} (hd : ∀ r, t ∣ r - i (p r))
    (hd' : ∀ s, g t ∣ s - j (q s)) (N : ModuleCat.{1} R) (ht : ∀ x : N, t • x = 0) :
    IsIso ((discComparison i j f g comm).app N) := by
  let N₀ := (restrictScalars i).obj N
  let L := (extendScalars f).obj N₀
  let u : N ⟶ (restrictScalars g).obj ((restrictScalars q).obj L) :=
    ModuleCat.ofHom (X := N) (Y := (restrictScalars g).obj ((restrictScalars q).obj L))
      { toFun := fun x ↦ scalarUnit f N₀ x
        map_add' := fun x y ↦ scalarUnit_add f N₀ x y
        map_smul' := fun r x ↦ by
          rw [smul_of_mod i p hd N ht r x]
          exact (scalarUnit_smul f N₀ (p r) x).trans
            (congrArg (fun b ↦ b • scalarUnit f N₀ x) (comm' r).symm) }
  let l := ((extendRestrictScalarsAdj.{1} g).homEquiv _ _).symm u
  let v : (restrictScalars j).obj ((extendScalars g).obj N) ⟶ L :=
    ModuleCat.ofHom (X := (restrictScalars j).obj ((extendScalars g).obj N)) (Y := L)
      { toFun := fun x ↦ l x
        map_add' := fun x y ↦ map_add l.hom x y
        map_smul' := fun b x ↦ (map_smul l.hom (j b) x).trans
          (congrArg (fun a ↦ a • (show L from l x)) (hj b)) }
  refine ⟨v, ?_, ?_⟩
  · apply scalarUnit_ext (f := f)
    intro x
    change v (discMapComponent i j f g comm N (scalarUnit f N₀ x)) = scalarUnit f N₀ x
    rw [discMapComponent_unit]
    exact scalarUnit_lift u x
  · apply restrictedUnit_ext j g q hd' N ht
    intro x
    have hv : v (scalarUnit g N x) = scalarUnit f N₀ x := scalarUnit_lift u x
    change discMapComponent i j f g comm N (v (scalarUnit g N x)) = scalarUnit g N x
    rw [hv]
    exact discMapComponent_unit i j f g comm N x

end DiscCoefficients

section DiscReduction

private theorem ulift_sub_constant {A : Type} [CommRing A] (s : ULift.{1} (PowerSeries A)) :
    (ULift.up PowerSeries.X : ULift.{1} (PowerSeries A)) ∣
      s - uliftRingHom PowerSeries.C (uliftRingHom PowerSeries.constantCoeff s) := by
  have h : PowerSeries.X ∣ s.down - PowerSeries.C s.down.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  obtain ⟨y, hy⟩ := h
  exact ⟨ULift.up y, ULift.ext hy⟩

private theorem discComparison_powerSeries {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    let i := uliftRingHom (PowerSeries.C (R := A))
    let j := uliftRingHom (PowerSeries.C (R := B))
    let g := uliftRingHom (PowerSeries.map f)
    ∃ α : ModuleCat.restrictScalars.{1} i ⋙ ModuleCat.extendScalars (uliftRingHom f) ⟶
      ModuleCat.extendScalars g ⋙ ModuleCat.restrictScalars j,
      ∀ N : ModuleCat.{1} (ULift.{1} (PowerSeries A)),
        (∀ x : N, (ULift.up PowerSeries.X : ULift.{1} (PowerSeries A)) • x = 0) →
        IsIso (α.app N) := by
  intro i j g
  have h (a) : g (i a) = j (uliftRingHom f a) := ULift.ext (PowerSeries.map_C f a.down)
  let p := uliftRingHom (PowerSeries.constantCoeff (R := A))
  let q := uliftRingHom (PowerSeries.constantCoeff (R := B))
  have h' (r) : q (g r) = uliftRingHom f (p r) := by
    apply ULift.ext
    change PowerSeries.constantCoeff (PowerSeries.map f r.down) = f r.down.constantCoeff
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine ⟨discComparison i j (uliftRingHom f) g h, fun N ht ↦
    discComparison_iso i j _ g h p q h' (fun b ↦ ULift.ext (PowerSeries.constantCoeff_C b.down))
      ulift_sub_constant ?_ N ht⟩
  have hx : g (ULift.up PowerSeries.X) = ULift.up PowerSeries.X :=
    ULift.ext (PowerSeries.map_X f)
  rw [hx]
  exact ulift_sub_constant

end DiscReduction

section ConeHomology

open CochainComplex HomComplex

variable {A C D : Type*} [CommRing A] [Category* C] [Abelian C] [Linear A C]
  [Category* D] [Abelian D]

-- The off-diagonal identity in the cone null-homotopes multiplication by t.
private theorem parameter_kills_homology (t : A) (K : CochainComplex C ℤ) (n : ℤ) :
    t • 𝟙 ((mappingCone (t • 𝟙 K)).homology n) = 0 := by
  let φ : K ⟶ K := t • 𝟙 K
  let L := mappingCone φ
  have h : Homotopy (t • 𝟙 L) 0 := by
    refine mappingCone.descHomotopy φ _ _ 0 (mappingCone.inl φ) ?_ ?_
    · ext p
      simp [L, φ]
    · ext p
      simp [L, φ]
  have he := h.homologyMap_eq n
  have hs : (HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map (t • 𝟙 L) =
      t • 𝟙 (L.sc n) := by ext <;> rfl
  rw [HomologicalComplex.homologyMap_zero, HomologicalComplex.homologyMap, hs,
    ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id] at he
  exact he

private theorem quasiIso_on_cone {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (a : F ⟶ G) (t : A) (ha : ∀ N, t • 𝟙 N = 0 → IsIso (a.app N)) (K : CochainComplex C ℤ) :
    QuasiIso ((NatTrans.mapHomologicalComplex a (.up ℤ)).app (mappingCone (t • 𝟙 K))) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  let L := mappingCone (t • 𝟙 K)
  have h : IsIso (a.app (L.sc n).homology) := ha _ (parameter_kills_homology t K n)
  rw [NatTrans.app_homology] at h
  change IsIso (ShortComplex.homologyMap ((L.sc n).mapNatTrans a))
  simpa using h

end ConeHomology

section SiteRestriction

open ModuleCat

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

private local instance coextendRightAdj (f : A →+* B) :
    (coextendScalars.{1,1,1} (uliftRingHom f)).IsRightAdjoint :=
  (restrictCoextendScalarsAdj.{1} (uliftRingHom f)).isRightAdjoint

private def restrictionLeftAdj (Y : Scheme.{0}) :
    sheafRestrictScalars (X := Y) f ⊣
      sheafCompose Y.smallEtaleTopology (coextendScalars.{1,1,1} (uliftRingHom f)) := by
  rw [sheafRestrictScalars_def]
  let J := Y.smallEtaleTopology
  let U := restrictScalars.{1} (uliftRingHom f)
  let adj := restrictCoextendScalarsAdj.{1} (uliftRingHom f)
  let e : sheafCompose J U ≅ Sheaf.composeAndSheafify J U :=
    Functor.isoWhiskerLeft (sheafCompose J U) (sheafificationNatIso J _) ≪≫ Iso.refl _
  exact (Sheaf.adjunction J adj).ofNatIsoLeft e.symm

private theorem restrictionExact (Y : Scheme.{0}) :
    PreservesFiniteLimits (sheafRestrictScalars (X := Y) f) ∧
      PreservesFiniteColimits (sheafRestrictScalars (X := Y) f) := by
  have := (restrictionLeftAdj f Y).isLeftAdjoint
  refine ⟨?_, inferInstance⟩
  rw [sheafRestrictScalars_def]
  have := (Sheaf.adjunction Y.smallEtaleTopology
    (extendRestrictScalarsAdj.{1} (uliftRingHom f))).isRightAdjoint
  infer_instance

-- On the right adjoints, composition with coextension of scalars commutes
-- definitionally with precomposition along the base-change functor.
private def pullbackRestriction {Y Z : Scheme.{0}} (k : Z ⟶ Y) :
    let bc := Stacks.EtaleCohomology.smallEtaleBaseChange k
    let L (R : Type) [CommRing R] :=
      Functor.sheafPullbackConstruction.sheafPullback bc (ModuleCat.{1} (ULift.{1} R))
        Y.smallEtaleTopology Z.smallEtaleTopology
    sheafRestrictScalars (X := Y) f ⋙ L A ≅ L B ⋙ sheafRestrictScalars (X := Z) f := by
  intro bc L
  let adj (R : Type) [CommRing R] :=
    Functor.sheafPullbackConstruction.sheafAdjunctionContinuous bc (ModuleCat.{1} (ULift.{1} R))
      Y.smallEtaleTopology Z.smallEtaleTopology
  exact Adjunction.leftAdjointUniq ((restrictionLeftAdj f Y).comp (adj A))
    ((adj B).comp (restrictionLeftAdj f Z))

end SiteRestriction

section SheafDisc

open ModuleCat

variable {A B : Type} [CommRing A] [CommRing B] (Y : Scheme.{0}) (f : A →+* B)

private theorem sheafDiscComparison :
    let i := PowerSeries.C (R := A)
    let j := PowerSeries.C (R := B)
    let g := PowerSeries.map f
    ∃ a : sheafRestrictScalars (X := Y) i ⋙ sheafExtendScalars f ⟶
      sheafExtendScalars g ⋙ sheafRestrictScalars j,
      ∀ N, (ULift.up (PowerSeries.X : PowerSeries A)) • 𝟙 N = 0 → IsIso (a.app N) := by
  intro i j g
  rw [sheafRestrictScalars_def, sheafRestrictScalars_def, sheafExtendScalars_def,
    sheafExtendScalars_def]
  let J := Y.smallEtaleTopology
  let W := restrictScalars.{1} (uliftRingHom j)
  let G := extendScalars.{1,1,1} (uliftRingHom g)
  obtain ⟨α, hα⟩ := discComparison_powerSeries f
  let T := sheafToPresheaf J (ModuleCat.{1} (ULift.{1} (PowerSeries A)))
  let a := Functor.whiskerLeft T ((Functor.whiskeringRight Y.Etaleᵒᵖ _ _).map α)
  have : W.IsLeftAdjoint := (restrictCoextendScalarsAdj.{1} (uliftRingHom j)).isLeftAdjoint
  let e := sheafComposeNatIso J W (sheafificationAdjunction J _) (sheafificationAdjunction J _)
  let b := Functor.isoWhiskerLeft (T ⋙ (Functor.whiskeringRight _ _ _).obj G) e
  let P := presheafToSheaf J (ModuleCat.{1} (ULift.{1} B))
  refine ⟨Functor.whiskerRight a P ≫ b.hom, ?_⟩
  intro N hN
  have ha : IsIso (a.app N) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro V
    apply hα (N.obj.obj V)
    intro x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg
      (fun k ↦ T.map k) hN) V) x
  change IsIso (P.map (a.app N) ≫ b.hom.app N)
  infer_instance

end SheafDisc

section ParameterChange

open CochainComplex DerivedCategory

-- The right adjoint restricts along the coefficient map.
private theorem leftAdjoint_scalar {A B C D : Type*} [CommRing A] [CommRing B]
    [Category* C] [Category* D] [Abelian C] [Abelian D] [Linear A C] [Linear B D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (r : A) (s : B)
    (hs : ∀ Y, G.map (s • 𝟙 Y) = r • 𝟙 (G.obj Y)) (N : C) :
    F.map (r • 𝟙 N) = s • 𝟙 (F.obj N) := by
  apply (adj.homEquiv N (F.obj N)).injective
  have hn := adj.homEquiv_naturality_left (r • 𝟙 N) (𝟙 (F.obj N))
  rw [Category.comp_id, Linear.smul_comp, Category.id_comp] at hn
  rw [hn, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hs,
    G.map_id, Linear.comp_smul]

private theorem change_scalar {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {Y Z : Scheme.{0}} (k : Z ⟶ Y) (r : ULift.{1} A) :
    let bc := Stacks.EtaleCohomology.smallEtaleBaseChange k
    let G := sheafExtendScalars (X := Y) f ⋙
      Functor.sheafPullbackConstruction.sheafPullback bc (ModuleCat.{1} (ULift.{1} B))
        Y.smallEtaleTopology Z.smallEtaleTopology
    ∀ N, G.map (r • 𝟙 N) = uliftRingHom f r • 𝟙 (G.obj N) := by
  rw [sheafExtendScalars_def]
  intro bc G
  let e := (Sheaf.adjunction Y.smallEtaleTopology
    (ModuleCat.extendRestrictScalarsAdj.{1} (uliftRingHom f))).comp
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous bc (ModuleCat.{1} (ULift.{1} B))
        Y.smallEtaleTopology Z.smallEtaleTopology)
  exact leftAdjoint_scalar e r (uliftRingHom f r) (fun _ ↦ rfl)

variable {A B C D E T : Type*} [CommRing A] [CommRing B]
  [Category* C] [Category* D] [Category* E] [Category* T]
  [Abelian C] [Abelian D] [Abelian E] [Abelian T] [Linear A C] [Linear B D]

private theorem parameterChange (G : C ⥤ D) (G₀ : E ⥤ T) (U : C ⥤ E) (W : D ⥤ T)
    [G.Additive] [G₀.Additive] [U.Additive] [W.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits G₀] [PreservesFiniteColimits G₀]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D]
    (r : A) (s : B) (hs : ∀ N, G.map (r • 𝟙 N) = s • 𝟙 (G.obj N))
    (a : U ⋙ G₀ ⟶ G ⋙ W) (ha : ∀ N, r • 𝟙 N = 0 → IsIso (a.app N))
    (K : CochainComplex C ℤ) :
    Nonempty (Q.obj ((G₀.mapHomologicalComplex (.up ℤ)).obj
      ((U.mapHomologicalComplex (.up ℤ)).obj (derivedElemStage r K 0))) ≅
        Q.obj ((W.mapHomologicalComplex (.up ℤ)).obj
          (derivedElemStage s ((G.mapHomologicalComplex (.up ℤ)).obj K) 0))) := by
  let L := G.mapHomologicalComplex (.up ℤ)
  have h : L.map (r • 𝟙 K) = s • 𝟙 (L.obj K) := by
    apply HomologicalComplex.hom_ext
    intro i
    exact hs (K.X i)
  have := quasiIso_on_cone a r ha K
  let e : L.obj (mappingCone (r • 𝟙 K)) ≅ mappingCone (s • 𝟙 (L.obj K)) :=
    mappingCone.mapHomologicalComplexIso _ G ≪≫
      eqToIso (congrArg (fun u : L.obj K ⟶ L.obj K ↦ mappingCone u) h)
  simp only [derivedElemStage, Nat.zero_add, pow_one]
  exact ⟨asIso (Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app
    (mappingCone (r • 𝟙 K)))) ≪≫ Q.mapIso ((W.mapHomologicalComplex (.up ℤ)).mapIso e)⟩

end ParameterChange

/-! #### Realizing the Adams and special Čech complexes on the affine étale basis

We use the same coordinate rings and restriction maps for both complexes.
After extending by zero and sheafifying, the short exact sequence on the basis
identifies the special Čech complex with the derived reduction of the Adams complex. -/

section BasisSheafification

variable (Y : Scheme.{0}) (A : Type) [CommRing A]

private def basisRestriction :
    Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} A)) ⥤
      Sheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{1} (ULift.{1} A)) :=
  (Scheme.AffineEtale.Spec Y).sheafPushforwardContinuous _ _ _

private local instance basisEquivalence : (basisRestriction Y A).IsEquivalence := by
  let T := Scheme.AffineEtale.Spec Y
  let J := Scheme.AffineEtale.topology Y
  let V := ModuleCat.{1} (ULift.{1} A)
  have : T.IsOneHypercoverDense.{0} J Y.smallEtaleTopology := inferInstanceAs
    ((Scheme.AffineEtale.Spec Y).IsOneHypercoverDense.{0}
      (Scheme.AffineEtale.topology Y) Y.smallEtaleTopology)
  have : HasLimitsOfSize.{0, 0} V := hasLimitsOfSizeShrink.{0, 0, 1, 1} _
  exact Functor.isEquivalence_of_isOneHypercoverDense.{0} T J _ V

private def basisSheafify :
    (Y.AffineEtaleᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} A)) ⥤
      Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} A)) :=
  presheafToSheaf (Scheme.AffineEtale.topology Y) _ ⋙ (basisRestriction Y A).inv

private def basisAdj : basisSheafify Y A ⊣ basisRestriction Y A ⋙
    sheafToPresheaf (Scheme.AffineEtale.topology Y) _ :=
  (sheafificationAdjunction _ _).comp (basisRestriction Y A).asEquivalence.symm.toAdjunction

private def chartSheafify :
    (Y.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A) ⥤
      Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} A)) :=
  (Functor.whiskeringRight _ _ _).obj (moduleCatLift A) ⋙ basisSheafify Y A

private local instance chartSheafifyLimits : PreservesFiniteLimits (chartSheafify Y A) := by
  delta chartSheafify basisSheafify
  constructor
  intro K _ _
  infer_instance

private local instance chartSheafifyColimits : PreservesFiniteColimits (chartSheafify Y A) := by
  have := (basisAdj Y A).isLeftAdjoint
  delta chartSheafify
  constructor
  intro K _ _
  infer_instance

private local instance chartSheafifyAdditive : (chartSheafify Y A).Additive :=
  Functor.additive_of_preserves_binary_products _

private theorem chartSheafify_scalar (a : A) (N : Y.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A) :
    (chartSheafify Y A).map (a • 𝟙 N) = ULift.up a • 𝟙 ((chartSheafify Y A).obj N) := by
  let L := (Functor.whiskeringRight Y.AffineEtaleᵒᵖ _ _).obj (moduleCatLift A)
  have h : L.map (a • 𝟙 N) = ULift.up.{1} a • 𝟙 (L.obj N) := by
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    rfl
  exact (congrArg (basisSheafify Y A).map h).trans
    (leftAdjoint_scalar (basisAdj Y A) (ULift.up a) (ULift.up a) (fun _ ↦ rfl) _)

private def basisRestrictionIso {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) :
    basisSheafify Y T ⋙ sheafRestrictScalars f ≅
      (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars.{1} (uliftRingHom f)) ⋙
        basisSheafify Y R :=
  Adjunction.leftAdjointUniq ((basisAdj Y T).comp (restrictionLeftAdj f Y))
    (((ModuleCat.restrictCoextendScalarsAdj.{1} (uliftRingHom f)).whiskerRight
      Y.AffineEtaleᵒᵖ).comp (basisAdj Y R))

private def liftedSplit {R T : Type} [CommRing R] [CommRing T] (i : R →+* T) (p : T →+* R)
    (h : ∀ a, p (i a) = a) :
    ModuleCat.restrictScalars.{0} p ⋙ moduleCatLift T ⋙
      ModuleCat.restrictScalars (uliftRingHom i) ≅ moduleCatLift R := by
  let e : ModuleCat.restrictScalars.{0} p ⋙ moduleCatLift T ≅
      moduleCatLift R ⋙ ModuleCat.restrictScalars.{1} (uliftRingHom p) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  have he : (uliftRingHom p).comp (uliftRingHom i) = RingHom.id (ULift.{1} R) :=
    RingHom.ext fun x ↦ congrArg ULift.up (h x.down)
  let u : ModuleCat.restrictScalars.{1} (uliftRingHom p) ⋙
      ModuleCat.restrictScalars (uliftRingHom i) ≅ 𝟭 _ :=
    (ModuleCat.restrictScalarsComp' _ _ _ rfl).symm ≪≫ ModuleCat.restrictScalarsId' _ he
  exact Functor.isoWhiskerRight e (ModuleCat.restrictScalars (uliftRingHom i)) ≪≫
    Functor.isoWhiskerLeft (moduleCatLift R) u

private def chartRestrictionIso {R T : Type} [CommRing R] [CommRing T] (i : R →+* T) (p : T →+* R)
    (h : ∀ a, p (i a) = a) :
    (Functor.whiskeringRight Y.AffineEtaleᵒᵖ _ _).obj (ModuleCat.restrictScalars.{0} p) ⋙
      chartSheafify Y T ⋙ sheafRestrictScalars i ≅ chartSheafify Y R := by
  let F := (Functor.whiskeringRight Y.AffineEtaleᵒᵖ _ _).obj
    (ModuleCat.restrictScalars.{0} p ⋙ moduleCatLift T)
  let e := (Functor.whiskeringRight Y.AffineEtaleᵒᵖ _ _).mapIso (liftedSplit i p h)
  exact Functor.isoWhiskerLeft F (basisRestrictionIso Y i) ≪≫
    Functor.isoWhiskerRight e (basisSheafify Y R)

end BasisSheafification

section ChartRegularity

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
local notation "S" => PowerSeries (𝓞 H)

-- As for vertex_surjective in DeformedDeRham, lift a polynomial in the
-- generators by taking its coefficients to constant series.
private theorem chartPresentation_surjective (R : (smoothBAlgebras H).FullSubcategory)
    (W : Finset R.obj) (hW : Algebra.adjoin (𝓞 H) (W : Set R.obj) = ⊤) (a : SimplexCategory) :
    Function.Surjective (presentationMap H (fun p : Fin (a.len + 1) × W ↦ p.2.val)) := by
  let u : Fin (a.len + 1) × W → R.obj := fun p ↦ p.2.val
  have hgen : Algebra.adjoin (𝓞 H) (Set.range u) = ⊤ := by
    have hr : Set.range u = (W : Set R.obj) :=
      Set.ext fun z ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2.property,
        fun hz ↦ ⟨(0, ⟨z, hz⟩), rfl⟩⟩
    rw [hr]
    exact hW
  intro y
  have hy : y ∈ (⊤ : Subalgebra (𝓞 H) R.obj) := trivial
  rw [← hgen, Algebra.adjoin_range_eq_range_aeval] at hy
  obtain ⟨p, hp⟩ := hy
  refine ⟨MvPolynomial.map PowerSeries.C p, ?_⟩
  rw [← hp, presentationMap, MvPolynomial.eval₂Hom_map_hom]
  simp only [MvPolynomial.coe_eval₂Hom]
  have hc : ((algebraMap (𝓞 H) R.obj).comp PowerSeries.constantCoeff).comp
      (PowerSeries.C (R := 𝓞 H)) = algebraMap (𝓞 H) R.obj := by
    ext b
    simp only [RingHom.comp_apply, PowerSeries.constantCoeff_C]
  rw [hc]
  rfl

private theorem adamsChart_regular (R : (smoothBAlgebras H).FullSubcategory) (n : ℕ) :
    IsSMulRegular (((adamsComplexFunctor M).obj R.obj).X n) (PowerSeries.X : S) := by
  classical
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} S)).obj ⦋n⦌
  let D := adamsCosimplicialDiagram M R.obj ⋙ ev
  -- Adjoining a fixed generating set gives a final functor, so regularity
  -- only needs to be checked at surjective presentations.
  have : Algebra.Smooth (𝓞 H) R.obj := R.property
  obtain ⟨V, hV⟩ := (inferInstance : Algebra.FiniteType (𝓞 H) R.obj).out
  let J : Finset R.obj ⥤ Finset R.obj :=
    (show Monotone (fun U : Finset R.obj ↦ V ∪ U) from fun _ _ h ↦ sup_le_sup_left h V).functor
  have : J.Final := J.final_of_exists_of_isFiltered
    (fun U ↦ ⟨U, ⟨homOfLE (show U ⊆ V ∪ U from Finset.subset_union_right)⟩⟩)
    (fun {_ U} _ _ ↦ ⟨U, 𝟙 U, Subsingleton.elim _ _⟩)
  let ic := preservesColimitIso ev (adamsCosimplicialDiagram M R.obj) ≪≫
    (Functor.Final.colimitIso J D).symm
  have hC : ((adamsComplexFunctor M).obj R.obj).X n =
      ModuleCat.of S (ev.obj (colimit (adamsCosimplicialDiagram M R.obj))) := by
    rw [adamsComplexFunctor_obj, adamsCosimplicialFunctor_obj]
    rfl
  rw [hC]
  have hr : IsSMulRegular (↑(colimit (J ⋙ D) : CommAlgCat.{0} S)) (PowerSeries.X : S) := by
    apply LubinTateRegularity.filteredColimit_regular
    intro U
    let W := V ∪ U
    have hW : Algebra.adjoin (𝓞 H) (W : Set R.obj) = ⊤ :=
      top_unique (hV.symm.trans_le (Algebra.adjoin_mono (show V ⊆ W from Finset.subset_union_left)))
    have hu := chartPresentation_surjective R W hW ⦋n⦌
    have hw := congrArg (fun X ↦ X.obj ⦋n⦌) (adamsCosimplicialDiagram_obj M R.obj W)
    exact (congrArg (fun X : CommAlgCat S ↦ IsSMulRegular X (PowerSeries.X : S))
      (hw.trans (adamsCosimplicial_obj M R.obj W ⦋n⦌))).mpr
        (h_isSMulRegular_completions M R.property _ hu).2.1
  intro x y exy
  apply (ConcreteCategory.bijective_of_isIso ic.hom).1
  exact hr ((ic.hom.hom.toLinearMap.map_smul _ x).symm.trans
    ((congrArg ic.hom.hom exy).trans (ic.hom.hom.toLinearMap.map_smul _ y)))

end ChartRegularity

section AffineSequence

open ModuleCat

-- As in DeformedDeRham_Reduction, tensor the principal ideal presentation.
private theorem disc_principal_unit {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (r : A)
    (hk : ∀ x : A, φ x = 0 ↔ r ∣ x) (hs : Function.Surjective φ) (N : ModuleCat.{0} A) :
    let η := (ModuleCat.extendRestrictScalarsAdj.{0} φ).unit.app N
    Function.Exact (fun x : N ↦ r • x) η ∧ Function.Surjective η := by
  intro η
  let : Algebra A B := φ.toAlgebra
  let p := Algebra.linearMap A B
  let m := r • (LinearMap.id : A →ₗ[A] A)
  have hm : Function.Exact m p := fun x ↦ (hk x).trans
    ⟨fun ⟨y, h⟩ ↦ ⟨y, h.symm⟩, fun ⟨y, h⟩ ↦ ⟨y, h.symm⟩⟩
  have he := _root_.rTensor_exact N hm (show Function.Surjective p from hs)
  dsimp only [m] at he
  rw [LinearMap.rTensor_smul, LinearMap.rTensor_id] at he
  let e := TensorProduct.lid A N
  have hη (x : N) : p.rTensor N (e.symm x) = (η x : B ⊗[A] N) := by
    rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul]
    have hp : p 1 = 1 := map_one φ
    rw [hp]
    rfl
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · constructor
    · intro hx
      obtain ⟨z, hz⟩ := (he (e.symm x)).mp ((hη x).trans hx)
      exact ⟨e z, (map_smul e r z).symm.trans ((congrArg e hz).trans (e.apply_symm_apply x))⟩
    · rintro ⟨z, rfl⟩
      exact (hη _).symm.trans ((he _).mpr ⟨e.symm z, (map_smul e.symm r z).symm⟩)
  · obtain ⟨z, hz⟩ := LinearMap.rTensor_surjective N (show Function.Surjective p from hs) y
    exact ⟨e z, (hη _).symm.trans ((congrArg (p.rTensor N) (e.symm_apply_apply z)).trans hz)⟩

variable {A B : Type} [CommRing A] [CommRing B] {D : Type 1} [Category.{0} D]

private theorem presheafReduction (f : A →+* B) (r : A)
    (hk : ∀ x : A, f x = 0 ↔ r ∣ x) (hs : Function.Surjective f)
    (K : CochainComplex (Dᵒᵖ ⥤ ModuleCat.{0} A) ℕ)
    (hK : ∀ n d, IsSMulRegular ((K.X n).obj d) r) :
    let U := (Functor.whiskeringRight Dᵒᵖ _ _).obj (restrictScalars.{0} f)
    let E := (Functor.whiskeringRight Dᵒᵖ _ _).obj (extendScalars.{0,0,0} f)
    ∃ (p : K ⟶ (U.mapHomologicalComplex (.up ℕ)).obj ((E.mapHomologicalComplex (.up ℕ)).obj K))
      (hp : (r • 𝟙 K) ≫ p = 0), (ShortComplex.mk _ _ hp).ShortExact := by
  intro U E
  let η := (extendRestrictScalarsAdj.{0} f).unit
  let p : K ⟶ (U.mapHomologicalComplex (.up ℕ)).obj ((E.mapHomologicalComplex (.up ℕ)).obj K) :=
    { f := fun n ↦ Functor.whiskerLeft (K.X n) η
      comm' := fun i j _ ↦ NatTrans.ext (funext fun d ↦ (η.naturality ((K.d i j).app d)).symm) }
  have hp : (r • 𝟙 K) ≫ p = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    apply NatTrans.ext
    funext d
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((disc_principal_unit f r hk hs ((K.X n).obj d)).1 _).2 ⟨x, rfl⟩
  refine ⟨p, hp, HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ShortComplex.shortExact_of_app _ fun d ↦ ?_⟩
  have he := disc_principal_unit f r hk hs ((K.X n).obj d)
  exact ModuleCat.shortComplex_shortExact _ he.1 (hK n d) he.2

end AffineSequence

section AdamsReduction

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
local notation "S" => PowerSeries (𝓞 H)

private def chartComplexIso {D : Type 1} [Category.{0} D] {A : Type} [CommRing A]
    (C : Dᵒᵖ ⥤ (smoothBAlgebras H).FullSubcategory)
    {U V : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} A) ℕ}
    (e : U ≅ V) :
    chartComplex C U ≅ chartComplex C V :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦
    Functor.isoWhiskerLeft C (Functor.isoWhiskerRight e (HomologicalComplex.eval _ _ n)))
    (fun i j _ ↦ NatTrans.ext (funext fun d ↦ (e.hom.app (C.obj d)).comm i j))

-- The functorial cochain comparison in Theorem III.4.2.2.1 identifies the
-- cokernel on the entire basis, including its restriction maps.
private theorem adamsChart_shortExact {D : Type 1} [Category.{0} D]
    (C : Dᵒᵖ ⥤ (smoothBAlgebras H).FullSubcategory) :
    let U := (Functor.whiskeringRight Dᵒᵖ _ _).obj
      (ModuleCat.restrictScalars.{0} (PowerSeries.constantCoeff (R := 𝓞 H)))
    let K := chartComplex C ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M)
    let L := chartComplex C ((smoothBAlgebras H).ι ⋙ specialCechFunctor M)
    ∃ (p : K ⟶ (U.mapHomologicalComplex (.up ℕ)).obj L)
      (hp : ((PowerSeries.X : S) • 𝟙 K) ≫ p = 0), (ShortComplex.mk _ _ hp).ShortExact := by
  intro U K L
  let f := PowerSeries.constantCoeff (R := 𝓞 H)
  let E := (Functor.whiskeringRight Dᵒᵖ _ _).obj (ModuleCat.extendScalars.{0,0,0} f)
  obtain ⟨e, _⟩ := adamsComplex_specialFibre_comparison M
  let i : (E.mapHomologicalComplex (.up ℕ)).obj K ≅ L := chartComplexIso C e
  let j := (U.mapHomologicalComplex (.up ℕ)).mapIso i
  obtain ⟨p, hp, h⟩ := presheafReduction f PowerSeries.X (fun _ ↦ PowerSeries.X_dvd_iff.symm)
    PowerSeries.constantCoeff_surj K (fun n d ↦ adamsChart_regular M (C.obj d) n)
  refine ⟨p ≫ j.hom, by rw [← Category.assoc, hp, zero_comp], ?_⟩
  refine ShortComplex.shortExact_of_iso ?_ h
  exact ShortComplex.isoMk (Iso.refl K) (Iso.refl K) j (by simp) (by simp)

end AdamsReduction

section ChartTransfer

open CochainComplex DerivedCategory

variable {R T C D B E : Type*} [CommRing R] [CommRing T]
  [Category* C] [Category* D] [Category* B] [Category* E]
  [Abelian C] [Abelian D] [Abelian B] [Abelian E] [Linear R C] [Linear T D]

private theorem extendParameter (K : CochainComplex C ℕ) (r : R) :
    HomologicalComplex.extendMap (r • 𝟙 K) ComplexShape.embeddingUpNat =
      r • 𝟙 (K.extend ComplexShape.embeddingUpNat) := by
  let e := ComplexShape.embeddingUpNat
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : ∃ j, e.f j = i
  · obtain ⟨j, hj⟩ := hi
    rw [HomologicalComplex.extendMap_f _ e hj, HomologicalComplex.smul_f_apply,
      HomologicalComplex.id_f, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
  · exact (K.isZero_extend_X e i (fun j h ↦ hi ⟨j, h⟩)).eq_of_src _ _

-- Extension by zero and exact realization preserve the short exact sequence.
-- Use its canonical projection from the cone to the cokernel.
private theorem realizeSequence [HasProductsOfShape ℕ D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (r : R) (s : T) (hf : ∀ N, F.map (r • 𝟙 N) = s • 𝟙 (F.obj N))
    {K L : CochainComplex C ℕ} {p : K ⟶ L} {hp : (r • 𝟙 K) ≫ p = 0}
    (h : (ShortComplex.mk _ _ hp).ShortExact) :
    let J := ComplexShape.embeddingUpNat.extendFunctor _ ⋙ F.mapHomologicalComplex (.up ℤ)
    Nonempty (Q.obj (J.obj L) ≅ Q.obj (derivedElemStage s (J.obj K) 0)) := by
  intro J
  let e := ComplexShape.embeddingUpNat
  let A := F.mapHomologicalComplex (.up ℤ)
  let φ := A.map (HomologicalComplex.extendMap (r • 𝟙 K) e)
  have he : φ = s ^ (0 + 1 : ℕ) • 𝟙 (J.obj K) := by
    dsimp only [φ, e]
    rw [extendParameter, Nat.zero_add, pow_one]
    apply HomologicalComplex.hom_ext
    intro i
    exact hf ((K.extend e).X i)
  have ht := (e.shortExact_map_extendFunctor h).map_of_exact A
  have := mappingCone.quasiIso_descShortComplex ht
  let i : mappingCone φ ≅ derivedElemStage s (J.obj K) 0 :=
    eqToIso (congrArg (fun u : J.obj K ⟶ J.obj K ↦ mappingCone u) he)
  let S' := ((ShortComplex.mk _ _ hp).map (e.extendFunctor C)).map A
  exact ⟨(asIso (Q.map (mappingCone.descShortComplex S'))).symm ≪≫ Q.mapIso i⟩

private theorem realizeRestriction [HasProductsOfShape ℕ D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (F₀ : B ⥤ E) [F₀.Additive] (U : B ⥤ C) [U.Additive]
    (V : D ⥤ E) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (i : U ⋙ F ⋙ V ≅ F₀)
    (r : R) (s : T) (hf : ∀ N, F.map (r • 𝟙 N) = s • 𝟙 (F.obj N))
    {K : CochainComplex C ℕ} {L : CochainComplex B ℕ}
    {p : K ⟶ (U.mapHomologicalComplex (.up ℕ)).obj L} {hp : (r • 𝟙 K) ≫ p = 0}
    (h : (ShortComplex.mk _ _ hp).ShortExact) :
    let I := ComplexShape.embeddingUpNat.extendFunctor _ ⋙ F₀.mapHomologicalComplex (.up ℤ)
    let J := ComplexShape.embeddingUpNat.extendFunctor _ ⋙ F.mapHomologicalComplex (.up ℤ)
    Nonempty (Q.obj (I.obj L) ≅ Q.obj ((V.mapHomologicalComplex (.up ℤ)).obj
      (derivedElemStage s (J.obj K) 0))) := by
  intro I J
  obtain ⟨a⟩ := realizeSequence F r s hf h
  let W := V.mapHomologicalComplex (.up ℤ)
  let e := ComplexShape.embeddingUpNat
  let b : W.obj (J.obj ((U.mapHomologicalComplex (.up ℕ)).obj L)) ≅ I.obj L :=
    ((F ⋙ V).mapHomologicalComplex (.up ℤ)).mapIso
        (HomologicalComplex.mapHomologicalComplexExtendIso U L e) ≪≫
      (NatIso.mapHomologicalComplex i (.up ℤ)).app (L.extend e)
  exact ⟨Q.mapIso b.symm ≪≫ (V.mapDerivedCategoryFactors.app _).symm ≪≫
    V.mapDerivedCategory.mapIso a ≪≫ V.mapDerivedCategoryFactors.app _⟩

end ChartTransfer

section SiteChartModels

open DerivedCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
local notation "S" => PowerSeries (𝓞 H)

attribute [local instance] chartSheafifyLimits chartSheafifyColimits chartSheafifyAdditive

-- The first witness in the spec has prescribed coordinate rings and maps on arrows.
-- Extract it with zero coefficients so it is independent of both complexes.
open ZeroObject in
private def formalChartAlgebras (X : (smoothBSchemes H).FullSubcategory) :
    X.obj.left.AffineEtaleᵒᵖ ⥤ (smoothBAlgebras H).FullSubcategory :=
  (etaleHypercohomology_spec (Λ := 𝓞 H) X 0).choose

private def formalChartModel (X : (smoothBSchemes H).FullSubcategory)
    {A : Type} [CommRing A] (P : CommAlgCat.{0} (𝓞 H) ⥤ CochainComplex (ModuleCat.{0} A) ℕ) :
    CochainComplex (Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} A))) ℤ :=
  ((chartSheafify X.obj.left A).mapHomologicalComplex (.up ℤ)).obj
    ((chartComplex (formalChartAlgebras X) ((smoothBAlgebras H).ι ⋙ P)).extend
      ComplexShape.embeddingUpNat)

private theorem formalChartModel_reduction (X : (smoothBSchemes H).FullSubcategory) :
    let U := sheafRestrictScalars (X := X.obj.left) (PowerSeries.C (R := 𝓞 H))
    Nonempty (Q.obj (formalChartModel X (specialCechFunctor M)) ≅
      Q.obj ((U.mapHomologicalComplex (.up ℤ)).obj
        (derivedElemStage (ULift.up (PowerSeries.X : S))
          (formalChartModel X (adamsComplexFunctor M)) 0))) := by
  intro U
  let Y := X.obj.left
  let R := (Functor.whiskeringRight Y.AffineEtaleᵒᵖ _ _).obj
    (ModuleCat.restrictScalars.{0} (PowerSeries.constantCoeff (R := 𝓞 H)))
  obtain ⟨hl, hc⟩ := restrictionExact (PowerSeries.C (R := 𝓞 H)) Y
  obtain ⟨_, _, h⟩ := adamsChart_shortExact M (formalChartAlgebras X)
  exact realizeRestriction (chartSheafify Y S) (chartSheafify Y (𝓞 H)) R U
    (chartRestrictionIso Y _ _ PowerSeries.constantCoeff_C) PowerSeries.X
    (ULift.up (PowerSeries.X : S)) (chartSheafify_scalar Y S PowerSeries.X) h

open DeformationPresentations

open ZeroObject in
private theorem formalChartAlgebras_eq (X : (smoothBSchemes H).FullSubcategory) :
    formalChartAlgebras X = affineAlgebras X := by
  obtain ⟨_, _, _, _, hobj, hmap, _⟩ := (etaleHypercohomology_spec (Λ := 𝓞 H) X 0).choose_spec
  have h (U : X.obj.left.AffineEtaleᵒᵖ) :
      (formalChartAlgebras X).obj U = (affineAlgebras X).obj U :=
    ObjectProperty.FullSubcategory.ext (hobj U.unop)
  refine CategoryTheory.Functor.ext h ?_
  intro U V a
  let G := (smoothBAlgebras H).ι ⋙ forget₂ (CommAlgCat.{0} (𝓞 H)) CommRingCat
  apply G.map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact hmap a

/-- Sheafification of a presheaf complex can be computed on the affine basis.
The comparison on this basis is made before extension by zero and sheafification. -/
private theorem formalChartModel_of_affine_presheaf
    (X : (smoothBSchemes H).FullSubcategory)
    {A : Type} [CommRing A] (P : CommAlgCat.{0} (𝓞 H) ⥤ CochainComplex (ModuleCat.{0} A) ℕ)
    (K : CochainComplex (Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} A))) ℕ)
    (L : CochainComplex (X.obj.left.Etaleᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} A)) ℕ) :
    let R := (Functor.whiskeringLeft _ _ (ModuleCat.{1} (ULift.{1} A))).obj
      (Scheme.AffineEtale.Spec X.obj.left).op
    let E := (Functor.whiskeringRight X.obj.left.AffineEtaleᵒᵖ _ _).obj (moduleCatLift A)
    let Z := chartComplex (affineAlgebras X) ((smoothBAlgebras H).ι ⋙ P)
    let D := presheafToSheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} A))
    let j := ComplexShape.embeddingUpNat
    (K ≅ (D.mapHomologicalComplex (.up ℕ)).obj L) →
    (Q.obj (((R.mapHomologicalComplex (.up ℕ)).obj L).extend j) ≅
      Q.obj (((E.mapHomologicalComplex (.up ℕ)).obj Z).extend j)) →
    Nonempty (Q.obj (K.extend j) ≅ Q.obj (formalChartModel X P)) := by
  intro R E Z D j k e
  let Y := X.obj.left
  let B := basisSheafify Y A
  let T := Scheme.AffineEtale.Spec Y
  let J := Scheme.AffineEtale.topology Y
  let V := ModuleCat.{1} (ULift.{1} A)
  have : (T.sheafPushforwardContinuous V J Y.smallEtaleTopology).IsEquivalence :=
    basisEquivalence Y A
  let i : R ⋙ B ≅ D := Adjunction.leftAdjointUniq
    (Functor.IsDenseSubsite.sheafifyAdjunctionOfIsEquivalence J Y.smallEtaleTopology T V)
    (sheafificationAdjunction _ _)
  have : PreservesFiniteLimits B := by
    dsimp only [B, basisSheafify]
    have := basisEquivalence Y A
    constructor
    intro _ _
    infer_instance
  have : B.IsLeftAdjoint := (basisAdj Y A).isLeftAdjoint
  have : B.Additive := Functor.additive_of_preserves_binary_products B
  let k' := (j.extendFunctor _).mapIso (k ≪≫ ((NatIso.mapHomologicalComplex i (.up ℕ)).app L).symm)
  let U := (R.mapHomologicalComplex (.up ℕ)).obj L
  let W := (E.mapHomologicalComplex (.up ℕ)).obj Z
  delta formalChartModel
  rw [formalChartAlgebras_eq]
  exact ⟨Q.mapIso (k' ≪≫ HomologicalComplex.mapHomologicalComplexExtendIso B U j) ≪≫
    (B.mapDerivedCategoryFactors.app (U.extend j)).symm ≪≫ B.mapDerivedCategory.mapIso e ≪≫
    B.mapDerivedCategoryFactors.app (W.extend j) ≪≫
    Q.mapIso ((B.mapHomologicalComplex (.up ℤ)).mapIso
      (HomologicalComplex.mapHomologicalComplexExtendIso E Z j))⟩

end SiteChartModels

section ComparisonOfSpans

open DerivedCategory

variable {A : Type*} [Category* A] [Abelian A]

private theorem iso_of_span {K L C : CochainComplex A ℕ} (f : C ⟶ K) (g : C ⟶ L)
    (hf : QuasiIso f) (hg : QuasiIso g) :
    Nonempty (Q.obj (K.extend ComplexShape.embeddingUpNat) ≅
      Q.obj (L.extend ComplexShape.embeddingUpNat)) := by
  let e := ComplexShape.embeddingUpNat
  have h (Z : CochainComplex A ℕ) (u : C ⟶ Z) (hu : QuasiIso u) :
      IsIso (Q.map (HomologicalComplex.extendMap u e)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hu)
  have := h K f hf
  have := h L g hg
  exact ⟨(asIso (Q.map (HomologicalComplex.extendMap f e))).symm ≪≫
    asIso (Q.map (HomologicalComplex.extendMap g e))⟩

end ComparisonOfSpans

section SiteProjection

open DeformationPresentations

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
local notation "S" => PowerSeries (𝓞 H)

variable (X : (smoothBSchemes H).FullSubcategory)

-- Transport the generators along the unit of the small-model equivalence.
-- Its naturality supplies the substitution map on each arrow.
open Classical in
private def chartPresentation (b : DeformationChart X) : Presentation X :=
  let e := (equivSmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)).unitIso.app (op b.Y)
  ⟨_, b.U.image e.hom.unop.left.unop.hom, adjoin_image_top X e b.U b.gen⟩

private def chartPresentationHom {b d : DeformationChart X} (f : d ⟶ b) :
    chartPresentation X b ⟶ chartPresentation X d := by
  classical
  let E := equivSmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)
  refine ⟨E.functor.map f.y.op, ?_⟩
  intro z hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
  have h := congrArg (fun k : op b.Y ⟶ E.inverse.obj (E.functor.obj (op d.Y)) ↦
    k.unop.left.unop.hom u) (E.unitIso.hom.naturality f.y.op)
  exact Finset.mem_image.mpr ⟨_, f.genMap u hu, h⟩

private def sitePresentation : (DeformationSiteObj M X)ᵒᵖ ⥤ Presentation X where
  obj T := chartPresentation X T.unop.chart
  map f := chartPresentationHom X f.unop.chartHom
  map_id _ := PresentationHom.ext ((equivSmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)).functor.map_id _)
  map_comp f k := PresentationHom.ext
    ((equivSmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)).functor.map_comp
      f.unop.chartHom.y.op k.unop.chartHom.y.op)

private local instance siteSheafify :
    HasSheafify (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) :=
  HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

/-- Keep the affine chart and its generators and take sections over the remaining
site data. This right adjoint takes injectives to injective diagrams. -/
private def presentationSections :
    Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) ⥤
      (Presentation X ⥤ ModuleCat.{1} (ULift.{1} S)) :=
  sheafToPresheaf _ _ ⋙ (sitePresentation M X).ran

private instance presentationSectionsAdditive : (presentationSections M X).Additive := by
  unfold presentationSections
  exact Functor.additive_of_preserves_binary_products _

private theorem presentationSections_injective : (presentationSections M X).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (((sitePresentation M X).ranAdjunction (ModuleCat.{1} (ULift.{1} S))).comp
      (sheafificationAdjunction _ _))

private def siteAffine : (DeformationSiteObj M X)ᵒᵖ ⥤ X.obj.left.AffineEtaleᵒᵖ where
  obj T := op T.unop.chart.Y
  map f := f.unop.chartHom.y.op

/-- The projection to the affine chart factors, up to the small-model unit,
through the projection to presentations. Use uniqueness of right adjoints to
compute the associated limits in two steps. -/
private def siteAffineRanIso :
    let A := ModuleCat.{1} (ULift.{1} S)
    let F := forgetPresentation X ⋙ affineModel X
    sheafToPresheaf (deformationSiteTopology M X) A ⋙ (siteAffine M X).ran ≅
      presentationSections M X ⋙ F.ran := by
  intro A F
  let U := siteAffine M X
  let V := sitePresentation M X
  let i : U ≅ V ⋙ F :=
    Functor.isoWhiskerLeft U (equivSmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)).unitIso
  let e := (Functor.whiskeringLeft _ _ A).mapIso i
  let a := (U.ranAdjunction A).ofNatIsoLeft e
  let b := (F.ranAdjunction A).comp (V.ranAdjunction A)
  exact Functor.isoWhiskerLeft _ (Adjunction.rightAdjointUniq a b)

end SiteProjection

section FinitePresentations

open DeformationPresentations DeformationDescent

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
local notation "S" => PowerSeries (𝓞 H)

variable (X : (smoothBSchemes H).FullSubcategory)

private theorem presentation_genMap {p q : Presentation X} (f : p ⟶ q) :
    ∀ u ∈ p.U, ((presentationAlgebras X).map f).hom.hom u ∈ q.U :=
  f.genMap

/-- Paper: Complete (III.4.2.2.1), p. 312. The finite-generator cochains with
coefficients lifted to the universe of sections on the deformation site. -/
private def finiteAdams (p : Presentation X) :=
  ((moduleCatLift S).mapHomologicalComplex (.up ℕ)).obj
    (adamsComplexOfSet M ((presentationAlgebras X).obj p).obj p.U)

private def finiteAdamsMap {p q : Presentation X} (f : p ⟶ q) :
    finiteAdams M X p ⟶ finiteAdams M X q :=
  ((moduleCatLift S).mapHomologicalComplex (.up ℕ)).map
    (adamsComplexOfSetMap M ((presentationAlgebras X).map f).hom.hom (presentation_genMap X f))

/-- The maps out of finite presentations assemble before forgetting the generators. -/
private theorem finiteAdams_to_charts
    (D : CochainComplex (Presentation X ⥤ ModuleCat.{1} (ULift.{1} S)) ℕ)
    (b : ∀ p, D.asFunctor.obj p ⟶ finiteAdams M X p)
    (hb : ∀ p, QuasiIso (b p))
    (hn : ∀ {p q : Presentation X} (f : p ⟶ q),
      D.asFunctor.map f ≫ b q = b p ≫ finiteAdamsMap M X f) :
    let E := (Functor.whiskeringRight X.obj.left.AffineEtaleᵒᵖ _ _).obj (moduleCatLift S)
    let W := (Functor.whiskeringLeft _ _ (ModuleCat.{1} (ULift.{1} S))).obj
      (forgetPresentation X ⋙ affineModel X)
    let Z := chartComplex (affineAlgebras X) ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M)
    ∃ a : D ⟶ ((E ⋙ W).mapHomologicalComplex (.up ℕ)).obj Z, QuasiIso a := by
  intro E W Z
  let V := (moduleCatLift S).mapHomologicalComplex (.up ℕ)
  let T := ((E ⋙ W).mapHomologicalComplex (.up ℕ)).obj Z
  let i (p : Presentation X) : finiteAdams M X p ⟶ T.asFunctor.obj p :=
    V.map (adamsComplexFromSet M ((presentationAlgebras X).obj p).obj p.U)
  have hi (p : Presentation X) : QuasiIso (i p) := by
    let R := (presentationAlgebras X).obj p
    have := (adamsComplex_inclusion_quasiIso M R p.U p.U p.gen (Finset.Subset.refl _)).2
    exact HomologicalComplex.quasiIso_map_of_preservesHomology
      (adamsComplexFromSet M R.obj p.U) (moduleCatLift S)
  have hnat {p q : Presentation X} (f : p ⟶ q) :
      finiteAdamsMap M X f ≫ i q = i p ≫ T.asFunctor.map f := by
    have h := congrArg V.map (adamsComplexFromSet_naturality_of_mem M
      ((presentationAlgebras X).map f).hom (presentation_genMap X f))
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  let u : D.asFunctor ⟶ T.asFunctor :=
    { app := fun p ↦ b p ≫ i p
      naturality := fun p q f ↦ by
        rw [← Category.assoc, hn, Category.assoc, hnat, Category.assoc] }
  refine ⟨mapFromNatTrans u, (HomologicalComplex.quasiIso_iff_evaluation _).mpr ?_⟩
  intro p
  rw [mapFromNatTrans_eval]
  exact quasiIso_comp (b p) (i p) (hφ := hb p) (hφ' := hi p)

end FinitePresentations

end SpecialFibreComparison

section HFiltration

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete III.4.2.4.3, p. 323. The special fibre at `w` whose small étale
site models that of the formal completion by nil-invariance. -/
@[expose] def formalSiteFibre (w : HeightOneSpectrum (𝓞 H)) (X : (smoothBSchemes H).FullSubcategory) :
    Scheme.{0} :=
  pullback X.obj.hom (Scheme.Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk w.asIdeal)).op)

/-- Characterizing equation for `formalSiteFibre`. -/
theorem formalSiteFibre_def (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) :
    formalSiteFibre w X =
      pullback X.obj.hom
        (Scheme.Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk w.asIdeal)).op) := by rfl

private def formalSiteInclusion (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) : formalSiteFibre w X ⟶ X.obj.left :=
  pullback.fst X.obj.hom (Scheme.Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk w.asIdeal)).op)

/-- Paper: Complete III.4.2.4.3, p. 323. Inverse image of module sheaves on the small
étale site along the inclusion of the special fibre. -/
def onFormalSite (w : HeightOneSpectrum (𝓞 H)) (X : (smoothBSchemes H).FullSubcategory)
    (Λ : Type) [CommRing Λ] :
    Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ)) ⥤
      Sheaf (formalSiteFibre w X).smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ)) :=
  let i := formalSiteInclusion w X
  letI : MorphismProperty.HasPullbacksAlong (@Etale) i := ⟨fun _ _ ↦ inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) i :=
    ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback⟩
  let bc : X.obj.left.Etale ⥤ (formalSiteFibre w X).Etale :=
    MorphismProperty.Over.pullback (@Etale) ⊤ i
  sheafToPresheaf X.obj.left.smallEtaleTopology _ ⋙ bc.op.lan ⋙
    presheafToSheaf (formalSiteFibre w X).smallEtaleTopology _

private theorem onFormalSite_map_add (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) (Λ : Type) [CommRing Λ]
    {A B : Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ))} (f g : A ⟶ B) :
    (onFormalSite w X Λ).map (f + g) = (onFormalSite w X Λ).map f + (onFormalSite w X Λ).map g :=
  by
    let i := formalSiteInclusion w X
    let : MorphismProperty.HasPullbacksAlong (@Etale) i := ⟨fun _ _ ↦ inferInstance⟩
    let : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) i :=
      ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback⟩
    let bc : X.obj.left.Etale ⥤ (formalSiteFibre w X).Etale :=
      MorphismProperty.Over.pullback (@Etale) ⊤ i
    let L := bc.op.lan (H := ModuleCat.{1} (ULift.{1} Λ))
    have hL : ObjectProperty.preservesFiniteColimits L := by
      rw [ObjectProperty.preservesFiniteColimits_iff]
      infer_instance
    let : L.Additive := preservesFiniteColimits_le_additiveFunctor _ _ L hL
    let G := sheafToPresheaf X.obj.left.smallEtaleTopology _ ⋙ L ⋙
      presheafToSheaf (formalSiteFibre w X).smallEtaleTopology _
    exact G.map_add

instance instOnFormalSiteAdditive (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) (Λ : Type) [CommRing Λ] :
    (onFormalSite w X Λ).Additive where
  map_add := onFormalSite_map_add w X Λ _ _

/-- Paper: Complete III.4.2.4.3, pp. 323–324. The formal-site sheaves admit a
single functorial K-injective replacement for the whole diagram. -/
theorem exists_formalSiteKResolutions (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) (Λ : Type) [CommRing Λ] :
    Nonempty (KResolutions
      (Sheaf (formalSiteFibre w X).smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ)))) := by
  let A := Sheaf (formalSiteFibre w X).smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ))
  let : IsGrothendieckAbelian.{1} A := Sheaf.isGrothendieckAbelian_of_small _ _
  obtain ⟨R⟩ := Stacks.Injectives.exists_functorial_quasiIso_isKInjective.{1} A
  exact ⟨⟨R.functor, R.inclusion, R.quasiIso, R.isKInjective⟩⟩

section FormalScalarChange

-- As in Appendix A, Primewise.Flatness.Koszul, identify the module quotient
-- used by the adic flatness criterion with the quotient by the extended ideal.
open scoped Pointwise in
private theorem flatReduction {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (x : R) [Module.Flat (R ⧸ Ideal.span {x}) (T ⧸ (Ideal.span {x}).map (algebraMap R T))] :
    Module.Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x T) := by
  apply Module.Flat.of_linearEquiv (M := T ⧸ (Ideal.span {x}).map (algebraMap R T))
  apply LinearEquiv.extendScalarsOfSurjective (R := R) («S» := R ⧸ Ideal.span {x})
    Ideal.Quotient.mk_surjective
  let J := (Ideal.span {x}).map (algebraMap R T)
  have he : x • (⊤ : Submodule R T) = J.restrictScalars R :=
    (Submodule.ideal_span_singleton_smul x ⊤).symm.trans (Ideal.smul_top_eq_map _)
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv R J)

private theorem powerSeriesMap_flat {R T : Type} [CommRing R] [CommRing T]
    [IsNoetherianRing R] {f : R →+* T} (hf : f.Flat) : (PowerSeries.map f).Flat := by
  let A := PowerSeries R
  let B := PowerSeries T
  let I : Ideal A := Ideal.span {PowerSeries.X}
  let := (PowerSeries.map f).toAlgebra
  have hX : algebraMap A B PowerSeries.X = PowerSeries.X := PowerSeries.map_X f
  have hI : I.map (algebraMap A B) = Ideal.span {PowerSeries.X} := by
    rw [Ideal.map_span, Set.image_singleton, hX]
  have hc : IsAdicComplete I B := by
    apply (IsAdicComplete.map_algebraMap_iff («S» := B) I B).mp
    rw [hI, ← PowerSeries.ker_constantCoeff, RingHom.ker_eq_comap_bot]
    exact PowerSeries.isAdicComplete_comap_constantCoeff _
  have hr : IsSMulRegular B (PowerSeries.X : A) := by
    rw [← isSMulRegular_algebraMap_iff B, hX]
    exact PowerSeries.X_mul_injective
  -- Modulo X the map of power series rings is the original coefficient map.
  let J := I.map (algebraMap A B)
  let e := (PowerSeries.quotientSpanXAlgEquiv R R).toRingEquiv
  let e' := (Ideal.quotEquivOfEq hI).trans (PowerSeries.quotientSpanXAlgEquiv T T).toRingEquiv
  have he : e'.toRingHom.comp (algebraMap (A ⧸ I) (B ⧸ J)) = f.comp e.toRingHom := by
    apply RingHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.comp_apply, Ideal.Quotient.algebraMap_quotient_map_quotient]
    exact (PowerSeries.quotientSpanXAlgEquiv_mk (A := T) (PowerSeries.map f p)).trans
      ((PowerSeries.constantCoeff_map f p).trans
        (congrArg f (PowerSeries.quotientSpanXAlgEquiv_mk (A := R) p)).symm)
  have hflat : Module.Flat (A ⧸ I) (B ⧸ J) := by
    rw [← RingHom.flat_algebraMap_iff, ← RingHom.Flat.comp_iff_of_bijective_left
      (g := e'.toRingHom) e'.bijective, he]
    exact (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp hf
  have := flatReduction (T := B) (PowerSeries.X : A)
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hr

private theorem extendOnEtale_exact (Y : Scheme.{0}) {R T : Type} [CommRing R] [CommRing T]
    {f : R →+* T} (hf : f.Flat) :
    PreservesFiniteLimits (sheafExtendScalars (X := Y) f) ∧
      PreservesFiniteColimits (sheafExtendScalars (X := Y) f) := by
  rw [sheafExtendScalars_def]
  constructor
  · have hu : (uliftRingHom f).Flat := RingHom.Flat.ulift_iff.{1, 1}.mpr hf
    have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hu
    constructor
    intro J _ _
    infer_instance
  · -- Restriction of scalars preserves sheaves, so the presheaf adjunction restricts.
    let J := Y.smallEtaleTopology
    let E := ModuleCat.extendScalars.{1, 1, 1} (uliftRingHom f)
    let U := ModuleCat.restrictScalars.{1, 1, 1} (uliftRingHom f)
    let L := sheafToPresheaf J _ ⋙ (Functor.whiskeringRight _ _ _).obj E ⋙ presheafToSheaf J _
    let adj : L ⊣ sheafCompose J U :=
      (((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftRingHom f)).whiskerRight
        Y.Etaleᵒᵖ).comp (sheafificationAdjunction J _)).restrictFullyFaithful
        (fullyFaithfulSheafToPresheaf J _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)
    have : L.IsLeftAdjoint := adj.isLeftAdjoint
    exact inferInstanceAs (PreservesFiniteColimits L)

private theorem etaleLan_leftExact {Y Z : Scheme.{0}} (u : Y.Etale ⥤ Z.Etale)
    [RepresentablyFlat u] (R : Type 1) [CommRing R] :
    PreservesFiniteLimits (u.op.lan (H := ModuleCat.{1} R)) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{1}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation _ J
  intro V
  -- At each V the Kan extension is a filtered colimit of modules.
  have : IsFiltered (CostructuredArrow u.op V) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence u V.unop)
  have : AB5OfSize.{0, 1} (ModuleCat.{1} R) :=
    AB5OfSize_of_univLE.{0, 1, 1, 1} _
  have : HasExactColimitsOfShape (CostructuredArrow u.op V) (ModuleCat.{1} R) := inferInstance
  exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColimit (ModuleCat.{1} R) u.op V).symm

private theorem etalePullback_exact {Y Z : Scheme.{0}} (i : Z ⟶ Y) (R : Type 1) [CommRing R] :
    let u := Stacks.EtaleCohomology.smallEtaleBaseChange i
    let L := sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{1} R) ⋙ u.op.lan ⋙
      presheafToSheaf Z.smallEtaleTopology _
    PreservesFiniteLimits L ∧ PreservesFiniteColimits L := by
  intro u L
  have : PreservesFiniteLimits (u.op.lan (H := ModuleCat.{1} R)) := etaleLan_leftExact u R
  have : L.IsLeftAdjoint :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous u (ModuleCat.{1} R)
      Y.smallEtaleTopology Z.smallEtaleTopology).isLeftAdjoint
  exact ⟨inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf Y.smallEtaleTopology
    (ModuleCat.{1} R) ⋙ u.op.lan ⋙ presheafToSheaf Z.smallEtaleTopology _)), inferInstance⟩

private theorem formalSiteChange_exact (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) {R T : Type} [CommRing R] [CommRing T]
    {f : R →+* T} (hf : f.Flat) :
    let G := sheafExtendScalars (X := X.obj.left) f ⋙ onFormalSite w X T
    PreservesFiniteLimits G ∧ PreservesFiniteColimits G := by
  have hu : PreservesFiniteLimits (onFormalSite w X T) ∧
      PreservesFiniteColimits (onFormalSite w X T) :=
    etalePullback_exact (formalSiteInclusion w X) (ULift.{1} T)
  obtain ⟨h₁, h₂⟩ := hu
  obtain ⟨h₃, h₄⟩ := extendOnEtale_exact X.obj.left hf
  exact ⟨inferInstance, inferInstance⟩

end FormalScalarChange

/-- Paper: Complete III.4.2.4.3, pp. 323–324. Scalar extension to the completed
coefficient ring and inverse image to the formal fibre are exact. -/
theorem formalSite_scalarChange_exact (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) :
    let D := PowerSeries (w.adicCompletionIntegers H)
    let V := w.adicCompletionIntegers H
    let G := sheafExtendScalars (X := X.obj.left) (localDiscMap w) ⋙ onFormalSite w X D
    let G₀ := sheafExtendScalars (X := X.obj.left) (algebraMap (𝓞 H) V) ⋙ onFormalSite w X V
    PreservesFiniteLimits G ∧ PreservesFiniteColimits G ∧
      PreservesFiniteLimits G₀ ∧ PreservesFiniteColimits G₀ := by
  have hf : (algebraMap (𝓞 H) (w.adicCompletionIntegers H)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have hd : (localDiscMap w).Flat := powerSeriesMap_flat hf
  obtain ⟨hlim, hcolim⟩ := formalSiteChange_exact w X hd
  exact ⟨hlim, hcolim, formalSiteChange_exact w X hf⟩

/-- Paper: Complete III.4.2.4.3, pp. 323–324. The complex used in the completion
tower is resolved after the change of scalars and inverse image to the formal fibre. -/
def formalDeformationResolution (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) :
    Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) ⥤
      CochainComplex (Sheaf (formalSiteFibre w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H))))) ℤ :=
  let D := PowerSeries (w.adicCompletionIntegers H)
  let G := sheafExtendScalars (X := X.obj.left) (localDiscMap w) ⋙ onFormalSite w X D
  deformationPushforwardComplexFunctor M X ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    (exists_formalSiteKResolutions w X D).some.J

/-- Inverse image on the formal site is computed by left Kan extension and sheafification. -/
theorem onFormalSite_def (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) (Λ : Type) [CommRing Λ] :
    ∃ bc : X.obj.left.Etale ⥤ (formalSiteFibre w X).Etale,
      onFormalSite w X Λ = sheafToPresheaf X.obj.left.smallEtaleTopology _ ⋙ bc.op.lan ⋙
        presheafToSheaf (formalSiteFibre w X).smallEtaleTopology _ := by
  let i := formalSiteInclusion w X
  let : MorphismProperty.HasPullbacksAlong (@Etale) i := ⟨fun _ _ ↦ inferInstance⟩
  let : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) i :=
    ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback⟩
  exact ⟨MorphismProperty.Over.pullback (@Etale) ⊤ i, rfl⟩

/-- Compute the functorial resolution on the formal fibre. -/
theorem formalDeformationResolution_def (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) :
    let D := PowerSeries (w.adicCompletionIntegers H)
    let G := sheafExtendScalars (X := X.obj.left) (localDiscMap w) ⋙ onFormalSite w X D
    formalDeformationResolution M w X =
      deformationPushforwardComplexFunctor M X ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (exists_formalSiteKResolutions w X D).some.J := by rfl

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.6), p. 323. The `m`-th filtered Lubin--Tate complex
`ℱ^m 𝒢_w = LΛ_{(w, h)} Rν_*(h^m 𝒪)` at a place `w ∣ v` with uniformizer `ϖ_w ∈ V = 𝒪_{H_w}`
and `D = V⟦h⟧`. -/
@[expose] def filteredLubinTateComplex {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (_hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    CochainComplex
      (Sheaf (formalSiteFibre w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H))))) ℤ :=
  derivedPairCompletion (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
    ((formalDeformationResolution M w X).obj (hPowerSubsheaf M X m))

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.6), p. 323. The completed Lubin--Tate complex
`𝒢_w = ℱ^0 𝒢_w = LΛ_{(w, h)} Rν_* 𝒪` on the small étale site of the formal fibre. -/
@[expose] def lubinTateComplex {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) :
    CochainComplex
      (Sheaf (formalSiteFibre w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H))))) ℤ :=
  filteredLubinTateComplex M hw ϖ_w X 0

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.6)–(III.4.2.4.7), p. 323. Filtration transition
morphism `ℱ^{m+1} 𝒢_w ⟶ ℱ^m 𝒢_w`. -/
def filteredLubinTateStep {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    filteredLubinTateComplex M hw ϖ_w X (m + 1) ⟶ filteredLubinTateComplex M hw ϖ_w X m :=
  derivedPairCompletionMapF (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
    ((formalDeformationResolution M w X).map (hPowerSubsheafStep M X m))

/-- Paper: Complete III.4.2.4.3, Proposition III.4.2.4.4, p. 324. Multiplication-by-`h^m` morphism
`𝒢_w ⟶ ℱ^m 𝒢_w`. -/
def lubinTateFromZeroMap {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    lubinTateComplex M hw ϖ_w X ⟶ filteredLubinTateComplex M hw ϖ_w X m :=
  derivedPairCompletionMapF (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
    ((formalDeformationResolution M w X).map (hPowerSubsheafFromZero M X m))

/-- Characterizing equation of `filteredLubinTateStep`. -/
theorem filteredLubinTateStep_def {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    filteredLubinTateStep M hw ϖ_w X m =
      derivedPairCompletionMapF (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
        ((formalDeformationResolution M w X).map (hPowerSubsheafStep M X m)) := by
  rfl

/-- Characterizing equation of `lubinTateFromZeroMap`. -/
theorem lubinTateFromZeroMap_def {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    lubinTateFromZeroMap M hw ϖ_w X m =
      derivedPairCompletionMapF (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
        ((formalDeformationResolution M w X).map (hPowerSubsheafFromZero M X m)) := by
  rfl

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.7), p. 323. The `m`-th graded piece
`gr^m_ℱ 𝒢_w = cofib(ℱ^{m+1} 𝒢_w ⟶ ℱ^m 𝒢_w)` on the small étale site of the formal fibre. -/
@[expose] def gradedLubinTatePiece {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    CochainComplex
      (Sheaf (formalSiteFibre w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H))))) ℤ :=
  CochainComplex.mappingCone (filteredLubinTateStep M hw ϖ_w X m)

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.7), p. 323. Because derived direct image and derived
completion preserve exact triangles, `gr^m_ℱ 𝒢_w ≃ LΛ_{(w, h)} Rν_*(h^m 𝒪 / h^{m+1} 𝒪)` in
`D(Z_ét, ULift D)`. -/
theorem gradedLubinTatePiece_iso_quotSheaf {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    Nonempty (DerivedCategory.Q.obj (gradedLubinTatePiece M hw ϖ_w X m) ≅
      DerivedCategory.Q.obj
        (derivedPairCompletion (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
          ((formalDeformationResolution M w X).obj (hPowerQuotSheaf M X m)))) := by sorry

/-! #### Completed ramified crystalline sheaf `𝒞_{0,w}`, graded factor `V h̄^m`, and
Proposition III.4.2.4.4 -/

/-- Paper: Complete III.4.2.4.3, p. 324. The derived `w`-completed ramified crystalline complex
`𝒞_{0,w} = LΛ_w R u_* 𝒪_{Cris_A(X/B)}` on the formal fibre over `V = 𝒪_{H_w}`. -/
def completedRamifiedCrisComplex {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (_hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) :
    CochainComplex
      (Sheaf (formalSiteFibre w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ℤ :=
  let V := w.adicCompletionIntegers H
  let G := sheafExtendScalars (X := X.obj.left) (algebraMap (𝓞 H) V) ⋙ onFormalSite w X V
  let K := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (ramifiedCrisPushforwardComplex M (ramifiedCrisStructureSheaf M X.obj))
  derivedElemCompletion (ULift.up ϖ_w) ((exists_formalSiteKResolutions w X V).some.J.obj K)

section ChartComparisons

open DerivedCategory DeformationPresentations

/-- Paper: Complete III.4.2.4.3, p. 323. The ordinary sections over an affine
étale object are the limit over site objects whose chart maps to it. The
identification must respect restriction in the affine object. -/
private theorem deformation_affine_sections
    (X : (smoothBSchemes H).FullSubcategory) :
    let A := ModuleCat.{1} (ULift.{1} S)
    let R := (Functor.whiskeringLeft _ _ A).obj (Scheme.AffineEtale.Spec X.obj.left).op
    ∃ (P : Sheaf (deformationSiteTopology M X) A ⥤ (X.obj.left.Etaleᵒᵖ ⥤ A))
      (_ : P.PreservesZeroMorphisms),
      deformationPushforwardFunctor M X = P ⋙ presheafToSheaf X.obj.left.smallEtaleTopology A ∧
      Nonempty (P ⋙ R ≅ sheafToPresheaf (deformationSiteTopology M X) A ⋙ (siteAffine M X).ran) := by
  sorry

/-- Paper: Complete (III.4.2.4.4), pp. 322–323. With the generators fixed,
compare the sections along the simplex and precision indices with the
finite Adams cochains. Require compatibility under substitutions. -/
private theorem deformation_finitePresentation_span
    (X : (smoothBSchemes H).FullSubcategory) :
    let A := ModuleCat.{1} (ULift.{1} S)
    let I := (exists_deformationResolutions M X).some.I.obj (deformationStructureSheaf M X)
    let J := ((presentationSections M X).mapHomologicalComplex (.up ℕ)).obj I
    ∃ (D : CochainComplex (Presentation X ⥤ A) ℕ)
      (a : D ⟶ J) (b : ∀ p, D.asFunctor.obj p ⟶ finiteAdams M X p),
      QuasiIso a ∧ (∀ p, QuasiIso (b p)) ∧ ∀ {p q : Presentation X} (f : p ⟶ q),
        D.asFunctor.map f ≫ b q = b p ≫ finiteAdamsMap M X f := by
  sorry

/-- Paper: Complete (III.4.2.4.4), pp. 322–323. The direct image of the deformation
structure sheaf is computed by the Adams complexes on affine étale charts.
Reconstruction: realize the affine comparisons compatibly with restriction on the basis. -/
private theorem deformationPushforward_adamsCharts
    (X : (smoothBSchemes H).FullSubcategory) :
    Nonempty (Q.obj ((deformationPushforwardComplexFunctor M X).obj
      (deformationStructureSheaf M X)) ≅ Q.obj (formalChartModel X (adamsComplexFunctor M))) := by
  obtain ⟨P, hP, hp, ⟨e⟩⟩ := deformation_affine_sections M X
  have : (deformationPushforwardFunctor M X).PreservesZeroMorphisms := by
    rw [hp]
    infer_instance
  rw [deformationPushforwardComplexFunctor_def]
  let A := ModuleCat.{1} (ULift.{1} S)
  let O := deformationStructureSheaf M X
  let I := (exists_deformationResolutions M X).some.I.obj O
  let L := (P.mapHomologicalComplex (.up ℕ)).obj I
  let K := ((deformationPushforwardFunctor M X).mapHomologicalComplex (.up ℕ)).obj I
  obtain ⟨D, a, b, ha, hb, hn⟩ := deformation_finitePresentation_span M X
  obtain ⟨c, hc⟩ := finiteAdams_to_charts M X D b hb hn
  let F := forgetPresentation X ⋙ affineModel X
  let T := F.ran (H := A)
  let E := (Functor.whiskeringRight X.obj.left.AffineEtaleᵒᵖ _ _).obj (moduleCatLift S)
  let Z := chartComplex (affineAlgebras X) ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M)
  have : T.Additive := Functor.additive_of_preserves_binary_products T
  have := presentationSections_injective M X
  obtain ⟨d⟩ := descendPresentations X (ULift.{1} S) T (Z := (E.mapHomologicalComplex (.up ℕ)).obj Z)
    (F.ranAdjunction A) a c ha hc (fun n ↦ (presentationSections M X).injective_obj_of_injective
      ((exists_deformationResolutions M X).some.inj O n))
  let i := (NatIso.mapHomologicalComplex (e ≪≫ siteAffineRanIso M X) (.up ℕ)).app I
  apply formalChartModel_of_affine_presheaf X (adamsComplexFunctor M) K L
    ((NatIso.mapHomologicalComplex (eqToIso hp) (.up ℕ)).app I)
  exact Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso i) ≪≫ d

section CrystallineCharts

/-- Paper: Complete Theorem III.4.2.3.1, p. 317. On the affine basis,
compare the (unextended) resolution pushed forward along the projection
of the crystalline site with the cochains of the lift cover. -/
private theorem crystalline_affine_span
    (X : (smoothBSchemes H).FullSubcategory) :
    let A := ModuleCat.{1} (ULift.{1} (𝓞 H))
    let K := X.obj.left.smallEtaleTopology
    let R := sheafToPresheaf K A ⋙ (Functor.whiskeringLeft _ _ A).obj
      (Scheme.AffineEtale.Spec X.obj.left).op
    let E := (Functor.whiskeringRight X.obj.left.AffineEtaleᵒᵖ _ _).obj (moduleCatLift (𝓞 H))
    let Z := chartComplex (affineAlgebras X) ((smoothBAlgebras H).ι ⋙ specialCechFunctor M)
    ∃ (N : CochainComplex (Sheaf K A) ℕ) (D : CochainComplex (X.obj.left.AffineEtaleᵒᵖ ⥤ A) ℕ)
      (a : D ⟶ (R.mapHomologicalComplex (.up ℕ)).obj N)
      (b : D ⟶ (E.mapHomologicalComplex (.up ℕ)).obj Z), QuasiIso a ∧ QuasiIso b ∧
      Q.obj (ramifiedCrisPushforwardComplex M (ramifiedCrisStructureSheaf M X.obj)) =
        Q.obj (N.extend ComplexShape.embeddingUpNat) := by
  sorry

end CrystallineCharts

/-- Paper: Complete Theorem III.4.2.3.1, pp. 316–317. The direct image of the ramified
crystalline structure sheaf is computed by the special Čech–Alexander complexes.
Reconstruction: realize the presentation comparisons and their restrictions on the
affine étale basis, as in (III.4.2.3.3). -/
private theorem ramifiedCrisPushforward_specialCechCharts
    (X : (smoothBSchemes H).FullSubcategory) :
    Nonempty (Q.obj (ramifiedCrisPushforwardComplex M (ramifiedCrisStructureSheaf M X.obj)) ≅
      Q.obj (formalChartModel X (specialCechFunctor M))) := by
  obtain ⟨N, D, a, b, ha, hb, he⟩ := crystalline_affine_span M X
  rw [he]
  let U := sheafToPresheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))
  let e := (Functor.mapHomologicalComplexIdIso _ (.up ℕ)).symm ≪≫
    NatIso.mapHomologicalComplex (sheafificationNatIso X.obj.left.smallEtaleTopology
      (ModuleCat.{1} (ULift.{1} (𝓞 H)))) (.up ℕ)
  exact formalChartModel_of_affine_presheaf X (specialCechFunctor M) N
    ((U.mapHomologicalComplex (.up ℕ)).obj N) (e.app N) (iso_of_span a b ha hb).some

private theorem smallEtale_specialFibre (X : (smoothBSchemes H).FullSubcategory) :
    let U := sheafRestrictScalars (X := X.obj.left) (PowerSeries.C (R := 𝓞 H))
    let L := (deformationPushforwardComplexFunctor M X).obj (deformationStructureSheaf M X)
    Nonempty (Q.obj (ramifiedCrisPushforwardComplex M (ramifiedCrisStructureSheaf M X.obj)) ≅
      Q.obj ((U.mapHomologicalComplex (.up ℤ)).obj
        (derivedElemStage (ULift.up (PowerSeries.X : S)) L 0))) := by
  obtain ⟨a⟩ := deformationPushforward_adamsCharts M X
  obtain ⟨b⟩ := ramifiedCrisPushforward_specialCechCharts M X
  obtain ⟨e⟩ := formalChartModel_reduction M X
  obtain ⟨d⟩ := formalSiteReduction_congr X.obj.left a.symm
  exact ⟨b ≪≫ e ≪≫ d⟩

/-- Exact coefficient extension and inverse image to the formal fibre carry
derived reduction over the original disc to derived reduction over the local disc. -/
private theorem formalSiteReduction_change (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory)
    (L : CochainComplex (Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} S))) ℤ) :
    let V := w.adicCompletionIntegers H
    let D := PowerSeries V
    let G := sheafExtendScalars (X := X.obj.left) (localDiscMap w) ⋙ onFormalSite w X D
    let G₀ := sheafExtendScalars (X := X.obj.left) (algebraMap (𝓞 H) V) ⋙ onFormalSite w X V
    let U := sheafRestrictScalars (X := X.obj.left) (PowerSeries.C (R := 𝓞 H))
    let W := sheafRestrictScalars (X := formalSiteFibre w X) (PowerSeries.C (R := V))
    Nonempty (Q.obj ((G₀.mapHomologicalComplex (.up ℤ)).obj
      ((U.mapHomologicalComplex (.up ℤ)).obj (derivedElemStage (ULift.up (PowerSeries.X : S)) L 0))) ≅
      Q.obj ((W.mapHomologicalComplex (.up ℤ)).obj (derivedElemStage (ULift.up (PowerSeries.X : D))
        ((G.mapHomologicalComplex (.up ℤ)).obj L) 0))) := by
  intro V D G G₀ U W
  let f := algebraMap (𝓞 H) V
  let k := formalSiteInclusion w X
  obtain ⟨hl, hc, hl₀, hc₀⟩ := formalSite_scalarChange_exact w X
  have hs : ∀ N, G.map (ULift.up (PowerSeries.X : S) • 𝟙 N) =
      ULift.up (PowerSeries.X : D) • 𝟙 (G.obj N) := by
    have hx : uliftRingHom (PowerSeries.map f) (ULift.up PowerSeries.X) =
        ULift.up PowerSeries.X := ULift.ext (PowerSeries.map_X f)
    intro N
    exact (change_scalar (PowerSeries.map f) k (ULift.up PowerSeries.X) N).trans
      (congrArg (fun x ↦ x • 𝟙 (G.obj N)) hx)
  obtain ⟨h₁, h₂⟩ := restrictionExact (PowerSeries.C (R := 𝓞 H)) X.obj.left
  obtain ⟨h₃, h₄⟩ := restrictionExact (PowerSeries.C (R := V)) (formalSiteFibre w X)
  obtain ⟨a, ha⟩ := sheafDiscComparison X.obj.left f
  let b := Functor.isoWhiskerLeft (sheafExtendScalars (localDiscMap w))
    (pullbackRestriction (PowerSeries.C (R := V)) k)
  refine parameterChange G G₀ U W (ULift.up (PowerSeries.X : S)) (ULift.up (PowerSeries.X : D))
    hs (Functor.whiskerRight a (onFormalSite w X V) ≫ b.hom) ?_ L
  intro N hN
  have := ha N hN
  exact (asIso ((onFormalSite w X V).map (a.app N)) ≪≫ b.app N).isIso_hom

end ChartComparisons

/-- Paper: Complete III.4.2.4.2–3, pp. 323–324. The special-fibre comparison on
small étale sheaves, after exact scalar extension and inverse image to the formal fibre,
before either Milnor completion.
Reconstruction: The comparison on affine étale charts is the one of
Theorem III.4.2.4.2, compatible with restriction in the direct-image construction. -/
theorem formalSite_specialFibre_beforeCompletion (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) :
    let V := w.adicCompletionIntegers H
    let D := PowerSeries V
    let G := sheafExtendScalars (X := X.obj.left) (localDiscMap w) ⋙ onFormalSite w X D
    let G₀ := sheafExtendScalars (X := X.obj.left) (algebraMap (𝓞 H) V) ⋙ onFormalSite w X V
    let resV := sheafRestrictScalars (X := formalSiteFibre w X) (PowerSeries.C (R := V))
    let P := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((deformationPushforwardComplexFunctor M X).obj (deformationStructureSheaf M X))
    let K := (G₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (ramifiedCrisPushforwardComplex M (ramifiedCrisStructureSheaf M X.obj))
    Nonempty (DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj
      ((resV.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (derivedElemStage (ULift.up (PowerSeries.X : D)) P 0))) := by
  intro V D G G₀ resV P K
  let L := (deformationPushforwardComplexFunctor M X).obj (deformationStructureSheaf M X)
  obtain ⟨_, _, hl₀, hc₀⟩ := formalSite_scalarChange_exact w X
  obtain ⟨e⟩ := formalSiteReduction_change w X L
  obtain ⟨d⟩ := smallEtale_specialFibre M X
  exact ⟨(G₀.mapDerivedCategoryFactors.app _).symm ≪≫ G₀.mapDerivedCategory.mapIso d ≪≫
    G₀.mapDerivedCategoryFactors.app _ ≪≫ e⟩

/-- Paper: Complete III.4.2.4.3, p. 324. By Theorem III.4.2.4.2, the completed ramified
crystalline complex satisfies `𝒞_{0,w} ≃ 𝒢_w ⊗ᴸ_D V` (i.e. `𝒢_w /ᴸ h` viewed over `V`). -/
theorem completedRamifiedCris_iso_specialFibre {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (X : (smoothBSchemes H).FullSubcategory) :
    let resV := sheafRestrictScalars (X := formalSiteFibre w X)
      (PowerSeries.C (R := w.adicCompletionIntegers H))
    Nonempty (DerivedCategory.Q.obj (completedRamifiedCrisComplex M hw ϖ_w X) ≅
      DerivedCategory.Q.obj
        ((resV.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (derivedElemStage (ULift.up (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)))
            (lubinTateComplex M hw ϖ_w X) 0))) := by
  have _ := hϖ
  let V := w.adicCompletionIntegers H
  let D := PowerSeries V
  let Z := formalSiteFibre w X
  let G := sheafExtendScalars (X := X.obj.left) (localDiscMap w) ⋙ onFormalSite w X D
  let G₀ := sheafExtendScalars (X := X.obj.left) (algebraMap (𝓞 H) V) ⋙ onFormalSite w X V
  let L := deformationPushforwardComplexFunctor M X ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ)
  let P := L.obj (hPowerSubsheaf M X 0)
  let K := (G₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (ramifiedCrisPushforwardComplex M (ramifiedCrisStructureSheaf M X.obj))
  have h₀ : (ULift.up (PowerSeries.X ^ 0 : S)) • 𝟙 (deformationStructureSheaf M X) =
      𝟙 (deformationStructureSheaf M X) := by
    rw [pow_zero]
    exact one_smul (ULift.{1} S) _
  let e₀ : hPowerSubsheaf M X 0 ≅ deformationStructureSheaf M X :=
    image.eqToIso h₀ ≪≫ imageMonoIsoSource _
  obtain ⟨d⟩ := formalSite_specialFibre_beforeCompletion M w X
  obtain ⟨e⟩ := formalSiteReduction_congr Z (DerivedCategory.Q.mapIso (L.mapIso e₀.symm))
  have : Module.IsTorsionFree V D := Module.IsTorsionFree.of_smul_eq_zero (fun r p h => by
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp (fun h' => PowerSeries.C_injective (h'.trans (map_zero _).symm)) id)
  have hf : (PowerSeries.C (R := V)).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  exact formalSiteCompletion_of_specialFibre Z ϖ_w hf (exists_formalSiteKResolutions w X D).some
    (exists_formalSiteKResolutions w X V).some P K (d ≪≫ e)

end HFiltration

end Masullo.ADIII
