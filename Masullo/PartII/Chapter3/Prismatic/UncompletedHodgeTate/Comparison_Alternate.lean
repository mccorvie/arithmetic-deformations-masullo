module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Fractions
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Alternate_Imports

/-! Compare the normalized complex of a presentation with a model for its
cosimplicial modules after a first extension of scalars. The second base change
may be nonflat, so the normalization step uses an actual homotopy equivalence. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
open CategoryTheory Limits AlgebraicTopology HomologicalComplex
variable {A D : Type} [CommRing A] [CommRing D]

local notation "Alt[" R "]" => alternatingCofaceMapComplex (ModuleCat R)

/-- Transport alternating cochains through an additive functor degree by degree. -/
def alternatingMap (X : CosimplicialObject (ModuleCat.{0} A))
    (F : ModuleCat.{0} A ⥤ ModuleCat.{0} D) [F.Additive] :
    (F.mapHomologicalComplex (.up ℕ)).obj (Alt[A].obj X) ≅ Alt[D].obj (X ⋙ F) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) ?_
  intro i j hij
  obtain rfl : i + 1 = j := hij
  simp only [Iso.refl_hom]
  symm
  change F.map ((AlternatingCofaceMapComplex.obj X).d i (i+1)) =
    (AlternatingCofaceMapComplex.obj (X ⋙ F)).d i (i+1)
  have d {R : Type} [CommRing R] (Y : CosimplicialObject (ModuleCat.{0} R)) :
      (AlternatingCofaceMapComplex.obj Y).d i (i+1) = AlternatingCofaceMapComplex.objD Y i :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD Y) i
  rw [d, d]
  refine (F.map_sum (fun j : Fin (i+2) => ((-1 : ℤ) ^ j.val) • X.δ j) Finset.univ).trans ?_
  exact Finset.sum_congr rfl (fun j _ => F.map_zsmul (r := (-1 : ℤ) ^ j.val) (f := X.δ j))

/-- The change of order between alternating cochains and an additive
functor is the identity in each degree. -/
theorem alternatingMap_apply (X : CosimplicialObject (ModuleCat.{0} A))
    (F : ModuleCat.{0} A ⥤ ModuleCat.{0} D) [F.Additive] (i : ℕ)
    (x : F.obj (X.obj (.mk i))) : (alternatingMap X F).hom.f i x = x := by rfl

private def altCohomology (B : CosimplicialObject (CommAlgCat.{0} A))
    (f : A →+* D) (i : ℕ) :
    (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj
      ((cochains A).obj B)).homology (i : ℤ) ≅
    (Alt[D].obj ((underlyingModule A).obj B ⋙ ModuleCat.extendScalars f)).homology i := by
  let F := ModuleCat.extendScalars.{0} f
  have : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let e := ComplexShape.embeddingUpNat
  let K := (cochainsNat A).obj B
  let X := (underlyingModule A).obj B
  exact homologyMapIso (mapHomologicalComplexExtendIso F K e).symm (i : ℤ) ≪≫
    ((F.mapHomologicalComplex _).obj K).extendHomologyIso e (j := i) rfl ≪≫
    (F.mapHomotopyEquiv (inclusionEquiv B)).toHomologyIso i ≪≫
    homologyMapIso (alternatingMap X F) i

variable {V : Type} [CommRing V]

/-- Compute fibre cohomology on a cosimplicial module model over an intermediate ring. -/
def fibreVia (B : CosimplicialObject (CommAlgCat.{0} A))
    (f : A →+* D) (u : A →+* V) (g : V →+* D) (hg : g.comp u = f)
    (Z : CosimplicialObject (ModuleCat.{0} V))
    (a : (underlyingModule A).obj B ⋙ ModuleCat.extendScalars u ≅ Z) (i : ℕ) :
    (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj
      ((cochains A).obj B)).homology (i : ℤ) ≅
    (((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℕ)).obj
      (Alt[V].obj Z)).homology i := by
  let F := ModuleCat.extendScalars.{0} g
  have : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let X := (underlyingModule A).obj B
  let b : ModuleCat.extendScalars f ≅ ModuleCat.extendScalars u ⋙ F :=
    eqToIso (congrArg (fun j => ModuleCat.extendScalars.{0} j) hg.symm) ≪≫
      ModuleCat.extendScalarsComp u g
  let c := Functor.isoWhiskerLeft X b ≪≫ (Functor.associator X _ F).symm ≪≫ Functor.isoWhiskerRight a F
  exact altCohomology B f i ≪≫ homologyMapIso ((Alt[D]).mapIso c ≪≫ (alternatingMap Z F).symm) i

open scoped ChangeOfRings TensorProduct Simplicial

/-- The class has the indicated representative modulo coboundaries. -/
@[expose] def Represented {ι : Type} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{0} A) c) (i : ι) (x : K.X i) (y : K.homology i) : Prop :=
  K.homologyι i y = K.pOpcycles i x

/-- A cochain map carries a representative to a representative of the image. -/
theorem Represented.map {ι : Type} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat.{0} A) c} {i : ι} {x : K.X i} {y : K.homology i}
    (h : Represented K i x y) (φ : K ⟶ L) :
    Represented L i (φ.f i x) (homologyMap φ i y) :=
  (ConcreteCategory.congr_hom (homologyι_naturality φ i) y).trans
    ((congrArg (opcyclesMap φ i) h).trans (ConcreteCategory.congr_hom (p_opcyclesMap φ i) x))

/-- A cocycle class has the reduced cochain as representative. -/
theorem represented_cocycle {G : ADIV.AllOrders.Prism A} (n : DivisorOrder)
    (M : Submonoid (A ⧸ G.J n.val)) (N : ADIV.AllOrders.Normalized G)
    (B : CosimplicialObject (CommAlgCat.{0} A)) (i : ℕ)
    (x : ADII.Hab.decalageCycles (N.d n.val) ((cochains A).obj B) (i : ℤ)) :
    Represented ((fibre n M).obj B) (i : ℤ) (reduce n M B i x.val) (cocycleClass n M N B i x) :=
  (ConcreteCategory.congr_hom (((fibre n M).obj B).homology_π_ι i)
    (cocycle n M N B i x)).trans (congrArg _ (iCycles_cocycle n M N B i x))

section
local notation "E" => ComplexShape.embeddingUpNat

private theorem extension_value (F : ModuleCat.{0} A ⥤ ModuleCat.{0} D) [F.Additive]
    (K : CochainComplex (ModuleCat.{0} A) ℕ) (i : ℕ) :
    let L := (F.mapHomologicalComplex (.up ℕ)).obj K
    (mapHomologicalComplexExtendIso F K E).inv.f (i : ℤ) ≫
      (L.extendXIso E (i := i) (i' := i) rfl).hom =
      F.map (K.extendXIso E (i := i) (i' := i) rfl).hom := by
  intro L
  let e := mapHomologicalComplexExtendIso F K E
  have h : e.hom.f (i : ℤ) ≫ e.inv.f (i : ℤ) = 𝟙 _ := by
    rw [← comp_f, Iso.hom_inv_id, id_f]
  have : IsSplitEpi (e.hom.f (i : ℤ)) := ⟨⟨_, (show e.inv.f _ ≫ e.hom.f (i : ℤ) = 𝟙 _ by
    rw [← comp_f, Iso.inv_hom_id, id_f])⟩⟩
  apply (cancel_epi (e.hom.f (i : ℤ))).mp
  rw [← Category.assoc, h, Category.id_comp, mapHomologicalComplexExtendIso_hom_f F K E
    (i := i) (i' := i) rfl, Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id]
  exact (Category.comp_id _).symm

private theorem extension_rep (K : CochainComplex (ModuleCat.{0} D) ℕ) (i : ℕ)
    {x : (K.extend E).X (i : ℤ)} {y : (K.extend E).homology (i : ℤ)}
    (h : Represented (K.extend E) (i : ℤ) x y) :
    Represented K i ((K.extendXIso E (i := i) (i' := i) rfl).hom x)
      ((K.extendHomologyIso E (j := i) (j' := i) rfl).hom y) :=
  (ConcreteCategory.congr_hom
    (K.extendHomologyIso_hom_homologyι E (j := i) (j' := i) rfl) y).trans
      ((congrArg (K.extendOpcyclesIso E (j := i) (j' := i) rfl).hom h).trans
        (ConcreteCategory.congr_hom
          (K.pOpcycles_extendOpcyclesIso_hom E (j := i) (j' := i) rfl) x))

private theorem altCohomology_value (B : CosimplicialObject (CommAlgCat.{0} A))
    (f : A →+* D) (i : ℕ) (x : ((cochains A).obj B).X (i : ℤ)) :
    let F := ModuleCat.extendScalars.{0} f
    let K := (F.mapHomologicalComplex (.up ℤ)).obj ((cochains A).obj B)
    let X := (underlyingModule A).obj B
    ∀ y : K.homology (i : ℤ), Represented K (i : ℤ) ((1 : D) ⊗ₜ[A,f] x) y →
      Represented (Alt[D].obj (X ⋙ F)) i ((1 : D) ⊗ₜ[A,f] cochainValue B i x)
        ((altCohomology B f i).hom y) := by
  intro F K X y h
  have : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let Y := (cochainsNat A).obj B
  have e := extension_rep ((F.mapHomologicalComplex _).obj Y) i
    (h.map (mapHomologicalComplexExtendIso F Y E).inv)
  have hv : (((F.mapHomologicalComplex _).obj Y).extendXIso E (i := i) (i' := i) rfl).hom
      ((mapHomologicalComplexExtendIso F Y E).inv.f (i : ℤ) ((1 : D) ⊗ₜ[A,f] x)) =
      F.map (Y.extendXIso E (i := i) (i' := i) rfl).hom ((1 : D) ⊗ₜ[A,f] x) :=
    ConcreteCategory.congr_hom (extension_value F Y i) ((1 : D) ⊗ₜ[A,f] x)
  erw [hv] at e
  have hx := e.map (F.mapHomotopyEquiv (inclusionEquiv B)).hom
  have hval : ((F.mapHomotopyEquiv (inclusionEquiv B)).hom.f i)
      (F.map (Y.extendXIso E (i := i) (i' := i) rfl).hom ((1 : D) ⊗ₜ[A,f] x)) =
      (1 : D) ⊗ₜ[A,f] cochainValue B i x :=
    congrArg (fun z : X.obj ⦋i⦌ => (1 : D) ⊗ₜ[A,f] z)
      (inclusionEquiv_apply B i ((Y.extendXIso E (i := i) (i' := i) rfl).hom x))
  rw [hval] at hx
  exact hx.map (alternatingMap X F).hom

end

/-- On representatives the comparison simply applies the cosimplicial isomorphism
to the original cochain and then extends scalars. -/
theorem fibreVia_value (B : CosimplicialObject (CommAlgCat.{0} A))
    (f : A →+* D) (u : A →+* V) (g : V →+* D) (hg : g.comp u = f)
    (Z : CosimplicialObject (ModuleCat.{0} V))
    (a : (underlyingModule A).obj B ⋙ ModuleCat.extendScalars u ≅ Z) (i : ℕ)
    (x : ((cochains A).obj B).X (i : ℤ)) :
    let K := ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj ((cochains A).obj B)
    let L := ((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℕ)).obj (Alt[V].obj Z)
    ∀ y : K.homology (i : ℤ), Represented K (i : ℤ) ((1 : D) ⊗ₜ[A,f] x) y →
      Represented L i ((1 : D) ⊗ₜ[V,g]
        (a.hom.app ⦋i⦌ ((1 : V) ⊗ₜ[A,u] cochainValue B i x)))
        ((fibreVia B f u g hg Z a i).hom y) := by
  subst f
  intro K L y h
  let F := ModuleCat.extendScalars.{0} g
  have : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let X := (underlyingModule A).obj B
  let c := Functor.isoWhiskerLeft X (ModuleCat.extendScalarsComp u g) ≪≫
    (Functor.associator X _ F).symm ≪≫ Functor.isoWhiskerRight a F
  let l := (Alt[D]).mapIso c ≪≫ (alternatingMap Z F).symm
  have hv := (altCohomology_value B (g.comp u) i x y h).map l.hom
  have he : l.hom.f i ((1 : D) ⊗ₜ[A,g.comp u] cochainValue B i x) =
      (1 : D) ⊗ₜ[V,g] (a.hom.app ⦋i⦌ ((1 : V) ⊗ₜ[A,u] cochainValue B i x)) :=
    congrArg (F.map (a.hom.app ⦋i⦌))
      (ModuleCat.extendScalarsComp_hom_app_one_tmul u g (X.obj ⦋i⦌) (cochainValue B i x))
  rw [he] at hv
  exact hv

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
