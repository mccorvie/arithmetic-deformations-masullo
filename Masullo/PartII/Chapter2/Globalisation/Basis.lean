module
public import Masullo.PartII.Chapter2.Globalisation.Classical
import StacksFrontier.AlgebraicGeometry.DeRham.DerivedDirectImage
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.VanishingTransfer
import StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.DeRhamComplexComparison
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import Masullo.PartII.Chapter2.Globalisation.GlobalMaps
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Masullo.PartII.Chapter2.Globalisation.Cohomologies
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import StacksFrontier.Topology.Sheaves.Modules.Skyscraper
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedExactFunctor
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.RightDerivedEdgeIso
import StacksFrontier.AlgebraicGeometry.AffineCohomologyGlue.AffineOpenVanishing
import StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.AcyclicQuasiIso
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.RestrictScalarsCohomology
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules

/-! # Zariski de Rham cohomology on the affine basis

Evaluate the chosen resolution on basic open inclusions. Injective sheaves are
retracts of products of skyscrapers, which are acyclic for this limit.
-/
noncomputable section
namespace Masullo.PartII.Chapter2.Basis
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
universe u

-- Adapt the product of skyscrapers argument of Completed.DeRhamComparison to
-- the affine open basis with basic-open inclusions.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

open TopologicalSpace

variable {Y : TopCat.{u}} {C : Type u} [SmallCategory C] (r : C ⥤ (Opens Y)ᵒᵖ)
  (R : Type u) [CommRing R]

section
variable {B : Type u} [SmallCategory B] (p : B ⥤ (Opens Y)ᵒᵖ)

/-- Discontinuous sections of a family of modules, evaluated on the opens of a diagram. -/
private def pointSections (R : Type u) [CommRing R] :
    (Discrete Y ⥤ ModuleCat.{u} R) ⥤ B ⥤ ModuleCat.{u} R where
  obj M :=
    { obj := fun c => ModuleCat.of R ((x : Y) → PLift (x ∈ (p.obj c).unop) → M.obj ⟨x⟩)
      map := fun {_ _} i => ModuleCat.ofHom
        { toFun := fun s x h => s x ⟨leOfHom (p.map i).unop h.down⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map g :=
    { app := fun _ => ModuleCat.ofHom
        { toFun := fun s x h => g.app ⟨x⟩ (s x h)
          map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
          map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul _ _ _ }
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem pointSections_epi (R : Type u) [CommRing R] :
    (pointSections p R).PreservesEpimorphisms where
  preserves {M M'} g hg := by
    rw [NatTrans.epi_iff_epi_app']
    intro c
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro s
    choose t ht using fun (x : Y) (h : PLift (x ∈ (p.obj c).unop)) =>
      (ModuleCat.epi_iff_surjective (g.app ⟨x⟩)).mp inferInstance (s x h)
    exact ⟨t, funext fun x => funext fun h => ht x h⟩

end

private def throughPoint (x : Y) : (ObjectProperty.FullSubcategory (fun c : C => x ∈ (r.obj c).unop)) ⥤ C where
  obj c := c.obj
  map i := i.hom

/-- The family of colimits over charts containing each point. -/
private def pointGerms : (C ⥤ ModuleCat.{u} R) ⥤ Discrete Y ⥤ ModuleCat.{u} R where
  obj D := Discrete.functor fun x => colimit (throughPoint r x ⋙ D)
  map g := Discrete.natTrans fun x => colim.map (Functor.whiskerLeft (throughPoint r x.as) g)
  map_id D := NatTrans.ext (funext fun x => by
    change colim.map (Functor.whiskerLeft _ (𝟙 D)) = 𝟙 _
    exact colim.map_id _)
  map_comp g h := NatTrans.ext (funext fun x => by
    change colim.map (Functor.whiskerLeft (throughPoint r x.as) (g ≫ h)) = _ ≫ _
    rw [Functor.whiskerLeft_comp, Functor.map_comp]
    rfl)

variable {R}
private def pointLift {D : C ⥤ ModuleCat.{u} R} {M : Discrete Y ⥤ ModuleCat.{u} R}
    (g : (pointGerms r R).obj D ⟶ M) : D ⟶ (pointSections r R).obj M where
  app c := ModuleCat.ofHom
    { toFun := fun s x h =>
        (colimit.ι (throughPoint r x ⋙ D) ⟨c, h.down⟩ ≫ g.app ⟨x⟩) s
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul _ _ _ }
  naturality c d i := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun s => funext fun x => funext fun h => ?_
    let j : (⟨c, leOfHom (r.map i).unop h.down⟩ : (ObjectProperty.FullSubcategory (fun c : C => x ∈ (r.obj c).unop))) ⟶
        ⟨d, h.down⟩ := ObjectProperty.homMk i
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (colimit.w_assoc (throughPoint r x ⋙ D) j (g.app ⟨x⟩))) s

private def pointCocone {D : C ⥤ ModuleCat.{u} R} {M : Discrete Y ⥤ ModuleCat.{u} R}
    (g : D ⟶ (pointSections r R).obj M) (x : Y) : Cocone (throughPoint r x ⋙ D) where
  pt := M.obj ⟨x⟩
  ι :=
    { app := fun c => ModuleCat.ofHom
        { toFun := fun s => g.app c.obj s x ⟨c.property⟩
          map_add' := fun a b => congrFun (congrFun (map_add (g.app c.obj).hom a b) x) _
          map_smul' := fun a b => congrFun (congrFun (map_smul (g.app c.obj).hom a b) x) _ }
      naturality := by
        intro c d i
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun s => ?_
        exact congrFun (congrFun (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
          (g.naturality ((throughPoint r x).map i))) s) x) ⟨d.property⟩ }

variable (R)
/-- Taking germs at all points is left adjoint to the product of skyscrapers. -/
private def pointAdj : pointGerms r R ⊣ pointSections r R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun D M =>
        { toFun := pointLift r
          invFun := fun g => Discrete.natTrans fun x =>
            colimit.desc _ (pointCocone r g x.as)
          left_inv := by
            intro g
            refine NatTrans.ext (funext fun x => ?_)
            change colimit.desc _ (pointCocone r (pointLift r g) x.as) = g.app x
            apply colimit.hom_ext
            intro c
            rw [colimit.ι_desc]
            rfl
          right_inv := by
            intro g
            refine NatTrans.ext (funext fun c => ModuleCat.hom_ext
              (LinearMap.ext fun s => funext fun x => funext fun h => ?_))
            exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
              (colimit.ι_desc (pointCocone r g x) ⟨c, h.down⟩)) s }
      homEquiv_naturality_left_symm := by
        intro D E M a g
        refine NatTrans.ext (funext fun x => ?_)
        change colimit.desc _ (pointCocone r (a ≫ g) x.as) =
          colim.map (Functor.whiskerLeft (throughPoint r x.as) a) ≫ colimit.desc _ (pointCocone r g x.as)
        apply colimit.hom_ext
        intro c
        erw [colimit.ι_desc, colimit.ι_map_assoc, colimit.ι_desc]
        rfl
      homEquiv_naturality_right := by
        intro D M M' g a
        rfl }

private theorem pointGerms_mono (hf : ∀ x : Y, IsFiltered (ObjectProperty.FullSubcategory (fun c : C => x ∈ (r.obj c).unop))) :
    (pointGerms r R).PreservesMonomorphisms where
  preserves {D E} g hg := by
    rw [NatTrans.mono_iff_mono_app']
    intro x
    let := hf x.as
    have : Mono (Functor.whiskerLeft (throughPoint r x.as) g) :=
      (NatTrans.mono_iff_mono_app' _ _).mpr fun j => inferInstanceAs (Mono (g.app j.obj))
    have : PreservesFiniteLimits (colim (J := (ObjectProperty.FullSubcategory (fun c : C => x.as ∈ (r.obj c).unop)))
        (C := ModuleCat.{u} R)) := by infer_instance
    exact inferInstanceAs (Mono (colim.map (Functor.whiskerLeft (throughPoint r x.as) g)))

end

section

open TopologicalSpace AlgebraicGeometry.SheafOfModules
variable {Y : TopCat.{u}}

/-- The product of skyscrapers on a family of abelian groups. -/
private def allSections (M : Y → AddCommGrpCat.{u}) : TopCat.Sheaf AddCommGrpCat.{u} Y where
  obj :=
    { obj := fun U => AddCommGrpCat.of ((x : Y) → PLift (x ∈ U.unop) → M x)
      map := fun i => AddCommGrpCat.ofHom
        { toFun := fun s x h => s x ⟨leOfHom i.unop h.down⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  property := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
    intro ι U s hs
    have h (x : Y) (i j : ι) (hi : x ∈ U i) (hj : x ∈ U j) :
        s i x ⟨hi⟩ = s j x ⟨hj⟩ := congrFun (congrFun (hs i j) x) ⟨⟨hi, hj⟩⟩
    refine ⟨fun x hx => s _ x ⟨(Opens.mem_iSup.mp hx.down).choose_spec⟩,
      fun i => funext fun x => funext fun hx => h x _ _ _ hx.down, ?_⟩
    exact fun t ht => funext fun x => funext fun hx =>
      congrFun (congrFun (ht _) x) ⟨(Opens.mem_iSup.mp hx.down).choose_spec⟩

variable (O : TopCat.Sheaf RingCat.{u} Y) (M : _root_.SheafOfModules.{u} O)

private def germsSheaf : TopCat.Sheaf AddCommGrpCat.{u} Y :=
  allSections (fun x => AddCommGrpCat.of (stalkObj O x M))

@[instance_reducible] private def germsAction (U : (Opens Y)ᵒᵖ) :
    Module (O.obj.obj U) ((germsSheaf O M).obj.obj U) :=
  letI (x : Y) : Module (O.obj.obj U) (PLift (x ∈ U.unop) → stalkObj O x M) :=
    skyscraperModule O x (stalkObj O x M) U
  Pi.module Y (fun x => PLift (x ∈ U.unop) → stalkObj O x M) (O.obj.obj U)

/-- All families of germs, with the scalar action through the individual germ maps. -/
private def germProduct : _root_.SheafOfModules.{u} O :=
  letI := germsAction O M
  { val := PresheafOfModules.ofPresheaf (germsSheaf O M).obj (fun {_ _} i r s =>
      funext fun x => funext fun h => congrArg
        (fun t : TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Y) O.obj x =>
          t • (s x ⟨leOfHom i.unop h.down⟩ : stalkObj O x M))
        (TopCat.Presheaf.germ_res_apply O.obj i.unop x h.down r).symm)
    isSheaf := (germsSheaf O M).property }

private def allGerms : M ⟶ germProduct O M where
  val := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun s x h => (TopCat.Presheaf.germ M.val.presheaf U.unop x h.down).hom s
          map_zero' := funext fun _ => funext fun _ => map_zero _
          map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _ }
      naturality := by
        intro U V i
        ext s
        exact funext fun x => funext fun h =>
          TopCat.Presheaf.germ_res_apply M.val.presheaf i.unop x h.down s }
    (fun U a s => funext fun x => funext fun h => germ_hom_smul O x M.val U.unop h.down a s)

/-- Sections of a sheaf are determined by their germs. -/
private theorem allGerms_mono : Mono (allGerms O M) where
  right_cancellation {D} g h e := by
    apply _root_.SheafOfModules.hom_ext
    apply PresheafOfModules.Hom.ext
    ext U s
    let S : TopCat.Sheaf AddCommGrpCat.{u} Y := (_root_.SheafOfModules.toSheaf _).obj M
    apply TopCat.Presheaf.section_ext S U.unop
    intro x hx
    exact congrFun (congrFun (congrArg (fun t => t.val.app U s) e) x) ⟨hx⟩

end
-- For a dense basis, restriction is bijective on cones into a sheaf.
private theorem dense {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (J : GrothendieckTopology D) (i : C ⥤ D) [i.IsCoverDense J] [i.IsLocallyFull J]
    (P : Dᵒᵖ ⥤ E) (hP : Presheaf.IsSheaf J P) [HasLimit P] [HasLimit (i.op ⋙ P)] :
    IsIso (limit.pre P i.op) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := (limit.isLimit P).homEquiv (W := T)
  let d := (limit.isLimit (i.op ⋙ P)).homEquiv (W := T)
  apply (Function.Bijective.of_comp_iff' d.bijective _).mp
  have he : d ∘ (fun x : T ⟶ limit P => x ≫ limit.pre P i.op) =
      (fun t : (Functor.const _).obj T ⟶ P => Functor.whiskerLeft i.op t) ∘ e := by
    funext x
    refine NatTrans.ext (funext fun j => ?_)
    exact (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (limit.pre_π P i.op j))
  rw [he]
  exact (Functor.whiskerLeft_obj_map_bijective_of_isCoverDense J i
    ((Functor.const _).obj T) P hP).comp e.bijective

variable {X : Scheme.{u}} {B : Type u} [CommRing B]
open Scheme
local notation "r" => Functor.op (AffineZariskiSite.toOpensFunctor X)

private theorem filtered (x : X) :
    IsFiltered (ObjectProperty.FullSubcategory (fun c : X.AffineZariskiSiteᵒᵖ =>
      x ∈ ((r).obj c).unop)) where
  nonempty := by
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    exact ⟨⟨op ⟨U, hU⟩, hx⟩⟩
  cocone_objs C D := by
    let U := C.obj.unop
    let V := D.obj.unop
    obtain ⟨f, g, e, hxf⟩ := exists_basicOpen_le_affine_inter U.property V.property x
      ⟨C.property, D.property⟩
    have he : U.basicOpen f = V.basicOpen g := Subtype.ext e
    exact ⟨⟨op (U.basicOpen f), hxf⟩, ObjectProperty.homMk (homOfLE (U.basicOpen_le f)).op,
      ObjectProperty.homMk (eqToHom he ≫ homOfLE (V.basicOpen_le g)).op,
      trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

private theorem sections_pre (P : X.Opensᵒᵖ ⥤ ModuleCat.{u} B)
    (hP : Presheaf.IsSheaf (Opens.grothendieckTopology X) (P ⋙ forget₂ _ Ab)) :
    IsIso (limit.pre P (r)) :=
  dense (Opens.grothendieckTopology X) _ P
    (Presheaf.isSheaf_of_isSheaf_comp _ P (forget₂ _ Ab) hP)

private theorem sections_epi :
    (pointSections (r) B ⋙ lim).PreservesEpimorphisms where
  preserves {M N} g hg := by
    let P := pointSections (𝟭 X.Opensᵒᵖ) B
    have hp (D : Discrete X ⥤ ModuleCat.{u} B) : IsIso (limit.pre (P.obj D) (r)) :=
      sections_pre (P.obj D) (allSections (Y := X) (fun x => AddCommGrpCat.of (D.obj ⟨x⟩))).property
    have := pointSections_epi (𝟭 X.Opensᵒᵖ) B
    have hepi : Epi (limMap (P.map g)) := by
      have := isIso_π_of_isInitial isTerminalTop.op (P.obj N)
      apply (epi_comp_iff_of_isIso (limMap (P.map g)) (limit.π (P.obj N) (op ⊤))).mp
      rw [limMap_π]
      have := isIso_π_of_isInitial isTerminalTop.op (P.obj M)
      infer_instance
    have := hp N
    have h : limit.pre (P.obj M) (r) ≫ limMap (Functor.whiskerLeft (r) (P.map g)) =
        limMap (P.map g) ≫ limit.pre (P.obj N) (r) := by
      apply limit.hom_ext
      intro V
      rw [Category.assoc, Category.assoc, limMap_π, limit.pre_π_assoc, limit.pre_π, limMap_π]
      rfl
    have : Epi (limMap (P.map g) ≫ limit.pre (P.obj N) (r)) :=
      (epi_comp_iff_of_isIso _ _).mpr hepi
    have hh := epi_of_epi_fac h
    exact hh

private theorem pointSections_acyclic
    {R : Type u} [CommRing R] (M : Discrete X ⥤ ModuleCat.{u} R) :
    (lim : (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} R) ⥤ _).rightAcyclic ((pointSections r R).obj M) := by
  let := ADIV.CoefficientReduction.diagram_injectives (Discrete X) R
  let P := pointSections r R
  have : P.IsRightAdjoint := (pointAdj r R).isRightAdjoint
  have : P.Additive := P.additive_of_preserves_binary_products
  have : P.PreservesEpimorphisms := pointSections_epi r R
  have : (P ⋙ (lim : (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} R) ⥤ _)).PreservesEpimorphisms := sections_epi
  have := P.preservesHomology_of_preservesEpis_and_kernels
  have := (P ⋙ (lim : (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} R) ⥤ _)).preservesHomology_of_preservesEpis_and_kernels
  have := P.preservesFiniteColimits_of_preservesHomology
  have := (P ⋙ (lim : (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} R) ⥤ _)).preservesFiniteColimits_of_preservesHomology
  have := pointGerms_mono r R (filtered (X := X))
  have : P.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (pointAdj r R)
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived (lim : (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} R) ⥤ _) (P.obj M)).mpr
  intro n hn
  have := Stacks.Cohomology.RightDerivedEdgeIso.isIso_edge_app P (lim : (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} R) ⥤ _) M n
    (fun q hq _ => P.isZero_rightDerived_of_exact M q hq)
  exact IsZero.of_iso ((P ⋙ (lim : (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} R) ⥤ _)).isZero_rightDerived_of_exact M n hn)
    (asIso ((Stacks.Cohomology.RightDerivedEdge.edge P (lim : (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} R) ⥤ _) n).app M))

open TopologicalSpace AlgebraicGeometry.SheafOfModules in
private theorem germProduct_restrict {Y : TopCat.{u}} (O : TopCat.Sheaf RingCat.{u} Y)
    (M : _root_.SheafOfModules.{u} O) {R : Type u} [CommRing R] (φ : R →+* O.obj.obj (op ⊤)) :
    ∃ D : Discrete Y ⥤ ModuleCat.{u} R, Nonempty
      (((PresheafOfModules.forgetToPresheafModuleCat (op ⊤) isTerminalTop.op).obj
        (germProduct O M).val ⋙ ModuleCat.restrictScalars φ) ≅
          (pointSections (𝟭 (Opens Y)ᵒᵖ) R).obj D) := by
  let D : Discrete Y ⥤ ModuleCat.{u} R := Discrete.functor fun x =>
    (ModuleCat.restrictScalars ((TopCat.Presheaf.germ O.obj ⊤ x trivial).hom.comp φ)).obj
      (stalkObj O x M)
  let F := (PresheafOfModules.forgetToPresheafModuleCat (op ⊤) isTerminalTop.op).obj
        (germProduct O M).val ⋙ ModuleCat.restrictScalars φ
  let t : F ⟶ (pointSections (𝟭 (Opens Y)ᵒᵖ) R).obj D :=
    { app := fun U => ModuleCat.ofHom (X := F.obj U)
        (Y := ((pointSections (𝟭 (Opens Y)ᵒᵖ) R).obj D).obj U)
        { toFun := fun s => s
          map_add' := fun _ _ => rfl
          map_smul' := fun a s => funext fun x => funext fun h =>
            congrArg (fun z : TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Y) O.obj x =>
              z • (s x h : stalkObj O x M))
              (TopCat.Presheaf.germ_res_apply O.obj (homOfLE (le_top : U.unop ≤ ⊤)) x h.down (φ a)) }
      naturality := fun _ _ _ => rfl }
  have ht (U) : IsIso (t.app U) := (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id
  have := NatIso.isIso_of_isIso_app t
  exact ⟨D, ⟨asIso t⟩⟩


variable (f : X ⟶ Spec (CommRingCat.of B))
local notation "Γₐ" => (lim : (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat B) ⥤ ModuleCat B)

private theorem germs_acyclic (M : _root_.SheafOfModules.{u} (relativeFormsScalars f)) :
    (Γₐ).rightAcyclic ((r) ⋙ (relativeFormsSections f).obj (germProduct _ M)) := by
  have h : ∃ D : Discrete X ⥤ ModuleCat.{u} B, Nonempty
      ((relativeFormsSections f).obj (germProduct _ M) ≅
        (pointSections (𝟭 X.Opensᵒᵖ) B).obj D) := by
    apply germProduct_restrict (relativeFormsScalars f) M
  obtain ⟨D, ⟨e⟩⟩ := h
  exact (Γₐ).rightAcyclic.prop_of_iso (Functor.isoWhiskerLeft (r) e.symm)
    (pointSections_acyclic D)

private theorem injective_acyclic (M : _root_.SheafOfModules.{u} (relativeFormsScalars f))
    (hM : Injective M) : (Γₐ).rightAcyclic ((r) ⋙ (relativeFormsSections f).obj M) := by
  let V := relativeFormsSections f ⋙ (Functor.whiskeringLeft _ _ _).obj (r)
  let j := allGerms (relativeFormsScalars f) M
  have : Mono j := allGerms_mono _ _
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived (Γₐ) (V.obj M)).mpr
  intro n hn
  let L := V ⋙ (Γₐ).rightDerived n
  have : Mono (L.map j) := mono_of_mono_fac
    (show L.map j ≫ L.map (Injective.factorThru (𝟙 M) j) = 𝟙 _ by
      rw [← L.map_comp, Injective.comp_factorThru]
      exact L.map_id M)
  exact IsZero.of_mono (L.map j) ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived
    (Γₐ) _).mp (germs_acyclic f M) n hn)

private def basisEval :
    _root_.SheafOfModules.{u} (relativeFormsScalars f) ⥤ X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} B :=
  relativeFormsSections f ⋙ (Functor.whiskeringLeft _ _ _).obj (r)

private instance basisEval_additive : (basisEval f).Additive := ⟨by intros; rfl⟩

open Stacks.Cohomology.ModuleComparison in
/-- Quasi-coherent forms have no higher cohomology on the affine opens.
Changing the ring acting on the sheaves does not change this vanishing. -/
private theorem chart_resolution_quasi :
    QuasiIso (((basisEval f).mapHomologicalComplex _).map
      (exists_deRhamResolution f).choose_spec.2.choose) := by
  let O := relativeFormsScalars f
  let ψ := AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap f)
  let J := (exists_deRhamResolution f).choose
  let t : relativeDeRham f ⟶ J := (exists_deRhamResolution f).choose_spec.2.choose
  have ht : QuasiIso t := (exists_deRhamResolution f).choose_spec.2.choose_spec
  let : EnoughInjectives (_root_.SheafOfModules.{u} O) := IsGrothendieckAbelian.enoughInjectives
  apply (quasiIso_iff_evaluation _).mpr
  intro C
  let T := _root_.SheafOfModules.evaluation.{u} O (op C.unop.toOpens)
  let : T.Additive := ⟨by intros; rfl⟩
  have ha (p : ℕ) : T.rightAcyclic ((relativeDeRham f).X p) := by
    apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mpr
    intro n hn
    let F := f.relativeDifferentialForms (p : ℤ)
    have : F.IsQuasicoherent := f.isQuasicoherent_relativeDifferentialForms p
    apply (isZero_rightDerived_evaluation_iff_isZero_hgroup O C.unop.toOpens n _).mpr
    exact (Stacks.Cohomology.AffineOpen.isZero_hgroup_of_isAffineOpen X F C.unop.toOpens C.unop.property n hn).of_iso
      (hgroupRestrictScalarsIso ψ C.unop.toOpens n F)
  have hq : QuasiIso ((T.mapHomologicalComplex _).map t) := by
    refine (quasiIso_iff _).mpr fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
    exact @Stacks.AcyclicQuasiIso.isIso_homologyMap_map _ _ _ _ _ _ _ _ _ T _ _ _ _ t ht ha
      (fun p => Stacks.Cohomology.Leray.rightAcyclic_of_injective T _
        ((exists_deRhamResolution f).choose_spec.1 p)) n
  apply (quasiIso_map_iff_of_preservesHomology _ (forget₂ (ModuleCat _) Ab)).mp
  exact quasiIso_map_of_preservesHomology ((T.mapHomologicalComplex _).map t)
    (forget₂ (ModuleCat _) Ab)

open DerivedCategory

private theorem acyclicIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (T : C ⥤ D) [T.Additive] (P : CochainComplex.Plus C)
    (h : ∀ i, T.rightAcyclic (P.obj.X i)) :
    Nonempty (Plus.ι.obj (T.rightDerivedFunctorPlus.obj (Plus.Q.obj P)) ≅
      Q.obj ((T.mapHomologicalComplex _).obj P.obj)) := by
  have := isIso_Q_toInjectiveModel P
  have ht : QuasiIso (toInjectiveModel P).hom :=
    (isIso_Q_map_iff_quasiIso _ _).mp (Plus.ι.map_isIso (Plus.Q.map (toInjectiveModel P)))
  have hi := injectiveModel_injective P
  have := T.quasiIso_mapHomologicalComplex_of_rightAcyclic (toInjectiveModel P).hom
    P.property (injectiveModel P).property h (fun _ => T.rightAcyclic_of_injective _)
  let e := asIso (Q.map ((T.mapHomologicalComplex _).map (toInjectiveModel P).hom))
  exact ⟨Plus.ι.mapIso (derivedByModel T P) ≪≫ e.symm⟩

private theorem onTop (K : CochainComplex (_root_.SheafOfModules.{u} (relativeFormsScalars f)) ℤ) :
    letI := relativeFormsSections_preservesZero f
    Nonempty (((Γₐ).mapHomologicalComplex _).obj (((basisEval f).mapHomologicalComplex _).obj K) ≅
      (((relativeFormsSections f).mapHomologicalComplex _).obj K).asFunctor.obj (op ⊤)) := by
  let := relativeFormsSections_preservesZero f
  let P := ((relativeFormsSections f).mapHomologicalComplex _).obj K
  let T := (lim : (X.Opensᵒᵖ ⥤ ModuleCat.{u} B) ⥤ _)
  let v := (limitRestriction (V := ModuleCat.{u} B) (r)).mapHomologicalComplex (.up ℤ)
  let t := v.app P
  have (i : ℤ) : IsIso (t.f i) := sections_pre (P.X i) (K.X i).isSheaf
  have : IsIso t := HomologicalComplex.Hom.isIso_of_components t
  let a : T ⟶ (CategoryTheory.evaluation _ _).obj (op ⊤) :=
    { app := fun D => limit.π D (op ⊤)
      naturality := fun _ _ g => limMap_π g (op ⊤) }
  have : IsIso a := (NatTrans.isIso_iff_isIso_app a).mpr
    (fun D => isIso_π_of_isInitial isTerminalTop.op D)
  exact ⟨(asIso t).symm ≪≫ (NatIso.mapHomologicalComplex (asIso a) (.up ℤ)).app P⟩

/-- The affine basis computes the selected Zariski de Rham resolution. -/
public theorem hypercohomology :
    letI := relativeFormsSections_preservesZero f
    let V := relativeFormsSections f ⋙ (Functor.whiskeringLeft _ _ _).obj (r)
    let P : CochainComplex.Plus (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} B) :=
      ⟨((V.mapHomologicalComplex _).obj (relativeDeRham f)).extend ComplexShape.embeddingUpNat,
        0, inferInstance⟩
    Nonempty (Plus.ι.obj ((Γₐ).rightDerivedFunctorPlus.obj (Plus.Q.obj P)) ≅
      zariskiDeRhamCohomology f) := by
  let := relativeFormsSections_preservesZero f
  intro V P
  let i := ComplexShape.embeddingUpNat
  let K := (exists_deRhamResolution f).choose
  let t := ((basisEval f).mapHomologicalComplex _).map
    (exists_deRhamResolution f).choose_spec.2.choose
  have ht : QuasiIso t := chart_resolution_quasi f
  let L : CochainComplex.Plus (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} B) :=
    (basisEval f).mapCochainComplexPlus.obj ⟨K.extend i, 0, inferInstance⟩
  let d := mapHomologicalComplexExtendIso (basisEval f) K i
  let a : P ⟶ L := ObjectProperty.homMk (extendMap t i ≫ d.hom)
  have : IsIso (Plus.Q.map a) := (isIso_iff_of_reflects_iso _ Plus.ι).mp
    ((isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_comp (extendMap t i) d.hom))
  have hK (j : ℤ) : Injective ((K.extend i).X j) := by
    by_cases h : ∃ n, i.f n = j
    · obtain ⟨n, hn⟩ := h
      exact Injective.of_iso (K.extendXIso i hn).symm
        ((exists_deRhamResolution f).choose_spec.1 n)
    · exact (K.isZero_extend_X i j (fun n e => h ⟨n,e⟩)).injective
  obtain ⟨e⟩ := acyclicIso (Γₐ) L (fun j => injective_acyclic f _ (hK j))
  obtain ⟨b⟩ := onTop f (K.extend i)
  exact ⟨Plus.ι.mapIso ((Γₐ).rightDerivedFunctorPlus.mapIso (asIso (Plus.Q.map a))) ≪≫
    e ≪≫ Q.mapIso b⟩
end Masullo.PartII.Chapter2.Basis
