module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericNaturalResolution
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidDescent_WithoutArc

/-! Complete II.3.8.4.1, p. 211. Arc recovery computes the specified affine arrow. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericNatural

open CategoryTheory Limits Opposite HomologicalComplex TauCeti Reflection LiftConstants
open PrimeComparison PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough
universe u

local notation "N" => ComplexShape.embeddingUpNat
local notation "Z" => ComplexShape.up ℤ

section

variable {C D V : Type*} [Category* C] [Category* D] [Category* V]
  {b : D} (G : C ⥤ Over b) (K : GrothendieckTopology D)
  [G.IsCoverDense (K.over b)] [G.IsLocallyFull (K.over b)]

private theorem transfer {X Y : Type*} {f g : X → Y} (h : Function.Bijective f)
    (e : ∀ x, f x = g x) : Function.Bijective g := funext e ▸ h

private theorem dense_sections (F : Sheaf K V)
    [HasLimit (G.op ⋙ (Over.forget b).op ⋙ F.obj)]
    (f : F.obj.obj (op b) ⟶ limit (G.op ⋙ (Over.forget b).op ⋙ F.obj))
    (hf : ∀ X, f ≫ limit.π _ X = F.obj.map (G.obj X.unop).hom.op) : IsIso f := by
  let W := (K.overPullback V b).obj F
  let h := limitOfDiagramInitial (Over.mkIdTerminal (X := b)).op W.obj
  apply isIso_of_yoneda_map_bijective
  intro A
  let e := (limit.isLimit (G.op ⋙ (Over.forget b).op ⋙ F.obj)).homEquiv (W := A)
  apply (Function.Bijective.of_comp_iff' e.bijective _).mp
  have r := Functor.whiskerLeft_obj_map_bijective_of_isCoverDense (K.over b) G
    ((Functor.const _).obj A) W.obj W.property
  have hn := r.comp (h.homEquiv (W := A)).bijective
  refine transfer hn ?_
  intro g
  apply NatTrans.ext
  funext X
  symm
  change (g ≫ f) ≫ limit.π _ X =
    g ≫ F.obj.map (Over.mkIdTerminal.from (G.obj X.unop)).left.op
  rw [Category.assoc, hf, Over.mkIdTerminal_from_left]

end

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) (B : CommAlgCat.{u} (T ⧸ P.ideal))

local notation "b" => CommRingCat.of B
local notation "G" => MarkedCover.forget p B
local notation "K" => GrothendieckTopology.over (topology (Subtype.val p)) (op b)
variable {I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ}

/-- Restrict an arc sheaf to the residue markings and take compatible families. -/
@[expose] def family (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (F : Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) :
    F.obj.obj (op (op b)) ⟶ (ResidueFibre.sections p B).obj ((MarkedCover.pull P B hp).obj F) :=
  limit.lift ((G).op ⋙ (Over.forget (op b)).op ⋙ F.obj) ⟨F.obj.obj (op (op b)), {
    app := fun X ↦ F.obj.map ((G).obj X.unop).hom.op
    naturality := by
      intro X Y g
      change 𝟙 _ ≫ _ = _ ≫ F.obj.map ((G).map g.unop).left.op
      rw [Category.id_comp, ← Functor.map_comp, ← op_comp, Over.w] }⟩

theorem family_pi (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (F : Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) (X : ((tests p B).FullSubcategory)ᵒᵖᵒᵖ) :
    family P B hp F ≫ limit.π ((MarkedCover.pull P B hp).obj F).obj X =
      F.obj.map ((G).obj X.unop).hom.op := by
  unfold family
  exact limit.lift_π _ _

theorem family_iso (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (F : Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) : IsIso (family P B hp F) := by
  have := MarkedCover.dense (B := B) P hp
  have := Functor.IsDenseSubsite.isCoverDense (testTopology p B) K G
  have := Functor.IsDenseSubsite.isLocallyFull (testTopology p B) K G
  exact dense_sections G (topology.{u} p.val) F (family P B hp F) (family_pi P B hp F)

/-- Restriction to markings on the cochain model of arc sections. -/
@[expose] def families (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ) :
    ((ArcResolution.sections I).obj b).extend N ⟶
      ((ResidueFibre.sections p B).mapHomologicalComplex Z).obj (onMarked P B hp I).obj where
  f i := family P B hp ((arcTerms I).X i)
  comm' i j _ := by
    let F := arcTerms I
    apply limit.hom_ext
    intro X
    change (family P B hp (F.X i) ≫ limMap (((MarkedCover.pull P B hp).map (F.d i j)).hom)) ≫ _ =
      ((F.d i j).hom.app (op (op b)) ≫ family P B hp (F.X j)) ≫ _
    erw [Category.assoc, limMap_π, ← Category.assoc, family_pi, Category.assoc, family_pi]
    exact (F.d i j).hom.naturality ((G).obj X.unop).hom.op

theorem families_iso (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ) : IsIso (families P B hp I) := by
  have h (i : ℤ) : IsIso ((families P B hp I).f i) := family_iso P B hp ((arcTerms I).X i)
  exact Hom.isIso_of_components _

/-- Before localization the recovery square commutes at each individual marking. -/
theorem resolved_eq (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) :
    GenericUnit.resolved (replace P B hp t) =
      extendMap ((ArcResolution.recovery t).app b) N ≫ families P B hp I := by
  apply Hom.ext
  funext i
  apply limit.hom_ext
  intro X
  let Y := X.unop.unop
  change _ ≫ limit.π _ (op (op Y)) = _ ≫ limit.π _ (op (op Y))
  erw [GenericUnit.projection, replace_app, comp_f, Category.assoc]
  let g := (Generic.perfectMarking p B).app Y
  have h := (ArcResolution.recovery t).naturality g
  erw [family_pi P B hp ((arcTerms I).X i)]
  have a := congrArg (fun f ↦ (extendMap f N).f i) h
  simp only [extendMap_comp, comp_f] at a
  exact a

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The specified generic comparison
is invertible at every precision, even without smoothness or a point of the generic fibre. -/
theorem comparison_isIso (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    IsIso ((FiniteFixed.derivedReduction (p.val ^ r)).map (GenericUnit.comparison p B)) := by
  obtain ⟨I, hi, t, ht⟩ := ArcResolution.exists_injective.{u} p.val
  have h (i : ℤ) := onMarked_injective P B (I := I) hp i
  apply (GenericUnit.comparison_iff _ (replace P B hp t) (replace_quasi P B hp t ht)).mpr
  have := families_iso P B hp I
  erw [resolved_eq, Functor.map_comp, quasiIso_iff_comp_right]
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  exact ArcComparison.recovery_of_descent _ (NeZero.ne (p.val ^ r)) t ht
    (RigidDescent.generic_withoutArc _ _) _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericNatural
