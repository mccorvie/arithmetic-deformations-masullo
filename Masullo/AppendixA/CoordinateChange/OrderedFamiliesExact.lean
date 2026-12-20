module

public import Masullo.AppendixA.CoordinateChange.OrderedFamilies
import Masullo.AppendixA.CoordinateChange.OrderedFamiliesExact_Imports

public section
noncomputable section

namespace Masullo.ADI
open CategoryTheory Limits
open Masullo.ADII (h)
open scoped Classical ZeroObject

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "hat" =>
  Functor.mapHomologicalComplex ADII.ToricPresentation.hCompletion (ComplexShape.up ℕ)
local notation "res" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars (algebraMap S Sh)) (ComplexShape.up ℕ)

namespace FrameFamily

section

private theorem sw330_77_completion_iso (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (hK : ∀ n, IsAdicComplete Ih (K.X n)) :
    ∃ e : K ≅ (res).obj ((hat).obj K), ∀ n x,
      e.hom.f n x = AdicCompletion.of Ih (K.X n) x := by
  let unit (M : ModuleCat.{0} S) : M ⟶
      (ModuleCat.restrictScalars (algebraMap S Sh)).obj (ADII.ToricPresentation.hCompletion.obj M) :=
    ModuleCat.ofHom (X := M)
      (Y := (ModuleCat.restrictScalars (algebraMap S Sh)).obj (ADII.ToricPresentation.hCompletion.obj M))
      { toFun := AdicCompletion.of Ih M
        map_add' := map_add _
        map_smul' := fun a x => by
          change AdicCompletion.of Ih M (a • x) =
            (algebraMap S Sh a) • AdicCompletion.of Ih M x
          rw [IsScalarTower.algebraMap_smul Sh, map_smul] }
  let f : K ⟶ (res).obj ((hat).obj K) :=
    { f n := unit (K.X n)
      comm' i j _ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact AdicCompletion.map_of Ih (K.d i j).hom x }
  have instIsoComponents (n : ℕ) : IsIso (f.f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ((AdicCompletion.of_bijective_iff).2 (hK n))
  have instIso : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  exact ⟨asIso f, fun _ _ => rfl⟩

end

section
variable {ι : Type} [LinearOrder ι]
local notation "Faces" => {E : Finset ι // E.Nonempty}

/-- Paper: Complete Proposition A.3.4.3, p. 486. The canonical map from a completed
envelope complex to its termwise completion is an isomorphism after restriction of
scalars. It gives the completed-base realization of the same envelope. -/
theorem face_completion_iso (A : FrameFamily ι) (E : Faces) (s : (A.flag E).Selectors) :
    let K := (A.face E s).complex
    ∃ e : K ≅ (res).obj ((hat).obj K), ∀ n x,
      e.hom.f n x = AdicCompletion.of Ih (K.X n) x := by
  let F := A.flag E
  let T := A.face E s
  have hne : (Finset.univ : Finset (Fin ((E.val.card - 1) + 1))).Nonempty :=
    ⟨0, Finset.mem_univ _⟩
  have hr : T.data.RegularEquations := by
    have heq := (F.exists_face s Finset.univ hne).choose_spec.2.1
    have hreg := F.equations_regular s Finset.univ hne
    rw [← heq] at hreg
    exact hreg
  have hI : Ideal.map (algebraMap S P[T.vars]) Ih = hIdeal P[T.vars] := by
    rw [hIdeal, Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  have instFaceCoefficientComplete : IsAdicComplete Ih T.data.completedModule :=
    (IsAdicComplete.map_algebraMap_iff Ih T.data.completedModule).mp
      (hI ▸ Presentation.completed_complete T.data hr)
  refine sw330_77_completion_iso T.complex fun n => ?_
  change IsAdicComplete Ih ((Fin n ↪o Fin T.vars) → T.data.completedModule)
  exact IsAdicComplete.pi _ _

end

section

variable {ι : Type} [LinearOrder ι]
local notation "Faces" => {E : Finset ι // E.Nonempty}

private def w356_16_Q : CochainComplex (ModuleCat.{0} Sh) ℕ ⥤
    DerivedCategory (ModuleCat.{0} Sh) :=
  ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh) ⋙ DerivedCategory.Q

local notation "Qh" => w356_16_Q
local notation "Ihat" => Ideal.span {algebraMap S Sh h}
local notation "restrictBase" => ModuleCat.restrictScalars (algebraMap S Sh)

private theorem w356_16_complete_complex (K : CochainComplex (ModuleCat.{0} S) ℕ) :
    IsDerivedComplete Ihat ((Qh).obj ((hat).obj K)) := by
  let L := ((hat).obj K).extend ComplexShape.embeddingUpNat
  have hL (j : ℤ) : IsDerivedCompleteModule Ihat (L.X j) := by
    by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
    · obtain ⟨n, hn⟩ := hj
      refine IsDerivedCompleteModule.of_iso ?_ (((hat).obj K).extendXIso
        ComplexShape.embeddingUpNat hn).symm
      apply (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective Sh Ihat _).1
      change IsAdicComplete Ihat (AdicCompletion Ih (K.X n))
      exact (IsAdicComplete.span_algebraMap_iff h).2
        (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
    · have : Subsingleton (L.X j) := ModuleCat.isZero_iff_subsingleton.mp
        (((hat).obj K).isZero_extend_X ComplexShape.embeddingUpNat j (fun i hi => hj ⟨i, hi⟩))
      exact IsDerivedCompleteModule.of_subsingleton _
  refine (isDerivedComplete_iff_forall_isDerivedCompleteModule_homology Ihat
    (DerivedCategory.Q.obj L)).2 fun j => ?_
  exact (IsDerivedCompleteModule.homology L hL j).of_iso
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) j).symm.app L)

private theorem w356_16_completion_quasiIso {K L : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : K ⟶ L)
    (eK : K ≅ (res).obj ((hat).obj K))
    (eL : L ≅ (res).obj ((hat).obj L))
    (hK : ∀ n x, eK.hom.f n x = AdicCompletion.of Ih (K.X n) x)
    (hL : ∀ n x, eL.hom.f n x = AdicCompletion.of Ih (L.X n) x)
    [QuasiIso f] : QuasiIso ((hat).map f) := by
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (restrictBase)).1
  have hn : eK.hom ≫ (res).map ((hat).map f) = f ≫ eL.hom := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change AdicCompletion.map Ih (f.f n).hom (eK.hom.f n x) = eL.hom.f n (f.f n x)
    rw [hK, hL, AdicCompletion.map_of]
  rw [← quasiIso_iff_comp_left eK.hom _, hn]
  infer_instance

private theorem w356_16_face_quasiIso (A : FrameFamily ι) {E G : Faces}
    {sE : (A.flag E).Selectors} {sG : (A.flag G).Selectors}
    (f : (A.face E sE).complex ⟶ (A.face G sG).complex) [QuasiIso f] :
    QuasiIso ((hat).map f) := by
  obtain ⟨eE, hE⟩ := A.face_completion_iso E sE
  obtain ⟨eG, hG⟩ := A.face_completion_iso G sG
  exact w356_16_completion_quasiIso f eE eG hE hG

private theorem w356_16_Q_iso {K L : CochainComplex (ModuleCat.{0} Sh) ℕ} (f : K ⟶ L) [QuasiIso f] :
    IsIso ((Qh).map f) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := _)).2
    ((HomologicalComplex.quasiIso_extendMap_iff _ _).2 inferInstance)

private theorem w356_16_diagram_completion [Nonempty ι] (A : FrameFamily ι)
    (s : ∀ E : Faces, (A.flag E).Selectors)
    (D : Faces ⥤ CochainComplex (ModuleCat.{0} S) ℕ)
    (e : ∀ E, D.obj E ≅ (A.face E (s E)).complex)
    (hD : ∀ (E G : Faces) (a : E ⟶ G), QuasiIso (D.map a)) :
    let K := D ⋙ hat
    IsDerivedComplete Ihat ((Qh).obj (colimit K)) ∧
      (∀ E, IsIso ((Qh).map ((hat).map (e E).inv ≫ colimit.ι K E))) := by
  let K := D ⋙ hat
  let sing (i : ι) : Faces := ⟨{i}, Finset.singleton_nonempty i⟩
  have hK (E G : Faces) (a : E ⟶ G) : QuasiIso (K.map a) := by
    have := hD E G a
    have hf := w356_16_face_quasiIso A ((e E).inv ≫ D.map a ≫ (e G).hom)
    rw [Functor.map_comp, Functor.map_comp, quasiIso_iff_comp_left, quasiIso_iff_comp_right] at hf
    exact hf
  have hι (E : Faces) : QuasiIso (colimit.ι K E) := by
    obtain ⟨i, hi⟩ := E.property
    let a : sing i ⟶ E := homOfLE (Finset.singleton_subset_iff.mpr hi)
    have instQuasiIso : QuasiIso (K.map a) := hK _ _ a
    rw [← quasiIso_iff_comp_left (K.map a), colimit.w]
    exact face_colimit K hK i
  let E := sing (Classical.arbitrary ι)
  have instQuasiIso : QuasiIso (colimit.ι K E) := hι E
  have instIso : IsIso ((Qh).map (colimit.ι K E)) := w356_16_Q_iso _
  refine ⟨DerivedCompleteRecurrence.isDerivedComplete_of_iso
    (asIso ((Qh).map (colimit.ι K E))) (w356_16_complete_complex (D.obj E)), fun G => ?_⟩
  have instQuasiIso : QuasiIso (colimit.ι K G) := hι G
  have instIso : IsIso ((Qh).map (colimit.ι K G)) := w356_16_Q_iso _
  rw [Functor.map_comp]
  infer_instance

private theorem w356_16_vertex_face (A : FrameFamily ι) (E : Faces)
    (s : (A.flag E).Selectors) (k : Fin ((E.val.card - 1) + 1)) (i : ι)
    (hi : (enumerate E k).val = i) :
    ∃ (f : (A.vertex i).complex ⟶ (A.face E s).complex)
      (v : Fin (A.vertex i).vars → Fin (A.face E s).vars),
      (A.vertex i).toPolynomialPresentation.IsInclusion (A.face E s) v f ∧
      (∀ k' j l, (enumerate E k').val = i → j.val = l.val → v j = A.varSlot E k' l) ∧
      QuasiIso f := by
  subst i
  obtain ⟨u, hu, _⟩ := A.comparison_in_face E s
  refine ⟨u k, A.varSlot E k, (hu k).1, ?_, (hu k).2⟩
  intro k' j l hk hjl
  have hkk' : k' = k := (enumerate E).injective (Subtype.ext hk)
  subst k'
  rw [Fin.ext hjl]

private theorem w356_16_vertex_quasiIso (A : FrameFamily ι) (i : ι) {E : Faces}
    {s : (A.flag E).Selectors}
    (f : (A.vertex i).complex ⟶ (A.face E s).complex) [QuasiIso f] :
    QuasiIso ((hat).map f) := by
  obtain ⟨eG, hG⟩ := A.face_completion_iso E s
  -- Use termwise completeness of the framed presentation just as for the face.
  let T := A.vertex i
  have hc : IsAdicComplete Ih T.data.completedModule :=
    (IsAdicComplete.span_algebraMap_iff h).1 (Presentation.completed_complete T.data T.regular)
  obtain ⟨eT, hT⟩ := sw330_77_completion_iso T.complex fun n => by
    change IsAdicComplete Ih ((Fin n ↪o Fin T.vars) → T.data.completedModule)
    exact IsAdicComplete.pi _ _
  exact w356_16_completion_quasiIso f eT eG hT hG

local notation "Idx[" E "]" => Fin ((Finset.card (Subtype.val E) - 1) + 1)

/-- Locate a vertex by its label in the increasing enumeration of a face. -/
private def w356_16_position (E : Faces) (i : ι) (hi : i ∈ E.val) : Idx[E] :=
  (enumerate E).symm ⟨i, hi⟩

private theorem w356_16_position_spec (E : Faces) (i : ι) (hi : i ∈ E.val) :
    (enumerate E (w356_16_position E i hi)).val = i :=
  congrArg Subtype.val ((enumerate E).apply_symm_apply ⟨i, hi⟩)

private def w356_16_index {E G : Faces} (a : E ⟶ G) (i : Idx[E]) : Idx[G] :=
  w356_16_position G (enumerate E i).val (leOfHom a (enumerate E i).property)

private theorem w356_16_index_spec {E G : Faces} (a : E ⟶ G) (i : Idx[E]) :
    (enumerate G (w356_16_index a i)).val = (enumerate E i).val :=
  w356_16_position_spec _ _ _

private theorem w356_16_index_mono {E G : Faces} (a : E ⟶ G) : StrictMono (w356_16_index a) := by
  intro i j hij
  apply (enumerate G).lt_iff_lt.mp
  show (enumerate G (w356_16_index a i)).val < (enumerate G (w356_16_index a j)).val
  rw [w356_16_index_spec a i, w356_16_index_spec a j]
  exact (enumerate E).strictMono hij

private theorem w356_16_slots_ext (A : FrameFamily ι) {E : Faces} {B : Type}
    {v w : Fin ((A.flag E).faceSize Finset.univ) → B}
    (hv : ∀ i t, v (A.varSlot E i t) = w (A.varSlot E i t))
    (hp : ∀ i j (hij : i < j), v (A.pairSlot E hij) = w (A.pairSlot E hij)) :
    v = w := by
  funext k
  obtain ⟨x, rfl⟩ := ((A.flag E).faceIndex Finset.univ).surjective k
  rcases x with ⟨⟨i, _⟩, t⟩ | ⟨⟨⟨i, _⟩, ⟨j, _⟩⟩, hij⟩
  · exact hv i t
  · exact hp i j hij

private def w356_16_diagram (A : FrameFamily ι)
    (s : ∀ E : Faces, (A.flag E).Selectors)
    (v : ∀ (E G : Faces), (E ⟶ G) → Fin (A.face E (s E)).vars → Fin (A.face G (s G)).vars)
    (u : ∀ (E G : Faces), (E ⟶ G) → ((A.face E (s E)).complex ⟶ (A.face G (s G)).complex))
    (hu : ∀ E G a, (A.face E (s E)).IsInclusion (A.face G (s G)) (v E G a) (u E G a))
    (hv : ∀ E G a i k j l, (enumerate E i).val = (enumerate G k).val → j.val = l.val →
      v E G a (A.varSlot E i j) = A.varSlot G k l)
    (hp : ∀ E G a i j k l (hij : i < j) (hkl : k < l),
      (enumerate E i).val = (enumerate G k).val → (enumerate E j).val = (enumerate G l).val →
      v E G a (A.pairSlot E hij) = A.pairSlot G hkl) :
    Faces ⥤ CochainComplex (ModuleCat.{0} S) ℕ := by
  have hid (E : Faces) : u E E (𝟙 E) = 𝟙 _ := by
    have h : v E E (𝟙 E) = id := w356_16_slots_ext A (E := E)
      (fun i t ↦ hv E E (𝟙 E) i i t t rfl rfl)
      (fun i j hij ↦ hp E E (𝟙 E) i j i j hij hij rfl rfl)
    exact PolynomialPresentation.IsInclusion.eq_of_same_variables _ _ _ _ _ (hu E E (𝟙 E))
      (PolynomialPresentation.IsInclusion.identity _ _ (congrFun h))
  have hcomp {E G H : Faces} (a : E ⟶ G) (b : G ⟶ H) : u E H (a ≫ b) = u E G a ≫ u G H b := by
    apply PolynomialPresentation.IsInclusion.eq_of_same_variables _ _ _ _ _ (hu E H (a ≫ b))
    refine PolynomialPresentation.IsInclusion.compose (A.face E (s E)) (A.face G (s G))
      (A.face H (s H)) (v E G a) (v G H b) (v E H (a ≫ b))
      (congrFun (w356_16_slots_ext A (E := E) (v := v E H (a ≫ b))
        (w := v G H b ∘ v E G a) ?_ ?_)) _ _ (hu E G a) (hu G H b)
    · intro i t
      let j := w356_16_index a i
      let k := w356_16_index b j
      have hj := (w356_16_index_spec a i).symm
      have hk := (w356_16_index_spec b j).symm
      let tj := Fin.cast (congrArg (fun i ↦ (A.vertex i).vars) hj) t
      let tk := Fin.cast (congrArg (fun i ↦ (A.vertex i).vars) hk) tj
      exact (hv E H (a ≫ b) i k t tk (hj.trans hk) rfl).trans
        ((hv G H b j k tj tk hk rfl).symm.trans
          (congrArg (v G H b) (hv E G a i j t tj hj rfl).symm))
    · intro i j hij
      let k := w356_16_index a i
      let l := w356_16_index a j
      have hkl := w356_16_index_mono a hij
      have hmn := w356_16_index_mono b hkl
      have hi := (w356_16_index_spec a i).symm
      have hj := (w356_16_index_spec a j).symm
      have hk := (w356_16_index_spec b k).symm
      have hl := (w356_16_index_spec b l).symm
      exact (hp E H (a ≫ b) i j _ _ hij hmn (hi.trans hk) (hj.trans hl)).trans
        ((hp G H b k l _ _ hkl hmn hk hl).symm.trans
          (congrArg (v G H b) (hp E G a i j k l hij hkl hi hj).symm))
  exact { obj := fun E ↦ (A.face E (s E)).complex
          map := fun {E G} a ↦ u E G a
          map_id := hid
          map_comp := hcomp }

private theorem w356_16_arrow_quasiIso (A : FrameFamily ι) {E G : Faces}
    (sE : (A.flag E).Selectors) (sG : (A.flag G).Selectors) (a : E ⟶ G)
    (v : Fin (A.face E sE).vars → Fin (A.face G sG).vars)
    (u : (A.face E sE).complex ⟶ (A.face G sG).complex)
    (hu : (A.face E sE).IsInclusion (A.face G sG) v u)
    (hv : ∀ i k j l, (enumerate E i).val = (enumerate G k).val → j.val = l.val →
      v (A.varSlot E i j) = A.varSlot G k l) : QuasiIso u := by
  let k : Idx[E] := 0
  let l := w356_16_index a k
  let i := (enumerate E k).val
  have he : (enumerate E k).val = i := rfl
  have hg : (enumerate G l).val = i := w356_16_index_spec a k
  obtain ⟨fE, vE, hfE, hlE, hqE⟩ := w356_16_vertex_face A E sE k i he
  obtain ⟨fG, vG, hfG, hlG, hqG⟩ := w356_16_vertex_face A G sG l i hg
  have hcomp (j : Fin (A.vertex i).vars) : vG j = v (vE j) := by
    let jE := Fin.cast (congrArg (fun t ↦ (A.vertex t).vars) he.symm) j
    let jG := Fin.cast (congrArg (fun t ↦ (A.vertex t).vars) hg.symm) j
    exact (hlG l j jG hg rfl).trans ((hv k l jE jG (he.trans hg.symm) rfl).symm.trans
      (congrArg v (hlE k j jE he rfl).symm))
  have hf : fE ≫ u = fG := PolynomialPresentation.IsInclusion.eq_of_same_variables _ _ _ _ _
    (PolynomialPresentation.IsInclusion.compose _ _ _ _ _ _ hcomp _ _ hfE hu) hfG
  have instQuasiIso : QuasiIso fE := hqE
  rw [← quasiIso_iff_comp_left fE u, hf]
  exact hqG

private theorem w356_16_diagram_of_compatible (A : FrameFamily ι)
    (s : ∀ E : Faces, (A.flag E).Selectors)
    (sel : ∀ {i j : ι}, i < j → P[(A.vertex i).vars + (A.vertex j).vars])
    (compatible : ∀ E i j (hij : i < j) (h' : (enumerate E i).val < (enumerate E j).val),
      (s E).value hij = sel h') :
    ∃ (D : Faces ⥤ CochainComplex (ModuleCat.{0} S) ℕ)
      (e : ∀ E, D.obj E ≅ (A.face E (s E)).complex),
      (∀ (E G : Faces) (a : E ⟶ G),
        QuasiIso (D.map a) ∧ ∃ v, (A.face E (s E)).IsInclusion (A.face G (s G)) v
            ((e E).inv ≫ D.map a ≫ (e G).hom) ∧
          (∀ i k j l, (enumerate E i).val = (enumerate G k).val → j.val = l.val →
            v (A.varSlot E i j) = A.varSlot G k l) ∧
          ∀ i j k l (hij : i < j) (hkl : k < l),
            (enumerate E i).val = (enumerate G k).val →
            (enumerate E j).val = (enumerate G l).val →
            v (A.pairSlot E hij) = A.pairSlot G hkl) := by
  choose v u hu hv hp using fun (E G : Faces) (a : E ⟶ G) ↦
    A.face_inclusion_of_compatible s sel compatible a
  let D := w356_16_diagram A s v u hu hv hp
  refine ⟨D, fun E ↦ Iso.refl _, ?_⟩
  intro E G a
  refine ⟨w356_16_arrow_quasiIso A (s E) (s G) a (v E G a) (u E G a) (hu E G a) (hv E G a),
    v E G a, ?_, hv E G a, hp E G a⟩
  change (A.face E (s E)).IsInclusion (A.face G (s G)) (v E G a)
    (𝟙 ((A.face E (s E)).complex) ≫ u E G a ≫ 𝟙 ((A.face G (s G)).complex))
  simpa only [Category.id_comp, Category.comp_id] using hu E G a

/-- Paper: Complete Proposition A.3.4.3, p. 486. Clause c4. For compatible lifts of the
diagonal idempotents, the ordinary colimit over the finite nonempty faces, as in
(A.3.4.8), represents one derived h-complete complex. The face cocone maps and the
maps from the framed chart complexes induced by their sections are isomorphisms in D(Ŝ). -/
theorem common_complex_derivedComplete [Nonempty ι] (A : FrameFamily ι)
    (sel : ∀ {i j : ι}, i < j → P[(A.vertex i).vars + (A.vertex j).vars])
    (s : ∀ E : Faces, (A.flag E).Selectors)
    (_compatible : ∀ E i j (hij : i < j) (h' : (enumerate E i).val < (enumerate E j).val),
      (s E).value hij = sel h') :
    let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh) ⋙ DerivedCategory.Q
    ∃ (D : Faces ⥤ CochainComplex (ModuleCat.{0} S) ℕ)
      (e : ∀ E, D.obj E ≅ (A.face E (s E)).complex),
      (∀ (E G : Faces) (a : E ⟶ G),
        ∃ v, (A.face E (s E)).IsInclusion (A.face G (s G)) v
            ((e E).inv ≫ D.map a ≫ (e G).hom) ∧
          (∀ i k j l, (enumerate E i).val = (enumerate G k).val → j.val = l.val →
            v (A.varSlot E i j) = A.varSlot G k l) ∧
          ∀ i j k l (hij : i < j) (hkl : k < l),
            (enumerate E i).val = (enumerate G k).val →
            (enumerate E j).val = (enumerate G l).val →
            v (A.pairSlot E hij) = A.pairSlot G hkl) ∧
      let K := D ⋙ hat
      IsDerivedComplete (Ideal.span {algebraMap S Sh h}) (Q.obj (colimit K)) ∧
      (∀ E, IsIso (Q.map ((hat).map (e E).inv ≫ colimit.ι K E))) ∧
      let sing := fun i : ι => (⟨{i}, Finset.singleton_nonempty i⟩ : Faces)
      ∃ u : ∀ i, (A.vertex i).complex ⟶ D.obj (sing i),
        (∀ i, ∃ v, (A.vertex i).toPolynomialPresentation.IsInclusion
            (A.face (sing i) (s (sing i))) v (u i ≫ (e (sing i)).hom) ∧
          ∀ k j l, j.val = l.val → v j = A.varSlot (sing i) k l) ∧
        ∀ i, IsIso (Q.map ((hat).map ((A.vertex i).j ≫ u i) ≫ colimit.ι K (sing i))) := by
  obtain ⟨D, e, hD⟩ := w356_16_diagram_of_compatible A s sel _compatible
  have hq (E G : Faces) (a : E ⟶ G) := (hD E G a).1
  obtain ⟨hc, hE⟩ := w356_16_diagram_completion A s D e hq
  let K := D ⋙ hat
  let sing := fun i : ι => (⟨{i}, Finset.singleton_nonempty i⟩ : Faces)
  have hsingleton (i : ι) (k : Fin (((sing i).val.card - 1) + 1)) :
      (enumerate (sing i) k).val = i :=
    Finset.mem_singleton.1 (enumerate (sing i) k).property
  choose f v hv hlabel hqf using fun i =>
    w356_16_vertex_face A (sing i) (s (sing i)) 0 i (hsingleton i 0)
  let u (i : ι) := f i ≫ (e (sing i)).inv
  refine ⟨D, e, fun E G a => (hD E G a).2, hc, hE, u, ?_, ?_⟩
  · intro i
    refine ⟨v i, ?_, fun k j l h => hlabel i k j l (hsingleton i k) h⟩
    change (A.vertex i).toPolynomialPresentation.IsInclusion (A.face (sing i) (s (sing i)))
      (v i) (u i ≫ (e (sing i)).hom)
    simpa only [u, Category.assoc, Iso.inv_hom_id, Category.comp_id] using hv i
  · intro i
    have hqfi : QuasiIso (f i) := hqf i
    have hqhi : QuasiIso ((hat).map (f i)) := w356_16_vertex_quasiIso A i (f i)
    have hj : IsIso ((Qh).map ((hat).map (A.vertex i).j)) := (A.vertex i).isIso_j
    have hf : IsIso ((Qh).map ((hat).map (f i))) := w356_16_Q_iso _
    have hEi : IsIso ((Qh).map ((hat).map (e (sing i)).inv ≫ colimit.ι K (sing i))) :=
      hE (sing i)
    change IsIso ((Qh).map ((hat).map ((A.vertex i).j ≫ u i) ≫ colimit.ι K (sing i)))
    have he : (hat).map ((A.vertex i).j ≫ u i) ≫ colimit.ι K (sing i) =
        (hat).map (A.vertex i).j ≫ (hat).map (f i) ≫
          ((hat).map (e (sing i)).inv ≫ colimit.ι K (sing i)) := by
      simp only [u, Functor.map_comp, Category.assoc]
    rw [he, Functor.map_comp (Qh), Functor.map_comp (Qh)]
    infer_instance

end

/-- Paper: Complete Proposition A.3.4.3, p. 486. Clause c4 for the zero algebra.
The zero complex is derived h-complete, and the canonical map from each chart complex
to it is an isomorphism in D(Ŝ). -/
theorem common_complex_derivedComplete_zero {ι : Type} [Nonempty ι]
    (R : CommAlgCat.{0} S) [Subsingleton R] (dim : ι → ℕ) (g : ∀ i, Chart S R (dim i)) :
    let K : DerivedCategory (ModuleCat.{0} Sh) := 0
    IsDerivedComplete (Ideal.span {algebraMap S Sh h}) K ∧
      ∀ i, IsIso (0 : overHat.obj (g i).complex ⟶ K) := by
  refine ⟨?_, ?_⟩
  · intro a _
    apply isDerivedCompleteAt_of_isNilpotent
    refine ⟨1, ?_⟩
    rw [pow_one]
    ext
  · intro i
    have hcoeff : Subsingleton (AdicCompletion (hIdeal R) R) :=
      ⟨fun x y => AdicCompletion.ext fun n => Subsingleton.elim _ _⟩
    have hK : IsZero (g i).complex := by
      rw [IsZero.iff_id_eq_zero]
      ext n x
      exact funext fun _ => Subsingleton.elim _ _
    have instOverHatZero : overHat.PreservesZeroMorphisms :=
      inferInstanceAs (((hat) ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙
        DerivedCategory.Q).PreservesZeroMorphisms)
    exact (overHat.map_isZero hK).isIso (isZero_zero _) _

/-- The three translated charts on the polynomial line admit compatible diagonal lifts
over the entire face diagram. -/
theorem common_complex_derivedComplete_witness :
    ∃ (A : FrameFamily (Fin 3)) (e : A.ring ≃ₐ[S] P[1])
      (sel : ∀ {i j : Fin 3}, i < j → P[(A.vertex i).vars + (A.vertex j).vars])
      (s : ∀ E : {E : Finset (Fin 3) // E.Nonempty}, (A.flag E).Selectors),
      (∀ i, ∃ j, e ((A.frame i).map (MvPolynomial.X j)) = MvPolynomial.X 0 + (i.val : P[1])) ∧
      ∀ E i j (hij : i < j) (h' : (enumerate E i).val < (enumerate E j).val),
        (s E).value hij = sel h' := by
  obtain ⟨A, e, hcharts, _⟩ := translated_family_witness
  obtain ⟨sel, s, _, _, compatible, _⟩ := A.common_complex
  exact ⟨A, e, sel, s, hcharts, compatible⟩

end FrameFamily
end Masullo.ADI
