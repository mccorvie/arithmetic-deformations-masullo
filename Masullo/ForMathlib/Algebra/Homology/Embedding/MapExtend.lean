module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Additive

/-! Additive functors commute with the extension of complexes along an embedding. -/

public section
noncomputable section

open CategoryTheory Limits ZeroObject

namespace HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex C c) (e : c.Embedding c')

/-- Componentwise comparison for `mapExtendIso`. -/
def mapExtendXIso : ∀ o : Option ι,
    F.obj (extend.X K o) ≅ extend.X ((F.mapHomologicalComplex c).obj K) o
  | some _ => Iso.refl _
  | none => (F.map_isZero (Limits.isZero_zero C)).iso (Limits.isZero_zero D)

theorem mapExtendXIso_comm (a b : Option ι) :
    (mapExtendXIso F K a).hom ≫ extend.d ((F.mapHomologicalComplex c).obj K) a b =
      F.map (extend.d K a b) ≫ (mapExtendXIso F K b).hom := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp [extend.d]
  · simp [extend.d]
  · simp [extend.d]
  · simp [extend.d, mapExtendXIso]

/-- Applying an additive functor commutes with extending a complex along an embedding. -/
def mapExtendIso :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e :=
  Hom.isoOfComponents (fun i' => mapExtendXIso F K (e.r i'))
    (fun i' j' _ => mapExtendXIso_comm F K (e.r i') (e.r j'))

/-- The map on a degree of the extended complex is the corresponding component. -/
theorem mapExtendIso_hom_f (i' : ι') :
    (mapExtendIso F K e).hom.f i' = (mapExtendXIso F K (e.r i')).hom := by rfl

/-- On an original degree the component is the identity. -/
theorem mapExtendXIso_hom_some (i : ι) :
    (mapExtendXIso F K (some i)).hom = 𝟙 (F.obj (K.X i)) := by rfl

end HomologicalComplex
