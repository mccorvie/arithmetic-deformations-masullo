module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralAdamsNatural
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangePush
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeSpecialize
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeSteps
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralNormalization

/-!
# General nearby cycles on the formal étale site

Complete, Theorem II.3.8.4.1, pp. 211–212. The declarations below are in
`Masullo.Foundations.PrismaticSite.NearbyAssembly`.

* `nearby_general` and `adamsNearby` prove descent and invertibility of the
  specified map on a smooth formal target and the completed Adams pullback.
* `nearbyIso` has underlying morphism `bsNearbyMap`. The equations
  `nearbyIso_descend`, `nearbyIso_transition`, `nearbyIso_step` and
  `nearbyIso_affine` give its normalization. `nearbyIso_formalDescent`
  computes the restriction after the affine transports. The statements for
  `adamsNearbyIso` use the composite formal base change.
* `Change.nearbyIso_natural` treats any morphism of formal targets over a
  prism map. `Change.bsNearbyMap_natural` states the same equality for the
  named arrows. `adamsNearbyIso_natural` applies it to scheme morphisms
  and further perfect base change together.
* `Change.pushIso` identifies the derived formal direct image.
  `Change.genericChange_analytic` computes restriction by the generic
  adjunction. `Change.fixedPull_unique` characterizes the pullback on fixed
  fibres by its unit. The two maps commute with coefficient reduction.
-/

public section
