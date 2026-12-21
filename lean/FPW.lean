import FPW.ForwardMap
import FPW.RealPlane
import FPW.IncidentMiddle
import FPW.RegularSeriesShapeAnalytic
import FPW.FocusWall

/-!
# Fixed-incidence sound-soft scattering in two dimensions

* `FPW.explicit_counterexamples` states the physical conclusion without
  any project-specific hypotheses or geometric predicates.
* `FPW.physical_counterexamples` records the common disk array.
* `FPW.real_plane_counterexamples` displays all equations in ℝ × ℝ.
* `FPW.Solution.sameData` and `FPW.farFieldMap_not_injective` prove
  well-definedness and noninjectivity on the realizable obstacles.
* `FPW.nonunique_at` and `FPW.refutation` give the negative answer.
-/
