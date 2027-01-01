import PfaffianRecognition.Main
import PfaffianRecognition.Paper

/-!
# Finding Pfaffian Orientations in Polynomial Time

The main theorem is `Pfaffian.pfaffian_recognition_in_p`. For the
graph and sign conventions see `Pfaffian.matchingEquiv` and
`Pfaffian.termSign_eq`. For the common-center reduction see
`Pfaffian.bad_response` and `Pfaffian.center_complete`.
For the exact matching expansions in equation (2) of the paper, see
`Pfaffian.matching_expansions`.
-/

#print axioms Pfaffian.pfaffian_recognition_in_p
