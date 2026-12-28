import GMP.Trail.Answer
import GMP.Trail.Real

/-!
# Frozen path coordinates with a paid binary lifting table

* `Trail.prepare_checked` and `Trail.service` construct a library.
* `Trail.Valid.answer` reads a single coordinate.
* `Trail.Valid.outside_value` tests whether the path leaves a cut.
* `Trail.Valid.project_value` resolves an equal-level restriction
  into at most two original units.
* `mark_price`, `outside_price` and `project_price` bound actual query
  costs. `Trail.Valid.amount` identifies the number of doubling rows.
-/

