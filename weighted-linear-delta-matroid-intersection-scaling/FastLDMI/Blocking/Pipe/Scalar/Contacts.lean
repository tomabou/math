import FastLDMI.Blocking.Pipe.Scalar.SeriesBill

/-! A row port carries its interval of coexistence. A queried column reads the underlying physical cell through that interval. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

structure Port (V : Type) where
  site : V
  start : ℕ
  stop : ℕ

structure Query (W : Type) where
  site : W
  time : ℕ

def opens (u : Port V) (z : Query W) := u.start < z.time ∧ z.time ≤ u.stop

instance (u : Port V) (z : Query W) : Decidable (opens u z) :=
  inferInstanceAs (Decidable (u.start < z.time ∧ z.time ≤ u.stop))

def cell (u : Buffer V W K) (r : Port V) (c : Query W) :=
  if opens r c then u.value r.site c.site else 0

def response (u : Buffer V W K) (rs : List (Port V)) (c : Query W) :=
  rs.map fun r => cell u r c

def projectRows (rs : List (Port V)) := walk (fun r : Port V => Result.mk r.site (fetch1+produce 1)) rs
def projectColumns (cs : List (Query W)) := walk (fun c : Query W => Result.mk c.site (fetch1+produce 1)) cs

@[simp] theorem projectRows_value (rs : List (Port V)) :
    (projectRows rs).value = rs.map Port.site := by simp [projectRows]

@[simp] theorem projectColumns_value (cs : List (Query W)) :
    (projectColumns cs).value = cs.map Query.site := by simp [projectColumns]

def localize (rows : Fin i → Port V) (cols : Fin j → Query W) (A : Mat K i j) (v : Fin j) :=
  walk (fun u => Result.mk (if opens (rows u) (cols v) then A u v else 0)
    (8*fetch1+2*test1+arith1+test1+produce 1)) (List.finRange i)

def maskTile (rs : List (Port V)) (cs : List (Query W)) (A : Mat K rs.length cs.length) :=
  let r := pack rs
  let c := pack cs
  let q := walk (localize r.value c.value A) (List.finRange cs.length)
  Result.mk q.value (callWith 1+r.cost+callWith 1+c.cost+callWith 4+q.cost+produce 1)

theorem map_range (xs : List V) (f : V → W) :
    (List.finRange xs.length).map (fun i => f (xs.get i)) = xs.map f := by
  rw [← List.ofFn_eq_map]
  simpa only [List.ofFn_get,Function.comp_def] using (List.map_ofFn xs.get f).symm

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
