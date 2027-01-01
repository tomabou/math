import FastLDMI.Execution.Control.Widths

/-!
# Arithmetic behind the nine dimensions

The powers themselves already have individual event lists. This file
generates their arguments with one shared computation of each exponent,
then includes the calls and return fields. The clock is bounded by the
declared clock using at most 77 actions outside the multiplication loops.
-/

namespace FastLDMI.Steps.Arithmetic.Sizing
open Blocking.Route.Pipe.Memo.Conveyor.Scalar
variable {n b a t i j d : ℕ}

def scale (a t : ℕ) : Calc ℕ :=
  ⟨a*t,[(.literal,[a]),(.load,[t]),(.arithmetic,[a,t,a*t])]⟩

def minus (a t : ℕ) : Calc ℕ :=
  ⟨a-t,[(.load,[a]),(.load,[t]),(.arithmetic,[a,t,a-t])]⟩

def less (a t : ℕ) : Calc ℕ :=
  let r := if a ≤ t then a else t
  ⟨r,[(.compare,[a,t]),(.branch,[]),(.load,[r])]⟩

theorem scale_ok (u : a ≤ b) (v : t ≤ b) (h : a*t ≤ b) : Within b (scale a t).record := by
  simp [scale,Within,u,v,h]

theorem minus_ok (u : a ≤ b) (v : t ≤ b) : Within b (minus a t).record := by
  have h := (Nat.sub_le a t).trans u
  simp [minus,Within,u,v,h]

theorem less_ok (u : a ≤ b) (v : t ≤ b) : Within b (less a t).record := by
  simp [less,Within,u,v,← min_def]

/-- The nine words below are exponents, held in local variables and
passed individually to the nine power calls. -/
def indices (g : Curve.Shape) : Calc Curve.Sizes :=
  let f := scale 12 g.granularity
  let h := scale 6 g.granularity
  let k := scale 4 g.level
  let r := scale 2 g.level
  let m := scale 3 g.granularity
  let p := minus m.value g.level
  let l := less r.value p.value
  let s := minus f.value l.value
  let u := minus f.value k.value
  let t := minus u.value l.value
  let a := minus t.value l.value
  ⟨⟨f.value,h.value,k.value,r.value,l.value,s.value,u.value,t.value,a.value⟩,
    f.record ++ h.record ++ k.record ++ r.record ++ m.record ++ p.record ++
    l.record ++ s.record ++ u.record ++ t.record ++ a.record⟩

theorem indices_value (g : Curve.Shape) :
    (indices g).value = ⟨g.full,g.half,g.hits,g.room,g.depth,g.slab,g.scan,g.batch,g.pull⟩ := by
  simp only [indices,scale,minus,less,← min_def]
  rfl

theorem indices_len (g : Curve.Shape) : (indices g).record.length = 33 := rfl

theorem indices_safe (g : Curve.Shape) (m : 12*g.granularity ≤ b) :
    Within b (indices g).record := by
  have p := g.positive
  have q := g.ok
  simp only [indices,within_join]
  repeat' apply And.intro
  all_goals first | apply scale_ok | apply minus_ok | apply less_ok
  all_goals try simp only [scale,minus,less,← min_def]
  all_goals omega

def run (n d : ℕ) : Calc ℕ :=
  let r := powerRun n d
  ⟨r.value,[(.load,[n]),(.load,[d]),(.jump,[])] ++ r.record⟩

theorem run_ok (p : 0 < n) (h : d ≤ i) (u : i ≤ b) (v : n^i ≤ b) (r : 0 < i) :
    Within b (run n d).record := by
  apply within_join.mpr
  have a := (Nat.le_self_pow r.ne' n).trans v
  have c := h.trans u
  exact ⟨by simp [Within,a,c],power_within p le_rfl h u v⟩

def collect (n : ℕ) (e : Curve.Sizes) : Calc Curve.Sizes :=
  let f := run n e.capacity
  let h := run n e.globalRank
  let k := run n e.successes
  let r := run n e.localRank
  let l := run n e.levels
  let s := run n e.side
  let u := run n e.trail
  let t := run n e.group
  let a := run n e.bulk
  ⟨⟨f.value,h.value,k.value,r.value,l.value,s.value,u.value,t.value,a.value⟩,
    f.record ++ h.record ++ k.record ++ r.record ++ l.record ++ s.record ++
    u.record ++ t.record ++ a.record ++
    mark [.store,.store,.store,.store,.store,.store,.store,.store,.store,.jump]⟩

def sizes (x : Curve.Schedule) : Calc Curve.Sizes :=
  let e := indices x.point
  let z := collect x.base e.value
  ⟨z.value,mark [.load,.load,.load] ++ e.record ++ z.record⟩

theorem sizes_ok (x : Curve.Schedule) :
    (sizes x).value = (Curve.dimensions x).value ∧
    (sizes x).record.length ≤ (Curve.dimensions x).cost := by
  have h := powers_exact x
  refine ⟨?_,?_⟩
  · rw [← h.1]
    simp only [sizes,indices_value]
    rfl
  rw [← h.2]
  simp only [sizes,List.length_append,indices_len,indices_value,collect,run,
    sizePowers,series,widths,List.flatMap_cons,List.flatMap_nil,mark,List.length_map,
    List.length_cons,List.length_nil]
  omega

theorem sizes_safe (x : Curve.Schedule) (p : 0 < x.base) (m : 12*x.point.granularity ≤ b)
    (v : x.base^(12*x.point.granularity) ≤ b) : Within b (sizes x).record := by
  have h := x.point.positive
  have r : 0 < 12*x.point.granularity := by omega
  refine within_join.mpr ⟨within_join.mpr ⟨bare _ _,indices_safe _ m⟩,?_⟩
  simp only [indices_value,collect,within_join]
  repeat' apply And.intro
  all_goals first | exact bare _ _ | apply run_ok p _ m v r
  all_goals apply widths_le
  all_goals simp [widths]

end FastLDMI.Steps.Arithmetic.Sizing
