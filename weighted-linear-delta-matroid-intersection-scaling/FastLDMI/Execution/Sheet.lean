import FastLDMI.Execution.Descent
import FastLDMI.Blocking.Pipe.Tree.DomainMask
import FastLDMI.Blocking.Pipe.Tree.NewSheet

/-! # From saved stack pointers to a populated query sheet

The chronological output is built by the paid reverse-map traversal.
Filling a span never looks through a trial pointer. An availability
test reads one bit of the corresponding sheet entry. -/

namespace FastLDMI.Blocking.Tree.Front
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Arms Arms.Dag Finset Control Numeric Numeric.Power
open MM (Result)
open MM.Schur (Sq)
noncomputable section

variable {K : Type} {N k b t m quota acc : ℕ} {X : Group N K}
  {ll rr : List (Group N K)} {axis : Axis (Fin N)} {g : Fin N → Fin N}
  {B : Sq K N} {S P : Finset (Fin N)} {u v i j : Fin N}
  {s : Stack N K} {f : Forecast N K}

def ticket (r : Authority N K) : Authority N K := ⟨trial r.tag,r.left,r.right⟩

@[simp] theorem ticket_ticket (r : Authority N K) : ticket (ticket r) = r := by simp [ticket]

theorem publish_exact (es : List (Record N K)) :
    publish (es.map record) =
       ⟨(publish es).value.map ticket,(publish es).cost⟩ := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [List.map_cons,record,publish,ih] <;> rfl

theorem fill_span (e : Record N K) (s : Sheet N) (t : ℕ) :
    (record e).fillSpan s t = e.fillSpan s t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    simp only [Record.fillSpan,ih]
    cases e <;> rfl

theorem populate_exact (es : List (Record N K)) (S : Finset (Fin N)) :
    populate S (es.map record) = populate S es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h : (record e).width = e.width := by cases e <;> rfl
    rw [List.map_cons,populate,ih]
    simp only [h,fill_span]
    rfl

theorem concat_exact (es ds : List (Record N K)) :
    concat (es.map record) (ds.map record) =
      ⟨(concat es ds).value.map record,(concat es ds).cost⟩ := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,concat,ih]

def retiring (ll : List (Group N K)) :=
  reverseMap (fun X => Result.mk (Record.retire X N) (produce 2)) ll []

theorem retiring_fixed (ll : List (Group N K)) :
    (retiring ll).value.map record = (retiring ll).value := by
  unfold retiring
  rw [(reverseMap_spec (n:=5) _ ll [] (by intro i _;exact le_rfl)).1]
  simp only [List.append_nil,List.map_map,Function.comp_def,record]

def collect (f : Forecast N K) :=
  let y := retiring f.finish.path
  let z := concat f.records y.value
  Result.mk z.value (fields 2+fields 3+callWith 3+y.cost+callWith 2+z.cost+produce 1)

theorem collect_exact (f : Forecast N K) :
    collect (forecast f) = ⟨(gather f).value.map record,(gather f).cost⟩ := by
  have y := concat_exact f.records (retiring f.finish.path.reverse).value
  rw [retiring_fixed] at y
  simp only [collect,forecast,stack,y]
  rfl

def sheet (f : Forecast N K) (S : Finset (Fin N)) :=
  let v := collect f
  let u := populate S v.value
  let y := publish f.records
  Result.mk (u.value,y.value)
    (callWith 1+v.cost+callWith 2+u.cost+fields 2+callWith 1+y.cost+produce 2)

theorem sheet_exact (f : Forecast N K) (S : Finset (Fin N)) :
    sheet (forecast f) S =
      ⟨((openSheet f S).value.1,(openSheet f S).value.2.map ticket),(openSheet f S).cost⟩ := by
  have h : (forecast f).records = f.records.map record := rfl
  simp only [sheet,collect_exact,populate_exact,h,publish_exact]
  rfl

def domain (S : Finset (Fin N)) (top : List (Group N K)) :=
  let v := retiring top
  let y := populate S v.value
  Result.mk (available y.value) (callWith 3+v.cost+callWith 2+y.cost+produce 1)

theorem domain_exact (S : Finset (Fin N)) (ll : List (Group N K)) :
    domain S ll.reverse = domainMask S ll := rfl

theorem available_at (s : Sheet N) (i : Fin N) :
    decide (i ∈ available s) = (s i).used := by
  simp [available]

end
end FastLDMI.Blocking.Tree.Front
