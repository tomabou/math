import FastLDMI.Material.Event

/-!
# Trace semantics of a collected stream
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

def makeTape (head : List (Ink K n)) (f : Fin k → Line K n) : Tape K n k where
  scheme := ⟨of fun i => -(f i).gate.row,fun i => (f i).gate.zone,fun i => (f i).gate.broad⟩
  hub := fun i => (f i).gate.hub
  start := head
  after := fun i => (f i).tail

def Code.tape (c : Code K n) := makeTape c.head c.body.get

namespace Code
variable (c : Code K n)

theorem move_eq (i : Fin c.body.length) :
    move c.tape.scheme c.tape.hub i = (c.body.get i).gate.matrix := by
  change fork _ (-(-(c.body.get i).gate.row)) = _
  rw [neg_neg]; rfl

theorem path_eq (a : Alt A) (t : ℕ) (h : t ≤ c.body.length) :
    c.tape.path A t h = (c.body.take t).foldl Line.action (fill A c.head) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := c.tape.change a ⟨t,h⟩
    rw [move_eq,ih] at e
    rw [List.take_succ_eq_append_getElem h,List.foldl_append]
    exact e

theorem final (a : Alt A) : c.tape.answer A = c.answer A := by
  rw [Tape.answer,path_eq _ a,List.take_length]
  rfl

end Code

def events (xs : List (Event K n)) := xs.filterMap fun x =>
  match x with
  | .write _ => none
  | .fan g => some g

def taps (xs : List (Event K n)) := (events xs).length
def mass (xs : List (Event K n)) (f : Gate K n → ℕ) := ((events xs).map f).sum

omit [Field K] in
theorem events_eq (xs : List (Event K n)) : (collect xs).body.map Line.gate = events xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [collect,prepend,events] at ih ⊢ <;> exact ih

omit [Field K] in
theorem taps_eq (xs : List (Event K n)) : (collect xs).body.length = taps xs := by
  simpa [taps] using congrArg List.length (events_eq xs)

theorem map_sum {α : Type} (l : List α) (f : α → ℕ) :
    (∑ i, f (l.get i)) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]

omit [Field K] in
theorem mass_eq (xs : List (Event K n)) (f : Gate K n → ℕ) :
    (∑ i, f ((collect xs).body.get i).gate) = mass xs f := by
  rw [mass,← events_eq,List.map_map]
  exact map_sum _ (f ∘ Line.gate)

omit [Field K] in
theorem counts_eq (xs : List (Event K n)) :
    (collect xs).head.length + ((collect xs).body.map fun l => l.tail.length).sum +
      (collect xs).body.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (prepend x (collect xs)).head.length +
      ((prepend x (collect xs)).body.map fun l => l.tail.length).sum +
        (prepend x (collect xs)).body.length = xs.length+1
    cases x <;> simp only [prepend,List.map_cons,List.sum_cons,List.length_nil,List.length_cons] <;>
      omega

theorem ink_total (xs : List (Event K n)) : (collect xs).tape.total + taps xs = xs.length := by
  rw [Tape.ink_eq,← taps_eq]
  change (collect xs).head.length + (∑ i, ((collect xs).body.get i).tail.length) + _ = _
  have q := counts_eq xs
  rw [← map_sum] at q
  exact q

end
end FastLDMI.Material
