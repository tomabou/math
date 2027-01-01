import FastLDMI.Audit.FixedFrames.Core

/-! Closed subcalls for the B0 driver. The second index fixes both
components of a subcall at definition time. There is no constructor
accepting a price. Handles are passed by reference. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace FastLDMI.FixedFrames.ShellCode
open LDMI Blocking Blocking.Regions HI HI.Frozen MM Blocking.Emit
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] [DecidableEq K] {w m : ℕ}

inductive Leaf (T I R K : Type) [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] [DecidableEq K] :
    {A : Type} → Result A → Type 1 where
  | index (a : Axis (V T I R)) : Leaf T I R K (axisCode a)
  | stages (a : Axis (V T I R)) (L : List (Finset (V T I R) × ℕ)) :
      Leaf T I R K (stagesOf a L)
  | prices (a : Axis (V T I R)) (d : ℕ) (p : V T I R → ℤ) (L : List (Marked (V T I R))) :
      Leaf T I R K (priceSheet a d p L)
  | initial (a : Axis (V T I R)) (d : ℕ) : Leaf T I R K (opening K a d)
  | everywhere (a : Axis (V T I R)) : Leaf T I R K (Everywhere a)
  | roots (tt : Axis T) :
      Leaf T I R K (Seq.maps (fun i => ⟨root (I:=I) (R:=R) i,2⟩) tt.indices)
  | locate (rr : Axis R) (j : R) (H : Finset (V T I R)) : Leaf T I R K (owner rr j H)
  | ticks (d : ℕ) (L : List (Marked (V T I R))) (z : Stamp (V T I R)) (x : V T I R) :
      Leaf T I R K (localTime d L z x)
  | commit (a : Axis (V T I R)) (s : Roster T I R K) (H : Finset (V T I R))
      (x : V T I R) (p : Packet T I R K) : Leaf T I R K (transfer a s H x p)
  | flags (a : Axis (V T I R)) (U : Finset R) (H : Finset (V T I R)) (t : V T I R → Bool) :
      Leaf T I R K (fill a false (keepFlag U H t))
  | scanFlags (a : Axis (V T I R)) (f : V T I R → Bool) :
      Leaf T I R K (scan a (fun i => ⟨f i,1⟩))
  | slots (a : Axis (V T I R)) (ss bb : List (V T I R)) (n : V T I R → ℕ)
      (L : V T I R → Packet T I R K) : Leaf T I R K (Emit.issue K a ss bb n L)
  | directory {w : ℕ} (e : V T I R ≃ Fin w) (Z : List (Card T I R K)) :
      Leaf T I R K (Dir.image K e Z)
  | details {w m : ℕ} (e : V T I R ≃ Fin w) (s : RackImage T I R K m)
      (D h : ℤ) (p : V T I R → ℤ) (x : V T I R) (C : Finset (V T I R))
      (n : V T I R → ℕ) : Leaf T I R K (Print.typeset e s D h p x C n)
  | candidates (Z : List (Card T I R K)) (bb : List (V T I R))
      (out : Deck.Addr Z.length → Option (Deck.Addr Z.length)) :
      Leaf T I R K (Lines.sample Z bb out)
  | matrix {n : ℕ} (a : Axis (V T I R)) (s : Sheet (V T I R) K n)
      (p : List (Fin n × Fin n)) : Leaf T I R K (scatter a s p)
  | package (Z : List (Card T I R K)) (v : LocalTable T I R K Z.length) :
      Leaf T I R K (Regions.package Z v)
  | source {m : ℕ} (a : Deck.Addr m → Bool) : Leaf T I R K (startAt a)
  | solve {m w : ℕ} (e : V T I R ≃ Fin w) (l : LocalTable T I R K m) (i : Deck.Addr m)
      (k : ℕ) : Leaf T I R K (Layers.externalSolve e l.matrix l.rows l.info.mate
        l.info.price l.info.member l.info.words i k)
  | certify {m : ℕ} (s : Detail T I R K m) (L : List (Layers.Shelf (Deck.Addr m) (V T I R) K)) :
      Leaf T I R K (certifyPacket s.mate s.exit s.out s.items L)
  | final {m : ℕ} (g : Seed) (goal d : ℕ) (s : LocalTable T I R K m) :
      Leaf T I R K (Root.issue g goal d s.data)
  | decode {m : ℕ} (tt : Axis T) (ii : Axis I) (s : Detail T I R K m)
      (p : Root.Support (m+m+1) × ℕ) : Leaf T I R K (readout tt ii s p)

/-- Names of the registers or handles crossing a call boundary. -/
inductive Port where
  | axis | terms | pairs | reserve | anchor | code | clock | quota | shell | length
  | price | matrix | cuts | used | cfg | ledger | stamps | todo | tip | start
  | watch | active | flags | blocks | heights | packets | origins | cards
  | grade | bias | index | image | source | out | words | label | member | items | exit | mate
  | sheet | candidates | localMatrix | rows | data | info | answer | book | seed
  | packet | minTime | vertex | depth | table | first | rest | cut | stamp

inductive Act (T I R : Type) where
  | arg (s : Port)
  | load (s : Port)
  | put (s : Port)
  | tagRight
  | payload
  | cons
  | nil
  | zero
  | boolFalse
  | caseList (empty : Bool)
  | double (x : ℤ)
  | signed (x : ℕ)
  | clip (x : ℤ)
  | readPrice (x : V T I R)

inductive Step (T I R K : Type) [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] [DecidableEq K] : Type 1 where
  | one (a : Act T I R)
  | run {A : Type} {r : Result A} (j : Leaf T I R K r)

abbrev Tape (T I R K : Type) [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] [DecidableEq K] := List (Step T I R K)

def cost : Step T I R K → ℕ
  | .one _ => 1
  | @Step.run _ _ _ _ _ _ _ _ _ _ _ _ _ r _ => r.cost

def time (l : Tape T I R K) := (l.map cost).sum

def direct (l : List (Act T I R)) : Tape T I R K := l.map .one
def args (l : List Port) : Tape T I R K := direct (l.map .arg)
def loads (l : List Port) : Tape T I R K := direct (l.map .load)
def puts (l : List Port) : Tape T I R K := direct (l.map .put)

structure Report (T I R K A : Type) [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] [DecidableEq K] : Type 1 where
  value : A
  tape : Tape T I R K

variable {A : Type} {r : Result A}

def send (j : Leaf T I R K r) : Report T I R K A := ⟨r.value,[.run j]⟩
def Report.result (x : Report T I R K A) : Result A := ⟨x.value,time x.tape⟩

theorem time_append (u v : Tape T I R K) : time (u ++ v) = time u + time v := by
  simp only [time,List.map_append,List.sum_append]

theorem time_direct (l : List (Act T I R)) : time (K:=K) (direct l) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [time,direct,List.map_cons,List.sum_cons,cost,List.length_cons] at *
    omega

theorem time_send (j : Leaf T I R K r) : time (send j).tape = r.cost := rfl
theorem send_value (j : Leaf T I R K r) : (send j).value = r.value := rfl
theorem out {v : Report T I R K A} (h : v.result = r) : v.value = r.value :=
  congrArg Result.value h
theorem pay {v : Report T I R K A} (h : v.result = r) : time v.tape = r.cost :=
  congrArg Result.cost h

end
end FastLDMI.FixedFrames.ShellCode
