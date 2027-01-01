import FastLDMI.Audit.OverlaySteps.Marks
import FastLDMI.Audit.OverlaySteps.Refresh

/-! Metered realization of the scalar HI patch program. -/

namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI Format
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

local notation "W" => V T I R
local notation "J" => direct W
local notation "E" => border W K
local notation "D" => remove W K

variable {A : Type} {a : Format A}
    {b : A → Mat (V T I R) K} {s : A → Finset (V T I R)} {val : A → Mat (V T I R) K}
    {base : Cell z K b 100} {mark : Cell z K (fun p : A × (V T I R) => p.2 ∈ s p.1) 500}
    {entry : Cell z K (fun p : (A × (V T I R)) × (V T I R) => val p.1.1 p.1.2 p.2) 32000}

/-- Physical scratch on entry, completely unconstrained. -/
structure Work (U K : Type) where
  bits : U → Bool
  tables : Uninit U K

def execute (B : Realize a (matrix W K) base) (M : Realize (a.pair J) bit mark)
    (Y : Realize ((a.pair J).pair J) (direct K) entry) (x : a.rep) (h : Work W K) :
    Log (Overlay W K) :=
  let b₀ := B.run x
  let flags := record (fun i => M.run (x,i)) h.bits z.axis.indices
  let out := update z.axis b₀.value flags.value.slots (fun i j => Y.run ((x,i),j)) h.tables
  ⟨out.value,b₀.tape ++ flags.tape ++ out.tape⟩

theorem execute_exact
    (B : Realize a (matrix W K) base) (M : Realize (a.pair J) bit mark)
    (Y : Realize ((a.pair J).pair J) (direct K) entry) (x : a.rep) (h : Work W K)
    (aligned : ∀ i, (B.run x).value.stamp i ≤ (B.run x).value.clock) :
    (execute z K (s := s) (val := val) B M Y x h).value.Represents
      (refresh (b (a.view x)) (s (a.view x)) (val (a.view x))) ∧
    (execute z K (s := s) (val := val) B M Y x h).time =
      (patch z K (s := s) (val := val) base mark entry).time (a.view x) := by
  let scan : W → Log Bool := fun i => M.run (x,i)
  let next : W → W → Log K := fun i j => Y.run ((x,i),j)
  have ok : ∀ i, (scan i).value = true ↔ i ∈ s (a.view x) :=
    fun i => Iff.of_eq (M.value (x,i))
  have ts : (fun i => (scan i).time+2) =
      (fun i => mark.time (a.view x,i)+2) := funext fun i =>
    congrArg (· + 2) (M.time (x,i))
  have y : (fun i j => (next i j).value) = val (a.view x) := by
    funext i j; exact Y.value ((x,i),j)
  have ty : (fun i j => (next i j).time) =
      (fun i j => entry.time ((a.view x,i),j)) := by
    funext i j; exact Y.time ((x,i),j)
  have repr : (B.run x).value.Represents (b (a.view x)) := ⟨aligned,B.value x⟩
  obtain ⟨bits,_,fee⟩ := record_exact z.axis scan ok h.bits
  obtain ⟨u,t⟩ := updated repr z.axis bits next h.tables
  rw [y] at u
  rw [ty] at t
  rw [ts] at fee
  refine ⟨u,?_⟩
  change ((B.run x).tape ++ (record scan h.bits z.axis.indices).tape ++
      (update z.axis (B.run x).value (record scan h.bits z.axis.indices).value.slots
        next h.tables).tape).length = _
  rw [List.length_append,List.length_append]
  rw [show (B.run x).tape.length = _ from B.time x,
    show (record scan h.bits z.axis.indices).tape.length = _ from fee,
    show (update z.axis (B.run x).value (record scan h.bits z.axis.indices).value.slots
        next h.tables).tape.length = _ from t]
  rfl

end
end FastLDMI.Audit.OverlaySteps
