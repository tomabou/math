import FastLDMI.Audit.OverlaySteps.Whole
import FastLDMI.HI.Code.Delete

/-! Iterate the actual guarded deletion loop on consecutive overlays.
The input bit vectors and the overlay are the only data read from
the frozen state by this routine. -/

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

namespace Sweep

private def field (t : List Op) := t ++ [.call,.read]
private def duo (s t : List Op) := s ++ t ++ [.write,.write]
private def testAt (s t : List Op) := duo s t ++ [.call,.read]
private def wrap (s : List Op) := s ++ [.call,.tag,.call,.tag,.call,.tag]

/-- Follow the projections in thinStep. One reserve key is passed to
each of two bit reads. Both are executed even on the false branch. -/
def check (used keep : R → Bool) (j : R) : Log Bool :=
  let a := used j
  let b := keep j
  let index := field (field [.read])
  let readA := testAt (field (field (field (field [.read])))) index
  let readB := testAt (field (field (field [.read]))) index
  ⟨a && !b,duo readA (readB ++ [.call,.boolean]) ++ [.call,.boolean]⟩

/-- Extract the current matrix and prepare the two endpoint labels. -/
def request (P : Overlay W K) (j : R) : Log ((D).rep) :=
  let key := field (field [.read])
  ⟨(P,bud j,tip j),duo (field [.read]) (duo (wrap key) (wrap key))⟩

def step (used keep : R → Bool) (j : R) (P : Overlay W K) (h : Work W K) :
    Log (Overlay W K) :=
  let t := check used keep j
  if t.value then
    let args := request K P j
    let y := startDelete z K args.value h
    ⟨y.value,t.tape ++ [.branch] ++ args.tape ++ [.call] ++ y.tape⟩
  else ⟨P,t.tape ++ [.branch] ++ field [.read]⟩

theorem step_exact {F : Frozen T I R K} {k : Finset R} {used keep : R → Bool}
    (u : ∀ j, used j = true ↔ j ∈ F.used) (v : ∀ j, keep j = true ↔ j ∈ k)
    {P : Overlay W K} {A : Mat W K} (p : P.Represents A) (j : R) (h : Work W K) :
    (step z K used keep j P h).value.Represents (peel K (((F,k),j),A)) ∧
    (step z K used keep j P h).time = (thinStep z K).time (((F,k),j),A) := by
  have guard : (check used keep j).value = true ↔ j ∈ F.used ∧ j ∉ k := by
    simp [check,u,←v]
  have t : (thinStep z K).time (((F,k),j),A) =
      40 + 1 + if j ∈ F.used ∧ j ∉ k then
        29 + (stripMatrix z K).time (A,bud j,tip j) + 1 else 3 := rfl
  rw [t]
  by_cases e : j ∈ F.used ∧ j ∉ k
  · have b := delete_exact z K (P,bud j,tip j) h p.1
    change (startDelete z K (P,bud j,tip j) h).value.Represents (strip P.read (bud j) (tip j)) ∧
      (startDelete z K (P,bud j,tip j) h).time = (stripMatrix z K).time
        (P.read,bud j,tip j) at b
    rw [p.2] at b
    simp only [step,(guard.mpr e),peel,if_pos e,if_true]
    refine ⟨b.1,?_⟩
    rw [←b.2]
    simp only [Log.time,List.length_append]
    let k₀ := (startDelete z K (P,bud j,tip j) h).tape.length
    change 40+1+29+1+k₀ = 40+1+(29+k₀+1)
    exact (show ∀ n : ℕ, 40+1+29+1+n = 40+1+(29+n+1) from by intro n; omega) k₀
  · simp only [step,if_neg (mt guard.mp e),peel,if_neg e]
    exact ⟨p,rfl⟩

def sweep (used keep : R → Bool) (P : Overlay W K) (h : Work W K) :
    List R → Log (Overlay W K)
  | [] => ⟨P,[.ret]⟩
  | j::l =>
    let x := sweep used keep P h l
    let y := step z K used keep j x.value h
    ⟨y.value,[.test,.index,.call] ++ x.tape ++ [.call] ++ y.tape ++ [.write]⟩

theorem sweep_exact {F : Frozen T I R K} {k : Finset R} {used keep : R → Bool}
    (u : ∀ j, used j = true ↔ j ∈ F.used) (v : ∀ j, keep j = true ↔ j ∈ k)
    {P : Overlay W K} (p : P.Represents F.A) (h : Work W K) (l : List R) :
    (sweep z K used keep P h l).value.Represents (F.delete k l) ∧
    (sweep z K used keep P h l).time = sweepTime z K (F,k) l := by
  induction l with
  | nil => exact ⟨p,rfl⟩
  | cons j l ih =>
    obtain ⟨a,b⟩ := step_exact z K u v ih.1 j h
    refine ⟨a,?_⟩
    rw [sweep]
    simp only [Log.time,List.length_append,List.length_cons,List.length_nil]
    change 3+(sweep z K used keep P h l).time+1+
      (step z K used keep j (sweep z K used keep P h l).value h).time+1 =
      sweepTime z K (F,k) l + (thinStep z K).time (((F,k),j),F.delete k l) + 5
    rw [b,ih.2]; omega

def run (used keep : R → Bool) (P : Overlay W K) (h : Work W K) : Log (Overlay W K) :=
  let x := sweep z K used keep P h z.reserve.indices
  ⟨x.value,[.read,.read,.call,.read,.openLoop,.call] ++ x.tape⟩

theorem run_exact {F : Frozen T I R K} {k : Finset R} {used keep : R → Bool}
    (u : ∀ j, used j = true ↔ j ∈ F.used) (v : ∀ j, keep j = true ↔ j ∈ k)
    {P : Overlay W K} (p : P.Represents F.A) (h : Work W K) :
    (run z K used keep P h).value.Represents (F.delete k z.reserve.indices) ∧
    (run z K used keep P h).time = (HI.Code.delete z K).time (F,k) := by
  obtain ⟨a,b⟩ := sweep_exact z K u v p h z.reserve.indices
  refine ⟨a,?_⟩
  simp only [run,Log.time,List.length_append]
  change 6 + (sweep z K used keep P h z.reserve.indices).time = _
  rw [b]; rfl

theorem identical (used keep : R → Bool) (P : Overlay W K) (h h' : Work W K) :
    run z K used keep P h = run z K used keep P h' := by
  have eq : ∀ l, sweep z K used keep P h l = sweep z K used keep P h' l := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
      have se : ∀ Q, step z K used keep j Q h = step z K used keep j Q h' := by
        intro Q
        simp only [step,delete_fresh z K _ h h']
      simp only [sweep,ih,se]
  simp only [run,eq]

end Sweep
end
end FastLDMI.Audit.OverlaySteps
