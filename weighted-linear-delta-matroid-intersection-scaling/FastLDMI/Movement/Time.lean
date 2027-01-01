import FastLDMI.Movement.Output

/-! # An exact difference identity on each finite transcript -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Movement
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Roster
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K : Type} {m i n x y N u : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "RequestT" => Cache.Rig.Request T I K
local notation "Found" => Cache.Rig.Exposed T I K
local notation "Reply" => Marked.Answer T I
local notation "PageT" => Tier.Tail.Progress T I K
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p} {d : Global.Label m i}

open Tier.Emit
variable {g : Hardware}

def time (l : List Token) := (l.map Token.ticks).sum

def difference (l r : List Token) :=
  (List.zipWith (fun u v : Token => v.ticks - u.ticks) l r).sum

structure TranscriptBound (l r : List Token) : Prop where
  agreement : l.map observe = r.map observe
  sameLength : l.length = r.length
  paid : ∀ t ∈ l, 0 < t.ticks
  floor : l.length ≤ time l
  ceiling : time l ≤ time r
  exact : time l + difference l r = time r

theorem refine_stream {l r : List Token} (h : List.Forall₂ Refines l r)
    (p : ∀ t ∈ r, 0 < t.ticks) : TranscriptBound l r := by
  induction h with
  | nil => exact ⟨rfl,rfl,by simp,le_rfl,le_rfl,rfl⟩
  | @cons a b l r e _ ih =>
    obtain ⟨eq,len,pos,f,c,d⟩ := ih (fun t u => p t (List.mem_cons_of_mem _ u))
    have pa := e.positive (p b List.mem_cons_self)
    have pb := e.cost
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp only [List.map_cons,e.value,eq]
    · simp only [List.length_cons,len]
    · intro t u
      rcases List.mem_cons.mp u with rfl | v
      · exact pa
      · exact pos t v
    · change l.length+1 ≤ a.ticks + time l
      omega
    · change a.ticks + time l ≤ b.ticks + time r
      omega
    · change a.ticks + time l + (b.ticks-a.ticks + difference l r) = b.ticks + time r
      omega

end
end FastLDMI.Movement
