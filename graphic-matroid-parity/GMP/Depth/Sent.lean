import GMP.Depth.Rows

/-! # Passing all marks of the last pair to the lower family -/

namespace GMP.Queries.Depth

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item Cuts)
open Keys (Bit)
open Ranks (Port CutAt)
open GMP.Panels.Dispatch (Request)
open Levels Channels
open Tracks (Badge Pairs Signal Sides Ledger Source Memory span)

variable {n m Q bits d b h L t i j x H : ℕ} {G : Instance (Fin n) (Fin m)}
  {D : Data} {a : Times} {R E V : Type}
  {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
  {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

open Thresholds (Book Journal level Follows Listed)
open Ranks (RowAt ColAt)
open Ranks.Port (result)
open Schedule (Picture ViewAt Relevant)
open GMP.Structures.Generation (WithState)

variable {q : Feed E} {z : Item Badge} {v : Choice} {u₀ : Row} {v₀ : Pair}
variable {A A' : Calendar G} {C : ℕ}

def Stored (q : Feed E) (A : Calendar G) (h : ℕ) (y : E) :=
  ∀ i ≤ A.date, ∀ u, result (q.row (y,i,u)) y (A.rows i u) (q.rate h)

def Entries (q : Feed E) (A : Calendar G) (h : ℕ) (y : E) :=
  ∀ i ≤ A.date, ∀ t < A.date, ∀ c, result (q.mark (y,i,t,c)) y (A.marks i t c) (q.rate h)

theorem Stored.before (yes : Stored q A' h y) (step : Calendar.Follows H A A' ids) :
    Stored q A h y := by
  intro i hi u
  rw [← step.rows i hi]
  have next : A'.date = A.date+1 := step.step.time
  exact yes i (hi.trans ((Nat.le_succ _).trans_eq next.symm)) u

attribute [local irreducible] mark Tracks.ranks Anchor.select
theorem sent (env : A.history.Sees Q bits D) (fit : bits ≤ h)
    (step : Calendar.Follows H A A' ids) (issued : Entries q A' h y)
    (budget : 16 ≤ B.D .lower) :
    Ranks.Sent (port q) (lower G B.C H) B h A.date A A' ((ids,y),D) := by
  have next : A'.date = A.date+1 := step.step.time
  have lt : A.date < A'.date := next.ge
  have run (i : ℕ) (hi : i ≤ A.date) (c j : ℕ) :=
    mark_spec (ids := ids) (i := i) (t := A.date) (c := c) (h := h) (y := y)
      (q := q) (v₀ := A'.marks i A.date c) env hi (issued i (hi.trans lt.le) A.date lt c) j
  constructor
  · intro i hi
    funext r
    simp only [Picture.seed,lower,step.rows i hi.1,label,rank,step.step.pos i hi.1]
  · intro i hi c _ j _
    have e := run i hi.1 c j
    change (mark q (((ids,y),D),i,A.date,c,j)).1.1 = ((ids,y),D) ∧
      (mark q (((ids,y),D),i,A.date,c,j)).2 ≤ rate q h
    refine ⟨congrArg Prod.fst e.1,e.2.trans ?_⟩
    have := Tracks.price_mono 4 (Tracks.travel_mono fit)
    change _ ≤ rate q h
    unfold rate
    omega
  intro i hi c x hx
  change A'.cuts B.C H i c x at hx
  rcases step.grown (C := B.C) (i := i) (c := c) (x := x) hi.1 hx with pre|⟨hc,j,hj,eq⟩
  · exact .inl pre
  exact .inr ⟨hc,j,hj.trans_le budget,(congrArg Prod.snd (run i hi.1 c j).1).trans eq⟩

end GMP.Queries.Depth

