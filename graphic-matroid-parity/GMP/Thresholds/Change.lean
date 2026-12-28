import GMP.Thresholds.Ready

/-! # A successful update at exactly one numerical date -/

namespace GMP.Queries.Thresholds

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

variable {U U' : Journal} {K : Book} {read : E → Book}
variable {C : ℕ} {vr : View Bit read} {q : V → Epoch G} {s s' : V}
open Schedule (Picture ViewAt Relevant)


theorem stays (vr : View Bit read) (p : Source E)
    (env : l.Sees Q bits D) (fit : bits ≤ h)
    (step : l.Goes l' ids) (old : Follows H l.time U U')
    (sealedBook : Listed n H l'.time U' (read y)) (budget : 8 ≤ B.D .pair) :
    Ranks.Sent (port p vr) (pair G B.C H) B h l.time (l,U) (l',U') ((ids,y),D) := by
  constructor
  · intro i hi
    funext z
    simp only [Picture.seed,pair,step.pos i hi.1]
  · intro i hi c _ j _
    have hit := (pulse_spec env hi.1 ids y read l.time c j).1
    exact ⟨congrArg Prod.fst hit.1,hit.2.trans (pace fit _ vr)⟩
  intro i hi c x hx
  rcases grown step old sealedBook hi.1 hx with prior|⟨gate,j,lt,eq⟩
  · exact .inl prior
  exact .inr ⟨gate,j,lt.trans_le budget,
    (congrArg Prod.snd (pulse_spec env hi.1 ids y read l.time c j).1.1).trans eq⟩

theorem upper_stays (vr : View Bit read) (p : Source E)
    (env : l.Sees Q bits D) (fit : bits ≤ h)
    (step : l.Goes l' ids) (old : Follows H l.time U U')
    (sealedBook : Listed n H l'.time U' (read y)) (budget : 8 ≤ B.D .upper)
    (ini : q s = (l,U)) (end₀ : q s' = (l',U')) :
    Ranks.Sent (port p vr) (upper q B.C H) B h l.time s s' ((ids,y),D) := by
  have law := stays vr p env fit step old sealedBook (B := B) budget
  constructor
  · intro i hi
    funext z
    simp only [Picture.seed,upper,ini,end₀,step.pos i hi.1]
  · intro i hi
    exact law.cost i ⟨hi.1,fun h => by cases h⟩
  intro i hi c x hx
  simp only [upper,end₀] at hx
  simp only [upper,ini]
  exact law.cover i ⟨hi.1,fun h => by cases h⟩ c x hx

end GMP.Queries.Thresholds
