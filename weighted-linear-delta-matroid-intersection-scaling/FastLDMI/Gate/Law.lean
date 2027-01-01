import FastLDMI.Gate.Fire
import FastLDMI.Gate.Console.Law

/-! # Batch applicability throughout a series of controller requests -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Gate
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 650000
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
local notation "DemandT" => Listing.Demand.Arg (Packet T I K) RequestT Found Reply
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p} {d : Global.Label m i}

open Tier.Emit
variable {g : Hardware}


local notation "H" => HeapTree (Entry.Code.width m i) m
local notation "Pg" => Raw.Page m i K
local notation "Rq" => Request T W
local notation "Pkt" => Packet T I K

/-- The constraints mention the same program book as the reply and
the execution. Only the protected run uses a narrower relation. -/
structure AdmissibleBook (b : Book p) (q : Bank m i K) (f : Roster.Action m i K)
    (P : Found → Prop) : Prop where
  table : Roster.Matches b f
  sub : narrower q p
  law : Control.Law b (accepted q) (admitted table P)

theorem complies (s : ServiceSteps.Setup m i K) :
    AdmissibleBook (mounted s) (guardedBank s) (terminals s) (allowed s) := by
  obtain ⟨a,e,d⟩ := clear_rule (P:=allowed s) (e:=tableMatch s)
  exact ⟨tableMatch s,subbank s,⟨a,e,d,other (tableMatch s) (allowed s),fire⟩⟩

theorem retype {p' q : Bank m i K} {b' : Book p'} {f : Roster.Action m i K}
    {P : Found → Prop} (u : p = p') (v : HEq b b')
    (h : AdmissibleBook b' q f P) : AdmissibleBook b q f P := by
  cases u
  cases eq_of_heq v
  exact h

universe u₀
private theorem cast_back {a b : Type u₀} (e : a = b) (x : b) :
    HEq (Eq.mpr e x) x := by cases e; rfl

theorem install_law (v : g.Valid) (P : Program) (h : Geometry m i N u d)
    (cfg : Margin.Settings) :
    let s : ServiceSteps.Setup m i K :=
      ⟨g,v,P,N,u,d,h,cfg,Roster.lowerSource v K N⟩
    AdmissibleBook (Book.installed (K:=K) v P h cfg) (guardedBank s) (terminals s) (allowed s) := by
  let s : ServiceSteps.Setup m i K :=
    ⟨g,v,P,N,u,d,h,cfg,Roster.lowerSource v K N⟩
  refine retype ?_ ?_ (complies s)
  · rw [Concrete.build,Nat.strongRecOn_eq]
    rfl
  · unfold Book.installed
    exact (cast_back _ _).trans (cast_back _ _)

end
end FastLDMI.Gate
