import FastLDMI.Execution.Rows.Widths
import FastLDMI.Execution.Rows.Entries

/-! # Viewing each script entry with finite column numbers -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor

variable {V W K : Type} [DecidableEq V] {v : Axis V}

/-- The runtime fields are the same ones as in `Manual.Entry`.
Bounds are stored only in Prop. -/
abbrev Layout (v : Axis V) (W K : Type) :=
  {r : Plan V W K // Serves v r.n ∧ ∀ i, Serves v (r.sizes i)}

structure Ticket (v : Axis V) (W K : Type) extends Node V K where
  col : Fin (v.len+1)
  band : ℕ
  follow : Bool
  run : Option (Layout v W K)

def forget (b : Ticket v W K) : Entry V W K :=
  ⟨b.toNode,b.col.val,b.band,b.follow,b.run.map Subtype.val⟩

variable [Fintype V] [Field K] {γ : ℕ} {d : Depot.Grid V W} {Q : Input V K}
    {b : Entry V W K}

/-- No list processing is executed here. Existence says that changing
the type of each column in place loses no possible certified input. -/
theorem ticket (h : Seek.Form v γ d Q b) : ∃ t : Ticket v W K, forget t = b := by
  have a (C : Finset V) : C.card < v.len+1 :=
    Nat.lt_succ_of_le (serves_iff.mp (size_ok v C))
  cases h with
  | @point C x q =>
    exact ⟨⟨⟨C,x,q,.point⟩,⟨C.card,a C⟩,0,false,none⟩,rfl⟩
  | @pair C x q F J _ =>
    exact ⟨⟨⟨C,x,q,.pair F J⟩,⟨C.card,a C⟩,0,false,none⟩,rfl⟩
  | @fork u C x q l φ e c p M z _ =>
    exact ⟨⟨⟨C,x,q,.fork l φ e c⟩,⟨C.card,a C⟩,Depot.level C,
      decide (u = Depot.level C),some ⟨p,prepared z⟩⟩,rfl⟩

theorem tickets {s : Script V W K} (h : ∀ b ∈ s, Seek.Form v γ d Q b) :
    ∃ t : List (Ticket v W K), t.map forget = s := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons b l ih =>
    obtain ⟨u,rfl⟩ := ticket (h b List.mem_cons_self)
    obtain ⟨t,rfl⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact ⟨u::t,rfl⟩

end
end FastLDMI.Global.Slate.Rows

