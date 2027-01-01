import FastLDMI.Execution.Rows.Keys
import FastLDMI.Execution.Rows.Pass

/-! # Building the previous-subtree catalog from a script with in-bounds columns -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor
variable {V W K : Type} [DecidableEq V] {v : Axis V}

abbrev FinBook (v : Axis V) (K : Type) := Table v (Option (Node V K))

def plain (b : Entry V W K) (y : Book V K) := do
  let a ← ref b.toNode
  let h ← ref a.hub
  let n ← ref b.n
  Slate.record y h n (some a)

def place (b : Key v W K) (y : FinBook v K) := do
  let a ← ref b.val.toNode
  let h ← ref a.hub
  let n ← ref (slot b)
  set y h n (some a)

theorem place_ok (b : Key v W K) (y : Book V K) :
    Mirrors (limit v) (plain b.val y) (place b (limit v y)) := by
  obtain ⟨g,t⟩ := set_exact y b.val.hub (slot b) (some b.val.toNode)
  exact ⟨g.symm,rfl⟩

def catalog (v : Axis V) (s : List (Key v W K)) := do
  let t ← create v (none : Option (Node V K))
  roll s ref t place

theorem catalog_eq (v : Axis V) (s : List (Key v W K)) :
    Mirrors (limit v) (Manual.catalog v (s.map Subtype.val)) (catalog v s) := by
  have g : Mirrors (limit v) (Slate.empty v (none : Option (Node V K)))
      (create v (none : Option (Node V K))) := by
    obtain ⟨w,t⟩ := create_exact v (none : Option (Node V K))
    exact ⟨w.symm,t.symm⟩
  exact g.bind (fun a => sweep Subtype.val (limit v) plain place place_ok s a)

variable [Fintype V] [Field K] [DecidableEq K] [Fintype W] [DecidableEq W]

theorem catalog_whole {c : Vault.Settings V W} {S : Script V W K}
    {E : Finset V} {T : Store V K} (g : Whole c.v c.γ c.d E T S) :
    ∃ s : List (Key c.v W K), s.map Subtype.val = S ∧
      (catalog c.v s).val = limit c.v (written S) ∧
      (catalog c.v s).time = (Manual.catalog c.v S).time := by
  obtain ⟨s,rfl⟩ := annotate (script g)
  obtain ⟨h,t⟩ := catalog_eq c.v s
  rw [Manual.catalog_val] at h
  exact ⟨s,rfl,h.symm,t.symm⟩

end
end FastLDMI.Global.Slate.Rows

