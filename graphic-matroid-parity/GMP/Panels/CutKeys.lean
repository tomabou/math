import GMP.Panels.CutAgenda
import GMP.Shell.Groups

/-!
# Stable event ordering for R1

Three bounded bucket passes order all proper cuts by owner, tip
level and Euler opening. A final unused bucket collects maximal
cuts and inactive names.
-/

namespace GMP.Panels.Cuts.Setup

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode Ancestry

abbrev Nodes := Array CutAt

def node (a : Nodes) (i : ℕ) := a[i]?.getD CutAt.blank

def proper (a : Nodes) (i : ℕ) := i < a.size ∧ (node a i).parent ≠ 0

structure Valid (a : Nodes) (L : ℕ) : Prop where
  start : ∀ i < a.size, (node a i).start < L
  base : ∀ i < a.size, (node a i).base < L
  owner : ∀ i, proper a i → (node a i).owner < a.size
  interval : ∀ i, proper a i →
    (node a i).start < (node a i).stop ∧ (node a i).stop ≤ L
  nesting : ∀ i, proper a i → ∀ j, proper a j →
    (node a i).start ≤ (node a j).start → (node a j).start < (node a i).stop →
    (node a j).stop ≤ (node a i).stop ∧ (node a i).base ≤ (node a j).base

variable {a : Nodes} {L : ℕ}

def Valid.forest (v : Valid a L) : Forest where
  records := a
  limit := L
  proper := Setup.proper a
  node := Setup.node a
  stored := by
    intro i h
    simp [node,h.1]
  bounds := v.interval
  nest i hi j hj e f := (v.nesting i hi j hj e f).1

def atStart (a : Nodes) (i : ℕ) : Run ℕ :=
  Cost.bind (Cost.read a i CutAt.blank) fun m => ret m.start

def atDate (a : Nodes) (i : ℕ) : Run ℕ :=
  Cost.bind (Cost.read a i CutAt.blank) fun m => ret m.base

def atOwner (a : Nodes) (i : ℕ) : Run ℕ :=
  Cost.bind (Cost.read a i CutAt.blank) fun m =>
  branch (Cost.eq m.parent 0) (fun _ => Cost.size a) (fun _ => ret m.owner)

theorem start_expr : ReadDigit Bit atStart := by
  change Expr Bit (fun z : Nodes × ℕ => atStart z.1 z.2)
  unfold atStart
  certify_cost

theorem date_expr : ReadDigit Bit atDate := by
  change Expr Bit (fun z : Nodes × ℕ => atDate z.1 z.2)
  unfold atDate
  certify_cost

theorem owner_expr : ReadDigit Bit atOwner := by
  change Expr Bit (fun z : Nodes × ℕ => atOwner z.1 z.2)
  unfold atOwner
  certify_cost

theorem atStart_eq (a : Nodes) (i : ℕ) : atStart a i = ((node a i).start,2) := rfl
theorem atDate_eq (a : Nodes) (i : ℕ) : atDate a i = ((node a i).base,2) := rfl

theorem atOwner_eq (a : Nodes) (i : ℕ) :
    atOwner a i = if (node a i).parent = 0 then (a.size,5) else ((node a i).owner,4) := by
  by_cases h : (node a i).parent = 0 <;>
    simp [node] at h <;> simp [atOwner,node,Cost.bind,Cost.eq,branch,Cost.read,Cost.size,ret,h]

def events (a : Nodes) (n L big : ℕ) : Run Groups :=
  Cost.bind (tabulate n ret) fun ids =>
  Cost.bind (pass (atStart a) ids L) fun left =>
  Cost.bind (pass (atDate a) left L) fun dated =>
  group (atOwner a) dated big

abbrev Args := Nodes × ℕ × ℕ × ℕ

theorem events_checked :
    Checked Bit (fun z : Args => GMP.Reduction.ArrayCode.keep z (events z.1 z.2.1 z.2.2.1 z.2.2.2)) := by
  have first := checkedIds (F := Bit) (E := Args) (.fst (.snd .arg))
  have second := checkedPass (E := Args × Array ℕ)
    (start_expr.focus (.fst (.fst .arg))) (.snd .arg) (.fst (.snd (.snd (.fst .arg))))
  have third := checkedPass (E := (Args × Array ℕ) × Array ℕ)
    (date_expr.focus (.fst (.fst (.fst .arg)))) (.snd .arg)
    (.fst (.snd (.snd (.fst (.fst .arg)))))
  have last := checkedGroup (E := ((Args × Array ℕ) × Array ℕ) × Array ℕ)
    (owner_expr.focus (.fst (.fst (.fst (.fst .arg))))) (.snd .arg)
    (.snd (.snd (.snd (.fst (.fst (.fst .arg))))))
  exact .pipe first (.pipe second (.pipe third (.output last
    (.split (.comp .fst (.comp .fst .fst)) .arg))))

end GMP.Panels.Cuts.Setup
