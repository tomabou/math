import FastLDMI.Audit.Sites.Print

/-!
`pack` retains the local variable `p` across the compact scan. Its two
result fields stand for references in scope, not a copy of the data.
`InspectRows` knows only the current list. Both directions preserve the
scan derivation and the exact elapsed number of scalar operations.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

def pack (h : V → V) (B : Matrix V V K) (f : V → K) (l : List V) :
    Measured ((Fin l.length → V) × FastLDMI.Scan.Data (Fin l.length) K) :=
  let p := compact l
  let g := table l.length (hubLookup h l p.result)
  let r := table l.length (fun i => Measured.mk (f (p.result i)) (steps [.read,.read,.read]))
  let w := table l.length (fun i => table l.length (fun j =>
    Measured.mk (B (p.result i) (p.result j)) (steps [.read,.read,.read,.read,.read])))
  ⟨(p.result,⟨g.result,Matrix.of w.result,r.result⟩),p.time+g.time+r.time+w.time+
    steps [.read,.read,.jump,.read,.jump,.read,.jump,.read,.jump,.write,.write,.write]⟩


theorem pack_exact (h : V → V) (B : Matrix V V K) (f : V → K) (l : List V) :
    (pack h B f l).result = ((compact l).result,(packed h B f l).result) ∧
    (pack h B f l).time = (packed h B f l).time := ⟨rfl,rfl⟩

variable [DecidableEq K]

inductive InspectRows (h : V → V) (B : Matrix V V K) (l : List V) (f : V → K) :
    Chart V K l.length → ℕ → Prop
  | go {R y t p r} : p = pack h B f l →
    r = emitAll p.result.1 R y →
    FastLDMI.Scan.Compute (localAxis _) p.result.2 R y t →
      InspectRows h B l f r.result
        (scanInit l.length + p.time + t + r.time +
          steps [.read,.jump,.read,.jump,.read,.jump,.read,.jump,.read,.write])

theorem inspect_pad {M : Report V K (order d s).length}
    (z : Inspect d h B s f M j) :
    ∃ C, InspectRows h B (order d s) f C j ∧ C.view = M := by
  cases z with
  | @go R y t q =>
    have a := InspectRows.go (l := order d s) (h := h) (B := B) (f := f) rfl rfl q
    change InspectRows h B (order d s) f (emitAll (point d s) R y).result
      (scanInit (order d s).length + (packed h B f (order d s)).time + t +
        (emitAll (point d s) R y).time + _) at a
    rw [(emitAll_exact _ _ _).2] at a
    rw [← length_order d s]
    exact ⟨_,a,(emitAll_exact _ _ _).1⟩

theorem inspect_drop {C : Chart V K (order d s).length}
    (z : InspectRows h B (order d s) f C j) :
    Inspect d h B s f C.view j ∧ C.OK d := by
  cases z with
  | @go R y t p r e w q =>
    subst p r
    refine ⟨?_, emitAll_ok d s R y⟩
    have a := Inspect.go (d := d) (s := s) (h := h) (B := B) (f := f) q
    rw [← (emitAll_exact (point d s) R y).1,← (emitAll_exact (point d s) R y).2,
      ← length_order d s] at a
    exact a

end FastLDMI.Audit.Sites
