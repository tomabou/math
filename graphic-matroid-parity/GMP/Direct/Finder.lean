import GMP.Direct.Plan
import GMP.Bands.Match

/-!
# Finding a row and reporting its two entries

A row number of zero is the negative result. A positive result is
one plus the input row number. The reporter obtains both scalar
entries independently of the registration that found the row.
-/

namespace GMP.Direct

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack
open GMP.Panels.Dispatch (Keys Request Reply lookup keys)
open GMP.Queries.Posts (Reads Permitted)
variable {B : h.Bag} {u : Front (Row n m)} {r y i : Row n m}
  {sel : ℕ} {ban : Classes.Ban} {z : V} {p : ℕ}

def Found {N : ℕ} (P : Fin N → Prop) (j : ℕ) : Prop :=
  (j = 0 ∧ ∀ i, ¬P i) ∨ ∃ i, P i ∧ j = i.val+1

def Hit (B : h.Bag) (u : Front (Row n m)) (r y : Row n m)
    (sel : ℕ) (ban : Classes.Ban) (i : Row n m) :=
  Permitted u ban i ∧ B.wanted true u r y sel i ≠ 0

def Admissible (B : h.Bag) (u : Front (Row n m)) (r y : Row n m)
    (sel : ℕ) (ban : Classes.Ban) :=
  B.Inquiry true u r y sel ban ∧ (B.purpose r y sel = 2 → (B.view true).virtual.Reach r y)

theorem accepts : (lookup (B.view true).virtual u r y).Accepts (B.purpose r y sel) ban i ↔
    Hit B u r y sel ban i :=
  ⟨fun ⟨a,b,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ => ⟨a,b,c⟩⟩

abbrev Finder (V : Type) := Posts.Local V Request ℕ
abbrev Reporter (V : Type) := Posts.Local V (Keys × ℕ) Reply
abbrev Classifier (V : Type) := Posts.Local V Keys (Bool × Bool)

def inspect (report : Reporter V) (x : Keys × V × ℕ) : Run (V × Reply) :=
  branch (Cost.eq x.2.2 0) (fun _ => ret (x.2.1,Posts.absent.1)) fun _ =>
  Cost.bind (Cost.sub x.2.2 1) fun i => report.run (x.2.1,x.1,i)

theorem inspect_checked (report : Reporter V) : Checked Bit (inspect report) := by
  unfold inspect
  certify_cost [report.checked]

def seek (find : Finder V) (report : Reporter V) : Posts.Local V Request Reply where
  run z := Cost.bind (frame find.run (z.2.1,z)) (inspect report)
  checked := by certify_cost [find.checked,inspect_checked report]

end GMP.Direct
