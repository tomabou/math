import NR53.HistoryFrame
import NR53.PageCall

/-! When the child colors all change, one seed at the allocated address starts a verified new record. Its header is the single direct link to that seed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Recovery Recovery.Book Wedge Wedge.Recover
open scoped Classical
open Sample
variable {n p : ℕ} {M : Finset (Fin n)} {E : Finset (Sample (Fin n))}
variable {F : Type} [Field F] [DecidableEq F] {q : Model M E} {c : Key M E}
  {pin : Fin n} {T P : Tagged F (Fin n) (Fin p)} {X L : Set (Fin n)}
  {π ρ τ : Fin n → ℤ} {B D₀ : Recovery.Book F} {W V : Set ℕ} {s : ℕ}
open Skew Skew.Hubs
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {γ : Fin n → Bool} {k j : H} {i : Fin n}
  {Q : H → Tagged F (Fin n) (Fin p)} {a : H → Slot} {Y : H → Finset (Sample (Fin n))}
variable [Fintype H]
open Recovery.Pins
variable [Fintype U] {G : R.Resolution} {C : Mem Card} {g : Grid F} {w : Mem F} {l : Mem Pointer}
  {z : Fin n → F} {A : Form F (Fin n → F)} {idx off : ℕ}
namespace RowStep
variable (t : RowStep G k pin γ Q π ρ τ C g w A z)
  (f : Formed q R {j | G.together k j} γ pin Q π τ Y a B W)
include t f

set_option maxHeartbeats 700000 in
theorem begin_class (d : f.start) (lim : n ≤ 4 * (massOf M+p+1)) (nam : p ≤ n)
    (m : modeKey M R γ {j | G.together k j} pin a s)
    (links : ∀ j, G.together k j → l (R.hub j).val = (a j).head)
    (data : B idx = storeSeed (seed n s pin.val C g w l)) (bright : idx ∉ W) :
    Entry q (rangeOf R {j | G.together k j} γ pin)
      (spanLog R {j | G.together k j} γ pin Y)
      (mount G k pin z A Q) pin ρ τ (Slot.single (true,idx,0)) B (insert idx W) := by
  have h := t.pack (f.links d) (f.match_base d m)
  have old : Saved G k π τ Q (q.node f.idx false) (arrival q R γ Y) l B W := by
    intro j e
    have y : (q.node f.idx false).m = massOf M := q.mass _
    rw [y,links _ e]
    exact (f.closed d).valid lim e
  have u := h.basic (A:=A) (z:=z) (q.names nam) data bright old t.add
  have y : (q.node f.idx false).m = massOf M := q.mass _
  rw [y] at u
  have b : rangeOf R {j | G.together k j} γ pin ∈ spanLog R {j | G.together k j} γ pin Y :=
    mem_insert_self _ _
  refine ⟨f.past,f.cell,fun v => (notMem_empty _ (v ▸ b)).elim,fun e => ?_,iff_of_true rfl b⟩
  change Stored q f.idx _ _ _ _ _ _ _ _
  rw [range_set]
  apply Stored.create _ t.next u
  rw [f.first d,range_set]
  rfl

end RowStep

end NR53.Packing
