import NR53.PageTransfer
import NR53.BookOrigin

/-! The uniform internal recovery step follows from a header, its formation contacts, the price records and the selected child links. The test need only be valid when this record is reached. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
open Substitute Substitute.Pool Wedge Wedge.Recover Recovery.Labels
variable [DecidableEq F] [Fintype U] {J : Type*} {w : Directory F J} {n : J}
  {D₀ : Skew.Family F (Fin (Book.size (w.arg n))) U} {R₀ : Hubs D₀ H}
  {G : R₀.Resolution} {k : H} {pin : Fin (Book.size (w.arg n))}
  {π σ : Fin (Book.size (w.arg n)) → ℤ}
  {A : Form F (Fin (Book.size (w.arg n)) → F)}
  {Q : H → Tagged F (Fin (Book.size (w.arg n))) (Fin (count (w.arg n)))}
  {z : Fin (Book.size (w.arg n)) → F} {c d : ℤ} {key : ℕ} {o : Mem Info}
def layout (n k : ℕ) (o : Mem Info) := board ((n,k),o)

set_option maxHeartbeats 460000 in
theorem origin
    (h : Ready (layout (Book.size (w.arg n)) key o) R₀ {j | G.together k j})
    (data : page (w.arg n) = (layout (Book.size (w.arg n)) key o).inner g v u pin.val l)
    (a : Contact (layout (Book.size (w.arg n)) key o) (R₀.inputRow (G.row k)) {j | G.together k j} g u)
    (p : ∀ i, v i.val = π i) (s : ∀ i, σ i = sign (o i.val).2.2)
    (e : G.full k) (m : G.row k pin ≠ 0)
    (q : Query π σ pin {j | G.together k (R₀.ofAxis j)} c d (atN (Book.size (w.arg n)) (w.arg n).2))
    (zero : ∀ j, G.together k j → Q j ∅ 0 0 1 1)
    (links : Selected w (w.arg n) (w.zone n) (w.ref n) R₀ {j | G.together k j} π σ Q (G.row k))
    (r : w.claim n = Groups.claim G k pin z A Q (atN (Book.size (w.arg n)) (w.arg n).2)) :
    Origin w n := by
  let x := layout (Book.size (w.arg n)) key o
  have j : Ready x (R₀.inputRow (G.row k)) {j | G.together k j} :=
    ⟨h.index,h.owner,h.live,h.small,h.tip⟩
  have f : HasParts (R₀.inputRow (G.row k)) {j | G.together k j} (page (w.arg n)) := by
    rw [data]
    exact ⟨_,_,_,j.parts (v:=v) (t:=pin.val) (l:=l) a⟩
  obtain ⟨d₀,f₀,ι,t⟩ := transfer f
  refine Origin.sub t ?_ e m q zero links ?_ r
  · have b : sheet (w.arg n) = x.booklets v u := congrArg (fun y => y.2.2.2.1) data
    rw [b]
    exact x.cards.typed h p s
  exact congrArg (fun y => y.1.2.1) data

end NR53.Packing
