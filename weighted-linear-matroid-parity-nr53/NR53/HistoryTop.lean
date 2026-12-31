import NR53.HistoryClosed

/-! Close all classes at the terminal root. The program is supplied just the scalar mass, label count, prices, links and book. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Recovery Recovery.Book Wedge Wedge.Recover
open scoped Classical
open Sample
variable {o : Board} {p : ℕ} {M : Finset (Fin o.n)} {E : Finset (Sample (Fin o.n))}
variable {F : Type} [Field F] [DecidableEq F] {q : Model M E} {c : Key M E}
  {pin : Fin o.n} {T P : Tagged F (Fin o.n) (Fin p)} {X L : Set (Fin o.n)}
  {π ρ τ : Fin o.n → ℤ} {B D₀ : Recovery.Book F} {W V : Set ℕ} {s : ℕ}
open Skew Skew.Hubs
variable {U H : Type} {D : Family F (Fin o.n) U} {R : Hubs D H}
  {S : Set H} {γ : Fin o.n → Bool} {k j : H} {i : Fin o.n}
  {r : Register F} {g : Grid F}
  {Q : H → Tagged F (Fin o.n) (Fin r.1.2)} {a : H → Slot} {Y : H → Finset (Sample (Fin o.n))}

theorem Entries.top [Fintype H] (h : Entries q R S γ Q π τ Y a r.2.2.2 W)
    (u : E = gather S Y) (v : Ready o R S) (mark : marked o = M)
    (m : r.1.1 = massOf M) (l : r.1.2 ≤ o.n) (lim : o.n ≤ 4 * (massOf M+r.1.2+1))
    (odd : ∀ i, τ i % 2 = 1)
    (starsAt : ∀ j ∈ S, Realizes π τ (forget (Q j)) (stars F (R.hub j) {i | R.ofAxis i = j}))
    (look : ∀ j ∈ S, r.2.2.1 (R.hub j).val = (a j).head) (free : 0 ∉ W) :
    Branches.{1} o g r (q.region none) R S π τ Q := by
  have f := h.terminal u
  apply q.toEnds.grove.top_pages (mode:=q.mode) q.main.picks v mark f.layout m l odd starsAt
  intro j e
  rw [m,look _ e]
  exact (f.valid lim e).keep (fun _ _ => rfl) (fun i d => (show i ≠ 0 from fun b => free (b ▸ d)))

end NR53.Packing
