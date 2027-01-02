import NR15.Root.SocketBest
import NR15.DP.Socket
import NR15.Root.HollowExtract

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR53 Finset
open NR15.Root.Index (Job)
open NR15.DP NR15.Root.Relay
variable {F : Type} [Field F] {P Q R V E S T : Finset ℕ} {A B C Y : Columns F}
    {a b c d x y z : Col F} {i j h k l : ℕ} {m : ℕ → ℕ}


/-- Two different inputs using copies of the same outgoing row. -/
structure Twin (V : Finset ℕ) (A : Columns F) (a b : Col F) (j k : ℕ) : Prop where
  equal : ∀ l ∈ V, A l j = A l k
  first : a j = a k
  second : b j = b k

theorem Twin.symm (u : Twin V A a b j k) : Twin V A a b k j :=
  ⟨fun _ r => (u.equal _ r).symm,u.first.symm,u.second.symm⟩

theorem Twin.unique (u : Twin V A a b j k) (w : Pair V A a b P)
    (s : j ∈ P) (t : k ∈ P) : j = k :=
  distinct_row w s t (fun _ r => u.equal _ (mem_inter.mp r).2) u.first u.second

theorem Twin.project (u : Twin V A a b j k) (s : j ∈ P) :
    Project V A a b P k (Pi.single j 1) :=
  ⟨fun _ r => by rw [read_single s,u.equal _ (mem_inter.mp r).2],
    by rw [read_single s,u.first],by rw [read_single s,u.second]⟩

/-- A later live copy would project back to the chosen earlier one. -/
theorem Twin.killed (u : Twin V A a b j k) (w : Best R (Pair V A a b) P)
    (g : Open R V A) (s : j ∈ P) (t : k ∈ V) (h : j < k)
    (r : Reach R V A a b P i) (v : Project V A a b P i x) : act P i x (A k) = 0 := by
  by_contra e
  have y := r.next (g.sub t) (fun m => h.ne (u.unique w.ok s m)) t v e
  have z := w.forward g.dag g.live g.first k y _ (u.project s) j s h.le
  simpa using z

theorem terminal (w : Best R (Pair V A a b) P) (g : Open R V A)
    (m : ¬ ∃ P ⊆ R, Pair V A a c P)
    (r : Reach R V A a b P i) (v : Project V A a b P i x) : act P i x c = 0 := by
  rcases compare_all g.dag g.live g.first a c with ⟨C,u,t⟩|⟨Q,k⟩
  · exact v.kill w.ok w.sub u (r.outside w.ok w.sub u) r.row.1 t
  exact False.elim (m ⟨_,k.sub,k.ok⟩)

end NR15.Root.Tilt
