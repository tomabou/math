import FastLDMI.Audit.FiniteCargo.Rows
import FastLDMI.Global.Manual.Procedure

/-! A bound on every catalog address and every emitted plan, without a well-formedness assumption on the forest. -/

namespace FastLDMI.FiniteCargo
open LDMI Global Global.Slate Pulse
noncomputable section

variable {V W K : Type} {L : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K]

def Fits (L : ℕ) (S : Manual.Script V W K) : Prop :=
  ∀ b ∈ S, b.n < L ∧ ∀ p, b.run = some p → p.n < L

theorem fits_nil : Fits L ([] : Manual.Script V W K) :=
  fun _ e => False.elim (List.not_mem_nil e)

theorem Fits.of_subset {S T : Manual.Script V W K} (h : Fits L S) (k : T ⊆ S) : Fits L T :=
  fun i t => h i (k t)

theorem Fits.cons {S : Manual.Script V W K} (h : Fits L S) (b : Manual.Entry V W K)
    (u : b.n < L) (e : ∀ p, b.run = some p → p.n < L) : Fits L (b::S) := by
  intro c t
  rcases List.mem_cons.mp t with rfl | k
  · exact ⟨u,e⟩
  exact h c k

variable [Fintype V] [Fintype W] [DecidableEq K]

theorem Fits.catalog {S : Manual.Script V W K} (h : Fits L S) (v : Axis V) :
    Rows L (Manual.catalog v S).val := by
  rw [Manual.catalog_val]
  intro i k t
  cases e : Manual.written S i k with
  | none => rfl
  | some a =>
    obtain ⟨b,u,_,_,rfl⟩ := Manual.wrote e
    exact False.elim (Nat.not_lt_of_le t (h b u).1)

theorem scan_fits (v : Axis V) (C : Finset V) (m : V → V)
    (f : Manual.Children V W K) (s : List V)
    (p : ∀ i D, Fits L (f i D).val) :
    Fits L (Manual.scan v C m f s).val := by
  rw [Manual.scan_val]
  intro b e
  obtain ⟨i,_,u⟩ := List.mem_flatMap.mp e
  exact p i _ b u

end
end FastLDMI.FiniteCargo
