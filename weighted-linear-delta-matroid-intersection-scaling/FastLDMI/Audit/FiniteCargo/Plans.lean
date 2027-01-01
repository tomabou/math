import FastLDMI.Audit.FiniteCargo.Partition
import FastLDMI.Global.Passage.Send
import FastLDMI.Global.Feed.Run

/-! Data movement affects the plan payloads but leaves every register column in range. -/

namespace FastLDMI.FiniteCargo
open LDMI Global Global.Slate Pulse
noncomputable section

variable {V W K : Type} {L : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K]

def Plans (L : ℕ) (p : Feed.Stream (Slate.Plan V W K) W K) : Prop :=
  ∀ a ∈ p, a.1.n < L

theorem plans_nil : Plans L ([] : Feed.Stream (Slate.Plan V W K) W K) :=
  fun _ e => False.elim (List.not_mem_nil e)

theorem Plans.cons {p : Feed.Stream (Slate.Plan V W K) W K}
    (h : Plans L p) (u : Slate.Plan V W K) (d : List (W → K))
    (e : u.n < L) : Plans L ((u,d)::p) := by
  intro a q
  rcases List.mem_cons.mp q with rfl | q
  · exact e
  exact h a q

theorem Fits.dispatch {S : Manual.Script V W K} (g : Fits L S) (A : Matrix W W K)
    {p : Feed.Stream (Slate.Plan V W K) W K} (h : Plans L p) :
    Plans L (Passage.dispatch A S p).val := by
  induction S generalizing p with
  | nil => exact h
  | cons b S ih =>
    rw [Passage.dispatch]
    simp only [bind_val,ref_val]
    cases e : b.run with
    | none => exact h
    | some u =>
      exact ih g.tail (h.cons u (Slate.send A u).val.2 ((g b List.mem_cons_self).2 u e))

theorem Plans.split {p : Feed.Stream (Slate.Plan V W K) W K} (h : Plans L p) :
    Plans L (River.cut p p).val.1 ∧ Plans L (River.cut p p).val.2 := by
  rw [(River.cut_ok p p (by omega)).1]
  exact ⟨fun a u => h a (List.mem_of_mem_take u),fun a u => h a (List.mem_of_mem_drop u)⟩

theorem Plans.pack {p : Feed.Stream (Slate.Plan V W K) W K}
    (h : Plans L p) (D : List (W → K)) : Plans L (Feed.pack p D).val := by
  induction p generalizing D with
  | nil => exact plans_nil
  | cons a p ih =>
    have k : Plans L p := fun i u => h i (List.mem_cons_of_mem _ u)
    let z := (Feed.peel a.2 D).val
    exact (ih k z.2).cons a.1 z.1 (h a List.mem_cons_self)

variable [Fintype W] [DecidableEq K]

theorem Plans.transfer {p : Feed.Stream (Slate.Plan V W K) W K} (h : Plans L p)
    (T : MM.Seed) (ω : Axis W) (M e : ℕ) (H : List Delivery.Tag)
    (Y : Finset W) (l : Delivery.Pack W K) :
    Plans L (Feed.transfer T ω M e H Y l p).val := by
  simp only [Feed.transfer,bind_val]
  apply h.pack

end
end FastLDMI.FiniteCargo
