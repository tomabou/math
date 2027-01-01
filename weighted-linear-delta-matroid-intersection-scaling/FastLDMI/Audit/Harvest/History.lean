import FastLDMI.Audit.Harvest.Array
import FastLDMI.Pulse.History

namespace FastLDMI.Audit.HarvestTrace
open Steps
noncomputable section

variable {k : ℕ} {A : Type}

/-- Chronological loop. A zero-initialized index and the first test
are followed by a body, a counter increment and the next test. The
terminal test is included even when there are no events on the tape. -/
def iterate (x : A) {p : Fin k → A → Pulse A} (u : ∀ i a, Replay (p i a)) :
    (t : ℕ) → (h : t ≤ k) → Replay (Pulse.steps x p t h)
  | 0,h => by
    rw [Pulse.steps]
    exact ⟨⟨x,[.literal,.compare,.branch]⟩,rfl,rfl⟩
  | t+1,h => by
    let a := iterate x u t (Nat.le_of_succ_le h)
    let b := u ⟨t,h⟩ a.act.value
    rw [Pulse.steps]
    refine ⟨⟨b.act.value,a.act.events ++ [.load,.load,.jump] ++ b.act.events ++
      [.store,.load,.index,.store,.compare,.branch]⟩,?_,?_⟩
    · exact b.ok.1.trans (congrArg (fun y => (p ⟨t,h⟩ y).val) a.ok.1)
    · have e := b.ok.2.trans (congrArg (fun y => (p ⟨t,h⟩ y).time) a.ok.1)
      simp only [List.length_append,List.length_nil,List.length_cons,a.ok.2,e,
        Pulse.bind_time,Pulse.ref_time,Pulse.ref_val,Pulse.plus]
      omega

def publish {p : Fin k → A → Pulse A} (u : ∀ i a, Replay (p i a))
    (i : Fin k) (b : Fin (k+1) → A) : Replay (Pulse.publish p i b) :=
  link (read b i.castSucc) fun a =>
  link (u i a) fun y =>
  link (plus i.val 1) fun _ =>
  put b i.succ y

/-- The outer array is consumed by each overwrite. Each of the two
actual row procedures tabulates a fresh row before appending it. -/
def history (x : A) {p : Fin k → A → Pulse A} (u : ∀ i a, Replay (p i a)) :
    Replay (Pulse.history x p) :=
  link (tab (Redo.slots (k+1)) fun _ => reference x) fun b =>
  iterate b (publish u) k le_rfl

end
end FastLDMI.Audit.HarvestTrace
