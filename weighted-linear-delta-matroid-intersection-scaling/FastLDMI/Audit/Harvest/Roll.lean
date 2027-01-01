import FastLDMI.Audit.Harvest.Array
import FastLDMI.Pulse.Sum

namespace FastLDMI.Audit.HarvestTrace
open LDMI Steps
noncomputable section

variable {I A B : Type}

/-- Visit one item, save its result, evaluate the suffix and combine.
The retained item occupies one frame until the suffix returns. -/
def reduce (p : I → Evaluation A) (x : B) (c : A → B → Evaluation B) :
    List I → Evaluation B
  | [] => ⟨x,[.branch,.load,.jump]⟩
  | i :: is =>
    let a := p i
    let b := reduce p x c is
    let z := c a.value b.value
    ⟨z.value,[.branch,.fetch,.load,.index] ++ a.events ++ [.store] ++
      b.events ++ [.store] ++ z.events⟩

def roll (l : List I) {p : I → Pulse A} (u : ∀ i, Replay (p i)) (x : B)
    {c : A → B → Pulse B} (v : ∀ a b, Replay (c a b)) : Replay (Pulse.roll l p x c) := by
  refine ⟨reduce (fun i => (u i).act) x (fun a b => (v a b).act) l,?_⟩
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    let z := v (p i).val (Pulse.roll is p x c).val
    have t := z.ok
    dsimp only [z] at t
    rw [reduce,Pulse.roll]
    constructor
    · dsimp only
      rw [(u i).ok.1,ih.1,t.1]
    · simp only [List.length_append,List.length_cons,List.length_nil,
        (u i).ok.2,ih.2]
      rw [(u i).ok.1,ih.1,t.2]

def sumOn [DecidableEq I] (d : Axis I) (s : Finset I) {p : I → Pulse ℕ}
    (u : ∀ i, Replay (p i)) : Replay (Pulse.sumOn d s p) :=
  roll d.indices (fun i =>
    link (bit s i) fun b => test b (fun _ => u i) (fun _ => literal 0)) 0 plus

def countOn [DecidableEq I] (d : Axis I) (s : Finset I) {p : I → Pulse Bool}
    (u : ∀ i, Replay (p i)) : Replay (Pulse.countOn d s p) :=
  sumOn d s fun i =>
    link (u i) fun b => test b (fun _ => literal 1) (fun _ => literal 0)

end
end FastLDMI.Audit.HarvestTrace
