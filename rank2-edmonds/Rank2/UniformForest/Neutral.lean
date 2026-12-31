import Rank2.UniformForest.Gather
import Rank2.Forest.BfsObserve

/-! Exact finite-control labels without a height contribution.
The runtime does not have to reproduce the expansion of the finite
decision tree used by the mathematical continuation language. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Run
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}
    {A B C D : Wire} {I J : Type} {V : I → Type}
    {i : I} {j : J} {x : A K} {f : ∀ i, Select A (V i)} {u : ∀ i, V i}
    {w b : I → ℕ}

/-- A table read whose result has no field payload. -/
def Reads (h : K → ℕ) (p : Code A B) (x : A K) (y : B K) :=
  (p.run h x).val = y ∧ (p.run h x).peak = 0

/-- A selector that returns the given label and leaves the payload unchanged. -/
def Neutral (h : K → ℕ) (p : Select A I) (x : A K) (i : I) :=
  ∃ w, Trace h p x w 0 (.send i x)

namespace Reads
variable {p : Code A (Both B C)} {y : Both B C K}

theorem fst (hp : Reads h p x y) : Reads h (p.seq .fst) x y.1 := by
  simp only [Reads,Code.run,bind_val,bind_peak,Run.pure,hp.1,hp.2,Nat.max_zero,and_self]

theorem snd (hp : Reads h p x y) : Reads h (p.seq .snd) x y.2 := by
  simp only [Reads,Code.run,bind_val,bind_peak,Run.pure,hp.1,hp.2,Nat.max_zero,and_self]

end Reads

namespace Neutral

variable {p : Select A I} {q : I → Select A J}

theorem label (h : K → ℕ) (x : A K) (i : I) :
    Neutral h (Flow.label i) x i := ⟨_,Trace.label h x i⟩

theorem bind (hp : Neutral h p x i) (hq : Neutral h (q i) x j) :
    Neutral h (p.bind q) x j := by
  obtain ⟨_,hs⟩ := hp
  obtain ⟨_,ht⟩ := hq
  exact ⟨_,hs.bind ht⟩

theorem branch {p q : Select A I} {r : Code A Flag} {b : Bool}
    (hr : Reads h r x b) (hp : Neutral h (if b then p else q) x i) :
    Neutral h (Flow.branch r p q) x i := by
  rw [← hr.1] at hp
  obtain ⟨_,hs⟩ := hp
  exact ⟨_,by simpa only [hr.2,Nat.max_zero] using Trace.branch r hs⟩

theorem readFlag {r : Code A Flag} {b : Bool} (hr : Reads h r x b) :
    Neutral h (Flow.readFlag r) x b :=
  branch hr (by cases b <;> exact label ..)

theorem zip {q : Select A J} (hp : Neutral h p x i) (hq : Neutral h q x j) :
    Neutral h (Bfs.Device.zip p q) x (i,j) :=
  hp.bind (hq.bind (label ..))

theorem collect [Fintype I] (hf : ∀ i, Neutral h (f i) x (u i)) :
    Neutral h (Flow.collect f) x u := by
  choose w hw using hf
  have he := Trace.collect (b:=fun _ => 0) hw
  have hz : (Finset.univ : Finset I).sup (fun _ => (0 : ℕ)) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)
  rw [hz] at he
  exact ⟨_,he⟩

end Neutral
end Rank2.UniformForest
