import FastLDMI.Audit.Calls.Reef
import FastLDMI.Gate.Local.Exact

/-! # Overwriting the initial free bit before probing a column

The free bit at the scratch index need not be initialized. Both the
recorded note and the elapsed time below are those of the original
state, even where the free bit was set initially.
-/
open Matrix Finset LDMI
namespace FastLDMI.Gate.Local
open Arms Dag TJ Wave
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {C : Board I K} {A : Finset I} {p k : I} {x : Column I K} {y : Bool}
    {r : Note I K} {s z : State I} {o : Order I} {n : ℕ}

theorem same_preparation (o : Order I) (C : Board I K) (A : Finset I) (k : I)
    (s : State I) (x : Column I K) (y : Bool) :
    (Wave.prepare o C A k {s with free := s.free.erase k} x y).val =
    (Wave.prepare o C A k s x y).val := by
  simp only [Wave.prepare,Pulse.bind_val,Pulse.join,Pulse.ref_val,
    (bits_spec o k s.free y).1,(bits_spec o k (s.free.erase k) y).1,erase_idem]

theorem restore_act {d : Wave.Input I K}
    (a : Act o A p k {s with free := s.free.erase k} d r z n) :
    ∃ r' t, Act o A p k s d r' z t := by
  cases a with
  | @done J ψ P n sub e =>
    have h := Act.done (s:=s) (A:=A) (d:=d) sub e
    rw [Wave.store_eq] at h ⊢
    exact ⟨_,_,h⟩

theorem restore_column
    (h : Wave.Run o C A p k {s with free := s.free.erase k} x y r z n) :
    ∃ r' t, Wave.Run o C A p k s x y r' z t := by
  obtain ⟨u,g,_⟩ := h
  rw [same_preparation] at g
  obtain ⟨r',t,e⟩ := restore_act g
  exact ⟨_,_,t,e,rfl⟩

end
end FastLDMI.Gate.Local
