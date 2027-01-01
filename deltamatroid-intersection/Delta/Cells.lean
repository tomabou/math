module

public import Delta.Model

/-! Copy an output array. Each entry costs a scalar read and a scalar write. -/
@[expose] public section

namespace Delta
noncomputable section

variable {ι A : Type*} [DecidableEq ι]

def copyCells (init : A) (f : ι → A) : List ι → Timed (ι → A)
  | [] => Timed.ret (fun _ => init)
  | i::is => (copyCells init f is).bind fun s =>
      (Timed.tick (f i)).bind fun v => Timed.tick (Function.update s i v)

theorem copy_spec (init : A) (f : ι → A) (s : List ι) :
    (∀ i ∈ s, (copyCells init f s).value i = f i) ∧ (copyCells init f s).cost = 2*s.length := by
  induction s with
  | nil => simp [copyCells,Timed.ret]
  | cons i s ih =>
    simp only [copyCells,Timed.tick,Timed.bind,ih.2,List.length_cons]
    refine ⟨?_,by omega⟩
    intro j hj
    by_cases h : j = i
    · simp [h]
    · rw [Function.update_of_ne h,ih.1 j ((List.mem_cons.mp hj).resolve_left h)]

open Finset in
theorem copy_all [Fintype ι] (init : A) (f : ι → A) :
    copyCells init f univ.toList = ⟨f, 2*Fintype.card ι⟩ := by
  have h := copy_spec init f univ.toList
  have hv : (copyCells init f univ.toList).value = f :=
    funext fun i => h.1 i (mem_toList.mpr (mem_univ _))
  rw [length_toList,card_univ] at h
  exact (congrArg₂ Timed.mk hv h.2)

end
end Delta
