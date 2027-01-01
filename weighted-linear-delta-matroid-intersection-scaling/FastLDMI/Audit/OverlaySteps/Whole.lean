import FastLDMI.Audit.OverlaySteps.Main
import FastLDMI.Audit.OverlaySteps.Initial
import FastLDMI.Audit.OverlaySteps.Fresh

/-! Independence from uninitialized storage for all entry points. -/

namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI Format
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

local notation "W" => V T I R
local notation "J" => direct W
local notation "E" => border W K
local notation "D" => remove W K

theorem boot_fresh (A : Mat (Axes T I) K)
    (u v : W → W → K) (x y : W → ℕ) :
    boot z K A u x = boot z K A v y := by
  let g : W → W → Log K := fun i j => (Realize.load z K).run ((A,i),j)
  have e : (fun i => fill z.axis (g i) (u i)) =
      (fun i => fill z.axis (g i) (v i)) :=
    funext fun i => fill_fresh z.axis (g i) (u i) (v i)
  unfold g at e
  simp only [boot,e,fill_fresh z.axis _ u v,fill_fresh z.axis _ x y]

theorem execute_fresh {A : Type} {a : Format A}
    {b : A → Mat W K} {s : A → Finset W} {val : A → Mat W K}
    {base : Cell z K b 100} {mark : Cell z K (fun p : A × W => p.2 ∈ s p.1) 500}
    {entry : Cell z K (fun p : (A × W) × W => val p.1.1 p.1.2 p.2) 32000}
    (B : Realize a (matrix W K) base) (M : Realize (a.pair J) bit mark)
    (Y : Realize ((a.pair J).pair J) (direct K) entry) (x : a.rep) (h h' : Work W K) :
    execute z K (s := s) (val := val) B M Y x h =
      execute z K (s := s) (val := val) B M Y x h' := by
  simp only [execute,record_fresh z.axis _ h.bits h'.bits,
    update_fresh z.axis _ _ _ h.tables h'.tables]

theorem insert_fresh (x : (E).rep) (h h' : Work W K) :
    startInsert z K x h = startInsert z K x h' := by
  exact execute_fresh z K (s := insDirty K)
    (val := fun p : BorderInput W K => pivot (bordered K p) p.2.2.1 p.2.2.2.1)
    ((Realize.input z K E).fst.cap (m := 100) (of_decide_eq_true rfl))
    (Realize.insertMark z K) ((Realize.insert z K).cap (m := 32000) (of_decide_eq_true rfl))
    x h h'

theorem delete_fresh (x : (D).rep) (h h' : Work W K) :
    startDelete z K x h = startDelete z K x h' := by
  exact execute_fresh z K (s := delDirty K)
    (val := fun p : DeleteInput W K => strip p.1 p.2.1 p.2.2)
    ((Realize.input z K D).fst.cap (m := 100) (of_decide_eq_true rfl))
    (Realize.deleteMark z K) (Realize.delete z K) x h h'

end FastLDMI.Audit.OverlaySteps
