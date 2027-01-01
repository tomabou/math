import UGrowth

/-!
# A bounded activation loop

Only a displacement is carried across iterations. Recomputing the
translated network from the original data is essential to the height
estimate. The remaining number of dormant blocks bounds the number
of successful displacements.
-/
set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform
open Activation

variable {I F : Type} [Ix I] [DecidableEq I] {q : ℕ}

namespace Job

def activationStep (r : Network I) (o : Bool) (S : Mask I) (G : Fin q → Slot)
    (lower : LocalSolver I) (z : I → Slot) : Job (Stage I) := do
  let _ ← visit
  match ← move r z with
  | none => return .miss
  | some (a,_) =>
    match ← round a o S G lower with
    | .miss => return .miss
    | .hit v => return .hit (← vadd z v)
    | .grow w => return .grow (← vadd z w)

def activationLoop (r : Network I) (o : Bool) (S : Mask I) (G : Fin q → Slot)
    (lower : LocalSolver I) : ℕ → (I → Slot) → Job (Option (I → Slot))
  | 0, _ => pure none
  | fuel+1, z => do
    match ← activationStep r o S G lower z with
    | .miss => return none
    | .hit v => return some v
    | .grow w => activationLoop r o S G lower fuel w

def layer (N : ℕ) (G : Fin q → Slot) (o : Bool) (lower : LocalSolver I) :
    LocalSolver I := fun r S => activationLoop r o S G lower (N+1) (fun _ => 0)

end Job

def passFee (N K : ℕ) := 4 + (moveFee N + (roundFee N K + (N*18+2)))
def layerFee (N K : ℕ) := (N+1) * passFee N K

variable [Fintype I] [Field F] [Height F] [DecidableEq F] [Infinite F]
    {s : Tape F} {p : Net I F} {r : Network I} {S : Mask I} {o : Bool}
    {g : Fin q → F} {G : Fin q → Slot} {x : I → F} {z : I → Slot} {lower : LocalSolver I}
    {N L Y K B H k rem : ℕ}

namespace Checks

def StepPost (p : Net I F) (o : Bool) (S : Mask I) (N L Y k rem : ℕ)
    (t : Tape F) (ans : Stage I) : Prop :=
  match ans with
  | .miss => ¬ p.N (inside S)
  | .hit v => AnswerOn p S (output N L Y) t (some v)
  | .grow w => ∃ y, t.Vec w y (used (k+1) L Y) ∧ 0 < rem ∧ Centre p o (inside S) y (rem-1)

theorem activationStep (hn : card I ≤ N) (hq : Net.gridLimit I < q)
    (qbound : q ≤ 256*(N+1)^3) (hp : s.Net r p B) (hg : s.Vec G g L)
    (ig : Function.Injective g) (sub : SolvesOn s lower o (request N B L Y) Y K H)
    (count : k + rem = N) (hz : s.Vec z x (used k L Y))
    (cz : Centre p o (inside S) x rem) :
    Checks s (Job.activationStep r o S G lower z) (passFee N K) (Activation.peak N B L Y H)
      (StepPost p o S N L Y k rem) := by
  have hp' := hp.mono (show B ≤ base N B L Y from Nat.le_add_right _ _)
  have hz' := hz.mono ((used_le (N := N) (by omega) L Y).trans
    (show output N L Y ≤ base N B L Y from Nat.le_add_left _ _))
  have hm : translated N B L Y ≤ Activation.peak N B L Y H := by unfold Activation.peak; omega
  have hr : testHt N (translated N B L Y) L Y H ≤ Activation.peak N B L Y H := by unfold Activation.peak; omega
  have hy : Y ≤ width L Y := by unfold width; omega
  have sum : used k L Y + width L Y + 1 ≤ output N L Y := by
    rw [used_step]
    exact used_le (by omega) _ _
  have ho : output N L Y ≤ Activation.peak N B L Y H := Nat.le_add_left _ _
  unfold Job.activationStep
  refine (visit s _).bind' (d := moveFee N + (roundFee N K + (N*18+2))) le_rfl le_rfl ?_
  intro t st _ _
  refine (move N hn (hp'.use st) (hz'.use st)).bind'
    (d := roundFee N K + (N*18+2)) le_rfl hm ?_
  rintro u tu (_|⟨a,_⟩) res
  · exact (res cz.regular).elim
  have su := st.trans tu
  obtain ⟨_,now,_⟩ := res
  refine (round hn hq qbound now (hg.use su) ig cz.ready (sub.use su)).bind'
    (d := N*18+2) le_rfl hr ?_
  rintro d ud (_|v|w) ans
  · exact .done (cz.miss ans)
  · obtain ⟨y,hv,on,hit⟩ := ans
    refine (vadd (hz.use (su.trans ud)) (hv.mono hy)).bind' (d := 0)
      (by omega) (sum.trans ho) ?_
    exact fun _ _ _ hv' => .done ⟨_,hv'.mono sum,cz.hit on hit⟩
  · obtain ⟨y,hw,prog⟩ := ans
    refine (vadd (hz.use (su.trans ud)) hw).bind' (d := 0)
      (by omega) (sum.trans ho) ?_
    intro e _ _ hw'
    rw [used_step] at hw'
    exact .done ⟨_,hw',cz.next prog⟩

theorem activationLoop (hn : card I ≤ N) (hq : Net.gridLimit I < q)
    (qbound : q ≤ 256*(N+1)^3) (hp : s.Net r p B) (hg : s.Vec G g L)
    (ig : Function.Injective g) (sub : SolvesOn s lower o (request N B L Y) Y K H)
    (count : k + rem = N) (hz : s.Vec z x (used k L Y))
    (cz : Centre p o (inside S) x rem) :
    Checks s (Job.activationLoop r o S G lower (rem+1) z)
      ((rem+1) * passFee N K) (Activation.peak N B L Y H) (AnswerOn p S (output N L Y)) := by
  induction rem generalizing k s z x with
  | zero =>
    rw [Job.activationLoop,zero_add,one_mul]
    refine (activationStep hn hq qbound hp hg ig sub count hz cz).bind'
      (d := 0) (Nat.add_zero _).le le_rfl ?_
    rintro t _ (_|_|_) result
    · exact .done result
    · exact .done result
    · obtain ⟨_,_,bad,_⟩ := result
      exact (Nat.lt_irrefl _ bad).elim
  | succ rem ih =>
    rw [Job.activationLoop,Nat.succ_mul (rem+1),Nat.add_comm ((rem+1)*passFee N K)]
    refine (activationStep hn hq qbound hp hg ig sub count hz cz).bind'
      (d := (rem+1)*passFee N K) le_rfl le_rfl ?_
    rintro t st (_|_|w) result
    · exact .done result
    · exact .done result
    · obtain ⟨y,hw,_,cw⟩ := result
      exact ih (k := k+1) (hp.use st) (hg.use st) (sub.use st) (by omega) hw cw

theorem layer (hn : card I ≤ N) (hq : Net.gridLimit I < q)
    (qbound : q ≤ 256*(N+1)^3) (hp : s.Net r p B) (hg : s.Vec G g L)
    (ig : Function.Injective g) (sub : SolvesOn s lower o (request N B L Y) Y K H)
    (ready : p.Ready o (inside S)) :
    Checks s (Job.layer N G o lower r S)
      (layerFee N K) (Activation.peak N B L Y H) (AnswerOn p S (output N L Y)) := by
  have hz : s.Vec (fun _ : I => 0) (0 : I → F) (used 0 L Y) :=
    fun _ => s.zero.mono (by simp [used])
  exact activationLoop hn hq qbound hp hg ig sub (zero_add _) hz (Centre.initial hn ready)

end Checks
end SymbolicRank.Uniform
