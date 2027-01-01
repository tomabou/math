import FastLDMI.Hunt.Finish

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

def startState (d : Axis V) (m : V → V) (f : V → K) := do
  let a ← tab d (fun i => Pulse.read m i)
  let b ← tab d (fun _ => ref Kind.off)
  let c ← tab d (fun _ => ref 0)
  let e ← tab d (fun i => ref i)
  let g ← tab d (fun _ => ref (0:K))
  let r ← tab d (fun i => do
    let x ← Pulse.read f i
    let z ← fzero x
    Pulse.neg z)
  let u ← tab d (fun _ => ref none)
  pack a b c e g r u 1

theorem startState_val (d : Axis V) (D : Data V K) :
    (startState d D.hub D.c).val = initial D := by
  simp only [startState,bind_val,tab_val,ref_val,Pulse.read,fzero,pack_val,initial]
  congr 1
  funext i; apply Bool.eq_iff_iff.mpr
  simp only [neg_val,decide_eq_true_eq,ne_eq]

theorem startState_le (d : Axis V) (m : V → V) (f : V → K) :
    (startState d m f).time ≤ 80*(d.len+1) := by
  unfold startState
  refine (block (tab_le d (n:=3) ?_) fun a => block (tab_le d (n:=1) ?_) fun b =>
    block (tab_le d (n:=1) ?_) fun c => block (tab_le d (n:=1) ?_) fun e =>
    block (tab_le d (n:=1) ?_) fun g => block (tab_le d (n:=10) ?_) fun r =>
    block (tab_le d (n:=1) ?_) fun u => (pack_time ..).le).trans ?_
  all_goals first | exact fun _ => le_rfl | skip
  all_goals try simp only [bind_time,Pulse.read,fzero,Pulse.neg,test_time,ref_time,ite_self]
  all_goals intros; omega

def scan (d : Axis V) (m : V → V) (o : V → V → Pulse K) (f : V → K)
    (h : V) (p b : List V) := do
  let k ← fuel d
  let s ← startState d m f
  let x ← Pulse.join s p
  let r ← loop (run d m o f h p b) k x
  view r (fun z => ref z) (fun y => Pulse.fst y)

variable {p b : List V}

theorem Setup.scan (u : Setup D o C h p b q c) (d : Axis V) (m : M.Facts) :
    (Code.scan d D.hub o D.c h p b).Ensures (Done M C q c)
      (128*(d.len+1)+32768*(C.card+1)*((small D C h).card+1)) := by
  obtain ⟨⟨x,v,y⟩,r⟩ := u.finish d m
  simp only [Code.scan,Ensures,bind_val,bind_time,startState_val,Pulse.join,v,view,Sum.elim_inl,
    ref_val,ref_time]
  refine ⟨y,?_⟩
  have := startState_le d D.hub D.c
  have := fuel_le d
  omega


end
end FastLDMI.Hunt.Code
