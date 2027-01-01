import FastLDMI.TS2.Current.Limit

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Current

open Pulse (ref read fmul fsub tab tab_val tab_le bind_val bind_time ref_val ref_time
  test test_val test_time equal)
open Unroll
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {v : Axis V} {P : Input V K} {r f : V → K} {k : ℕ}
    {x y : Stripe V K} {D : Finset V} {s : Fin k → Event V K}
    {o : Event V K} {L M : Matrix V V K} {h : V}

open Recursive
variable {m : ℕ} {Q G B : PairTable m K} {p : Labels m} {α : Labels m → K}
    {u : Axis (Space m)} {S : Chart (Nodes m) (Fin m) K}
    {W : Finset (Space m)} {t : Fin k → Event (Space m) K}

def source (α : Labels m → K) : Space m → K := Sum.elim 0 α

def replicate (α : Labels m → K) :=
  Pulse.fill (Recursive.pairs m) (Recursive.pairs m)
    fun j _ => read α j

theorem replicate_time (α : Labels m → K) :
    (replicate α).time ≤ 42*(m+1)^2 := by
  refine (Pulse.fill_time (n:=3) _ _ (fun _ _ => le_rfl)).trans ?_
  rw [pairs_len]
  nlinarith [Nat.zero_le (m^2)]

theorem product (Q : PairTable m K) (α : Labels m → K) (p : Labels m) :
    (Q * (replicate α).val) p p = (Q *ᵥ α) p := by
  rfl

def emit (Q : PairTable m K) (α : Labels m → K) (p : Labels m) := do
  let j ← other p
  let a ← Pulse.cell Q p p
  let b ← Pulse.cell Q p j
  let x ← read α p
  let y ← read α j
  let c ← fmul a x
  let d ← fmul b y
  Pulse.fadd c d

theorem emit_val (q : Localized Q) (α : Labels m → K) (p : Labels m) :
    (emit Q α p).val = (Q *ᵥ α) p := by
  have e := two q.transpose p p (replicate α).val
  rw [transpose_transpose,product] at e
  simp only [emit,bind_val,other_val,Pulse.cell_val,Pulse.read,fmul,Pulse.fadd]
  exact e

theorem emit_time (Q : PairTable m K) (α : Labels m → K) (p : Labels m) :
    (emit Q α p).time ≤ 42 := by
  simp only [emit,bind_time,other_time,Pulse.cell_time,Pulse.read,fmul,Pulse.fadd]
  decide

variable [DecidableEq K]

def seed (u : Axis (Space m)) (G Q : PairTable m K) (α : Labels m → K) := do
  let f ← tab (pairs m) (emit Q α)
  let B ← replicate f
  tab u fun x => Pulse.view x (fun _ => ref 0) (fun p => entry G B p p)

theorem view_val {W T U : Type} (x : W ⊕ T) (f : W → Pulse U) (g : T → Pulse U) :
    (Pulse.view x f g).val = Sum.elim (fun i => (f i).val) (fun j => (g j).val) x := by
  cases x <;> rfl

theorem seed_val (u : Axis (Space m)) (w : Localized G) (q : Localized Q) (α : Labels m → K) :
    (seed u G Q α).val = source (Gauge.pull G (Q *ᵥ α)) := by
  have e : (tab (pairs m) (emit Q α)).val = Q *ᵥ α := funext (emit_val q _)
  rw [seed,bind_val,e,bind_val,tab_val]
  simp only [view_val,ref_val,entry_val w,product,mulVec_transpose]
  rfl

end Current

end
end FastLDMI.TS2
