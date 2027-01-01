import FastLDMI.Former.Sparse

/-! # Recording the successive rows at their time of creation -/
open Matrix Finset LDMI
namespace FastLDMI.Former
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] {k : ℕ}
  {s : Fin k → Event V K} {P : Input V K} {D : Finset V}

abbrev Log (V K : Type) (k : ℕ) := (V → V → K) × Board V K k

def add (v : Axis V) (a b : V → K) :=
  tab v fun i => do
    let x ← read a i
    let y ← read b i
    fadd x y

def record (v : Axis V) (s : Fin k → Event V K) (Y : Matrix (Fin k) V K)
    (i : Fin k) (z : Log V K k) := do
  let m ← Pulse.fst z
  let f ← Pulse.snd z
  let w ← read s i
  let h ← ref w.hub
  let a ← read m h
  let b ← read Y i
  let c ← add v a b
  let g ← Pulse.put m h c
  let o ← Pulse.put f i c
  Pulse.join g o

def recover (v : Axis V) (s : Fin k → Event V K) (L : Matrix V V K)
    (Y : Matrix (Fin k) V K) := do
  let m ← tab v (read L)
  let f ← tab (slots k) (read Y)
  let z ← Pulse.join m f
  let y ← steps z (record v s Y) k le_rfl
  let t ← Pulse.snd y
  ref (Matrix.of t)

omit [DecidableEq V] in
theorem add_time (v : Axis V) (a b : V → K) :
    (add v a b).time ≤ 4+v.len*15 :=
  tab_le v (n:=11) (fun _ => le_rfl)

theorem record_time (v : Axis V) (s : Fin k → Event V K) (Y : Matrix (Fin k) V K)
    (i : Fin k) (z : Log V K k) :
    (record v s Y i z).time ≤ 40+v.len*15 := by
  have e := add_time v (z.1 (s i).hub) (Y i)
  simp only [record,bind_time,ref_time,ref_val,Pulse.fst,Pulse.snd,Pulse.read,Pulse.put,Pulse.join]
  omega

theorem recover_time (v : Axis V) (s : Fin k → Event V K) (L : Matrix V V K)
    (Y : Matrix (Fin k) V K) (h : k ≤ v.len) :
    (recover v s L Y).time ≤ 40*(v.len+1)^2 := by
  have a := tab_le v (p:=read L) (n:=3) (fun _ => le_rfl)
  have b := tab_le (slots k) (p:=read Y) (n:=3) (fun _ => le_rfl)
  have c := steps_le ((tab v (read L)).val,(tab (slots k) (read Y)).val)
    (record_time v s Y) (le_refl k)
  rw [slots_len] at b
  simp only [recover,bind_time,ref_time,Pulse.join,Pulse.snd]
  nlinarith [Nat.mul_le_mul_right v.len h]

variable [Fintype V] (w : Path P D s)

def Correct (w : Path P D s) (t : ℕ) (z : Log V K k) :=
  z.1 = w.L t ∧ ∀ j : Fin k, j.val < t → z.2 j = forms w j

theorem record_val (v : Axis V) (i : Fin k) (z : Log V K k) (h : Correct w i z) :
    Correct w (i.val+1) (record v s (delta w) i z).val := by
  have e : (add v (w.L i (s i).hub) (delta w i)).val = forms w i := by
    change w.L i (s i).hub + (forms w i - w.L i (s i).hub) = forms w i
    exact add_sub_cancel ..
  simp only [record,bind_val,ref_val,Pulse.fst,Pulse.snd,Pulse.read,h.1,e,Pulse.put,Pulse.join,
    Correct]
  constructor
  · ext a
    by_cases p : a = (s i).hub
    · subst a; rw [Function.update_self]; rfl
    rw [Function.update_of_ne p,(w.step i).matrix,other_row p]
  intro j l
  by_cases p : j = i
  · subst j; rw [Function.update_self]
  rw [Function.update_of_ne p,h.2 _ (by omega)]

theorem recover_val (v : Axis V) :
    (recover v s (w.L 0) (delta w)).val = forms w := by
  have t := steps_induction ((w.L 0 : V → V → K),(delta w : Board V K k))
    (record v s (delta w)) (Correct w) ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    (record_val w v) le_rfl
  ext i j
  exact congrFun (t.2 i i.isLt) j

end
end FastLDMI.Former
