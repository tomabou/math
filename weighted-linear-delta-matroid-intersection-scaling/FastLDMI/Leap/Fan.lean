import FastLDMI.Leap.Test

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap.Code
open Arbor Polar Motion Isle Stability Rise Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

def make (m : V → V) (k : V → Star.Kind) (r : V → K) := do
  let g ← ref m
  let b ← ref k
  let a ← ref r
  ref (Decision.mk g b a)

theorem make_val (m : V → V) (k : V → Star.Kind) (r : V → K) :
    (make m k r).val = Decision.mk m k r := rfl

theorem make_time (m : V → V) (k : V → Star.Kind) (r : V → K) :
    (make m k r).time = 7 := rfl

def fan (v : Axis V) (x : Store V K) (h : V) (f : V → K) := do
  let g ← read x.m h
  let y ← read f g
  let a ← finv y
  let b ← tab v (fun _ => ref Star.Kind.off)
  let r ← tab v fun i => do
    let k ← read f i
    fmul k a
  make x.m b r

theorem fan_val (v : Axis V) (x : Store V K) (h : V) (f : V → K) :
    (fan v x h f).val = sweep x h f := by
  simp only [fan,bind_val,Pulse.read,finv_val,tab_val,ref_val,fmul,make_val,sweep,div_eq_mul_inv]

theorem fan_le (v : Axis V) (x : Store V K) (h : V) (f : V → K) :
    (fan v x h f).time ≤ 42+v.len*16 := by
  refine (block (le_refl 3) fun _ => block (le_refl 3) fun _ =>
    block (finv_le _) fun _ => block (tab_le v (n:=1) fun _ => le_rfl) fun _ =>
    block (tab_le v (n:=7) fun _ => le_rfl) fun _ => (make_time ..).le).trans (by omega)

def neutral (x : Store V K) : Decision V K := ⟨x.m,fun _ => .off,fun _ => 0⟩

def idle (v : Axis V) (x : Store V K) := do
  let b ← tab v (fun _ => ref Star.Kind.off)
  let r ← tab v (fun _ => ref (0:K))
  make x.m b r

theorem idle_val (v : Axis V) (x : Store V K) : (idle v x).val = neutral x := rfl

theorem idle_le (v : Axis V) (x : Store V K) :
    (idle v x).time ≤ 20+v.len*10 := by
  refine (block (tab_le v (n:=1) fun _ => le_rfl) fun _ =>
    block (tab_le v (n:=1) fun _ => le_rfl) fun _ => (make_time ..).le).trans (by omega)

theorem neutral_back (x : Store V K) : (neutral x).back = 1 := by
  have e : (neutral x).mix = 0 := by
    ext i j; simp [Decision.mix,Decision.rate,neutral]
  rw [Decision.back,e,sub_zero]


end
end FastLDMI.Leap.Code
