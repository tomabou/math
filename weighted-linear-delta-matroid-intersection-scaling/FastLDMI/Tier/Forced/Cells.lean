import FastLDMI.Tier.Forced.Choice

/-! # Meter the clipped row, the rank-one correction and each dual increment -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Forced
open Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}


def clipped (x : Fin m → K) (q : Fin m → ℤ) (h : Fin m) (l : ℤ) (j : Fin m) := do
  let v ← Pulse.read x j
  let w ← Pulse.equal (ordinal m) j h
  test w (fun _ => ref v) fun _ => do
    let a ← Pulse.read q j
    let b ← Pulse.read q h
    let c ← intAdd l l
    let y ← intAdd b c
    let d ← intLE a y
    test d (fun _ => ref v) (fun _ => ref 0)

def offset (x : Fin m → K) (h j : Fin m) := do
  let v ← Pulse.read x j
  let w ← Pulse.equal (ordinal m) h j
  test w (fun _ => fsub v 1) (fun _ => ref v)

def raise (q : Fin m → ℤ) (h : Fin m) (z : Flags m) (l : ℤ) (j : Fin m) := do
  let v ← Pulse.read q j
  let a ← Pulse.read z j
  test a (fun _ => do
    let w ← Pulse.equal (ordinal m) j h
    test w (fun _ => intAdd v l) (fun _ => intSub v l)) (fun _ => ref v)

theorem clipped_val (x : Fin m → K) (q : Fin m → ℤ) (h : Fin m) (l : ℤ) (j : Fin m) :
    (clipped x q h l j).val = Adapt.selected true q h l x j := by
  simp [clipped,Pulse.read,Pulse.equal,test_val,intAdd,intLE,Adapt.selected,trimFan,two_mul]
  split_ifs <;> tauto

theorem offset_val (x : Fin m → K) (h j : Fin m) :
    (offset x h j).val = (x - Star.unitVec K h) j := by
  simp [offset,Pulse.read,Pulse.equal,test_val,Star.delta,fsub]; split <;> simp

omit [Field K] in
theorem raise_val (s : Adapt.Stage K m) (q : Fin m → ℤ) (j : Fin m) :
    (raise q s.hub s.scope s.len j).val = s.pay q j := by
  simp [raise,Pulse.read,Pulse.equal,test_val,intAdd,intSub,Adapt.Stage.pay_apply,grow]

theorem clipped_time (x : Fin m → K) (q : Fin m → ℤ) (h : Fin m) (l : ℤ) (j : Fin m) :
    (clipped x q h l j).time ≤ 33 := by
  simp only [clipped,Pulse.read,Pulse.equal,bind_time,test_time,ref_time,intAdd,intLE]
  split_ifs <;> decide

theorem offset_time (x : Fin m → K) (h j : Fin m) :
    (offset x h j).time ≤ 13 := by
  simp only [offset,Pulse.read,Pulse.equal,bind_time,test_time,ref_time,fsub]
  split <;> decide

theorem raise_time (q : Fin m → ℤ) (h : Fin m) (z : Flags m) (l : ℤ) (j : Fin m) :
    (raise q h z l j).time ≤ 19 := by
  simp only [raise,Pulse.read,Pulse.equal,bind_time,test_time,ref_time,intAdd,intSub]
  split_ifs <;> decide

end
end FastLDMI.Tier.Forced
