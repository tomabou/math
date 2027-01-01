import FastLDMI.TS2.Cross.Support

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Cross

open Compress Physical Sparse
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a n l : ℕ} {d : Fin n → Fin a}
    {z : State a K} {t : Fin l → Fin n} {π : Fin n → Fin l}
    {Z : Patch (Fin n) K l} {w : Fin n → ℕ} {i j h k : Fin n} {r u : Fin l}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {f : Clock.Row n K}
    {o : Local.Desk K} {E : ℕ} {mode : Bool}

variable {v : Sound z d t π Z s h k w B f}

variable {g : Fin n → Fin n} {D : Finset (Fin l)} {L : List (Fin l)}

variable {Q : Tables n l}

def response (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (π : Fin n → Fin l) (g : Fin n → Fin n) (Q : Tables n l)
    (Z : Patch (Fin n) K l) (k i j : Fin n) := do
  let e ← Pulse.equal (Strip.fin n) i k
  test e (fun _ => ref false) fun _ => do
    let x ← retained z d Z i j
    let y ← foundAt z d t π g Q i j
    Pulse.either x y

theorem response_val (v : Sound z d t π Z s h k w B f) (i j : Fin n) :
    (response z d t π s.hub (catalog t π s.hub Z) Z k i j).val =
      (desired z d t Z k i j).2 := by
  apply Bool.eq_iff_iff.mpr
  rw [desired_snd,member_iff]
  simp only [response,bind_val,Pulse.equal,test_val,ref_val,decide_eq_true_eq]
  by_cases b : i = k
  · simp [b]
  rw [if_neg b,Pulse.either_val,retained_val,v.choice b]
  simp only [foundAt,bind_val,Pulse.read,located_val,b,ne_eq,not_false_eq_true,true_and]

theorem response_time (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (π : Fin n → Fin l) (g : Fin n → Fin n) (Q : Tables n l)
    (Z : Patch (Fin n) K l) (k i j : Fin n) :
    (response z d t π g Q Z k i j).time ≤ 70 := by
  have r := retained_time z d Z i j
  have c := foundAt_time z d t π g Q i j
  simp only [response,bind_time,Pulse.equal,test_time,ref_time,Pulse.either,ite_self]
  split <;> omega

def number (z : State a K) (d : Fin n → Fin a) (Z : Patch (Fin n) K l)
    (k i j : Fin n) (x : K) := do
  let u ← Pulse.equal (Strip.fin n) i k
  let v ← Pulse.equal (Strip.fin n) j k
  test u (fun _ => test v (fun _ => ref 1) (fun _ => ref 0)) fun _ =>
    test v (fun _ => ref 0) fun _ => do
      let b ← Pulse.bit Z.active i
      test b (fun _ => ref x) fun _ => do
        let r ← read d i
        let c ← read d j
        let a ← cell z.grade r c
        Pulse.fadd a x

theorem number_val (z : State a K) (d : Fin n → Fin a) (Z : Patch (Fin n) K l)
    (k i j : Fin n) (x : K) : (number z d Z k i j x).val = entry z d Z k i j x := by
  simp only [number,bind_val,Pulse.equal,test_val,ref_val,decide_eq_true_eq,Pulse.read,
    Pulse.bit,cell_val,Pulse.fadd,entry,old,submatrix_apply]

theorem number_time (z : State a K) (d : Fin n → Fin a) (Z : Patch (Fin n) K l)
    (k i j : Fin n) (x : K) : (number z d Z k i j x).time ≤ 40 := by
  simp only [number,bind_time,Pulse.equal,test_time,ref_time,Pulse.read,
    Pulse.bit,cell_time,Pulse.fadd,ite_self]
  split_ifs <;> omega

end Cross

end
end FastLDMI.TS2
