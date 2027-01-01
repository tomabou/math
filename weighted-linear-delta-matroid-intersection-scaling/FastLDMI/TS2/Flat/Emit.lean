import FastLDMI.TS2.Flat.Times

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Flat

open TF Dag
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le
  test test_val test_time)
open Star (unitVec)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u v w : Finset V}
    {d : Axis V} {f g r : V → K} {i j : V} {a b c : K} {n k l m o : ℕ}
    {X Y : Site V K} {P Q : List (Site V K)} {E : Engine V K} {F : Book V K n}

variable [DecidableEq K] {H : Fin n → List V} {Z y : List V} {R : List (List V)}

variable {L : List (Line V K)} {x : Line V K} {T : List V}

variable {J : Api V K}

def attach (J : Api V K) (T : List V) (i : ℕ) := do
  let x ← fetch J i
  append x T

def emit (J : Api V K) (T : List V) := do
  let m ← ref J.val.width
  times (attach J T) m 0

theorem attach_time (g : TF.Good J.val F l) (a : Fetch.Fast J.val)
    (T : List V) (i : Fin n) : (attach J T i.val).time ≤ 25+12*n := by
  obtain ⟨_,_,c,d⟩ := fetch_ok g a i
  rw [attach,bind_time]
  have b := append_time (fetch J i.val).val T
  omega

theorem emit_time (g : TF.Good J.val F l) (a : Fetch.Fast J.val) (T : List V) :
    (emit J T).time ≤ 48*(n+1)^2 := by
  rw [emit,bind_time,ref_val,ref_time,g.size]
  have e := times_time (attach J T) n 0 (k:=25+12*n) (fun i => by
    rw [Nat.zero_add];exact attach_time g a T i)
  nlinarith

theorem emit_ok (q : F.Rule h B X) (g : TF.Good J.val F l) (a : Fetch.Fast J.val)
    (e : Disjoint X.zone T.toFinset) (b : T.Nodup) :
    ∃ H : Fin n → List V, Ready F T H ∧ (emit J T).val = List.ofFn H := by
  refine ⟨fun i => (fetch J i.val).val ++ T,⟨?_,?_⟩,?_⟩
  · intro i
    obtain ⟨u,r,_⟩ := fetch_ok g a i
    refine List.nodup_append'.mpr ⟨u,b,?_⟩
    have z := e.mono_left (q.pick i).sub
    rw [← r] at z
    exact fun {_} m j => disjoint_left.mp z (List.mem_toFinset.mpr m) (List.mem_toFinset.mpr j)
  · intro i
    rw [List.toFinset_append,(fetch_ok g a i).2.1]
  rw [emit,bind_val,ref_val,g.size,times_val]
  simp only [Nat.zero_add,attach,bind_val,append_val]

end Flat

end
end FastLDMI.TS2
