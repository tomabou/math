import FastLDMI.Scant.Charge

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Scant
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Ridge Crossing
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable [DecidableEq K]

def aim (o : Event V K) (j : V) :=
  if j = o.hub then o.low.q j + o.len else o.low.q j - o.len

theorem at_head (L : Unroll.Path P U s) (e : i ∈ (s u).scope) :
    Near L i (u.val+1) (across s i (u.val+1)) (aim (s u)) := by
  intro j h
  have v := L.step u
  have a := (v.scope j).mpr (h.trans ((v.scope i).mp e))
  rw [v.price,if_pos a,v.preprice a,add_sub_cancel_right]; rfl

def setting (v : Axis V) (o : Event V K) := do
  let h ← ref o.hub
  let l ← ref o.len
  let b ← ref o.low
  let q ← ref b.q
  tab v fun j => do
    let z ← read q j
    let c ← equal v j h
    test c (fun _ => intAdd z l) (fun _ => intSub z l)

theorem setting_val (v : Axis V) (o : Event V K) :
    (setting v o).val = aim o := by
  funext j
  simp only [setting,bind_val,ref_val,tab_val,Pulse.read,equal,test_val,decide_eq_true_eq,
    intAdd,intSub,aim]

theorem setting_le (v : Axis V) (o : Event V K) :
    (setting v o).time ≤ 12 + v.len*17 := by
  simp only [setting,bind_time,ref_time,ref_val]
  have k (j : V) : (do
      let z ← read o.low.q j
      let c ← equal v j o.hub
      test c (fun _ => intAdd z o.len) (fun _ => intSub z o.len)).time ≤ 13 := by
    simp only [bind_time,Pulse.read,equal,test_time,intAdd,intSub]
    split <;> decide
  have := tab_le v k
  omega

end
end FastLDMI.Scant
