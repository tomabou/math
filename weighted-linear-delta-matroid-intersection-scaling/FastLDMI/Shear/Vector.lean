import FastLDMI.Shear.Scan

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Shear
open Arbor Polar Unroll Isle Small Shade Veil
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D J : Finset V} {P Q : Input V K} {i j h : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {o : Event V K} {r s : List (Event V K)}
  {X Y : Stripe V K} {t n B c k : ℕ} {f : V → K} {φ : Finset V → Bool} 
  {A : Matrix V W K} {E : Matrix W V K} {l : List V} {b : Bool}
open Pulse
variable [DecidableEq K]

open Small.Code

def delta (v : Axis V) (b : Bool) (o : Event V K) := do
  let h ← ref o.hub
  let f ← ref o.row
  tab v fun i => do
    let a ← equal v i h
    test a (fun _ => ref 0) fun _ => do
      let z ← read f i
      test b (fun _ => fneg z) (fun _ => ref z)

theorem delta_val (v : Axis V) (b : Bool) (o : Event V K) :
    (delta v b o).val = dir b o := by
  funext i
  simp only [delta,bind_val,ref_val,tab_val,test_val,equal,decide_eq_true_eq,Pulse.read,fneg,dir]

theorem delta_time (v : Axis V) (b : Bool) (o : Event V K) :
    (delta v b o).time ≤ 8 + v.len*20 := by
  simp only [delta,bind_time,ref_time,ref_val]
  apply le_trans (Nat.add_le_add_left (Nat.add_le_add_left (tab_le _ (n:=16) ?_) _) _)
  · omega
  intro i
  simp only [bind_time,equal,test_time,ref_time,Pulse.read,fneg]
  split_ifs <;> decide

theorem sparse_limit (v : Axis V) (w : Axis W) (g : Legal C o) (b : Bool) (A : Matrix V W K) :
    (sparse w (listing v C) o.hub (dir b o) A).time ≤
      7 + 57*C.card + 20*w.len*(Armed.ink o.scope o.row).card := by
  have d := sparse_time w o.hub (dir b o) A (uniq v C)
  rw [len,toFin] at d
  apply d.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i y
  have k := (mem_filter.mp y).2
  have h : o.row i ≠ 0 := fun n => k (by simp [dir,n])
  exact mem_filter.mpr ⟨g.support _ h,h⟩

theorem sparse_correct (v : Axis V) (w : Axis W) (g : Legal C o) (b : Bool)
    (A : Matrix V W K) :
    (sparse w (listing v C) o.hub (dir b o) A).valᵀ = Aᵀ * map b o := by
  apply sparse_val _ _ _ _ (uniq v C)
  intro i n
  exact g.zero b (fun t => n (List.mem_toFinset.mp (by rw [toFin]; exact t)))


end
end FastLDMI.Shear
