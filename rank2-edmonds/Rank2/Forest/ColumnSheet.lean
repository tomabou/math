import Rank2.Forest.QueueMasks
import Rank2.Meso.Owner

/-! The complementary strip of a component needs each real pivot
column and its projection representative. Scatter both kinds of
addresses into one bitmap, then use the decoded set for the strip.
A type with no input addresses requires no storage or zeroing. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical


namespace ColumnSheet

open Meso.Cache

variable {m p : ℕ} {A : Wire} {K I : Type} [Fintype I] [Field K] [DecidableEq K]

abbrev Layout (Y : Memory m p) := Y.nodes → Finset (Line m)

def requests (Y : Memory m p) (e : I → Line m) : Select A (Finset (Line m)) :=
  if IsEmpty I then .label ∅ else
    .keep (columns Y e).showAll.make
      ((QueueOrder.filter (fun i => .atIdx .snd i) Finset.univ.toList).bind
        fun l => .send l.toFinset .fst)

theorem requests_ok (g : Gauge K) (x : A K) (Y : Memory m p) (e : I → Line m) :
    Selects g (requests Y e) x (fun S => S = needs Y (Finset.univ.image e))
      (28*width m*Fintype.card I) 0 := by
  unfold requests
  split
  · next hi => exact Selects.label (by simp [needs])
  next hi =>
  have hh : Nonempty I := not_isEmpty_iff.mp hi
  have hp := Locations.showAll_ok (q:=columns Y e) (e:=request Y e) (h:=height g) (x:=x)
    (columns_ok Y e (height g) x)
  rw [request_set,Fintype.card_sum] at hp
  let S := needs Y (Finset.univ.image e)
  have ht (i : Line m) :
      Meets ((Code.atIdx (Code.snd (A:=A) (B:=Table (Line m) Flag)) i).run
        (height g) (x,Large.PutMask.bits S)) (Large.PutMask.bits S i) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h := QueueOrder.filtered ht Finset.univ.toList
  rw [Finset.length_toList,Finset.card_univ] at h
  refine (Arrives.keep hp (Arrives.bind (v:=0) (b:=0) h ?_)).weaken ?_ le_rfl
  · rintro _ _ ⟨rfl,rfl⟩
    refine Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨?_,rfl⟩
    ext i
    simp [Large.PutMask.bits,S]
  have hc : m ≤ m*Fintype.card I := Nat.le_mul_of_pos_right _ Fintype.card_pos
  simp only [Line,Fintype.card_prod,Fintype.card_fin,width]
  ring_nf at hc ⊢
  omega

def price (m n : ℕ) := 30*width m*n

end ColumnSheet
end Rank2.Forest
