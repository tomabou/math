import FastLDMI.Canopy.Tables

/-! # Physical entries of the expanded contact matrix -/
open Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse Redo
variable {V T I K W : Type} [DecidableEq V] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {k m n h : ℕ} [Field K]
variable [DecidableEq K] (v : Axis (Axes T I)) (u : Axis (Axes W I)) (d : Slot W k)
    (s : Fin k → Event (Axes T I) K) (M : Fin (k+1) → Axes T I → Axes T I)
    (A : Cache W I k) (Y : Stripe (Axes T I) K) (B : Matrix (Axes T I) (Axes T I) K)

def fetch (x y : Axes W I) (i j : I ⊕ I) := do
  let a ← ref (inr i : Axes T I)
  let b ← ref (inr j : Axes T I)
  let r ← locate v M a b
  let p ← checkPtr u A r i x
  let q ← checkPtr u A r j y
  let yes ← both p q
  test yes (fun _ => lookup v s Y B r a b) (fun _ => ref 0)

def entry (x y : Axes W I) := do
  let a ← ownerAt d s x
  let b ← ownerAt d s y
  Pulse.cases a (fun _ => ref 0) fun i =>
    Pulse.cases b (fun _ => ref 0) fun j => fetch v u s M A Y B x y i j

def contacts := tab u fun x => tab u (entry v u d s M A Y B x)

theorem fetch_le (l : k < 2^h) (x y : Axes W I) (i j : I ⊕ I) :
    (fetch v u s M A Y B x y i j).time ≤ 110+h*67 := by
  have t := locate_le v M (inr i) (inr j) l
  have q := lookup_le v s Y B (locate v M (inr i) (inr j)).val (inr i) (inr j)
  simp only [fetch,bind_time,ref_time,ref_val,checkPtr,Pulse.read,equal,Pulse.both,test_time,ite_self]
  split <;> omega

theorem entry_le (l : k < 2^h) (x y : Axes W I) :
    (entry v u d s M A Y B x y).time ≤ 162+h*67 := by
  have a := ownerAt_le d s x
  have b := ownerAt_le d s y
  simp only [entry,bind_time,cases_time,ref_time]
  split
  · omega
  next i _ =>
    split
    · omega
    next j _ => have := fetch_le v u s M A Y B l x y i j; omega

theorem contacts_le (l : k < 2^h) :
    (contacts v u d s M A Y B).time ≤ 4+u.len*(4+u.len*(162+h*67+4)+4) :=
  tab_le u fun x => tab_le u (entry_le v u d s M A Y B l x)

variable [Fintype T] [Fintype I] {s} {S : Chart T I K} {U : Finset (Axes T I)}
    (w : Unroll.Path (plant S) U s)

theorem fetch_val (x y : Axes W I) (i j : I ⊕ I) :
    (fetch v u s (groups w) (pointers d s) Y B x y i j).val =
      if ptr d s (stage w i j).val i = x ∧ ptr d s (stage w i j).val j = y then
        gate s Y B (stage w i j) (inr i) (inr j) else 0 := by
  simp only [fetch,bind_val,ref_val,locate_val,checkPtr,Pulse.read,equal,pointers,
    test_val,both_val,decide_eq_true_eq,lookup_val]
 
theorem contacts_val :
    (contacts v u d s (groups w) (pointers d s) Y B).val = deposit d s (groups w) Y B := by
  funext x y
  simp only [contacts,tab_val,entry,bind_val,ownerAt_val,cases_val,fetch_val,deposit]
  cases owner d s x <;> cases owner d s y <;> rfl

end FastLDMI.Harvest.Code
