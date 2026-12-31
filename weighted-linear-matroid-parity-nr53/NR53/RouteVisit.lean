import NR53.Ledger
import NR53.OfferCost

/-! Each active iteration pays for the window proposer, distance
test, and a refresh exactly on the reflected branch. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d m L P : ℕ}
namespace Route
variable {x : Input F} {b u v : Answer} {f : Service F} {y : Fragment}
variable [DecidableEq F] {W : Input F → ℝ} {s : ℝ} {I : Type*} {Z : I → ℝ}
namespace Charged
variable (z : Charged s W f)

section

include z

theorem paid_step (x : I → Input F) (b : I → Answer) (L j : I → ℕ)
    (v : ∀ i, Valid (x i,b i)) (p : ∀ i, 0 < (x i).rows) :
    Paid F (fun i => (x i,b i,L i,encode (x i) (path f (x i) (b i) (L i) (j i))))
      (fun i => encode (x i) (path f (x i) (b i) (L i) (j i+1)))
      (fun i => billStep W f (x i) (b i) (L i) (j i)) := by
  let d := fun i => path f (x i) (b i) (L i) (j i)
  let a := fun i => (x i,b i,L i,encode (x i) (d i))
  let T := fun i => billStep W f (x i) (b i) (L i) (j i)
  have h : Budget T := fun i => z.allow (p i) _ _ _
  have g := Paid.input (T := T) (F := F) (a := a)
  have u := g.snd.snd.snd
  apply Paid.split (p := fun i => (d i).1) h u.fst.fst
  · apply (u.pull (fun i : {i // (d i).1 = true} => i.val)).congr
    intro i
    change encode (x i) (d i) = encode (x i) (step f (x i) (b i) (L i) (d i))
    rw [step,ite_eq_left i.property]
  · let D := {i // (d i).1 ≠ true}
    let c : D → Answer := fun i => (d i).2.1
    let y : D → Fragment := fun i => f.run (x i,c i)
    have w (i : D) : Valid (x i,c i) := by
      obtain ⟨_,_,e,_⟩ := travelled (v i) (p i) f (L i) (j i)
      exact e.valid
    have l (i : D) : usage (f.capacity (x i).rows) (x i) (b i) (L i) (y i)*W (x i) ≤ T i.val := by
      unfold T billStep spend
      rw [ite_eq_right i.property]
      exact le_add_of_nonneg_left zero_le_one
    have r (i : D) : price (f.capacity (x i).rows) W (x i,c i) (y i) ≤ T i.val :=
      (mul_le_mul_of_nonneg_right (use_ge _ _ _ _ _) (zero_le_one.trans (z.one (p i)))).trans (l i)
    have m := g.pull (fun i : D => i.val)
    have k := m.snd.snd.snd
    have q := k.fst.snd.fst
    have run := ((m.fst.pair q).pair k.snd).seq
      (z.paid (fun i : D => x i) c w (fun i => p i) r)
    have inp := m.fst.pair (m.snd.fst.pair (m.snd.snd.fst.pair
      (q.pair (k.snd.pair run))))
    apply (inp.seq (z.paid_offer (fun i : D => x i) (fun i => b i) (fun i => L i) c y
      (fun i => f.gives _ _ (p i) (w i)) (fun i => p i) l)).congr
    intro i
    change _ = encode (x i) (step f (x i) (b i) (L i) (d i))
    rw [step,ite_eq_right i.property]

end

/-! Composite charged loop. One implementation handles all cutoffs
and dimensions. The endpoint sum is derived from the actual run. -/
section

include z

theorem paid_loop (x : I → Input F) (b : I → Answer) (L : I → ℕ)
    (v : ∀ i, Valid (x i,b i)) (p : ∀ i, 0 < (x i).rows) :
    Paid F (fun i => (entry (x i,b i),L i)) (fun i => output f (x i) (b i) (L i))
      (fun i => billLoop W f (x i) (b i) (L i)) := by
  let a := fun i => (entry (x i,b i),L i)
  let T := fun i => billLoop W f (x i) (b i) (L i)
  let U := fun i => billStep W f (x i) (b i) (L i)
  let n := fun i => (x i).rows
  let state := fun i j => encode (x i) (path f (x i) (b i) (L i) j)
  have h : Budget T := fun i => (z.one (p i)).trans (z.startBill (p i) _ _)
  have input := Paid.input (F := F) (T := T) (a := a)
  have y := input.fst.fst
  have k := (Fixed.bit (F := F) false).paid a h
  have e := (k.pair (y.snd.pair y.snd)).pair input.fst.snd
  have total (i : I) : ∑ j ∈ range (n i), U i j ≤ ((1:ℕ):ℝ)*T i := by
    rw [Nat.cast_one,one_mul]
    exact le_add_of_nonneg_left (zero_le_one.trans (z.one (p i)))
  have out : Paid F a (fun i => state i (n i)) T := by
    apply Paid.amortized (s := state) (U := U) (n := n) h
      (fun i j _ => z.allow (p i) _ _ _) 1 total y.fst.fst.fst e
    have m := Paid.input (T := fun j : Tick n => U j.1 j.2.val) (F := F)
      (a := fun j : Tick n => ((a j.1,j.2.val),state j.1 j.2.val))
    have g := m.fst.fst.fst.fst
    exact (g.fst.pair (g.snd.pair (m.fst.fst.snd.pair m.snd))).seq
      (z.paid_step (I := Tick n) (fun j => x j.1) (fun j => b j.1) (fun j => L j.1)
        (fun j => j.2.val) (fun j => v j.1) (fun j => p j.1))
  exact out.fst.snd.snd

end

end Charged
end Route

end NR53.Ordinary
