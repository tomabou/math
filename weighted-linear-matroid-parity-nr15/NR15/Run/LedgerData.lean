import NR15.Run.Speed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}

namespace Forest
open Finset
variable {S : Finset ℕ} {d : Data} {r : Mem ℕ} {i j a b u v : ℕ}


abbrev Desk (X : Type) := Data × Mem X
def find (h : ℕ) (b : Desk X) (i : ℕ) := climb b.1 i h
def item (h : ℕ) (b : Desk X) (i : ℕ) := b.2 (find h b i)
def tie (h : ℕ) (b : Desk X) (i j : ℕ) (x : X) : Desk X :=
  let u := find h b i
  let v := find h b j
  (merge b.1 u v,store (store b.2 u x) v x)
def mark (h : ℕ) (b : Desk X) (i : ℕ) (x : X) : Desk X :=
  (b.1,store b.2 (find h b i) x)
def init (v : Mem X) : Desk X := (zero,v)

theorem quick_tie : Quick F (fun a : ℕ × Desk X × ℕ × ℕ × X => a.1)
    (fun a => tie a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) := by
  unfold tie find
  quick

theorem quick_probe : Quick F (fun a : ℕ × Desk (ℕ × X) × ℕ => a.1)
    (fun a => item a.1 a.2.1 (item a.1 a.2.1 a.2.2).1) := by
  unfold item find
  quick

structure Index (S : Finset ℕ) (h : ℕ) (b : Desk X) (v : Mem X) (r : Mem ℕ) : Prop where
  bound : S.card < 2^h
  good : Good S b.1 r
  link : ∀ i ∈ S, b.2 (r i) = v i

variable {h : ℕ} {book : Desk X} {w : Mem X}

theorem Index.start (m : S.card < 2^h) (v : Mem X) :
    Index S h (init v) v id := ⟨m,initial _,fun _ _ => rfl⟩

theorem Index.root (e : Index S h book w r) (hi : i ∈ S) : find h book i = r i :=
  e.good.climb hi e.bound

theorem Index.value (e : Index S h book w r) (hi : i ∈ S) : item h book i = w i := by
  rw [item,e.root hi,e.link _ hi]

theorem Index.congr (e : Index S h book w r) (hi : i ∈ S) (hj : j ∈ S)
    (y : r i = r j) : w i = w j :=
  (e.link _ hi).symm.trans (y.symm ▸ e.link _ hj)

def update (r : Mem ℕ) (w : Mem X) (i j : ℕ) (x : X) (a : ℕ) :=
  if r a = r i ∨ r a = r j then x else w a

theorem Index.join (e : Index S h book w r) (hi : i ∈ S) (hj : j ∈ S) (x : X) :
    Index S h (tie h book i j x) (update r w i j x)
      (after book.1 r (r i) (r j)) := by
  simp only [tie,e.root hi,e.root hj]
  refine ⟨e.bound,e.good.merge (e.good.root _ hi) (e.good.root _ hj)
    (e.good.fixed _ hi) (e.good.fixed _ hj),?_⟩
  intro a ha
  unfold update after redirect
  simp only [store]
  have m := e.link _ ha
  split_ifs <;> grind


end Forest

end NR15.Run
