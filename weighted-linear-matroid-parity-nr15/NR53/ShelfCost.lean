import NR53.ShelfBatch
import NR53.TapeTick
import NR53.QueueCost

/-! Each loop body only needs a cost guarantee at a visited name.
The raw code receives the name and the current arrays. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {X : Type} {T U : I → ℝ}

theorem fixed_saveSlot {a : X → Shelves} {i : X → ℕ} {d : X → Strand}
    (u : Fixed F a) (v : Fixed F i) (w : Fixed F d) :
    Fixed F (fun z => saveSlot (a z) (i z) (d z)) := by
  have k := w.snd.fst.quot (.num 2)
  have p := u.fst.get k
  exact (u.fst.put k (Tape.fixed_push p v)).pair
    ((u.snd.fst.put v (k.pair p.fst)).pair (u.snd.snd.put v w))

theorem paid_saveAll (a : I → X) (u : I → Shelves) (p : I → Ids) (j : I → ℕ)
    (f : I → ℕ → Strand) (h : Budget T) (g : Budget U)
    (lim : ∀ i, ((p i).1:ℝ)*U i ≤ T i)
    (compute : Paid F (fun z : Tape.Read p => (a z.1,Tape.cell p z))
      (fun z => f z.1 (Tape.cell p z)) (fun z => U z.1)) :
    Paid F (fun i => (a i,u i,p i,j i)) (fun i => saveAll (u i) (p i) (j i) (f i)) T := by
  apply Tape.paid_each (f := fun i b k => if drops (j i) k then b else saveSlot b k (f i k))
    h g Paid.input.snd.snd.fst Paid.input.snd.fst lim
  have z := Paid.input (F := F) (T := fun m : Tape.Read p × Shelves => U m.1.1)
    (a := fun m : Tape.Read p × Shelves => ((a m.1.1,u m.1.1,p m.1.1,j m.1.1),m.2,Tape.cell p m.1))
  have r := (z.fst.fst.pair z.snd.snd).seq (compute.pull Prod.fst)
  have v := Fixed.var (F := F) (X := ((ℕ × Shelves × ℕ) × Strand))
  have b := v.fst.snd.fst
  have k := v.fst.snd.snd
  exact ((z.fst.snd.snd.snd.pair z.snd).pair r).thenFixed
    ((fixed_drops v.fst.fst k).branch b (fixed_saveSlot b k v.snd)) (fun m => g m.1.1)

end NR53.Ordinary.HI
