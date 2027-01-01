import FastLDMI.Tier.Stream.Cells

/-! # Emitting a contact row, skipping an entire child at a time -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}

open MM MM.Schur Polar.Frontier
variable {m n k H : ℕ} {e : V ≃ Fin m} {u w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}

open Material

omit [Fintype V]

def writeCell (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) (i j : V) :
    Pulse (Instruction K (m+n)) := do
  let q ← ref e.toFun
  let a ← read q i
  let b ← read q j
  let k ← lt a.val b.val
  let w ← ref s.item
  let c ← ref w.scope
  let p ← bit c i
  let v ← bit c j
  let u ← Batch.both p v
  let r ← test u (fun _ => do
    let y ← ref w.low
    let B ← ref y.B
    Pulse.cell B i j) (fun _ => ref 0)
  let y ← test k (fun _ => fneg r) (fun _ => ref 0)
  let d ← ref (Fin.castAdd n a)
  let z ← ref (Fin.castAdd n b)
  let g ← ref (Ink.mk d z y)
  ref (Instruction.add g)

theorem writeCell_val (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) (i j : V) :
    (writeCell n e s i j).val = Instruction.add (patch n e s i j) := by
  have b (p t : Bool) : (Batch.both p t).val ↔ p ∧ t := by
    cases p <;> cases t <;> simp [Batch.both,test]
  simp only [writeCell,bind_val,ref_val,Pulse.read,lt,bit,test_val,b,
    decide_eq_true_eq,cell_val,fneg,patch,Pending.cell,contact,of_apply,
    Equiv.symm_apply_apply,show e.toFun = ⇑e from rfl]
  rfl

theorem writeCell_time (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) (i j : V) :
    (writeCell n e s i j).time ≤ 64 := by
  have b (p t : Bool) : (Batch.both p t).time = 3 := by cases p <;> rfl
  simp only [writeCell,bind_time,ref_time,b,Pulse.read,lt,bit,test_time,cell_time,fneg]
  split <;> split <;> decide

def writeList (e : V ≃ Fin m) (s : Entry V K) (i : V) (l : List V)
    (tail : Program K (m+n)) : Pulse (Program K (m+n)) :=
  roll l (writeCell n e s i) tail Pulse.cons

theorem writeList_val (e : V ≃ Fin m) (s : Entry V K) (i : V) (l : List V)
    (tail : Program K (m+n)) : (writeList e s i l tail).val =
      (l.map (patch n e s i)).map Instruction.add ++ tail := by
  rw [writeList,roll_val]
  simp only [writeCell_val,Pulse.cons]
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons,ih,List.map_cons,List.map_cons,List.cons_append]

theorem writeList_time (e : V ≃ Fin m) (s : Entry V K) (i : V) (l : List V)
    (tail : Program K (m+n)) : (writeList e s i l tail).time ≤ 3+l.length*75 :=
  roll_le _ _ _ (writeCell_time n e s i) (m:=5) (fun _ _ => le_rfl)

def writeChild (r : Axis V) (e : V ≃ Fin m) (s : Entry V K)
    (f : V → List V) (i g h : V) (tail : Program K (m+n)) : Pulse (Program K (m+n)) := do
  let k ← equal r g h
  test k (fun _ => ref tail) (fun _ => do
    let j ← read f h
    writeList e s i j tail)

theorem writeChild_val (r : Axis V) (e : V ≃ Fin m) (s : Entry V K) (i h : V)
    (tail : Program K (m+n)) :
    (writeChild r e s (axes r s) i (s.item.low.m i) h tail).val =
      ((sectionFor r s i h).map (patch n e s i)).map Instruction.add ++ tail := by
  simp only [writeChild,bind_val,equal,test_val,ref_val,Pulse.read,
    decide_eq_true_eq,writeList_val,sectionFor]
  split <;> simp

theorem writeChild_time (r : Axis V) (e : V ≃ Fin m) (s : Entry V K) (i h : V)
    (tail : Program K (m+n)) :
    (writeChild r e s (axes r s) i (s.item.low.m i) h tail).time ≤
      16+75*(sectionFor r s i h).length := by
  have p := writeList_time e s i (axes r s h) tail
  simp only [writeChild,bind_time,equal,test_time,Pulse.read,ref_time,sectionFor,
    decide_eq_true_eq]
  split <;> omega

def writeRow (r : Axis V) (e : V ≃ Fin m) (s : Entry V K)
    (f : V → List V) (d : List V) (i : V) (tail : Program K (m+n)) :
    Pulse (Program K (m+n)) := do
  let w ← ref s.item
  let c ← ref w.scope
  let p ← bit c i
  test p (fun _ => do
    let y ← ref w.low
    let t ← ref y.m
    let g ← read t i
    build d (writeChild r e s f i g) tail) (fun _ => ref tail)

theorem map_flat {I R W : Type} (l : List I) (f : I → List R) (g : R → W) :
    l.flatMap (fun i => (f i).map g) = (l.flatMap f).map g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons,ih,List.map_append]

theorem writeRow_val (r : Axis V) (e : V ≃ Fin m) (s : Entry V K) (i : V)
    (tail : Program K (m+n)) :
    (writeRow r e s (axes r s) (kids r s) i tail).val =
      ((row r s i).map (patch n e s i)).map Instruction.add ++ tail := by
  simp only [writeRow,bind_val,ref_val,bit,test_val,Pulse.read,row,decide_eq_true_eq]
  split
  · rw [build_val _ _ _ (fun j =>
      ((sectionFor r s i j).map (patch n e s i)).map Instruction.add)
      (fun j _ l => writeChild_val r e s i j l),map_flat,map_flat]
  simp

theorem writeRow_time (r : Axis V) (e : V ≃ Fin m) (s : Entry V K) (i : V)
    (tail : Program K (m+n)) :
    (writeRow r e s (axes r s) (kids r s) i tail).time ≤ 48+100*(row r s i).length := by
  simp only [writeRow,bind_time,ref_time,ref_val,bit,test_time,Pulse.read,row,
    decide_eq_true_eq]
  split
  · have p := build_time (kids r s)
      (writeChild r e s (axes r s) i (s.item.low.m i)) tail
      (fun h => (sectionFor r s i h).length) (b:=16) (α:=75)
      (fun j _ l => writeChild_time r e s i j l)
    rw [← length_flat] at p
    have := skip r s i
    omega
  omega

end
end FastLDMI.Tier.Stream
