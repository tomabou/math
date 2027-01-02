import NR53.SparseEntries

/-! A forward row list, the active transpose, an occupied flag, and the scalar table are constructed in one pass. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
open UMP.Shell.TreeTransfer.Twins
variable {P Q C : Type}
open Beta TreeBasis

section

abbrev Triple (F : Type) := Arc × Bool × F
abbrev GridLists (F : Type) := (Grid F × Mem (Data ℕ)) × Mem (Data ℕ) × Mem Bool

def seed (F : Type) [Field F] : GridLists F :=
  ((fun _ _ => 0,fun _ => nil 0),(fun _ => nil 0),fun _ => false)

def write (v : Triple F) (x : GridLists F) : GridLists F :=
  let i := v.1.1
  let j := v.1.2
  ((store2 x.1.1 i j v.2.2,if v.2.1 then store x.1.2 j (push i (x.1.2 j)) else x.1.2),
    store x.2.1 i (push j (x.2.1 i)),if v.2.1 then store x.2.2 j true else x.2.2)

theorem fixed_seed : Fixed F (fun _ : X => seed F) :=
  ((Fixed.lit 0).empty.empty.pair (fixed_nil (.num 0)).empty).pair
    ((fixed_nil (.num 0)).empty.pair (Fixed.bit false).empty)

theorem fixed_write : Fixed F (fun v : Triple F × GridLists F => write v.1 v.2) := by
  let z := Fixed.var (F := F) (X := Triple F × GridLists F)
  let i := z.fst.fst.fst
  let j := z.fst.fst.snd
  let m := z.snd.fst.snd
  let r := z.snd.snd.fst
  let v := z.fst.snd.fst
  let b := z.snd.snd.snd
  exact ((fixed_store2 z.snd.fst.fst i j z.fst.snd.snd).pair
    (v.branch (m.put j (fixed_push i (m.get j))) m)).pair
      ((r.put i (fixed_push j (r.get i))).pair (v.branch (b.put j (.bit true)) b))

def trivial (F : Type) [Field F] : Triple F := ((0,0),false,0)
theorem fixed_trivial : Fixed F (fun _ : X => trivial F) :=
  ((Fixed.num 0).pair (.num 0)).pair ((Fixed.bit false).pair (.lit 0))

namespace Entries
variable (s : Entries F)
def rc (x : ActiveRows s.b id) := s.q x.val
def item (y : s.Q × s.C) : Triple F := ((s.q y.1,s.c y.2),s.active y.1,s.M y.1 y.2)
def input := Reel.image (trivial F) s.item s.l
def record (l : List (s.Q × s.C)) := l.foldr (fun p x => write (s.item p) x) (seed F)
def output := s.record s.l
def cost : ℝ := (s.l.length:ℝ) + 1

theorem paid : Paid F input output (cost (F := F)) := by
  apply Reel.linear (l := l) (r := record) (f := item) (d := fun _ => trivial F)
    (fun _ => by simp [cost]) (fun _ => by simp [cost]) Paid.input
    (fixed_seed.paid _ (fun _ => by simp [cost]))
  exact ((Fixed.var.snd.seq fixed_write).paid _ (fun _ => le_rfl))

omit [DecidableEq F] in
theorem costs {rows : List s.Q} {cols : List s.C} (a : rows.Nodup) (b : cols.Nodup) :
    nnz rows s.row ≤ s.l.length ∧ nnz cols s.D ≤ s.l.length := by
  refine ⟨total a _ _ _,le_trans ?_ (total b Prod.snd Prod.fst s.l)⟩
  unfold nnz
  induction cols with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (List.length_filterMap_le _ _) (ih (List.nodup_cons.mp b).2)
end Entries

end

/-! All entries of the numerical layout, including zero entries absent from the stream, have the specified values. -/
namespace Entries
variable (s : Entries F)

omit [DecidableEq F]

theorem cons (u : s.Q) (v : s.C) (l : List (s.Q × s.C)) :
    s.record ((u,v)::l) = write (s.item (u,v)) (s.record l) := rfl

theorem readGrid (i : s.Q) (j : s.C) :
    s.output.1.1 (s.q i) (s.c j) = s.M i j := by
  have a (l : List (s.Q × s.C)) :
      (s.record l).1.1 (s.q i) (s.c j) = if (i,j) ∈ l then s.M i j else 0 := by
    induction l with
    | nil => simp [record,seed]
    | cons e l ih =>
      rcases e with ⟨u,v⟩
      simp only [cons,write,item]
      by_cases h : i = u
      · subst u
        by_cases b : j = v
        · subst v;simp [store2]
        · simp only [store2,store_same,store_other _ _ (s.ic.ne b)]
          simpa [b] using ih
      · rw [store2,store_other _ _ (s.iq.ne h)]
        simpa [h] using ih
  rw [output,a]
  split
  · rfl
  · rename_i h
    exact (not_not.mp (mt (s.iff i j).mpr h)).symm

theorem readRow (i : s.Q) :
    s.output.2.1 (s.q i) = Reel.image 0 s.c (s.row i) := by
  unfold output row
  induction s.l with
  | nil => simp [record,seed,neighbors]
  | cons e l ih =>
    rcases e with ⟨u,v⟩
    simp only [cons,write,item]
    by_cases h : i = u
    · subst u
      simp only [store_same,ih]
      simp [neighbors,image_cons]
    · rw [store_other _ _ (s.iq.ne h),ih]
      simp [neighbors,Ne.symm h]

def slice (l : List (s.Q × s.C)) (j : s.C) :=
  (neighbors Prod.snd Prod.fst l j).filterMap s.retain

theorem readCol (j : s.C) :
    s.output.1.2 (s.c j) = Reel.image 0 s.rc (s.D j) ∧
      (s.output.2.2 (s.c j) = true ↔ s.D j ≠ []) := by
  change _ = Reel.image 0 s.rc (s.slice s.l j) ∧ (_ ↔ s.slice s.l j ≠ [])
  unfold output
  induction s.l with
  | nil => simp [record,seed,slice,neighbors]
  | cons e l ih =>
    rcases e with ⟨u,v⟩
    have h : s.record ((u,v)::l) = write (s.item (u,v)) (s.record l) := rfl
    simp only [h,write,item]
    by_cases m : j = v
    · subst v
      by_cases b : s.active u = true
      · have t : s.slice ((u,j)::l) j = ⟨u,(s.live u).mp b⟩ :: s.slice l j := by
          simp [slice,neighbors,retain,b]
        simp [b,t,ih.1,image_cons,rc]
      · have t : s.slice ((u,j)::l) j = s.slice l j := by simp [slice,neighbors,retain,b]
        simp [b,t,ih]
    · have t : s.slice ((u,v)::l) j = s.slice l j := by simp [slice,neighbors,Ne.symm m]
      by_cases b : s.active u = true <;> simp [b,store_other _ _ (s.ic.ne m),t,ih]

end Entries

end NR53.Transfer
