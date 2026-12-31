import NR53.ReelFlat
import NR53.ReelBuckets
import NR53.PaidSplit
import NR53.ScanIds
import NR53.ReelRemap
import NR53.ReelDistinct

/-! Emit only pairs with different owners. Scanning the names of the right buckets costs at most one unsuccessful lookup per row. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Apart
open Reel Finset
variable {F : Type} [Field F] [DecidableEq F] {x y i j k : ℕ}
  {g : Mem ℕ} {l r : List ℕ} {I : Type*} {T : I → ℝ}

abbrev Arc := ℕ × ℕ

def groups (g : Mem ℕ) (r : List ℕ) := (r.map g).dedup
def piece (g : Mem ℕ) (r : List ℕ) (x j : ℕ) : List Arc :=
  if g x = j then [] else (r.filter (fun y => decide (g y = j))).map (Prod.mk x)
def row (g : Mem ℕ) (r : List ℕ) (x : ℕ) := (groups g r).flatMap (piece g r x)
def pairs (g : Mem ℕ) (l r : List ℕ) := l.flatMap (row g r)

theorem piece_mem {z : Arc} :
    z ∈ piece g r x j ↔ z.1 = x ∧ z.2 ∈ r ∧ g z.2 = j ∧ g x ≠ j := by
  rcases z with ⟨a,b⟩
  by_cases e : g x = j <;> simp [piece,e,eq_comm,and_comm,and_left_comm,and_assoc]

theorem row_mem {z : Arc} :
    z ∈ row g r x ↔ z.1 = x ∧ z.2 ∈ r ∧ g z.1 ≠ g z.2 := by
  rw [row,List.mem_flatMap]
  constructor
  · rintro ⟨j,_,h⟩
    obtain ⟨e,m,f,b⟩ := piece_mem.mp h
    exact ⟨e,m,by rwa [e,f]⟩
  · rintro ⟨e,m,b⟩
    exact ⟨_,List.mem_dedup.mpr (List.mem_map_of_mem m),piece_mem.mpr ⟨e,m,rfl,e ▸ b⟩⟩

theorem mem {z : Arc} :
    z ∈ pairs g l r ↔ z.1 ∈ l ∧ z.2 ∈ r ∧ g z.1 ≠ g z.2 := by
  simp [pairs,List.mem_flatMap,row_mem]

theorem nd (p : l.Nodup) (q : r.Nodup) (g : Mem ℕ) :
    (pairs g l r).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_,p.pairwise_of_forall_ne ?_⟩
  · intro x _
    refine List.nodup_flatMap.mpr ⟨?_,(List.nodup_dedup _).pairwise_of_forall_ne ?_⟩
    · intro i _
      rw [piece]
      split
      · simp
      · exact (q.filter _).map (fun _ _ h => (Prod.mk.inj h).2)
    · intro i _ j _ ne z a b
      exact ne ((piece_mem.mp a).2.2.1.symm.trans (piece_mem.mp b).2.2.1)
  · intro i _ j _ ne z a b
    exact ne ((row_mem.mp a).1.symm.trans (row_mem.mp b).1)

theorem charge (g : Mem ℕ) (r : List ℕ) (x : ℕ) :
    (groups g r).length ≤ (row g r x).length+1 := by
  have e : groups g r ⊆ g x :: (row g r x).map (fun z => g z.2) := by
    intro j m
    by_cases p : g x = j
    · simp [p]
    · obtain ⟨y,v,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp m)
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨(x,y),row_mem.mpr ⟨rfl,v,p⟩,rfl⟩)
  simpa [groups] using List.Nodup.length_le_of_subset (List.nodup_dedup _) e

/-! A nonmatching bucket contributes one output pair per identifier and a matching bucket takes one test. -/
section

def ids (l : List ℕ) := Reel.image 0 id l
def edges (l : List Arc) := Reel.image (0,0) id l
def boxes (g : Mem ℕ) (r : List ℕ) := Reel.group 0 id g r
abbrev Table := (Mem ℕ × Mem Ids × Ids)
def table (g : Mem ℕ) (r : List ℕ) : Table := (g,boxes g r,ids (groups g r))
def fee {V : Type} (l : List V) := (l.length:ℝ)+1
theorem positive {V : Type} (l : List V) : 1 ≤ fee l := by simp [fee]

variable (G : I → Mem ℕ) (R : I → List ℕ) (X K : I → ℕ)
abbrev input := fun i => ((table (G i) (R i),X i),K i)

theorem paid_piece :
    Paid F (input G R X K) (fun i => edges (piece (G i) (R i) (X i) (K i)))
      (fun i => fee (piece (G i) (R i) (X i) (K i))) := by
  let u := fun i => piece (G i) (R i) (X i) (K i)
  let p := fun i => G i (X i) = K i
  let z := Fixed.var (F := F) (X := (Table × ℕ) × ℕ)
  let T := fun i => fee (u i)
  have h : Budget T := fun _ => positive _
  apply Paid.test (p := p) h
    (((z.fst.fst.fst.get z.fst.snd).eq z.snd).paid _ h)
  · have b := (fixed_nil ((Fixed.num 0).pair (.num 0))).paid
      (fun j : {i // p i} => input G R X K j.val) (F := F) (T := fun i => T i.val)
      (fun i => h _)
    exact b.congr (fun i => by simp [piece,edges,show G i.val (X i.val) = K i.val from i.property])
  · let D := {i // ¬p i}
    let l := fun j : D => (R j.val).filter (fun y => decide (G j.val y = K j.val))
    let a := fun j : D => input G R X K j.val
    have b : Budget (fun j : D => T j.val) := fun _ => h _
    have eq (j : D) : u j.val = (l j).map (Prod.mk (X j.val)) :=
      ite_eq_right j.property
    have le (j : D) : ((l j).length:ℝ) ≤ T j.val := by
      rw [show T j.val = fee (u j.val) from rfl,eq,fee,List.length_map];simp
    have s : Paid F a (fun j => ids (l j)) (fun j => T j.val) :=
      (z.fst.fst.snd.fst.get z.snd).paid a b
    let q := Fixed.var (F := F) (X := ((Table × ℕ) × ℕ) × ℕ)
    exact (Reel.map (l := l) (f := fun _ => id) (e' := fun _ => id) (d := fun _ => 0)
      (m := fun j => Prod.mk (X j.val)) b le s ((Fixed.num 0).pair (.num 0))
      (q.fst.fst.snd.pair q.snd) (fun _ _ _ => rfl)).congr
      (fun j => congrArg edges (eq j).symm)

theorem paid_row :
    Paid F (fun i => (table (G i) (R i),X i))
      (fun i => edges (row (G i) (R i) (X i))) (fun i => fee (row (G i) (R i) (X i))) := by
  let l := fun i => groups (G i) (R i)
  refine Reel.flat (D := fun _ => ℕ) (C := fun _ => Arc) (l := l) (f := fun _ => id)
    (e' := fun _ => id) (d := fun _ => 0)
    (m := fun i => piece (G i) (R i) (X i)) (fun _ => positive _) 2 ?_
    Paid.input.fst.snd.snd ((Fixed.num 0).pair (.num 0))
    (paid_piece (fun j : Member l => G j.1) (fun j => R j.1)
      (fun j => X j.1) (fun j => j.2.val))
  intro i
  change (_:ℝ) + ((row (G i) (R i) (X i)).length:ℝ) ≤ _
  unfold fee l
  have h := (Nat.cast_le (α := ℝ)).mpr (charge (G i) (R i) (X i))
  push_cast at *
  linarith

end

/-! Enumerate the rectangle after excluding same-owner pairs in time linear in the input and the remaining cells. -/
section
variable (G : I → Mem ℕ) (L R : I → List ℕ)

theorem paid_table (h : Budget T) (u : ∀ i, ((R i).length:ℝ) ≤ T i) :
    Paid F (fun i => (G i,ids (R i))) (fun i => table (G i) (R i)) T := by
  let z := Fixed.var (F := F) (X := (Mem ℕ × Ids) × ℕ)
  let a := fun i => (G i,ids (R i))
  have q : Paid F a (fun i => boxes (G i) (R i)) T :=
    Reel.buckets (l := R) (d := fun _ => 0) (f := fun _ => id)
      h u Paid.input.snd ((Fixed.num 0).paid _ h) (z.fst.fst.get z.snd)
      (fun _ _ _ => rfl)
  have s : Paid F a (fun i => ids ((R i).map (G i))) T :=
    Reel.map (l := R) (d := fun _ => 0) (f := fun _ => id) (e' := fun _ => id)
      (m := G) h u Paid.input.snd (.num 0) (z.fst.fst.get z.snd) (fun _ _ _ => rfl)
  exact Paid.input.fst.pair (q.pair (paid_dedup (l := fun i => (R i).map (G i))
    h (by simpa using u) s (.num 0) (Fixed.var.pair (.num 0)) (fun _ _ e => (Prod.mk.inj e).1)))

theorem paid (h : Budget T) (u : ∀ i, ((R i).length:ℝ) ≤ T i)
    (v : ∀ i, ((L i).length:ℝ) ≤ T i)
    (w : ∀ i, ((pairs (G i) (L i) (R i)).length:ℝ) ≤ T i) :
    Paid F (fun i => ((G i,ids (R i)),ids (L i)))
      (fun i => edges (pairs (G i) (L i) (R i))) T := by
  apply ((Paid.input.fst.seq (paid_table G R h u)).pair Paid.input.snd).seq
  refine Reel.flat (D := fun _ => ℕ) (C := fun _ => Arc) (l := L)
    (d := fun _ => 0) (f := fun _ => id) (e' := fun _ => id)
    (m := fun i => row (G i) (R i)) h 2 ?_ Paid.input.snd
    ((Fixed.num 0).pair (.num 0)) ?_
  · intro i
    rw [Nat.cast_ofNat,two_mul]
    exact add_le_add (v i) (w i)
  let z := Fixed.var (F := F) (X := (Table × Ids) × ℕ)
  exact ((z.fst.fst.pair z.snd).paid _ (fun _ => positive _)).seq
    (paid_row (fun j : Member L => G j.1) (fun j => R j.1) (fun j => j.2.val))

end

end NR53.Apart
