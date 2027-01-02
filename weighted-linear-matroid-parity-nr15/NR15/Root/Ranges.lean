import NR15.Root.Classes

/-! Binary interval table: the shape is fixed, while arbitrary leaf
deletions shrink all the represented slices. The class bank is one
forest per interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run NR15.Run.Forest Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A : Grid F} {U V W : Finset ℕ} {x y z : F} {i j k v B : ℕ}
  {d : Data} {r : Mem ℕ}

abbrev Slices := Mem (Finset ℕ)
abbrev Shape := ℕ × Mem ℕ
def nodes (B : ℕ) := Ico 1 (2*B)
def leaf (i : ℕ) := if i = 0 then (∅ : Finset ℕ) else {i-1}

structure Valid (s : Shape) (D : Slices) : Prop where
  pos : 0 < s.1
  last : ∀ v ∈ nodes s.1, s.1 ≤ v → D v = leaf (s.2 v)
  split : ∀ v ∈ nodes s.1, v < s.1 → D v = D (2*v) ∪ D (2*v+1)
  apart : ∀ v ∈ nodes s.1, v < s.1 → Disjoint (D (2*v)) (D (2*v+1))

abbrev Bank := Mem Data
abbrev Index := Mem (Mem ℕ)

structure Certified (A : Grid F) (U : Finset ℕ) (D : Slices) (B : ℕ)
    (d : Bank) (r : Index) : Prop where
  ok : ∀ v ∈ nodes B, Classes A U (D v) (d v) (r v)

def cells (U : Finset ℕ) (B : ℕ) (r : Index) :=
  ∑ v ∈ nodes B, count U (r v)

variable {D E : Slices} {d : Bank} {r : Index} {s : Shape}

theorem Valid.root (g : Valid s D) : 1 ∈ nodes s.1 := by
  rw [nodes,mem_Ico]
  have := g.pos
  omega

theorem children (m : v ∈ nodes B) (h : v < B) :
    2*v ∈ nodes B ∧ 2*v+1 ∈ nodes B := by
  simp only [nodes,mem_Ico] at *
  omega

theorem Certified.fresh (A : Grid F) (U : Finset ℕ) (D : Slices) (B : ℕ) :
    Certified A U D B (fun _ => zero) (fun _ => id) := ⟨fun _ _ => Classes.fresh ..⟩

theorem init_cells (U : Finset ℕ) (B : ℕ) :
    cells U B (fun _ => id) = (2*B-1)*U.card := by simp [cells,nodes]

theorem Certified.delete (h : Certified A U D B d r) (m : ∀ j ∈ nodes B, E j ⊆ D j) :
    Certified A U E B d r := ⟨fun _ e => (h.ok _ e).restrict (m _ e)⟩

theorem Certified.combine (h : Certified A U D B d r) (u : v ∈ nodes B)
    (m : i ∈ U) (n : j ∈ U) (e : Proportional A (D v) i j) :
    Certified A U D B
      (store d v (merge (d v) (r v i) (r v j)))
      (store r v (after (d v) (r v) (r v i) (r v j))) := by
  constructor
  intro k b
  by_cases t : k = v
  · subst k
    rw [store_same,store_same]
    exact (h.ok v u).merge m n e
  rw [store_other _ _ t,store_other _ _ t]
  exact h.ok _ b

theorem Certified.saves (h : Certified A U D B d r) (u : v ∈ nodes B)
    (m : i ∈ U) (n : j ∈ U) (e : r v i ≠ r v j) :
    cells U B (store r v (after (d v) (r v) (r v i) (r v j))) + 1 = cells U B r := by
  let q := store r v (after (d v) (r v) (r v i) (r v j))
  have p : (∑ z ∈ (nodes B).erase v, count U (q z)) =
      (∑ z ∈ (nodes B).erase v, count U (r z)) := by
    apply sum_congr rfl
    intro z t
    rw [show q z = r z from store_other _ _ (mem_erase.mp t).1]
  change cells U B q + 1 = cells U B r
  unfold cells
  rw [← sum_erase_add _ (fun k => count U (q k)) u,
      ← sum_erase_add _ (fun k => count U (r k)) u,p,Nat.add_assoc]
  simp only [q,store_same,merge_count (h.ok _ u).good m n e]

end NR15.Root.DNS.RangeCheck
