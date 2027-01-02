import NR15.Tariff.Weights

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Balance

open NR53 NR53.Front NR53.Phys NR53.Repair NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR15.Ridge NR15.Mouth NR15.Descent NR15.Handoff Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b d h k l H N R t u : ℕ}
  {p : Scale} {S E C U V : Set (Fin n)} {i j m : Fin n}
  {a a₀ a₁ a₂ : Deck F n} {f : Mem Bool} {z z' : Cabinet F}
  {g g' : Fin n → Fin n} {χ : Fin n → Bool} {L L₁ L₂ : List (Stroke F n)}
  {Y : Type} {q : Fin n → Y} {G D : Matrix (Fin n) (Fin n) F}
  {X₀ K : Type} [Fintype X₀] [Fintype K] {B : Family F (Fin n) X₀} {A : Hubs B K}
  {P : K → FamilyOut F (Fin n)} {w : Look A z P} {e : Stroke F n}
  {π σ : Fin n → ℤ}


theorem in_part : j ∈ part g i ↔ g j = g i := Iff.rfl

theorem part_sub (h : Inside S g) (m : i ∈ S) : part g i ⊆ S :=
  fun _ e => (h _ _ e).mpr m

theorem cap (p : Scale) (h : Inside S g) (m : i ∈ S) :
    size p g i ≤ mass p S := Mouth.monotone (part_sub h m)

theorem major (h : Inside S g) (y : i ∈ S) (t : j ∈ S)
    (r : mass p S < 2*size p g i) (u : mass p S < 2*size p g j) : g i = g j := by
  by_contra z
  have e : Disjoint (part g i).toFinset (part g j).toFinset := by
    apply Finset.disjoint_left.mpr
    intro k v w
    exact z ((in_part.mp (Set.mem_toFinset.mp v)).symm.trans (in_part.mp (Set.mem_toFinset.mp w)))
  have f : mass p (part g i ∪ part g j) = size p g i + size p g j := by
    rw [Mouth.mass,Set.toFinset_union,Finset.sum_union e]
    rfl
  have v : mass p (part g i ∪ part g j) ≤ mass p S :=
    Mouth.monotone (Set.union_subset (part_sub h y) (part_sub h t))
  omega

theorem choose (p : Scale) (h : Inside S g) (l : 0 < n) :
    ∃ j, {i ∈ S | g i ≠ g j} ⊆ thin p S g := by
  by_cases e : ∃ j ∈ S, mass p S < 2*size p g j
  · obtain ⟨j,t,u⟩ := e
    exact ⟨j,fun i y => ⟨y.1,le_of_not_gt fun r => y.2 (major h y.1 t r u)⟩⟩
  push Not at e
  exact ⟨⟨0,l⟩,fun _ y => ⟨y.1,e _ y.1⟩⟩

def restAt (s : Front.Data F) (f : Mem Bool) (i : ℕ) : Mem Bool :=
  fun j => decide (f j = true ∧ s.2.1 j ≠ s.2.1 i)

theorem rest_eq (s : Front.Data F) (f : Mem Bool) (i k : ℕ) :
    Islet.rest s f (s.2.1 i) k = (ids (restAt s f i) k).1 := by
  have v : (ids (restAt s f i) k).1 =
      #((range k).filter fun j => restAt s f i j) := (Compact.built _ _).size
  rw [v]
  simp only [Islet.rest,restAt,decide_eq_true_eq]

theorem scan (r : Scan.Sound (Repair.printed z)) (v : (Repair.printed z).1 = (n,p.2.1))
    (w₀ : ∀ i : Fin n, (Repair.printed z).2.1 i.val = (g i).val)
    (m : Marked S f) (e : Inside S g) (l : 0 < n) (d : p.2.1 ≤ 2*p.1.2)
    (b : n ≤ p.1.1) :
    Islet.price (Repair.printed z) f ≤ n+1 + loss p S g := by
  obtain ⟨i,y⟩ := choose p e l
  have t : i.val < (Repair.printed z).1.1 := by rw [v];exact i.isLt
  have u : Marked {j ∈ S | g j ≠ g i} (restAt (Repair.printed z) f i.val) := by
    intro j
    simp only [restAt,decide_eq_true_eq,w₀,ne_eq,Fin.val_inj,m j,Set.mem_ofPred_eq]
  have a := r.valid
  rw [v] at a
  have k := Handoff.charges (p:=p) (b:=p.2.1) u a b rfl d
  apply le_trans (Nat.add_le_add_left (Islet.least r f t) _)
  rw [Islet.loss,rest_eq,rest_eq,v]
  dsimp only
  rw [Nat.mul_comm,Nat.mul_comm _ n,Nat.add_comm _ (n*_)]
  exact Nat.add_le_add_left (k.trans (Mouth.monotone y)) _


end NR15.Balance
