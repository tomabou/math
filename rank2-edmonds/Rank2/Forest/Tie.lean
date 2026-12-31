import Rank2.Online.Address
import Rank2.Forest.Route
import Rank2.Forest.Permanent

/-! Retain both directions on every tree edge, including the edges of
temporarily excluded trees. This avoids splitting a tree while extracting
a sparse discrepancy. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Duo

variable {m : ℕ} {J T K : Type} [Field K] {B : Support m}
    {P : Palette m J T K} {D : Tree B} {i j : Fin m} {c d : J}
    {a : Fin m → Fin 2}

@[simp] theorem weight_nil {α : Type} : weight ([] : List (Test α)) = 0 := rfl

@[simp] theorem weight_cons {α : Type} (t : Test α) (l : List (Test α)) :
    weight (t::l) = t.weight + weight l := by simp [weight]

@[simp] theorem weight_append {α : Type} (l r : List (Test α)) :
    weight (l++r) = weight l + weight r := by simp [weight]

theorem weight_bind {α β : Type} {l : List β} {f : β → List (Test α)} {n : ℕ}
    (hf : ∀ i ∈ l, weight (f i) ≤ n) : weight (l.flatMap f) ≤ n*l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,weight_append,List.length_cons,Nat.mul_succ,add_comm _ n]
    exact Nat.add_le_add (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

theorem clear_bind {α β : Type} {l : List β} {f : β → List (Test α)} {x : α → K} :
    Clear x (l.flatMap f) ↔ ∀ i ∈ l, Clear x (f i) := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.flatMap_cons,ih]

def cable (D : Tree B) (c : J) (a : Fin m → Fin 2) (i : Fin m) :
    List (Test (Key m J T)) :=
  .single (entry (i,a i) c) :: if i = D.root then [] else
    [.single (edge c (D.parent i) i),.single (edge c i (D.parent i))]

def tie (D : Tree B) (c : J) (a : Fin m → Fin 2) : List (Test (Key m J T)) :=
  (Online.ordered (Finset.univ.filter fun i => B i)).flatMap (cable D c a)

theorem cable_weight : weight (cable (T := T) D c a i) ≤ 234 := by
  rw [cable,weight_cons,Test.weight_single,entry_weight]
  split
  · simp
  · simp only [weight_cons,weight_nil,Test.weight_single]
    have h₁ := edge_weight (T := T) (c := c) (i := D.parent i) (j := i)
    have h₂ := edge_weight (T := T) (c := c) (i := i) (j := D.parent i)
    omega

theorem tie_weight : weight (tie (T := T) D c a) ≤ 234 * count B := by
  unfold tie
  apply le_trans (weight_bind (n := 234) (fun _ _ => cable_weight))
  simp [count]

theorem cable_iff : Clear P.read (cable D c a i) ↔
    P.R (i,a i) c ≠ 0 ∧ (i ≠ D.root →
      orient P.C (probe P c) (D.parent i) i ≠ 0 ∧
      orient P.C (probe P c) i (D.parent i) ≠ 0) := by
  by_cases he : i = D.root <;> simp [cable,he]

theorem tie_iff : Clear P.read (tie D c a) ↔
    (∀ i, B i = true → P.R (i,a i) c ≠ 0) ∧ D.Oriented P.C (probe P c) := by
  simp only [tie,clear_bind,Online.mem_ordered,Finset.mem_filter,Finset.mem_univ,
    true_and,cable_iff,Tree.Oriented]
  exact ⟨fun h => ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi,h.2 i hi⟩⟩

theorem tie_safe (h : Clear P.read (tie D c a)) :
    Live B (probe P c) ∧ D.Oriented P.C (probe P c) := by
  obtain ⟨ha,ho⟩ := tie_iff.mp h
  exact ⟨fun i hi he => ha i hi (congrArg (fun v : Vec K => v (a i) ()) he),ho⟩

theorem tied (hl : Live B (probe P c)) (ho : D.Oriented P.C (probe P c)) :
    ∃ a, Clear P.read (tie D c a) := by
  classical
  choose! a ha using fun i hi => vec_pivot (hl i hi)
  exact ⟨a,tie_iff.mpr ⟨ha,ho⟩⟩

end Rank2.Forest.Circuit

