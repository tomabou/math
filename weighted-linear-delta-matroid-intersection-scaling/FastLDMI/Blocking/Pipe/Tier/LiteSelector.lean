import FastLDMI.Blocking.Pipe.Tier.LiteBuckets

/-! The first d+1 bucket entries suffice after d point writes, even if the same cell has been changed repeatedly. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable {l : List X}

theorem obtain_first (h : l.Pairwise (· > ·)) (p : a ∈ l) (g : a ∉ Z)
    (e : Z.card < m) : ∃ b ∈ l.take m, b ∉ Z ∧ a ≤ b := by
  have z := List.take_append_drop m l
  by_cases s : a ∈ l.take m
  · exact ⟨a,s,g,le_rfl⟩
  have y : a ∈ l.drop m := (List.mem_append.mp (z.symm ▸ p)).resolve_left s
  have h' : (l.take m ++ l.drop m).Pairwise (· > ·) := by rw [z];exact h
  by_contra! q
  have f : (l.take m).toFinset ⊆ Z := by
    intro i v
    have v' := List.mem_toFinset.mp v
    have k := (List.pairwise_append.mp h').2.2 i v' a y
    exact by_contra fun n => (q i v' n).asymm k
  have u := card_le_card f
  have nd : (l.take m).Nodup :=
    (List.pairwise_append.mp h').1.imp (fun w => ne_of_gt w)
  rw [List.toFinset_card_of_nodup nd,List.length_take] at u
  have b : m ≤ l.length := by
    by_contra! w
    rw [List.drop_eq_nil_of_le w.le] at y
    cases y
  omega

def lists (f : X → List X) (m : ℕ) (ls : List X) : List X :=
  ls.flatMap (fun i => (f i).take m)

theorem lists_size (f : X → List X) (m : ℕ) (ls : List X) :
    (lists f m ls).length ≤ ls.length*m := by
  induction ls with
  | nil => simp [lists]
  | cons a ls ih =>
    simp only [lists,List.flatMap_cons,List.length_append,List.length_take,List.length_cons,
      Nat.add_mul,one_mul] at ih ⊢
    omega

theorem lists_mem {f : X → List X} {ls : List X} (y : a ∈ ls)
    (z : b ∈ (f a).take m) : b ∈ lists f m ls :=
  List.mem_flatMap.mpr ⟨_,y,z⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

