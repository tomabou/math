import GMP.Time.Search.Stitch
import GMP.Time.Search.JoinMap

/-!
# Scanning a label roll for unions

One tested pair suffices for every label, including the new tip.
The cost of the complete scan is linear in the length of the roll
after adding the change in the member-volume potential.
-/

namespace GMP.Search.Union

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

def pair (z : Roll.Item × ℕ × Data) : Run (ℕ × Data) :=
  Cost.frame stitch (z.2.1,(z.2.1,z.1.1),z.2.2)

theorem pair_checked : Checked Bit pair := by certify_cost [stitch_checked]

def combine := Each.run pair Roll.blank

theorem combine_checked : Checked Bit combine :=
  Each.checked (.pair .index (.pair .index .bit)) pair_checked _

variable {n m : ℕ} {x y z b : Node n m} {t w : State (Node n m) Bit}
  {xs : List (Node n m)} {lev : Node n m → ℕ} {live : Node n m → Bool}
  {d : Data}

def Denotes (d : Data) (t : State (Node n m) Bit) :=
  ∀ z, d.root (num z) = num (t.block z)

open scoped Classical in
noncomputable def merged (t : State (Node n m) Bit) (b : Node n m) (xs : List (Node n m))
    (z : Node n m) : Node n m :=
  if t.block z = b ∨ t.block z ∈ xs then b else t.block z

theorem merge_append (t : State (Node n m) Bit) (b z y : Node n m) (xs : List (Node n m))
    (fixed : t.block b = b) (one : t.block y = y) (fresh : y ∉ xs) (diff : y ≠ b) :
    (if num (merged t b xs z) = num (merged t b xs y)
      then num (merged t b xs b) else num (merged t b xs z)) =
      num (merged t b (xs++[y]) z) := by
  have ey : merged t b xs y = y := by simp [merged,one,diff,fresh]
  have eb : merged t b xs b = b := by simp [merged,fixed]
  rw [ey,eb]
  have test : t.block z = b ∨ t.block z ∈ xs++[y] ↔
      (t.block z = b ∨ t.block z ∈ xs) ∨ t.block z = y := by
    simp only [List.mem_append,List.mem_singleton,or_assoc]
  by_cases e : t.block z = b ∨ t.block z ∈ xs
  · have i : merged t b xs z = b := ite_eq_left e
    have j : merged t b (xs++[y]) z = b := ite_eq_left (test.mpr (.inl e))
    rw [i,j]; simp
  have i : merged t b xs z = t.block z := ite_eq_right e
  rw [i]
  by_cases a : t.block z = y
  · have j : merged t b (xs++[y]) z = b := ite_eq_left (test.mpr (.inr a))
    rw [j,a,ite_eq_left rfl]
  have j : merged t b (xs++[y]) z = t.block z := ite_eq_right (test.not.mpr (by tauto))
  rw [j,ite_eq_right (Names.injective.ne a)]

theorem all (v : Valid d (Tree.capacity n m)) (h : Denotes d t)
    (fixed : ∀ z ∈ b::xs, t.block z = z) (nd : (b::xs).Nodup) :
    let r := Each.applyAll pair (xs.map (Roll.mark lev live)) (num b,d)
    r.1.1 = num b ∧ Valid r.1.2 (Tree.capacity n m) ∧
      (∀ z, r.1.2.root (num z) = num (merged t b xs z)) ∧
      r.2 + potential r.1.2 (Tree.capacity n m) ≤ 51*xs.length + potential d (Tree.capacity n m) := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨rfl,v,?_,by simp [Each.applyAll,ret]⟩
    intro z
    change d.root (num z) = _
    rw [h]
    by_cases e : t.block z = b <;> simp [merged,e]
  | append_singleton xs y ih =>
    have once : ((b::xs) ++ [y]).Nodup := nd
    obtain ⟨n0,_,absent⟩ := List.nodup_append.mp once
    obtain ⟨e,a,prior,cost⟩ := ih (fun z hz => fixed z (List.mem_append_left _ hz :
      z ∈ (b::xs) ++ [y])) n0
    have one : t.block y = y := fixed y (by simp)
    have head : t.block b = b := fixed b List.mem_cons_self
    have diff : y ≠ b := (absent b List.mem_cons_self y List.mem_cons_self).symm
    have fresh : y ∉ xs := fun m =>
      absent y (List.mem_cons_of_mem _ m) y List.mem_cons_self rfl
    have j := stitch_spec a (bound b) (bound y)
    simp only [List.map_append,List.map_cons,List.map_nil,Each.apply_append,
      Each.applyAll,Cost.bind,ret,pair,Roll.mark,Cost.frame,List.length_append,List.length_singleton]
    rw [e]
    refine ⟨rfl,j.valid,?_,?_⟩
    · intro z
      rw [j.root _ (bound z),prior,prior,prior,merge_append _ _ _ _ _ head one fresh diff]
    have := j.cost
    omega

theorem combine_spec (v : Valid d (Tree.capacity n m)) (h : Denotes d t)
    (fixed : ∀ z ∈ b::xs, t.block z = z) (nd : (b::xs).Nodup) :
    let r := Roll.encode lev live xs
    let u := combine (r,num b,d)
    u.1.1 = r ∧ u.1.2.1 = num b ∧ Valid u.1.2.2 (Tree.capacity n m) ∧
      (∀ z, u.1.2.2.root (num z) = num (merged t b xs z)) ∧
      u.2 + potential u.1.2.2 (Tree.capacity n m) ≤ 4 + 54*xs.length + potential d (Tree.capacity n m) := by
  obtain ⟨e,a,prior,cost⟩ := all (lev := lev) (live := live) v h fixed nd
  simp only [combine,Roll.encode,Each.run_eq,List.size_toArray,List.length_map]
  exact ⟨trivial,e,a,prior,by omega⟩

end GMP.Search.Union
