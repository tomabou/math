import GMP.Time.Search.Commands

/-!
# Verification of a roll from its list of new labels

Freshness, coverage and order are stated on the same list that
supplies the commands. Its length is exactly the growth of the label
set, even in a branch where one or more new labels receive no slot.
-/

namespace GMP.Search.Roll

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Routes

variable {n m i j : ℕ} {xs : List (Node n m)} {x : Node n m} {t w : State (Node n m) Bit}
  {d : Plan} {a : Array ℕ} {c : Config (Node n m)} {live : Node n m → Bool}

structure Roster (c : Config (Node n m)) (t w : State (Node n m) Bit)
    (xs : List (Node n m)) (live : Node n m → Bool) : Prop where
  once : xs.Nodup
  exactNew : ∀ x, x ∈ xs ↔ w.labeled x = true ∧ t.labeled x = false
  positions : w.vl = t.vl.push (xs.filter live) (c.height w)

theorem instruction_dest (t : State (Node n m) Bit) (d : Plan) (x : Node n m) :
    (instruction t d x).dest = num x := by
  unfold instruction Plan.command
  split
  · rfl
  split <;> rfl

theorem get_command (t : State (Node n m) Bit) (d : Plan) (hi : i < xs.length) :
    Paths.get (queue t d xs) i = instruction t d xs[i] := by
  simp [Paths.get,queue,hi]

theorem get_dest (t : State (Node n m) Bit) (d : Plan) (hi : i < xs.length) :
    (Paths.get (queue t d xs) i).dest = num xs[i] :=
  (congrArg Cmd.dest (get_command t d hi)).trans (instruction_dest ..)

namespace Roster

variable (h : Roster c t w xs live)
include h

theorem serial (d : Plan) : Serial t w d (queue t d xs) := by
  refine ⟨by simp [queue],?_,?_,?_⟩
  · intro i hi
    have lt : i < xs.length := hi
    have e := (h.exactNew _).mp (List.getElem_mem lt)
    exact ⟨xs[i],e.1,e.2,get_command t d lt⟩
  · intro i j lt hj
    have lj : j < xs.length := hj
    rw [get_dest t d (lt.trans lj),get_dest t d lj]
    exact fun eq => lt.ne (h.once.getElem_inj_iff.mp (Names.injective eq))
  · intro x lab old
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ((h.exactNew _).mpr ⟨lab,old⟩)
    exact ⟨i,hi,get_dest t d hi⟩

theorem length (b : Diagram t w d) : (labels w).card = (labels t).card + xs.length := by
  have sub : labels t ⊆ labels w := fun x hx => mem_labels.mpr (b.mono _ (mem_labels.mp hx))
  have eq : xs.toFinset = labels w \ labels t := by
    ext x
    simp [h.exactNew]
  have e := Finset.card_sdiff_add_card_eq_card sub
  rw [← eq,List.toFinset_card_of_nodup h.once] at e
  omega

theorem fresh (pre : c.ChartSource t) : ∀ x ∈ xs, ∀ p, x ∉ t.vl.bucket p := by
  intro x hx p slot
  have lab := (pre.1.1.places.slots _ _ slot).1
  exact Bool.noConfusion (((h.exactNew _).mp hx).2.symm.trans lab)

theorem bound (post : Config.Forest w) : ∀ x ∈ xs, c.height w x < Tree.capacity n m := by
  intro x hx
  have nd := (post.simple x ((h.exactNew _).mp hx).1).filter c.real
  have lim := nd.length_le_card
  rw [Names.width] at lim
  unfold Config.height Path.level Path.mass Tree.capacity
  omega

theorem slots {z : Timeline.Table} (pre : c.ChartSource t) (post : Config.Forest w)
    (ok : Timeline.Stores z t.vl) :
    let r := Roll.encode (c.height w) live xs
    let out := register (r,z)
    out.1.1 = r ∧ Timeline.Stores out.1.2 w.vl ∧
    out.2 + Timeline.amount out.1.2 ≤ 4 + 81*xs.length + Timeline.amount z := by
  rw [h.positions]
  exact register_spec ok (h.bound post) (h.fresh pre) h.once rfl

end Roster
end GMP.Search.Roll
