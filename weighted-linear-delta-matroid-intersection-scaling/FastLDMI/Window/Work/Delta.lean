import FastLDMI.Window.Work.Power

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

namespace Power
variable {a b : ℕ}

theorem less (v : s.Valid M) (x : s.starts i) :
    (s.wake D i).groups.card ≤ s.groups.card := by
  have u : (s.wake D i).groups ⊆ s.groups.image (s.wake D i).tag := by
    intro k g
    obtain ⟨j,_,rfl⟩ := mem_image.mp g
    exact mem_image.mpr ⟨s.tag j,mem_image_of_mem _ (mem_univ j),
      (v.wake_tag x).mpr (v.shape.fix _)⟩
  exact (card_le_card u).trans card_image_le

theorem star (v : s.Valid M) (x : s.starts i)
    (r : ∀ j ∈ l, D.hub j = D.hub i) (h : l.Nodup) :
    stock (s.wake D i) a b + 1 + l.length ≤ stock s a b := by
  have t : (s.wake D i).asleep.card+l.length ≤ s.asleep.card := by
    have k : Disjoint (s.wake D i).asleep l.toFinset := by
      rw [disjoint_left]
      intro j y z
      have u := (mem_filter.mp y).2
      rw [(v.new_state (r j (List.mem_toFinset.mp z))).2,State.kindOf] at u
      split at u <;> contradiction
    rw [← List.toFinset_card_of_nodup h,← card_union_of_disjoint k]
    apply card_le_card
    intro j b
    rcases mem_union.mp b with e|e
    · exact mem_filter.mpr ⟨mem_univ _,v.wake_live x (mem_filter.mp e).2⟩
    exact mem_filter.mpr ⟨mem_univ _,v.star_off x (r j (List.mem_toFinset.mp e))⟩
  have y := Nat.mul_le_mul_left b (less v x)
  have c := v.wake_fuel x
  have p : (s.wake D i).todo = s.todo := rfl
  unfold stock; rw [p]
  omega

omit [Field K] in
theorem join (x : Desk.Collapse s t i j) :
    t.groups.card + 1 ≤ s.groups.card ∧ stock t a b + 1 + b ≤ stock s a b := by
  obtain ⟨rfl,_,_,d⟩ := x
  have y := Desk.lower d
  refine ⟨y,?_⟩
  have w : (s.merge i j).asleep.card ≤ s.asleep.card := by
    apply card_le_card
    exact fun _ e => mem_filter.mpr ⟨mem_univ _,State.merge_off (mem_filter.mp e).2⟩
  have z := Nat.mul_le_mul_left b (Nat.succ_le_of_lt y)
  rw [Nat.mul_succ] at z
  have f := State.merge_fuel d
  have p : (s.merge i j).todo = s.todo := rfl
  unfold stock; rw [p]
  omega

end Power

def Evolve [DecidableEq K] (D : Data V K) :=
  Relation.ReflTransGen fun (s t : State V K) => s.Next D (some t)

namespace Evolve
variable [DecidableEq K]

theorem step (x : s.Next D (some t)) : Evolve D s t := Relation.ReflTransGen.single x
theorem stay (D : Data V K) (s : State V K) : Evolve D s s := Relation.ReflTransGen.refl
theorem then_go {r : State V K} (x : Evolve D s t) (y : Evolve D t r) : Evolve D s r := x.trans y

end Evolve

end
end FastLDMI.Gliding
