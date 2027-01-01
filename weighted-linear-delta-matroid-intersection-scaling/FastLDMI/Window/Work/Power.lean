import FastLDMI.Window.Work.Agenda

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

/-!
# Potential for partial search

The count of all ordered opposite-price confirmed pairs increases
precisely when a new pair can be scanned. The remaining terms pay for
queue management, stars woken, and complete restarts after mergers.
-/

def pairs (q : V → ℤ) (s : State V K) :=
  (univ : Finset (V × V)).filter
    fun z => 0 < s.stamp z.1 ∧ 0 < s.stamp z.2 ∧ q z.1 = -q z.2

def stock (s : State V K) (a b : ℕ) :=
  s.fuel + s.asleep.card + a*s.todo.card + b*s.groups.card

def effort (q : V → ℤ) (s t : State V K) (a b : ℕ) :=
  stock s a b - stock t a b + ((pairs q t).card - (pairs q s).card)

namespace Power
variable {a b : ℕ}

omit [Field K] [DecidableEq V] in
theorem mem {z : V × V} :
    z ∈ pairs q s ↔ 0 < s.stamp z.1 ∧ 0 < s.stamp z.2 ∧ q z.1 = -q z.2 := by
  simp only [pairs,Finset.mem_filter,mem_univ,true_and]

omit [Field K] [DecidableEq V] in
theorem same (h : t.stamp = s.stamp) : pairs q t = pairs q s := by
  ext z; rw [mem,mem,h]

theorem post [DecidableEq K] (x : s.waits D i) :
    (s.commit D i).todo.card + 1 ≤ s.todo.card ∧
      stock (s.commit D i) a b + 1 + a ≤ stock s a b := by
  have d : (s.commit D i).todo.card + 1 ≤ s.todo.card := by
    have h := State.commit_fuel x
    rw [State.fuel,State.fuel] at h
    change _ + s.asleep.card + s.groups.card < _ at h
    omega
  refine ⟨d,?_⟩
  have y := Nat.mul_le_mul_left a d
  rw [mul_add,mul_one] at y
  have j := State.commit_fuel x
  change (s.commit D i).fuel + s.asleep.card + a*(s.commit D i).todo.card +
    b*s.groups.card + 1 + a ≤ _
  unfold stock
  omega

theorem grow [DecidableEq K] {r : Tape V} (u : r.Correct p s) (g : ExactKeys p q)
    (x : s.waits D i) :
    (pairs q s).card + (r.lookup p i).length ≤ (pairs q (s.commit D i)).card := by
  let z := (r.lookup p i).toFinset.image (fun j => (i,j))
  have y : z.card = (r.lookup p i).length := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      List.toFinset_card_of_nodup (u.nodup.sublist (u.sub i))]
  have w : Disjoint (pairs q s) z := by
    rw [disjoint_left]
    intro a m t
    obtain ⟨j,_,rfl⟩ := mem_image.mp t
    exact x.1.not_gt (mem.mp m).1
  rw [← y,← card_union_of_disjoint w]
  apply card_le_card
  intro a r₁
  rcases mem_union.mp r₁ with k|k
  · obtain ⟨b,c,e⟩ := mem.mp k
    exact mem.mpr ⟨State.past x.1 (a := some a.1) b,State.past x.1 (a := some a.2) c,e⟩
  obtain ⟨j,m,rfl⟩ := mem_image.mp k
  obtain ⟨d,h⟩ := (u.contact g i j).mp (List.mem_toFinset.mp m)
  exact mem.mpr ⟨by simp [State.stamp_new],State.past x.1 (a := some j) d,h⟩

end Power

end
end FastLDMI.Gliding
