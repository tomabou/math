import FastLDMI.Window.Warm.Drain

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {L : List (Signed V)} {k₀ : V → ℕ}

private theorem order_bound {n a b c : ℕ}
    (u : a ≤ 19+19*n+11*n) (v : b ≤ 8+(7+10)*(n+n))
    (w : c ≤ 19+110*((n+n).log2+1)*(n+n)) :
    a+b+c+18 ≤ setupT n := by
  unfold setupT
  nlinarith [Nat.zero_le ((n+n).log2*n)]

theorem order_ok (v : Index V) (z : Trace V) (k₀ : V → ℕ) (x : z.Ordered E) :
    let a := makeOrder v z k₀
    Queue z k₀ 1 a.value ∧ a.cost ≤ setupT v.len ∧ a.value.length = v.len+v.len ∧
      (∀ j, j ∈ a.value) := by
  let u := v.add v
  let f (i : Signed V) := (⟨event z k₀ i,10⟩ : Result ℤ)
  have n : u.value.len = v.len + v.len := by rw [Index.length,Fintype.card_sum,v.length]
  obtain ⟨a,b⟩ := u.value.fill_spec (0:ℤ) f (event z k₀) (fun _ => rfl) (fun _ => le_rfl) (n := 10)
  obtain ⟨m,t⟩ := sort_ok (event z k₀) u.value.list
  have j := v.add_cost v
  have eq : (makeOrder v z k₀) =
      ⟨(sort (event z k₀) u.value.list).value,
        u.cost+(u.value.fill 0 f).cost+(sort (event z k₀) u.value.list).cost+18⟩ := by
    change (⟨(sort (u.value.fill 0 f).value u.value.list).value,
        u.cost+(u.value.fill 0 f).cost+(sort (u.value.fill 0 f).value u.value.list).cost+18⟩ :
      Result (List (Signed V))) = _
    rw [a]
  refine ⟨?_,?_,?_,?_⟩ <;> rw [eq]
  · exact Queue.beginQ x m u.value.nodup u.value.contains
  · rw [n] at b
    change u.cost ≤ 19+19*v.len+11*v.len at j
    change u.value.list.length = v.len+v.len at n
    rw [n] at t
    change u.cost+(u.value.fill 0 f).cost+(sort (event z k₀) u.value.list).cost+18 ≤ _
    exact order_bound j b t
  · exact m.1.length_eq.trans n
  exact fun j => m.1.mem_iff.mpr (u.value.contains _)

namespace Notebook

def blank (v : Index V) (m : V → V) (K : Type) [Field K] :=
  let a := Desk.start v K
  let b := Agenda.empty v m
  let c := Desk.blank v (0:ℕ)
  let d := Desk.blank v (none : Option V)
  let e := Desk.blank v (0:ℕ)
  (⟨⟨a.value,b.value,⟨c.value,d.value,e.value⟩⟩,a.cost+b.cost+c.cost+d.cost+e.cost+
    steps [.read,.read,.jump,.read,.write,.read,.read,.jump,.read,.write,.read,.read,
      .jump,.read,.write,.read,.read,.jump,.read,.write,.read,.read,.jump,.read,.write,
      .read,.read,.read,.read,.read,.write,.write,.write,.write,.write,.write]⟩ : Result (Notebook V K))

theorem blank_ok (v : Index V) (o : Booked C z E D κ) (w : Priced D q c)
    (k : ExactKeys p q) (g : M.Facts) :
    let x := blank v D.hub K
    Front C z E M q c p κ 1 ∅ ∅ (Scan.initial D) x.value ∧
      x.cost ≤ 300*(v.len+1) := by
  obtain ⟨a,t⟩ := Desk.start_ok D v p
  obtain ⟨b,y⟩ := Agenda.empty_ok v D.hub
  have j := (Desk.blank_ok v (0:ℕ)).2
  have r := (Desk.blank_ok v (none : Option V)).2
  have u := Context.initial g w k
  have l := Region.empty D
  refine ⟨⟨o,⟨u,a,l⟩,l.settled u.valid (by simp [Pending]),b,by simp,Roster.initial o.ready _ _⟩,?_⟩
  simp only [blank,steps,List.length_nil,List.length_cons]
  omega

end Notebook

end
end FastLDMI.Gliding
