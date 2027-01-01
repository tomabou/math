import FastLDMI.Window.Cache.Interval

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

theorem pin_clear (v : s.Valid M) (l : 0 < s.stamp h) (x : s.mode h = .pin)
    (t : s.known a) : s.row D a h = 0 := by
  obtain ⟨j,y⟩ := v.pin_side l x
  by_cases b : s.outside h a
  · have m := v.orth l t b
    rw [y,dot_unit] at m
    exact m
  cases a with
  | none => exact (b trivial).elim
  | some i =>
    have r : s.tag i = s.tag h := not_ne_iff.mp b
    have z := (State.has_tag r).1.trans x
    obtain ⟨u,k⟩ := v.pin_side (i := i) t z
    have n : i = h := by
      calc
        i = D.hub i := u.symm
        _ = D.hub (s.tag i) := (v.shape.alone z).symm
        _ = h := by rw [r,v.shape.alone x,j]
    subst i
    rw [State.row,k]
    change D.B h ⬝ᵥ unitVec K h = _
    rw [dot_unit]
    exact v.facts.prop.alt.diag h

structure Warm (C : Clerk V K) (z : Trace V) (E : Data V K) (M : Model D)
    (q : V → ℤ) (c : ℤ) (p : Keys V) (κ n : ℕ) (P R : Finset V)
    (s : State V K) (y : Notebook V K) (k₀ : V → ℕ) : Prop
    extends Front C z E M q c p κ n P R s y where
  all : ∀ i, z.on i → z.stamp i ≤ n
  retained : Kept C z E D s y.marks n
  point : ∀ j, y.marks.point j ≤ s.last ∧
    Roster.Cut s y.marks.slot (k₀ j) (y.marks.point j)

theorem Running.warm {k₀ : V → ℕ} (r : Running C z E M q c p κ A B k₀ [] s y) :
    ∃ n P R, Warm C z E M q c p κ n P R s y k₀ := by
  obtain ⟨n,P,R,h,u,x,v⟩ := r.ready
  exact ⟨n,P,R,h,fun i m => le_of_not_gt (fun k => List.not_mem_nil ((x.remaining i m).mpr k)),
    u,fun j => v j (by simp)⟩

def through (r : Option V → ℕ) (m : V → V) (h j : V) (n : ℕ)
    (u : Option (Option V)) : Option (Option V) :=
  if m h = j then u.filter fun a => decide (r a ≤ n) else none

theorem through_ok (v : s.Valid M) (h j : V) (n : ℕ) :
    Probe s.rank n (Roster.now s D) h (family D.hub j)
      (through s.rank D.hub h j n (Desk.record s h)) := by
  by_cases y : D.hub h = j
  · rw [through,if_pos y,Desk.record]
    by_cases x : s.seen h = true
    · rw [if_pos x]
      by_cases t : s.rank (s.first h) ≤ n
      · simp only [Option.filter,decide_eq_true_eq,t,if_true]
        exact ⟨family_mem.mpr y,⟨⟨v.book.exists_at x,t⟩,v.book.contact x⟩,
          fun _ m => v.book.early m.1.1 m.2⟩
      simp only [Option.filter,decide_eq_true_eq,t,if_false]
      exact fun _ _ k => t ((v.book.early k.1.1 k.2).trans k.1.2)
    rw [if_neg x]
    exact fun _ _ k => x (v.book.recorded k.1.1 k.2)
  rw [through,if_neg y]
  exact fun k => (y (family_mem.mp k)).elim

end
end FastLDMI.Gliding
