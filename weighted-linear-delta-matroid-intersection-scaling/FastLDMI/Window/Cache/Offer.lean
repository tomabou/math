import FastLDMI.Window.Cache.Registry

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

/-! # Waking a dormant group from a frozen answer -/

def claim (D : Data V K) (s : State V K) (w : V → Record V) (h : V) : ℕ :=
  if D.hub h = h ∧ s.mode h = .off then match (w h).hit with
    | none => 0
    | some (i,_) => if i = h then 0 else 1
  else 0

def Notified (D : Data V K) (s : State V K) (l : List V) :=
  ∀ i, s.starts i → D.hub i ∈ l

namespace Registry
variable (x : Registry D s g w) (v : s.Valid M)
include x v

theorem empty (m : D.hub h = h) (y : s.mode h = .off) (a : (w h).hit = none) :
    ∀ i, D.hub i = h → ¬ s.starts i := by
  have b := (x.interval _ m (by rw [y];simp)).best
  rw [x.latest _ m y,a] at b
  cases b with
  | miss k =>
    intro i f p
    exact k _ (family_mem.mpr f) _
      ⟨⟨v.book.exists_at p.2,v.book.bound _⟩,v.book.contact p.2⟩

theorem choose (m : D.hub h = h) (y : s.mode h = .off)
    (r : (w h).hit = some (i,a)) :
    D.hub i = h ∧ s.starts i ∧ Desk.record s i = some a := by
  have b := (x.interval _ m (by rw [y];simp)).best
  rw [x.latest _ m y,r] at b
  cases b with
  | hit e f =>
    have m₀ := family_mem.mp e
    have k := v.book.recorded f.contact.1.1 f.contact.2
    refine ⟨m₀,⟨(State.has_tag (v.star_tag (m₀.trans m.symm))).1.trans y,k⟩,?_⟩
    rw [Desk.record,if_pos k,v.book.unique (v.book.exists_at k) f.contact.1.1
      (le_antisymm (v.book.early f.contact.1.1 f.contact.2)
        (f.early _ ⟨⟨v.book.exists_at k,v.book.bound _⟩,v.book.contact k⟩))]

theorem wake (b : s.starts i) : Registry D (s.wake D i) g w := by
  have r (h : V) (x : (s.wake D i).mode h ≠ .full) : s.mode h ≠ .full :=
    fun m => x ((Evolve.step (.wake i b)).full v m)
  exact ⟨fun h m k => (x.interval _ m (r h k)).extend v (persists (.wake i b)),
    fun h m k => x.latest _ m (v.wake_live b k)⟩

end Registry

theorem claim_mono (v : s.Valid M) (x : s.starts i) (j : V) :
    claim D (s.wake D i) w j ≤ claim D s w j := by
  unfold claim
  by_cases y : (s.wake D i).mode j = .off
  · simp [y,v.wake_live x y]
  simp [y]

end
end FastLDMI.Gliding
