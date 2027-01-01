import FastLDMI.Window.Relay.Reuse

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Relay
variable {b : V → Bool} {v : Index V} {r₀ : Option V → ℕ}
variable {J : Dates V} {e₁ : Bank V K}

theorem Results.account {D₁ : Data V K} {W : V → Record V}
    (k : Results D E s g m w z W) (v : s.Closed M) (p : Function.Injective g)
    (l : ∀ i, g i < m) (b : Pinned D s g w) (y : D₁.c = E.c) (x : D₁.c = D.c)
    (f : V → K) (T : V → Finset V)
    (o : ∀ i j, E.hub i = E.hub j ↔ s.tag i = s.tag j)
    (compatible : ∀ h, Pin D s h →
      applicable s D E (schedule s g m) (W h).cut ((family D.hub h).erase h)) :
    Archive E D₁ (z.roster E f T) g W := by
  intro h e n
  have a : Pin D s h := by
    rw [(k.pin h).cut] at n
    split at n
    · rename_i a; exact ⟨a.1,a.2⟩
    omega
  have i := b.valid _ a.hub a.pin
  obtain ⟨q,_,rfl⟩ := k.named
  have r : (namedTrace s g m q).rank = schedule s g m := by funext a; cases a <;> rfl
  have F : family E.hub h = family D.hub h := by
    ext j; rw [family_mem,family_mem,← a.tag_iff v,← o j h,e]
  have h₀ : D₁.c h = 0 := by
    rw [x];exact pin_clear v.valid (a.key v) a.pin (State.known_none _)
  have u (i : V) : 0 < schedule s g m (some i) ↔ 0 < s.stamp i :=
    ((schedule_ok v l).live (some i)).symm
  refine ⟨(u _).mpr (a.key v),h₀,?_,?_⟩
  · intro j r m₁
    have t : E.hub j = E.hub h := m₁
    have c := a.only v j ((a.tag_iff v j).mp ((o _ _).mp t)) ((u j).mp r)
    rw [c,(k.pin h).cut,if_pos ⟨a.hub,a.pin⟩]
    exact a.cut v i m
  rw [F,gold_iff,a.masked v l r y h₀,
    show ((namedTrace s g m q).roster E f T).rank = schedule s g m from by
      funext a; cases a <;> rfl,← gold_iff]
  exact (k.pin h).restore a v p l i (compatible h a)

end Relay

end
end FastLDMI.Gliding
