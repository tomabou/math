import FastLDMI.TS2.Loom.Scope

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Loom
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
open Physical Small Isle Compress
open Pulse (ref read put tab collect vector bind_val bind_time ref_val ref_time tab_val tab_le
  vector_val vector_time restrict restrict_time restrict_val)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {P : Input V K} {L : Matrix V V K} {x : Bed V K}
    {C : Finset V} {h j : V} {a n m : ℕ} {d : Fin a → V} {γ : V → Fin a}
    {e : Fin n → V} {idx : V → Fin n} {b k : Fin n}
    {mark : Fin n → Fin a} {hub : Fin n → Fin n} {l : List (Fin n)}
    {v : Ambient.Layout V} {g : List V}

/-- Assemble a branch command. All child sizes are counted in a single
pass. The reverse table and the rim live at the actual component size. -/
def prepare (v : Ambient.Layout V) (γ : V → Fin a) (C : Finset V) (x : Bed V K) (h : V) := do
  let f ← ref x.m
  let g ← Ambient.collect v C
  let z ← Ambient.number v g f
  let l ← Ambient.children v C f
  let j ← Slate.largest l z f h
  scope v γ x h j g

theorem prepare_ok (p : ∀ i ∈ C, d (γ i) = i) (t : Surface P (inside C) x L)
    (u : h ∈ C) (v : Ambient.Layout V) :
    (prepare v γ C x h).Ensures (Returned d C x h) (200+300*v.len) := by
  obtain ⟨⟨g,w⟩,c⟩ := Ambient.collected v C
  obtain ⟨⟨l,r⟩,y⟩ := Ambient.children_ok v C x.m
  have e : (Ambient.number v (Ambient.collect v C).val x.m).val = Slate.size C x.m := by
    rw [Ambient.number_val v g,w]
  have a₀ := scope_ok p t u (Slate.largest_ok r t u) g w v
  unfold prepare
  apply Pulse.Ensures.mono
  · apply Pulse.local_read
    apply Pulse.after_time c
    apply Pulse.fixed e (Ambient.number_time ..)
    apply Pulse.after_time y
    apply Pulse.after_time (Slate.largest_time ..)
    exact a₀
  have h₀ := length_le v g
  have h₁ := length_le v l
  omega

def code : Code where
  prepare := fun _ _ _ _ _ _ _ v _ γ C x h => prepare v γ C x h

theorem valid : code.Valid := by
  intro V K _ _ _ _ a v d γ C P x L h _ p t u
  exact (prepare_ok p t u v).mono (by rw [Ambient.length_eq]; omega)

end
end FastLDMI.TS2.Loom
