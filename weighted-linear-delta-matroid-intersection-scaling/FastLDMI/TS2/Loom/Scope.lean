import FastLDMI.TS2.Loom.Route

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

def scope (v : Ambient.Layout V) (γ : V → Fin a) (x : Bed V K) (h j : V) (g : List V) := do
  let e ← vector g
  let b ← restrict g.length 0
  Pulse.cases b (fun _ => ref none) (route v γ x h j e)

theorem length_le (v : Ambient.Layout V) (r : g.Nodup) : g.length ≤ v.len := by
  rw [←List.toFinset_card_of_nodup r,Ambient.length_eq]
  exact card_le_univ _

theorem scope_ok (p : ∀ i ∈ C, d (γ i) = i) (t : Surface P (inside C) x L)
    (u : h ∈ C) (b : Spoke.Top C x.m j)
    (l : g.Nodup) (r : g.toFinset = C) (v : Ambient.Layout V) :
    (scope v γ x h j g).Ensures (Returned d C x h) (150+150*v.len) := by
  have a : 0 < g.length := by
    rw [←List.toFinset_card_of_nodup l,r]
    exact card_pos.mpr ⟨_,u⟩
  have y := route_ok p t u b (Slate.span l r) v ⟨0,a⟩
  have z := length_le v l
  simp only [scope,Pulse.Ensures,bind_val,bind_time,vector_val,vector_time,restrict_val,
    restrict_time,dif_pos a,Pulse.cases]
  exact ⟨y.1,by have := y.2;omega⟩

end
end FastLDMI.TS2.Loom
