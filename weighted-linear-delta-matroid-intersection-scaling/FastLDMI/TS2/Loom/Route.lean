import FastLDMI.TS2.Loom.Emit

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

def route (v : Ambient.Layout V) (γ : V → Fin a) (x : Bed V K) (h j : V)
    (e : Fin n → V) (s : Fin n) := do
  let idx ← Ambient.index v (Strip.fin n) e s
  let k ← read idx h
  let b ← read idx j
  let mark ← Spoke.gather (Strip.fin n) e γ
  let f ← ref x.m
  let parent ← Spoke.gather (Strip.fin n) e f
  let hub ← Spoke.gather (Strip.fin n) parent idx
  finish mark hub b k

theorem route_ok (p : ∀ i ∈ C, d (γ i) = i) (t : Surface P (inside C) x L)
    (u : h ∈ C) (b : Spoke.Top C x.m j) (f : Span (inside C) e)
    (v : Ambient.Layout V) (s : Fin n) :
    (route v γ x h j e s).Ensures (Returned d C x h) (110+9*v.len+130*n) := by
  unfold route
  apply Pulse.Ensures.then_le (Ambient.index_ok v (Strip.fin n) f.inj s)
    (m:=90+100*n)
  · rw [Strip.fin_len];omega
  intro idx a₀
  have y := select f t u b a₀ p
  have g := Spoke.gather_ok (Strip.fin n) e γ
  have i := Spoke.gather_ok (Strip.fin n) e x.m
  have w := Spoke.gather_ok (Strip.fin n) (x.m ∘ e) idx
  apply Pulse.Ensures.mono
  · apply Pulse.after_time (n:=3) le_rfl
    apply Pulse.after_time (n:=3) le_rfl
    apply Pulse.fixed g.1 g.2
    apply Pulse.local_read
    apply Pulse.fixed i.1 i.2
    apply Pulse.fixed w.1 w.2
    exact finish_ok y
  rw [Strip.fin_len]
  omega

end
end FastLDMI.TS2.Loom
