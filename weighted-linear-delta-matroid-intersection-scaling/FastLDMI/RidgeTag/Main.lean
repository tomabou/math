import FastLDMI.RidgeTag.Extend
import FastLDMI.Fold.Steps

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.RidgeTag
open Polar Bundle Arbor Unroll
noncomputable section
variable {V K U W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
  {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V} {d : W → V}
  {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
  {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ : Twig V K} {i j : V}
  {X : Prop}

open Replay
variable {B Z Y : Stripe V K} {s : Event V K} {act : Action V K}


open Fold
variable {n t : ℕ} {seq : Fin n → Event V K} {acts : Fin n → Action V K} {π : ℕ → V → ℤ}
  {w : Unroll.Path P D seq} {mat : ℕ → Matrix V V K} {v : Axis V}
  {X₀ : Store V K}

theorem marked_states (pr : Prior P D) (h : Fold.Schedule w Q acts π mat) (v : Axis V)
    (e : t ≤ n) :
    Markers P Q D (w.x t) (states v (Response.began w Q) seq acts (sheet seq acts π mat Q) t)
      (w.L t) (mat t) := by
  induction t with
  | zero =>
    rw [start_states,h.start]
    exact start (Response.leaves w h.sw)
  | succ t ih =>
    let a : Fin n := ⟨t,e⟩
    obtain ⟨m,r⟩ := h.paired v (t:=t) (by omega)
    have z := h.action a
    rw [← r] at z
    rw [next_state a,h.change a]
    exact extend pr h.sw m (ih (by omega)) (w.step a) z (h.contact a)

theorem result (pr : Prior P D) (h : Fold.Schedule w Q acts π mat) (v : Axis V)
    (endAt : w.x n = stripe X₀) (a : PivotAt P Q X₀.q D) (u : Forest P All X₀ (w.L n)) :
    Children Q All D
      (Replay.Code.run v seq acts (Response.began w Q) (sheet seq acts π mat Q)).val (mat n) := by
  have p := h.top v endAt
  have z := marked_states pr h v (t:=n) le_rfl
  rw [endAt] at z
  have c := children z (Replay.full _ _) (sheet seq acts π mat Q)
  rw [← run_val] at c
  have r := up p.overlay a.toSwitch u.toSurface p.copies c (Span.all V) (a.attained u.toSurface)
  exact r.finish (a.filtered u.toSurface p)


end
end FastLDMI.RidgeTag
