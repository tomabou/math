import FastLDMI.Global.Finder.Follow

/-! # Simultaneous comparison on all unmarked subtrees of the reconstructed chart -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
namespace Quiet
open Unroll Replay
variable {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V}
    {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
    {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ σ : Twig V K} {i j : V}
    {X : Prop} {B Z Y : Stripe V K} {s : Event V K} {act : Replay.Action V K}

theorem extend (st : Stable P D) (st' : Stable Q D) (sw : Switch P Q D)
    (u : Match P Q D B Y L N)
    (m : Markers P Q D B Y L N) (t : Step P D B L s Z M)
    (a : Clip.Correct P D s act M N Y.q) (c : Seen Q B N A (fun i => i ∈ s.scope))
    (w : Held D s act B.q Y.q L N) :
    Markers P Q D Z (install s act Y A) M (fan act.hub act.row * N) := by
  intro i
  by_cases v : i ∈ s.scope
  · have j := joined st st' sw u m t a c w
    have e : group Z i = (fun j => j ∈ s.scope) := by
      ext j; rw [group,(t.scope i).mp v,t.scope]
    rw [e,(t.scope i).mp v,show (install s act Y A).m i = act.hub from if_pos v,
      show (install s act Y A).nodes act.hub = _ from if_pos (rfl : act.hub = act.hub)]
    exact j
  have o := Clip.outer t a A v
  obtain ⟨b,d⟩ := avoids t v
  rw [b,Clip.kept u t a A v,show (install s act Y A).m i = Y.m i from if_neg v,
    (outside t v).2,(outside t v).1]
  exact (m i).congr d o

open Fold
variable {n t : ℕ} {seq : Fin n → Event V K} {acts : Fin n → Replay.Action V K} {π : ℕ → V → ℤ}
  {w : Unroll.Path P D seq} {mat : ℕ → Matrix V V K} {v : Axis V}
  {X₀ : Store V K}

def Kept (w : Unroll.Path P D seq) (acts : Fin n → Replay.Action V K)
    (π : ℕ → V → ℤ) (mat : ℕ → Matrix V V K) :=
  ∀ i : Fin n, Held D (seq i) (acts i) (w.x i).q (π i) (w.L i) (mat i)

theorem marked_states (st : Stable P D) (st' : Stable Q D) (h : Fold.Schedule w Q acts π mat)
    (p : Kept w acts π mat) (v : Axis V) (e : t ≤ n) :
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
    have l := p a
    rw [← r] at z l
    rw [next_state a,h.change a]
    exact extend st st' h.sw m (ih (by omega)) (w.step a) z (h.contact a) l

theorem result (st : Stable P D) (st' : Stable Q D) (h : Fold.Schedule w Q acts π mat)
    (p : Kept w acts π mat) (v : Axis V)
    (endAt : w.x n = stripe X₀) (a : PivotAt P Q X₀.q D) (u : Forest P All X₀ (w.L n)) :
    AllAt D All X₀.toBed X₀.nodes
      (Replay.Code.run v seq acts (Response.began w Q) (sheet seq acts π mat Q)).val := by
  have t := h.top v endAt
  have z := marked_states st st' h p v (t:=n) le_rfl
  rw [endAt] at z
  have c := children (a:=X₀.nodes) z (Replay.full _ _) (fun _ _ => ⟨rfl,rfl⟩) (sheet seq acts π mat Q)
  rw [← run_val] at c
  have r := ascent t.overlay a.toSwitch u.toSurface t.copies c (Span.all V) (a.attained u.toSurface)
  exact r.finish (a.filtered u.toSurface t)

end Quiet

end
end FastLDMI.Global.Finder
