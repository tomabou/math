import FastLDMI.TS2.Probe.Mix

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Probe

open Physical Compress
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m E : ℕ} {d : Fin a → V} {e : Fin n → V}
    {X : Info V K} {p : Place a n m} {z : State a K}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {Y : Matrix (Fin n) (Fin m) K}
    {u : Fin m → Clock.Row a K} {r : Clock.Row a K}
    {o : Local.Desk K}

variable {v : Linked mode P C D d e x h φ L X p z}

variable [DecidableEq K]

def inside (o : Local.Desk K) (mode : Bool) (p : Place a n m)
    (s : Slots (Fin n)) (f : Clock.Row n K) (Y : Matrix (Fin n) (Fin m) K) := do
  let l ← ref p.first
  let π ← Projection.position (Strip.fin n) (Strip.fin m) p.rim l
  let b ← ref p.heavy
  let k ← ref p.root
  let w ← wages mode s
  Local.run o (Strip.fin n) (Equiv.refl _) s b k (access p π Y) f w

theorem inside_ok (w : o.Valid mode a E) (v : Linked mode P C D d e x h φ L X p z) :
    (inside o mode p (p.slots X e) (X.probe x e p.root φ)
      (product p z (image p d x z))).Ensures
      (Answers (p.slots X e) mode p.heavy p.root (X.contact x e) (X.probe x e p.root φ))
      (1400*E*(m+2)) := by
  have r := Projection.position_time (Strip.fin n) (Strip.fin m) p.rim p.first
  simp only [Strip.fin_len] at r
  obtain ⟨i,j⟩ := v.loc.dims v.inner
  have d : 2+(8+n*5+m*15+1+(2+(2+(6+n*5+1+1300*E*(m+2))))) ≤ 1400*E*(m+2) := by
    linarith only [w.space,j,i,Nat.zero_le (E*m),Nat.zero_le m]
  unfold inside
  apply Pulse.Ensures.mono _ d
  apply Pulse.local_read
  apply Pulse.after_time r
  apply Pulse.local_read
  apply Pulse.local_read
  apply Pulse.Ensures.then_do (wages_ok ..)
  intro r₀ b
  have k := Local.run_ok w (linked_read v) (Strip.fin n) (Equiv.refl _)
    v.total v.loc.fixed b j p.root
  rw [v.size] at k
  exact k.post (fun _ t => ⟨_,b,t⟩)

def phase (o : Local.Desk K) (mode : Bool) (p : Place a n m)
    (z : State a K) (r : Clock.Row a K) (Y : Clock.Msg a K) := do
  let s ← slots p z
  let f ← Projection.pull (Strip.fin n) p.mark r
  let R ← mix o p z Y
  inside o mode p s f R

theorem phase_ok (w : o.Valid mode a E) (v : Linked mode P C D d e x h φ L X p z) :
    (phase o mode p z (z.grade *ᵥ source d x h φ) (List.ofFn (image p d x z))).Ensures
      (Answers (p.slots X e) mode p.heavy p.root (X.contact x e) (X.probe x e p.root φ))
      (1600*E*(m+2)) := by
  obtain ⟨i,j⟩ := v.loc.dims v.inner
  have r := Projection.pull_time (Strip.fin n) p.mark (z.grade *ᵥ source d x h φ)
  rw [Strip.fin_len] at r
  have d₀ : 14+n*16+1+(4+n*11+1+(100*E*(m+1)+1+1400*E*(m+2))) ≤ 1600*E*(m+2) := by
    linarith only [w.space,j,Nat.zero_le n,Nat.zero_le (E*m)]
  obtain ⟨b,c⟩ := slots_ok v
  obtain ⟨l,t⟩ := mix_ok w p z (image p d x z) i j
  unfold phase
  apply Pulse.Ensures.mono _ d₀
  apply Pulse.fixed b c
  apply Pulse.fixed ((Projection.pull_val ..).trans v.signal) r
  apply Pulse.fixed l t
  exact inside_ok w v

end Probe

end
end FastLDMI.TS2
