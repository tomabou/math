import FastLDMI.TS2.Activation.Level
import FastLDMI.Window.Ship.Lift
import FastLDMI.Window.Epoch.Travel

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Activation

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {D : V → Prop} {y z : Store V K} {o : V → ℤ}
    {t : Twig V K} {R J : Matrix V V K}

open Gliding Gliding.Epoch Gliding.Transit
open Pulse (ref bind_val bind_time ref_val ref_time tab tab_val tab_le mask mask_val mask_le
  invoke invoke_val invoke_time)
variable {β : MM.Bank} {γ ε : ℝ} {d : Axis V} {N : ℕ} {u : ℤ}
    [DecidableEq K]

def moving (d : Axis V) (β : MM.Bank) (m : V → V) (h : V) (u : ℤ) (x : Store V K) := do
  let owner ← tab d fun _ => ref (none : Option V)
  let F ← mask d fun _ => ref true
  let t ← mask d fun i => Pulse.equal d i h
  let y ← invoke (Ship.warm d m t x u)
  let r ← invoke (travel d β m owner F t 0 u y)
  let b ← Pulse.snd r
  Pulse.fst b

def record (d : Axis V) (β : MM.Bank) (m : V → V) (h : V) (u : ℤ) (x : Store V K) :=
  travel d β m (fun _ => none) univ {h} 0 u (Dock.ice m {h} x u)

theorem moving_spec (d : Axis V) (β : MM.Bank) (m : V → V) (h : V)
    (u : ℤ) (x : Store V K) :
    (moving d β m h u x).val = (record d β m h u x).value.2.1 ∧
    (moving d β m h u x).time ≤ 80*(d.len+1) + (record d β m h u x).cost := by
  have a : (mask d fun _ => ref true).val = univ := by
    ext i; simp [mask_val,Axis.mem_bits]
  have b : (mask d fun i => Pulse.equal d i h).val = {h} := by
    ext i; simp [mask_val,Axis.mem_bits,Pulse.equal]
  obtain ⟨k,e⟩ := Ship.warm_ok d m {h} x u
  simp only [moving,bind_val,bind_time,tab_val,ref_val,a,b,invoke_val,invoke_time,k,
    Pulse.fst,Pulse.snd,record,true_and]
  have o := tab_le (p:=fun _ => ref (none : Option V)) d (n:=1) (fun _ => le_rfl)
  have f := mask_le (p:=fun _ => ref true) d (n:=1) (fun _ => le_rfl)
  have t := mask_le (p:=fun i => Pulse.equal d i h) d (n:=3) (fun _ => le_rfl)
  omega

def Journey (P : Input V K) (h : V) (u : ℤ) (y : Store V K)
    (L : Matrix V V K) (z : Store V K) :=
  ∃ M H A,
    Gate (Tier.plain P) .empty (Dock.all V) {h} 0 u (Dock.ice P.mate {h} y u) M 0 u ∧
    slide y.B * M = screen L P.mat ∧
    Trip (Tier.plain P) .empty (Dock.all V) {h} 0 u (Dock.ice P.mate {h} y u) M u z H A

def movingCost (γ ε : ℝ) (N n : ℕ) :=
  80*(n+1)+Epoch.rate γ ε N * (n+1)^2 * Numeric.Dispatch.root (n+1)

theorem run (v : Flight.Fleet β ε γ) (dn : d.len ≤ N)
    (f : Arbor.Forest P All y L) (a : Alt P.mat) (s : P.mate h = h)
    (r : y.q h % 2 = 0) (b : 0 ≤ u) :
    Journey P h u y L (moving d β P.mate h u y).val ∧
    (moving d β P.mate h u y).time ≤ movingCost γ ε N d.len := by
  obtain ⟨M,p,t⟩ := Dock.gate (t:={h}) ⟨f,normal f⟩ a
    (by intro i n;rw [mem_singleton.mp n];exact s) (by simpa using r) b
  obtain ⟨x,q⟩ := Epoch.travel_ok v dn p
  obtain ⟨w,l⟩ := moving_spec d β P.mate h u y
  let o := record d β P.mate h u y
  have done : o.value.1 = u := by
    rcases x.arrived with t | ⟨z,H,A,_,n⟩
    · exact t
    exact (n (single _ _ _)).elim
  refine ⟨?_,l.trans (Nat.add_le_add_left ?_ _)⟩
  · obtain ⟨H,A,z,_⟩ := x.history
    change Trip _ _ _ _ _ _ _ _ o.value.1 o.value.2.1 H A at z
    rw [done] at z
    exact ⟨M,H,A,p,t,by rw [w];exact z⟩
  apply (le_trans (Nat.le_add_right _ 80) q).trans
  unfold Numeric.Dispatch.root
  gcongr
  exact min_le_right _ _

end Activation

end
end FastLDMI.TS2
