import FastLDMI.TS2.Probe.Sensor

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

def slots (p : Place a n m) (z : State a K) : Pulse (Slots (Fin n)) := do
  let y ← Projection.pull (Strip.fin n) p.mark z.height
  let d ← Pulse.mask (Strip.fin n) fun _ => ref true
  let g ← ref p.hub
  ref { hub := g, usable := d, height := y }

theorem slots_ok (v : Linked mode P C D d e x h φ L X p z) :
    (slots p z).Ensures (· = p.slots X e) (14+n*16) := by
  have j : z.height ∘ p.mark = X.height ∘ e := by
    funext i
    rw [Function.comp_apply,v.memory.age,v.loc.table]
    rfl
  have k : (Pulse.mask (Strip.fin n) (fun _ => ref true)).val = univ := by
    ext i
    simp [Pulse.mask_val,ref_val]
  have a := Projection.pull_time (Strip.fin n) p.mark z.height
  have b := Pulse.mask_le (Strip.fin n) (p:=fun _ => ref true) (n:=1) (fun _ => le_rfl)
  simp only [Strip.fin_len] at a b
  simp only [slots,Pulse.Ensures,bind_val,bind_time,k,ref_val,ref_time,Projection.pull_val,j]
  exact ⟨rfl,by linarith only [a,b]⟩

def wages (mode : Bool) (s : Slots (Fin n)) :=
  test mode (fun _ => ref s.height) (fun _ => tab (Strip.fin n) fun _ => ref 0)

theorem wages_ok (mode : Bool) (s : Slots (Fin n)) :
    (wages mode s).Ensures (Local.allowed mode s) (6+n*5) := by
  have t := tab_le (Strip.fin n) (p:=fun _ => ref (0:ℕ)) (n:=1) fun _ => le_rfl
  rw [Strip.fin_len] at t
  cases mode <;> refine ⟨rfl,?_⟩
  · simp only [wages,test_time,Bool.false_eq_true,if_false]
    omega
  simp only [wages,test_time,if_true,ref_time]
  omega

theorem Linked.size (v : Linked mode P C D d e x h φ L X p z) :
    (Rim (p.slots X e) p.heavy).card = m := by
  have k : Chip.Dense (p.slots X e) p.heavy p.rim := v.loc.dense
  rw [←k.2,card_image_of_injective _ k.1,card_univ,Fintype.card_fin]

end Probe

end
end FastLDMI.TS2
