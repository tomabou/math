import FastLDMI.Global.Spoke.Cell

/-! # Child pointer lookup and two pieces of the heavy solver input -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ} {p : Engine U K}

    {Z : V → Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}

def project {T : Type} (v : Axis V) (Z : V → Cell V K) (g : Cell V K → T) :=
  tab v fun i => do
    let t ← Pulse.read Z i
    ref (g t)

theorem project_ok {T : Type} (v : Axis V) (Z : V → Cell V K) (g : Cell V K → T) :
    (project v Z g).Ensures (· = (fun i => g (Z i))) (4+v.len*9) :=
  ⟨rfl,tab_le _ (n:=5) fun _ => le_rfl⟩

def access {T : Type} (a : Axis U) (e : U → V) (m : V → V)
    (Z : V → Cell V K) (g : Cell V K → V → T) :=
  tab a fun i => do
    let j ← Pulse.read e i
    let t ← Pulse.read m j
    let r ← Pulse.read Z t
    let G ← ref (g r)
    Pulse.read G j

theorem access_le {T : Type} (a : Axis U) (e : U → V) (m : V → V)
    (Z : V → Cell V K) (g : Cell V K → V → T) :
    (access a e m Z g).time ≤ 4+a.len*21 :=
  tab_le _ (n:=17) fun _ => le_rfl

def makeSlots (a : Axis U) (e : U → V) (m : V → V) (ind : V → U)
    (Z : V → Cell V K) := do
  let h ← tab a fun i => do
    let j ← Pulse.read e i
    let t ← Pulse.read m j
    Pulse.read ind t
  let v ← Pulse.mask a fun _ => ref true
  let r ← access a e m Z Cell.height
  let _ ← ref h
  let _ ← ref v
  ref (Slots.mk h v r)

variable (a₀ : Surface P (Isle.inside C) x L) (t₀ : Span (Isle.inside C) e)
    (d₀ : Range γ H C x.m X Z)
include a₀ t₀ d₀

theorem price_ok (a : Axis U) :
    (access a e x.m Z Cell.price).Ensures (· = X.price ∘ e) (4+a.len*21) := by
  refine ⟨funext fun i => ?_,access_le ..⟩
  exact (d₀ _ (source a₀ (t₀.mem i))).price _ (mem_part.mpr ⟨t₀.mem i,rfl⟩)

theorem slots_ok (a : Axis U) (u : Function.LeftInverse ind e) :
    (makeSlots a e x.m ind Z).Ensures (Badge.Frame X x e) (21+a.len*41) := by
  constructor
  · constructor
    · intro i
      obtain ⟨j,b⟩ := t₀.fill _ (a₀.internal (t₀.mem i))
      change e (ind (x.m (e i))) = _
      rw [← b,u j]
    · exact eq_univ_of_forall fun i => (Axis.mem_bits ..).mpr rfl
    exact funext fun i => (d₀ _ (source a₀ (t₀.mem i))).height _
      (mem_part.mpr ⟨t₀.mem i,rfl⟩)
  unfold makeSlots
  have y := tab_le a (p:=fun i => do
      let j ← Pulse.read e i
      let t ← Pulse.read x.m j
      Pulse.read ind t) (n:=11) (fun _ => le_rfl)
  have q := mask_le a (p:=fun _ => ref true) (n:=1) (fun _ => le_rfl)
  have j := access_le a e x.m Z Cell.height
  simp only [bind_time,ref_time];omega

end
end FastLDMI.Global.Spoke
