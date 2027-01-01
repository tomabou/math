import FastLDMI.Global.Spoke.Projection

/-! # One physical evaluation suffices for the narrow probe -/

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

def physical (v : Axis V) (a : Axis U) (e : U → V) (φ : V → K)
    (l : List V) (Z : V → Cell V K) := do
  let r ← project v Z Cell.matrix
  let y ← tab v (Pulse.read φ)
  let g ← visit l r y
  gather a e g

def probe (a : Axis U) (price : U → ℤ) (α : ℤ) (g : U → K) :=
  tab a fun i => do
    let r ← Pulse.read price i
    let b ← intEq r α
    test b (fun _ => Pulse.read g i) (fun _ => ref 0)

theorem probe_le (a : Axis U) (price : U → ℤ) (α : ℤ) (g : U → K) :
    (probe a price α g).time ≤ 4+a.len*17 := by
  apply tab_le a (n:=13)
  intro i
  simp only [bind_time,Pulse.read,intEq,test_time,ref_time]
  split <;> decide

def column (v : Axis V) (a : Axis U) (e : U → V) (φ : V → K)
    (l : List V) (Z : V → Cell V K) (price : U → ℤ) (α : ℤ) := do
  let g ← physical v a e φ l Z
  let f ← probe a price α g
  Pulse.join g f

variable (br : Branch P (Isle.inside C) h q M l₀ φ x L)
    (sc : Span (Isle.inside C) e) (head : e k = h) (tp : Types l C x.m)
    (d₀ : Range γ H C x.m X Z) (rd : Badge.Ready P (Isle.inside C) x L X)
include br sc rd

include tp d₀ in
theorem physical_ok (v : Axis V) (a : Axis U) :
    (physical v a e φ l Z).Ensures (· = X.transform.submatrix e e *ᵥ (φ ∘ e))
      (18+v.len*16+(20+fee γ H)*C.card) := by
  have g := visit_group (o:=fun i => (Z i).matrix) br.low tp rd
    (β:=fee γ H) (fun _ p => (d₀ _ p).matrix) φ
  unfold physical
  apply Ensures.mono
  · apply Pulse.fixed (project_ok ..).1 (project_ok ..).2
    apply Pulse.fixed (show (tab v (Pulse.read φ)).val = φ from rfl)
      (tab_le v (n:=3) fun _ => le_rfl)
    apply g.then_do
    intro y p
    exact (gather_ok a e y).post fun _ w => w.trans (funext ((Paint.localize sc (inZone rd.contained)).mp p).1)
  rw [length a sc];ring_nf;omega

include head in
theorem probe_ok (a : Axis U) :
    (probe a (X.price ∘ e) (x.q h) (X.transform.submatrix e e *ᵥ (φ ∘ e))).Ensures
      (· = X.probe x e k φ) (4+a.len*17) := by
  refine ⟨funext fun i => ?_,probe_le ..⟩
  simp [Info.probe,rd.functional br.low sc br head,probe,tab_val,Pulse.read,intEq,test_val]

include head tp d₀ in
theorem column_ok (v : Axis V) (a : Axis U) :
    (column v a e φ l Z (X.price ∘ e) (x.q h)).Ensures
      (· = (X.transform.submatrix e e *ᵥ (φ ∘ e),X.probe x e k φ))
      (28+v.len*16+(37+fee γ H)*C.card) := by
  unfold column
  apply Ensures.mono
  · apply Pulse.fixed (physical_ok br sc tp d₀ rd v a).1 (physical_ok br sc tp d₀ rd v a).2
    apply Pulse.fixed (probe_ok br sc head rd a).1 (probe_ok br sc head rd a).2
    exact (show (Pulse.join _ _).Ensures _ 4 from ⟨rfl,le_rfl⟩)
  rw [length a sc];ring_nf;omega

end
end FastLDMI.Global.Spoke
