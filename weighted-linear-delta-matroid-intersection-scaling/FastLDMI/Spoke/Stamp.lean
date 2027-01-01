import FastLDMI.Spoke.Cell

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

open Tick
variable [DecidableEq K]

/-- Unchanged arrays are shared. Each overwrite consumes its input. -/
def patch (s : State V K) (i : V) (c : K) (x : Ledger V) : Pulse (State V K) := do
  let t ← Pulse.ref s.tag
  let k ← Pulse.ref s.kind
  let b ← Pulse.read t i
  let n ← Pulse.plus s.last 1
  let u ← Pulse.put s.stamp i n
  let v ← Pulse.put s.side i b
  let w ← Pulse.put s.coeff i c
  let a ← Pulse.fst x
  let y ← Pulse.snd x
  let z ← Pulse.join (t,k) (u,v)
  let m ← Pulse.join (w,a) (y,n)
  Pulse.ref ⟨z.1.1,z.1.2,z.2.1,z.2.2,m.1.1,m.1.2,m.2.1,m.2.2⟩

theorem patch_val (D : Data V K) :
    (patch s i (s.ratio D i) ((s.commit D i).seen,(s.commit D i).first)).val = s.commit D i := by
  simp only [patch,Pulse.bind_val,Pulse.ref_val,Pulse.join,Pulse.put,Pulse.fst,Pulse.snd,
    Pulse.read,Pulse.plus]
  suffices h : ∀ {A : Type} (p : V → A) (u : A),
      Function.update p i u = fun j => if j = i then u else p j by
    simp only [h];rfl
  intro A p u;ext j;by_cases e : j = i
  · subst j; simp
  simp [e]

def save (d : Axis V) (D : Data V K) (s : State V K) (i : V) (c : K)
    (l : List V) : Tick (State V K) := do
  let x ← putAll d D s i l
  pulse (patch s i c x)

theorem save_le (d : Axis V) (c : K) :
    (save d D s i c l).time ≤ 1200*(l.length+1) := by
  have g : ∀ x : Ledger V, (pulse (patch s i c x)).time ≤ 70 := fun _ => by
    simp [pulse,patch,Pulse.join,Pulse.fst,Pulse.snd,Pulse.plus,Pulse.read,Pulse.put]
  have t := each_le (p := mark d D s i) (fun x j => mark_le _ _ _ _) (s.seen,s.first) l
  rw [save,bind_time]
  specialize g (putAll d D s i l).val
  unfold putAll at *
  omega

theorem save_eq (d : Axis V) (z : ∀ j, j ∉ l →
    (s.commit D i).seen j = s.seen j ∧ (s.commit D i).first j = s.first j) :
    (save d D s i (s.ratio D i) l).val = s.commit D i := by
  rw [save,bind_val,putAll_eq d z]
  exact patch_val (s := s) (i := i) D


end
end FastLDMI.Spoke
