import NR53.TwinBook

/-! A live-neighbor table gives one constant-time test per duplicate row. A copied row uses the representative's physical address. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

open UMP.Shell.TreeTransfer.Twins
variable {P Q C : Type}

namespace Roster
def step (z : (Mem Bool × Stream) × Quad × Register) :=
  if z.1.1 z.2.1.2.2 then store z.2.2 z.2.1.2.1 (true,z.2.1) else z.2.2

theorem fixed_step : Fixed F step := by
  let u := Fixed.var (F := F) (X := (Mem Bool × Stream) × Quad × Register)
  let e := u.snd.fst
  exact (u.fst.fst.get e.snd.snd).branch
    (u.snd.snd.put e.snd.fst ((Fixed.bit true).pair e)) u.snd.snd

theorem paid : Paid F raw finish cost := by
  have b (i : Roster) : 1 ≤ 2*i.cost := by linarith [low i]
  have h (i : Roster) : i.cost ≤ 2*i.cost := by linarith [low i]
  apply Paid.grow (T := fun i => 2*cost i) _ 2 (by simp)
  apply Reel.linear (l := fun i => oriented i.l) (r := table)
    (f := fun i => code i.c i.q) (d := fun _ => emptyQuad) b
    (fun i => by rw [oriented_length];unfold cost;push_cast;linarith) (both.mono h)
  · apply (((Fixed.bit false).pair fixed_emptyQuad).empty.paid _ b).congr
    intro i
    simp [table,Twins.register,option]
  · apply (fixed_step.paid _ (fun _ => le_rfl)).congr
    intro j
    rw [update]
    rfl
end Roster

structure Clones where
  C : Type
  P : Type
  Q : Type
  [de : DecidableEq Q]
  g : Groups P Q
  c : C → ℕ
  p : P → ℕ
  inj : Function.Injective p
  active : Q → Bool
  marks : Mem Bool
  entry : ∀ x, marks (p (g.rep x)) = active x
  key : Mem ℕ
  get : ∀ i, key (p i) = p (g.rep (g.key i))
  l : List (Edge C Q)
  extra : List P

attribute [instance] Clones.de

namespace Clones
variable (s : Clones)
def r : Roster := ⟨s.Q,s.C,s.c,s.p ∘ s.g.rep,s.inj.comp s.g.exactKey.injective,
  s.active,s.marks,s.entry,s.l⟩

def spoke (i : s.P) :=
  (Twins.register s.active (oriented s.l) (s.g.key i)).map (spokeAt s.g.rep i)
def rest := s.extra.filterMap s.spoke
def first := s.l.map (move s.g.rep)
def result := book s.c s.p (expand s.g s.active s.extra s.l)

def cost : ℝ := (s.l.length:ℝ) + s.extra.length + 1
def raw := (s.r.raw,s.key,Reel.image 0 s.p s.extra)
def source := (s.r.finish,s.key,Reel.image 0 s.p s.extra)

theorem low : Budget cost := fun _ => by simp [cost];positivity

theorem eq : book s.c s.p s.first = s.r.raw.2 := by
  unfold book first
  rw [remap]
  rfl

theorem entryAt (i : s.P) :
    s.r.finish (s.key (s.p i)) = option emptyQuad (code s.c (s.p ∘ s.g.rep))
      (Twins.register s.active (oriented s.l) (s.g.key i)) := by
  rw [s.get]
  exact s.r.lookup (s.g.key i)
end Clones

end NR53.Transfer
