import NR15.Root.HighAdvance

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glow
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge
variable {F U H : Type} [Field F] [DecidableEq F] {n p r e v : ℕ} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {d : Gap (Fin n)}
  {z : Depot F} {s : Search.Labels} {a : Mem ℕ}
  {L : Prices r e} {A : Mat F r p} {w : Fin p → ℤ} {B : Selection p} {S : Selection r}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {G : Locations r e v} {u : Fin v → ℕ}
  {live : Mem Bool} {strength names : Mem ℕ}


open NR53.Phys.Uncut
def showPanel (z : Depot F) (K : Grid F) (i j : ℕ) :=
  if z.1.1.1.2.1 i = z.1.1.1.2.1 j then 0 else K (i+1) (j+1)
def panel (z : Depot F) (K : Grid F) :=
  tab (fun _ => 0) (Window.rows z) (fun i => tab 0 (Window.axes z) (showPanel z K i))
def full (z : Depot F) (K : Grid F) : Depot F :=
  ((((z.1.1.1.1,z.1.1.1.2.1,panel z K,z.1.1.1.2.2.2),z.1.1.2),z.1.2),z.2)

variable {K : Grid F}
variable (c : Chart A w B S L z R P f m g) (q : Window.Stored z K)
include c q

theorem shown (i j : Fin n) (h : i.val < Window.rows z) :
    panel z K i.val j.val = z.1.1.1.2.2.1 i.val j.val := by
  have e : Window.axes z = n := c.length
  have a := q.grid
  rw [Window.Displays,e] at a
  obtain ⟨A',r',C',M',v,t⟩ := a
  rw [(printed c.stack.root.data).1,(printed c.stack.root.data).2] at v
  rw [panel,tab_in _ _ h,e,tab_in _ _ j.isLt]
  exact Uncut.visible c.stack v
    ⟨fun i => (t.source i).trans (c.stack.root.data.input i),t.value⟩ i j h

theorem edge (i j : Fin n) :
    Front.edge (full z K).1.1.1 i.val j.val = D.B i j := by
  rw [← c.stack.root.data.mat]
  change Front.edge (full z K).1.1.1 i.val j.val = Front.edge z.1.1.1 i.val j.val
  by_cases h : i.val < z.1.1.1.1.2
  · simp [Front.edge,full,h,shown c q i j h]
  by_cases h₀ : j.val < z.1.1.1.1.2
  · simp [Front.edge,full,h,h₀,shown c q j i h₀]
  simp [Front.edge,full,h,h₀]

theorem drawn : InputOK R (full z K).1.1.1 := by
  have x := c.stack.root.data
  exact ⟨x.length,x.bound,x.hub,edge c q,x.input,x.color,x.mono⟩

theorem shown_gap (l : Respects d (start z 0)) :
    Respects d (start (full z K) 0) := by
  refine ⟨l.same,?_⟩
  intro i j h
  apply l.edge i j
  rw [(printed c.stack.root.data).2,←edge c q i j];exact h

end Glow
end NR15.Root.High
