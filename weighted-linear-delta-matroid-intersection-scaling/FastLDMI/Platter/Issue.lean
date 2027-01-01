import FastLDMI.Platter.Desk

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L A : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {H D : Finset V}
    {Y Y₀ W : Badge.Info V K} {z : V → Spoke.Cell V K}
    {N M R γ b c t n f g w a₀ : ℕ} {ε : ℝ} {useTies : Bool}
    {p : MM.Bank} {q : Arithmetic ε} {r : V ≃ Fin n}
    {e : Fin b → V} {idx : V → Fin b} {v : Axis V} {l : List V}
variable {y y' : State V K} {a : Record (Fin b) K}
variable {d : Plan ε V K} {π : V ≃ Fin d.axis.len}
    {s : Scene d M γ f t c g w P X L Y₀ z}

def issue (d : Plan ε V K) (mate : V → V) (X : Store V K)
    (e : Fin b → V) (idx : V → Fin b) (h : V) := do
  let i ← Pulse.read idx h
  let x ← ref X.nodes
  let v ← Pulse.read x h
  let l ← Pulse.join v e
  let j ← Pulse.join i l
  let l' ← Pulse.join h j
  let j' ← Pulse.join mate l'
  call (d.desk.process b) (d.desk.det b) j' ⟨∅,fun _ => 0,0,fun _ => ∅⟩

structure Piece (d : Plan ε V K) (X : Store V K) (g : ℕ) (h : V) (e : Fin b → V)
    (idx : V → Fin b) : Prop where
  layout : Span (region All X.m h) e
  back : Function.LeftInverse idx e
  head : e (idx h) = h
  small : narrow d.ties d.N g b

namespace Piece
variable (u : Piece d X g h e idx)
include u

theorem fixed : X.m h = h := (congrArg X.m u.head.symm).trans (u.layout.mem (idx h)).2
theorem pos : 0 < b := (idx h).pos
theorem fits : b ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective e u.layout.inj

theorem number : b = (part univ X.m h).card := by
  have t : Span (Isle.inside (part univ X.m h)) e := by rw [members];exact u.layout
  simpa using Spoke.card t

theorem permitted : h ∉ d.high g X.m := by
  intro a
  apply (mem_filter.mp a).2
  rw [← u.number]
  exact u.small

theorem enough (s : Scene d M γ f t c g w P X L Y₀ z) : b+1 ≤ d.N := by
  have := s.room; have := u.fits;omega

theorem eligible (s : Scene d M γ f t c g w P X L Y₀ z) : Grid.Eligible d.N b w :=
  u.small.eligible u.pos (by have := u.enough s; omega) s.scale

theorem issued (s : Scene d M γ f t c g w P X L Y₀ z) (p : P.mate h ≠ h) :
    ∃ W, TS2.Glue.Done P (region All X.m h) h X.q L W ∧
      (issue d P.mate X e idx h).Ensures (· = W.read e) (40+Tied.due d.N t c b) := by
  have a := s.localSolver u.small.1 b u.small.below u.fits
  obtain ⟨w,v,_,_,_,W,r,y⟩ :=
    a.run s.alt s.honest (s.stored u.fixed) u.layout u.head (s.paired p)
  subst w
  have t := call_under (p:=d.desk.process b) (d.desk.det b) ⟨∅,fun _ => 0,0,fun _ => ∅⟩ v
  refine ⟨W,y,t.1,?_⟩
  simp only [issue,bind_time,bind_val,Pulse.read,ref_time,ref_val,Pulse.join]
  have r := t.2
  omega

end Piece

end
end FastLDMI.Platter
