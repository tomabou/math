import FastLDMI.TS2.Sequence.Forest

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Sequence

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C S : Finset V} {D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin n}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

open Small Isle Moves
variable {Q R : Queue a K}

theorem Valid.leaf (a₀ : o.Valid mode a E) (g : Grid D d γ)
    (t : Leaf.Place (inside C) d e ρ k h) (w : Leaf.Form P (inside C) h q L)
    (u : Alt P.mat) (b : Honest P) :
    Valid o mode E d γ P C h q L [sprout ρ k] := by
  constructor
  · rw [Clock.mass_cons,Clock.mass_nil,add_zero,leaf_load]
    exact Ledger.leaf (card_pos.mpr ⟨_,t.span.mem k⟩)
  intro z h
  obtain ⟨y,r,s,j⟩ := Moves.atom a₀ t g h w u b
  exact ⟨y,r,s,Moves.cons j (.nil _ _)⟩

theorem Valid.parent (a₀ : o.Valid mode a E) (g : Grid D d γ)
    {r : Loom.Proposal a} (t : Loom.Verified d C x h r)
    (c : Arbor.Branch P (inside C) h q M l φ x L)
    (u : Alt P.mat) (b : Honest P)
    (w : Forest o mode E d γ P C x L (sons C x.m) Q) :
    Valid o mode E d γ P C h q M (Q++[Moves.fork r.plan d x h φ]) := by
  obtain ⟨e,v,p,j,y⟩ := t
  constructor
  · rw [Clock.mass_append,Clock.mass_cons,Clock.mass_nil,add_zero,fork_load]
    have r₀ := Ledger.amortize c j y
    unfold Ledger.charge at r₀
    have a₁ := w.mass
    omega
  intro z h
  obtain ⟨z',k,s,r₀⟩ := w.whole c.low h
  obtain ⟨z'',k',s',r₁⟩ := Moves.node (e:=e) (p:=r.plan) a₀
    ⟨g.span,v,p,g.model z',s,s.total c v p.root u b (p.frame _)⟩ g c u b
  exact ⟨z'',k.trans k',s',Moves.append r₀ (Moves.cons r₁ (.nil _ _))⟩

end Sequence

end
end FastLDMI.TS2
