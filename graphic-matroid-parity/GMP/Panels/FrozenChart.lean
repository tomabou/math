import GMP.Time.Search.Frozen
import GMP.Time.Search.Miss
import GMP.Shell.Layout
import UMP.HIWallHeight

/-!
# The chart between two completed rounds

The search immediately preceding a successful round supplies the
visible rectangles, all stored paths and all memberships used for
registering panel rows. Its top-level cuts have strictly positive
weight. The final successful round can introduce zero-weight cuts.
-/

namespace GMP.Panels

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI

variable {n m : ℕ}

/-- Proof data attached to the particular checked snapshot. -/
structure FrozenChart (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (t : State (Node n m) Bit) (k : ℕ) (a : Frozen.Archive)
    extends Frozen.Snapshot G s t k a where
  done : (Reverse.execute G.matrix s (2*m+n) k).1 = .done t
  past : Cuts.Family.Past t k
  facts : (config G.matrix s).Facts k t
  stamps : (config G.matrix s).Marked
    (Reverse.originals (Reverse.embed m n (2*m+n+1))) t
  feasible : ((config G.matrix s).frozen t k).Feasible t.A

namespace FrozenChart

open GMP.Search.Names UMP.HI.Config

variable {k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}

theorem assemble (snap : Frozen.Snapshot G s t k a)
    (done : (Reverse.execute G.matrix s (2*m+n) k).1 = .done t) :
    Nonempty (FrozenChart G s t k a) := by
  obtain ⟨P,tree,ids,init⟩ := Reverse.input_tracking snap.hs (Nat.le_add_right _ _)
  obtain ⟨h,_⟩ := UMP.Certified.table_spec snap.hs
  have eq := (Reverse.metered_input snap.hs (Nat.le_add_right _ n) k).1.symm.trans done
  rw [Reverse.chartAt_eq h] at init eq
  have supp := Reverse.support_padded (N := 2*m+n) h
  exact ⟨⟨snap,done,Cuts.Family.completed tree init supp eq,(tree.stop init supp eq).2.1,
    tree.stamped ids init supp eq,(tree.feasible init supp eq).2.2⟩⟩

variable (h : FrozenChart G s t k a)

def Outer (i : ℕ) := h.family.keep k i ∧ h.family.outer k i

def level (_h : FrozenChart G s t k a) (z : Node n m) := (Frozen.atName a.positions z).level

def base (i : ℕ) := h.level (h.family.row i).tip

def bud (i : ℕ) := (h.family.row i).bud

def owner (_h : FrozenChart G s t k a) (z : Node n m) := (Frozen.atName a.positions z).shell

def members (i : ℕ) := (h.family.row i).members

include h

theorem labelled {x : Node n m} (lab : t.labeled x = true) :
    h.level x = (config G.matrix s).height t x := by
  rw [level,h.positions.level]
  change (Model.Status.price k ((config G.matrix s).status t x)).toNat = _
  simp [Config.status,lab,Model.Status.price]

omit h in
theorem real_mem (p : Fin m) :
    ((.inl (p,false),.inl (p,true)) : Node n m × Node n m) ∈
      Reverse.originals (Reverse.embed m n (2*m+n+1)) :=
  Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩

theorem whole {i : ℕ} (hi : i < h.family.size) (p : Fin m) :
    Sum.inl (p,false) ∈ h.members i ↔ Sum.inl (p,true) ∈ h.members i :=
  h.stamps.complete _ (h.frame.date.member hi) _ (real_mem p)

theorem range {i : ℕ} (hi : i < h.family.size) {x : Node n m} (mx : x ∈ h.members i) :
    h.base i ≤ (h.family.row i).round ∧ h.base i ≤ h.level x ∧
      h.level x + h.base i ≤ 2*(h.family.row i).round+1 := by
  obtain ⟨_,tr⟩ := h.ok.1.2.2.2
  have w := (WallHeight.trace (Reverse.setup_bank (Nat.le_add_right _ _))
    (fun y hy => (Reverse.setup_lines.distinct y hy).symm) Reverse.setup_lines.inv
    (Reverse.input_stage h.hs (2*m+n)) tr).1
  obtain ⟨eq,pair,tp,off⟩ := h.frame.date.records _ hi
  have m := h.frame.date.member hi
  rw [base,h.labelled (h.frame.date.labeled hi),h.labelled (h.frame.date.covered _ m _ mx),eq]
  exact w _ m _ pair tp off _ mx

end FrozenChart
end GMP.Panels
