import Rank2.Internal.AuditTurn

/-! Growth of the connected family of forks. The two possible
attachments select an actual parent entry. The new state preserves
the same directed forest. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Play
open Internal Internal.Cut Expose Expose.Play Expose.Device
open Internal.Bridge (frames)
open Rank2.Prime (Edge)
open scoped Classical

variable {m d n b i : ℕ} {x y r t u v l o : Fin m} {G : Roads m}
    {f : Gear d m (frames m)} {P : Claim m}

structure CrownInfo (B : Crown x y r) where
  tree : Recorded B.tree x
  net : Directed B.net

def Later (B : Crown x y r) (f : Gear d m (frames m)) (G : Roads m) (i b : ℕ) :=
  ∀ D : Crown x y r, CrownInfo D → B.X.ncard < D.X.ncard → game f G i b D.top

variable {B : Crown x y r}

theorem adjoin (a : CrownInfo B) (hu : u ∈ B.X) (ht : t ∉ B.X) (hr : t ≠ r)
    (hb : LeadsTo P B.top) (hf : ∀ {K : Type} [Field K] {W : Cells m K},
      P K W → Fork W u t r) (hk : Later B f G i b) :
    game f G i (m+b) P := by
  apply graft a.tree hu ht
  intro D e hj
  refine (rules f G).infer (fun e => Crown.Holds.extend (hb e) hr.symm D hj (hf e))
    (hk (B.extend hr.symm D) ⟨e,a.net⟩ ?_)
  change B.X.ncard < (insert t B.X).ncard
  rw [Set.ncard_insert_of_notMem ht]
  omega

theorem addOne (a : CrownInfo B) (hv : v ∈ B.X) (hu : u ∈ B.X)
    (ht : t ∉ B.X) (hr : t ≠ r) (hk : Later B f G i b) :
    game f G i (1+(1+(m+b))) (add B.top (alternatives v u r t)) := by
  have h := rules f G
  apply h.testLarge v t
  · apply h.check (Trio v t r)
    refine adjoin a hv ht hr (fun e => e.1.1.1) ?_ hk
    intro K _ W e
    have he := e.1.1.1.adjacent _ hv
    have ht : Edge W t r := Or.elim e.1.1.2 (fun f => f.right) (fun f => f.right)
    exact fork_iff.mp (Good.fork e.2 (x := 0) (u := 1) (r := 2) he ht e.1.2)
  exact h.pay (by omega) (adjoin a hu ht hr (fun e => e.1.1)
    (fun e => Or.resolve_left e.1.2 (fun f => e.2 f.large)) hk)

theorem progressed (s : Recorded G o) (a : CrownInfo B) (he : (v,u) ∈ B.tree.arcs)
    (ht : t ∉ B.X) (hr : t ≠ r) (hi : i ≤ m) (hb : phaseTwo m ≤ b)
    (hk : Later B f G i b) :
    game f G i (1+(1+(1+(1+(m+b))))) (add B.top (progress v u r t)) := by
  have h := rules f G
  have ha := addOne a (B.tree.inside he) (B.tree.inside (B.tree.symm he)) ht hr hk
  have hz := h.pay (show phaseTwo m ≤ 1+(1+(m+b)) by omega) (turn s v u r t hi)
  apply h.testEdge v t
  · apply h.testEdge u t
    · exact h.infer (fun e => ⟨e.1.1.1, Or.resolve_left e.1.1.2 (fun d =>
        d.elim (fun a => a.2 e.2) (fun a => a.2 e.1.2))⟩) ha
    exact h.infer (fun e => ⟨e.1.1.1.linked he,.inl ⟨e.1.2,e.2⟩⟩) hz
  apply h.testEdge u t
  · exact h.infer (fun e => ⟨e.1.1.1.linked he,.inr ⟨e.2,e.1.2⟩⟩) hz
  exact h.infer (fun e => ⟨e.1.1.1, Or.resolve_left e.1.1.2 (fun d =>
    d.elim (fun a => e.1.2 a.1) (fun a => e.2 a.1))⟩) ha

theorem advance (s : Recorded G o) (a : CrownInfo B) (he : (v,u) ∈ B.tree.arcs)
    (ht : t ∉ B.X) (hr : t ≠ r) (h₀ : LeadsTo P B.top)
    (hn : LeadsTo P (bad v r u t)) (hf : LeadsTo P (fits v r u l))
    (hl : LeadsTo P (edge t l)) (hi : i < m)
    (hb : phaseTwo m ≤ b) (hk : Later B f G (i+1) b) :
    game f G i (m+(1+(1+(1+(1+(m+b)))))) P := by
  refine (Lanes.crown s B a.tree a.net).move (StepOne v u r t l) (by omega) ?_
    (progressed s a he ht hr hi hb hk)
  exact fun e hs hh => ⟨Crown.Holds.keep (h₀ e) hs,hh.five ((h₀ e).linked he) (hn e)
    (hf e) (hl e)⟩

end Rank2.Audit.Play
