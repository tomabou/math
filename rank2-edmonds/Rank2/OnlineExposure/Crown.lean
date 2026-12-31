import Rank2.OnlineExposure.Turn

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device Audit
open Internal.Bridge (frames)
open Audit.Play (Recorded Directed)
open Rank2.Prime (Edge)
open Rank2.Forest
open Audit.Play (BasinInfo CrownInfo phaseTwo)
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}
variable {G : Roads m} {P Q : Claim m} {R : Request m} {hd : 6 ≤ d}
  {X Y : Set (Fin m)} {x y r t o : Fin m} {p : Grow.Parent m} {α β : MaskBits m}
  {f : Gear d m (frames m)}
variable {u' v l' z : Fin m} {B₀ : Basin x y r}


namespace Program
variable {tr : Travel d m (frames m)} {go : Extended m → Script d m (frames m)}
  {B₁ : Crown x y r}

def Later (B : Crown x y r) (net : Grow.Parent m) (f : Gear d m (frames m)) (G : Roads m)
    (i b : ℕ) (go : Extended m → Script d m (frames m)) :=
  ∀ (D : Crown x y r) (a : CrownInfo D), B.X.ncard < D.X.ncard →
    a.net.parent = net → ∀ α, carrier α = D.X →
    Wins f G i b D.top (go (a.tree.parent,α))

theorem Wins.adjoin (a : CrownInfo B₁) (hX : carrier α = B₁.X)
    (hu : u' ∈ B₁.X) (ht : t ∉ B₁.X) (hr : t ≠ r)
    (hb : LeadsTo P B₁.top) (hf : ∀ {K : Type} [Field K] {W : Cells m K},
      P K W → Fork W u' t r) (hk : Later B₁ a.net.parent f G i b go) :
    Wins f G i (m+b) P (Search.graft a.tree.parent α u' t go) := by
  apply Wins.graft a.tree hX hu ht
  intro D e hj β hβ
  refine Wins.infer (fun e => Crown.Holds.extend (hb e) hr.symm D hj (hf e))
    (hk (B₁.extend hr.symm D) ⟨e,a.net⟩ ?_ rfl β hβ)
  change B₁.X.ncard < (insert t B₁.X).ncard
  rw [Set.ncard_insert_of_notMem ht]
  omega

def addOne (k : ℕ) (hd : 6 ≤ d) (tree : Grow.Parent m) (α : MaskBits m)
    (v u r t : Fin m) : Ticket d m k (Extended m) :=
  fun go => branch d k (.large v t)
    (fun _ => check k (Trio v t r) hd (fun _ => Search.graft tree α v t go))
    (fun _ => Search.graft tree α u t go)

theorem Wins.addOne (a : CrownInfo B₁) (hX : carrier α = B₁.X)
    (hv : v ∈ B₁.X) (hu : u' ∈ B₁.X) (ht : t ∉ B₁.X) (hr : t ≠ r)
    (hk : Later B₁ a.net.parent f G i b go) :
    Wins f G i (1+(1+(m+b))) (add B₁.top (alternatives v u' r t))
      (Program.addOne (frames m) hd a.tree.parent α v u' r t go) := by
  apply Wins.testLarge
  · apply Wins.check
    refine Wins.adjoin a hX hv ht hr (fun e => e.1.1.1) ?_ hk
    intro K _ W e
    have he := e.1.1.1.adjacent _ hv
    have ht : Edge W t r := Or.elim e.1.1.2 (fun f => f.right) (fun f => f.right)
    exact fork_iff.mp (Good.fork e.2 (x := 0) (u := 1) (r := 2) he ht e.1.2)
  exact Wins.pay (by omega) (Wins.adjoin a hX hu ht hr (fun e => e.1.1)
    (fun e => Or.resolve_left e.1.2 (fun f => e.2 f.large)) hk)

def progressed (tr : Travel d m k) (i : ℕ) (hd : 6 ≤ d) (a : Lanes.Data m) (α : MaskBits m)
    (v u t : Fin m) : Ticket d m k (Extended m) :=
  fun go =>
    let extend := fun _ : Unit => addOne k hd a.tree α v u a.r t go
    let swap := fun _ : Unit => turn tr i hd a.roads v u a.r t
    branch d k (.edge v t)
      (fun _ => branch d k (.edge u t) extend swap)
      (fun _ => branch d k (.edge u t) swap extend)

theorem Wins.progressed (htr : Travels f tr) (s : Recorded G o) (a : CrownInfo B₁)
    (hX : carrier α = B₁.X) (he : (v,u') ∈ B₁.tree.arcs)
    (ht : t ∉ B₁.X) (hr : t ≠ r) (hi : i ≤ m) (hb : phaseTwo m ≤ b)
    (hk : Later B₁ a.net.parent f G i b go) :
    Wins f G i (1+(1+(1+(1+(m+b))))) (add B₁.top (progress v u' r t))
      (Program.progressed tr i hd ⟨x,y,r,s.parent,a.net.parent,a.tree.parent⟩ α v u' t go) := by
  have ha := Wins.addOne (hd:=hd) a hX (B₁.tree.inside he)
    (B₁.tree.inside (B₁.tree.symm he)) ht hr hk
  have hz := Wins.pay (show phaseTwo m ≤ 1+(1+(m+b)) by omega)
    (Wins.turn (hd:=hd) htr s v u' r t hi)
  simp only [Program.progressed]
  apply Wins.testEdge
  · apply Wins.testEdge
    · exact Wins.infer (fun e => ⟨e.1.1.1, Or.resolve_left e.1.1.2 (fun d =>
        d.elim (fun a => a.2 e.2) (fun a => a.2 e.1.2))⟩) ha
    exact Wins.infer (fun e => ⟨e.1.1.1.linked he,.inl ⟨e.1.2,e.2⟩⟩) hz
  apply Wins.testEdge
  · exact Wins.infer (fun e => ⟨e.1.1.1.linked he,.inr ⟨e.2,e.1.2⟩⟩) hz
  exact Wins.infer (fun e => ⟨e.1.1.1, Or.resolve_left e.1.1.2 (fun d =>
    d.elim (fun a => e.1.2 a.1) (fun a => e.2 a.1))⟩) ha

def advance (tr : Travel d m k) (i : ℕ) (hd : 6 ≤ d) (a : Lanes.Data m) (α : MaskBits m)
    (v u t l : Fin m) : Ticket d m k (Extended m) :=
  fun go => tr i a (StepOne v u a.r t l) (fun _ => progressed tr (i+1) hd a α v u t go)

theorem Wins.advance (htr : Travels f tr) (s : Recorded G o) (a : CrownInfo B₁)
    (hX : carrier α = B₁.X) (he : (v,u') ∈ B₁.tree.arcs)
    (ht : t ∉ B₁.X) (hr : t ≠ r) (h₀ : LeadsTo P B₁.top)
    (hn : LeadsTo P (bad v r u' t)) (hf : LeadsTo P (fits v r u' l'))
    (hl : LeadsTo P (edge t l')) (hi : i < m)
    (hb : phaseTwo m ≤ b) (hk : Later B₁ a.net.parent f G (i+1) b go) :
    Wins f G i (m+(1+(1+(1+(1+(m+b)))))) P
      (Program.advance tr i hd ⟨x,y,r,s.parent,a.net.parent,a.tree.parent⟩ α v u' t l' go) := by
  refine htr (Lanes.crown s B₁ a.tree a.net) (by omega) ?_
    (Wins.progressed htr s a hX he ht hr hi hb hk)
  exact fun e hs hh => ⟨Crown.Holds.keep (h₀ e) hs,hh.five ((h₀ e).linked he) (hn e)
    (hf e) (hl e)⟩


end Program

end Rank2.OnlineExposure
