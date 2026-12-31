import Rank2.OnlineExposure.Graft
import Rank2.OnlineExposure.Network
import Rank2.Internal.AuditCrown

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

/-- Numerical slide service shared by both searches. -/
abbrev Travel (d m k : ℕ) :=
  ℕ → Lanes.Data m → (Fin 6 → Fin m) → (Unit → Script d m k) → Script d m k

def Travels (a : Gear d m k) (tr : Travel d m k) :=
  ∀ {G : Roads m} {P Q : Claim m} {S : Schedule m} {e : Lanes.Data m}
    {σ : Fin 6 → Fin m} {i n : ℕ} {go : Unit → Script d m k},
    Lanes.Covers e G S → i < 2*m →
    (∀ {K : Type} [Field K] {W Z : Cells m K}, P K W → Saved S W Z → Shift σ W Z → Q K Z) →
    Wins a G (i+1) n Q (go ()) → Wins a G i (m+n) P (tr i e σ go)

variable {tr : Travel d m (frames m)} {go : Extended m → Script d m (frames m)}

def breach (k : ℕ) (hd : 6 ≤ d) (x y r v t : Fin m) : Script d m k :=
  each k hd (fun i => Trio y i t) (fun _ =>
    check k (StepOne x v r t y) hd (fun _ => finish k hd x y r))

theorem Wins.breach (B : Basin x y r) (hu : v ∈ B.X) (ht : t ∉ B.X)
    (hb : LeadsTo P B.top) (hg : LeadsTo P (gain x r v t)) (he : LeadsTo P (edge y t)) :
    Wins f G i (m+(1+b)) P (Program.breach (frames m) hd x y r v t) := by
  apply Wins.each
  apply Wins.check
  apply Wins.finish
  intro K _ W hh
  have h₀ := hb hh.1.1
  have hf := h₀.pivot
  have h₁ := he hh.1.1
  have h₂ := hg hh.1.1
  refine .inr ⟨hf.left,hf.right,hf.large,hf.small,B.X,h₀.live.spread,
    B.first,B.avoids,B.outside,?_,v,hu,t,ht,h₁,at_violation hh.2 hf
    (h₀.large _ hu) h₂.2 h₁ h₂.1⟩
  intro u hu
  exact Good.absent (hh.1.2 u) (x := 0) (u := 1) (h₀.large _ hu)

def After (B : Basin x y r) (net : Grow.Parent m) (f : Gear d m (frames m)) (G : Roads m)
    (i b : ℕ) (go : Extended m → Script d m (frames m)) :=
  ∀ (D : Basin x y r) (a : BasinInfo D), B.X.ncard < D.X.ncard →
    a.net.parent = net → ∀ α, carrier α = D.X →
    Wins f G i b D.top (go (a.tree.parent,α))

def expand (k : ℕ) (hd : 6 ≤ d) (tree : Grow.Parent m) (α : MaskBits m)
    (v y t : Fin m) : Ticket d m k (Extended m) :=
  fun go => check k (Trio v y t) hd (fun _ => Search.graft tree α v t go)

theorem Wins.expand (a : BasinInfo B₀) (hX : carrier α = B₀.X) (hu : v ∈ B₀.X) (ht : t ∉ B₀.X)
    (hb : LeadsTo P B₀.top) (he : LeadsTo P (edge v t)) (hn : LeadsTo P (neg (edge y t)))
    (hk : After B₀ a.net.parent f G i b go) :
    Wins f G i (1+(m+b)) P (Program.expand (frames m) hd a.tree.parent α v y t go) := by
  apply Wins.check
  by_cases e : y = t
  · subst t
    exact Wins.impossible (fun hh =>
      Good.absent hh.2 (x := 1) (u := 0) ((hb hh.1).large _ hu)
        (Good.reverse hh.2 (i := 0) (j := 1) (he hh.1)))
  by_cases e' : r = t
  · subst t
    exact Wins.impossible (fun hh => hn hh.1 (hb hh.1).pivot.right)
  apply Wins.graft a.tree hX hu ht
  intro D s hj β hβ
  refine Wins.infer ?_ (hk (B₀.extend e e' D) ⟨s,a.net⟩ ?_ rfl β hβ)
  · exact fun hh => Basin.Holds.extend (hb hh.1) e e' D hu hj (he hh.1) (hn hh.1) hh.2
  change B₀.X.ncard < (insert t B₀.X).ncard
  rw [Set.ncard_insert_of_notMem ht]
  omega

def contact (k : ℕ) (hd : 6 ≤ d) (a : Lanes.Data m) (α : MaskBits m)
    (v t : Fin m) : Ticket d m k (Extended m) :=
  fun go => branch d k (.edge a.y t)
    (fun _ => breach k hd a.x a.y a.r v t)
    (fun _ => branch d k (.edge v t)
      (fun _ => expand k hd a.tree α v a.y t go)
      (fun _ => expand k hd a.tree α a.x a.y t go))

theorem Wins.contact (s : Grow.Parent m) (a : BasinInfo B₀)
    (hX : carrier α = B₀.X) (hu : v ∈ B₀.X) (ht : t ∉ B₀.X)
    (hk : After B₀ a.net.parent f G i b go) :
    Wins f G i (1+(1+(1+(m+b)))) (add B₀.top (gain x r v t))
      (Program.contact (frames m) hd ⟨x,y,r,s,a.net.parent,a.tree.parent⟩ α v t go) := by
  apply Wins.testEdge
  · exact Wins.pay (n := m+(1+b)) (by omega)
      (Wins.breach B₀ hu ht (fun e => e.1.1) (fun e => e.1.2) (fun e => e.2))
  apply Wins.testEdge
  · exact Wins.expand a hX hu ht (fun e => e.1.1.1) (fun e => e.2) (fun e => e.1.2) hk
  exact Wins.expand a hX B₀.first ht (fun e => e.1.1.1)
    (fun e => (Or.resolve_left e.1.1.2.1 e.2).2) (fun e => e.1.2) hk

def touch (tr : Travel d m k) (i : ℕ) (hd : 6 ≤ d) (a : Lanes.Data m) (α : MaskBits m)
    (v t z l : Fin m) : Ticket d m k (Extended m) :=
  fun go => tr i a (StepTwo a.x a.r v t z l) (fun _ => contact k hd a α v t go)

theorem Wins.touch (htr : Travels f tr) (s : Recorded G o) (a : BasinInfo B₀)
    (hX : carrier α = B₀.X) (hu : v ∈ B₀.X) (ht : t ∉ B₀.X)
    (z l : Fin m) (hi : i < 2*m) (hk : After B₀ a.net.parent f G (i+1) b go) :
    Wins f G i (m+(1+(1+(1+(m+b))))) (add B₀.top (corner x r v t z l))
      (Program.touch tr i hd ⟨x,y,r,s.parent,a.net.parent,a.tree.parent⟩ α v t z l go) := by
  refine htr (Lanes.basin s B₀ a.tree a.net) hi ?_ (Wins.contact s.parent a hX hu ht hk)
  exact fun e hs hh => ⟨Basin.Holds.keep e.1 hs,hh.six e.1.pivot.left e.2⟩


end Program

end Rank2.OnlineExposure
