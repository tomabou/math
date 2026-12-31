import Rank2.OnlineExposure.Descent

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
variable {tr : Travel d m (frames m)}
  {go same : Extended m → Script d m (frames m)} {V : Tape m}


def race (tr : Travel d m k) (i : ℕ) (hd : 6 ≤ d) (a : Lanes.Data m)
    (α : MaskBits m) (v t : Fin m) (V : Tape m) (n : ℕ) : Ticket d m k (Extended m) :=
  fun go => Search.path a.tree α v a.x (fun z =>
    descent k hd a.x a.r (tape z.2.2) V (fun w t l j => touch tr i hd a α w t l j go)
      (2*m+2) v t 0 z.1.val 0 n)

theorem Wins.race (htr : Travels f tr) (s₀ : Recorded G o) {F : Grow.Relation m}
    (a : BasinInfo B₀) (hX : carrier α = B₀.X)
    (hu : v ∈ B₀.X) (hbit : (v,t) ∈ B₀.net.arcs)
    (pt : Leg F B₀.Xᶜ t r V 0 n) (hf : n ≤ m+2)
    (hb : LeadsTo P B₀.top)
    (he : ∀ {a b}, F a b → LeadsTo P (edge a b))
    (hi : i < 2*m) (hk : After B₀ a.net.parent f G (i+1) b go) :
    Wins f G i (9*m+10+b) P
      (Program.race tr i hd ⟨x,y,r,s₀.parent,a.net.parent,a.tree.parent⟩ α v t V n go) := by
  rw [show 9*m+10+b = m+(3*(2*m+2)+1+(m+(1+(1+(1+(m+b)))))) by omega]
  apply Wins.inside a.tree hX hu
  intro z pu
  refine Wins.infer (Q:=add P (bad x r v t)) (fun e => ⟨e,((hb e).reached hbit).2⟩) ?_
  refine Wins.descent (fun e => (hb e).pivot.left)
    (fun ha => fun e => (hb e).live (B₀.tree.symm ha)) he ?_ pu pt (2*m+2) (by omega)
  exact fun _ hu _ ht k l => Wins.infer (hb.both _) (Wins.touch htr s₀ a hX hu ht k l hi hk)

def splice (tr : Travel d m k) (i : ℕ) (hd : 6 ≤ d) (a : Lanes.Data m) (α : MaskBits m)
    (v t w l : Fin m) (V : Tape m) (n : ℕ) (same : Extended m → Script d m k) : Ticket d m k (Extended m) :=
  fun go => branch d k (.edge a.y w)
    (fun _ => check k (Trio w a.y a.r) hd (fun _ =>
      race tr i hd a α v t (detour V n a.y a.r) (n+2) go))
    (fun _ => expand k hd a.tree α l a.y w same)

theorem Wins.splice (htr : Travels f tr) (s₀ : Recorded G o)
    (a : BasinInfo B₀) (hX : carrier α = B₀.X) (hu : v ∈ B₀.X)
    (hbit : (v,t) ∈ B₀.net.arcs)
    (pt : Leg (Graph G.arcs) B₀.Xᶜ t z V 0 n) (hf : n ≤ m)
    (hw : z ∉ B₀.X) (hl : l' ∈ B₀.X) (he : Graph G.arcs z l')
    (hi : i < 2*m) (hk : After B₀ a.net.parent f G (i+1) b go)
    (hk' : After B₀ a.net.parent f G i b same) :
    Wins f G i (1+(1+(9*m+10+b))) (add B₀.top (Expose.Play.known G))
      (Program.splice tr i hd ⟨x,y,r,s₀.parent,a.net.parent,a.tree.parent⟩ α v t z l' V n same go) := by
  apply Wins.testEdge
  · apply Wins.check
    let F := fun a b => Graph G.arcs a b ∨ a = z ∧ b = y ∨ a = y ∧ b = r
    have pw : Leg F B₀.Xᶜ t r (detour V n y r) 0 (n+2) :=
      pt.detour B₀.avoids B₀.outside (fun _ _ e => Or.inl e)
        (.inr (.inl ⟨rfl,rfl⟩)) (.inr (.inr ⟨rfl,rfl⟩))
    refine Wins.race htr s₀ a hX hu hbit pw (by omega) (fun e => e.1.1.1) ?_ hi hk
    rintro a b (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact fun d => d.1.1.2 e
    · exact fun d => Good.reverse d.2 (i := 1) (j := 0) d.1.2
    exact fun d => d.1.1.1.pivot.right
  exact Wins.pay (by omega) (Wins.expand a hX hl hw (fun e => e.1.1)
    (fun e => e.1.2 (G.symm he)) (fun e => e.2) hk')

def basinStep (tr : Travel d m k) (i : ℕ) (hd : 6 ≤ d) (a : Lanes.Data m) (α : MaskBits m)
    (p : Grow.Parent m) (same : Extended m → Script d m k) : Ticket d m k (Extended m) :=
  fun go => cross a.x a.r a.net α (fun b =>
    Search.path p (outside α) b.2 a.r (fun z =>
      if z.2.1 = a.r then race tr i hd a α b.1 b.2 (tape z.2.2) z.1.val go
      else splice tr i hd a α b.1 b.2 z.2.1 (p z.2.1) (tape z.2.2) z.1.val same go))

theorem Wins.basinStep (htr : Travels f tr) (s₀ : Recorded G o) (a : BasinInfo B₀)
    (hX : carrier α = B₀.X) (outerTree : Grow.Forest (Graph G.arcs) {r} Set.univ p)
    (hi : i < 2*m) (hk : After B₀ a.net.parent f G (i+1) b go)
    (hk' : After B₀ a.net.parent f G i b same) :
    Wins f G i (11*m+12+b) B₀.top
      (Program.basinStep tr i hd ⟨x,y,r,s₀.parent,a.net.parent,a.tree.parent⟩ α p same go) := by
  rw [show 11*m+12+b = m+(m+(1+(1+(9*m+10+b)))) by omega]
  have hne : B₀.X ≠ {r}ᶜ := fun e =>
    B₀.avoids (e.symm ▸ (show y ∈ ({r}ᶜ : Set (Fin m)) from B₀.yr))
  apply Wins.cross a.net hX B₀.first B₀.second B₀.outside hne
  intro u hu t ht _ hbit
  apply Wins.outside outerTree hX ht
  intro a' pt hend
  apply Wins.known
  dsimp only
  split
  · rename_i he
    rw [he] at pt
    exact Wins.pay (by omega) (Wins.race htr s₀ a hX hu hbit pt (by omega)
      (fun e => e.1) (fun hg => fun e => e.2 hg) hi hk)
  rename_i he
  obtain ⟨hl,he'⟩ := hend.resolve_left he
  exact Wins.splice htr s₀ a hX hu hbit pt (by omega) pt.there hl he' hi hk hk'

def basin (tr : Travel d m k) (hd : 6 ≤ d) (x y r : Fin m) (s net p : Grow.Parent m) :
    ℕ → ℕ → Extended m → Script d m k :=
  descend (P:=fun _ => ℕ → Extended m → Script d m k)
    (fun _ _ _ => finish k hd x y r)
    (fun _ more i z => basinStep tr i hd ⟨x,y,r,s,net,z.1⟩ z.2 p (fun w => more () i w) (fun w => more () (i+1) w))

theorem Wins.basin (htr : Travels f tr) (s₀ : Recorded G o) (a : BasinInfo B₀)
    (hX : carrier α = B₀.X) (outerTree : Grow.Forest (Graph G.arcs) {r} Set.univ p)
    (n : ℕ) (hn : m ≤ B₀.X.ncard+n) (hi : i+n ≤ 2*m) :
    Wins f G i ((11*m+12)*n) B₀.top
      (Program.basin tr hd x y r s₀.parent a.net.parent p n i (a.tree.parent,α)) := by
  induction n generalizing i B₀ α with
  | zero => have := proper B₀.X B₀.outside; omega
  | succ n ih =>
    rw [Nat.mul_succ,add_comm]
    simp only [Program.basin,Online.descend]
    apply Wins.basinStep htr s₀ a hX outerTree (by omega)
    · intro D e he hn β hb
      rw [←hn]
      exact ih e hb (by omega) (by omega)
    · intro D e he hn β hb
      rw [←hn]
      exact ih e hb (by omega) (by omega)


end Program

end Rank2.OnlineExposure
