import Rank2.OnlineExposure.Race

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

def enter (tr : Travel d m k) (i : ℕ) (hd : 6 ≤ d) (s : Grow.Parent m) (x y r t : Fin m) :
    Script d m k :=
  check k (Quad x y r t) hd (fun _ =>
    network k hd x r t (fun net => recenter s r (fun p =>
      initialPair x t (basin tr hd x y r s net p m i))))

theorem Wins.enter (htr : Travels f tr) (s : Recorded G o) (x y r t : Fin m) (hi : i ≤ m) :
    Wins f G i (1+(m*m+(m*m+(m*m+(m*m+(m+((11*m+12)*m)))))))
      (flipSide x y r t) (Program.enter tr i hd s.parent x y r t) := by
  apply Wins.check
  by_cases hv : Valid x y r t
  · obtain ⟨hxy,hxr,hyr,hxt,hyt,htr'⟩ := hv
    refine Wins.network ?_ ?_
    · exact fun e => ⟨e.1.1.left,hxt,htr'⟩
    intro N a
    apply Wins.recenter s
    intro p hp
    apply Wins.initialPair hxt
    intro T e hT β hβ
    let B : Basin x y r := ⟨t,{x,t},by simp,by simp,by simp [Ne.symm hxy,hyt],
      by simp [Ne.symm hxr,Ne.symm htr'],hyr,T,N⟩
    refine Wins.infer ?_ (Wins.basin (B₀:=B) htr s ⟨e,a⟩ hβ hp m (by omega) (by omega))
    intro K _ W he
    have f := he.1.1
    have g := he.1.2
    refine ⟨f.1,he.2,?_,?_⟩
    · intro u v hu
      rcases hT hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact f.2.1
      exact Good.reverse g (i := 0) (j := 3) f.2.1
    intro u hu
    rcases Set.mem_insert_iff.mp hu with hu|hu
    · subst u; exact f.1.small
    have hu' : u = t := hu
    subst u
    exact fun hz => f.1.small ((Good.same g (x := 0) (u := 3) (y := 1)
      (Good.absent g f.1.small) f.2.2 f.2.1).trans hz)
  exact Wins.impossible (fun e => hv (endpoints e.1 e.2))

def turn (tr : Travel d m k) (i : ℕ) (hd : 6 ≤ d) (s : Grow.Parent m) (x y r t : Fin m) :
    Script d m k :=
  branch d k (.edge x t)
    (fun _ => enter tr i hd s x y r t)
    (fun _ => enter tr i hd s y x r t)

theorem Wins.turn (htr : Travels f tr) (s : Recorded G o) (x y r t : Fin m) (hi : i ≤ m) :
    Wins f G i (phaseTwo m) (switching x y r t) (Program.turn tr i hd s.parent x y r t) := by
  apply Wins.testEdge
  · exact Wins.infer (fun e => ⟨e.1.1,e.2,(Or.resolve_right e.1.2
      (fun g => g.2 e.2)).2⟩) (Wins.enter htr s x y r t hi)
  exact Wins.infer (fun e => ⟨e.1.1.swap,(Or.resolve_left e.1.2
    (fun g => e.2 g.1)).1,e.2⟩) (Wins.enter htr s y x r t hi)


end Program

end Rank2.OnlineExposure
