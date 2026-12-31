import Rank2.OnlineExposure.Column
import Rank2.Internal.AuditStrategy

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

open Audit.Play (phaseOne rounds)

def grow (tr : Travel d m k) (hd : 6 ≤ d) (o x y r : Fin m) (s net : Grow.Parent m) :
    ℕ → ℕ → Extended m → Script d m k :=
  descend (P:=fun _ => ℕ → Extended m → Script d m k)
    (fun _ _ _ => finish k hd x y r)
    (fun _ more i z => compare z.2 (omitPoint r)
      (fun _ => finish k hd x y r)
      (fun _ => cross x r net z.2 (fun w =>
        row tr i hd o ⟨x,y,r,s,net,z.1⟩ z.2 w.2 (fun w => more () (i+1) w))))

theorem Wins.grow (htr : Travels f tr) (s : Recorded G o) (a : CrownInfo B₁)
    (hX : carrier α = B₁.X)
    (n : ℕ) (hn : m ≤ B₁.X.ncard+n) (hi : i+n ≤ m) :
    Wins f G i ((9*m+5)*n+phaseTwo m) B₁.top
      (Program.grow tr hd o x y r s.parent a.net.parent n i (a.tree.parent,α)) := by
  induction n generalizing B₁ i α with
  | zero => have := proper B₁.X B₁.outside;omega
  | succ n ih =>
    rw [show (9*m+5)*(n+1)+phaseTwo m =
      m+(m+(7*m+5+((9*m+5)*n+phaseTwo m))) by rw [Nat.mul_succ];omega]
    simp only [Program.grow,Online.descend]
    apply Wins.compare x hX omit_set
    · intro he
      apply Wins.finish
      exact fun e => .inl ⟨r,fun j hj => e.adjacent _ (he.symm ▸
        (show j ∈ ({r}ᶜ : Set (Fin m)) from hj))⟩
    intro he
    apply Wins.cross a.net hX B₁.first B₁.second B₁.outside he
    intro u hu t ht _ ha
    refine Wins.row htr s a hX hu ht ha (by omega) (by omega) ?_
    intro D e he hn β hb
    rw [←hn]
    exact ih e hb (by omega) (by omega)

def launch (tr : Travel d m k) (hd : 6 ≤ d) (o : Fin m) (s : Grow.Parent m)
    (x y r : Fin m) : Script d m k :=
  network k hd x r y (fun net => initialPair x y (grow tr hd o x y r s net m 0))

theorem Wins.launch (htr : Travels f tr) (s : Recorded G o) (x y r : Fin m) :
    Wins f G 0 (phaseOne m) (seed x y r) (Program.launch tr hd o s.parent x y r) := by
  by_cases hn : x ≠ y ∧ x ≠ r ∧ y ≠ r
  · refine Wins.network ?_ ?_
    · exact fun e => ⟨e.1.left,e.2.1,e.2.2.2⟩
    intro N d
    apply Wins.initialPair hn.1
    intro T a hT β hβ
    let B : Crown x y r := ⟨{x,y},by simp,by simp,by simp [hn.2.1.symm,hn.2.2.symm],T,N⟩
    refine Wins.infer ?_ (Wins.grow htr s (B₁:=B) ⟨a,d⟩ hβ m (by omega) (by omega))
    intro K _ W e
    refine ⟨e.2,?_,?_⟩
    · intro j hj
      rcases Set.mem_insert_iff.mp hj with hj|hj
      · subst j; exact e.1.1.left
      have he : j = y := hj
      subst j; exact e.1.1.right
    intro i j hij
    rcases hT hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e.1.1
    exact e.1.1.swap
  exact Wins.impossible (fun e => hn e.2)

def strategy (tr : Travel d m k) (hd : 6 ≤ d) (o : Fin m) (s : Grow.Parent m) :
    Script d m k :=
  inspect d k (Nat.zero_lt_of_lt o.isLt) (fun p : PairAt m => Tag.large p.1 p.2)
    (fun a => Search.pick o a (fun z =>
      let y := z.1
      if a (y,y) then reject k hd y y y else
      border o s (wholeSet m) (fun j => a (y,j))
        (fun w => check k (Trio w.1 y w.2) hd
          (fun _ => launch tr hd o s w.1 y w.2))))

theorem Wins.strategy (htr : Travels f tr) (s : Recorded G o) :
    Wins f G 0 (rounds m) (start m) (Program.strategy tr hd o s.parent) := by
  unfold rounds
  apply Wins.known
  apply Wins.inspect
  intro a
  apply Wins.measured o a
  · intro K _ W d
    obtain ⟨y,x,hx⟩ := d.1.1
    exact ⟨(y,x),(d.2 (y,x)).mpr hx⟩
  rintro ⟨y,x⟩ hx
  let T := {i | a (y,i) = true}
  dsimp only
  split
  · rename_i hy
    apply Wins.pay (n:=1+phaseOne m) (by omega)
    apply Wins.check
    exact Wins.impossible (fun e => Good.distinct e.2 (x:=0) (u:=0)
      ((e.1.2 (y,y)).mp hy) rfl)
  rename_i hy
  have hT : carrier (fun j => a (y,j)) = T := rfl
  apply Wins.border s all_set hT (Set.subset_univ T) ⟨x,hx⟩
    (fun h => hy (h.symm ▸ Set.mem_univ _ : y ∈ T))
  intro u hu r hr hut
  apply Wins.check
  exact Wins.infer (fun e => initial e.2 (e.1.1.2 hut) ((e.1.2 (y,u)).mp hu)
    (not_not.mp (fun f => hr.2 ((e.1.2 (y,r)).mpr f)))) (Wins.launch htr s u y r)

def startup (tr : Travel d m k) (hd : 6 ≤ d) (o : Fin m) : Script d m k :=
  inspect d k (Nat.zero_lt_of_lt o.isLt) readEdge
    (fun a => snapshot o a (strategy tr hd o))

theorem Cert.startup (htr : Travels f tr) (o : Fin m) :
    Cert f 0
      (m*m*unitFee (frames m) + (m*m*unitFee (frames m) + Device.bill f 0 (rounds m)))
      (initialRequest m) (Program.startup tr hd o) := by
  apply Cert.inspect
  intro a
  exact Cert.snapshot (fun _ s => Wins.strategy htr s)


end Program

end Rank2.OnlineExposure
