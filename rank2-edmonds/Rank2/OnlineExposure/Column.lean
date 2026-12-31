import Rank2.OnlineExposure.Crown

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

def meet (α β : MaskBits m) : MaskBits m := fun i => α i && β i
@[simp] theorem meet_set : carrier (meet α β) = carrier α ∩ carrier β := by
  ext i;simp [carrier,meet]

def diff (tr : Travel d m k) (i : ℕ) (hd : 6 ≤ d) (a : Lanes.Data m) (α : MaskBits m)
    (v u t : Fin m) : Script d m k :=
  scan d k (Nat.zero_lt_of_lt v.isLt) (fun j => .edge j t) (fun z =>
    compare (meet α z) α
      (fun _ => check k (Quad v u a.r t) hd (fun _ => finish k hd a.x a.y a.r))
      (fun _ => border a.x a.tree α (meet α z)
        (fun w => turn tr i hd a.roads w.1 w.2 a.r t)))

theorem Wins.diff (htr : Travels f tr) (s : Recorded G o) (a : CrownInfo B₁)
    (hX : carrier α = B₁.X) (he : (v,u') ∈ B₁.tree.arcs)
    (hl : l' ∈ B₁.X) (hb : LeadsTo P B₁.top) (hn : LeadsTo P (bad v r u' t))
    (ht : LeadsTo P (edge l' t)) (hi : i ≤ m) (hc : phaseTwo m ≤ b) :
    Wins f G i (m+(m+(m+b))) P
      (Program.diff tr i hd ⟨x,y,r,s.parent,a.net.parent,a.tree.parent⟩ α v u' t) := by
  apply Wins.scan
  intro z
  by_cases e : z l' = true
  · let T := {j | j ∈ B₁.X ∧ z j = true}
    have hT : carrier (meet α z) = T := by rw [meet_set,hX];rfl
    apply Wins.compare x hT hX
    · intro eT
      apply Wins.pay (n:=1+b) (by have := x.isLt;omega)
      apply Wins.check
      have hv : v ∈ T := eT.symm ▸ B₁.tree.inside he
      have hu : u' ∈ T := eT.symm ▸ B₁.tree.inside (B₁.tree.symm he)
      exact Wins.impossible (fun e => hn e.1.1
        (at_fits e.2 ((hb e.1.1).linked he)
          ((e.1.2 _).mp hv.2) ((e.1.2 _).mp hu.2)))
    intro eT
    apply Wins.border a.tree hX hT (show T ⊆ B₁.X from fun _ h => h.1) ⟨l',hl,e⟩ eT
    intro j hj k hk hjk
    exact Wins.reduce (by omega) (fun d =>
      ⟨(hb d.1).linked hjk,.inl ⟨(d.2 _).mp hj.2,fun f => hk.2 ⟨hk.1,(d.2 _).mpr f⟩⟩⟩)
      (Wins.turn htr s j k r t hi)
  exact Wins.impossible (fun d => e ((d.2 _).mpr (ht d.1)))

def column (tr : Travel d m k) (i : ℕ) (hd : 6 ≤ d) (o : Fin m)
    (a : Lanes.Data m) (α : MaskBits m) (v u : Fin m) : Ticket d m k (Extended m) :=
  fun go => scan d k (Nat.zero_lt_of_lt o.isLt) (fun j => .arc v a.r u j) (fun z =>
    let T := meet (Program.outside α) z
    if T a.r then reject k hd v a.r u else
    border o a.roads (wholeSet m) T (fun w =>
      if α w.2 then diff tr i hd a α v u w.1 else advance tr i hd a α v u w.1 w.2 go))

theorem Wins.column (htr : Travels f tr) (s : Recorded G o) (a : CrownInfo B₁)
    (hX : carrier α = B₁.X) (he : (v,u') ∈ B₁.tree.arcs)
    (ht : t ∉ B₁.X) (h₀ : LeadsTo P B₁.top)
    (hn : LeadsTo P (bad v r u' t)) (hi : i < m) (hb : phaseTwo m ≤ b)
    (hk : Later B₁ a.net.parent f G (i+1) b go) :
    Wins f G i (m+(m+(3*m+4+b))) P
      (Program.column tr i hd o ⟨x,y,r,s.parent,a.net.parent,a.tree.parent⟩ α v u' go) := by
  apply Wins.known
  apply Wins.scan
  intro z
  let T := {j | j ∉ B₁.X ∧ z j = true}
  have hT : carrier (meet (Program.outside α) z) = T := by rw [meet_set,outside_set,hX];rfl
  by_cases hat : z t = true
  · dsimp only
    split
    · rename_i hr
      have hy : r ∈ T := hT ▸ (show r ∈ carrier (meet (Program.outside α) z) from hr)
      exact Wins.pay (n:=1+b) (by omega) (Wins.noCol
        (fun e => ((e.2 r).mp hy.2).1) (fun e => ((e.2 r).mp hy.2).2))
    rename_i hr'
    have hr : r ∉ T := by rw [←hT];exact hr'
    apply Wins.border s all_set hT (Set.subset_univ T) ⟨t,ht,hat⟩ (fun h => hr (h.symm ▸ Set.mem_univ _))
    intro j hj k hk' hjk
    dsimp only
    split
    · rename_i hh'
      have hh : k ∈ B₁.X := by rw [←hX];exact hh'
      exact Wins.pay (by omega)
        (Wins.diff htr s a hX he hh (fun e => h₀ e.1.1)
          (fun e => ((e.2 j).mp hj.2).2) (fun e => e.1.2 (G.symm hjk)) hi.le hb)
    rename_i hh'
    have hh : k ∉ B₁.X := by rw [←hX];exact hh'
    refine Wins.pay (by omega) (Wins.advance htr s a hX he hj.1 (fun e => hr (e ▸ hj))
      (fun e => h₀ e.1.1) (fun e => ((e.2 j).mp hj.2).2) ?_ (fun e => e.1.2 hjk) hi hb hk)
    exact fun e => not_not.mp (fun f => hk'.2 ⟨hh,(e.2 k).mpr
      ⟨((e.2 j).mp hj.2).1,f⟩⟩)
  exact Wins.impossible (fun e => hat ((e.2 t).mpr
    ⟨((h₀ e.1.1).linked he).left,hn e.1.1⟩))

def row (tr : Travel d m k) (i : ℕ) (hd : 6 ≤ d) (o : Fin m)
    (a : Lanes.Data m) (α : MaskBits m) (t : Fin m) : Ticket d m k (Extended m) :=
  fun go => scan d k (Nat.zero_lt_of_lt o.isLt) (fun v => .arc a.x a.r v t) (fun z =>
    let T := meet α z
    if T a.x then reject k hd a.x a.r t else
    border a.x a.tree α T (fun w =>
      check k (StepOne a.x w.1 a.r t w.2) hd (fun _ =>
        column tr i hd o a α w.2 w.1 go)))

theorem Wins.row (htr : Travels f tr) (s : Recorded G o) (a : CrownInfo B₁)
    (hX : carrier α = B₁.X) (hu : u' ∈ B₁.X) (ht : t ∉ B₁.X)
    (ha : (u',t) ∈ B₁.net.arcs) (hi : i < m) (hb : phaseTwo m ≤ b)
    (hk : Later B₁ a.net.parent f G (i+1) b go) :
    Wins f G i (7*m+5+b) B₁.top
      (Program.row tr i hd o ⟨x,y,r,s.parent,a.net.parent,a.tree.parent⟩ α t go) := by
  rw [show 7*m+5+b = m+(m+(1+(m+(m+(3*m+4+b))))) by omega]
  apply Wins.scan
  intro z
  let T := {j | j ∈ B₁.X ∧ z j = true}
  have hT : carrier (meet α z) = T := by rw [meet_set,hX];rfl
  by_cases hau : z u' = true
  · dsimp only
    split
    · rename_i hx'
      have hx : x ∈ T := by rw [←hT];exact hx'
      exact Wins.pay (n:=1+b) (by omega) (Wins.noRow
        (fun e => ((e.2 x).mp hx.2).1) (fun e => ((e.2 x).mp hx.2).2))
    rename_i hx'
    have hx : x ∉ T := by rw [←hT];exact hx'
    apply Wins.border a.tree hX hT (show T ⊆ B₁.X from fun _ h => h.1)
      ⟨u',hu,hau⟩ (fun e => hx (e.symm ▸ B₁.first))
    intro j hj k hk' hjk
    apply Wins.check
    refine Wins.column htr s a hX (B₁.tree.symm hjk) ht (fun e => e.1.1) ?_ hi hb hk
    intro K _ W e
    have hg := (e.1.2 j).mp hj.2
    have hf : FitsCells W x r k t :=
      not_not.mp (fun f => hk'.2 ⟨hk'.1,(e.1.2 k).mpr ⟨hg.1,f⟩⟩)
    exact fun f => hg.2 (Good.propagate e.2 (v := 4) (r := 2) (u := 1) (t := 3) (x := 0)
      (e.1.1.adjacent _ hk'.1) f hf)
  exact Wins.impossible (fun e => hau ((e.2 u').mpr (e.1.reached ha)))


end Program

end Rank2.OnlineExposure
