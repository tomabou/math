import FastLDMI.Global.Finder.Stitch

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform Foil Spool Stride
noncomputable section
namespace Layering
open Canopy MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J D E : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {c : V → Twig V K} {p : Twig V K}
  {d₀ d₁ : Board V K} {order order' refs roots : List V}
variable {β : MM.Bank} {hb : 0 < b} {next : Runner V K} {fee N₀ : ℕ}
  {ε α : ℝ} {u : Out V K} {ans : Result (Out V K)}
variable [DecidableEq K]

open Global.Finder.Path (path Loss stitch alongside)

theorem peel_splice
    (a : Next P Y R x z roots C h l f) (s : Splice (· ∈ C) k l g y w)
    (p : Loss (levels z.m roots d i : ℕ) (Global.Finder.Path.path univ z i) (Global.Finder.Path.path univ w i)) :
    Loss (levels x.m (h::roots) d i : ℕ) (Global.Finder.Path.path univ x i) (Global.Finder.Path.path univ y i) := by
  by_cases c : i ∈ C
  · obtain ⟨f',u,b,e,-⟩ := a.step.snap
    obtain ⟨u',b',e'⟩ := s.image
    rw [a.high c,stitch a.step.toSeam c e.symm b,stitch s.toSeam c e' b']
    rw [a.low c] at p
    refine ⟨by positivity,?_⟩
    have t := p.2
    simpa only [Int.toNat_natCast,List.drop_succ_cons] using
      List.IsSuffix.trans t (List.suffix_cons (Global.Finder.Path.Frame.mk C k u') _)
  rw [a.same c,alongside a.step.toSeam c,alongside s.toSeam c]
  exact p

def Durable (v : Axis V) (P : Book V K) (Y : Tier.Bin V K) (E : Finset V)
    (n b d : ℕ) (runner : Runner V K) :=
  ∀ t refs, Input v P Y E refs n b d t → ∀ i, Loss d (Global.Finder.Path.path univ t.low i)
    (Global.Finder.Path.path univ (runner t refs).value.board.high i)

def Crossing (v : Axis V) (P : Book V K) (Y : Tier.Bin V K) (E : Finset V)
    (roots : List V) (n b d : ℕ) (runner : Runner V K) :=
  ∀ t refs, Seed v P Y E roots refs n b d t → ∀ i, Loss (levels t.low.m roots d i : ℕ)
    (Global.Finder.Path.path univ t.low i) (Global.Finder.Path.path univ (runner t refs).value.board.high i)

theorem Across.recover {cost : ℕ}
    (a : Across v P Y E C h r l f roots refs n b d fee d₀ d₁ cost)
    (p : Seed v P Y E (h::roots) (r::refs) n b d d₀)
    (t : Pass v P Y E roots refs n b d fee d₁ ans)
    (u : ∀ i, Loss (levels d₁.low.m roots d i : ℕ) (Global.Finder.Path.path univ d₁.low i)
      (Global.Finder.Path.path univ ans.value.board.high i)) :
    let s := rejoin v ans.value.board ans.value.order ⟨C,h,l,r⟩
    ∀ i, Loss (levels d₀.low.m (h::roots) d i : ℕ) (Global.Finder.Path.path univ d₀.low i)
      (Global.Finder.Path.path univ (merge cost ans s).value.board.high i) := by
  obtain ⟨A,B,w⟩ := t.path
  have q := w.saved
  rw [a.note] at q
  have q' := q.read p.start.vacant (List.nodup_cons.mp p.start.nodup).1
  have c : ans.value.board.stream.events.length < 10*(v.len+1) := by
    have := p.start.capacity
    simp only [List.length_cons] at this
    have := w.count
    omega
  obtain ⟨H,k,g,s,cost'⟩ := rejoin_ok a.edge.step w.shape.mirror q' w.ordered t.busy
    a.edge.past a.edge.reverse c w.alt fee
  exact fun i => peel_splice a.edge s.join (u i)

end Layering

end
end FastLDMI.Gliding
