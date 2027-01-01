import FastLDMI.Window.Layering.Switch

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

structure Across (v : Axis V) (P : Book V K) (Y : Tier.Bin V K)
    (E C : Finset V) (h r : V) (l : ℤ) (f : V → K)
    (roots refs : List V) (n b d fee : ℕ) (t y : Board V K) (cost : ℕ) : Prop where
  edge : Next P Y (· ∈ E) t.low y.low roots C h l f
  note : y.stream.forms = mark t.stream.forms r h f
  event : y.stream.events = Foil.slot false C h f :: t.stream.events
  seed : Seed v P Y E roots refs n b d y
  payment : t.paid v.len b fee + cost + reserve v.len b y.low.m + 100 ≤
    y.paid v.len b fee + reserve v.len b t.low.m

theorem enter_ok (u : Gate P Y C h l f d₀.low o)
    (q : Seed v P Y E (h::roots) (r::refs) n b d d₀) (fee : ℕ) :
    let y := fall v d₀ h r l f o
    y.value.2 = ⟨C,h,l,r⟩ ∧
      Across v P Y E C h r l (strip C f) roots refs n b d fee d₀ y.value.1 y.cost := by
  have a := Next.mk q.todo u.peel
  have mw := q.start.capacity
  simp only [List.length_cons] at mw
  obtain ⟨note,w,j,ev,p⟩ := fall_ok u q.busy a.live a.forward (by omega) q.start.alt r fee
  refine ⟨note,?_,j,ev.events,?_,?_⟩
  · rw [w]; exact a
  · have nn := List.nodup_cons.mp q.start.nodup
    refine ⟨⟨?_,?_,?_,nn.2,?_,?_,?_⟩,?_,?_,?_⟩
    · rw [w]; exact u.lower
    · change Alt (fall v d₀ h r l f o).value.1.low.B
      rw [w]; exact u.alt q.start.alt
    · rw [j]; exact q.start.vacant.push nn.1 _ _
    · rw [w]
      have := le_trans (geometry u.peel).spare q.start.enough
      simp only [List.length_cons] at this
      exact Nat.le_of_add_le_add_right this
    · rw [ev.events,List.length_cons]; omega
    · rw [ev.turns]; exact q.start.turns
    · rw [w]; exact a.tail
    · rw [w]; exact a.entering q.ready
    · rw [w]; exact ev.busy
  rw [w]; exact p

end Layering

end
end FastLDMI.Gliding
