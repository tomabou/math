import FastLDMI.Window.Layering.Shift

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

private theorem init_budget {t u j : ℕ}
    (w : t + u ≤ 128*(fee+600)*(n+1)^2*b + 25)
    (p : j ≤ 2*Session.fare n b (fee+600) 1 0 + 11)
    (a : 0 < b) :
    t + (u + j + 34) ≤ budget n b fee 0 := by
  unfold Session.fare at p
  have h : (fee+600)*(n+1)^2 ≤ (fee+600)*(n+1)^2*b :=
    Nat.le_mul_of_pos_right _ a
  rw [show 2*((fee+600)*(n+1)*(1*(n+1)+0*b)) = 2*((fee+600)*(n+1)^2) by ring] at p
  unfold budget
  rw [show 128*(fee+600)*(n+1)^2*b = 128*((fee+600)*(n+1)^2*b) by ring] at w
  rw [show 512*(fee+600)*(n+1)^2*b = 512*((fee+600)*(n+1)^2*b) by ring]
  omega

theorem bottom_ok (cfg : Batched.Batch β ε α N₀ v.len b)
    (q : Input v P Y E refs n b 0 d₀) :
    Done v P Y E refs n b 0 (Queue.cost α ε N₀) d₀ (bottom v β cfg.pos d₀ refs) := by
  let z := Twin.stop v β cfg.pos d₀.stream
  let a := Twin.start v z.value.main z.value.forms
  let t : Board V K := ⟨d₀.info,a.value⟩
  obtain ⟨p,r,w,g⟩ := Twin.stop_ok q.still cfg q.start.turns
    (by have := q.start.capacity; omega)
  obtain ⟨s,e,j,k,h,-,u⟩ := Twin.start_ok v true d₀.low.m cfg.pos
    z.value.main z.value.forms (Queue.cost α ε N₀)
  have m : t.stream.main = d₀.stream.main := j.trans p
  have o : t.stream.forms = d₀.stream.forms := k.trans r
  have a' : t.high = d₀.low := by
    change t.info.mask t.stream.main = _
    rw [m]
    exact congrArg d₀.info.atB (between_mask q.start.skin.bare)
  refine ⟨⟨1,Queue.forward d₀.stream.events,?_,?_,?_,g,?_,.refl _,?_,h⟩,?_,s,?_⟩
  · change Reshape _ _ _ _ t.high _
    rw [a']
    exact .same q.start.skin.fixed
  · change Saved _ _ _ t.stream.forms
    rw [o]
    exact Saved.refl _ _
  · change _ = Queue.forward a.value.events * _
    rw [e]
    simp [Queue.forward]
  · change Alt t.stream.main
    rw [m]
    exact q.start.alt
  · change a.value.events.length ≤ _
    rw [e]
    exact Nat.zero_le _
  · intro i
    change After _ _ _ t.high _ _ _ _
    rw [a']
    exact initial (q.ready i) _ _
  change d₀.stream.paid v.len b (Queue.cost α ε N₀+600) + (z.cost+a.cost+34) ≤ _
  exact le_trans (init_budget w u cfg.pos) (Nat.le_add_left _ _)

end Layering

end
end FastLDMI.Gliding
