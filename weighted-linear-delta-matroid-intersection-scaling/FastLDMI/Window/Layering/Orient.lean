import FastLDMI.Window.Layering.Expose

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

theorem estimate (a : 0 < b) (w : d ≤ 10*(n+1)) (fee : ℕ) :
    2*(10000*(n+1)^2*(b+1)) + budget n b fee d + 40 ≤
      1000*((fee+600)*(n+1)^2*b) := by
  have t : (n+1)^2 ≤ (n+1)^2*b := Nat.le_mul_of_pos_right _ a
  have i : 1 ≤ (n+1)^2 := Nat.succ_le_of_lt (by positivity)
  have g : 600*((n+1)^2*b) ≤ (fee+600)*(n+1)^2*b := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have e : 500*(n+1)*(d+1) ≤ 5500*(n+1)^2 :=
    le_trans (Nat.mul_le_mul_left _ (show d+1 ≤ 11*(n+1) by omega)) (le_of_eq (by ring))
  unfold budget
  rw [show 2*(10000*(n+1)^2*(b+1)) = 20000*((n+1)^2*b)+20000*(n+1)^2 by ring,
    show 512*(fee+600)*(n+1)^2*b = 512*((fee+600)*(n+1)^2*b) by ring]
  omega

def orient (v : Axis V) (β : MM.Bank) (hb : 0 < b) (owner : V → Option V)
    (E : Finset V) (d : ℕ) (x : Store V K) : Result (View V K) :=
  let y := load v x
  let w := run v β hb owner E d y.value v.indices
  let z := dispatch v β hb w.value
  ⟨z.value,y.cost+w.cost+z.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .write,.write,.write,.write,.write,.write,.write,.write,.write,.write]⟩

theorem orient_ok (cfg : Batched.Batch β ε α N₀ v.len b) (t : Tier.Cache P Y All x L)
    (p : Closed x.m (· ∈ E)) (q : ∀ i, Before n Y (· ∈ E) x i d) (m : d ≤ b*b) :
    let z := orient v β cfg.pos Y.owner E d x
    let c := Queue.cost α ε N₀
    (∃ A, Exposed v P Y E n b d c x z.value A) ∧ z.cost ≤ allowance v.len b c := by
  let y := load v x
  let w := run v β cfg.pos Y.owner E d y.value v.indices
  let z := dispatch v β cfg.pos w.value
  let c := Queue.cost α ε N₀
  let u := (c+600)*(v.len+1)^2*b
  have alt : Alt x.B := ⟨fun i => t.diag i trivial, fun i j => t.skew i j trivial trivial⟩
  obtain ⟨h,e,j,a⟩ := load_ok v cfg.pos c (Skin.init t) alt p q m
  have s : Done v P Y E v.indices n b d c y.value w := run_ok cfg P Y E n d _ _ j
  obtain ⟨out,f⟩ := dispatch_ok cfg s m e
  rw [h] at out
  refine ⟨out,?_⟩
  change y.cost+w.cost+z.cost+40 ≤ 2048*u
  change y.cost ≤ 10*u at a
  change w.value.board.paid v.len b c + z.cost ≤ 300*u at f
  have r := reserve_le v b y.value.low.m
  have l := s.cost
  unfold paid at l
  have est := estimate cfg.pos (m.trans cfg.width) c
  change _ + budget _ _ _ _ + 40 ≤ 1000*u at est
  omega

end Layering

end
end FastLDMI.Gliding
