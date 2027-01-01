import FastLDMI.Window.Motor.Snapshot

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Motor
open Patch Foil MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

theorem fill_cost {U : Type} (v : Axis V) (f : V → Result U) (t : V → ℕ)
    (p : ∀ i, (f i).cost ≤ t i) :
    (Spool.fill v f).cost ≤ 7*(v.len+1) + ∑ i, t i := by
  have g := Rack.tab_bound v (p:=fun i => Pulse.invoke (f i)) (fun i => 1+t i)
    (fun i => Nat.add_le_add_left (p i) _)
  rw [sum_add_distrib,sum_const,card_univ,← v.length_eq,smul_eq_mul,Nat.mul_one] at g
  simp only [Spool.fill,steps,List.length_cons,List.length_nil]
  omega

theorem tally (n k t : ℕ) (E : Finset V) (p : V → ℕ) :
    (∑ i, (n + if i ∈ E then k*(t+p i) else 0)) =
      Fintype.card V*n + k*(E.card*t + ∑ i ∈ E, p i) := by
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,
    sum_const,card_univ,smul_eq_mul]

def normal (v : Axis V) (p : Foil.Plate V K) (D : Decision V K) :=
  Spool.fill v fun i =>
    let z := match p.nodes (p.m i) with
    | .fork _ f _ _ => f i
    | _ => 0
    ⟨D.row i - (if p.m i = i then 1 else 0) + z,steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.mul,.add,.add,.write]⟩

theorem normal_ok (v : Axis V) (x : Store V K) (D : Decision V K) :
    (normal v (plate x) D).value = Grove.row x D ∧ (normal v (plate x) D).cost ≤ 7+v.len*45 :=
  Spool.fill_ok v _ _ (n:=40) (fun _ => rfl) (fun _ => le_rfl)

def vertex (v : Axis V) (p : Foil.Plate V K) (D : Decision V K) (u : ℤ) (ρ : V → V → Result K)
    (E : Finset V) (A : Matrix V V K) (g : V → K) (h : V) :=
  let w := if h ∈ E then snapshot v p.m D ρ h else ⟨A,steps [.read]⟩
  let z := match D.mode h with
  | .off => p.nodes h
  | .pin => shorter u (p.nodes h)
  | .full => if h ∈ E then .fork u D.row ⟨p.m,p.q,w.value⟩ p.nodes
      else Grove.prolong A g u (p.nodes h)
  (⟨z,w.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
    .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.mul,.add,.add,.write,
    .read,.read,.read,.read,.read,.read,.write,.write,.write,.write,
    .write,.write,.write,.write,.write,.write,.write,.write,.write,.write]⟩ :
      Result (Twig V K))

end Motor

end
end FastLDMI.Gliding
