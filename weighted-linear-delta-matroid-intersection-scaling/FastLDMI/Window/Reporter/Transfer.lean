import FastLDMI.Window.Reporter.Report

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Reporter
open Patch Foil DTree
open MM (Result)
open Star Scan Polar.Bundle Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {C J' : Finset V}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}
  {z₁ : Trace (H V)} {a₀ : Clerk (H V) K} {r : H V → ℕ} {α : H V} {H₀ : Index (H V)}
variable {u₀ : Axis (H V)} {a : Indexing V} {hi lo : List (H V)}

variable {y₀ : Clerk (H V) K × (H V → Bool)} {τ τ' : Carry.Ledger V K}
  {s : State (H V) K}

variable (z₀ : Tier.Move P Y x L D u θ)
include z₀

theorem exposed : Motor.opened (compose P.mate x D u) = Motor.opened (stage P.mate x D u) := by
  ext i;rw [Motor.mem_opened,Motor.mem_opened,packet_eq z₀];rfl

theorem released : scatter (compose P.mate x D u) = scatter (stage P.mate x D u) :=
  same_m z₀

theorem shown (t : Finset V) : display (move P.mate x D u) t =
    display (release (stage P.mate x D u)) t := by
  unfold display
  rw [same_m z₀,same_B z₀]
  rfl

theorem coverage (a : Supply Y R x D order d X) :
    Coverage Y (stage P.mate x D u) order d (raw P.mate x D u X) :=
  fun i _ _ e => covered z₀ a ((packet_eq z₀ i).trans e)

theorem levels :
    Gain.lightBill (Gain.full D)ᶜ (compose P.mate x D u).m (scatter (compose P.mate x D u)) =
      Gain.dim x D (move P.mate x D u) := by
  unfold Gain.dim Gain.lightBill
  rw [Gain.light_change (fun i p => Gain.passive z₀ (i:=i) p)]
  rfl

variable [DecidableEq K]

omit z₀ in
theorem Signed.compass (q : Signed z t order y₀ b) (w : Arrival z t)
    (p : order.Perm v.indices) (z₁ : Trace (H V)) :
    Compass y₀.1 z₁ (display z t) (display (release z) t) (rank order) y₀.2 := by
  obtain ⟨a,r,_,e⟩ := q.files
  rw [e]
  exact r.compass w q.accurate.value p z₁

theorem Signed.effort (q : Signed (stage P.mate x D u) t order y₀ b)
    (w : Frontier (stage P.mate x D u) t z₁) :
    let e := display (stage P.mate x D u) t
    let y := move P.mate x D u
    Bound.reopens e (display y t) y₀.1 z₁ y₀.2 ≤
      1 + 2 * Gain.dim x D y + 3 * Gain.fall x D y := by
  obtain ⟨a,r,m,f⟩ := q.files
  have p := Gain.loss z₀
  dsimp only at p ⊢
  rw [released z₀,exposed z₀] at p
  rw [f,shown z₀,← levels z₀,← Gain.fall_eq z₀,released z₀]
  exact r.reopens q.accurate m w p

end Reporter

end
end FastLDMI.Gliding
