import FastLDMI.Window.Carry.Register

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Carry
open Patch Foil MM
open Gain (full)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

open Queue
variable {flag : Bool} {il : List V} {a₀ p₀ : Slot V K} {slots : List (Slot V K)}

open Session (Live)
variable {s s' : Live V K} {d₀ : MM.Bank} {ε α : ℝ} {N₀ : ℕ}

structure Ledger (V K : Type) where
  s : Live V K
  f : V → K

structure Valid (b : ℕ) (F : Finset V) (m : V → V) (t : Ledger V K) : Prop where
  good : Live.Good (Fintype.card V) b t.s
  alt : Alt (t.s.table true)
  fixed : ∀ i, m (m i) = m i
  marked : contains F t.f
  events : t.s.events.length ≤ Gain.mass (Fintype.card V) F m
  past : ∀ a ∈ t.s.events, Past F m a

variable {τ τ' : Ledger V K}

def Ledger.read (τ : Ledger V K) (m : V → V) := (pending m τ.f).transformed (τ.s.table true)
def Ledger.operator (τ : Ledger V K) (m : V → V) :=
  (pending m τ.f).forward * Queue.forward τ.s.events

theorem Valid.good_at (a : Valid b F m τ) (v : Axis V) : Live.Good v.len b τ.s := by
  rw [v.length_eq];exact a.good

theorem Valid.short (a : Valid b F m τ) (v : Axis V) : τ.s.events.length ≤ 10*(v.len+1) := by
  have := a.events.trans (Gain.mass_bound F m)
  rw [v.length_eq]
  omega

theorem Valid.cohere (a : Valid b F m τ) : (pending m τ.f).Coherent := a.fixed

theorem Valid.unit (a : Valid b F m τ) : IsUnit (τ.operator m).det := by
  rw [Ledger.operator,Matrix.det_mul]
  exact a.cohere.unit.mul (Queue.unit a.good.legal)

theorem Valid.skew (a : Valid b F m τ) : Alt (τ.read m) :=
  Decision.skew _ a.alt

variable (z₀ : Tier.Move P Y x L D u θ) (p : F ⊆ full D) (a : Valid b F x.m τ)
  (r : Registry x D (compose P.mate x D u) τ.f slots)
include z₀ p a r

theorem bound :
    (slots ++ τ.s.events).length ≤ Gain.mass (Fintype.card V) (full D) (move P.mate x D u).m := by
  rw [List.length_append,Nat.add_comm,r.length]
  exact (Nat.add_le_add a.events (Gain.registered z₀)).trans (Gain.state z₀ p).mass_le

theorem allowed (v : Axis V) : Session.Allowed v.len τ.s slots := by
  apply Session.Allowed.derive r.order (a.good_at v)
  · intro i y j k
    exact fits (Gain.old_full z₀) p (r.now i y)
      (a.past j (List.mem_append_left _ k))
  have y := (bound z₀ p a r).trans (Gain.mass_bound _ _)
  rw [v.length_eq,List.length_append]
  simp only [Live.events,List.length_append] at y
  omega

end Carry

end
end FastLDMI.Gliding
