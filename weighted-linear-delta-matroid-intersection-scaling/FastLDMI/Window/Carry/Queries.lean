import FastLDMI.Window.Carry.Sparse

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

variable {τ τ' : Ledger V K}

def Ledger.access (τ : Ledger V K) (m : V → V) :=
  lookup false (pending m τ.f) (Queue.Tray.entry true τ.s.tray)

def Ledger.now (τ : Ledger V K) (m : V → V) :=
  mask m (τ.access m)

def Ledger.old (τ : Ledger V K) (m : V → V) (d : Decision V K) :=
  mask d.group (lookup true d (τ.access m))

def price (b : ℕ) := 1200*(b+1)

theorem reduce (u : Motor.Probes ρ A e) (h : e ≤ n) : Motor.Probes ρ A n :=
  fun i j => ⟨(u i j).1,(u i j).2.trans h⟩

theorem Valid.access (a : Valid b F m τ) :
    Motor.Probes (τ.access m) (τ.read m) (4*(30*(2*b+1))+60) :=
  lookup_ok false (pending m τ.f)
    (show Motor.Probes (Queue.Tray.entry true τ.s.tray) (τ.s.table true) (30*(2*b+1))
      from a.good.query.entry_ok a.good.budget true)

theorem Valid.current (a : Valid b F m τ) (p : B = remainder m (τ.read m)) :
    Motor.Probes (τ.now m) B (price b) := by
  rw [p]
  exact reduce (mask_ok m a.access) (by unfold price;omega)

theorem Updated.older (z₀ : Tier.Move P Y x L D u θ) (a : Updated b P.mate x D u τ τ')
    (q : x.B = remainder x.m (τ.read x.m)) :
    let z := compose P.mate x D u
    Motor.Probes (τ'.old (move P.mate x D u).m (undo z)) z.B (price b) := by
  let z := compose P.mate x D u
  have t := mask_ok (undo z).group (lookup_ok true (undo z) a.valid.access)
  simp only [if_true,a.table,raw] at t
  rw [cancel (Patch.pending z₀).undo_ok] at t
  dsimp only
  rw [exterior z₀ q]
  exact reduce t (by unfold price;omega)

end Carry

end
end FastLDMI.Gliding
