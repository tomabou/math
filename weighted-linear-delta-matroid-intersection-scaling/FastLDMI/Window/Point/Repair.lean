import FastLDMI.Window.Signal.Safe
import FastLDMI.Window.Class.Sort

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Point
open Cruise SpanRun Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}

variable {a : V → Star.Kind} {l : ℤ} {f₀ g₀ k₀ : V → K}
  {ρ : V → V → Result K} {π : Plate V K}

/-- A noncenter full axis needs at most one shear before the next
change of the active groups. -/
def due (m : V → V) (q : V → ℤ) (a : V → Star.Kind) (i : V) :=
  a i = .full ∧ m i ≠ i ∧ q (m i) ≤ q i

def anchor (z₁ : Trace (H V)) (i : V) : V :=
  match z₁.via (inl i) with
  | some (inl p) => p
  | _ => i

def charged (m : V → V) (q : V → ℤ) (f : V → K) (i k : V) :=
  if Cruise.delay m q k ≤ Cruise.delay m q i then f k else 0

def repair (x : Store V K) (f : V → K) (i k : V) :=
  (x.B k i - charged x.m x.q f i k * x.B (x.m k) i) / x.B k (x.m i)

structure Designed (x : Store V K) (z₁ : Trace (H V)) (a : V → Star.Kind)
    (f : V → K) : Prop where
  scheduled : Schedule x.m a x.q f
  entries : ∀ i, due x.m x.q a i → f i = repair x f i (anchor z₁ i)

structure Parent (x : Store V K) (z₁ : Trace (H V)) (a : V → Star.Kind)
    (i k : V) : Prop where
  on : velocity x.m a k = -1
  early : z₁.stamp (inl k) < z₁.stamp (inl i)
  nonzero : x.B k (x.m i) ≠ 0
  tight : x.q k + x.q (x.m i) = 0

theorem identify (w : InForce x a t c z₁) (d₀ : due x.m x.q a i) :
    Parent x z₁ a i (anchor z₁ i) := by
  obtain ⟨y,n,-⟩ := d₀
  have u : i ∉ t := by
    intro v; rw [(w.flow.special v).1] at y;contradiction
  obtain ⟨j,k,t₀,-,-,u₀,h₀,e,b⟩ := w.parent ((w.live _).mpr (descends y n)) u
  rw [w.fullTarget y n,Sum.inl.injEq] at t₀
  subst j
  rw [anchor,u₀]
  rw [tight_apply] at b
  split at b
  · exact ⟨(w.live _).mp h₀,e,b,by omega⟩
  exact (b rfl).elim

end Point

end
end FastLDMI.Gliding
