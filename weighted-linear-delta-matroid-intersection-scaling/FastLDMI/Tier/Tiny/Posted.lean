import FastLDMI.Tier.Tiny.Enc

/-! # The pending-mark invariant supplies the input laws for every width -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service Panel Tail
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}

variable {a b : ℕ} {L G W d₀ H M₀ N₀ u' s' : ℕ}
  {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : MM.Kernels}
  {f : Snapshot T I K} {j : Stream.Report (Axes T I) K r.len}


variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {want : Bool} {o₀ v₀ w₀ : Finset I} {base : I → Mark} {g : Snapshot T I K}

variable {a₀ : Axis T} {b₀ : Axis I} {pick : Picker T I K} {tax : Tariff}
  {l d₁ l₁ d₂ n c₁ c₂ k₀ : ℕ} {mode : Adapt.Mode} {y₀ : Snapshot T I K}

variable {A' R₀ : Mat (Axes T I) K} {β : I → ℤ}
  {γ h : ℕ} {r₀ : Record I}

variable {u₁ u₂ : Memory T I K} {cost paid : ℕ}

variable {cfg : Solver T I K} [DecidableEq K]


variable {alg : Edit (Axes T I) K} {loc : Site T I K} {κ s R₁ : ℕ}
    {L₁ : Polar.Change (Axes T I) K}


theorem terminal_room (w : Fintype.card I + Fintype.card I ≤ Fintype.card T) :
    seats (FastLDMI.mate : Axes T I → Axes T I) := by
  have a : univ.filter (fun i : Axes T I => FastLDMI.mate i ≠ i) = axes ∅ univ := by
    ext i; rcases i with _|(_|_) <;> simp [FastLDMI.mate]
  have b : univ.filter (fun i : Axes T I => FastLDMI.mate i = i) = axes univ ∅ := by
    ext i; rcases i with _|(_|_) <;> simp [FastLDMI.mate]
  rw [seats,a,b,axes_card,axes_card,card_empty,card_empty,card_univ,card_univ]
  omega

theorem posted (room : Fintype.card I + Fintype.card I ≤ Fintype.card T) (v : Eligible cfg s α o₀ y f C)
    (a : Seat A f.saved y.chart.live y.chart.price (weight α y.marks) P f.tree.toBed M)
    (z : Cache P f.bank All f.tree M) (p : Funded cfg γ N₀ f)
    (e : R₁*s ≤ cfg.threshold) (d : Clear f.bank All f.tree (R₁*s : ℕ)) :
    Quote cfg.threshold s R₁ P (newer P C) f.bank f.tree M
      (axes ∅ (o₀ ∆ f.saved.saved)) (axes ∅ C) := by
  have u : Rewrite.Witness P f.saved y.chart.live y.chart.price (weight α y.marks) := a.input
  obtain ⟨a',b',k,_⟩ := p.ledger.account
  refine ⟨z,p.normal,d,⟨a',b',k⟩,fees v u,rfl,markers v u,?_,e,?_⟩
  swap; · rw [u.mate]; exact terminal_room room
  rw [Reach,u.mate]
  rintro (i|i|i) t
  · simp at t
  · exact .inl (v.shallow i (by simpa using t))
  exact .inr (v.shallow i (by simpa using t))

def Strong (loc : Site T I K) :=
  ∀ {x y : Store (Axes T I) K}, (∀ i, x.m (y.m i) = x.m i) →
    (∀ {G : Type} {g : Axes T I → G} {dist : G → G → ℤ},
      Placed g dist x.toBed → (∀ i, dist (g i) (g i) = 0) → Placed g dist y.toBed) →
    loc.accepts x → loc.accepts y

def commit (f : Snapshot T I K) (u : Store (Axes T I) K) : Snapshot T I K :=
  ⟨f.saved,f.bank,u⟩

theorem fulfilled (x : Strong loc)
    (v : Eligible cfg s α o₀ y f C) (h : Actual A α y f)
    (a : Seat A f.saved y.chart.live y.chart.price (weight α y.marks) P f.tree.toBed M)
    (z : Transition cfg.threshold s (newer P C) f.bank f.tree u M N R₀)
    (p : Funded cfg γ N₀ f) (o : loc.accepts f.tree) :
    Restored cfg γ N₀ loc A α y s C f (commit f u) := by
  have w : Rewrite.Witness P f.saved y.chart.live y.chart.price (weight α y.marks) := a.input
  refine ⟨rfl,h.available,⟨newer P C,N,?_,z.cache⟩,⟨z.normal,p.ledger⟩,
    x z.roots (fun a b => z.position a b) o,?_⟩
  · dsimp only [commit]
    refine ⟨z.cache.toSheet,witness (f:=f) h v.toReview w,a.seen,a.correct,?_,?_⟩
    · intro i b
      rw [z.single (inl i) (by change P.mate _ = _; rw [w.mate];rfl)]
      exact a.price i b
    rw [z.law]
    exact Represents.relabel a.orient z.unit
  intro e _ t i k
  exact (z.clear i k).mono (by omega)

end
end FastLDMI.Tier.Tiny
