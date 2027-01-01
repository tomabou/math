import FastLDMI.Tier.Tiny.Ticket

/-! # A price pass on the actual displayed snapshot -/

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

variable {ticketCost : ℕ}


def install (alg : Edit (Axes T I) K) (s : ℕ) (c : Record I) (Y : Bin (Axes T I) K)
    (u : Store (Axes T I) K) (d : Ticket T I) := do
  let x ← ref d.changed
  let y ← ref d.observed
  let f ← ref d.pairing
  let p ← ref d.old
  let q ← ref d.next
  let t ← alg s Y u x y f p q
  ref (Snapshot.mk c Y t)

def price (cfg : Solver T I K) (alg : Edit (Axes T I) K) : Pricer T I K := fun α s o C x => do
  let v ← ref x.snap
  let b ← ref x.marks
  let c ← ref v.saved
  let z ← ref c.saved
  let Y ← ref v.bank
  let u ← ref v.tree
  let d ← encode cfg.both cfg.right α b o z C
  install alg s c Y u d

theorem install_ok
    (room : Fintype.card I + Fintype.card I ≤ Fintype.card T)
    (a : Serves alg s R₁ ticketCost N₀ cfg.threshold)
    (x : Strong loc)
    (v : Eligible cfg s α o₀ y f C) (h : Actual A α y f)
    (u : Seat A f.saved y.chart.live y.chart.price (weight α y.marks) P f.tree.toBed M)
    (z : Cache P f.bank All f.tree M)
    (p : Funded cfg γ N₀ f) (o : loc.accepts f.tree)
    (e : R₁*s ≤ cfg.threshold) (d : Clear f.bank All f.tree (R₁*s : ℕ)) :
    (install alg s f.saved f.bank f.tree (request P C o₀ f.saved.saved)).Ensures
      (Restored cfg γ N₀ loc A α y s C f)
      (12+Tiny.bill ticketCost N₀ cfg.threshold R₁ s
        (axes (∅ : Finset T) (o₀ ∆ f.saved.saved)).card) := by
  have j := a (posted room v u z p e d)
  simp only [install,request,Ensures,bind_val,bind_time,ref_val,ref_time]
  obtain ⟨⟨N,R,t⟩,b⟩ := j
  refine ⟨?_,by omega⟩
  exact fulfilled x v h u t p o

theorem price_ok
    (b : Tail.Ready cfg N₀ u' γ) (room : Fintype.card I + Fintype.card I ≤ Fintype.card T)
    (a : Serves alg s R₁ ticketCost N₀ cfg.threshold)
    (x : Strong loc)
    (v : Eligible cfg s α o₀ y f C) (h : Actual A α y f)
    (p : Funded cfg γ N₀ f) (o : loc.accepts f.tree)
    (e : R₁*s ≤ cfg.threshold) (d : Clear f.bank All f.tree (R₁*s : ℕ)) :
    (price cfg alg α s o₀ C (display y f)).Ensures
      (Restored cfg γ N₀ loc A α y s C f)
      (100+N₀*130+Tiny.bill ticketCost N₀ cfg.threshold R₁ s (2*flips o₀ f.saved.saved)) := by
  obtain ⟨P,M,u,z⟩ := h.forest
  have j := install_ok room a x v h u z p o e d
  rw [support] at j
  have w : Rewrite.Witness P f.saved y.chart.live y.chart.price (weight α y.marks) := u.input
  have r := encode_val cfg.both cfg.right w o₀ C
  have t := encode_time cfg.both cfg.right α y.marks o₀ f.saved.saved C
    (n:=N₀) (by have := b.dimension.large; omega) (by have := b.space; omega)
  simp only [price,display,Ensures,bind_val,bind_time,ref_val,ref_time,r]
  exact ⟨j.1,by have := j.2; omega⟩

end
end FastLDMI.Tier.Tiny
