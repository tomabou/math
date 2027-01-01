import FastLDMI.Tier.Request.Prepare

/-! # Complete opening clips all branches from an arbitrary valid physical cache -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Request
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service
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

variable [DecidableEq K]
  {J₀ : Finset (Fin r.len)} {z₀ : Route.Locus policy j.events}



theorem dense_pivot (a₀ : Axis T) (b₀ : Axis I) (mode : Adapt.Mode)
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H M₀ u' s')
    (d : Admits (Axes T I) policy H r.len) (v₁ : policy.limit = none)
    (s : Selects want U Y u₀ z₀ j.axis t J₀)
    (y : Seat A c U p w P u₀.toBed M)
    (e : Stream.Output r policy u₀ Y a b x j l d₁)
    (q : z₀.stage 0 = x) (z : z₀.contact = Route.roots (z₀.stage 0))
    (o : z₀.stage j.tape.length = beginFrom u₀ Y) (m₀ : ℕ) :
    let p₀ := Service.pivot a₀ b₀ r h.installation.pos g₀ mode H c p w x j (t,J₀)
    Normal m₀ p₀.val.2.bank All p₀.val.2.tree := by
  subst x
  have g := Reform.geometry e d.bound
  have u := Install.run_spec a₀ b₀ s.2.2.2 h.installation z o y e.material g mode
  dsimp only
  rw [Service.pivot_val]
  exact u.1.full m₀ v₁

theorem dense_continue (mode : Adapt.Mode)
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H M₀ u' s')
    (d : Admits (Axes T I) policy H r.len) (v₁ : policy.limit = none)
    (s : Solves pick a₀ b₀ r policy tax)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M) (v : Cache P Y All u₀ M)
    (goal : want = true → Success y) (e : Stream.Output r policy u₀ Y a b x j l d₁) (m₀ : ℕ) :
    let p₀ := Service.continueAt a₀ b₀ r h.installation.pos g₀ mode H pick want U p w ⟨c,Y,u₀⟩ (x,j)
    Normal m₀ p₀.val.2.bank All p₀.val.2.tree := by
  obtain ⟨z,q,m,o⟩ := Replay.coordinates e
  have u := m.trans (congrArg Route.roots q.symm)
  have g := (s y v n goal e z q u o).1
  exact dense_pivot a₀ b₀ mode h d v₁ g y e q u o m₀

theorem dense (mode : Adapt.Mode)
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H M₀ u' s')
    (d : Admits (Axes T I) policy H r.len) (v₁ : policy.limit = none)
    (s : Solves pick a₀ b₀ r policy tax)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M)
    (v : Cache P Y All u₀ M) (ledger : Inventory.Account policy.threshold Y All a b)
    (goal : want = true → Success y) (m₀ : ℕ) :
    let p₀ := Service.run a₀ b₀ r h.installation.pos g₀ mode H pick policy want U p w ⟨c,Y,u₀⟩
    Normal m₀ p₀.val.2.bank All p₀.val.2.tree := by
  obtain ⟨_,_,e,_⟩ := Stream.expand_spec r d.depth v ledger d.bound h.opening
  exact dense_continue mode h d v₁ s n y v goal e m₀

end
end FastLDMI.Tier.Request
