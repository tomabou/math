import FastLDMI.Tier.Service.Debit

/-! # The costed request at a physical input, including restored packets -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Service
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux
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

variable {h γ : ℕ}

structure Budget (r : Axis (Axes T I)) (policy : Policy) (mode : Adapt.Mode)
    (g₀ : MM.Kernels) (ε S₀ T₀ B₀ C₀ : ℝ) (N₀ H M₀ u' s' h γ : ℕ) (tax : Tariff) : Prop where
  scale : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H M₀ u' s'
  window : Admits (Axes T I) policy H r.len
  rates : Currency B₀ C₀ ε N₀ γ
  tariff : Payment tax γ N₀ M₀
  fit : Fits N₀ r.len M₀ H u' s' h mode
  bound : policy.threshold ≤ M₀

def Accounted (m γ N M : ℕ) (Y : Bin (Axes T I) K) (v : ℕ) :=
  ∃ a b, Inventory.Account m Y All a b ∧ v = stowed γ N M a b

theorem accounted_unique {d e : ℕ} (p : Accounted m γ N₀ M₀ Y d)
    (q : Accounted m γ N₀ M₀ Y e) : d = e := by
  obtain ⟨a,b,h,rfl⟩ := p
  obtain ⟨c,d,k,rfl⟩ := q
  obtain ⟨rfl,rfl⟩ := h.unique k
  rfl

structure Result (A : Mat (Axes T I) K) (policy : Policy) (want : Bool)
    (U t : Finset T) (p : T → ℤ) (w : I → ℤ)
    (y₀ f : Snapshot T I K) (γ N M h i cost : ℕ) : Prop where
  location : Location y₀.tree f.tree
  scope : t ⊆ U
  two : want = true → t.card = 2
  none : want = false → t = ∅
  effect : Effect policy A y₀.saved U t p w f
  deeper : want = false → Continuation policy y₀ f
  expense : ∃ j, Accounted policy.threshold γ N M f.bank j ∧
    cost+j ≤ i+fee γ N M*(M*h + flips y₀.saved.saved f.saved.saved)

theorem account_done (b₀ : Budget r policy mode g₀ ε S₀ T₀ B₀ C₀ N₀ H M₀ u' s' h γ tax)
    (d : Done A policy want U t p w y₀ f a b l d₁)
    (e : Charge policy r.len a b l d₁ k n c₁ (flips y₀.saved.saved f.saved.saved))
    (time : c₂ ≤ amount B₀ C₀ ε tax N₀ r.len k H M₀ u' s' (a-l) (b-d₁) n c₁ mode) :
    Result A policy want U t p w y₀ f γ N₀ M₀ h (stowed γ N₀ M₀ a b) c₂ := by
  obtain ⟨a',b',f,y,q⟩ := d.stock
  rw [← r.length_eq] at q
  obtain ⟨s,u,g,v⟩ := d.effect
  exact ⟨d.location,s,u,g,v,d.deeper,
    ⟨_,⟨a',b',f,rfl⟩,Charge.paid b₀.rates b₀.fit e b₀.tariff b₀.bound y q time⟩⟩

theorem metered (b : Budget r policy mode g₀ ε S₀ T₀ B₀ C₀ N₀ H M₀ u' s' h γ tax)
    (s : Solves pick a₀ b₀ r policy tax)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M)
    (v : Cache P Y All u₀ M) (ledger : Accounted policy.threshold γ N₀ M₀ Y l)
    (goal : want = true → Success y) :
    let z := run a₀ b₀ r b.scale.installation.pos g₀ mode H pick policy want U p w ⟨c,Y,u₀⟩
    Result A policy want U z.val.1 p w ⟨c,Y,u₀⟩ z.val.2 γ N₀ M₀ h l z.time := by
  obtain ⟨a,d,e,rfl⟩ := ledger
  obtain ⟨_,_,_,_,_,f,x,h⟩ := run_spec mode b.scale b.window s n y v e goal
  exact account_done b f x h


end
end FastLDMI.Tier.Service
