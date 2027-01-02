import NR15.Flag.DockPrint
import NR15.Flag.Scatter
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}

namespace Dock
variable {u' w' : Fin N → F} {y₀ : Contour e₂} {s₀ : Lane} {L₀ : Mem ℕ}

def active (K : ℕ) (l : Mem ℕ) (h : Lane) :=
  scatter (width h) (fun i => lift K l (label h i)) (fun i => i+1) (fun _ => 0)
def locator (code : Epoch.Codes) (n : ℕ) :=
  scatter n (Epoch.raw code) (fun i => i) (fun _ => (0:ℕ))
abbrev Chart := Mem ℕ × ℕ × Mem ℕ
def decode (v : Chart) (i : ℕ) := if i < 3*v.2.1 then v.2.2 i else i-3*v.2.1
def chart (e : Scene F N m x) (A : Mem ℕ) : Chart := (A,e.K,locator e.code N)

theorem raw_decode (A : Mem ℕ) (i : Fin N) :
    decode (chart e A) (Epoch.raw e.code i.val) = i.val := by
  rw [decode,ite_eq_left (show Epoch.raw e.code i.val < 3*(chart e A).2.1 from e.env.bound i)]
  change locator e.code N _ = _
  unfold locator
  refine scatter_on i.isLt ?_
  intro j u k
  have : (⟨j,u⟩:Fin N) = i := e.keys.inj k.symm
  exact congrArg Fin.val this

theorem physical_decode (A : Mem ℕ) (i : Fin N) :
    decode (chart e A) (e.uid i) = i.val := by
  rw [show e.uid i = Zone.physical e.K i.val from e.env.keys i]
  change ite (3*e.K+i.val < 3*e.K) _ _ = _
  rw [ite_eq_right (by omega)]
  exact Nat.add_sub_cancel_left _ _

theorem align (m : d₀.describes 0 M) (s : pack d₀ c i u')
    (p : d₀.lot 0 d i w') : pack d₀ d i w' := by
  rw [Contour.lot,columns] at p
  rcases p with (⟨j,_,rfl,_⟩|h)|⟨i₀,_,rfl,a,b⟩
  · exact False.elim (not_raw m s j rfl)
  · exact .inl h
  have k : e.ξ i₀.val < Zone.span e.K := by
    rw [e.env.keys i₀]
    have := i₀.isLt.trans_le e.fit.dim
    unfold Zone.physical Zone.span Scene.K;omega
  obtain ⟨j,u,h,_⟩ := arm_or_line m s k
  obtain rfl := e.keys.key_inj h
  exact .inr ⟨_,u,rfl,a,b⟩

structure Inserted (d : Contour e) (A : Mem ℕ) (ρ : Aux.Table F) (z : ℕ → Fin N → F) : Prop where
  stored : Aux.Stored e.A (Level.count x) z ρ
  fresh : ∀ c i v, pack d c i v → A i ≠ 0
  ready : ∀ c i v, d.lot 0 c i v → A i ≠ 0 →
    A i-1 < Aux.width ρ ∧ (c=true → A i-1 < Aux.height ρ) ∧ z (A i-1) = v

theorem Inserted.base {ρ : Aux.Table F} {z : ℕ → Fin N → F} {A : Mem ℕ}
    (h : Inserted d₀ A ρ z) (s : d₀.lot 0 c i u') (m : A i = 0) :
    ∃ j : Fin N, decode (chart e A) i = j.val ∧ (c=true → j.val < Level.count x) ∧ axis F j = u' := by
  rw [Contour.lot,columns] at s
  rcases s with (⟨j,_,rfl,p,rfl⟩|a)|⟨j,_,rfl,p,rfl⟩
  · refine ⟨j,raw_decode ..,fun u => (sort e j).mpr ?_,rfl⟩
    exact Or.resolve_left p (by simp [u])
  · exact False.elim (h.fresh _ _ _ (.inl a) m)
  refine ⟨j,physical_decode ..,fun u => (sort e j).mpr (Or.resolve_left p (by simp [u])),?_⟩
  exact (bare (fun u => h.fresh _ _ _ (.inr ⟨j,u,rfl,p,rfl⟩) m)).symm

namespace Layout
variable (u₀ : Layout y₀ s₀) {K : ℕ} {f : Mem ℕ}
    (g : Maps (pack y₀) (pack d₀) π (lift K f))
include g u₀

theorem unroute {j : ℕ} (h : j < width s₀) :
    active K f s₀ (lift K f (label s₀ j)) = j+1 := by
  apply scatter_on h
  intro l w r
  have t := g.inj _ _ ⟨_,_,u₀.read h⟩ ⟨_,_,u₀.read w⟩ r
  exact congrArg Nat.succ (u₀.inject _ _ w h t.symm)

theorem via {j : ℕ} (h : pack d₀ c j w') :
    ∃ i, i < width s₀ ∧ lift K f (label s₀ i) = j ∧ active K f s₀ j = i+1 ∧
      (c=true → i < height s₀) := by
  obtain ⟨k,v,u,rfl,_⟩ := g.from_range _ _ _ h
  obtain ⟨i,n,rfl⟩ := u₀.find _ _ _ u
  exact ⟨_,n,rfl,u₀.unroute g n,fun t => (u₀.ink _ n).mpr ⟨v,t ▸ u⟩⟩

theorem inserted {ρ : Aux.Table F} {G₂ : Grid F} (m : d₀.describes 0 M)
    (h : Aux.Updated e.A (Level.count x) π u₀.value (print (job e₂ s₀ G₂)) ρ) :
    Inserted d₀ (active K f s₀) ρ (π ∘ u₀.value) := by
  refine ⟨h.2,?_,?_⟩
  · intro c j v k
    obtain ⟨i,_,_,r,_⟩ := u₀.via g k
    rw [r];omega
  intro c j v k r
  have a : ∃ i, i < width s₀ ∧ lift K f (label s₀ i) = j := by
    by_contra! t
    exact r (scatter_off (fun i l => (t i l).symm))
  obtain ⟨i,n,rfl⟩ := a
  have p := g.send _ _ _ (u₀.read n)
  obtain ⟨j',_,_,h₀,t⟩ := u₀.via g (align m p k)
  rw [u₀.unroute g n] at h₀
  obtain rfl := Nat.succ.inj h₀
  rw [u₀.unroute g n,Nat.add_sub_cancel,Aux.width,Aux.height,h.1]
  exact ⟨n,t,m.good.valid _ _ _ _ _ (subset _ _ _ _ p) k⟩
end Layout
end Dock
end NR15.Flag.Aux.Vessel.Win

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}

namespace Dock
abbrev Active := ℕ × Mem ℕ × Lane
abbrev Loc := Epoch.Codes × ℕ
variable {I : Type} {T : I → ℝ}
theorem paid_active {v : I → Active} (b : Budget T)
    (w : ∀ i, ((width (v i).2.2):ℝ) ≤ T i) :
    Paid F v (fun i => active (v i).1 (v i).2.1 (v i).2.2) T :=
  pay_scatter (show Fixed F (fun x : Active => width x.2.2) by circuit)
    (show Fixed F (fun x : Active × ℕ => lift x.1.1 x.1.2.1 (label x.1.2.2 x.2)) by circuit)
    (show Fixed F (fun x : Active × ℕ => x.2+1) by circuit)
    (show Fixed F (fun _ : Active => fun _ : ℕ => (0:ℕ)) by circuit) b w

theorem paid_locator {v : I → Loc} (b : Budget T) (w : ∀ i, ((v i).2:ℝ) ≤ T i) :
    Paid F v (fun i => locator (v i).1 (v i).2) T :=
  pay_scatter (show Fixed F (fun x : Loc => x.2) by circuit)
    (show Fixed F (fun x : Loc × ℕ => Epoch.raw x.1.1 x.2) by circuit)
    (show Fixed F (fun x : Loc × ℕ => x.2) by circuit)
    (show Fixed F (fun _ : Loc => fun _ : ℕ => (0:ℕ)) by circuit) b w
end Dock
end NR15.Flag.Aux.Vessel.Win
