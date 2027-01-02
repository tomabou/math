import NR15.Bridge.Placed
import NR15.Bridge.Pivot
import NR53.PressAfter
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bridge

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}
open NR53.Repair NR53.Repair.Actual.Forest
variable {G : Matrix (Fin n) (Fin n) F}
open NR53.Repair.Actual NR53.Phys NR53.Wedge.Spin.Crop
variable {m : ℕ} {e : Fin n ↪ Fin m} {a₀ : Layout p S m} {a₁ : Layout p T n}
  {α₀ : Spin.Structure (Fin m)} {π₀ ρ₀ q₀ s₀ : Fin m → ℤ}
  {B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M₀ N₀ : Matrix (Fin m) (Fin m) F} {H₀ : Form F (Fin m → F)}
  {Z₀ : List (Fin m)} {P₀ : FamilyOut F (Fin m)} {b₀ : Bool}
  {D : Matrix (Fin n) (Fin n) F}
  {W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {φ : (Fin n → F) →ₗ[F] (Fin m → F)}
variable {τ ν : Reprice.Task (Ordinary.Name p T) n}
  {v : Addr} {l : Ordinary.Answer} {d k : ℕ} {x : Tableau F}
  {z : Front.Cabinet F} {q' : Fin n → ℤ}
  {B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open NR53.Branched.Restart
open scoped Classical
open NR53.Front NR53.Repair.Actual.Middle
variable {R : Matrix (Fin n) (Fin n) F}
  {W' : (Fin n → F) →ₗ[F] (Fin n → F)}
open NR53.Phase NR53.Branched.Refill
variable {u : Ordinary.Answer} {dep : Depot F} {d₀ : Packing.IndexStack F}

def Relevant (A : Mat F r p) (L : Prices r h) (c : Fin p → ℤ)
    (J K : Selection p) (T : Selection r) (u : Ordinary.Answer) (R : Package F) :=
  ∃ (n : ℕ) (τ : Reprice.Task (Ordinary.Name p T) n)
    (γ : Spin.Structure (Fin n)), ∃ q Q B H,
    Supports A (markedCost c J) L K T u τ R γ q Q B H ∧
    History τ A L c J K q (mat B) (topForm H B)

set_option maxHeartbeats 2500000 in
theorem fresh (a₀ : Branched.Full A (markedCost c J) L J S l (dep,x,v) d₀)
    (f : NR53.Feasible A (markedCost c J) L J S)
    (no : Root.NoNeutral A (markedCost c J) L J S)
    (ms : Masks u K T) (e : Tight A (markedCost c J) L J S K T) :
    Relevant A L c J K T u (refresh (sent (Branched.sheet r p dep v l u x))) := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  have t : Quotes.Exact dep.1.1.1.1.1 (start dep 0) x.2 := a₀.split
  rw [sent_eq,h.filed.length]
  rw [h.filed.length] at t
  obtain ⟨α,a,_⟩ := h.archive k m t
  have tw : Branched.Twin (Branched.layout τ) (shades n x) := m.axes.symm ▸ m.pair
  have b : Reduced A (markedCost c J) L J S (Branched.layout τ) dep.1.1.1.1.2 v l (nowPrice n dep) (initialArchive dep)
      (Restart.normalized dep x) := by
    rw [Restart.normalized,h.filed.length]
    exact a.peeled g tw
  obtain ⟨β,r₀⟩ := b.2.1
  obtain ⟨q',r',_⟩ := r₀.change b.1 ms e
  obtain ⟨unit,t₀,gray⟩ := colors k h.filed a₀.sparse m
  let y := transition (revision n r p v l u (Restart.normalized dep x).1,(Restart.normalized dep x).2)
  have loc := locates (y:=y) h.filed b.1.names ms e.sub
  have lit (j : ↥T) : y.1.1.2.1 (((Branched.layout τ).restrict e.sub).unit j).val = true :=
    (Restart.stable b.1 ms e (not_unit _ _ e.sub j)).trans (unit ⟨j.val,e.sub j.property⟩)
  have gray' (j : ↥T) : y.1.1.2.1 (injectName τ e.sub (.inr j,true)).val = t₀ :=
    (Restart.stable b.1 ms e (not_gate τ _ _ ⟨j.val,e.sub j.property⟩)).trans (gray _)

  obtain ⟨M,p₀⟩ := exchange b.1 f no ms e
  have sep := r₀.sites.separate T
  have q := charge_deleted b.1 ms e r'.1 sep
  obtain ⟨m',τ',e',w',g'⟩ := loc.place lit ⟨t₀,gray'⟩ (markedCost c J) K
  obtain ⟨γ,Q,B,H,v₁,t₁⟩ := placed (xx:=(copy (request r p dep v u y)).1) p₀ rfl q w' g' (b.1.next ms e) r'.1 (b.1.twins tw ms e) sep
  exact ⟨m',τ',γ,_,_,_,_,v₁,t₁⟩


end NR15.Bridge
