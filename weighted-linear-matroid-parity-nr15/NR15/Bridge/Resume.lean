import NR15.Bridge.Event
import NR53.ResetFull
import NR15.Crest.Reset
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
open NR53.Branched.Refill NR53.Phys.Reader NR53.Phase NR53.Substitute.Pool
variable [NeZero n]
variable {pack : Package F} {old newer labels : Mem Bool} {tags : Mem ℕ}
  {cut₀ cap : ℕ} {dep : Depot F} {u : Ordinary.Answer}

variable {d₀ : Packing.IndexStack F}
theorem resume_core (a₀ : Branched.Full A (markedCost c J) L J S l (dep,x,v) d₀)
    (h₀ : anchored dep)
    (f : NR53.Feasible A (markedCost c J) L J S)
    (no : Root.NoNeutral A (markedCost c J) L J S)
    (ms : Masks u K T) (e : Tight A (markedCost c J) L J S K T) :
    Relevant A L c J K T u (rejoin (along (Branched.sheet r p dep v l u x))) := by
  obtain ⟨n,τ,γ,q,Q,B,H,g,h⟩ := fresh a₀ f no ms e
  have y := pressOK a₀ h₀ ms e
  exact ⟨n,τ,γ,q,Q,B,H,Supports.refold
    (U:=copy (sent (Branched.sheet r p dep v l u x)))
    (S₀:=clips (Branched.sheet r p dep v l u x)) g y.clipped.1,h⟩

variable {t : Digit.Stage F} {s₀ : Digit.Frame F} {g₀ : ℕ} {o : Root.Output}
open NR15.Crest NR15.Flag.Renew
theorem pivot (m : Crest.Marked t s₀) (v : Root.Correct t s₀ g₀ o) (U : ℕ)
    [NeZero (Digit.width (Crest.pivot t s₀ o))] :
    let u := Crest.answer t s₀ o
    let y := Crest.pivot t s₀ o
    ∃ (τ : Reprice.Task (Ordinary.Name t.pairs (chosen t.rows u.2)) (Digit.width y)), ∃ R W,
      Event τ t.array.matrix t.charge (t.read s₀).dual (chosen t.pairs u.1)
        u s₀.2.1 u.1 U y.1.2.2.1 R W := by
  let u := Crest.answer t s₀ o
  have h := m.stored.full
  have a := (m.permitted v).changes
  have b := m.unique
  rw [m.marks] at h a b
  have k := resume_core h m.stored.ordered m.feasible b (masks t u) a
  rw [← m.marks] at k
  have f : Observe (chosen t.pairs u.1) (chosen t.pairs s₀.2.1) (chosen t.pairs u.1) :=
    ⟨Finset.sdiff_subset,Finset.disjoint_left.mpr (fun _ h k => (Finset.mem_sdiff.mp h).2 k)⟩
  exact relevant k ‹NeZero (Digit.width (Crest.pivot t s₀ o))› (m.permitted v).stored.ordered f U


end NR15.Bridge
