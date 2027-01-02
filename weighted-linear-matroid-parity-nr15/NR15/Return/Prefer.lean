import NR15.Return.Place
import NR15.Return.Usable
import NR15.Return.Select
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Branched.Restitch NR53.Skew
open NR53.Postorder NR53.Postorder.Split NR53.Wedge.Spin.Crop
variable {f g : Refill.File F} {a : Fin m ↪ Fin n} {i j₀ : Fin m}
  {c : Upper (Fin n)} {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {G K : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ : Replace.Packet F}
  {Z : Set (Fin n)} {z : Shelf F}

variable {S₀ : Selection t.rows} {u : Data F}
variable [NeZero n] {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}

variable {η : Reprice.Task (Ordinary.Name t.pairs X.live) m}

def crate (u : Data F) : Refill.File F := (((0,u.1.2.2.1.1),fun _ _ _ => 0),u.1.1.2.1)
namespace Base
variable (v : Base t X S₀ u n e c r ρ π τ s Q A₀ K)
include v

theorem preference
    (p₀ : Placed η ((layout e).restrict v.seats.sub) a (copy (order t u)).1 (copy (order t u)).2.1 (copy (order t u)).2.2) :
    Restitch.Priority (package (copy (order t u))).1 m := by
  have g := v.stored.rated (crate u) rfl (fun i _ => v.shelf.fees i)
  apply Reindex.priority (a:=a) _ g.fair.priority
  have d := p₀.maps.includes v.scene.space.aligned
  have h := v.shelf.tape.taped.span
  rw [zero_add,← v.shelf.length] at h
  refine ⟨p₀.assigned.slots,?_,?_,?_⟩
  · exact fun o k i t => d (h.inside o (Nat.zero_le _) k i t)
  · intro o k
    obtain ⟨i,b,e₀⟩ := h.active o (Nat.zero_le _) k
    obtain ⟨j,l⟩ := d (h.inside o (Nat.zero_le _) k i e₀)
    exact ⟨j,l.symm ▸ b⟩
  · exact fun i => (congrFun p₀.assigned.fees i).symm

end Base

end NR15.Port
