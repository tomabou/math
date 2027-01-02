import NR15.Arch.Limits
import NR15.Firth.Record
import NR15.Cone.Commit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cone

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false


variable {δ s₀ : ℝ} {N H B G : ℕ}
local notation "Y₀" => sheet r p z v l u x

theorem ends (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (c : Masks u K T) (e : Tight A w L J S K T)
    (y : Press.Grant δ Y₀ H N G B s₀)
    (r₀ : z.1.1.1.1.2 ≤ H*H) :
    Arch.Limits (Contact.feed Y₀) (Contact.order (sent Y₀)) H G := by
  obtain ⟨_,q,t,_⟩ := after_press_numbered a₀ c e
  have b : Press.span Y₀ = z.1.1.1.1.1 := y.old.ready.1.1.1
  exact ⟨y.pos,y.width,y.old.ready.1.1.2.1,y.thin,y.length,t.trans_eq b.symm,q.trans r₀⟩


end NR15.Cone
