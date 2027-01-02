import NR15.Domino.Bridge
import NR15.Shore.Gate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Quay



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


open NR53.Repair.Actual.Middle
variable {a₁ : Layout p T m}
  {C : Matrix (Fin n) (Fin n) F}


open NR15.Tangent NR15.Wade NR15.Root.High.Logbook
open NR15.Cone
set_option maxHeartbeats 1500000

open NR53.Skew NR53.Substitute.Pool
open NR15.Contact
variable {N : Matrix (Fin n) (Fin n) F} {V : Selection p} {cost : Fin p → ℤ}


theorem entry {y : Branched.Sheet F} {e' : Fin (Contact.size (sent y)) ↪ Fin n}
    (b : Contact.Port y a J K T N e')
    (d₀ : (resume y).1.1.1.1.1.1.1 = m)
    (l₀ : ∀ j, Contact.address (sent y) j.val = (e j).val)
    (i j : Fin m) (v : e i ∈ Set.range a.leg) (u : e j ∈ Set.range a.leg) :
    N (e i) (e j) = readable m (resume y).1.2.1 i j := by
  have h := d₀.symm.trans (Contact.shape y).1
  clear d₀
  subst m
  have a₀ : e' = e :=
    Function.Embedding.ext fun i => Fin.ext ((b.rename.outputs.loc i).symm.trans (l₀ i))
  subst e'
  obtain ⟨i',p,r⟩ := b.rename.real (e i) v
  obtain ⟨j',q,s⟩ := b.rename.real (e j) u
  obtain rfl := e.injective p
  obtain rfl := e.injective q
  change _ = Contact.actual y i' j'
  rw [Contact.actual_eq,b.rename.outputs.entry,ite_eq_left r,ite_eq_left s]

theorem fixed {G : Matrix (Fin n) (Fin n) F} (C : Matrix (Fin n) (Fin n) F)
    (p : ∀ k, G i k = (1 : Matrix (Fin n) (Fin n) F) i k)
    (q : ∀ k, G j k = (1 : Matrix (Fin n) (Fin n) F) j k) :
    Repair.transport G C i j = C i j := by
  simp [Repair.transport,Matrix.mul_apply,p,q,Matrix.one_apply]


end NR15.Quay
