import NR15.Root.HiTicket
import NR15.Root.HiWeight

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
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

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]

open NR53.Skew NR53.Skew.Hubs Matrix
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
variable {D C G : Matrix (Fin n) (Fin n) F} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {K₀ : Grid F} {root : Fin n → Fin n}

variable {H : Form F (Fin n → F)} {b₀ : ℕ}
  {β γ : Spin.Structure (Fin n)} {μ : Fin n → Fin n} {Q P : Fin n → ℤ}
  {z₀ : Cabinet F} {d₁ : Gap (Fin n)}
  {ν' : Reprice.Task (Ordinary.Name p S) n}
open NR53.Repair

variable {c₁ : Postorder.Split.Table} {bit : Mem Bool} {Y : Grid F}

local notation "o₁" => office r p z v l u x
local notation "Y₀" => sheet r p z v l u x

set_option maxHeartbeats 970000 in
theorem stationary_measure (a₀ : Branched.Full A w L J S l (z,x,v) d₀) (b₀ : anchored z)
    (c₀ : Masks u J S) (e₀ : Tight A w L J S J S)
    (size : z.1.1.1.1.1 = n) (h₀ : Rounds.Summed z) :
    MeasuredBy n (Branched.start z 0) (Branched.start (resume Y₀).1.1 0) := by
  obtain ⟨_,_,_,_,m⟩ := source a₀ c₀ e₀ size
  have w := m.align
  let a := compileJob (revision n r p v l u (Restart.normalized z x).1,
      (Restart.normalized z x).2)
  have f : Outline n (Restart.normalized z x).2 (bundle n r p z v l u x).2.2 :=
    Outline.trans (g:=a.1) ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩ (Outline.job a)
  have q : Outline n (Restart.normalized z x).2 (o₁).1.tape := by
    have y : sent Y₀ = bundle n r p z v l u x := by rw [sent_eq,size];rfl
    change Outline n _ (refolded (copy (sent Y₀)) (clips Y₀)).1.tape
    rw [y]
    exact f.trans (w.trace (c₁:=clips Y₀))
  have y := resumes a₀ b₀ c₀ e₀
  exact weigh_out (pack:=o₁) (catalog a₀ h₀ size) (sound a₀ b₀ size) m.reduce.2.2.2.1 q
    y.2.1 y.2.2.1 m.dimensions.1 (m.rebuild a₀ b₀ c₀ e₀)

end Logbook
end NR15.Root.High
