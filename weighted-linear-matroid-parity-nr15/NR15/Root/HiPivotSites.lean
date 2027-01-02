import NR15.Root.HiChartMove
import NR15.Mast.Stature
import NR15.Crest.Reset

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

local notation "Y₀" => sheet r p z v l u x

set_option maxHeartbeats 1650000 in
theorem pivot_here (a₀ : Branched.Full A w L J S l (z,x,v) d₀) (b₀ : anchored z)
    (c : Masks u K T) (e : Tight A w L J S K T)
    (size : z.1.1.1.1.1 = n) (g₀ : Local L S z) :
    Local L T (resume Y₀).1.1 := by
  obtain ⟨δ,res,cov⟩ := (local_rewrite (show Window.axes z = n from size)).mp g₀
  obtain ⟨τ,B,s,C,M,file,h,b,j⟩ := scenery a₀ size res
  obtain ⟨h₀,_,a⟩ := strip_latched b h j
  have co := colors_from a₀ file b.side
  have q := (pressOK a₀ b₀ c e).clipped.1
  have y : sent Y₀ = request r p z v u
      (transition (revision n r p v l u (prior n (Branched.start z 0) x).1,
        (prior n (Branched.start z 0) x).2)) := by
    rw [sent_eq,Restart.normalized,size]
    rfl
  change Local L T (convert (refolded (copy (sent Y₀)) (clips Y₀))).1
  rw [y] at q ⊢
  exact chart_move file h₀ a b.twin co cov c e q

theorem pivot_local (a₀ : Branched.Full A w L J S l (z,x,v) d₀) (b₀ : anchored z)
    (c : Masks u K T) (e : Tight A w L J S K T)
    (p₀ : 0 < p) (g₀ : Local L S z) :
    Local L T (resume Y₀).1.1 := by
  let : NeZero z.1.1.1.1.1 := ⟨(Mast.positive a₀ p₀).ne'⟩
  exact pivot_here a₀ b₀ c e rfl g₀

open NR15.Tier.Market NR15.Digit NR15.Flag.Renew NR53.Substitute.Pool

theorem pivot_place {t : Stage F} {x : Digit.Frame F} {g : ℕ} {o : Root.Output}
    (m : Crest.Marked t x) (a : Root.Correct t x g o) (j : Situated t x) :
    Local (t.read x).dual (chosen t.rows (Crest.answer t x o).2)
      (warehouse (Crest.pivot t x o)) :=
  pivot_local m.stored.full m.stored.ordered (masks t _) (m.permitted a).changes
    t.bounds.2.2.2.1 j

end Logbook
end NR15.Root.High
