import NR15.Cone.Priced
import NR15.Firth.Equal
import NR15.Firth.Opened
import NR15.Root.HiOld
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


open NR53.Repair.Actual.Middle
variable [NeZero n] {N H R₀ : ℕ} {grid : Grid F}
local notation "t₀" => removed n x (initialArchive z)

set_option maxHeartbeats 1200000 in
theorem beacon (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (dim : z.1.1.1.1.1 = n) (c : Masks u K T) (e : Tight A w L J S K T)
    (f₀ : NR53.Feasible A w L J S) (n₀ : Root.NoNeutral A w L J S)
    (read : Firth.Opened n z.1.1.1.1.2 b R₀ N H (Branched.start z 0) x)
    (shown : Window.Displays n z grid) (right : Exact n (t₀).1 (t₀).2)
    (bv : Archived (layout τ) α q (t₀).1 false (t₀).2)
    (a : Holds A w L J S (layout τ) z.1.1.1.1.2 v l (t₀).1)
    (y : ∀ i : Fin n, (t₀).1.1.2.1 i.val = true ↔ i.val < z.1.1.1.1.2) :
    Lamps n z.1.1.1.1.2 N H (qp J K) (t₀).1 (t₀).2 (touch (layout τ) (J ∆ K))
      (rawMask p r n v l u) grid := by
  obtain ⟨β,q',B,j⟩ := read.replay
  have k := Firth.origin right bv read.pages j
  have v₁ := priced bv a c e f₀ n₀ right y read.space k (read.depth _)
  obtain ⟨C,g⟩ := Root.High.Logbook.illustration a₀ dim shown
  refine ⟨v₁,?_,C,_,g.grid,?_⟩
  · obtain ⟨_,_,_,o,_⟩ := bv.stored
    have w := Pine.retained ⟨_,_,_,_,_,bv.length,o⟩ j (initial right (fun _ => False))
    exact fun k h i => (w.same k ⟨h,fun ⟨_,_,v⟩ => v⟩).col i
  have d := g.clean
  simp only [Restart.normalized,dim] at d
  exact d


end NR15.Cone
