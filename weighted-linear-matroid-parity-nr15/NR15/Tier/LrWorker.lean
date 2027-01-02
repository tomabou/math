import NR15.Tier.LrActive
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair Matrix Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v N H Q : ℕ}
  {i j : Fin n} {Y : Type} {κ : Replace.Packet F} {m : Mem Bool} {μ : Fin n → Prop}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ} {α : ι → Y}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool} {y : ι → Schedule}
  {n₀ d₀ a₀ b₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {m₀ : ι → Bool}
  {w : ι → Mem ℤ} {X : ι → Grid F} {s : ι → Ids}


theorem pay_members (t : Budget S)
    (p : Paid F α f S) (r : Paid F α y S) (v : Paid F α q₀ S) (w : Paid F α t₀ S)
    (h : ∀ i, ((f i).1:ℝ) ≤ S i) :
    Paid F α (fun i => selected (f i) (y i) (q₀ i) (t₀ i)) S := by
  let X := (ℕ × Schedule) × ℕ × ℕ
  have j := Fixed.var (F:=F) (X:=X)
  have b : Fixed F (fun x : X × ℕ => matchesAt x.1.1.2 x.1.2.1 x.1.2.2 x.2) := by wireStep
  exact ((p.fst.pair r).pair (v.pair w)).seq (j.fst.fst.enumerate b _ t h)

theorem pay_task (d : 0 < δ) (t : Budget S)
    (p : Paid F α f S) (r : Paid F α y S) (v : Paid F α q₀ S) (w₀ : Paid F α t₀ S)
    (l₀ : Paid F α (fun i => times (f i) (y i)) S)
    (h : Paid F α h₀ S) (a : Paid F α a₀ S) (b : Paid F α b₀ S)
    (e : Paid F α m₀ S) (x : Paid F α X S)
    (s : ∀ i, Prepared (n₀ i) (a₀ i) (b₀ i) (N₀ i) (h₀ i) (Q₀ i) (f i) (y i))
    (j : ∀ i, 0 < a₀ i)
    (z : ∀ i, adjust δ (h₀ i) (unitFee (n₀ i) (a₀ i) (b₀ i) (N₀ i) (h₀ i)
          (f i) (y i) (q₀ i) (t₀ i)) ≤ S i) :
    Paid F α (fun i => runAt (task (f i) (y i) (times (f i) (y i))
      (h₀ i) (a₀ i) (b₀ i) (m₀ i) (q₀ i) (t₀ i) (X i))) S := by
  let c := fun i => task (f i) (y i) (times (f i) (y i)) (h₀ i)
    (a₀ i) (b₀ i) (m₀ i) (q₀ i) (t₀ i) (X i)
  let U := fun i => adjust δ (h₀ i) (unitFee (n₀ i) (a₀ i) (b₀ i) (N₀ i)
    (h₀ i) (f i) (y i) (q₀ i) (t₀ i))
  have l := fun i => (s i).charge (q:=q₀ i) (t:=t₀ i) d.le
  have cap : Budget U := fun i => (l i).1
  have Y := pay_members t p r v w₀ (fun i => (l i).2.trans (z i))
  have g : Paid F α c S :=
    (((p.pair l₀).pair Y).pair ((h.pair a).pair (b.pair w₀))).pair (e.pair x)
  exact g.seq ((pay_step (N₀:=N₀) (Q₀:=fun i => debt (n₀ i) (f i) (y i) (q₀ i) (t₀ i))
    d c cap (fun i => (s i).room d.le (j i))).mono z)

end NR15.Spur

