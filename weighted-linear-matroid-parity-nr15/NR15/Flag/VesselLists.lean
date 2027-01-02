import NR15.Flag.Vessel
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
    {δ : ℝ} {C : Relay.Solver F}
open Station.Menu

variable {x₀ : Task F} {v₀ : State F} {u : Gift F} {w : Parcel F}
    {y z : ℝ}

open Ordered.Pale
def callers (u : Fold.Book F) (j : ℕ) :=
  (Torch.list (u,j,false),Torch.list (u,j,true))

def queues (u : Fold.Book F) := tab (Sail.base₀,Sail.base₀) u.2.1 (callers u)
def lists (x : Cabinet F) (M : Fold.Panel F) : Lists F :=
  (Torch.sheet x M,queues (Fold.book x))

theorem queues_at (q : Fold.Slot x) :
    queues (Fold.book x) q.val = (Torch.audience q false,Torch.audience q true) :=
  tab_in _ (callers (Fold.book x)) q.isLt

variable {M : ι → Fold.Panel F} {X : ι → Cabinet F} {n₀ : ι → ℕ}
    (r₀ : ∀ i, Level.Sound (n₀ i) (X i))

include r₀
theorem paid_queues :
    Paid F (fun i => Fold.book (X i)) (fun i => queues (Fold.book (X i)))
      (fun i => Level.rate (X i)) := by
  let w (j : Tick (Fold.slots X)) := (Fold.book (X j.1),j.2.val)
  let c (j : Tick (Fold.slots X)) := Fold.unit (X j.1)
  have u : Budget c := fun _ => Fold.unit_budget _
  have e (d : Bool) : Paid F w (fun j => Torch.list ((w j).1,(w j).2,d)) c := by
    have a : Fixed F (fun v : Fold.Book F × ℕ => (v.1,v.2,d)) :=
      Fixed.var.fst.pair (Fixed.var.snd.pair (Fixed.bit d))
    refine (a.paid w u).seq ((Torch.paid_list (T:=fun j => 2*c j) ?_ ?_).grow
      2 (fun j => by norm_num))
    · exact fun j => one_le_mul_of_one_le_of_one_le (by norm_num) (u j)
    intro j
    change (↑(2*(Level.directory (X j.1)).1:ℕ):ℝ) ≤ 2*Fold.unit (X j.1)
    push_cast
    exact mul_le_mul_of_nonneg_left (Fold.unit_slots (r₀ j.1)) (by norm_num)
  exact Fold.pay_slots (z:=fun i => Fold.book (X i)) (base:=(Sail.base₀,Sail.base₀))
    (f:=fun i => callers (Fold.book (X i))) r₀
    (by circuit) (Fixed.var.snd.fst.paid _ (fun _ => Level.rate_ge _))
    ((e false).pair (e true))

theorem paid_lists (g : Budget T)
    (q : ∀ i, Torch.clock (Slip.clear (M i)) = Fold.book (X i))
    (fee : ∀ i, (Torch.planFee (Slip.clear (M i)):ℝ) ≤ T i)
    (rate : ∀ i, Level.rate (X i) ≤ T i) :
    Paid F M (fun i => lists (X i) (M i)) T := by
  have c : Fixed F (Slip.clear (F:=F)) := by circuit
  have e : Fixed F (Torch.clock (F:=F)) := by circuit
  exact (c.paid M g).seq
    ((Torch.paid_prepare r₀ q g fee rate).pair
     (((e.paid _ g).congr q).seq ((paid_queues r₀).mono rate)))

end NR15.Flag.Aux.Vessel
