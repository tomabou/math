import NR53.GroveItem

/-! One variable-cost loop stores one table per root. A final scan restores the original postorder without re-running a matrix computation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Nested
open Finset

namespace Grove
variable {w : Grove} {r t i j k m : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {x : ι → Grove}
variable {s : ℝ} {z : ι → Request F}

def built (z : Request F) := z.1.logbook z.2.1 z.2.2 z.1.roots.1
def solve (z : Request F) := z.1.answers z.2.1 z.2.2

omit [Field F] [DecidableEq F] in
theorem budget (hs : 2 ≤ s) (z : ι → Request F) : Budget (fun i => (z i).1.bill s) :=
  fun i => (enough (fun i => (z i).1) i).trans ((z i).1.overhead_le hs)

theorem payment (hs : 2 ≤ s) (z : ι → Request F) :
    Paid F z (fun i => load (z i)) (fun i => (z i).1.bill s) := by
  let x := fun i => (z i).1
  have v := Paid.input (F:=F) (a:=z) (T:=fun i => (z i).1.bill s)
  exact v.pair (v.fst.seq (((paid_tops x).pair (paid_roots x)).mono
    (fun _ => overhead_le _ hs)))

set_option maxHeartbeats 1100000 in
theorem paid_loop (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Request F) (g : ∀ i, (z i).1.Sound) :
    Paid F (fun i => load (z i)) (fun i => built (z i)) (fun i => (z i).1.bill s) := by
  let n := fun i => (z i).1.roots.1
  let h := fun i => (z i).1.logbook (z i).2.1 (z i).2.2
  let U := fun i t => (z i).1.item s t
  let T := fun i => (z i).1.bill s
  let E := Mem (Value F)
  let x := fun i => load (z i)
  have b := budget hs.le z
  have a := Fixed.var (F:=F) (X:=Loaded F)
  refine Paid.amortized (n:=n) (s:=h) (U:=U) b (fun _ _ _ => enough_item _ _ _) 3
    (fun i => by simpa using (g i).total hs.le) (a.snd.snd.fst.paid x b)
    ((((Fixed.num 0).empty.pair (Fixed.lit 0).empty.empty).empty).paid x b) ?_
  let y := fun j : Tick n => ((x j.1,j.2.val),h j.1 j.2.val)
  have c : Budget (fun j : Tick n => U j.1 j.2.val) := fun _ => enough_item _ _ _
  have u := Paid.input (F:=F) (a:=y) (T:=fun j => U j.1 j.2.val)
  have v := u.fst.seq (paid_piece P hs (fun j : Tick n => z j.1)
    (fun j => j.2.val) (fun j => j.2.isLt))
  have k := Fixed.var (F:=F) (X:=((Loaded F × ℕ) × E) × Value F)
  exact (u.pair v).thenFixed
    (k.fst.snd.put (k.fst.fst.fst.snd.snd.snd.get k.fst.fst.snd) k.snd) c

theorem paid (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Request F) (g : ∀ i, (z i).1.Sound) :
    Paid F z (fun i => solve (z i)) (fun i => (z i).1.bill s) := by
  let X := Loaded F × Mem (Value F)
  have a := Fixed.var (F:=F) (X:=X)
  have p := Fixed.var (F:=F) (X:=X × ℕ)
  have u := p.fst.snd.get (p.fst.fst.snd.fst.get p.snd)
  have d := payment hs.le z
  exact (d.pair (d.seq (paid_loop P hs z g))).seq
    (a.fst.fst.fst.fst.fst.payTab (Fixed.lit 0).empty
      (u.snd.get ((u.fst.get p.snd).dec (.num 1))) _ (budget hs.le z)
      (fun i => (le_add_of_nonneg_right zero_le_one).trans
        (((z i).1.floor).trans ((z i).1.overhead_le hs.le))))

end Grove
end NR53.Nested
