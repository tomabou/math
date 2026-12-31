import Rank2.OnlineBatch.Family

/-! A read-only request table may start constant or may share a
dictionary of paired values. The projections preserve the time bound. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {I J T α : Type} [Fintype I] {A B : Wire} {a c : ℕ}

structure Reader (I J : Type) [Fintype I] where
  read : I → Run J
  work : ∀ i, (read i).work ≤ limit (Fintype.card I)*16384
  peak : ∀ i, (read i).peak=0

namespace Reader

def view (d : Reader I J) (i : I) := (d.read i).val

def const (j : J) : Reader I J where
  read _ := .step j 8
  work _ := by simp only [Run.step,limit];omega
  peak _ := rfl

@[macro_inline] def projected (d : Slots I J) (f : J → T) : Reader I T where
  read i := let r := d.val.read i; ⟨f r.val,r.work+16,r.peak⟩
  work i := by
    have h := d.val.prepaid i d.property
    have hu := (d.val.read_cost i).1
    have ht := d.property
    simp only [limit] at *
    omega
  peak i := (d.val.read_cost i).2

@[macro_inline] def fromSlots (d : Slots I J) : Reader I J where
  read i := d.val.read i
  work i := d.val.prepaid i d.property
  peak i := (d.val.read_cost i).2

@[macro_inline] def access {p : J → Flow A B α} {v : T → α} (d : Reader I J) (i : I)
    (e : ∀ j, EF' (p j) v c a) :
    EF' (p (d.view i)) v c (limit (Fintype.card I)+a+1) :=
  EF'.fetch (fun _ => d.read i) rfl (d.work i) (d.peak i)
    (fun j h => by rw [view,← h];exact e j)

end Reader
end Rank2.Online
