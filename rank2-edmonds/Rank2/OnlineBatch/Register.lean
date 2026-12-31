import Rank2.OnlineBatch.DyeProgram
import Rank2.OnlineBatch.Tags
import Rank2.Large.Survey

/-! The two-component labeling returned by the initial survey.
The column set used by the second trial is shared with the cut pass.
Its identification with the logical set is solely a proof field. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m r c : ℕ} {I : Type}

abbrev Part (m r : ℕ) := Dye.Partition (r^8) (Line m)

structure Registered (m r : ℕ) where
  part : Part m r
  marks : Badge m (Fin (part.count+1))

namespace Registered

def logical (u : Registered m r) : Large.Batch.Named m r :=
  ⟨u.part.logical,u.marks.logical⟩

theorem target_eq (u : Registered m r) : u.part.inner = u.logical.A :=
  u.part.inner_eq

theorem length (u : Registered m r) :
    u.part.count+2 ≤ Assemble.colours (r^8) := by
  have := u.part.upper
  unfold Dye.Partition.count Assemble.colours
  omega

@[noinline, nospecialize] def stamp (t : Part m r)
    (hc : limit (Assemble.colours (r^8))+limit m+20 ≤ c := by decide) :
    EF' (Large.Batch.Survey.stamp (I:=I) (r:=r) t.logical) logical c 22 := by
  have hw : t.count ≤ Assemble.colours (r^8) := by
    have := t.upper
    unfold Dye.Partition.count Assemble.colours
    omega
  have hl := limit_mono hw
  exact (tag t.thin (by change limit t.count+_+_ ≤ c;omega)).map
    (out:=logical) (f:=fun v => (⟨t.logical,v⟩ : Large.Batch.Named m r)) (fun v => ⟨t,v⟩) (fun _ => rfl)

end Registered
end Rank2.Online.Batch
