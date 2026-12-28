import GMP.Panels.RegistryRead
import GMP.Panels.Interface

/-!
# Individual deletion from the registered active set
-/

namespace GMP.Panels.Registry

open GMP.Cost GMP.Structures.Mutations Colors

variable {S : Type} (p : Listener S)

def erase (z : State S × Dispatch.Delete) : Run (State S) :=
  let i := z.2.2
  Cost.bind (read z.1.1.2.1 i (false,0,0)) fun m =>
  Cost.bind (frame p ((z.1.1,i),z.1.2,false,i,m.2.1)) fun t =>
  let r := frame Colors.erase ((t.1.1.1,t.2),t.1.1.2,t.1.2)
  (((r.1.1.1,r.1.2),r.1.1.2),r.2)

theorem erase_checked (h : Checked Bit p) : Checked Bit (erase p) := by
  certify_cost [Checked.frame (W := (Palette × Store) × ℕ) h,
    Checked.frame (W := Palette × S) Colors.erase_checked]

variable {p} {n k c : ℕ} {u : Front (Fin n)} {φ : Equiv.Perm (Fin n)}
  {i : Fin n} {R : Model S} {s : State S}

theorem Registration.erase (h : Registration R u φ s k)
    (funded : Funded p (Legal n) R c) (active : u.keep i = true) (depth : ℕ) :
    let z := Registry.erase p (s,depth,i.val)
    ∃ k', Registration R (u.erase i) φ z.1 k' ∧
      z.2 + allowance c (u.erase i) k' ≤ allowance c u k + (c+80) := by
  let v := physical φ u
  let cmd : Command Row := (false,row v i)
  obtain ⟨k',next,pay⟩ := funded.change (c := cmd) h.active (legal _)
    (legal (v.erase i)) (rows_erase (u := v) active)
  simp only [Registry.erase,Cost.bind,(h.lists.read i).2,frame]
  refine ⟨k',⟨h.index,h.lists.erase i,next⟩,?_⟩
  have drop := Nat.mul_le_mul_left (2*c+40) (u.relabel_mono _ (u.refines_erase i))
  change (p (s.2,false,i.val,((physical φ u).tint i).val)).2 + k' ≤ _ at pay
  change 1+((p (s.2,false,i.val,((physical φ u).tint i).val)).2+3+1)+1 + _ ≤ _
  unfold allowance
  omega

end GMP.Panels.Registry

