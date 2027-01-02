import NR15.Handoff.View
import NR15.Handoff.Pick
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}


open NR53.Contacts.Remap.Trail

def patch (f : Mem Bool) (n b : ℕ) (A B V : Grid F) : Grid F :=
  write true (ids f n) b B (write false (ids f b) n A V)

theorem Advance.patch (q : Advance S C g g' G) (w : See b S g K A)
    (m : Marked (S \ C) f) (e : See b C g' (transport G K) V)
    (u₀ : Mouth.Lists B n (ids f b).1 (fun k => G *ᵥ fromRows (ids f b) A k))
    (v₀ : Mouth.Lists W b (ids f n).1 (fun k => G *ᵥ fromCols b (ids f n) A K k)) :
    See b S g' (transport G K) (Handoff.patch f n b B W V) := by
  intro i x j y t g₀
  let Z := write false (ids f b) n B V
  change peek true (write true (ids f n) b W Z) j.val i.val = _
  by_cases l : f j.val
  · obtain ⟨k,u,h⟩ := (ids_spec f n).all _ j.isLt l
    have h₀ := active (s:=true) (V:=Z) (A:=W) (ids_spec f n) t u
    rw [h] at h₀
    exact h₀.trans ((v₀ i t _ u).trans (q.cols w h ((m j).mp l) x g₀))
  rw [passive (ids_spec f n) l]
  change peek false Z i.val j.val = _
  by_cases k : f i.val
  · obtain ⟨o,u,h⟩ := (ids_spec f b).all _ t k
    have h₀ := active (s:=false) (V:=V) (A:=B) (ids_spec f b) j.isLt u
    rw [h] at h₀
    exact h₀.trans ((u₀ j j.isLt _ u).trans (q.rows w h ((m i).mp k) y g₀ t))
  unfold Z
  rw [passive (ids_spec f b) k]
  have m₀ : i ∈ C := by by_contra u; exact k ((m i).mpr ⟨x,u⟩)
  have m₁ : j ∈ C := by by_contra u; exact l ((m j).mpr ⟨y,u⟩)
  exact e _ m₀ _ m₁ t g₀


end NR15.Handoff
