import NR53.AxleDevice
import NR53.StrandIntake
import NR53.BundleListCore

/-! Deduplicate the actual grant stream by indexed writes. The sum of fan costs is over the image, once per coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand

variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}

open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}

def once (p : Cue.Pool) := (gather (fun _ => true) Reserve.blank p.2.1).1

theorem once_occurs : occurs (once p) i ↔ i ∈ Log.Renew.ids p.2.1 :=
  (clear_gather (fun _ => true) p.2.1 i).trans ((and_iff_left rfl).trans Cue.occurs_iff)

def volumeOf (m n : ℕ) (d : Ids) :=
  ∑ j ∈ range d.1, Reserve.count m n (d.2 j)

theorem once_total {A : Finset (Fin n)} (h : Log.Renew.ids p.2.1 = axes A) (m : ℕ) :
    volumeOf m n (once p) = ∑ i ∈ A, Reserve.count m n i.val := by
  have x : Set.InjOn (once p).2 (range (once p).1) := by
    intro i a j b
    exact (gather_spec (fun _ => true) blank_exact p.2.1).1.1 i
      (mem_range.mp a) j (mem_range.mp b)
  have z : Log.Renew.ids (once p) = axes A := by
    ext i
    rw [← Cue.occurs_iff,once_occurs,h]
  unfold volumeOf
  rw [← sum_image x]
  change ∑ j ∈ Log.Renew.ids (once p), Reserve.count m n j = _
  rw [z,axes,sum_image (Fin.val_injective.injOn)]

theorem paid_once (h : Budget T) (u : Paid F r q T)
    (l : ∀ i, ((q i).2.1.1:ℝ) ≤ T i) : Paid F r (fun i => once (q i)) T := by
  have v : Budget (fun _ : I => (1:ℝ)) := fun _ => le_rfl
  exact (Reserve.paid_gather (V:=fun _ => 1) (f:=fun _ _ => true)
    (Reserve.fixed_blank.paid r h) u.snd.fst h v (fun i => by rw [mul_one];exact l i)
    ((Fixed.bit true).paid _ (fun _ => le_rfl))).fst

end NR53.Reserve.Strand
