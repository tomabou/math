import NR15.Root.HiAges
import NR15.Root.HiOld
import NR53.UncutResetResume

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

open NR53.Phys.Reader.Collect.Balance

def patched (a : Branched.Sheet F) (W : Grid F) :=
  let v := (Restart.resume a).1.1
  sparseShade a.1.1.1.1.1.1 a.1.1.1.1.1.2 (Branched.start (Window.control v) 0)
    (Restart.sparseInput a).2 (Restart.press a).2 (Restart.limited a).1.2 W v.1.1.1.2.2.2

open Uncut

theorem trace_thin (a : Pile F) (k u : ℕ) : Cedar.trace a u k = Cedar.trace (thinPile a) u k := by
  induction k generalizing a u with
  | zero => rfl
  | succ k ih =>
    rw [Cedar.trace,Cedar.trace,ih]
    rfl

theorem sparse_book {t₀ : Replace.Packet F} (z : Depot F)
    (h : Panorama n d (Branched.start z 0) f g t₀) :
    Panorama n d (Branched.start (Window.control z) 0) f g t₀ := by
  refine ⟨h.left,h.right,h.dup,⟨h.book.marked,?_⟩,h.pass⟩
  intro i
  exact (h.book.read i).trans (trace_thin (z.2 i.val) _ _)

set_option maxHeartbeats 520000 in
theorem post_grid (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₁ : Branched.anchored z)
    (c₀ : Masks u J S) (e₀ : Tight A w L J S J S) (h₀ : Rounds.Summed z)
    (b : Window.Stored z K₀)
    (size : z.1.1.1.1.1 = n) (G₀ : Guide n f (initialArchive z) x 2)
    (w₀ : Cedar.Legal n f)
    (t₁ : ∀ i : Fin n, count (initialArchive z) i (initialArchive z).1 ≤ count f i f.1 + 2) :
    let q := sheet r p z v l u x
    Window.Stored (Restart.resume q).1.1 (patched q K₀) := by
  let q := sheet r p z v l u x
  obtain ⟨τ,B,s,α,d₁⟩ := source a₀ c₀ e₀ size
  have e := d₁.panorama a₀ b₁ c₀ e₀ G₀ w₀ t₁
  have r₀ := resumed_grid a₀ b₁ c₀ e₀
  have sz : Window.axes z = n := size
  obtain ⟨C,w₁⟩ := illustration a₀ size (sz ▸ b.grid)
  refine ⟨?_,r₀.order,r₀.depth⟩
  have y₀ : Window.axes (Restart.resume q).1.1 = n := d₁.dimensions.1
  have b₀ := (control_backed (supported a₀ b₁ c₀ e₀ h₀).ready).2.1
  rw [control_normal] at b₀
  have y : Uses n (Restart.normalized z x).2 (limited q).1.2 := by
    rw [← size];exact b₀
  have m := (sparse_book _ e).sparse_result y w₁.grid.value (office r p z v l u x).2.2
  change Window.Displays (Window.axes (Restart.resume q).1.1) (Restart.resume q).1.1 (patched q K₀)
  rw [y₀]
  have h := d₁.presented a₀ b₁ c₀ e₀ w₁ e m
  have p₀ : (bundle n r p z v l u x).2.2 = (Restart.press q).2 := by rw [← size]; rfl
  rw [p₀] at h
  unfold patched
  have zq : q.1.1.1.1.1.1 = n := size
  rw [zq]
  exact h

end Logbook
end NR15.Root.High
