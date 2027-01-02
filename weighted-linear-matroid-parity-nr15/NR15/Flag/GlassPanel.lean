import NR15.Flag.GlassTyped
import NR15.Root.MdOutside

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Skew NR53.Branched NR53.Branched.Refill
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open scoped Classical
variable {r ρ φ : Fin n → Fin n}
    {π τ s : Fin n → ℤ} {Q : FamilyOut F (Fin n)}
    {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A : Wedge.Form F (Fin n → F)} {L : Set (Fin n)}
    {α : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {z : Glass.Form F} {l : ℤ} {w : Fin n → Bool}
    {a₀ b₀ : Fin n} {h₀ : Bool}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Branched.Restart NR53.Phys
variable {p d₀ : ℕ} {S S₀ : Selection d₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {u₀ : ℕ → Set (Fin n) → Wedge.Form F (Fin n → F) → Prop}

open NR15.Root
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {X : Desk F} {z₀ : Mid.Shelf F}
    {a : Mem ℕ} {V U₀ : Grid F} {b : Addr} {m₀ : Mem F}

open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR15.Reel NR15.Filtered Matrix
variable [NeZero n] {K : Matrix (Fin n) (Fin n) F}

open NR53.Front NR53.Branched.Rescan
variable {f : Fin n → Fin n} {G : Fin n → FamilyOut F (Fin n)}

namespace Deck
variable (h : Unlit.Expanded e X.file c r τ Q A₀ A f G)
include h

theorem off (m : Mid.Shelf.Ok z₀ c φ ρ π τ w Q A₀ A)
    (g : Slice.Raw n w z₀.old D p₀)
    (x : K = Slice.fullTable z₀.old (topForm A A₀)) (i j : Fin n) (b : f i ≠ f j) :
    K i j = Spin.physical A i j := by
  let f₀ := orderTag n z₀.old
  have d : ¬f₀.Seen f₀.count i j := by
    rintro ⟨u,v,hi,hj⟩
    apply b
    apply h.group _ _
    apply m.tape.taped.kins (Nat.zero_le u) _ hi hj
    rw [zero_add,← m.length]
    exact v
  have y := (m.tape.routes m.length m.openAt).2 i (Set.mem_univ _) j (Set.mem_univ _)
  rw [ite_eq_right d] at y
  have a := Slice.travel g.tape (forestForm A A₀) le_rfl
  rw [x,Slice.fullTable,← a]
  exact y

theorem safe (u : ∀ i j, f i ≠ f j → K i j = Spin.physical A i j) :
    SoundAt (fun _ => (0:ℕ)) (evalAt n X.start.1.1.1.2) (currentPin n X.start) K := by
  rw [time h,pin h]
  intro i j _ b e
  rw [u i j b] at e
  exact (h.legal i j e).1

theorem mask (u : ∀ i j, f i ≠ f j → K i j = Spin.physical A i j) :
    Repair.mask h.hubs K = Spin.physical A := by
  ext i j
  rw [Repair.mask,Matrix.of_apply]
  split
  · next p => exact (h.same (congrArg Subtype.val p)).symm
  next p => exact u i j (fun l => p (Subtype.ext l))

theorem panel (v : Roots r f (rowBits n X.file.rows) τ (piles n X.start) K (mat A₀)) :
    Panel h.hubs r (Front.paint n X.start.1.1) (evalAt n X.start.1.1.1.2)
      (piles n X.start) K (mat A₀) := by
  rw [time h]
  refine ⟨v.alt,v.inject,v.trees,?_,v.valid,v.parity⟩
  rw [tower h]
  change ∃ P, Loaded h.hubs (Front.paint n (Branched.start (Restart.depot X.file X.addr X.mark) 0).1.1)
    τ _ P
  rw [Restart.paint]
  exact ⟨_,h.loaded⟩

theorem listed (v : Roots r f (rowBits n X.file.rows) τ (piles n X.start) K (mat A₀)) :
    Listed (fun _ => (0:ℕ)) r X.start K (mat A₀) :=
  ⟨_,_,inferInstanceAs (Fintype (Tips f)),inferInstanceAs (Fintype (Main f)),_,h.hubs,
    panel h v,pin h,fun _ _ _ => rfl⟩

theorem external (v : Roots r f (rowBits n X.file.rows) τ (piles n X.start) K (mat A₀))
    (u : ∀ i j, f i ≠ f j → K i j = Spin.physical A i j)
    (l : Uncut.change K (mat A₀) = topForm A A₀) :
    Uncut (topForm A A₀) r (piles n X.start) f (Spin.physical A) K (mat A₀) := by
  have a := (panel h v).exterior
  rw [l,mask h u] at a
  exact a

end Deck

end NR15.Flag.Glass
