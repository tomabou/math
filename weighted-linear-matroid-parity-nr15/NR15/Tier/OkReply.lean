import NR15.Tier.OjPort
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open Recovery.Book Recovery.Book.Double
open Packing.Routes

variable {q : Schedule n u k} {β : Recovery.Book F} {Y : Fin u.1.2.1 → Mem Selector}

variable {L D : Set (Fin n)} {Q R : Tagged F (Fin n) (Fin n)}
  {Θ : Fin n → Tagged F (Fin n) (Fin n)} {d : Option (Fin u.1.2.1)}
  {d₀ : Fin n → Option (Fin u.1.2.1)} {part : Rescan.Period.Partition n}
  {m : ℕ} {B : Recovery.Book F}

variable {C : Mem Card} {p₀ : Mem Pointer} {b₀ : Mem F}

theorem Strong.supplied (h : Strong q β Y w.val a L Q d)
    (snap : Snapshot q w C p₀ b₀) (e : Set.EqOn β B (occupied w.val))
    (j : ℤ)
    (tip : ∀ x, d = some x → q.band x = q.band w → q.base x ≠ x → j = 1) :
    Double.AtTip Q a L (payline u w.val) (voice u) (p₀ a.val)
      (q.ref w d) q.volume B j := by
  cases d with
  | none =>
    obtain ⟨_,d,v⟩ := h.memo
    rw [snap.terminal a d]
    exact fun _ _ g => supplies_tip v _ _ _ g
  | some x =>
    obtain ⟨c,r,h₀⟩ := h.memo
    have p := e.mono (occupied_mono c.1)
    have t : Matches u (x.val+1) L (payline u w.val) (voice u) := Matches.all.prev c q.h
    rw [snap.stored a x r]
    change Double.AtTip _ _ _ _ _ _ (some (q.follows w x)) _ _ _
    by_cases z : q.band x = q.band w
    · have xw : q.base w = q.base x := congrArg q.low z.symm
      rw [Schedule.redirect,ite_eq_left z,xw,q.prior z]
      by_cases v : q.base x = x
      · have m : q.baseSide w = q.side x := by
          rw [q.side_low v,Schedule.baseSide,Schedule.baseSide,z]
        rw [m,v]
        exact fun _ _ g => h₀.ready B p _ _ _ (current t g)
      obtain ⟨R,ρ,real,g,l⟩ := h₀.bottom
      rw [tip _ rfl z v,show q.baseSide w = q.baseSide x by
        rw [Schedule.baseSide,Schedule.baseSide,z]]
      have u₀ : ∀ i ∈ L, voice u i = 1 → i ∈ (field n u (q.base x) : Set (Fin n)) := by
        intro i m s
        have z₀ := (h.past x rfl).2
        have b : i ∈ field n u x := (show i ∈ (field n u x : Set (Fin n)) by rw [z₀];exact m)
        have r : color u i = true := by
          unfold voice signs at s
          split at s <;> first | assumption | omega
        exact q.previous_black (q.base_id x) b r
      exact fun _ _ g₀ =>
        Packing.Routes.rows_access (Z:=q.baseSide x) (l B p) real g u₀ _ _ (current t g₀)
    rw [Schedule.redirect,ite_eq_right z,q.other z]
    exact fun _ _ g => h₀.ready B p _ _ _ (current t g)

end Fast
end NR53.Recovery.Mid.Fir
