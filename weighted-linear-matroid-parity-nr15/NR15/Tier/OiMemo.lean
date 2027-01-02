import NR15.Tier.OhLog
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


def Offers {N : ℕ} (m : ℕ) (w : Fin N) (β : Recovery.Book F) (Z : Recovery.Region)
    (r : Pointer) (Q : Tagged F (Fin n) (Fin n)) (a : Fin n)
    (L : Set (Fin n)) (f σ : Fin n → ℤ) :=
  ∀ B, Set.EqOn β B (occupied (w.val+1)) →
    Double.Supplies Q a L f σ r (some Z) m B

structure Capsule (q : Schedule n u k) (β : Recovery.Book F)
    (Y : Fin u.1.2.1 → Mem Selector) (w : Fin u.1.2.1)
    (Q : Tagged F (Fin n) (Fin n)) (a : Fin n) (L : Set (Fin n)) : Prop where
  ready : Offers q.volume w β (q.side w) (q.ptr w) Q a L (payline u (w.val+1)) (voice u)
  bottom : ∃ (R : Tagged F (Fin n) (Fin n)) (ρ : Fin n → ℤ),
    let U := (field n u (q.base w) : Set (Fin n))
    Realizes ρ (voice u) (forget R) (stars F a U) ∧
      Extends a R Q ρ (payline u (w.val+1)) U L ∧
        Offers q.volume w β (q.baseSide w) (q.ptr (q.base w)) R a U ρ (voice u)
  path : q.base w ≠ w →
    Strand Q a L (payline u (w.val+1)) (voice u) (q.tailSide w) β
      (occupied (w.val+1)) (Y w) w.val

def Memo (q : Schedule n u k) (β : Recovery.Book F)
    (Y : Fin u.1.2.1 → Mem Selector) (t : ℕ) (a : Fin n) (L : Set (Fin n))
    (Q : Tagged F (Fin n) (Fin n)) : Option (Fin u.1.2.1) → Prop
  | none => Away u 0 t L ∧ slot u t a = leafPtr a ∧ Starred Q a L
  | some w => Away u (w.val+1) t L ∧ slot u t a = (true,w.val,0) ∧ Capsule q β Y w Q a L

structure Strong (q : Schedule n u k) (β : Recovery.Book F)
    (Y : Fin u.1.2.1 → Mem Selector) (t : ℕ) (a : Fin n) (L : Set (Fin n))
    (Q : Tagged F (Fin n) (Fin n)) (d : Option (Fin u.1.2.1)) : Prop
    extends Clerk q.h t a L Q d where
  memo : Memo q β Y t a L Q d

namespace Strong
variable (h : Strong q β Y t a L Q d)
include h

theorem after (m : Away u t p L) (e : a ∈ L) : Strong q β Y p a L Q d := by
  refine ⟨h.toClerk.after m e,?_⟩
  have z := h.memo
  cases d <;> simp only [Memo] at z ⊢ <;>
    exact ⟨z.1.trans m,(m.keep q.h e).2.2.trans z.2.1,z.2.2⟩

theorem full (e : Set.EqOn β B (occupied t)) (f σ : Fin n → ℤ) (g : Matches u t L f σ)
    (r : Pointer)
    (a₀ : slot u t a = leafPtr a → r = leafPtr a)
    (k₀ : ∀ x : Fin u.1.2.1, slot u t a = (true,x.val,0) → r = q.ptr x) :
    Double.Supplies Q a L f σ r (q.target d) q.volume B := by
  cases d with
  | none =>
    obtain ⟨_,d,v⟩ := h.memo
    rw [a₀ d]
    exact supplies_tip v
  | some w =>
    obtain ⟨c₀,r₀,c⟩ := h.memo
    rw [k₀ w r₀]
    exact fun _ _ _ y => c.ready B (e.mono (occupied_mono c₀.1)) _ _ _ (current (g.prev c₀ q.h) y)

theorem prior_hit (b : a ∈ field n u x) (e : t = x.val + 1) (l : a ∈ L) : d = some x := by
  cases d with
  | none =>
    exact False.elim ((h.memo.1.2 _ (Nat.zero_le _) (by omega : x.val < t) _ l).1
      (in_field.mp b))
  | some y =>
    have a₀ := h.memo.1
    have r := a₀.1
    by_cases o : y.val+1 ≤ x.val
    · exact False.elim ((a₀.2 _ o (by omega : x.val < t) _ l).1 (in_field.mp b))
    exact congrArg some (Fin.ext (by omega))

end Strong

end Fast
end NR53.Recovery.Mid.Fir
