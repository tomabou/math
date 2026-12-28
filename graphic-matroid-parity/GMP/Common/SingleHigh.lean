import GMP.Common.Dictionary
import GMP.Panels.ForcedReach

/-!
# At most one high exit on a descent

A high exit which can be reached from a preceding rectangle has
a private entrance there even when the shell already paid the
current height. Distinct high exits in a successful minor would
propagate to both endpoints of a central pair.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

namespace Bag

variable {h} (B : h.Bag) {ε : Bool} {r w a₁ b₁ : Row n m}

theorem open_height (live : ¬B.Closed ε J) : B.height J ≤ k := by
  apply Nat.lt_succ_iff.mp
  apply B.open_t.mp
  exact fun w => live ⟨w.1,.inr (w.2.resolve_left (by decide))⟩

theorem force_up (down : h.High J i w) (nz : (B.view ε).virtual.A r w ≠ 0) :
    h.High J (i+1) r := by
  obtain ⟨_,on,lev,hit⟩ := B.display nz
  rw [down.2.1] at lev
  obtain ⟨d,read,g,v⟩ := down.facts
  have cap := h.rank_bound r
  have openJ := B.open_height (((B.at_draft read).mp on).2 J g).1
  unfold height at openJ
  have old : B.count (.inl J)+1 < d.step := by omega
  rw [B.reduced.symmetric,Scene.bottom_inlet (e := h.token w) read down.2.2,g,
    B.private_contact old] at hit
  exact h.high_of_contact (e := h.token r) lev (by omega : 1 < d.step) hit

def OneHigh (h : FrozenChart G s t k a) (r w : Row n m) :=
  ∀ J K i, h.High J i r → ¬h.High K i w

theorem one_high (reach : (B.view ε).virtual.Reach r w) :
    OneHigh h r w := by
  induction reach with
  | root top =>
    intro J _ _ u
    rcases top with center | ⟨ot,_,_⟩
    · exact (u.2.2 (Scene.centre_descending center)).elim
    obtain ⟨z,atZ,g⟩ := u.1
    exact (u.2.2 (ot.2 z atZ J g)).elim
  | @down a b x y _ minor ih =>
    intro J K i u v
    by_cases diag : (B.view ε).virtual.A a x * (B.view ε).virtual.A b y = 0
    · unfold UMP.Root.Cross at minor
      rw [diag] at minor
      obtain ⟨m,n⟩ := mul_ne_zero_iff.mp (Ne.symm minor)
      exact ih K J (i+1) (B.force_up v m) (B.force_up u n)
    obtain ⟨m,n⟩ := mul_ne_zero_iff.mp diag
    exact ih J K (i+1) (B.force_up u m) (B.force_up v n)

end Bag
end GMP.Panels.FrozenChart
