import GMP.Panels.RealScore

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

open Commit

def signals (bits : Array Bool) : Prop :=
  ∀ r : Row n m, Commit.allowed (h.book bits).2 r.val = true ↔ P.on r

variable {bits : Array Bool}

theorem signals_mem (fit : P.signals bits) (live : P.on r) :
    w ∈ permitted (h.book bits).2 (h.order r) ↔ w ∈ P.peers r := by
  rw [permitted,List.mem_filter,h.mem_order,fit,P.peers_mem live]

theorem signals_current (fit : P.signals bits) (live : P.on r) :
    r ∈ permitted (h.book bits).2 (h.order r) :=
  (P.signals_mem fit live).mpr (P.peers_self r)

theorem signals_family (fit : P.signals bits) (live : P.on r) :
    Commit.family (h.book bits) r (h.order r) = P.peers r := by
  rw [Commit.family,h.book_info]
  split
  · next lower => exact (P.peers_single lower).symm
  ext w
  rw [List.mem_toFinset,P.signals_mem fit live]

theorem signals_chosen (fit : P.signals bits) (live : P.on r) :
    Commit.Chosen (h.book bits) r (h.order r) w ↔ w ∈ P.peers r := by
  rw [Commit.Chosen,h.book_info]
  split
  · next low => rw [P.peers_single low,mem_singleton]
  exact P.signals_mem fit live

theorem signals_inherit (fit : P.signals bits) (live : P.on r)
    (picked : Commit.Chosen (h.book bits) r (h.order r) w) :
    P.on w ∧ h.same r w ∧ h.rank w = h.rank r := by
  have mem := (P.signals_chosen fit live).mp picked
  obtain ⟨peer,next⟩ := (P.peers_mem live).mp mem
  exact ⟨next,peer,P.peers_rank mem⟩

theorem row_bit (r : Row n m) (bits : Array Bool) :
    (h.book bits).row r.val = true ↔ descends h r := by
  rw [Book.row,h.book_info,Bool.and_eq_true,decide_eq_true_eq,descends]
  simp [second]

theorem same_descend (same : h.same r w) : descends h r ↔ descends h w := by
  by_cases high : 3 ≤ (h.word r).kind
  · have f := (h.high_iff same).mp high
    rw [← (show 3 ≤ (h.word r).kind ∧ descends h r ↔ descends h r from and_iff_right high)]
    rw [show 3 ≤ (h.word r).kind ∧ descends h r ↔ h.tied r = true from (h.tied_iff r).symm]
    rw [h.same_tied same,h.tied_iff,and_iff_right f]
    rfl
  have low := h.small_single (Nat.lt_of_not_ge high)
  have eq := h.mem_order.mpr same
  rw [low,List.mem_singleton] at eq
  rw [eq]

end Scene

end GMP.Panels.FrozenChart
