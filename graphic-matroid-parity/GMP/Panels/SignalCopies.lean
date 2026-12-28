import GMP.Panels.SignalBlend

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

theorem peer_color (live : P.on e.row) (low : descends h e.row)
    (mem : w ∈ P.peers e.row) : h.shade e.row = h.shade w := by
  by_cases large : 3 ≤ (h.word e.row).kind
  · exact h.shade_of ((P.peers_mem live).mp mem).1 ((h.tied_iff e.row).mpr ⟨large,low⟩)
  rw [P.peers_single (Nat.lt_of_not_ge large)] at mem
  rw [mem_singleton.mp mem]

theorem badge_low (low : h.rank e.row = 0) : h.token e.row = e := by
  obtain ⟨r,b,fix⟩ := e
  obtain rfl := fix low
  rfl

theorem fixed (stable : P.Supported) (e : h.Badge) :
    (P.physical.FixedIn h.token e (P.peers e.row) (P.weights e) ∧
      ∀ a ∈ P.peers e.row, ∀ b ∈ P.peers e.row, h.shade a = h.shade b) ∨
    P.physical.FixedOut h.token e (P.peers e.row) (P.weights e) := by
  by_cases live : P.on e.row
  · by_cases pos : 0 < h.rank e.row
    · obtain ⟨d,read⟩ := h.unpack_draft pos
      by_cases low : descends h e.row
      · exact .inl ⟨⟨fun _ => P.peer_top live read low,P.peer_exit_row stable live read low⟩,
          fun _ a _ b => (P.peer_color live low a).symm.trans (P.peer_color live low b)⟩
      exact .inr ⟨fun _ => P.peer_bottom live read low,P.peer_exit_column stable live read low⟩
    have low := Nat.eq_zero_of_not_pos pos
    have id := badge_low low
    obtain ⟨z,read⟩ := h.unpack_origin (P.issued _ live) low
    have one : P.weights e e.row = 1 := by rw [weights,ite_eq_left live,read]
    right
    rw [P.peers_low low]
    constructor
    · intro a m i; rw [mem_singleton.mp m,id]
    intro i; rw [sum_singleton,id,one,one_mul]
  right
  constructor
  · intro a m i
    rw [P.peers_off live] at m
    rw [mem_singleton.mp m]
    exact (P.off_down (w := h.token e.row) live i).trans (P.off_down live i).symm
  intro i
  rw [P.peers_off live,sum_singleton]
  change P.entry e i = _ * P.entry (h.token e.row) i
  rw [P.off_up live,P.off_up (r := h.token e.row) live,mul_zero]

noncomputable def copies (stable : P.Supported) :
    Board.Copies P.virtual P.physical h.token where
  toRestriction := P.restrict
  siblings e := P.peers e.row
  weights := P.weights
  roots e low _ := ⟨⟨_,P.peers_self e.row⟩,fun w m => by
    rw [P.peers_low low] at m
    rw [mem_singleton.mp m,badge_low low]⟩
  linear e := (P.fixed stable e).imp (fun pair => ⟨⟨_,P.peers_self _⟩,pair.1⟩) id

theorem grouped (stable : P.Supported) : (P.copies stable).Grouped P.initial :=
  P.fixed stable

end Scene

end GMP.Panels.FrozenChart

