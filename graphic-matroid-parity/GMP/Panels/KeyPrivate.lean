import GMP.Panels.KeyBlock
import GMP.Panels.GlyphLive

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

namespace Bag

variable {h} (B : h.Bag)


/-- A private successor can touch the used prefix only at its last exit.
The listed anchor normalizes the corresponding local cofactor. -/
noncomputable def pin (J : h.Peak) (p : ℕ) : SignalSpace n m :=
  if busy : 0 < B.count (.inl J) then
    if p = B.count (.inl J) then atom (B.anchor J busy) else 0
  else 0

noncomputable def secret : h.Terminal → SignalSpace n m
  | some (.inl (.inl J,p,_)) => B.pin J p
  | _ => 0

noncomputable def recall : h.Terminal → SignalSpace n m
  | some (.inl (.inl J,p,_)) => B.following J p
  | _ => 0

theorem pin_value (run : Change.Lineage G.matrix s t h.code) (here : B.Here C)
    (kill : h.Killed C) (J : h.Peak) (p : ℕ) :
    ∑ x, C x * B.pin J p x = ∑ i : ↥B.U, C i.val * B.following J p i.val := by
  by_cases used : 0 < B.count (.inl J)
  · by_cases top : p = B.count (.inl J)
    · have info := B.scanned_anchor used
      let P := fun b => b = h.bud J.val
      have eq := B.expand run (B.chop_here P here) (h.killed_chop P kill)
        (h.label_nonzero run info.2.1)
      dsimp only [chop,P] at eq
      rw [ite_eq_left ((h.mem_top (h.peak J)).mp info.1).1] at eq
      have one : (∑ x, C x * B.pin J p x) = C (B.anchor J used) := by
        simp [pin,used,top,atom]
      rw [one,eq]
      apply sum_congr rfl
      intro i _
      simp only [following,dite_eq_left used,top,true_and,B.local_iff i.property]
      split <;> simp
    simp [pin,following,used,top]
  simp [pin,following,used]

theorem secret_value (run : Change.Lineage G.matrix s t h.code) (here : B.Here C)
    (kill : h.Killed C) (z : h.Terminal) :
    ∑ x, C x * B.secret z x = ∑ i : ↥B.U, C i.val * B.recall z i.val := by
  rcases z with _|⟨J|p,j,E⟩|_
  · simp [secret,recall]
  · exact B.pin_value run here kill J j
  · simp [secret,recall]
  simp [secret,recall]


end Bag
end GMP.Panels.FrozenChart
