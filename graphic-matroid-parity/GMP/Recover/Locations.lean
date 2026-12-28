import GMP.Recover.Addresses

/-!
# Agreement between the compiled correction and the original trial
-/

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

open GMP.Trail
variable {L : Library} {y u : Node n m} {l : ℕ} {w₁ w₂ : Row n m}


theorem addresses (ok : Valid h L) (U : P.Permission) (live : P.on r)
    (hard : 3 ≤ (h.word r).kind) (side : b = true ↔ descends h r)
    (low : b = true → h.rank r ≤ k) : P.Addresses L b r := by
  obtain ⟨J,j,⟨q,copy,eq,ready⟩⟩ := h.shell_at hard
  have read := (congrArg h.unpack eq).symm.trans (h.loc_read ready copy)
  have info : (h.word r).kind = h.species (.inr ⟨.inl J,j,q,ready.1,copy⟩) := by
    rw [h.word_of read,h.record_kind]
  have wordAt : GMP.Shell.Meta.readAt h.pack.1.1 r.val = h.word r := rfl
  have zero := (h.shell_info ready.1 copy read).2.2.2
  rcases q with _|x
  · apply P.unchanged_addresses live read side rfl
    change (h.word r).kind = 4 at info
    cases b <;> simp [extra,route,wordAt,info]
  have sc : h.scanned J j x := copy
  cases b
  · have high : k < h.level x := by
      have eq := h.exit_grade read (mt side.mpr Bool.false_ne_true)
      change h.rank r + (h.birth (.inl J)+j) = 2*k+2 at eq
      rw [h.peak_birth] at eq
      rw [sc.2.2]
      have bound := h.rank_bound r
      omega
    have range : r.val/2 = num x := by
      have id := congrArg Fin.val eq
      rw [h.loc_value ready.1 copy,second_nat] at id
      change 2*num x + r.val%2 = r.val at id
      omega
    change (h.word r).kind = 3 at info
    rcases h.jump ok sc high with ⟨nil,one⟩|⟨y,tag,near,split⟩
    · apply P.unchanged_addresses live read side one
      simp [extra,route,wordAt,info,range,nil]
    apply P.raised_addresses U live ready.1 sc read side near split
    simp [extra,route,wordAt,info,range,tag,(positive y).ne',zero,second_nat]
  · have bound : h.level x ≤ k := by
      have eq := h.entrance_grade read (side.mp rfl)
      change h.rank r = h.birth (.inl J)+j at eq
      rw [h.peak_birth] at eq
      rw [sc.2.2,← eq]
      exact low rfl
    exact P.unchanged_addresses live read side (h.low_basis bound).symm rfl

end Scene
end GMP.Panels.FrozenChart

