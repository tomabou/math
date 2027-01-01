import FastLDMI.HI.Raised

/-!
# Routes containing the new auxiliary pair

Every route starting with the new bud also contains its tip because it
consists of full pairs. The pair by itself is the initial route to the
tip used in an ordinary contraction with equal exits.
-/
namespace FastLDMI.HI
open LDMI Finset
open scoped symmDiff

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B C : Board T I R K} {d : ℕ}
    {a b c e f g x u v : V T I R} {H X Y : Finset (V T I R)}
    {p : V T I R → V T I R} {j : R} {G : Frame T I R K} {k : Finset R}

omit [Fintype T] [Fintype I] [Fintype R] in
theorem slots_one (j : R) :
    slots (∅ : Finset T) (∅ : Finset I) {j} = {bud j,tip j} := by
  ext i
  rcases i with _|((_|_)|(_|_)) <;> simp [slots,bud,tip]

omit [Fintype T] [Fintype I] [Fintype R] in
theorem Trace.reserve (h : Trace G d k a (bud j) u H) : Trace G d (insert j k) a (bud j) u H := by
  apply h.extend
  left
  have m := h.road.gate.entrance
  obtain ⟨s,l,eq,_⟩ := h.data
  rw [eq] at m ⊢
  exact mem_tip.mpr (mem_bud.mp m)

omit [Fintype I] [Fintype R] in
theorem Forest.closed_unknown (fr : Forest B d) (dis : Disjoint H B.known) :
    Closed B.matrix B.used H := by
  intro i hi _ x hx
  by_contra ed
  obtain ⟨m,n⟩ := fr.tips _ hi
  exact disjoint_left.mp dis hx (B.mem_block.mp (fr.quiet _ m n _ ed)).1

namespace Raised
variable (h : Raised B C d H X (bud j) (tip j) c g f p)
include h

theorem install (claim : Claim B C (insert (bud j) (insert (tip j) H)) (bud j) c)
    (used : C.used = insert j B.used) (off : tip j ∉ C.active) (sub : X ⊆ H) :
    Install B C (insert (bud j) (insert (tip j) H)) (bud j) c d := by
  refine ⟨h.advance,claim,?_,?_⟩
  · intro e he n
    exact h.layout.gate h.mutation he
      (fun m => n (mem_insert_of_mem (mem_insert_of_mem (sub m))))
  intro i hi no
  rw [used] at hi
  rw [(mem_insert.mp hi).resolve_right no]
  refine ⟨h.active,off,?_⟩
  intro i hit
  rcases h.patch.tip_shut hit with eq|m
  · rw [eq]; exact mem_insert_self ..
  exact mem_insert_of_mem (mem_insert_of_mem m.1)

theorem start (bits : C.mask (tip j) = B.mask c) :
    Trace C.toFrame d B.used c (bud j) (tip j) {bud j,tip j} := by
  have sub : ({bud j,tip j} : Finset (V T I R)) ⊆ insert (bud j) (insert (tip j) H) := by grind
  have gate : Gate C.matrix C.rank c (bud j) {bud j,tip j} :=
    ⟨mem_insert_self ..,h.bud_gate.edge,fun _ hi => h.bud_gate.limit _ (sub hi),
      fun _ hi => h.bud_gate.exactHit _ (sub hi)⟩
  refine ⟨.last ⟨gate,h.later,?_,?_⟩,h.advance.closed (h.layout.old.closed_unknown ?_),
    ∅,{j},(slots_one j).symm,?_,?_⟩
  · have eq : ({bud j,tip j} : Finset (V T I R)).erase (bud j) = {tip j} := by simp
    rw [eq]
    exact Piece.point ..
  · change 2 * C.level c < d
    rw [h.layout.oldlevel _ h.assigned]
    exact h.early
  · simp only [disjoint_insert_left,disjoint_singleton_left]
    exact ⟨h.patch.bud,h.patch.tip⟩
  · change C.mask (tip j) = C.mask c ∆ ∅
    rw [bits,h.layout.oldmask _ h.assigned,show (∅ : Finset I) = ⊥ from rfl,symmDiff_bot]
  change C.level (tip j) = C.level c + (∅ : Finset I).card
  rw [h.same,h.layout.oldlevel _ h.assigned,card_empty,Nat.add_zero]

end Raised
end FastLDMI.HI
