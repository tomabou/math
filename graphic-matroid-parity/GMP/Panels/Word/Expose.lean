import GMP.Panels.Word.Service

/-!
# Ordered shell exposure

Precompute the persistent path index in the checked scalar machine.  Every
subsequent request is read-only and is charged in terms of the number of
reported labels.  The client needs only node numbers and a level.
-/

namespace GMP.Panels

open GMP.Cost GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names UMP.HI

private theorem log_le_width (N : ℕ) : Nat.log 2 N ≤ GMP.Time.width N :=
  (Nat.log_mono_right (show N ≤ 2*N by omega)).trans (Nat.log_le_clog _ _)

private theorem cache_charge {N u : ℕ} (le : u ≤ N) :
    11+19*N+(90+243*Nat.log 2 N)*u ≤ 300*(N+1)*(GMP.Time.width N+1) := by
  have lt := Nat.mul_le_mul
    (Nat.add_le_add_left (Nat.mul_le_mul_left 243 (log_le_width N)) 90) le
  apply (Nat.add_le_add_left lt _).trans
  ring_nf
  omega

private theorem query_charge {N j : ℕ} :
    9+(10+24*Nat.log 2 N)*j ≤ 300*(j+1)*(GMP.Time.width N+1) := by
  have lt := Nat.mul_le_mul_right j
    (Nat.add_le_add_left (Nat.mul_le_mul_left 24 (log_le_width N)) 10)
  apply (Nat.add_le_add_left lt _).trans
  ring_nf
  omega

theorem expose :
    ∃ (W : Type) (init : Routine Bit Frozen.Archive (Frozen.Archive × W))
      (query : Routine Bit (W × ℕ × ℕ × ℕ) (W × Array ℕ)) (C : ℕ),
    ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : State (Node n m) Bit} {a : Frozen.Archive} (h : FrozenChart G s t k a),
      Routes.Named a.paths t → ∃ w : W, (init.run a).1 = (a,w) ∧
      (init.run a).2 ≤ C*(GMP.Tree.capacity n m+1)*(GMP.Time.width (GMP.Tree.capacity n m)+1) ∧
      ∀ J j x, h.scanned J j x → ∃ X,
        (query.run (w,num x,h.topID J,h.level x)).1 = (w,X) ∧
        Decoder.Recorded (h.active J.val x) X ∧
        (query.run (w,num x,h.topID J,h.level x)).2 ≤
          C*(j+1)*(GMP.Time.width (GMP.Tree.capacity n m)+1) := by
  refine ⟨Rope.File,⟨Rope.extract,Rope.extract_checked⟩,⟨Rope.ask,Rope.ask_checked⟩,300,?_⟩
  intro n m k G s t a h witness
  obtain ⟨W,index⟩ := witness
  have good := Routes.Paths.Data.book h.image
  obtain ⟨kept,ready,price⟩ := Rope.extract_spec good index.toText
  have cap : a.paths.1.used ≤ GMP.Tree.capacity n m :=
    good.space.trans_eq (Routes.Paths.Data.capacity h.image)
  rw [h.positions.size] at price
  refine ⟨_,Prod.ext kept rfl,price.trans (cache_charge cap),?_⟩
  intro J j x sc
  obtain ⟨X,out,record,cost⟩ := h.word_query index ready sc
  exact ⟨X,out,record,cost.trans query_charge⟩

end GMP.Panels
