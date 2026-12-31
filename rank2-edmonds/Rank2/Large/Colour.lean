import Rank2.Large.Order
import Rank2.Large.SelectCut

/-! Deterministic near-union algorithm. Input dimensions and the
number of colours are independent. The search never evaluates the
maximum packing size or any of the dual matroid ranks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint
open Run Flow Finset Cache
variable {I E K : Type} [Field K] [DecidableEq K] [DecidableEq I] [Fintype I] [Online.Address I]
  [DecidableEq E] [Fintype E] [Online.Address E] [Online.Numbered E] {n a s N t H u v η e : ℕ}
  {A : Matrix I E K} {S : Finset E} {g : Gauge K} {m : Engine n I E s}

def prepare (n s : ℕ) : Code (Mat I E) (Book n I E s) :=
  .seq (Code.getRows Prod.snd id) (Cache.init s)

def colour (m : Engine n I E s) (S : Finset E) (u v η : ℕ) :
    Flow (Mat I E) (Book n I E s) (Masks n E) :=
  (exec (prepare n s) ()).bind fun _ =>
    (paint m S u v).bind fun (l,o,_) =>
      pick S l o (u+v) η

def colourCost (n i e s N t u v : ℕ) :=
  39*(N*N) + paintCost s N t e u v + pickCost n i e (u+v)

omit [DecidableEq E] [Online.Address I] [Online.Address E] [Online.Numbered E] in
theorem prepare_spec (hb : Bounds m g A N a t H) (S : Finset E) :
    ∃ T, Current m g A S N a 1 0 T (fun _ => none) (fun _ => 0) ∧
      Meets ((prepare n s).run (height g) A) T.tape (39*(N*N)) 2 := by
  let X := start A n
  have h₀ : Roots A S (fun _ => none) X (fun _ => 0) 1 := initial A S n
  have hs := h₀.coords.small hb.small hb.rows hb.labels
  have hw : baseH N a ≤ storeH N a := by unfold storeH; omega
  have hn := hb.positive.trans_le hb.chunk
  have hr : Reads g (Code.getRows Prod.snd id) A X (13*(N*N)) 0 :=
    Code.getRows_meets g A Prod.snd id hn hb.stack hb.labels
  have hm := Code.seq_meets hr (init_meets g X hn hb.stack hb.labels hb.chunk)
  refine ⟨Cache.Data.fresh X s,⟨⟨rfl,Cache.Data.good_fresh (hs.mono hw)
    (by unfold storeH; omega) _ _⟩,?_,fun _ => Nat.zero_le _⟩,hm.weaken (by omega) le_rfl⟩
  rw [Cache.Data.total_fresh]
  exact h₀

theorem colour_spec (hb : Bounds m g A N a t H)
    (hu : 0 < u) (hη : S.card ≤ (u+v) * η) :
    ∃ T : Buffer n I E K s, ∃ J B,
      Near (cols A) S η J B ∧
      Holds (colour m S u v η) (height g) A T.tape (J,B)
        (colourCost n (Fintype.card I) (Fintype.card E) s N t u v)
        (turnH N H (storeH N a)) := by
  obtain ⟨T,h₀,hw₀⟩ := prepare_spec hb S
  obtain ⟨T',o',l',c',hr,hw⟩ := paint_spec hb h₀ (card_le_univ S) hu v
  obtain ⟨B,hB,hm⟩ := pick_spec (height g) T'.tape hr.roots
    (show 0 < u+v by omega) (by omega) hη
  unfold colour
  refine ⟨T',sets o',B,hB,Holds.weaken (Holds.bind (exec_spec hw₀ ()) (Holds.bind hw hm))
    ?_ ?_⟩
  · unfold colourCost; omega
  · unfold turnH; omega

end Rank2.Large.Paint
