import WLMI.BodyHeight.Replies

/-! # Input ranks suffice for the thin lift, even if the board is invalid -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits WLMI.Flag Gauss
variable {w : Fin n → ℚ} {u d m q k r l t : ℕ} {L : List Event} {x : V}
  {K : Type} [Field K] [DecidableEq K]

theorem reach_selected (T : Skin.Lens K (q+m) r t) (X : Mat K (q+m) r) (Y : Mat K r (q+m))
    (p : Wt q) (i : Fin m) :
    Skin.reach T X Y p i = 0 ∨ ∃ j, Skin.reach T X Y p i = p j := by
  have h := (Skin.reach_le T X Y p i _).mp le_rfl
  let s := Finset.univ.filter (fun j : Fin q => (X*Y) (hi q i) (lo m j) ≠ 0)
  by_cases hn : s.Nonempty
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s p hn
    have hx : Skin.reach T X Y p i ≤ max 0 (p j) := by
      refine (Skin.reach_le ..).mpr ⟨le_max_left ..,fun k hk => ?_⟩
      exact (hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)).trans (le_max_right ..)
    have he := le_antisymm hx
      (max_le h.1 (h.2 j (Finset.mem_filter.mp hj).2))
    rw [he,max_def]
    split
    · exact .inr ⟨j,rfl⟩
    · exact .inl rfl
  · left
    refine le_antisymm ((Skin.reach_le ..).mpr ⟨le_rfl,fun j hj => ?_⟩) h.1
    exact False.elim (hn ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩)

/-- Only the algebraic specification of the lens is needed. No successful
search, representative condition or randomized event is assumed. -/
theorem see_selected (T : Skin.Lens K (q+m) r t) (C : Skin.Board K (q+m) r)
    (p : Price q) (i : Fin m) :
    Skin.see T C p i = 0 ∨ ∃ j, Skin.see T C p i = p j := by
  unfold Skin.see
  rw [max_def]
  split
  · rcases reach_selected T C.Z C.link (Skin.Board.bl p) i with h|⟨j,h⟩
    · exact .inl h
    · exact .inr ⟨(j,false),h⟩
  · rcases reach_selected T C.X C.Y (Skin.Board.rd p) i with h|⟨j,h⟩
    · exact .inl h
    · exact .inr ⟨(j,true),h⟩

theorem see_transfer (T : Skin.Kit K (q+m) r t) (C : Skin.Board K (q+m) r)
    (p : Price q) (hp : Args (Level w u L d) (rankRepr p)) :
    Args (Level w u L d) (.array (fun i : Fin m =>
      .real (((Skin.seeCode (n:=q) (m:=m) T).program.run (C,p)).1 i))) := by
  rw [((Skin.seeCode (n:=q) (m:=m) T).spec (C,p)).1]
  apply Args.array
  intro i
  change Args _ (.real (Skin.see T.lens C p i))
  rcases see_selected T.lens C p i with h|⟨j,h⟩
  · rw [h]
    exact .real (Level.seed .zero)
  · rw [h]
    have he := hp.read j.1.val
    unfold rankRepr at he
    rw [Value.read,dite_eq_left j.1.isLt] at he
    rcases j with ⟨i,b⟩
    cases b
    · exact he.fst
    · exact he.snd

theorem shape (T : Skin.Kit K (q+m) r t) (U : Skin.Lookup K q m k)
    (hu : Tame w u d (tree U.program))
    (hl : Tame w u d (tree T.lens.code.program))
    (hc : Tame w u d (tree (Skin.clipCode T).program))
    (hs : Segment w u d L)
    (h1 : Args (Level w u L d) x.snd.fst.snd.fst)
    (h2 : Args (Level w u L d) x.snd.snd.snd.snd.fst) :
    Segment w u d (L ++ ev (tree (Skin.shapeCode T U).program) x) := by
  apply Segment.pair
  apply Segment.pair
  apply Segment.pair
  apply Segment.seq
  apply rank_lift
  · apply plain_segment rfl
    apply Segment.seq
    apply hu.after
    apply plain_segment rfl
    apply plain_segment rfl
    apply Segment.seq
    apply hc.after
    iterate 3
      apply Segment.pair
    apply Segment.seq
    apply hl.after
    iterate 4
      apply plain_segment rfl
    exact hs
  · exact (((h1.extend _).extend _).extend _).extend _
  · exact (((h2.extend _).extend _).extend _).extend _

end WLMI.BodyHeight
