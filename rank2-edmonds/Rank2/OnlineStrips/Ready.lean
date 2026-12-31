import Rank2.OnlineStrips.Listing

/-! Result of one curtain update. Auxiliary storage is optional.
Both modes expose the same interfaces for the next inspection
and the next update. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

variable [Fintype I] {s : Curtain Y e}
open Frame Canvas
open scoped Classical

structure Built (A : Wire) (Y : Memory m p) (e : I → Line m) where
  frames : Group Y e
  layout : Layout Y
  book : Balanced.Layout Ref.idx (Renovate.order Y)
  dir : Directory (Curtain.materialize (Group.value A frames))

abbrev Result (A : Wire) (Y : Memory m p) (e : I → Line m) :=
  Option (Built A Y e)

noncomputable def resume : Result A Y e → Curtain Y e
  | none => Curtain.plain Y e
  | some t => Curtain.materialize (Group.value A t.frames)

structure Ready (s : Curtain Y e) where
  cover : OnlineCache.Cover s
  rows : Rows s.panels
  headers : Headers s.panels (2*levels m+16) 0

namespace Ready

theorem blank_row (i j : Line m) :
    ¬Hit (Curtain.plain Y e).panels (i,j) := by
  rintro ⟨k,h⟩
  have hq : j ∈ requested (Curtain.plain Y e).panels (some k) :=
    (Finset.mem_product.mp h).2
  have hd : columns (Stand.empty Flag (Y.forest.set k) e).labels = ∅ := by
    ext v
    rw [Frame.column_iff]
    simp [Stand.empty]
  change j ∈ Meso.Cache.needs Y (columns (Stand.empty Flag (Y.forest.set k) e).labels) at hq
  simp [hd,Meso.Cache.needs] at hq

@[macro_inline] def blank (Y : Memory m p) (e : I → Line m) :
    Ready (Curtain.plain Y e) where
  cover := OnlineCache.Cover.plain Y e
  rows i := Row.no i (blank_row i)
  headers _ := Header.blank (by omega)

variable {l : Stands A Y e}

@[macro_inline] def access (u : Rows l) (i j : Line m) :
    EC (covered l .arg none i j) 64 16 := by
  unfold covered
  if h : (u i).flag j = true then
    have ht := ((u i).test j).mp h
    rw [dite_eq_left ht]
    exact ((EC.arg (c:=64)).read (EC.addr (⟨(i,j),ht⟩ : Subtype (Hit l)))).mono le_rfl (by decide)
  else
    rw [dite_eq_right (mt ((u i).test j).mpr h)]
    exact (EC.lit false).mono le_rfl (by decide)

@[macro_inline] def complete (t : Built A Y e) :
    Ready (Curtain.materialize (Group.value A t.frames)) :=
  let u := Row.find t.layout t.dir
  { cover := ⟨fun j => (t.dir j).stamp,fun _ => access u⟩
    rows := u
    headers := Group.headers t.book t.frames le_rfl }

@[macro_inline] def restore (t : Result A Y e) :
    Ready (resume t) :=
  match t with
  | none => blank Y e
  | some z => complete z

@[macro_inline] def pull (u : Ready s) {v : Code A s.wire}
    (p : EC v c b) (hc : 2*levels m+16 ≤ c) :
    Headers (s.frames v) c (b+3) :=
  fun j => ((u.headers j).mono hc le_rfl).pull (p.seq EC.fst)

end Ready
end Rank2.OnlineStrips
