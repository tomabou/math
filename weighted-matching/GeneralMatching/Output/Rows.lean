import GeneralMatching.Walk.Close

/-! 増加後の辺列と価格表。未到達の対は第一端点を含む根だけで出力し、
内側の根は増加路上にあれば親辺を、それ以外では子辺を出力する。 -/
namespace GM.Output
open Finset WM Search Owner Alarm Visit Walk
noncomputable section

def keepPair (n : ℕ) (file : Files) (t : Atlas) (h : Cards) (i : ℕ) : Bool :=
  let c := label n h i
  if c.1.isSome && !c.2.isSome then
    decide (owner n t (Search.load n file (c.1.getD 0)).1 = i)
  else false

def untouched (n : ℕ) (file : Files) (t : Atlas) (h : Cards) (l : List ℕ) :=
  (l.filter (keepPair n file t h)).map (first (label n h))

def interior (n : ℕ) (h : Cards) (i : ℕ) : Bool :=
  (label n h i).1.isSome && (label n h i).2.isSome

def both (z : Search.Result) := mids z.1.2 ++ mids z.2.2

def turnAt (n : ℕ) (h : Cards) (b : Bits) (i : ℕ) :=
  if markedAt n b i then first (label n h) i else second (label n h) i

def rotated (n : ℕ) (h : Cards) (b : Bits) (l : List ℕ) :=
  (l.filter (interior n h)).map (turnAt n h b)

def amounts (n : ℕ) (τ : ℝ) (h : Cards) (w : Listing) :=
  w.map fun a => (a.1,Alarm.value τ (Alarm.read n h a.1))

variable {F : Tree} {G : Network} {K : Cycles} {s : Paint} {y g : ℕ → ℝ}
  {τ : ℝ} {r : ℕ → ℕ} {i j d n : ℕ} {h : Cards} {t : Atlas} {file : Files}
  {tags : Tags} {z : Search.Result} {l : List ℕ} {w : Listing}

theorem keepPair_iff (a : Alarm.Prepared n F s y τ g r t tags h)
    (sc : Scene F G K y s d) (data : Records n G file) (hi : i ∈ F.R) :
    keepPair n file t h i ↔ i ∈ singles (board F G y) s := by
  have test : ((s i).1.isSome && !(s i).2.isSome) ↔ Far s i := by simp [Far]
  simp only [keepPair,a.card.color hi,test,singles,mem_filter,mem_far,board_r,hi,true_and]
  by_cases hf : Far s i
  · obtain ⟨e,_,eq,w,_⟩ := sc.legal.idle (mem_far.mpr ⟨hi,hf⟩)
    have he := (mem_board.mp w.mem).1
    have left := (G.bounds _ he).1
    rw [←sc.leaves] at left
    rw [if_pos hf,and_iff_right hf,decide_eq_true_eq,eq]
    change owner n t (Search.load n file e).1 = i ↔ F.top (G.a e) = i
    rw [data.read he,info,a.stamp.owner a.sm left]
  simp [hf]

theorem untouched_ok (a : Alarm.Prepared n F s y τ g r t tags h)
    (sc : Scene F G K y s d) (data : Records n G file) (roots : Catalog F.R id l) :
    Catalog (singles (board F G y) s) (first s) (untouched n file t h l) := by
  have sub : singles (board F G y) s ⊆ F.R := (filter_subset ..).trans (filter_subset ..)
  have c := roots.mask (p:=keepPair n file t h) sub (fun _ hi => keepPair_iff a sc data hi)
  apply c.map_eq
  intro i hi
  simp only [id,first,a.card.color (sub hi)]

theorem both_mask (sm : Peel.Short n F.I) (hit : Hit (board F G y) s i j z) :
    Mask n (bag n (both z)) (flipSet z.1.2 z.2.2) := by
  have sub : flipSet z.1.2 z.2.2 ⊆ F.R :=
    (union_subset hit.left.under hit.right.under).trans (filter_subset ..)
  have eq (k) : k ∈ both z ↔ k ∈ flipSet z.1.2 z.2.2 := by simp [both,flipSet]
  exact fun k hk => (bag_mem (fun _ v => sm _ (F.roots (sub ((eq _).mp v)))) hk).trans (eq k)

theorem rotated_ok (a : Aligned n F s y τ g h) (sm : Peel.Short n F.I)
    (hit : Hit (board F G y) s i j z) (roots : Catalog F.R id l) :
    Catalog (dark (board F G y) s) (chosen s (flipSet z.1.2 z.2.2))
      (rotated n h (bag n (both z)) l) := by
  have c : Catalog (dark (board F G y) s) id (l.filter (interior n h)) := by
    apply roots.mask (filter_subset ..)
    intro k hk; simp [interior,a.color hk,Inner,hk]
  apply c.map_eq
  intro k hk
  have root := (mem_dark.mp hk).1
  simp only [id,turnAt,both_mask sm hit k (sm _ (F.roots root)),chosen,first,second,a.color root]

theorem amounts_ok (a : Aligned n F s y τ g h) (o : Ordered F K w) :
    Catalog F.I (fun i => (i,y i)) (amounts n τ h w) := by
  apply o.list.map_eq
  intro i hi
  simp only [named,a.price hi]

end
end GM.Output
