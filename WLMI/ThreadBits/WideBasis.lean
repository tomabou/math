import WLMI.ThreadBits.WidePlan

/-! # Sizes of panels returned by a lift, including the inactive columns -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.Model WLMI.Model.Build WLMI.Skin WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n r : ℕ}

def deltaKeep : Build K (fun z : Height.Test.KeepIn K n r => z.2-z.1.1.beta) (1+n*100) := by
  apply Build.limit
  · apply table; simp only [Pi.sub_apply,Board.beta]; chrom
  · ring_nf; omega

end WLMI.ThreadBits.Wide
end
mirror_code WLMI.ThreadBits.Wide.deltaKeep

noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag Matrix
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

structure Held (C : Machine K) (n r b j : ℕ) (D : Board K n r) : Prop where
  front : Table C.g D.X b
  back : Table C.g D.Y b
  spare : Table C.g D.Z b
  diagonal : Letters C.g D.beta (j+j+C.g.loss)

theorem raiseTable {A : Mat K n r} (h : Table C.g A b) (hb : b ≤ c) : Table C.g A c := by
  obtain ⟨q,hq,hq',eq⟩ := h
  exact ⟨q,hq,C.g.mono hb hq',fun i j => C.g.mono hb (eq i j)⟩

theorem Whole.held {D : Board K n r} (h : Whole C n r b j D) :
    Held C n r (max b (panel C n r b j)) j D :=
  ⟨raiseTable h.front (le_max_right ..),raiseTable h.back (le_max_left ..),
    raiseTable h.spare (le_max_right ..),h.diagonal⟩

def rebaseFee (C : Machine K) (F : MM.Family a a a (a+a+d)) (n r b j : ℕ) :=
  max b (Woodbury.bothFee C F n r b (b+1) (scaledBits C b (j+j+C.g.loss)) 0)

def terms (D : Board K n r) (x : Flag.Vec K n) : Wood.Both K n r r :=
  (D.X,D.Z-Wood.cols D.slots,D.Y*diagonal (x-D.beta),Wood.map D.slots D.active)

theorem without {A : Mat K n r} (h : Table C.g A b) (f : Fin r → Fin n) :
    Table C.g (A-Wood.cols f) (b+1) := by
  obtain ⟨q,hq,hq',eq⟩ := h
  refine ⟨q,hq,C.g.mono (Nat.le_succ _) hq',fun i j => ?_⟩
  rw [Matrix.sub_apply,mul_sub,sub_eq_add_neg]
  apply C.g.plus (eq i j)
  apply C.g.neg
  rw [Wood.cols,Matrix.of_apply]
  split
  · rwa [mul_one]
  · rw [mul_zero]; exact C.g.zero _

theorem fields {T : Kit K n r t} (ht : Ready C F T) (D : Board K n r) (x : Flag.Vec K n)
    (hd : Held C n r b j D) (hx : Letters C.g x j) :
    C.safe (rebaseFee C F n r b j) (tree T.two.program)
      ((Woodbury.both C n r).repr (terms D x)) := by
  have hc : Letters C.g x (j+j+C.g.loss) := by
    obtain ⟨q,hq,hq',eq⟩ := hx
    exact ⟨q,hq,C.g.mono (by omega) hq',fun i => C.g.mono (by omega) (eq i)⟩
  exact C.mono (ht.two hd.front (without hd.spare D.slots)
    (hd.back.scale (diff hc hd.diagonal)) (map C D.slots D.active)) (le_max_right ..)

theorem sub (C : Machine K) (X Y : Mat K n r) :
    Runs C k (tree (subCode (K:=K) (m:=n) (n:=r)).program)
      (.prod (C.matrix X) (C.matrix Y)) (C.matrix (X-Y)) :=
  ⟨C.free rfl,C.repr (p:=subCode) (Twin.Proofs.WLMI.Gauss.subCode C.link) (X,Y)⟩

abbrev slab (C : Machine K) (n r : ℕ) := Twin.pair (board C n r) (Shape.notes n)
abbrev basis (C : Machine K) (n r : ℕ) := Twin.pair (board C n r) (vec (Fin n) C.link)
abbrev keepIn (C : Machine K) (n r : ℕ) := Twin.pair (slab C n r) (vec (Fin n) C.link)

end WLMI.ThreadBits.Wide
