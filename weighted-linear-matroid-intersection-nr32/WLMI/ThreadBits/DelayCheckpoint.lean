import WLMI.ThreadBits.DelayShapes

/-! # Saving and flushing a two-level delayed table -/
noncomputable section
namespace WLMI.ThreadBits.Pending
open WLMI.History WLMI.Height WLMI.Delay WLMI.Gauss
open WLMI.Twin (tree Link Value)
open WLMI.PivotBits WLMI.PivotBits.Near
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k l n r b h p q t u : ℕ} {z : Box K r n k l} {x : V}
    {M : MM.Product K k k l h}
    {P : MM.Product K r k k p} {Q : MM.Product K k n k q} {B : MM.Product K r n k t}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem front (L : Laws C) (hz : Joint C.g (Stored z) b) :
    Runs C b (tree (Delay.leftTable (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (handle C z) (C.matrix z.U) :=
  ⟨table L hz,C.repr (p:=Delay.leftTable) (Twin.Proofs.WLMI.Delay.leftTable C.link) z⟩

theorem back (C : Machine K) (z : Box K r n k l) :
    Runs C b (tree (Delay.rightTable (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (handle C z) (C.matrix z.V) :=
  ⟨C.free rfl,C.repr (p:=Delay.rightTable) (Twin.Proofs.WLMI.Delay.rightTable C.link) z⟩

theorem smallU (h : Joint C.g (Values z) u) : Table C.g z.U u :=
  (joint_cells _).mp (h.sub (by rintro _ ⟨i,j,rfl⟩; exact .u i j))

theorem smallV (h : Joint C.g (Values z) u) : Table C.g z.V u :=
  (joint_cells _).mp (h.sub (by rintro _ ⟨i,j,rfl⟩; exact .v i j))

theorem patch (hw : Joint C.g (Values z) u) (hm : Product.On C M u b) :
    Runs C b (tree (Delay.patchCode (r:=r) (n:=n) M).program) (handle C z) (C.matrix (z.L*z.W)) := by
  apply Runs.seq _ (hm z.L z.W (.inl (smallL (hw.sub (fun _ hz => .stored hz)))))
  apply Runs.plain
  · rfl
  · threadOut C
    rfl

theorem checkpoint (L : Laws C) (hz : Joint C.g (Stored z) b) (hw : Joint C.g (Values z) u)
    (hm : Product.On C M u b) (hp : Product.On C P u b) (hq : Product.On C Q u b) :
    C.safe b (tree (Delay.checkpointCode M P Q).program) (handle C z) := by
  have p₁ := ((front L hz).pair (patch hw hm)).seq (hp z.U (z.L*z.W) (.inl (smallU hw)))
  have p₂ := ((patch hw hm).pair (back C z)).seq (hq (z.L*z.W) z.V (.inr (smallV hw)))
  apply C.pair (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.pair
  · exact C.pair (C.seq (C.pair (C.free rfl) p₁.check) (C.free rfl))
      (C.seq (C.pair (C.free rfl) p₂.check) (C.free rfl))
  · exact C.free rfl

theorem add (C : Machine K) (X Y : Mat K r n) :
    Runs C b (tree (addCode (K:=K) (m:=r) (n:=n)).program)
      (.prod (C.matrix X) (C.matrix Y)) (C.matrix (X+Y)) :=
  ⟨C.free rfl,C.repr (p:=addCode) (Twin.Proofs.WLMI.Gauss.addCode C.link) (X,Y)⟩

theorem flush (L : Laws C) (hz : Joint C.g (Stored z) b) (hw : Joint C.g (Values z) u)
    (hm : Product.On C M u b) (hp : Product.On C P u b) (hb : Product.On C B u b) :
    C.safe b (tree (Delay.flushCode M P B).program) (handle C z) := by
  have p₁ := ((front L hz).pair (patch hw hm)).seq (hp z.U (z.L*z.W) (.inl (smallU hw)))
  have p₂ : Runs C b (.seq (.seq (.seq (.atom .snd) (.atom .snd)) (.atom .fst)) (.atom .fst))
      (handle C z) (C.matrix z.P₀) := by
    apply Runs.plain rfl
    threadOut C
    rfl
  have p₃ := (p₂.pair p₁).seq (add C z.P₀ (z.U*(z.L*z.W)))
  have p₄ := (p₃.pair (back C z)).seq (hb z.P z.V (.inr (smallV hw)))
  exact C.seq (C.seq (C.pair (C.free rfl) p₄.check) (C.free rfl)) (C.free rfl)

end WLMI.ThreadBits.Pending
end
