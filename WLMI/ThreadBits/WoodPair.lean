import WLMI.ThreadBits.Duo

/-! # Joining and separating the two rectangular low-rank terms -/
noncomputable section
namespace WLMI.ThreadBits.Woodbury
open WLMI.History WLMI.Height WLMI.Gauss Matrix
open WLMI.Twin (tree)
variable {K : Type} [Field K] [DecidableEq K]
variable {n r t b k a d s c l u : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

theorem side {X : Mat K n r} {U : Mat K n s} (hx : Table C.g X b) (hu : Table C.g U l) :
    Table C.g (Wood.side X U) (b+l+C.g.loss) := by
  have he : Wood.side X U = (Height.side X U).submatrix id (Flag.slot r s).symm := by
    ext i j
    obtain ⟨j,rfl⟩ := (Flag.slot r s).surjective j
    rw [Matrix.submatrix_apply,Equiv.symm_apply_apply]
    cases j with
    | inl j => exact Wood.side_lo X U i j
    | inr j => exact Wood.side_hi X U i j
  rw [he]
  exact (hx.panels hu).select _

theorem stack {Y : Mat K r n} {V : Mat K s n} (hy : Table C.g Y c) (hv : Table C.g V u) :
    Table C.g (Wood.stack Y V) (c+u+C.g.loss) :=
  (side hy.transpose hv.transpose).transpose

abbrev both (C : Machine K) (n r : ℕ) :=
  let x := Inverse.matLink C n r
  let y := Inverse.matLink C r n
  Twin.pair x (Twin.pair x (Twin.pair y y))

def bothFee (C : Machine K) (F : MM.Family a a a (a+a+d)) (n r b l c u : ℕ) :=
  fee C F (r+r) n (b+l+C.g.loss) (c+u+C.g.loss)

theorem pair {P : MM.Product K n (r+r) (r+r) t} {Q : MM.Product K (r+r) (r+r) n t}
    {J : Model.Build K (fun A : Sq K (r+r) => A⁻¹) t}
    (h : Stock C F (r+r) P Q J) {X U : Mat K n r} {Y V : Mat K r n}
    (hx : Table C.g X b) (hu : Table C.g U l) (hy : Table C.g Y c) (hv : Table C.g V u) :
    C.safe (bothFee C F n r b l c u) (tree (Wood.pairCode P Q J).program)
      ((both C n r).repr (X,U,Y,V)) := by
  apply C.seq
  · apply Runs.use (.prod (C.matrix (Wood.side X U)) (C.matrix (Wood.stack Y V)))
    · apply Runs.pair
      · apply Runs.seq (y:=.prod (C.matrix X) (C.matrix U))
        · apply Runs.plain; rfl; threadOut C
          rfl
        · exact ⟨C.free rfl,C.repr (p:=Wood.sideCode)
            (Twin.Proofs.WLMI.Wood.sideCode C.link) (X,U)⟩
      · apply Runs.seq (y:=.prod (C.matrix Y) (C.matrix V))
        · apply Runs.plain; rfl; threadOut C
          rfl
        · exact ⟨C.free rfl,C.repr (p:=Wood.stackCode)
            (Twin.Proofs.WLMI.Wood.stackCode C.link) (Y,V)⟩
    · exact duo h (side hx hu) (stack hy hv)
  · exact C.free rfl

end WLMI.ThreadBits.Woodbury
