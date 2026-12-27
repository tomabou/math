import WLMI.ThreadBits.SeatPlain

/-! # Selecting the square normalization basis and preparing its two products -/
noncomputable section
namespace WLMI.ThreadBits.Seats
open WLMI.History WLMI.Model WLMI.Gauss WLMI.Copanel WLMI.Skin WLMI.Height WLMI.Layer
open WLMI.Twin (tree Value draw)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r t u v b j a l p s d : ℕ} {A : Skin.Pack K n r} {x : Copanel.Task K n r}
    {z : Copanel.Seat K n r} {Q : Copanel.Select K n r u} {T : Skin.Kit K n r t}
    {B : MM.Product K n n r v} {F : MM.Family s s s (s+s+d)}
set_option maxRecDepth 4096
set_option maxHeartbeats 240000

abbrev argument (h : Wide.Returning C F T) :=
  domainOf (Twin.Proofs.WLMI.Copanel.taskCode C.link T T h.mirror)
abbrev taskArg (h : Wide.Returning C F T) :=
  codomainOf (Twin.Proofs.WLMI.Copanel.taskCode C.link T T h.mirror)

theorem runTask (h : Wide.Returning C F T) (ha : PackOK C.g l b A) (w : Wt (n+n)) :
    Runs C (Wide.queryFee C F r b) (tree (Copanel.taskCode T).program)
      ((argument h).repr (A,w)) ((taskArg h).repr (Copanel.task T A w)) := by
  refine ⟨?_,C.repr (p:=Copanel.taskCode T)
    (Twin.Proofs.WLMI.Copanel.taskCode C.link T T h.mirror) (A,w)⟩
  apply C.pair (C.free rfl)
  apply C.pair (C.free rfl)
  apply Runs.use _ _ (h.query A.2.1 (Copanel.onRed w) (Wide.sides ha).2)
  apply Runs.plain (fork rfl (cat rfl (red _)))
  threadOut C
  erw [C.repr (p:=Copanel.redWtCode) (Twin.Proofs.WLMI.Copanel.redWtCode C.link) w]
  rfl

def baseFee (C : Machine K) (F : MM.Family s s s (s+s+d)) (r b : ℕ) :=
  Wide.queryFee C F r b + Product.fee C F.rule (r+r) b

theorem runY (h : Wide.Returning C F T) (hx : Classified C x l b) :
    Runs C (baseFee C F r b) (tree (Copanel.yCode T).program)
      ((taskArg h).repr x) (C.matrix (Copanel.D x.1 x.2.2.1)) := by
  refine ⟨?_,C.repr (p:=Copanel.yCode T)
    (Twin.Proofs.WLMI.Copanel.yCode C.link T T h.mirror) x⟩
  apply Runs.use (.prod (C.matrix (x.2.2.1⁻¹ : Sq K r)) (C.matrix x.1.2.1))
  · apply Runs.pair
    · apply Runs.seq (y:=C.matrix x.2.2.1)
      · exact Runs.plain rfl (by threadOut C; rfl)
      · exact (h.one.invert x.2.2.1 hx.basis).mono
          ((le_max_right _ _).trans (Nat.le_add_right ..))
    · exact Runs.plain rfl (by threadOut C; rfl)
  · exact C.mono (h.back _ _ (Wide.sides hx.pack).2) (Nat.le_add_left ..)

theorem runH (h : Wide.Returning C F T) (hx : Classified C x l b) :
    Runs C (baseFee C F r b + basisCost C r b)
      (.seq (.pair (tree (Copanel.yCode T).program)
        (.seq (.seq (.atom .fst) (.atom .snd)) (.atom .snd)))
        (tree (Wood.scaleCode (K:=K) (r:=r) (n:=n)).program))
      ((taskArg h).repr x) (C.matrix (Copanel.H x.1 x.2.2.1)) := by
  refine Runs.seq (y:=.prod (C.matrix (Copanel.D x.1 x.2.2.1)) (Start.field C x.1.2.2))
    ?_ ((Start.scale _ _ hx.Y).mono (Nat.le_add_left ..))
  exact Runs.pair ((runY h hx).mono (Nat.le_add_right ..)) (Runs.plain rfl (by threadOut C; rfl))

theorem front (h : Wide.Returning C F T) (hx : Classified C x l b) :
    Runs C (Product.fee C F.rule (r+r) b)
      (.seq (.pair (.seq (.atom .fst) (.atom .fst))
        (.seq (.seq (.atom .snd) (.atom .snd)) (.atom .fst))) (tree T.front.program))
      ((taskArg h).repr x) (C.matrix (Copanel.J x.1 x.2.2.1)) := by
  refine Runs.seq (y:=.prod (C.matrix x.1.1) (C.matrix x.2.2.1))
    (Runs.plain rfl (by threadOut C; rfl)) ?_
  obtain ⟨hf,_⟩ := h.mirror
  exact ⟨h.one.front _ _ (Wide.sides hx.pack).1,C.repr (p:=T.front) hf (x.1.1,x.2.2.1)⟩

end WLMI.ThreadBits.Seats
end
