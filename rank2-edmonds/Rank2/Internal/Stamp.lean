import Rank2.Internal.Invoke

/-! Updating the parent array and advancing one count. A direct
proposal leaves the two books unchanged. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Board
open Transfer Pencil
open Bridge (Twin)
open Bridge.Storage (free)

variable {m d L b h j w : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A C S R : Mid m K} {c : Fin m → K} {z : Fin d → K} {W : Cells m K}
    {k x y l : Fin m} {Y : Twin m L K} {T : Ticket m} {f : Parents m} {n : Count}
    {F : Fast.Avoid d (Radar.size m) Radar.degree} {P : Polynomial ℕ}
    {u v : Bool} {i : Fin L}

def stamp (u : Bool) (l : Fin m) : Code (Select d m L) (Plan.WireP m) :=
  let p : Code (Select d m L) (Plan.WireP m) := scheme .fst
  let q := (p.seq .snd).seq .snd
  .pair (p.seq .fst) (.pair ((p.seq .snd).seq .fst)
    (q.write (.addr u) ((q.atIdx u).write (.addr l) pickX)))

theorem stamp_ok (g : Gauge K) (z : Fin d → K) (k : Fin m) (c : Fin m → K)
    (T : Ticket m) (f : Parents m) (Y : Twin m L K) (v u : Bool) (x y l : Fin m) :
    Cost g (stamp u l) (pack z k c T f Y,v,x,y) (Plan.pack k T (extend f u l x)) 6 0 := by
  have hp := (Peek.fst (A := Buffer d m L) (B := Stride.Result m)
    g (pack z k c T f Y) (v,x,y)).right.left
  have hx := (Peek.snd (A := Buffer d m L) (B := Stride.Result m)
    g (pack z k c T f Y) (v,x,y)).right.left.cost (h := 0) trivial
  have hh := hp.right.right.cost (h := 0) (fun _ _ => trivial)
  have hm := (hh.get u).write hx l
  exact (hp.left.cost (Cut.low_mask g (leaves k))).pair
    ((hp.right.left.cost (Plan.ticket_low g T)).pair (hh.write hm u))

def act (F : Fast.Avoid d (Radar.size m) Radar.degree) (i : Fin L) :
    Code (Select d m L) (Pair m L) :=
  .cond (.seq .snd .fst) (page .fst) (invoke F i)

def accept (F : Fast.Avoid d (Radar.size m) Radar.degree) (i : Fin L) (u : Bool)
    (l : Fin m) : Code (Select d m L) (Buffer d m L) :=
  .pair (.seq .fst .fst) (.pair (stamp u l) (act F i))

def acceptW (m L w : ℕ) := 7+invokeW m L w

def Next (g : Gauge K) (b h j : ℕ) (z : Fin d → K) (k : Fin m) (c : Fin m → K)
    (W : Cells m K) (T : Ticket m) (n : Count) (A C : Mid m K)
    (e : ℕ) (z' : Buffer d m L K) :=
  ∃ f Y S R, Good g b h j z k c W T f n A C Y S R ∧
    free (k := L) Y e ∧ z' = pack z k c T f Y

theorem invokeH_ge (m L b j : ℕ) (P : Polynomial ℕ) :
    Book.factorH j ≤ invokeH m L b j P :=
  (le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))

namespace Good

variable (hg : Good g b h j z k c W T f n A C Y S R)
include hg

theorem act_ok (hf : Fast.Avoids F w P) (hi : free Y (i.val+1)) (hl : n u = l.val)
    (ha : Proposal (face (advance A S) k) u (scope T u l) (T.path u l) v x y)
    (hp : Aligned (advance A S) k y)
    (he : Proper (face (advance A S) k x y) (face (advance A S) k y x)) :
    Yields g (act F i) (pack z k c T f Y,v,x,y)
      (Changes g b h j z k c W T f n A C i u l x) (1+invokeW m L w) (invokeH m L b j P) := by
  have hv := (Peek.snd (A := Buffer d m L) (B := Stride.Result m)
    g (pack z k c T f Y) (v,x,y)).left.cost (h := 0) trivial
  have hn := (Peek.fst (A := Buffer d m L) (B := Stride.Result m)
    g (pack z k c T f Y) (v,x,y)).right.right.cost hg.pair_low
  rw [act,add_comm 1,← Nat.add_zero (invokeW m L w + 1)]
  cases v
  · obtain ⟨e,hc,hh⟩ := hg.invoke_ok hf hi hl ha hp he
    exact ⟨e,(hv.cond (p := page .fst) (q := invoke F i) hc).weaken
      (by omega) (by simp),hh⟩
  · have hs := hg.pace.extend hl ha.1 ha.2.2
    exact ⟨_,(hv.cond (p := page .fst) (q := invoke F i) hn).weaken
      (by omega) (by simpa using invokeH_ge m L b j P),
      Y,S,R,⟨hg.records,hg.alphabet,hg.live,hs⟩,fun _ h => hi _ (by omega),rfl⟩

theorem accept_ok (hf : Fast.Avoids F w P) (hi : free Y (i.val+1)) (hl : n u = l.val)
    (ha : Proposal (face (advance A S) k) u (scope T u l) (T.path u l) v x y)
    (hp : Aligned (advance A S) k y)
    (he : Proper (face (advance A S) k x y) (face (advance A S) k y x)) :
    Yields g (accept F i u l) (pack z k c T f Y,v,x,y)
      (Next g b h j z k c W T (Function.update n u (l.val+1)) A C i.val)
      (acceptW m L w) (invokeH m L b j P) := by
  obtain ⟨_,hc,Y',S',R',hg',hfr,rfl⟩ := hg.act_ok hf hi hl ha hp he
  have hn := (Peek.fst (A := Buffer d m L) (B := Stride.Result m)
    g (pack z k c T f Y) (v,x,y)).left.cost hg.setup_low
  exact ⟨_,(hn.pair ((stamp_ok ..).pair hc)).weaken (by unfold acceptW; omega)
    (max_le (invokeH_ge ..) (max_le (Nat.zero_le _) le_rfl)),_,_,_,_,hg',hfr,rfl⟩

end Good
end Rank2.Internal.Star.Board
