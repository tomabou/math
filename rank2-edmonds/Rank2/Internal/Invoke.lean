import Rank2.Internal.Commit

/-! A successful indirect proposal. The chosen value is fed back
to both ledgers and the new edge is justified by the jump identity. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Board
open Transfer Pencil
open Bridge (Twin)
open Bridge.Storage (free)

abbrev Select (d m L : ℕ) := Both (Buffer d m L) (Stride.Result m)

variable {m d L b h j N w H : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A C S R : Mid m K} {c : Fin m → K} {z : Fin d → K} {W : Cells m K}
    {k x y l : Fin m} {Y : Twin m L K} {T : Ticket m} {f : Parents m} {n : Count}
    {F : Fast.Avoid d (Radar.size m) Radar.degree} {P : Polynomial ℕ}
    {u v : Bool} {i : Fin L}

def pickX : SiteAddr (Select d m L) m := .seq (.seq .snd .snd) .fst
def pickY : SiteAddr (Select d m L) m := .seq (.seq .snd .snd) .snd

def invoke (F : Fast.Avoid d (Radar.size m) Radar.degree) (i : Fin L) :
    Code (Select d m L) (Pair m L) :=
  .keep (Radar.choose (desk .fst pickY) (scheme .fst) (grid .fst) F)
    (.seq (.pair (.seq .fst .fst) (.pair (.seq (.seq (.seq .fst .snd) .snd) .snd) .snd)) (commit i))

def invokeW (m L w : ℕ) := Radar.time m (readW L) w + commitW m L
def invokeH (m L b j : ℕ) (P : Polynomial ℕ) :=
  max (Radar.peak m b (readH L j) P)
    (max (max (Book.factorH j) b) (appendH L j))

def Changes (g : Gauge K) (b h j : ℕ) (z : Fin d → K) (k : Fin m) (c : Fin m → K)
    (W : Cells m K) (T : Ticket m) (f : Parents m) (n : Count) (A C : Mid m K)
    (i : Fin L) (u : Bool) (l x : Fin m) (e : Pair m L K) :=
  ∃ Y S R, Good g b h j z k c W T (extend f u l x) (Function.update n u (l.val+1)) A C Y S R ∧
    free (k := L) Y i.val ∧ e = pair Y

omit [DecidableEq K] in
theorem scaled_free (hf : free Y (i.val+1)) (r : Fin m) (v t : K) :
    free (scaled Y i r v t) i.val :=
  fun a ha => ⟨(hf a (by omega)).1.record (by omega),(hf a (by omega)).2.record (by omega)⟩

namespace Good

variable (hg : Good g b h j z k c W T f n A C Y S R)
include hg

theorem invoke_ok (hf : Fast.Avoids F w P) (hi : free Y (i.val+1)) (hl : n u = l.val)
    (ha : Proposal (face (advance A S) k) u (scope T u l) (T.path u l) false x y)
    (hp : Aligned (advance A S) k y)
    (he : Proper (face (advance A S) k x y) (face (advance A S) k y x)) :
    Yields g (invoke F i) (pack z k c T f Y,false,x,y)
      (Changes g b h j z k c W T f n A C i u l x) (invokeW m L w) (invokeH m L b j P) := by
  let a := (pack z k c T f Y,false,x,y)
  have hx := Peek.fst (A := Buffer d m L) (B := Stride.Result m)
    g (pack z k c T f Y) (false,x,y)
  have hy := (Peek.snd (A := Buffer d m L) (B := Stride.Result m)
    g (pack z k c T f Y) (false,x,y)).right.right
  have hj := hg.desk_ok hx (hy.cost (h := 0) trivial |>.weaken (by decide : 0 ≤ 16) le_rfl)
  obtain ⟨t,ht,hb,hcost⟩ := Radar.choose_ok hj (scheme_ok hx) (hg.grid_ok hx) hg.alphabet hf
  have hd := Peek.fst (A := Select d m L) (B := Scalar) g a t
  have hv := (Peek.snd (A := Select d m L) (B := Scalar) g a t).cost (h := b) hb
  have h₁ := hd.left.cost hg.low
  have h₂ := hd.right.right.right.cost (h := 0) trivial
  have hw := (h₁.pair (h₂.pair hv)).seq (hg.commit_ok hb i y)
  have hm := of_regular ht.valid.1
  have hn := of_regular ht.valid.2
  obtain ⟨s,r,hr,hs,_⟩ := hg.records.change (hi i (by omega)) hb hm hn
  have hlive := ht.live hp hm hg.live
  have hg' := ht.creation hp hm hg.live hg.pace hl ha he
    (hg.records.limits.nonzero _ (hg.pace.scope _ _ ha.2.1))
  rw [← hs] at hlive hg'
  exact ⟨_,(hcost.keep hw).weaken (by unfold invokeW; omega) (by unfold invokeH; omega),
    _,s,r,⟨hr,hg.alphabet,hlive,hg'⟩,scaled_free hi y _ _,rfl⟩

end Good
end Rank2.Internal.Star.Board
