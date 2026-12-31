import Rank2.Internal.Locate

/-! The final panel either fails a local test or supplies a path
whose characteristic polynomial contradicts the protected data. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag BoolMM

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {W : Cells m K} {V : Set (Fin m)} {z : Fin d → K}
    {v : Fin m} {L : Library d m} {H : Polynomial ℕ}

def Fault (W : Cells m K) (V : Set (Fin m)) (s : Slots m) :=
  (∃ i j, s = ![i,j,i,j] ∧ Bad W V i j) ∨
  (∃ i t j, s = ![i,j,t,i] ∧ Clash W V i t j) ∨
  (Paint W V ∧ Located W V s)

omit [DecidableEq K] in
theorem Fault.broken {A C : Mid m K} {ρ : Fin m → K} {k : Fin m}
    {s : Slots m} {T : Ticket m} {f : Parents m}
    (hm : Rich K) (hl : AllLive A k)
    (hg : Pace W (face A k) (leaves k) T f (fun _ => m))
    (hf : Fault (face A k) (leaves k) s) :
    Broken A C ρ k s := by
  rcases hf with ⟨i,j,rfl,hb⟩|⟨i,t,j,rfl,hi,hj,ht,u,he⟩|⟨hp,hq⟩
  · exact hb.broken hm.many hl
  · exact broken_wedge hm hl hi hj ht he
  · have hx : ![s 0,s 1,s 2,s 3] = s := by funext a; fin_cases a <;> rfl
    rw [← hx]
    exact hg.broken_four hm hl (hg.finish hp) hq

def middle (o : Fin m) (L : Library d m) : Code (Data d m) (Board.Spots m) :=
  byTriple (scan .arg o L) (record a1 a3 a2 a1) (locate o L)

def finish (o : Fin m) (L : Library d m) : Code (Data d m) (Board.Spots m) :=
  seek (fun p : Fin m × Fin m => bad .arg p.1 p.2)
    (fun p => record (.addr p.1) (.addr p.2) (.addr p.1) (.addr p.2))
    (middle o L)

def middleW (m w : ℕ) := scanW m w + (1+locateW m w)
def finishW (m w : ℕ) := (m*m)*(time+1) + middleW m w
def finishH (m b h : ℕ) (H : Polynomial ℕ) := max (scanH m b h H) (peak h)

theorem locate_lb (m w : ℕ) : 72 ≤ locateW m w := by
  unfold locateW cornerW finalW; omega

variable (hv : View g b h .arg (data z V v W) z V v W)
    (ha : Paint W V → Anchor W V v) (o : Fin m) (hl : BoolMM.Correct L w H)
include hv ha hl

theorem middle_ok (hs : Sound W V) :
    Yields g (middle o L) (data z V v W) (Fault W V) (middleW m w) (finishH m b h H) := by
  refine byTriple_ok (hv.scan_ok o hl) ?_ ?_
  · intro i t j hc
    exact ⟨_,(record_ok (at1 g _ i t j) (at3 g _ i t j) (at2 g _ i t j)
      (at1 g _ i t j)).weaken (locate_lb m w) (Nat.zero_le _),
      .inr (.inl ⟨i,t,j,rfl,hc⟩)⟩
  · intro hn
    have hp := paint hs hn
    exact (locate_ok hv (ha hp) o hl).imp (fun _ hh => .inr (.inr ⟨hp,hh⟩))

theorem finish_ok :
    Yields g (finish o L) (data z V v W) (Fault W V) (finishW m w) (finishH m b h H) := by
  unfold finish finishW
  rw [show m * m = Fintype.card (Fin m × Fin m) by simp]
  refine Yields.seek (h := finishH m b h H) (T := fun p => Bad W V p.1 p.2)
    (fun p => (hv.bad_ok p.1 p.2).weaken le_rfl (le_max_right ..)) ?_ ?_
  · intro p hb
    exact ⟨_,(record_ok (at_const ..) (at_const ..) (at_const ..) (at_const ..)).weaken
      (by have hh := locate_lb m w; unfold middleW; omega) (Nat.zero_le _),
      .inl ⟨p.1,p.2,rfl,hb⟩⟩
  · intro hn
    exact middle_ok hv ha o hl (sound (fun i j => hn (i,j)))

end Rank2.Internal.Star.Panel
