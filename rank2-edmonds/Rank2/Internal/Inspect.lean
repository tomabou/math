import Rank2.Internal.Patch

/-! Uniform inspection for the two designated seed edges. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag BoolMM

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {W : Cells m K} {z : Fin d → K}
    {P : Code D (Data d m)} {i j p q v k : Fin m}
    {a c e f : SiteAddr D m} {L : Library d m} {H : Polynomial ℕ}
    {A : Mid m K}

def orders (P : Code D (Data d m)) (o : Fin m) (L : Library d m)
    (a c e f : SiteAddr D m) :=
  byTriple (cycle P o L a c e f) (cycled a c e f)
    (byTriple (cycle P o L c a e f) (cycled a c e f) (done o))

def examine (P : Code D (Data d m)) (o : Fin m) (L : Library d m)
    (a c e f : SiteAddr D m) :=
  seek (fun r : Fin m × Fin m => missing P a c e f r.1 r.2)
    (fun r => report true true a c e f (.addr r.1) (.addr r.2) (.addr r.1))
    (orders P o L a c e f)

def inspect (P : Code D (Data d m)) (o : Fin m) (L : Library d m)
    (a c e f : SiteAddr D m) :=
  Code.cond (Reads.check (reader P) (.inr 5) a c e f)
    (examine P o L a c e f) (report true true a c e f a c e)

def orderW (m w : ℕ) := Scout.seekW m time w + (1 + (Scout.seekW m time w + (1+128)))
def examineW (m w : ℕ) := m*m*(time+1)+orderW m w
def inspectW (m w : ℕ) := fee+(1+examineW m w)

namespace View
variable (hv : View g b h P X z (leaves k) v W) (ha : At g a X i) (hc : At g c X j)
    (he : At g e X p) (hf : At g f X q) (hh : Patch W (leaves k) i j p q)
    (hg : ∀ x ∈ leaves k, ∀ y ∈ leaves k, block A x y = W x y)
    (o : Fin m) (hl : BoolMM.Correct L w H)
include hv ha hc he hf hh hg hl

theorem orders_ok (hs : Spec W i j p q)
    (hp : ∀ x ∈ leaves k, ∀ y ∈ leaves k, x ≠ y → Match W i j p q x y) :
    Yields g (orders P o L a c e f) X (Verdict A k W) (orderW m w) (peak h) := by
  rw [orders,orderW,← max_self (peak h)]
  refine byTriple_ok (hv.cycle_ok ha hc he hf o hl) ?_ ?_
  · intro x y t ht
    exact (cycled_ok ha hc he hf (hh.first ht) A).weaken (by omega) (Nat.zero_le _)
  · intro h₁
    rw [← max_self (peak h)]
    refine byTriple_ok (hv.cycle_ok hc ha he hf o hl) ?_ ?_
    · intro x y t ht
      exact (cycled_ok ha hc he hf (hh.second ht) A).weaken le_rfl (Nat.zero_le _)
    · intro h₂
      have ht : Criteria W (leaves k) i j p q :=
        ⟨hs,hp,fun x hx y hy t ht hd => h₁ x y t ⟨hx,hy,ht,hd⟩,
          fun x hx y hy t ht hd => h₂ x y t ⟨hx,hy,ht,hd⟩⟩
      exact (done_ok g X o (ht.accept hh.seeds hg) W).weaken le_rfl (Nat.zero_le _)

theorem examine_ok (hs : Spec W i j p q) :
    Yields g (examine P o L a c e f) X (Verdict A k W) (examineW m w) (peak h) := by
  unfold examine examineW
  rw [show m*m = Fintype.card (Fin m × Fin m) by simp]
  refine Yields.seek (T := fun r => Missing W (leaves k) i j p q r.1 r.2)
    (fun r => hv.missing_ok ha hc he hf r.1 r.2) ?_ ?_
  · intro r hr
    exact ⟨_,(report_ok true true ha hc he hf (at_const ..) (at_const ..)
      (at_const ..)).weaken (by unfold orderW; omega) (Nat.zero_le _),hh.missing hr⟩
  · intro hn
    refine hv.orders_ok ha hc he hf hh hg o hl hs ?_
    intro x hx y hy hxy
    by_contra ht
    exact hn (x,y) ⟨hxy,hx,hy,ht⟩

theorem inspect_ok :
    Yields g (inspect P o L a c e f) X (Verdict A k W) (inspectW m w) (peak h) := by
  rw [inspect,inspectW,← max_self (peak h)]
  refine Yields.cond ((Reads.spectrum hv.reads ha hc he hf).weaken
    (show Reads.time 34 ≤ fee from le_rfl) (show Reads.high h ≤ peak h from le_max_right ..))
    (hv.examine_ok ha hc he hf hh hg o hl) ?_
  intro hn
  exact ⟨_,(report_ok true true ha hc he hf ha hc he).weaken
    (by unfold examineW orderW; omega) (Nat.zero_le _),hh.spec hn⟩

end View
end Rank2.Internal.Star.Panel
