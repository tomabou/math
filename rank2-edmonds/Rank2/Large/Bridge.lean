import Rank2.Large.Reporter

/-! The backward traversal needs a single cross-group block at a
time. Evaluate it directly from the original frame and the small
pivot matrices, without materializing the full current matrix. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Transfer Scheme

variable {m n w b c H G : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {α : Site m I J} {x : Snapshot α K} {g : Gauge K} {A D : Finset (Fin m)}
  {U : Matrix Unit (Line A.card) K}

def bridgeCode (k : Scheme n w H G) (α : Site m I J)
    (s : CompactIndex.Book A) (t : CompactIndex.Book D) :
    Code α.Frame (Mat (Line A.card) (Line D.card)) :=
  (k.action α.Y α.Z (coords A) α.W α.left α.base α.rows α.moved α.pivot
    (α.base.seq (getRows ((↑) : coords A → Line m) t.outer))
    (α.base.seq (getRows ((↑) : α.W → Line m) t.outer))
    (α.left.seq (getRows ((↑) : α.Y → I) t.outer))).seq
      (getRows (orderedRow (B := coords A) s Subset.rfl) id)

theorem bridge_ok (k : Scheme n w H G) (h : x.Ready g b n)
    (ha : Fintype.card (Line A.card) ≤ n) (hd : Fintype.card (Line D.card) ≤ n) :
    k.Done g b x.frame (bridgeCode k α (CompactIndex.canonical A) (CompactIndex.canonical D)) (bridge x.center A D) 22 := by
  have ht : Fintype.card (coords A) ≤ n := by rw [Fintype.card_coe,coords_size,← line_size]; exact ha
  have hl : k.Done g b x.frame α.left x.L 0 := Done.start k ⟨rfl,le_rfl,le_rfl⟩ h.left
  have hc : k.Done g b x.frame α.base x.C 0 := Done.start k ⟨rfl,le_rfl,le_rfl⟩ h.base
  have hr : k.Done g b x.frame α.rows x.R 0 := Done.start k ⟨rfl,le_rfl,le_rfl⟩ h.rows
  have hw : k.Done g b x.frame α.moved (sectionM x.S α.W) 0 :=
    Done.start k ⟨rfl,le_rfl,le_rfl⟩ h.moved
  have hq : k.Done g b x.frame α.pivot x.Q 0 := Done.start k ⟨rfl,le_rfl,le_rfl⟩ h.pivot
  have h₁ := hc.take (f := ((↑) : coords A → Line m)) (q := label D) ht hd
  have h₂ := hc.take (f := ((↑) : α.W → Line m)) (q := label D) h.w hd
  have h₃ := hl.take (f := ((↑) : α.Y → I)) (q := label D) h.y hd
  have h₄ := action_ok (A := (axis K D)ᵀ) (B := coords A) (j := 1) hl hc hr hw hq
    (by rw [mul_axis,axes_mul]; exact h₁) (by rw [mul_axis,axes_mul]; exact h₂)
    (by rw [mul_axis,axes_mul]; exact h₃) h.support h.y h.z h.w ht hd
  have h₅ := h₄.take (f := compactRow (G := A) (B := coords A) Subset.rfl) (q := id) ha hd
  rw [mul_axis,axes_mul] at h₅
  rw [bridge,mul_axis,axis_mul]
  exact h₅

abbrev Carry (α : Site m I J) (A : Finset (Fin m)) := Both α.Frame (Reporter.LineRow A.card)

def carryAt (k : Scheme n w H G) (α : Site m I J)
    (s : CompactIndex.Book A) (t : CompactIndex.Book D) :
    Code (α.Carry A) (Reporter.LineRow m) :=
  (k.times .snd (.seq .fst (bridgeCode k α s t))).seq (Row.extend t)

def carry (k : Scheme n w H G) (α : Site m I J) (A D : Finset (Fin m)) :
    Code (α.Carry A) (Reporter.LineRow m) :=
  (CompactIndex.compute A).route fun s => (CompactIndex.compute D).route (carryAt k α s)

def carryWork (m w : ℕ) := 25*w + matCost 1 (m*2) 4
def carryPeak (n H G b c : ℕ) := max (roof n H G (b+c+2) 23) 2

theorem carry_ok (k : Scheme n w H G) (h : x.Ready g b n)
    (ha : Fintype.card (Line A.card) ≤ n) (hd : Fintype.card (Line D.card) ≤ n)
    (hu : Row.Short g c U) :
    Row.Short g (c + Row.increment n (roof n H G b 22)) (U * bridge x.center A D * axis K D) ∧
      Reads g (carry k α A D) (x.frame,U) (U * bridge x.center A D * axis K D)
        (carryWork m w) (carryPeak n H G b c) := by
  have hs := bridge_ok k h ha hd
  have hs' := bridge_ok k (h.raise (Nat.le_add_right b c |>.trans (Nat.le_add_right _ 2))) ha hd
  have hf : Meets ((Code.fst : Code (α.Carry A) _).run (height g) (x.frame,U)) x.frame 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ht : k.Done g (b+c+2) (W := α.Carry A) (x.frame,U) (.seq .fst (bridgeCode k α (CompactIndex.canonical A) (CompactIndex.canonical D)))
      (bridge x.center A D) 22 := ⟨(seq_meets hf hs'.expr.1).weaken (by omega) (by omega),hs'.expr.2⟩
  have hh : k.Done g (b+c+2) (W := α.Carry A) (x.frame,U) .snd U 0 :=
    Done.start _ ⟨rfl,le_rfl,le_rfl⟩ (hu.small.mono (by omega))
  have he := hh.mul ht ((Fintype.card_unit.le).trans k.pos) ha hd
  have h₁ := CompactIndex.compute_ok A (height g) (W := α.Carry A) (x.frame,U)
  have h₂ := CompactIndex.compute_ok D (height g) (W := α.Carry A) (x.frame,U)
  have h₃ := h₂.route (f := carryAt k α (CompactIndex.canonical A))
    (seq_meets he.expr.1 (Row.extend_ok g _))
  have h₄ := h₁.route (f := fun s => (CompactIndex.compute D).route (carryAt k α s)) h₃
  refine ⟨(hu.act hs.expr.2 ha hd).lift,h₄.weaken ?_ (by rw [zero_max,zero_max];exact le_rfl)⟩
  have hc := CompactIndex.fee_le ha
  have hv := CompactIndex.fee_le hd
  have hm : n ≤ n*n := by simpa only [sq] using Nat.le_self_pow (show 2 ≠ 0 by decide) n
  have := k.area
  have := k.pos
  unfold carryWork
  omega

end Rank2.Large.Site
