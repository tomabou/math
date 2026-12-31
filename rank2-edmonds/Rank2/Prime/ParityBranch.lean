import Rank2.Prime.ParityKernel

/-! Explicit recursive composition. Both mask arrays and the right input point
are read and written with their full table-loop costs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Code Run Internal Cut

variable {I J T K : Type} [Field K] [DecidableEq K]
    [Fintype I] [Fintype J] [Fintype T] {H : Panel T K} {c : T → K}
    {s : I → Bool} {t : J → Bool} {g : Gauge K} {N b w u n C G h d : ℕ}
    {E : Engines I J} {e : I ⊕ J ≃ T} {l : Decide I} {r : Decide J}

def mergeMask (e : I ⊕ J ≃ T) : Code (Both (Tagged T I) (Tags J)) (Tags T) :=
  .tab fun i => Sum.elim (.atIdx (.seq .fst .snd)) (.atIdx .snd) (e.symm i)

theorem merge_ok (g : Gauge K) (H : Panel T K) (c : T → K) (s : I → Bool) (t : J → Bool)
    (e : I ⊕ J ≃ T) (hn : 0 < n) (hi : Fintype.card (Pair I) ≤ n)
    (hj : Fintype.card (Pair J) ≤ n) :
    Meets ((mergeMask e).run (height g) (((H,c),s),t)) (together e s t) (4*(n*n)) 0 := by
  have he : Fintype.card T ≤ n := by
    rw [Fintype.card_prod,Fintype.card_fin] at hi hj
    rw [← Fintype.card_congr e,Fintype.card_sum]
    omega
  refine Meets.weaken (w := Fintype.card T*(2+2)) (h := 0) ?_ (by
    have hl := he.trans (Nat.le_mul_of_pos_left n hn)
    omega) le_rfl
  apply Code.tab_meets
  intro i
  unfold together
  cases e.symm i <;> exact ⟨rfl,le_rfl,le_rfl⟩

variable [DecidableEq I]

def rightInput (E : Engines I J) (e : I ⊕ J ≃ T) : Code (Tagged T I) (Src J) :=
  .pair (shifted E (first e) (last e)) (.tab fun j => .atIdx (.seq .fst .snd) (last e j))

def branch (E : Engines I J) (e : I ⊕ J ≃ T) (l : Decide I) (r : Decide J) : Decide T :=
  ((take (first e)).seq l).keep (((rightInput E e).seq r).keep (mergeMask e))

theorem right_ok (hw : Works E n w u C G) (hh : Seen g N b H c)
    (hd : (packet (sub H (first e) (first e)) s (c ∘ first e)).det ≠ 0) :
    Meets ((rightInput E e).run (height g) ((H,c),s)) (rest e H c s,c ∘ last e)
      (147*(n*n)+6*w+u) (shiftedH n C G b (probeH N b)) := by
  have hm := shifted_ok hw hh.2.1 hh.small (first e) (last e) hd
  have hc : Meets ((.seq .fst .snd : Code (Tagged T I) (Table T Scalar)).run
      (height g) ((H,c),s)) c 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hj := hw.hj
  rw [Fintype.card_prod,Fintype.card_fin] at hj
  have hl := Nat.le_mul_of_pos_left n hw.hn
  exact (pair_meets hm.run (Code.tab_meets fun j => atIdx_meets (last e j) hc)).weaken
    (by omega) (by omega)

def Solves [DecidableEq T] (q : Decide T) (w N b d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (H : Panel T K) (c : T → K),
    Seen g N b H c → ∃ a, Meets (q.run (height g) (H,c)) a w d ∧ (packet H a c).det ≠ 0

omit [DecidableEq I] [Fintype I] [Fintype J] [Field K] [DecidableEq K] in
theorem Solves.weaken [DecidableEq T] {q : Decide T} {h' : ℕ} (h : Solves q w N b d)
    (hu : w ≤ u) (hh : d ≤ h') : Solves q u N b h' := by
  intro K _ _ g H c hx
  obtain ⟨a,ha,hd⟩ := h K g H c hx
  exact ⟨a,ha.weaken hu hh,hd⟩

omit [Field K] [DecidableEq K] in
theorem branch_ok [DecidableEq J] [DecidableEq T] (hw : Works E n w u C G)
    (hp : shiftedH n C G b (probeH N b) ≤ d)
    (hl : Solves l h N b d) (hr : Solves r h N b d) (e : I ⊕ J ≃ T) :
    Solves (branch E e l r) (2*h+171*(n*n)+6*w+u) N b d := by
  intro K _ _ g H c hx
  obtain ⟨s,hs,hD⟩ := hl K g _ _ (hx.left e)
  obtain ⟨t,ht,hR⟩ := hr K g _ _ (hx.right e hD)
  have ha := Code.seq_meets (take_ok g H c hw.hn hw.hi (first e)) hs
  have hb := Code.seq_meets (right_ok hw hx hD) ht
  have hc := merge_ok g H c s t e hw.hn hw.hi hw.hj
  exact ⟨_,(Code.keep_meets ha (Code.keep_meets hb hc)).weaken
    (by omega) (by omega),Cut.join e hD hR⟩

end Rank2.Parity

