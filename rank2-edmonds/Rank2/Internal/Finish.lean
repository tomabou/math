import Rank2.Internal.Insert

/-! The three possible steps after alignment. All working bounds
compose to constant depth. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge.Scene
open Surface Transfer Pencil Frag
open Forest (Tree)

variable {m n d h c w H : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {M : Surface m K} {T : Tree (Support.all m)}
    {z : Fin d → K} {x : K} {r i j : Fin m} {v : Fin 3 → K}
    {u : Fin m → K} {S : Mid m K}

abbrev Finish (d m : ℕ) := Code (Track d m) (Point m)

def proceed (Q : Finish d m) : Code (Bid d m) (Point m) :=
  .seq (.pair (sites (.seq .fst .fst) 0)
    (.pair .snd (.seq (sweep m) Q))) (prepend m)

def finish (hd : trials m ≤ d) : ℕ → Finish d m
  | 0 => zero _
  | n+1 => .cond (before m) (.keep (seekStep hd) (proceed (finish hd n))) (zero m)

def stepW (m : ℕ) := beforeW m + (1+(seekW m+(sweepW m+3)))

def finishW (m n : ℕ) := n*stepW m+m*3

def boundH (n h c H : ℕ) :=
  max H (max (sweepH h) (c+span n c+3))

def finishH (m c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 2
  | n+1, h => max (beforeH m h) (max 2
      (max (acceptH m h) (boundH n h c (finishH m c n (sweepH h)))))

variable (hz : Stage.Alphabet g c z) (hc : c+2 ≤ h)
    (hm : Small g h M) (hb : Stage.Bounded g h v) {Q : Finish d m}

include hz hc hm hb in
theorem proceed_ok (hx : height g x ≤ c)
    (hs : Resolves M.mid (scales (spike r x)) S)
    (hed : Done g c n T (M.update r x) Q
      (pack z T.parent (M.update r x) i j r,rotate v x) w H) :
    Done g c (n+1) T M (proceed Q) ((pack z T.parent M r i j,v),x)
      (sweepW m+w+3) (boundH n h c H) := by
  let Y := pack z T.parent M r i j
  have hp := (Peek.fst (A := Track d m) (B := Scalar) g (Y,v) x).left
  have ht := (Peek.snd (A := Track d m) (B := Scalar) g (Y,v) x).cost (h := c) hx
  have hr := sites_ok hp 0
  have hu := sweep_ok hz hc hm hb hx T r i j
  obtain ⟨a,ha,hl,he⟩ := hed
  have he' : Answer T M.mid M.rhs (spike r x+a) := by
    rw [moved_mid M hs,moved_col M hs] at he
    exact he.prepend (spike_supported rfl _) hs
  have hp' := (hr.pair (ht.pair (hu.seq ha))).seq (prepend_ok hx hl r)
  have hh : c+span n c+3 = span (n+1) c := by unfold span; rw [Nat.succ_mul]; omega
  exact ⟨_,hp'.weaken (by omega) (by unfold boundH; omega),
    hh ▸ prepend_low hx hl r,he'⟩

include hz hc hm hb in
theorem continue_ok {hd : trials m ≤ d}
    (hu : Phase T M.mid M.rhs u r i j (n+1)) (hh : Hint T M r i j)
    (hv : v = u ∘ Bundle.triple r i j)
    (next : ∀ {x}, Small g (sweepH h) (M.update r x) →
      Stage.Bounded g (sweepH h) (rotate v x) →
      Tracks T (M.update r x) i j r (rotate v x) n →
      Done g c n T (M.update r x) Q (pack z T.parent (M.update r x) i j r,rotate v x) w H) :
    Done g c (n+1) T M (.keep (seekStep hd) (proceed Q)) (pack z T.parent M r i j,v)
      (seekW m+(sweepW m+w+3)) (max (acceptH m h) (boundH n h c H)) := by
  obtain ⟨x,hx,hc',hs⟩ := seek_ok hz hc hm hb hu hh hv hd
  have hu' := sweep_ok hz hc hm hb hc' T r i j
  have he := next hu'.low.1.2.1 hu'.low.2 (rotate_ok hu hh hv hs)
  obtain ⟨a,ha,hb',hd'⟩ := proceed_ok hz hc hm hb hc' hs.regular he
  exact ⟨a,hx.keep ha,hb',hd'⟩

include hz hc hm hb in
theorem finish_ok (hd : trials m ≤ d) (ht : Tracks T M r i j v n) :
    Done g c n T M (finish hd n) (pack z T.parent M r i j,v)
      (finishW m n) (finishH m c n h) := by
  induction n generalizing r i j M v h with
  | zero =>
    have he : ¬ Hint T M r i j := by obtain ⟨u,hu,_⟩ := ht; exact hu.finished
    exact (zero_ok (A := Track d m) g c (pack z T.parent M r i j,v) ht he).weaken
      (by unfold finishW; omega) le_rfl
  | succ n ih =>
    obtain ⟨f,hf,he⟩ := before_ok hz hc hm T r i j v
    let F := finish hd n
    have hu : Done g c (n+1) T M (if f then (seekStep hd).keep (proceed F) else zero m)
        (pack z T.parent M r i j,v) (seekW m+(sweepW m+finishW m n+3))
        (max 2 (max (acceptH m h) (boundH n h c (finishH m c n (sweepH h))))) := by
      by_cases hs : f = true
      · rw [ite_eq_left hs]
        have hh := he.mp hs
        obtain ⟨u,hu,hv⟩ := ht
        have hl : c+2 ≤ sweepH h := hc.trans (le_max_of_le_left (le_max_left _ _))
        exact (continue_ok (hd := hd) (Q := F) (w := finishW m n) (H := finishH m c n (sweepH h))
          hz hc hm hb hu hh (hv hh) (fun hm' hb' ht' =>
            ih hl hm' hb' ht')).weaken le_rfl (le_max_right _ _)
      · rw [ite_eq_right hs]
        exact (zero_ok (A := Track d m) g c (pack z T.parent M r i j,v) ht
          (mt he.mpr hs)).weaken (by unfold finishW; omega) (le_max_left _ _)
    obtain ⟨a,ha,hl,ht⟩ := hu
    refine ⟨a,(Cost.cond hf ha).weaken ?_ le_rfl,hl,ht⟩
    unfold finishW
    rw [Nat.succ_mul]
    unfold stepW
    omega

end Rank2.Internal.Bridge.Scene
