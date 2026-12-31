import Rank2.Forest.Launch

/-! Realize a family of local, internal, and exterior proposals,
keep all original requirements, and bound the number of affected
projectors by the final charged scale. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Retry
open Internal Circuit Secant Component Run Code Charge Job
open scoped Classical

variable {A : Wire} {m n s w d h U R b : ℕ} {J T K H : Type}
    [Field K] {a : A K} {g : Gauge K}
    {x y : Fin m → K} {cost bill : ℕ → ℕ}
    {P Q : Palette m J T K} {E : Engine d m J}
    {q : Depot A m J T} {F : Atlas m H} {c : J} {W : Support m}
    {z : Fin d → K} {l : List (Test (Key m J T))} {Z : Code A (Point d)}
    {jobs : List (Job A m J T)} [Fintype H] {r : Receipt m H} {D : Deck m H}

theorem Done.support (hu : Done F c g h z P x W l s D r y) :
    count r.deck.scope ≤ r.last := hu.accepted.deck.width

theorem Done.fresh (hu : Done F c g h z P x W l s D r y) (hz : Stage.Bounded g b z)
    (i : Fin m) : height g (y i) ≤ max b (height g (x i)) := by
  cases hi : r.deck.scope i
  · rw [←hu.accepted.offer.scope _ hi]
    exact le_max_right ..
  · obtain ⟨j,hj⟩ := hu.accepted.fresh _ hi
    rw [←hj]
    exact (hz j).trans (le_max_left ..)

theorem Done.registered (hu : Done F c g h z P x W l s D r y)
    {i : H} (hi : i ∈ r.deck.records) :
    F.selected i = true ∧ i ∈ r.changes := by
  obtain ⟨h₀,h₁⟩ := hu.accepted.deck.registered hi
  exact ⟨h₀,hu.accepted.touched (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁⟩)⟩

theorem Done.signal (hu : Done F c g h z P x W l s D r y)
    (ha : Aligned P x Q y) {i : H} (hi : i ∈ r.deck.records) :
    ∃ u : Signal m, (i,u) ∈ r.deck.extra ∧
      F.set i u.i = true ∧ F.set i u.j = false ∧ F.active u.j = true ∧
      (outward c c u.i u.j u.mode).value Q.read ≠ 0 := by
  obtain ⟨⟨j,u⟩,hu',hj⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  change j = i at hj
  subst j
  obtain ⟨_,h₁,h₂,h₃,_⟩ := hu.accepted.deck.valid _ hu'
  exact ⟨u,hu',h₁,h₂,h₃,by simpa [Signal.rule] using hu.accepted.exposed ha hu'⟩

omit [Fintype H] in
theorem Preserve.more (hv : Preserve F c P l) (r : List (Test (Key m J T))) :
    Preserve F c P (l ++ r) := ⟨hv.cover,hv.start,fun Q h => hv.all Q (clear_append.mp h).1⟩

variable [DecidableEq K] [Fintype J] [Online.Address H]


/-- Limit the length of the two saved input queues even outside the
correctness invariant. On a valid call both bounds are redundant. -/
def locked {α : Type} (U : ℕ) (l r : List (Test α)) := l.take U ++ r.take U

theorem locked_agree {α : Type} {l r : List (Test α)} (hw : weight (l++r) ≤ U) :
    locked U l r = l ++ r := by
  have hh (q : List (Test α)) : q.length ≤ weight q := by
    induction q with
    | nil => exact le_rfl
    | cons i q ih =>
      change q.length+1 ≤ 3+Circuit.size i.first+Circuit.size i.second+weight q
      omega
  rw [weight_append] at hw
  rw [locked,List.take_of_length_le ((hh l).trans (by omega)),
    List.take_of_length_le ((hh r).trans (by omega))]

def batch (hd : 15 ≤ d) (E : Engine d m J) (F : Atlas m H) (c : J) (s n U : ℕ)
    (Z : Code A (Point d)) (q : Depot A m J T) (l : List (Test (Key m J T)))
    (jobs : List (Job A m J T)) : Flow A (fun _ : Receipt m H => Point m) :=
  .keep (launch E n U Z q l jobs)
    (loop hd F c E n U Z q (locked U l (tests jobs)) (n+2) s (seed H (footprint jobs)))

def Batch (F : Atlas m H) (c : J) (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (P : Palette m J T K) (x : Fin m → K) (l : List (Test (Key m J T)))
    (jobs : List (Job A m J T)) (s : ℕ) :=
  Done F c g h z P x (footprint jobs) (l ++ tests jobs) s (seed H (footprint jobs))

def batchW (n w : ℕ) := (n+3)*roundW n w

theorem batch_ok (hd : 15 ≤ d)
    (he : Setup E g h n U R cost bill F c P x (l ++ tests jobs) Z q a z)
    (ho : Opening F g h P x l s n U a jobs) (hs : 0 < s) :
    Flows g (batch hd E F c s n U Z q l jobs) a
      (fun r t u => Batch F c g h z P x l jobs s r t ∧ u ≤ batchW n (bill r.last)) R := by
  unfold batch
  rw [locked_agree (show weight (l ++ tests jobs) ≤ U by have := he.old;omega)]
  obtain ⟨L,hE,hL,hR,hU,ht,hq,hz⟩ := he.supply s
  have hw : weight l + 653*m ≤ U := by
    have := he.old
    rw [weight_append] at this
    omega
  obtain ⟨y,hy,hu⟩ := launch_ok hE hL ht hq hz he.point ho hU hw c
  refine (Flows.keep (b := R) hy ?_).weaken (max_le hR le_rfl)
  refine Flows.change (run hd he hu hs) ?_
  rintro r t u ⟨hr,hv⟩
  have hh := round_mono n (he.mono hr.ge)
  refine ⟨hr,?_⟩
  rw [batchW,Nat.succ_mul (n+2)]
  omega

end Rank2.Forest.Retry
