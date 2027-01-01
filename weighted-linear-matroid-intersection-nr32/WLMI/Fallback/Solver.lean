import WLMI.Fallback.Augment

/-!
# A deterministic solver on the original input

The maximum-weight set at each cardinality is visited exactly once.
There are no assumptions on rank, signs, characteristic or dimensions.
-/
noncomputable section
namespace WLMI
open Finset
variable {K : Type} [Field K] {r n : ℕ}
  {D F A : Tab K r n} {w : Wt n} {a : Lab r n}

def sumRange {M : Type} [AddCommMonoid M] (f : Fin n → M) : M :=
  (List.finRange n).foldr (fun e z => f e + z) 0

theorem sumRange_eq {M : Type} [AddCommMonoid M] (f : Fin n → M) :
    sumRange f = ∑ i, f i := by
  have he : (List.finRange n).toFinset = univ := by ext; simp
  simpa only [he, List.sum_eq_foldr, List.foldr_map, sumRange] using
    (List.sum_toFinset f (List.nodup_finRange n)).symm

def total {M : Type} [AddCommMonoid M] (a : Lab r n) (w : Fin n → M) : M :=
  sumRange fun i => ((a i).map w).getD 0

theorem Basic.total {M : Type} [AddCommMonoid M] (ha : Basic A a) (v : Fin n → M) :
    WLMI.total a v = ∑ e ∈ picked a, v e := by
  rw [WLMI.total,sumRange_eq]
  have he (i : Fin r) : ((a i).map v).getD 0 =
      ∑ e ∈ picked a, if a i = some e then v e else 0 := by
    cases hi : a i with
    | none => simp
    | some e =>
      have hm : e ∈ picked a := mem_picked.mpr ⟨i,hi⟩
      simp [hm]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨i,hi⟩ := mem_picked.mp he
  rw [sum_eq_single i]
  · simp [hi]
  · intro j _ hn
    exact ite_eq_right fun h => hn (ha.unique h hi)
  · simp

def peak (w : Wt n) := (List.finRange n).foldr (fun e z => max (w e) z) 0

theorem peak_ge (w : Wt n) (e : Fin n) : w e ≤ peak w := by
  have he := List.mem_finRange e
  unfold peak
  generalize List.finRange n = l at he ⊢
  induction l with
  | nil => simp at he
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp he with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

def vacant (r n : ℕ) : Lab r n := fun _ => none

@[simp] theorem picked_vacant : picked (vacant r n) = ∅ := by ext; simp [vacant]

def start (D F : Tab K r n) (w : Wt n) : State K r n :=
  let z := peak w
  (((D,vacant r n), (F,vacant r n)), (fun _ => z, fun _ => 0))

theorem start_ok : Good D F w (start D F w) := by
  constructor
  · exact ⟨fun _ _ _ _ => .rfl, fun _ _ _ _ => .rfl, by simp [Basic,start,vacant],
      by simp [Basic,start,vacant],rfl⟩
  · refine ⟨peak w,0,?_,?_,?_,?_⟩
    · intro i j e _; simpa [start] using peak_ge w e
    · simp [Matched,start,vacant]
    · simp [FloorAt,start]
    · simp [FloorAt,start]

abbrev Collect (K : Type) (r n : ℕ) := State K r n × Lab r n

def improve (w : Wt n) (a b : Lab r n) : Lab r n :=
  if total a w ≤ total b w then b else a

def finish (a b : Lab r n) : Output r n :=
  (if total a (fun _ => (1 : ℕ)) = r then some a else none,a,b)

structure Track (D F : Tab K r n) (w : Wt n) (x : Collect K r n) : Prop where
  good : Good D F w x.1
  uniq : ∃ A : Tab K r n, Basic A x.2
  ok : Common D F (picked x.2)
  opt : ∀ t, Common D F t → t.card ≤ (picked x.1.1.1.2).card → wt w t ≤ wt w (picked x.2)

theorem start_track : Track D F w (start D F w,vacant r n) := by
  refine ⟨start_ok, ⟨D,by simp [Basic,vacant]⟩,
    (start_ok (D := D) (F := F) (w := w)).valid.common,?_⟩
  intro t _ ht
  simp [start] at ht
  simp [ht]

variable {x : Collect K r n} {y : State K r n}

theorem Track.progress (h : Track D F w x) (hy : Good D F w y)
    (hc : (picked y.1.1.2).card = (picked x.1.1.1.2).card + 1) :
    Track D F w (y,improve w x.2 y.1.1.2) := by
  obtain ⟨A,ha⟩ := h.uniq
  have hb := hy.valid.ba
  have hle (t) (ht : Common D F t) (hk : t.card ≤ (picked y.1.1.2).card) :
      wt w t ≤ wt w (picked x.2) ∨ wt w t ≤ wt w (picked y.1.1.2) := by
    rcases hk.lt_or_eq with hlt|he
    · exact .inl (h.opt t ht (by omega))
    · exact .inr (hy.best.2 t ht he)
  simp only [improve,ha.total,hb.total]
  split
  · rename_i hcomp
    refine ⟨hy, ⟨_,hb⟩,hy.valid.common, fun t ht hk => ?_⟩
    exact (hle t ht hk).elim (fun h => h.trans hcomp) id
  · rename_i hcomp
    refine ⟨hy,h.uniq,h.ok, fun t ht hk => ?_⟩
    exact (hle t ht hk).elim id (fun h => h.trans (le_of_not_ge hcomp))

theorem finish_basis (ha : Basic A a) (h : Largest D F w (picked a)) :
    Solution D F w (if total a (fun _ => (1:ℕ)) = r then some a else none) := by
  simp only [ha.total, sum_const,smul_eq_mul,mul_one]
  split
  · rename_i hc
    refine ⟨basis_iff.mpr ⟨h.1.1,hc⟩,fun t ht => ?_⟩
    obtain ⟨ht',he⟩ := basis_iff.mp ht
    exact h.1.2 t ht' (he.trans hc.symm)
  · rename_i hc
    rintro ⟨t,ht⟩
    obtain ⟨ht',he⟩ := basis_iff.mp ht
    exact hc (le_antisymm h.1.1.1.card_le (he ▸ h.2 _ ht'))

theorem Track.done (h : Track D F w x) (hm : Largest D F w (picked x.1.1.1.2)) :
    Correct (D,F,w) (finish x.1.1.1.2 x.2) :=
  ⟨finish_basis h.good.valid.ba hm,hm,h.ok,fun t ht => h.opt t ht (hm.2 t ht)⟩

variable [DecidableEq K]

def roundStep (w : Wt n) (x : Collect K r n) : Collect K r n ⊕ Output r n :=
  match augment w x.1 with
  | none => .inr (finish x.1.1.1.2 x.2)
  | some y => .inl (y,improve w x.2 y.1.1.2)

def solve (p : Input K r n) : Output r n :=
  (loop (roundStep p.2.2) (r+1) (start p.1 p.2.1 p.2.2,vacant r n)).getD
    (none,vacant r n,vacant r n)

theorem solver_total (p : Input K r n) :
    ∃ out, loop (roundStep p.2.2) (r+1) (start p.1 p.2.1 p.2.2,vacant r n) = some out ∧
      Correct p out := by
  rcases p with ⟨D,F,w⟩
  let m (x : Collect K r n) := r - (picked x.1.1.1.2).card
  apply loop_total (P := Track D F w) (m := m) _ start_track (by dsimp [m]; omega)
  intro x hx
  have h := hx.good.augment_ok
  dsimp only [roundStep]
  cases hy : augment w x.1 with
  | none =>
    rw [hy] at h
    exact ⟨by simp, by intro out ho; cases ho; exact hx.done h⟩
  | some y =>
    rw [hy] at h
    change Good D F w y ∧ (picked y.1.1.2).card = _ at h
    refine ⟨?_,by simp⟩
    intro z hz
    cases hz
    refine ⟨hx.progress h.1 h.2,?_⟩
    have hk := h.1.valid.common.1.card_le
    have he := h.2
    dsimp [m]
    omega

theorem solve_correct (p : Input K r n) : Correct p (solve p) := by
  obtain ⟨out,he,hc⟩ := solver_total p
  unfold solve
  rw [he]
  exact hc

end WLMI
