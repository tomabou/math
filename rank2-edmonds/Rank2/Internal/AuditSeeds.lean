import Rank2.Internal.AuditScan

/-! A quadratic program, independent of the graph and the root set.
The register arrays at exit include a parent for every visited vertex.
No topological order or offline search is passed to this program. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Grow
open Expose.Play Internal Internal.Cut
open scoped Classical

variable {m k : ℕ} {E : Relation m} {A X V D : Set (Fin m)} {p : Parent m} {x o : Fin m}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def seed (m : ℕ) : Code (Input m) (State m) :=
  .pair (.seq .snd .snd) (.pair (emptyMask m) (identity m))

def next (o : Fin m) : Code (Board m) (State m) :=
  .keep (pick o) (.cond (.seq .snd .fst) (update m) (.seq .fst .snd))

def sweep (o : Fin m) : ℕ → Code (Input m) (State m)
  | 0 => seed m
  | k+1 => .keep (sweep o k) (next o)

def parents (o : Fin m) : Code (Input m) (Track m) := (sweep o m).seq (.seq .snd .snd)

theorem seed_ok (g : Gauge K) (E : Relation m) (V A : Set (Fin m)) :
    Cost g (seed m) (input E V A) (state A ∅ id) (6*m) 0 := by
  have ha := (Peek.snd (A := Edges m) (B := Both (Cut.Mask m) (Cut.Mask m))
    g (Scc.bits E) (included V,included A)).right.cost (low_mask g A)
  exact (ha.pair ((empty_ok g (D := Input m) (input E V A) m).pair
    (identity_ok g (D := Input m) (input E V A) m))).weaken (by omega) le_rfl

theorem next_ok (g : Gauge K) (o : Fin m)
    (s : Sweep E V A X D p) (hk : k ≤ D.ncard ∨ X = V) (hr : Reaches V A E) :
    ∃ Y U q, Sweep E V A Y U q ∧ (k+1 ≤ U.ncard ∨ Y = V) ∧
      Cost g (next o) (input E V A,state X D p) (state Y U q) (46*m+5) 0 := by
  obtain ⟨b,x,hx,hc⟩ := pick_ok g o E V A X D p
  have ht := (Peek.snd (A := Board m) (B := Scc.Best m)
    g (input E V A,state X D p) (b,x)).left.cost (h := 0) trivial
  unfold next
  cases b
  · have he := s.stop hr (Set.eq_empty_of_forall_notMem (hx.2 rfl))
    have hs := (Peek.fst (A := Board m) (B := Scc.Best m) g
      (input E V A,state X D p) (false,x)).right.cost
      (h := 0) ⟨low_mask g X,low_mask g D,low_track g p⟩
    have ht' := ht.cond (p := update m) (q := Code.fst.seq .snd) hs
    exact ⟨_,_,_,s,.inr he,(hc.keep ht').weaken (by omega) le_rfl⟩
  · have hv : x ∈ X \ D := hx.1 rfl
    have ht' := ht.cond (p := update m) (q := Code.fst.seq .snd) (update_ok g E V A X D p true x)
    refine ⟨_,_,_,s.next hv,?_,(hc.keep ht').weaken (by omega) le_rfl⟩
    rcases hk with h|rfl
    · left; rwa [Set.ncard_insert_of_notMem hv.2,Nat.add_le_add_iff_right]
    exact .inr (Set.Subset.antisymm (s.next hv).domain Set.subset_union_left)

theorem sweep_ok (g : Gauge K) (o : Fin m) (hr : Reaches V A E) (ha : A ⊆ V) (k : ℕ) :
    ∃ X D p, Sweep E V A X D p ∧ (k ≤ D.ncard ∨ X = V) ∧
      Cost g (sweep o k) (input E V A) (state X D p) (6*m+k*(46*m+5)) 0 := by
  induction k with
  | zero =>
    rw [sweep,zero_mul,add_zero]
    exact ⟨_,_,_,Sweep.start E ha,.inl (Nat.zero_le _),seed_ok g E V A⟩
  | succ k ih =>
    obtain ⟨X,D,p,s,hk,hc⟩ := ih
    obtain ⟨Y,U,q,t,hy,hb⟩ := next_ok g o s hk hr
    rw [sweep,Nat.succ_mul k]
    exact ⟨Y,U,q,t,hy,(hc.keep hb).weaken (by omega) le_rfl⟩

def work (m : ℕ) := 6*m+m*(46*m+5)

theorem parents_ok (g : Gauge K) (o : Fin m) (hr : Reaches V A E) (ha : A ⊆ V) :
    ∃ p : Parent m, Forest E A V p ∧ Cost g (parents o) (input E V A) p (work m) 0 := by
  obtain ⟨X,D,p,s,hk,hc⟩ := sweep_ok g o hr ha m
  have he : X = V := hk.elim (fun h => Set.eq_of_subset_of_ncard_le s.domain
    ((show V.ncard ≤ m by simpa using Set.ncard_le_card V).trans
      (h.trans (Set.ncard_le_ncard s.seen)))) id
  subst X
  have hh := (Peek.snd (A := Cut.Mask m) (B := Both (Cut.Mask m) (Track m))
    g (included V) (included D,p)).right.cost (low_track g p)
  exact ⟨p,s.toForest,(hc.seq hh).weaken (by unfold work; omega) le_rfl⟩

theorem work_le (m : ℕ) : work m ≤ 57*(m+1)^2 := by
  unfold work
  nlinarith

end Rank2.Audit.Grow
