import Rank2.Forest.Sight
import Rank2.Forest.TotalTest
import Rank2.Forest.Quota

/-! Attaching a persistent two-point record to each retained cross
entry. The total number of requests is at most the number of sites. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Archive
open Internal Circuit PairScan
open scoped Classical

variable {m p w h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {O : Memory m p} {C : Mid m K} {R : EntryTable m p K}
    {v u : Probe p K} {l : Positions O}
    {A : Wire} {g : Gauge K} {x : A K} {s : Sight A O}

def attach (i j : O.nodes) (t : Position O i j) (n : O.Note) (hn : n.1 = j) :
    Slip O i j :=
  ⟨coord t.1,t.1.1.property,hn ▸ n.2⟩

def slip (s : Sight A O) (i j : O.nodes) (t : Position O i j) :
    Select A (Slip O i j) :=
  (s.twice (O.forest.inPivot i) (coord t.1) (coord t.2)).bind fun n =>
    if h : n.1 = j then .label (attach i j t n h) else .fail

def Accept (C : Mid m K) (R : EntryTable m p K) (v : Probe p K)
    (i j : O.nodes) (a : Slip O i j) :=
  Saved (detector (R*v) (O.forest.inPivot i) a.arm * C) C (R*v) R a.memo

omit [DecidableEq K] in
theorem attached {i j : O.nodes} {t : Position O i j} {n : O.Note}
    (hn : n.1 = j)
    (ht : Saved (detector (R*v) (O.forest.inPivot i) (coord t.1) * C)
      C (R*v) R n.2) : Accept C R v i j (attach i j t n hn) := by
  subst j
  exact ht

theorem slipped (hs : s.Ready g x C R v u w h) (hl : Listed O C (R*v) l)
    (i : O.nodes) (j : ↥(quota l i)) :
    Selects g (slip s i j (read l i j)) x (Accept C R v i j.val)
      (Sight.work m w) (Sight.peak h) := by
  let t := read l i j
  let f : O.Note → Select A (Slip O i j.val) := fun n =>
    if h : n.1 = j.val then .label (attach i j.val t n h) else .fail
  have hh := hs.twice (k := O.forest.inPivot i) (i := coord t.1) (j := coord t.2)
    (hl.reads i j)
  have hf : ∀ n : O.Note, O.Notes (coord t.2)
      (detector (R*v) (O.forest.inPivot i) (coord t.1) * C) C R v n →
      Selects g (f n) x (Accept C R v i j.val) 0 0 := by
    intro n hn
    have he : n.1 = j.val :=
      O.cover.unique (v := (coord t.2).1) (i := n.1) (j := j.val) hn.1 t.2.1.property
    dsimp only [f]
    rw [dite_eq_left he]
    exact Selects.label (attached (i := i) (t := t) (n := n) he hn.2)

  have hx := hh.bind (k := f) (R := Accept C R v i j.val) (v := 0) (b := 0) hf
  rw [Nat.add_zero, max_eq_left (Nat.zero_le _)] at hx
  exact hx

abbrev Receipts (r : Routes O) := ∀ i, ∀ j : ↥(r i), Slip O i j

abbrev Assign (l : Positions O) := Receipts (quota l)

def atRoute (s : Sight A O) (l : Positions O) (i j : O.nodes) :
    Select A (Slip O i j) :=
  match l i j with
  | some t => slip s i j t
  | none => .fail

def sendAt (s : Sight A O) (l : Positions O) (r : Routes O) : Select A (Receipts r) :=
  (Flow.assured (fun t : Σ i, ↥(r i) => atRoute s l t.1 t.2.val)).bind fun v =>
    .label (fun i j => v ⟨i,j⟩)

def send (s : Sight A O) (l : Positions O) : Select A (Assign l) :=
  sendAt s l (quota l)

theorem pay_lists {H : Type} [Fintype H] {r : H → Finset H}
    (ht : (∑ i, (r i).card) ≤ m) (v : ℕ) :
    (∑ i, ∑ _j : ↥(r i), v) ≤ m*v := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
    ←Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ht

theorem selections {H : Type} [Fintype H] (r : H → Finset H)
    (V : ∀ i, ↥(r i) → Type) (F : ∀ i j, Select A (V i j))
    (U : ∀ i j, V i j → Prop)
    (ht : (∑ i, (r i).card) ≤ m) (hf : ∀ i j, Selects g (F i j) x (U i j) w h) :
    Selects g (Flow.assured fun i => Flow.assured (F i)) x
      (fun f => ∀ i j, U i j (f i j)) (m*w) h := by
  have hc (i : H) := Selects.assured (F := F i) (U := U i)
    (v := fun _ => w) (hf i)
  have hp := Selects.assured (F := fun i => Flow.assured (F i))
    (U := fun i f => ∀ j, U i j (f j))
    (v := fun i => ∑ _j : ↥(r i), w) hc
  exact hp.weaken (pay_lists (r := r) ht w) le_rfl

theorem orderedSelections {H : Type} [Fintype H] (r : H → Finset H)
    (V : ∀ i, ↥(r i) → Type) (F : ∀ i j, Select A (V i j))
    (U : ∀ i j, V i j → Prop)
    (ht : (∑ i, (r i).card) ≤ m) (hf : ∀ i j, Selects g (F i j) x (U i j) w h) :
    Selects g ((Flow.assured fun t : Σ i, ↥(r i) => F t.1 t.2).bind
      fun v => .label (fun i j => v ⟨i,j⟩)) x
      (fun f => ∀ i j, U i j (f i j)) (m*w) h := by
  have hi : Fintype.card (Σ i, ↥(r i)) ≤ m := by
    simpa only [Fintype.card_sigma,Fintype.card_coe] using ht
  have hp := Selects.assured (F:=fun t : Σ i, ↥(r i) => F t.1 t.2)
    (U:=fun t => U t.1 t.2) (v:=fun _ => w) (fun t => hf t.1 t.2)
  have hpay : (∑ _ : Σ i, ↥(r i), w) ≤ m*w := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ hi
  exact (hp.weaken hpay le_rfl).map
    (R:=fun f : (i : H) → (j : ↥(r i)) → V i j => ∀ i j, U i j (f i j))
    (k:=fun f i j => f ⟨i,j⟩) (fun _ hh i j => hh ⟨i,j⟩)

theorem sent (hs : s.Ready g x C R v u w h) (hl : Listed O C (R*v) l) :
    Selects g (send s l) x (fun f => ∀ i j, Accept C R v i j.val (f i j))
      (m*Sight.work m w) (Sight.peak h) := by
  have hb := Atlas.lists_bound (s := quota l) (p := O.forest.inPivot)
    hs.prepared.valid hl.partners
  refine orderedSelections (quota l) (fun i j => Slip O i j.val)
    (fun i j => atRoute s l i j.val) (fun i j => Accept C R v i j.val) hb ?_
  intro i j
  rw [atRoute,show l i j.val = some (read l i j) from (Option.some_get _).symm]
  exact slipped hs hl i j

end Rank2.Forest.Archive
