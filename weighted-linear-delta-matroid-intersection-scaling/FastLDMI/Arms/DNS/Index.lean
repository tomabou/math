import FastLDMI.Arms.DNS.Progress
import FastLDMI.Arms.DNS.Trim
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Per-path index API

All sets in `Index`, `Sample`, `Answer` and `reserve` are for proofs.
Clients issue scalar-indexed calls against the current root pointer.
-/

variable {l r : List V} {T U : Seg V}

structure Index (B : Matrix V V K) (l : List V) (k : ℕ) (s : Finset V) (T : Seg V) : Prop where
  ready : T.Ready B l.toFinset k
  cover : T.cover = l
  live : T.live = s
  bound : l.length ≤ 2^k

def reserve (l : List V) (k : ℕ) (T : Seg V) := T.pot l.toFinset k

theorem Index.subset (g : Index B l k s T) : s ⊆ l.toFinset := by
  intro i p
  rw [← g.cover,List.mem_toFinset]
  exact Seg.mem_cover (g.live.symm ▸ p)

theorem Index.size (g : Index B l k s T) : l.toFinset.card = l.length :=
  List.toFinset_card_of_nodup (g.cover ▸ g.ready.nodup)

theorem Index.card (g : Index B l k s T) : s.card ≤ 2^k :=
  (card_le_card g.subset).trans (by rw [g.size];exact g.bound)

theorem Index.pot (g : Index B l k s T) :
    reserve l k T ≤ 1000*k*l.length^2 := by
  have r := T.pot_bound l.toFinset k
  rw [g.cover,g.size] at r
  unfold reserve
  exact (Nat.le_add_right _ _).trans (r.trans (by apply le_of_eq;ring))

variable [DecidableEq K] {c : K}

theorem start (B : Matrix V V K) (x : V) (l : List V) (a : 0 < l.length) (b : l.length ≤ 2^k)
    (d : l.Nodup) :
    let p := Seg.prepare B l x k l
    Index B l k l.toFinset p.result ∧ p.time + reserve l k p.result ≤
      1000*(k+1)*l.length^2 := by
  have y := Seg.prepare_ok B l x k l a b le_rfl d
  have q : Index B l k l.toFinset (Seg.prepare B l x k l).result :=
    ⟨y.ready,y.cover,y.live,b⟩
  refine ⟨q,?_⟩
  have t := y.time
  unfold Seg.tariff at t
  have p := q.pot
  nlinarith [show l.length ≤ l.length^2 by nlinarith]

theorem Index.trim (g : Index B l k s T) (e : ∀ i ∈ r, i ∈ s) :
    let p := T.trim B l r
    Index B l k (s \ r.toFinset) p.result ∧ reserve l k p.result = reserve l k T ∧
    p.time ≤ 4+100*(l.length+1)*(k+2)*r.length := by
  have y := g.ready.trim k g.cover (u' := r)
    (fun i p => List.mem_toFinset.mp (g.subset (e i p)))
  exact ⟨⟨y.ready,y.cover,by rw [y.live,g.live],g.bound⟩,y.pot,y.time⟩

def neighbors (B : Matrix V V K) (s : Finset V) (i : V) := s.filter (fun x => B i x ≠ 0)

omit [DecidableEq V] in
@[simp] theorem mem_neighbors : x ∈ neighbors B s i ↔ x ∈ s ∧ B i x ≠ 0 := mem_filter

def degree (B : Matrix V V K) (s : Finset V) (i : V) := (neighbors B s i).card

def expense (k b : ℕ) := 100+500*k*b

structure Listed (B : Matrix V V K) (l : List V) (k : ℕ) (s : Finset V) (T : Seg V)
    (u : Finset V) (b : ℕ) (p : Seg.Reply V) : Prop where
  index : Index B l k s p.result.1
  sample : Sample u b p.result.2
  cost : p.time+reserve l k p.result.1 ≤ reserve l k T + expense k b

theorem Index.collect (g : Index B l k s T) (p : i ∈ s) (q : j ∈ s) (c : K) (b : ℕ) :
    Listed B l k s T (diff B s i j c) b (T.collect B i j c b) := by
  have z := g.ready.collect (g.subset p) (g.subset q) (g.size.le.trans g.bound) c b
  refine ⟨⟨z.ready,z.cover.trans g.cover,z.live.trans g.live,g.bound⟩,?_,?_⟩
  · rw [← g.live];exact z.sample
  unfold reserve expense
  rw [← add_assoc]
  exact z.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ z.sample.short) _)

def contacts (B : Matrix V V K) (i : V) (b : ℕ) (T : Seg V) := T.collect B i i 0 b

theorem Index.contacts (g : Index B l k s T) (p : i ∈ s) (b : ℕ) :
    Listed B l k s T (neighbors B s i) b (DNS.contacts B i b T) := by
  simpa [contacts,diff,neighbors] using g.collect p p 0 b

end FastLDMI.Arms.DNS
