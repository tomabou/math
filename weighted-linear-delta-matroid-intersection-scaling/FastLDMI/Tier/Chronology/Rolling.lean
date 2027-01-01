import FastLDMI.Tier.Chronology.Bridge

/-! # One charged cut for every genuine binary merge -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Chronology
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}

def next (T : Agenda V) (i h : V) :=
  let r := T.last
  record T h (tick (together r.key i h) r.price r.rows (r.index+1))

def rank (T : Agenda V) := count T.last.key

structure Rolling (s : ℕ) (σ : V → V) (y : Traverse.State V K) (X A : Matrix V V K)
    (g k : V → V) (h : V) (q : V → ℤ) (b : Booklet V K) (T : Agenda V) : Prop where
  mid : Partial g k h T.last.key
  ledger : Ledger s σ y X b T ⟨T.last.key,q,A⟩

theorem begin_roll (w : Ledger s σ y X b₀ T H)
    (d : Bridge s σ y X H.A H.m k h H.q) :
    Rolling s σ y X H.A H.m k h H.q b₀ T := by
  constructor
  · rw [w.last.labels];exact d.family.start
  rw [w.last.labels];exact w

theorem Rolling.next (w : Rolling s σ y X A g k h q b₀ T)
    (d : Bridge s σ y X A g k h q) (p : k i = h) :
    Rolling s σ y X A g k h q b₀ (Chronology.next T i h) := by
  have t := w.mid.join d.family p
  have j := d.join w.mid t (joined _ _ _)
  have z : Assigned σ b₀ (Chronology.next T i h).last
      ⟨(Chronology.next T i h).last.key,q,A⟩ :=
    ⟨rfl,w.ledger.last.prices,w.ledger.last.rows,w.ledger.last.owned,w.ledger.last.fixed⟩
  exact ⟨t,w.ledger.append (kept _) z rfl j
    ⟨d.drift.upper,d.drift.lower,d.unit⟩ (binary _ _ _ _ _)⟩

theorem smaller (d : T.last.key i ≠ T.last.key h) : rank (next T i h) + 1 ≤ rank T :=
  decrease d

open Pulse

def labels (v : Axis V) (τ : V → V) (h i : V) :=
  tab v fun j => do
    let a ← Pulse.read τ j
    let b ← Pulse.read τ i
    let d ← equal v a b
    test d (fun _ => Pulse.read τ h) fun _ => ref a

def addCut (T : Agenda V) (h : V) (g : V → V) (q : V → ℤ) (rows : V → V) := do
  let f ← ref T.last
  let j ← ref f.index
  let n ← plus j 1
  let t ← ref (Moment.mk n g q rows)
  let e ← ref (Cut.mk h t)
  let l ← ref T.choices
  let y ← Pulse.cons e l
  ref (Agenda.mk t y)

def join (v : Axis V) (T : Agenda V) (i h : V) := do
  let r ← ref T.last
  let g ← ref r.key
  let q ← ref r.price
  let a ← ref r.rows
  let k ← labels v g h i
  addCut T h k q a

theorem labels_val (v : Axis V) (τ : V → V) (h i : V) :
    (labels v τ h i).val = together τ i h := by
  ext j
  simp only [labels,tab_val,bind_val,Pulse.read,equal,test_val,decide_eq_true_eq,ref_val,together]

theorem join_val (v : Axis V) (T : Agenda V) (i h : V) :
    (join v T i h).val = next T i h := by
  simp only [join,bind_val,ref_val,labels_val]
  rfl

theorem labels_time (v : Axis V) (τ : V → V) (h i : V) :
    (labels v τ h i).time ≤ 4+v.len*24 := by
  apply tab_le (n:=20)
  intro j
  simp only [bind_time,Pulse.read,equal,test_time,ref_time]
  split <;> decide

theorem join_time (v : Axis V) (T : Agenda V) (i h : V) :
    (join v T i h).time ≤ 40+v.len*24 := by
  simp only [join,bind_time,ref_time,ref_val,addCut,plus,Pulse.cons]
  have := labels_time v T.last.key h i
  omega
end
end FastLDMI.Tier.Chronology
