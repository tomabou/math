import GMP.Near.Sample.Values

/-!
# Semantics of the virtual vertex names

For a fixed owner there is exactly one live slot for each retained
physical node, even in the presence of repeated equal samples.
-/

namespace GMP.Near.Sample

open GMP.Cluster

def owner (a : Tape) (u : ℕ) := (item a u).1
def idAt (a : Tape) (u : ℕ) := (item a u).2
def Live (a : Tape) (u : ℕ) := idAt a u ≠ 0

structure Registry (s : Store) (R N K H : ℕ) (a : Tape) : Prop where
  tree : Physical s N K H
  null : item a 0 = (0,0)
  valid : ∀ {u}, Live a u → owner a u < R ∧ Valid K (idAt a u)
  unique : ∀ {u v}, Live a u → Live a v →
    owner a u = owner a v → idAt a u = idAt a v → u = v
  root : ∀ r < R, item a (r+1) = (r,K)

structure Ledger (s : Store) (t : Tape) (R N K H G : ℕ) (a : Tape) : Prop where
  tree : Physical s N K H
  order : Ordered R N t
  pos : 0 < G
  slots : Stored s t R G a

variable {s : Store} {t a : Tape} {R N K H G r i j u v : ℕ}

theorem item_absent (a : Tape) (le : a.size ≤ u) : item a u = (0,0) := by
  simp [item,Array.getElem?_eq_none le]

theorem Live.bound (live : Live a u) : u < a.size := by
  by_contra! le
  exact live (congrArg Prod.snd (item_absent a le))

theorem Registry.positive (h : Registry s R N K H a) (live : Live a u) : 0 < u := by
  by_contra! le
  rw [Nat.eq_zero_of_le_zero le] at live
  exact live (congrArg Prod.snd h.null)

theorem Registry.root_live (h : Registry s R N K H a) (hr : r < R) : Live a (r+1) := by
  unfold Live idAt
  rw [h.root _ hr]
  exact Nat.ne_of_gt h.tree.top_valid.1

theorem Stored.null (h : Stored s t R G a) : item a 0 = (0,0) := by
  rw [h.get _ (by rw [h.size]; omega),code,ite_eq_left rfl]

theorem Stored.root (h : Stored s t R G a) (hr : r < R) :
    item a (r+1) = (r,(Cluster.root s).1) := by
  rw [h.get _ (by rw [h.size,slots]; omega),code,ite_eq_right (by omega),ite_eq_left (show r+1 ≤ R from hr)]
  rfl

theorem Stored.leaf (h : Stored s t R G a) (hj : j < count t.size G) :
    item a (leaves R j) = leafCode s t G j := by
  unfold leaves
  rw [h.get _ (by rw [h.size,slots]; omega),code,ite_eq_right (by omega),ite_eq_right (by omega)]
  dsimp only
  rw [show R+2*j+1-R-1 = 2*j by omega,ite_eq_left (by omega),show 2*j/2 = j by omega]

theorem Stored.fork (h : Stored s t R G a) (hj : j < count t.size G) :
    item a (forks R j) = gapCode s t G j := by
  unfold forks
  rw [h.get _ (by rw [h.size,slots]; omega),code,ite_eq_right (by omega),ite_eq_right (by omega)]
  dsimp only
  rw [show R+2*j+2-R-1 = 2*j+1 by omega,ite_eq_right (by omega),show (2*j+1)/2 = j by omega]

def Origin (s : Store) (t : Tape) (R N K G u r i : ℕ) :=
  if i = K then u = r+1 else if i ≤ N then
    ∃ j, u = leaves R j ∧ First t G j ∧ sample t G j = (r,(node s i).first)
  else ∃ j, u = forks R j ∧ Gap s t G r i j

def Recorded (s : Store) (t : Tape) (R N K G u r i : ℕ) :=
  r < R ∧ Chosen s t N K G r i ∧ Origin s t R N K G u r i

theorem Ledger.leaf (h : Ledger s t R N K H G a) (hj : j < count t.size G)
    (live : Live a (leaves R j)) :
    Recorded s t R N K G (leaves R j) (owner a (leaves R j)) (idAt a (leaves R j)) := by
  have valid := h.order.sample_valid h.pos hj
  have rank := h.tree.rank _ valid.2
  unfold Live idAt at live
  unfold owner idAt
  rw [h.slots.leaf hj,leafCode,h.tree.top] at live ⊢
  split at live
  next cond =>
    rw [ite_eq_left cond]
    have m : marked t G (sample t G j).1 (sample t G j).2 := ⟨j,hj,rfl⟩
    refine ⟨valid.1,chosen_leaf h.tree valid.2 m,?_⟩
    rw [Origin,ite_eq_right cond.2,ite_eq_left rank.1.2]
    exact ⟨j,rfl,⟨hj,cond.1⟩,Prod.ext rfl rank.2.symm⟩
  exact (live rfl).elim

theorem Ledger.fork (h : Ledger s t R N K H G a) (hj : j < count t.size G)
    (live : Live a (forks R j)) :
    Recorded s t R N K G (forks R j) (owner a (forks R j)) (idAt a (forks R j)) := by
  have valid := h.order.sample_valid h.pos hj
  unfold Live idAt at live
  unfold owner idAt
  rw [h.slots.fork hj,gapCode,h.tree.top] at live ⊢
  split at live
  next cond =>
    rw [ite_eq_left cond]
    have succ : j+1 < count t.size G := by
      rw [count_iff h.pos]
      by_contra! le
      have lt := cond.2.1
      simp only [sample,item_absent t le] at lt
      exact Nat.not_lt_zero _ lt
    have next := h.order.sample_valid h.pos succ
    have m : marked t G (sample t G j).1 (sample t G j).2 := ⟨j,hj,rfl⟩
    have n : marked t G (sample t G j).1 (sample t G (j+1)).2 :=
      ⟨j+1,succ,Prod.ext cond.1.symm rfl⟩
    have span := h.tree.spans valid.2 next.2 cond.2.1
    refine ⟨valid.1,chosen_pivot h.tree valid.2 next.2 cond.2.1 m n,?_⟩
    rw [Origin,ite_eq_right cond.2.2,ite_eq_right span.big.not_ge]
    exact ⟨j,rfl,succ,rfl,cond.1.symm,span.left,span.right⟩
  exact (live rfl).elim

end GMP.Near.Sample
