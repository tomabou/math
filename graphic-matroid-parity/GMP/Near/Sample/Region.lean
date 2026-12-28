import GMP.Near.Sample.Tape
import GMP.Time.Search.Rim

/-!
# The sample tree and its terminal regions

A retained fork has a sampled leaf on each side. The root is retained
in all cases. A terminal between two retained vertices may consist of
two intervals, bounded separately by the uniform-gap estimate.
-/

namespace GMP.Near.Sample

open GMP.Cluster GMP.Search.Geometry

def hit (s : Store) (t : Tape) (G r i : ℕ) :=
  ∃ e, marked t G r e ∧ owns s i e

def Chosen (s : Store) (t : Tape) (N K G r i : ℕ) :=
  Valid K i ∧ (i = K ∨ (i ≤ N ∧ hit s t G r i) ∨
    (N < i ∧ hit s t G r (node s i).left ∧ hit s t G r (node s i).right))

def Sparse (s : Store) (t : Tape) (G r i j : ℕ) :=
  ∀ e, marked t G r e → owns s i e → owns s j e

variable {s : Store} {t : Tape} {N K H G R r i j e f : ℕ}

theorem Sparse.small (a : Sparse s t G r i j) (h : Ordered R N t) (pos : 0 < G) :
    Few t r (region s (i,j)) (G+G) := by
  let P := fun e => owns s i e ∧ e < (node s j).first
  let Q := fun e => owns s i e ∧ (node s j).past ≤ e
  have left : Few t r P G := h.few pos
    (fun u v lo up => ⟨owns_between u.1 v.1 lo up,up.trans_lt v.2⟩)
    (fun _ m p => p.2.not_ge (a _ m p.1).1)
  have right : Few t r Q G := h.few pos
    (fun u v lo up => ⟨owns_between u.1 v.1 lo up,u.2.trans lo⟩)
    (fun _ m p => (a _ m p.1).2.not_ge p.2)
  have split : region s (i,j) = (fun e => P e ∨ Q e) := by
    funext e
    simp only [region,minus,P,Q,owns,Node.owns]
    exact propext (by omega)
  rw [split]
  exact left.union right

theorem hit.up (v : hit s t G r j) (p : ancestor s i j) : hit s t G r i := by
  obtain ⟨e,m,o⟩ := v
  exact ⟨e,m,p.owns o⟩

theorem Chosen.mark (v : Chosen s t N K G r i) (h : Physical s N K H) (ne : i ≠ K) :
    hit s t G r i := by
  rcases v.2.resolve_left ne with ⟨_,yes⟩|⟨big,yes,_⟩
  · exact yes
  exact yes.up ((h.junction i big v.1.2).left_inside h.toLayout)

theorem chosen_root (h : Physical s N K H) (t : Tape) (G r : ℕ) :
    Chosen s t N K G r K := ⟨h.top_valid,.inl rfl⟩

theorem chosen_leaf (h : Physical s N K H) (he : Valid N e) (m : marked t G r e) :
    Chosen s t N K G r (leafNode s e).1 := by
  have l := (h.rank e he).1
  exact ⟨h.lift l,.inr (.inl ⟨l.2,e,m,(h.owns_leaf he).mpr (.refl ..)⟩)⟩

theorem chosen_pivot (h : Physical s N K H) (he : Valid N e) (hf : Valid N f) (lt : e < f)
    (a : marked t G r e) (b : marked t G r f) :
    Chosen s t N K G r (pivot s e f) := by
  have p := h.spans he hf lt
  exact ⟨(h.pivot he hf).1,.inr (.inr ⟨p.big,⟨e,a,p.left⟩,f,b,p.right⟩)⟩

theorem identify (h : Physical s N K H) (hi : Valid N i) (own : owns s i e) :
    (leafNode s e).1 = i := by
  have vi := h.lift hi
  have he := h.valid vi own
  have leaf := (h.rank e he).1
  have anc := (h.owns_leaf he).mp own
  by_contra ne
  exact (h.branch vi (h.lift leaf) anc (Ne.symm ne)).not_ge hi.2

end GMP.Near.Sample
