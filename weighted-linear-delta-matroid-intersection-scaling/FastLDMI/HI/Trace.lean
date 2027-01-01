import FastLDMI.HI.RoadMove
import FastLDMI.HI.Success
import FastLDMI.HI.Fold

/-!
# Local certificate for a block route

Only the real bit mask of an endpoint is stored. For a route the xor
of the two endpoint masks is its real support. The support itself and
a choice of auxiliary pairs exist solely in the correctness proof.
-/
namespace FastLDMI.HI
open LDMI Finset
open scoped symmDiff

structure Frame (T I R K : Type) where
  matrix : Mat (V T I R) K
  rank : V T I R → ℕ
  level : V T I R → ℕ
  mask : V T I R → Finset I

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R] [Field K]
    {F G : Frame T I R K} {d f : ℕ}
    {a b c e g x y u v : V T I R} {P Q H : Finset (V T I R)}
    {w s : Finset I} {k j : Finset R}

def Frame.early (F : Frame T I R K) (d : ℕ) (a _ : V T I R) : Prop :=
  2 * F.level a < d

structure Trace (F : Frame T I R K) (d : ℕ) (k : Finset R)
    (a e u : V T I R) (P : Finset (V T I R)) : Prop where
  road : Road F.matrix F.rank (F.early d) a e u P
  closed : Closed F.matrix k P
  data : ∃ (s : Finset I) (j : Finset R), P = slots ∅ s j ∧
    F.mask u = F.mask a ∆ s ∧ F.level u = F.level a + s.card

namespace Trace

variable (p : Trace F d k a e u P)
include p

theorem sub {S : Finset (V T I R)} (h : P ⊆ S) : e ∈ S ∧ u ∈ S :=
  ⟨h p.road.gate.entrance,h (mem_of_mem_erase p.road.exit)⟩

theorem append (q : Trace F d k u g v Q) (dis : Disjoint P Q) :
    Trace F d k a e v (P ∪ Q) := by
  refine ⟨p.road.append q.road dis,p.closed.union q.closed,?_⟩
  obtain ⟨s,i,ps,ms,ls⟩ := p.data
  obtain ⟨l,j,ql,ml,ll⟩ := q.data
  rw [ps,ql] at dis ⊢
  have sep := (slots_disjoint.mp dis).2.1
  rw [slots_union,union_empty]
  refine ⟨s ∪ l,i ∪ j,rfl,?_,?_⟩
  · rw [ml,ms,symmDiff_assoc,Finset.symmDiff_eq_union sep]
  · rw [card_union_of_disjoint sep,ll,ls,Nat.add_assoc]

theorem update (w : Road G.matrix G.rank (G.early f) b e u P)
    (cl : Closed G.matrix j P)
    (p₁ : G.mask b = F.mask a) (p₂ : G.level b = F.level a)
    (s₁ : G.mask u = F.mask u) (s₂ : G.level u = F.level u) :
    Trace G f j b e u P := by
  obtain ⟨s,i,ps,ms,ls⟩ := p.data
  exact ⟨w,cl,s,i,ps,by rw [s₁,ms,p₁],by rw [s₂,ls,p₂]⟩

theorem extend {i : R} (inside : tip i ∈ P ∨ ∀ z ∈ P, F.matrix (tip i) z = 0) :
    Trace F d (insert i k) a e u P := by
  refine ⟨p.road,?_,p.data⟩
  intro r hr miss
  rcases mem_insert.mp hr with rfl|mem
  · exact inside.resolve_left miss
  exact p.closed _ mem miss

theorem root_walk {t : T} {l : Finset I} (par : a = root t)
    (live : P ⊆ slots {t} l k)
    (zero : F.level a = 0) (mask : F.mask a = ∅)
    (quiet : Closed F.matrix k {a}) :
    ∃ j, Walk F.matrix k F.rank F.level t u (F.mask u) j ∧
      slots {t} (F.mask u) j = insert a P := by
  obtain ⟨s,j,ps,ms,ls⟩ := p.data
  rw [mask,show (∅ : Finset I) = ⊥ from rfl,bot_symmDiff] at ms
  rw [zero,zero_add] at ls
  have sub : j ⊆ k := by
    intro i hi
    exact mem_tip.mp (live (ps.symm ▸ mem_tip.mpr hi))
  have no : a ∉ P := by simp [par,ps]
  have eq : slots {t} (F.mask u) j = insert a P := by
    rw [par,ps,ms]
    ext i
    rcases i with _|((_|_)|(_|_)) <;> simp [root,slots]
  refine ⟨j,⟨sub,?_,?_,by rw [ms,ls]⟩,eq⟩
  · rw [eq]
    exact p.road.rooted no
  rw [eq,← singleton_union]
  exact quiet.union p.closed

theorem expose (o : Trace F d k b g v Q) (given : Alt F.matrix)
    (inj : Function.Injective F.rank)
    (contact : FirstEdge F.matrix F.rank P Q u v)
    (dis : Disjoint P Q) (toBase : F.rank b < F.rank a)
    (after : F.rank v < F.rank e) (young : F.rank a < F.rank e)
    (time : Timely F.matrix F.rank a e (P ∪ Q))
    (mark : F.mask e = F.mask u ∆ F.mask v ∆ F.mask a)
    (sum : F.level e + F.level a = F.level u + F.level v) :
    Trace F d k b g e (Q ∪ P) := by
  have turn : Turn F.matrix F.rank (F.early d) a e u v P Q :=
    ⟨given,inj,p.road,young,after,time.mono subset_union_left,
      time.mono subset_union_right,contact,dis⟩
  refine ⟨turn.fold o.road toBase,o.closed.union p.closed,?_⟩
  obtain ⟨s,i,ps,ms,ls⟩ := p.data
  obtain ⟨l,j,ql,ml,ll⟩ := o.data
  rw [ps,ql] at dis ⊢
  have sep := (slots_disjoint.mp dis).2.1
  rw [slots_union,union_empty]
  refine ⟨l ∪ s,j ∪ i,rfl,?_,?_⟩
  · rw [mark,symmDiff_right_comm,ms,symmDiff_comm (F.mask a),
       symmDiff_symmDiff_cancel_right,symmDiff_comm s,ml,symmDiff_assoc,
       Finset.symmDiff_eq_union sep.symm]
  rw [card_union_of_disjoint sep.symm]
  omega

end Trace
end FastLDMI.HI
