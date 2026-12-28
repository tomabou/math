import GMP.Near.Respond.Pairs

/-!
# The reported bit and the row owner

On ordinary paths the first-column contribution and the carried
second-coordinate bit add in the binary field. A small path still
preserves the owner, which is all its direct verifier requires.
-/

namespace GMP.Near.Respond

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Partition GMP.Reduction.ArrayCode

def CorrectAt {k : ℕ} (f : Bool) (z : Both k) (v : Data k) (r : ℕ) (u : Typed.Vertex) (b : Bool) :=
  (row z.1.1.1 r).1 = v.1.q.1 ∧
    (u.2.1 < 32 → alpha f z.1.1.1.2.1 (row z.1.1.1 r) v.1.q = flag (b = true))

variable {k i a j r : ℕ} {z : Both k} {g : Graph} {v : Data k}
    {f b : Bool} {u w : Typed.Vertex} {out : Reply}

theorem alpha_eq (f : Bool) (z : Both k) (p q : Row k) :
    alpha f z.1.1.1.2.1 p q =
      effect z.x f (left p) (left q) + effect z.y f (right p) (right q) := by
  cases f <;> rfl

theorem row_lt (hi : i < secondSize k z.1) : i/z.1.L < z.1.1.M :=
  Archive.idiv hi (stations_pos ..)

theorem Match.direct_sound (h : Match f z g v out) (hi : i < secondSize k z.1)
    (hj : j < count k v) (p : EarlyPair f z v i j u) :
    CorrectAt f z v (i/z.1.L) u b := by
  obtain ⟨a,c,eq,tag⟩ := p
  have same := early_sound ((h.atRow hi).direct.mp a) ((h.see hj).direct.mp c) eq
  exact ⟨(h.graph.data.first.owner (row_lt hi)).symm.trans same,fun _ => by omega⟩

theorem Match.column (h : Match f z g v out) (hi : i < secondSize k z.1)
    (on : (atStop f z i).2.1 = true)
    (eq : (z.2.entry i).1.1 = (localEntry v j a).1.1) :
    source z.x f (z.1.2.entry (i/z.1.L)) (atStop f z i).1 = listId (station f k (v,j)).1 a := by
  rw [h.graph.data.owner hi,owner _ _ _ f] at eq
  change channel (atStop f z i) = _ at eq
  rwa [channel,ite_eq_left on,(h.atRow hi).list_eq] at eq

theorem Match.normal_sound (h : Match f z g v out) (hi : i < secondSize k z.1)
    (hj : j < count k v) (p : Pair f z v i j u w b) (walk : Typed.path z.y f u w) :
    CorrectAt f z v (i/z.1.L) u b := by
  obtain ⟨rowOn,qOn,a,ha,c,d,m,n,rfl⟩ := p
  have row := h.graph.data.first.loaded (row_lt hi)
  obtain ⟨column,bit₂⟩ := second_sound (x := z.y) h.graph.data.built.sound
    (h.graph.data.loaded hi) (h.right hj ha qOn) m n walk
  obtain ⟨same,bit₁⟩ := first_sound (x := z.x) h.graph.data.first.built.sound row h.left
    ((h.atRow hi).normal.mp rowOn) ((h.see hj).normal.mp qOn) ha (h.column hi rowOn column)
  refine ⟨(h.graph.data.first.owner (row_lt hi)).symm.trans same,?_⟩
  intro small
  rw [alpha_eq,combine,bits_eq,h.x,(h.see hj).reply_eq,bit₁,bit₂ small,
    h.graph.data.first.payload (row_lt hi),h.graph.data.payload hi]
  rfl

theorem Match.sound (h : Match f z g v out) (s : issued out r b) (m : Near.contains g r i) :
    i < z.1.1.M ∧ (row z.1.1.1 i).1 = v.1.q.1 ∧
      (Near.small g r = false → alpha f z.1.1.1.2.1 (row z.1.1.1 i) v.1.q = flag (b = true)) := by
  obtain ⟨j,hj,u,rfl,query⟩ := h.sent.decode s
  rw [h.y] at m ⊢
  have fit := h.fit hj query
  obtain ⟨t,ht,rfl,w,walk,land⟩ := h.graph.read fit m
  have ok : CorrectAt f z v (t/z.1.L) u b := by
    rcases h.pair ht hj query land walk with direct|normal
    · exact h.direct_sound ht hj direct
    exact h.normal_sound ht hj normal walk
  refine ⟨row_lt ht,ok.1,?_⟩
  rw [h.graph.small fit]
  exact fun off => ok.2 (lt_of_not_ge (of_decide_eq_false off))

theorem Match.answer (h : Match f z g v out) : Answer f z.1.1.1 g v.1.q out :=
  ⟨fun _ _ s => h.valid s,fun _ hr same => h.covers hr same,fun _ _ s _ m => h.sound s m⟩

end GMP.Near.Respond
