import GMP.Near.Respond.Cover

/-!
# Excluding disabled entries and unmatched channel types
-/

namespace GMP.Near.Respond

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Partition GMP.Reduction.ArrayCode

def EarlyPair {k : ℕ} (f : Bool) (z : Both k) (v : Data k) (i j : ℕ) (u : Typed.Vertex) :=
  (atStop f z i).2.2.1 = true ∧ (station f k (v,j)).2.2.1 = true ∧
    Visit.cell z.x (atStop f z i).1 = Visit.cell z.x (station f k (v,j)).1 ∧ u.2.1 = 33

def Pair {k : ℕ} (f : Bool) (z : Both k) (v : Data k) (i j : ℕ) (u w : Typed.Vertex)
    (b : Bool) :=
  (atStop f z i).2.1 = true ∧ (station f k (v,j)).2.1 = true ∧
    ∃ a < 32, ∃ c d, Offer f true z.y (z.2.entry i) w c ∧
      Offer (!f) false z.y (localEntry v j a) u d ∧ b = combine v f (station f k (v,j)) a d

variable {k R K i a j r : ℕ} {z : Both k} {g : Graph} {v : Data k}
    {f b : Bool} {u w : Typed.Vertex} {out : Reply} {x : Frame}

theorem split_path (walk : Typed.path x f u w) :
    u = w ∨ Typed.Ordinary x u ∧ Typed.Ordinary x w := by
  induction walk with
  | refl => exact .inl rfl
  | tail _ edge ih =>
    right
    rcases ih with rfl|prev
    · exact ⟨edge.src,edge.dst⟩
    exact ⟨prev.1,edge.dst⟩

theorem absent (h : Route.Ready x R K) (p : Code) (i : ℕ) (b : Bool)
    (zero : p.1 = 0) (walk : Typed.path x f (p,i,b) w) : w = (p,i,b) := by
  rcases split_path walk with eq|⟨ord,_⟩
  · exact eq.symm
  exact (Nat.ne_of_gt (ord.1.positive h) zero).elim

theorem Match.noSkip (h : Match f z g v out) (hi : i < secondSize k z.1)
    (l : Land f z i w) (walk : Typed.path z.y f Partition.skip w) : False := by
  have eq : w = Partition.skip := absent h.graph.data.built.sound.toReady _ _ _ rfl walk
  subst w
  rcases l with bad|⟨_,bad⟩|⟨_,c,o⟩
  · contradiction
  · exact (by decide : ¬1 = 33) (congrArg (fun x : Typed.Vertex => x.2.1) bad)
  have good := (o.descriptor (h.graph.data.loaded hi) h.graph.data.built.sound).1
  exact (Nat.ne_of_gt (good.positive h.graph.data.built.sound.toReady) rfl).elim

theorem Match.pair (h : Match f z g v out) (hi : i < secondSize k z.1) (hj : j < count k v)
    (s : Says f v j u b) (l : Land f z i w) (walk : Typed.path z.y f u w) :
    EarlyPair f z v i j u ∨ Pair f z v i j u w b := by
  rcases s with rfl|⟨earlyOn,id⟩|⟨on,a,ha,d,o,bit⟩
  · exact (h.noSkip hi l walk).elim
  · have tag : u.2.1 = 33 := by rw [id]; rfl
    have eq : w = u := ((iso walk).resolve_right
      (fun small => (by omega : ¬u.2.1 < 32) small.1)).symm
    subst w
    rcases l with rfl|⟨row,other⟩|⟨_,c,o⟩
    · contradiction
    · have same := congrArg Prod.fst (other.symm.trans id)
      change Visit.cell z.x (atStop f z i).1 = Visit.cell v.1.z.x (station f k (v,j)).1 at same
      rw [h.x] at same
      exact .inl ⟨row,earlyOn,same,tag⟩
    have := offer_range o (h.graph.data.loaded hi) h.graph.data.built.sound
    omega
  rw [h.y] at o
  have loaded := h.right hj ha on
  have range := offer_range o loaded h.graph.data.built.sound
  have live := (o.descriptor loaded h.graph.data.built.sound).1.positive
    h.graph.data.built.sound.toReady
  rcases l with rfl|⟨_,rfl⟩|⟨row,c,p⟩
  · have eq : u = unused := absent h.graph.data.built.sound.toReady _ _ _ rfl walk.swap
    rw [eq] at live
    exact (Nat.lt_irrefl 0 live).elim
  · rcases iso walk with eq|⟨_,small⟩
    · rw [eq] at range
      exact (by decide : ¬33 ≤ 32) range |>.elim
    exact (by decide : ¬33 < 32) small |>.elim
  exact .inr ⟨row,on,a,ha,c,d,p,o,bit⟩

end GMP.Near.Respond
