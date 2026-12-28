import GMP.Near.Respond.Messages

/-!
# Matching rows and queries at a first-coordinate host
-/

namespace GMP.Near.Respond

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Partition GMP.Reduction.ArrayCode

structure Match {k : ℕ} (f : Bool) (z : Both k) (g : Graph) (v : Data k) (a : Reply) : Prop where
  graph : PhysicalGraph f z g
  context : v.1.z = Partition.context z
  solved : Solved f v z.1.1.R z.1.1.config.K
  sent : Sent f v a

variable {k i a j r : ℕ} {z : Both k} {g : Graph} {v : Data k}
    {f b : Bool} {u : Typed.Vertex} {out : Reply} {p : Host}

theorem Match.x (h : Match f z g v out) : v.1.z.x = z.x := by rw [h.context]; rfl
theorem Match.y (h : Match f z g v out) : v.1.z.y = z.y := by rw [h.context]; rfl
theorem Match.m (h : Match f z g v out) : v.1.z.M = z.1.columns := by rw [h.context]; rfl

theorem Match.left (h : Match f z g v out) : Loaded z.x z.1.1.R (!f) (one v) := by
  rw [← h.x]
  exact h.solved.known

theorem Match.right (h : Match f z g v out) (hj : j < count k v) (ha : a < 32)
    (on : (station f k (v,j)).2.1 = true) :
    Loaded z.y z.1.columns (!f) (localEntry v j a) := by
  rw [← h.y,← h.m]
  exact h.solved.local hj ha on

theorem Match.see (h : Match f z g v out) (hj : j < count k v) :
    Described z.x (one v) (!f) (station f k (v,j)) := by
  rw [← h.x]
  exact h.solved.described hj

theorem Match.atRow (h : Match f z g v out) (hi : i < secondSize k z.1) :
    Described z.x (z.1.2.entry (i/z.1.L)) f (atStop f z i) :=
  h.graph.data.first.scan hi

theorem Match.rowStation (h : Match f z g v out) (hr : r < z.1.1.M)
    (scan : Scanned z.x (z.1.2.entry r).1 (arity k) p) :
    ∃ i < secondSize k z.1, i/z.1.L = r ∧ (atStop f z i).1 = p := by
  have first := h.graph.data.first
  obtain ⟨j,hj,eq⟩ := (first.loaded hr).find first.built.sound first.built.fit scan
  have lt : j < z.1.L := hj
  refine ⟨_,pack_lt hr lt,pair_div _ lt,?_⟩
  rw [atStop,stop_at _ _ _ lt]
  exact eq

theorem Match.queryStation (h : Match f z g v out)
    (scan : Scanned z.x (one v).1 (arity k) p) :
    ∃ j < count k v, (station f k (v,j)).1 = p := by
  rw [← h.x] at scan
  exact h.solved.known.find h.solved.base.sound h.solved.base.fit scan

theorem Match.earlyFit (h : Match f z g v out) (hj : j < count k v)
    (enabled : (station f k (v,j)).2.2.1 = true) :
    Typed.Fits z.y (early v (station f k (v,j))) := by
  rw [early,h.x]
  exact h.graph.data.early_fit ((h.see hj).direct.mp enabled).1.1.2.2.2.1

theorem Match.fit (h : Match f z g v out) (hj : j < count k v) (s : Says f v j u b) :
    Typed.Fits z.y u := by
  rcases s with rfl|⟨on,rfl⟩|⟨on,a,ha,c,o,_⟩
  · exact h.graph.data.empty_fit.2
  · exact h.earlyFit hj on
  rw [h.y] at o
  exact offer_fit o (h.right hj ha on) h.graph.data.built.sound

theorem Match.valid (h : Match f z g v out) (s : issued out r b) : Cluster.Valid (Near.count g) r := by
  obtain ⟨j,hj,u,rfl,p⟩ := h.sent.decode s
  rw [h.y]
  exact h.graph.valid (h.fit hj p)

end GMP.Near.Respond
