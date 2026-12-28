import GMP.Near.Partition.Small

/-!
# The physical graph and its direct-list bound
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Archive GMP.Reduction.ArrayCode

structure PhysicalGraph {k : ℕ} (f : Bool) (z : Both k) (g : Graph) : Prop where
  data : StoredBoth f z
  model : Typed.Model f z.y g
  slots : Published f z g

def smallFactor (f : Bool) (k : ℕ) := 2*(arity k*5)*copies f k

variable {k i j r : ℕ} {z : Both k} {f : Bool} {g : Graph} {u v : Typed.Vertex}

theorem PhysicalGraph.at_address (a : PhysicalGraph f z g) (fit : Typed.Fits z.y u)
    (hr : r < g.2.2.size) (eq : (registration g r).1 = Typed.root z.y u) :
    let i := r/copies f k
    i < secondSize k z.1 ∧ Land f z i u ∧ (registration g r).2 = i/z.1.L := by
  obtain ⟨v,hi,l,read⟩ := a.slots.locate r hr
  have id := Typed.root_inj (l.fit a.data hi) fit ((congrArg Prod.fst read).symm.trans eq)
  subst v
  exact ⟨hi,l,congrArg Prod.snd read⟩

theorem PhysicalGraph.bound (a : PhysicalGraph f z g) (fit : Typed.Fits z.y u)
    (big : 32 ≤ u.2.1) :
    Near.length g (Typed.root z.y u) ≤ smallFactor f k*z.1.1.config.G := by
  let S := (Finset.range g.2.2.size).filter fun r => (registration g r).1 = Typed.root z.y u
  have top := quotient S (copies_pos f k)
  have low := by_station a.data big (S.image (·/copies f k)) (by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨lt,eq⟩ := Finset.mem_filter.mp hr
    have l := a.at_address fit (Finset.mem_range.mp lt) eq
    exact ⟨l.1,l.2.1⟩)
  refine top.trans ((Nat.mul_le_mul_right _ low).trans_eq ?_)
  rw [← two_mul,smallFactor]
  ac_rfl

theorem PhysicalGraph.registrations (a : PhysicalGraph f z g) :
    Typed.Registrations z.y g z.1.1.M (smallFactor f k*z.1.1.config.G) :=
  ⟨a.slots.proper a.data,fun _ => a.bound⟩

theorem PhysicalGraph.layout (a : PhysicalGraph f z g) :
    Near.Layout g z.1.1.M (Typed.height z.y.H) (smallFactor f k*z.1.1.config.G) :=
  a.model.layout a.data.built.sound.toReady a.registrations

theorem PhysicalGraph.valid (a : PhysicalGraph f z g) (fit : Typed.Fits z.y u) :
    Valid (Near.count g) (Typed.root z.y u) := by rw [a.model.count_eq]; exact fit.root

theorem PhysicalGraph.small (a : PhysicalGraph f z g) (fit : Typed.Fits z.y u) :
    Near.small g (Typed.root z.y u) = decide (32 ≤ u.2.1) :=
  a.model.flag_eq fit (by decide : 0 < 128)

theorem PhysicalGraph.read (a : PhysicalGraph f z g) (fit : Typed.Fits z.y u)
    (has : Near.contains g (Typed.root z.y u) r) :
    ∃ i < secondSize k z.1, r = i/z.1.L ∧
      ∃ v, Typed.path z.y f u v ∧ Land f z i v := by
  obtain ⟨v,walk,j,hj,read⟩ :=
    (a.model.contains_iff a.data.built.sound.toReady a.registrations fit).mp has
  have endFit : Typed.Fits z.y v := by
    cases walk with
    | refl => exact fit
    | tail _ edge => exact edge.dst.fit a.data.built.sound.toReady
  obtain ⟨hi,l,eq⟩ := a.at_address endFit hj (congrArg Prod.fst read)
  exact ⟨_,hi,(congrArg Prod.snd read).symm.trans eq,v,walk,l⟩

theorem PhysicalGraph.via (a : PhysicalGraph f z g) (fit : Typed.Fits z.y u)
    (walk : Typed.path z.y f u v) (m : member g (Typed.root z.y v) r) :
    Near.contains g (Typed.root z.y u) r :=
  (a.model.contains_iff a.data.built.sound.toReady a.registrations fit).mpr ⟨v,walk,m⟩

theorem Published.early (h : Published f z g) (hi : i < secondSize k z.1)
    (on : (atStop f z i).2.2.1 = true) :
    member g (Typed.root z.y (direct f z i)) (i/z.1.L) := by
  have m := h.at_slot hi (show Codec.capacity f k < copies f k from Nat.lt_succ_self _)
  unfold atStop at on
  simp only [destination,ite_true,on] at m
  exact m

theorem Published.offer (h : Published f z g) (hi : i < secondSize k z.1)
    (on : (atStop f z i).2.1 = true) (o : Codec.Published f true z.y (z.2.entry i) u) :
    member g (Typed.root z.y u) (i/z.1.L) := by
  obtain ⟨j,hj,yes,eq⟩ := o
  have m := h.at_slot hi (Nat.lt_succ_of_lt hj)
  have flag : (stop f k (z.1,i)).2.1 = true := on
  have enabled : (offered f k (z,i,j)).1 = true := yes
  have value : (offered f k (z,i,j)).2.1 = u := eq
  simp only [destination,ite_eq_right hj.ne,flag,ite_true,enabled,value] at m
  exact m

end GMP.Near.Partition
