import GMP.Near.Partition.Publish

/-!
# Semantics of a registered slot
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Archive GMP.Reduction.ArrayCode

def atStop {k : ℕ} (f : Bool) (z : Both k) (i : ℕ) := stop f k (z.1,i)

def direct {k : ℕ} (f : Bool) (z : Both k) (i : ℕ) :=
  Typed.early (Visit.cell z.x (atStop f z i).1)

def Land {k : ℕ} (f : Bool) (z : Both k) (i : ℕ) (u : Typed.Vertex) :=
  u = unused ∨
  ((atStop f z i).2.2.1 = true ∧ u = direct f z i) ∨
  ((atStop f z i).2.1 = true ∧ ∃ c, Offer f true z.y (z.2.entry i) u c)

variable {k R K r i j : ℕ} {z : Both k} {f : Bool} {g : Graph} {u : Typed.Vertex}
    {x : Frame} {a : Codec.Entry k} {p : Host} {d c : Bool}

theorem destination_land (z : Both k) (f : Bool) (i j : ℕ) :
    Land f z i (destination f k (z,i,j)) := by
  simp only [destination]
  split
  · split
    · exact .inr (.inl ⟨by assumption,rfl⟩)
    exact .inl rfl
  split
  · split
    · exact .inr (.inr ⟨by assumption,_,emit_sound z.y (z.2.entry i) f true j (by assumption)⟩)
    exact .inl rfl
  exact .inl rfl

theorem early_touched (h : Early f x a p) (r : Loaded x R f a) :
    Touched x a.1.2.1 (arity k) (Visit.cell x p) := by
  cases f
  · exact h.2.2
  exact ⟨0,arity_pos _,by rw [r.trace.point]; exact h.1.2⟩

theorem offer_range (o : Offer f d x a u c) (h : Loaded x R f a) (s : Typed.Sound x R K) :
    u.2.1 ≤ 32 := by
  rcases (o.descriptor h s).2.2 with small|⟨eq,_⟩
  · exact small.le
  exact (congrArg (fun v : Typed.Vertex => v.2.1) eq).le

theorem offer_fit (o : Offer f d x a u c) (h : Loaded x R f a) (s : Typed.Sound x R K) :
    Typed.Fits x u := Typed.good_fits s.toReady (o.descriptor h s).1
      ((offer_range o h s).trans_lt (by decide))

theorem StoredBoth.empty_fit (h : StoredBoth f z) :
    Typed.Fits z.y unused ∧ Typed.Fits z.y skip := by
  have pos : 0 < z.y.a.size := (Nat.zero_le _).trans_lt h.built.occupied
  exact ⟨⟨pos,by decide,by decide,Nat.zero_le _,by decide⟩,
    ⟨pos,by decide,by decide,Nat.zero_le _,by decide⟩⟩

theorem StoredBoth.early_fit {q : Code} (h : StoredBoth f z) (good : Good z.x q) :
    Typed.Fits z.y (Typed.early q) := by
  have fit := Typed.good_fits (b := false) h.first.built.sound.toReady good
    (by decide : 33 < 34)
  exact ⟨fit.1.trans h.wider,fit.2⟩

theorem Land.fit (l : Land f z i u) (h : StoredBoth f z) (hi : i < secondSize k z.1) :
    Typed.Fits z.y u := by
  rcases l with rfl|⟨d,rfl⟩|⟨_,c,o⟩
  · exact h.empty_fit.1
  · exact h.early_fit ((h.first.scan hi).direct.mp d).1.1.2.2.2.1
  exact offer_fit o (h.loaded hi) h.built.sound

theorem Published.locate (h : Published f z g) (r : ℕ) (hr : r < g.2.2.size) :
    let i := r/copies f k
    ∃ v, i < secondSize k z.1 ∧ Land f z i v ∧ registration g r = (Typed.root z.y v,i/z.1.L) := by
  have hi := Archive.idiv (hr.trans_eq h.size) (copies_pos f k)
  have hj := Archive.imod r (copies_pos f k)
  have read := h.read hi hj
  rw [Archive.iadd] at read
  exact ⟨_,hi,destination_land ..,read⟩

theorem Published.proper (h : Published f z g) (a : StoredBoth f z) (r : ℕ)
    (hr : r < g.2.2.size) : (registration g r).2 < z.1.1.M ∧
      ∃ v, Typed.Fits z.y v ∧ (registration g r).1 = Typed.root z.y v := by
  obtain ⟨v,hi,l,eq⟩ := h.locate r hr
  rw [eq]
  exact ⟨Archive.idiv hi (stations_pos ..),v,l.fit a hi,rfl⟩

end GMP.Near.Partition
