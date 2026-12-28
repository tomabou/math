import GMP.Near.Respond.Output

/-!
# Exact interpretation of a reply slot
-/

namespace GMP.Near.Respond

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Partition GMP.Reduction.ArrayCode

def Says {k : ℕ} (f : Bool) (v : Data k) (i : ℕ) (u : Typed.Vertex) (b : Bool) :=
  let s := station f k (v,i)
  u = Partition.skip ∨
    (s.2.2.1 = true ∧ u = early v s) ∨
    (s.2.1 = true ∧ ∃ a < 32, ∃ c,
      Offer (!f) false v.1.z.y (localEntry v i a) u c ∧ b = combine v f s a c)

variable {k i a j r t : ℕ} {v : Data k} {f b : Bool} {u : Typed.Vertex} {out : Reply}

theorem message_says (f : Bool) (v : Data k) (i : ℕ) (ht : t < block f k) :
    let m := message f k (v,i,t)
    Says f v i m.1 m.2 := by
  simp only [message]
  split
  · split
    · exact .inr (.inl ⟨by assumption,rfl⟩)
    exact .inl rfl
  next ne =>
    have lt : t < limit f k := lt_of_le_of_ne (Nat.le_of_lt_succ ht) ne
    have small := Archive.idiv lt (capacity_pos (!f) k)
    split
    · split
      · exact .inr (.inr ⟨by assumption,_,small,_,offer_sound v f i _ _ (by assumption),rfl⟩)
      exact .inl rfl
    exact .inl rfl

theorem Sent.decode (h : Sent f v out) (m : issued out r b) :
    ∃ i < count k v, ∃ u, r = Typed.root v.1.z.y u ∧ Says f v i u b := by
  obtain ⟨n,e⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp m)
  have lt := (Array.getElem?_eq_some_iff.mp e).choose.trans_eq h.size
  have eq := Option.some.inj ((h.cell _ lt).symm.trans e)
  let i := n/block f k
  let t := n%block f k
  have si := Archive.idiv lt (block_pos f k)
  have st := Archive.imod n (block_pos f k)
  refine ⟨i,si,(message f k (v,i,t)).1,(congrArg Prod.fst eq).symm,?_⟩
  have bit : (message f k (v,i,t)).2 = b := congrArg Prod.snd eq
  rw [← bit]
  exact message_says _ _ _ st

theorem Sent.message (h : Sent f v out) (hi : i < count k v) (ht : t < block f k) :
    let m := Respond.message f k (v,i,t)
    issued out (Typed.root v.1.z.y m.1) m.2 := by
  have e := h.cell _ (pack_lt hi ht)
  simp only [send,pair_div _ ht,pair_mod _ ht] at e
  exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? e)

theorem Sent.direct (h : Sent f v out) (hi : i < count k v)
    (enabled : (station f k (v,i)).2.2.1 = true) :
    issued out (Typed.root v.1.z.y (early v (station f k (v,i)))) false := by
  have m := h.message hi (show limit f k < block f k from Nat.lt_succ_self _)
  simp only [Respond.message,ite_true,enabled] at m
  exact m

theorem Sent.offer (h : Sent f v out) (hi : i < count k v) (ha : a < 32)
    (enabled : (station f k (v,i)).2.1 = true)
    (shown : Codec.Published (!f) false v.1.z.y (localEntry v i a) u) :
    ∃ b, issued out (Typed.root v.1.z.y u) b := by
  obtain ⟨j,hj,on,eq⟩ := shown
  have lt : a*capacity (!f) k+j < limit f k := pack_lt ha hj
  have yes : (Respond.offer f k (v,i,a,j)).1 = true := on
  have val : (Respond.offer f k (v,i,a,j)).2.1 = u := eq
  have m := h.message hi (Nat.lt_succ_of_lt lt)
  simp only [Respond.message,ite_eq_right lt.ne,enabled,ite_true,pair_div _ hj,
    pair_mod _ hj,yes,val] at m
  exact ⟨_,m⟩

end GMP.Near.Respond
