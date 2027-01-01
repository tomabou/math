import FastLDMI.Material.Pending.Build

/-!
# From a changed packet to a materializer stream

The bound depends on the local number of axes p and the number k
of recorded rows. The two turns need four source rows even when the
old and new hub coincide.
-/

namespace FastLDMI.Material.Pending

open Matrix Finset Sum LDMI Polar Polar.Frontier MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {m n k r p H : ℕ}
  {A : Sq K (m+n)} {G : Grid (Fin m) (Fin n) K}
  {i j b : Fin m} {u w : Fin n} {L B : Sq K m} {D J : Flags m}
  {f : Fin p → Fin m} {g : Fin k → Fin m}
  {F : Packet (Fin m) K} {a : Fin m → ℤ}

def Measured (xs : Program K (m+n)) (p k : ℕ) : Prop :=
  Legal xs 0 ∧ width xs = k + 4 ∧ breadth xs = k + 4 ∧ xs.length = p^2 + 5

omit [Field K] in
theorem block_length (v : Fin p → Fin p → Ink K m) :
    (block p v).length = p^2 := by
  have l (xs : List (Fin p)) :
      (xs.flatMap fun i => (List.finRange p).map (v i)).length = xs.length*p := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,
        ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [block,l,List.length_finRange,pow_two]

theorem add_shape (xs : List (Ink K m)) :
    Legal (xs.map Instruction.add) 0 ∧
    width (xs.map Instruction.add) = 0 ∧ breadth (xs.map Instruction.add) = 0 := by
  constructor
  · constructor
    · intro i t
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp t
      exact True.intro
    · intro j
      induction xs with
      | nil => exact Nat.le_refl 0
      | cons w xs ih =>
        change flagged false + frequency (xs.map Instruction.add) j ≤ 0
        simpa only [show flagged false = 0 from rfl,zero_add] using ih
  · induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons w xs ih =>
      change 0+width (xs.map Instruction.add) = 0 ∧ 0+breadth (xs.map Instruction.add) = 0
      simp only [zero_add,ih.1,ih.2,and_self]

theorem opening_shape (F : Packet (Fin m) K) (f : Fin p → Fin m)
    (s : Chosen D g) (w u : Fin n) :
    Measured (opening F f g w u) p k := by
  have e : 2 ≤ m+n := by have j := F.hub.isLt; have y := w.isLt; omega
  have a : k ≤ m+n := s.le.trans (Nat.le_add_right ..)
  obtain ⟨x,y,z⟩ : Legal (contacts n f F.skew) 0 ∧
      width (contacts n f F.skew) = 0 ∧ breadth (contacts n f F.skew) = 0 := add_shape _
  unfold Measured opening
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro i h
    simp only [List.mem_append,swap,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl)|t|rfl|rfl|rfl
    · exact e
    · trivial
    · exact x.1 i t
    · exact a
    · exact e
    · trivial
  · intro i
    have t := Nat.eq_zero_of_le_zero (x.2 i)
    simp only [frequency_append,t]
    simp [swap,linear,frequency,Instruction.range,flagged]
  · simp only [width_append,y]
    simp [width,swap,linear,Instruction.width]
    omega
  · simp only [breadth_append,z]
    simp [breadth,swap,linear,Instruction.broad]
    omega
  · simp [swap,contacts,block_length]

structure Indexed (F : Packet (Fin m) K) (J D : Flags m)
    (f : Fin p → Fin m) (g : Fin k → Fin m) : Prop where
  first : Chosen J f
  second : Chosen D g
  localSkew : Local J F.skew
  sparse : Sparse (mask D) F.linear

theorem Indexed.code (q : Indexed F J D f g) (v : F.Valid a) (w u : Fin n)
    (A : Sq K (m+n)) :
    let s := openingRun F f g w u []
    Measured s.value p k ∧
    decode (applyList A s.value) = F.opened (decode A) w u ∧
    s.cost ≤ 512*((m+n+1)*(k+1)+p^2) := by
  obtain ⟨e,t⟩ := opening_run F f g w u []
  simp only [e,List.append_nil]
  exact ⟨opening_shape F f q.second w u,
    opening_exact v q.first q.localSkew q.second q.sparse w u A,t⟩

theorem Indexed.pull (q : Indexed F J D f g) (v : F.Valid a)
    {Y : Change (Fin m) K} {E : Finset (Fin n)} (c : Pull (decode A) E Y)
    (d : w ∉ E) (e : u ∉ insert w E) :
    let X := decode (applyList A (openingRun F f g w u []).value)
    Pull X (insert u (insert w E)) (Y * F.change) ∧
    Pull X {u} (turn K {F.hub} * (slide (-core (decode A)) * F.change)) := by
  simp only [(q.code v w u A).2.1]
  exact ⟨v.opened c d e,v.test_opened c.alt w u⟩

end
end FastLDMI.Material.Pending
