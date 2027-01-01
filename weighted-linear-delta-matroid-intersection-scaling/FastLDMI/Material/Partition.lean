import FastLDMI.Material.Chunk

/-!
# Greedy chunk boundaries

Pack from the right. Every chunk other than the head fills at
least m positions and at most 2m, and no instruction is divided.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {a : ℕ} {h : m ≤ n} {v : Instruction K m} {xs ys : Program K m}

omit [Field K] in
theorem width_append (xs ys : Program K m) :
    width (xs++ys) = width xs + width ys := by simp [width]

omit [Field K] in
theorem breadth_append (xs ys : Program K m) :
    breadth (xs++ys) = breadth xs + breadth ys := by simp [breadth]

omit [Field K] in
theorem frequency_append (xs ys : Program K m) (i : Fin m) :
    frequency (xs++ys) i = frequency xs i + frequency ys i := by simp [frequency]

theorem Legal.parts (h : Legal (xs++ys) H) : Legal xs H ∧ Legal ys H := by
  refine ⟨⟨fun _ e => h.1 _ (List.mem_append.mpr (.inl e)),fun i => ?_⟩,
    ⟨fun _ e => h.1 _ (List.mem_append.mpr (.inr e)),fun i => ?_⟩⟩
  · have t := h.2 i; rw [frequency_append] at t; omega
  · have t := h.2 i; rw [frequency_append] at t; omega

structure Blocks (K : Type) (m : ℕ) where
  head : Program K m
  used : ℕ
  rest : List (Program K m)

def pushBlock (v : Instruction K m) (b : Blocks K m) : Blocks K m :=
  if m ≤ b.used then ⟨[v],v.width,b.head::b.rest⟩
  else ⟨v::b.head,v.width+b.used,b.rest⟩

def pack : Program K m → Result (Blocks K m)
  | [] => ⟨⟨[],0,[]⟩,1+3+3⟩
  | v::xs =>
    let b := pack xs
    ⟨pushBlock v b.value,1+1+1+b.cost+1+1+1+3+3+1+1+3⟩

omit [Field K] in
theorem packing_cost (xs : Program K m) : (pack xs).cost = 7+17*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [pack,ih,List.length_cons]; omega

def Large (b : Program K m) := m ≤ width b ∧ width b ≤ 2*m

structure Packed (xs : Program K m) (b : Blocks K m) : Prop where
  chain : b.head ++ b.rest.flatten = xs
  recorded : b.used = width b.head
  small : b.used ≤ 2*m
  large : ∀ y ∈ b.rest, Large y

omit [Field K] in
theorem Packed.next {b : Blocks K m} (u : Packed xs b) (w : v.width ≤ m) :
    Packed (v::xs) (pushBlock v b) := by
  unfold pushBlock
  split
  · rename_i t
    refine ⟨?_,rfl,by dsimp; omega,?_⟩
    · simp [u.chain]
    · intro y e
      rcases List.mem_cons.mp e with rfl|h
      · rw [Large,← u.recorded]; exact ⟨t,u.small⟩
      · exact u.large _ h
  · rename_i t
    refine ⟨?_,?_,by dsimp; omega,u.large⟩
    · simp [u.chain]
    · simp only [u.recorded,width,List.map_cons,List.sum_cons]

theorem packed (t : Legal xs H) : Packed xs (pack xs).value := by
  induction xs with
  | nil => exact ⟨rfl,rfl,Nat.zero_le _,by simp [pack]⟩
  | cons v xs ih =>
    have e := Legal.parts (xs:=[v]) (ys:=xs) t
    exact (ih e.2).next (v.width_le (t.1 v List.mem_cons_self))

end
end FastLDMI.Material
