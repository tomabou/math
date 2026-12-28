import GMP.Near.Tiny.Reply

/-!
# Reading updated local states

Both transitions retain all four positions, also on removed
occurrences. The live flag is exactly positivity of the local color.
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro

theorem component_lt (d : Shape) (s i t : ℕ) : component d s i t < radix d :=
  Nat.mod_lt _ (pos _)

theorem next_lt {c y p : ℕ} (hc : c < p) (hy : y < p) : nextColor c y < p := by
  unfold nextColor
  split <;> assumption

def modify (b : Bool) (x : Edit) (i : ℕ) :=
  let v := color x.1.1 x.1.2.1 i
  if b then renew (excluded x.1.2) x.2.2 v else erase x.2.1 i v

variable {d : Shape} {q : Packet} {b : Bool} {x : Edit} {i t : ℕ}

theorem digit_lt (b : Bool) (c : excluded x.1.2 < radix x.1.1)
    (y : x.2.2 < radix x.1.1) (j : ℕ) : digit b x j < radix x.1.1 := by
  have v : field (radix x.1.1) x.1.2.1 j < radix x.1.1 := Nat.mod_lt _ (pos _)
  dsimp only [digit]
  split
  · split
    · unfold renew
      split
      · exact next_lt c y
      exact v
    · unfold erase
      split
      · exact pos _
      exact v
  exact v

structure Rewritten (b : Bool) (x : Edit) (s : ℕ) : Prop where
  width : s < rows x.1.1
  position : ∀ i < x.1.1.1, ∀ t < 4, component x.1.1 s i t = component x.1.1 x.1.2.1 i t
  shade : ∀ i < x.1.1.1, color x.1.1 s i = modify b x i

theorem rewrite_spec (b : Bool) (c : excluded x.1.2 < radix x.1.1)
    (y : x.2.2 < radix x.1.1) :
    Rewritten b x (rewriteState b x) := by
  have fit : ∀ j < x.1.1.1*5, digit b x j < radix x.1.1 := fun j _ => digit_lt b c y j
  refine ⟨encode_lt (pos _) fit,?_,?_⟩
  · intro i hi t ht
    rw [component,rewriteState,field_encode (pos _) fit (by omega)]
    simp only [digit,show (i*5+t)%5 ≠ 4 by omega,ite_false,component]
  intro i hi
  rw [color,component,rewriteState,field_encode (pos _) fit (by omega)]
  simp only [digit,show (i*5+4)%5 = 4 by omega,ite_true,
    show (i*5+4)/5 = i by omega,modify,color,component]

end GMP.Near.Tiny
