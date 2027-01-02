import NR15.Run.Guard

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Forest
open Finset

abbrev Data := Mem (ℕ × ℕ)
def zero : Data := fun _ => (0,0)
def parent (d : Data) (i : ℕ) := if (d i).1 = 0 then i else (d i).1 - 1
def size (d : Data) (i : ℕ) := (d i).2 + 1
def block (S : Finset ℕ) (r : Mem ℕ) (i : ℕ) := S.filter (fun j => r j = i)

/-- Root ids need not equal the semantic class minimum. Unit default
sizes allow the whole unused address space to be left blank. -/
structure Good (S : Finset ℕ) (d : Data) (r : Mem ℕ) : Prop where
  closed : ∀ i ∈ S, parent d i ∈ S
  root : ∀ i ∈ S, r i ∈ S
  atRoot : ∀ i ∈ S, parent d i = i ↔ r i = i
  flat : ∀ i ∈ S, r (parent d i) = r i
  fixed : ∀ i ∈ S, r (r i) = r i
  bound : ∀ i ∈ S, size d i ≤ S.card
  ascend : ∀ i ∈ S, r i ≠ i → 2 * size d i ≤ size d (parent d i)
  members : ∀ i ∈ S, r i = i → size d i = (block S r i).card

variable {S : Finset ℕ} {d : Data} {r : Mem ℕ} {i j a b : ℕ}

theorem positive (d : Data) (i : ℕ) : 0 < size d i := Nat.succ_pos _

theorem block_self (S : Finset ℕ) (hi : i ∈ S) : block S id i = {i} := by
  ext x
  simp only [block,mem_filter,id_eq,mem_singleton]
  exact ⟨And.right,fun e => ⟨e.symm ▸ hi,e⟩⟩

theorem initial (S : Finset ℕ) : Good S zero id where
  closed _ h := h
  root _ h := h
  atRoot _ _ := Iff.rfl
  flat _ _ := rfl
  fixed _ _ := rfl
  bound i h := card_pos.mpr ⟨i,h⟩
  ascend _ _ h := False.elim (h rfl)
  members _ h _ := by rw [block_self _ h,card_singleton]; rfl

def redirect (r : Mem ℕ) (a b i : ℕ) := if r i = a then b else r i

def attach (d : Data) (a b : ℕ) :=
  store (store d a (b+1,(d a).2)) b (0, size d a + (d b).2)

theorem fixed_attach : Fixed F (fun v : Data × ℕ × ℕ => attach v.1 v.2.1 v.2.2) := by
  circuit

theorem parent_attach (g : Good S d r) (_ha : a ∈ S) (hb : b ∈ S)
    (_p : r a = a) (q : r b = b) (ne : a ≠ b) (i : ℕ) :
    parent (attach d a b) i = if i = a then b else parent d i := by
  by_cases m : i = a
  · subst i
    simp [parent,attach,store,ne]
  rw [ite_eq_right m]
  by_cases n : i = b
  · subst i
    rw [(g.atRoot b hb).mpr q]; simp [parent,attach]
  simp [parent,attach,store,m,n]

theorem size_attach (d : Data) (a b i : ℕ) :
    size (attach d a b) i = if i = b then size d a + size d b else size d i := by
  by_cases h : i = b
  · subst i; simp [size,attach,add_assoc]
  by_cases k : i = a
  · subst i; simp [size,attach,store,h]
  simp [size,attach,store,h,k]

theorem block_union (S : Finset ℕ) (r : Mem ℕ) (ne : a ≠ b) :
    (block S (redirect r a b) b).card =
      (block S r a).card + (block S r b).card := by
  rw [← card_union_of_disjoint (show Disjoint (block S r a) (block S r b) from
    disjoint_left.mpr fun _ h k => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2))]
  congr 1
  ext i
  simp only [block,mem_filter,mem_union]; unfold redirect
  split <;> grind

theorem block_away (S : Finset ℕ) (r : Mem ℕ) (u : i ≠ a) (v : i ≠ b) :
    block S (redirect r a b) i = block S r i := by
  ext j
  simp only [block,mem_filter]; unfold redirect
  split <;> grind

end Forest

end NR15.Run
