import GeneralMatching.Visit.Front

/-! 葉の列挙の残り費用。子を積む費用は処理待ちの節点数から差し引く。 -/
namespace GM.Visit
open Finset WM Search Owner Alarm
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T U : Nodes}
  {l r m : List ℕ}
variable {c : Rings} {x : Stack} {p : Ports}

def remaining (F : Tree) (x : Stack) := (x.1.map fun i => (F.D i).card).sum
def credit (F : Tree) (x : Stack) := 2*remaining F x - x.1.length + 1

theorem Front.nonneg (h : Front F S x) : x.1.length ≤ remaining F x := by
  have le : ∀ l : List ℕ, (∀ i ∈ l, i ∈ F.I) →
      l.length ≤ (l.map fun i => (F.D i).card).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons i l ih =>
      have p := ih (fun _ hj => hl _ (List.mem_cons_of_mem _ hj))
      have pos : 0 < (F.D i).card := card_pos.mpr ⟨_,F.self _ (hl _ List.mem_cons_self)⟩
      rw [List.map_cons,List.sum_cons,List.length_cons]; omega
  exact le _ h.small

theorem start_size (sub : T ⊆ F.R) (cat : Catalog T id l) (parts : Parts S T F.tips)
    (d : Design F G K) :
    remaining F (l,[]) ≤ 2*S.card ∧ credit F (l,[]) ≤ 4*S.card + 1 := by
  have le := sum_le_sum (s:=T) fun i hi => (Nat.le_succ _).trans (d.odd.subtree (F.roots (sub hi)))
  rw [←mul_sum,←parts.card] at le
  have a : remaining F (l,[]) ≤ 2*S.card := by
    unfold remaining; rw [cat.sum]; exact le
  exact ⟨a,by unfold credit; omega⟩

theorem first_next (i : ℕ) (p : Ports) (l r : List ℕ) :
    (next i p l r).1 = verts p ++ l := by
  cases p <;> rfl

theorem Front.less (h : Front F S (i::l,r)) (d : Design F G K) :
    remaining F (next i (K i) l r) + 1 = remaining F (i::l,r) ∧
    credit F (next i (K i) l r) + ((K i).length + 1) = credit F (i::l,r) := by
  have hi := h.small _ List.mem_cons_self
  have eq : remaining F (next i (K i) l r) + 1 = remaining F (i::l,r) := by
    unfold remaining
    rw [first_next,List.map_append,List.sum_append,(d.child_order hi).sum,List.map_cons,
      List.sum_cons,Tree.card_down hi]
    simp only [id_eq]; omega
  refine ⟨eq,?_⟩
  have a := h.nonneg
  have b := (h.step d).nonneg
  unfold credit
  simp only [first_next,List.length_append,verts_length,List.length_cons] at a b ⊢
  omega

end
end GM.Visit

