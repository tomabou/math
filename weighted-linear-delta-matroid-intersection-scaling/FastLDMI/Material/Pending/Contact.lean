import FastLDMI.Material.Pending.Decode

/-!
# Emitting the local skew contact

Only one orientation of each pair contributes. This remains valid in
characteristic two. The emitter iterates over the specified local block.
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

def Local (J : Flags m) (B : Sq K m) : Prop :=
  ∀ i ∉ mask J, ∀ j, B i j = 0

def cell (n : ℕ) (B : Sq K m) (i j : Fin m) : Ink K (m+n) :=
  ⟨finSumFinEquiv (inl i),finSumFinEquiv (inl j),if i < j then -B i j else 0⟩

def oriented (B : Sq K m) (x y : Fin m ⊕ Fin n) (i j : Fin m) : K :=
  if y = inl j then if x = inl i then if i < j then -B i j else 0 else 0 else 0

theorem amount_cell (B : Sq K m) (x y : Fin m ⊕ Fin n) (i j : Fin m) :
    amount (cell n B i j) (finSumFinEquiv x) (finSumFinEquiv y) =
      oriented B x y i j - oriented B y x i j := by
  simp only [amount,cell,Equiv.apply_eq_iff_eq,oriented,
    show (x = inl i ∧ y = inl j) ↔ (y = inl j ∧ x = inl i) from and_comm,ite_and]

theorem sum_active (c : Chosen J f) (d : Fin m → K)
    (z : ∀ i ∉ mask J, d i = 0) : ∑ i, d (f i) = ∑ i, d i := by
  rw [← sum_subset (subset_univ (mask J)) (fun i _ t => z i t)]
  refine sum_bij (fun i _ => f i) (fun i _ => (c.range _).mpr ⟨i,rfl⟩)
    (fun _ _ _ _ e => c.injective e) ?_ (fun _ _ => rfl)
  intro i h
  obtain ⟨v,rfl⟩ := (c.range _).mp h
  exact ⟨v,mem_univ _,rfl⟩

theorem sum_oriented (c : Chosen J f) (t : Local J B) (a : Alt B)
    (x y : Fin m ⊕ Fin n) :
    ∑ i, ∑ j, oriented B x y (f i) (f j) =
      ∑ i, ∑ j, oriented B x y i j := by
  have s (i : Fin m) : ∑ j, oriented B x y i (f j) =
      ∑ j, oriented B x y i j := by
    apply sum_active c
    intro j e
    simp [oriented,a.skew i j,t _ e]
  simp only [s]
  apply sum_active c (fun i => ∑ j, oriented B x y i j)
  intro i e
  simp [oriented,t _ e]

theorem sum_contact (c : Chosen J f) (t : Local J B) (a : Alt B)
    (x y : Fin m ⊕ Fin n) :
    ∑ i, ∑ j, amount (cell n B (f i) (f j)) (finSumFinEquiv x) (finSumFinEquiv y) =
      pad (Fin n) (-B) x y := by
  simp only [amount_cell,sum_sub_distrib,sum_oriented c t a]
  rcases x with x|x <;> rcases y with y|y <;>
    simp [oriented,pad]
  rcases lt_trichotomy x y with h|rfl|h
  · simp [h,not_lt_of_ge h.le]
  · simp [a.diag]
  · simp [h,not_lt_of_ge h.le,a.skew x y]

def block (p : ℕ) (v : Fin p → Fin p → Ink K m) :=
  (List.finRange p).flatMap fun i => (List.finRange p).map (v i)

def contacts (n : ℕ) (f : Fin p → Fin m) (B : Sq K m) :=
  (block p fun i j => cell n B (f i) (f j)).map Instruction.add

theorem add_exact (A : Sq K m) (l : List (Ink K m)) (x y : Fin m) :
    applyList A (l.map Instruction.add) x y =
      A x y + (l.map fun w => amount w x y).sum := by
  induction l generalizing A with
  | nil => simp [applyList]
  | cons w l ih =>
    change applyList (paint A w) (l.map Instruction.add) x y = _
    rw [ih,paint_eq,List.map_cons,List.sum_cons,add_assoc]

theorem sum_block (v : Fin p → Fin p → Ink K m) (d : Ink K m → K) :
    ((block p v).map d).sum = ∑ i, ∑ j, d (v i j) := by
  have u (xs : List (Fin p)) :
      ((xs.flatMap fun i => (List.finRange p).map (v i)).map d).sum =
        (xs.map fun i => ∑ j, d (v i j)).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,
        List.map_map,← List.ofFn_eq_map,List.sum_ofFn]
      rfl
  rw [block,u,← List.ofFn_eq_map,List.sum_ofFn]

theorem contact_exact (c : Chosen J f) (t : Local J B) (a : Alt B) (A : Sq K (m+n)) :
    decode (applyList A (contacts n f B)) = decode A + pad (Fin n) (-B) := by
  ext x y
  simp only [decode,submatrix_apply,contacts,add_exact,sum_block,add_apply,sum_contact c t a]

end
end FastLDMI.Material.Pending
