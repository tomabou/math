import NR15.Root.LowProbe

/-! The two sparse reads are bounded in the units of the losing
axis: both marked axes in a comparison have the same color. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Sparse
open NR53 NR15.Run Finset Engine
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {t : Trial K L} {a : I → Finset I} {n b : ℕ} {S : Finset I} {i j : I}
  {m : Mem ℕ} {z : Data F} {p q : Option I}

def cache (z : Data F) (y : Data F) (b : ℕ) := y = z ∧ b = 0
def fee (m : Mem ℕ) (n k : ℕ) := if k = 0 then 0 else 2*m k*(ticks n + 2)

structure Setup (K : Matrix I I F) (e : I → ℕ) (χ : I → Bool) (S : Finset I)
    (z : Data F) (m : Mem ℕ) : Prop where
  white : ∀ i j, χ i = χ j → K i j = 0
  physical : Table.Realizes K e z.1.1 S
  anchor : ∀ i ∈ S, Exposed K S i → ∃ x ∉ S, K x i ≠ 0 ∧ z.1.2 (e i) = e x
  allowed : ∀ i, z.2.1 (e i) = true ↔ i ∈ S
  color : ∀ i, z.2.2 (e i) = χ i
  bound : ∀ i ∈ S, ∀ j ∈ S, χ i = χ j → (z.1.1.2 (e i)).1 ≤ m (e j+1)

theorem Setup.admit (d : Setup K e χ S z m) :
    eligible (z,e i+1,e j+1) = true ↔ i ∈ S ∧ j ∈ S ∧ χ i = χ j := by
  simp [eligible,d.allowed,d.color,and_assoc]

theorem skipped (u : p = none ∨ q = none) :
    QueryOf probe t e n (cache z) z 0 p q b := by
  have h : skip (z,code e p,code e q) = true := by
    rcases u with rfl|rfl <;> simp [skip,code]
  have y : Report.Valid t e p q blank := by
    rcases u with rfl|rfl
    · exact Report.left
    exact Report.right
  have v := time_pos n (by decide : 0 < 1+0)
  exact ⟨z,0,0,blank,⟨rfl,rfl⟩,⟨v,by rw [ite_eq_left h]; exact ⟨rfl,v⟩⟩,y,
    by simp [blank,Stack.zero]⟩

theorem Setup.blocked (d : Setup K e χ S z m) (u : Exposed K S i) (v : Exposed K S j)
    (s : ¬(i ∈ S ∧ j ∈ S ∧ χ i = χ j)) :
    QueryOf probe (sparseTrial K L S) e n (cache z) z 0 (some i) (some j) b := by
  have y : (sparseTrial K L S).Compare i j false ∅ := by
    by_cases p : χ i = χ j
    · apply Trial.reject
      exact fun _ h a c => s ⟨h.2.1 a,h.2.1 c,p⟩
    exact Trial.conflict d.white u v p
  have h : skip (z,e i+1,e j+1) ≠ true := by simp [skip]
  have q : eligible (z,e i+1,e j+1) ≠ true := fun g => s (d.admit.mp g)
  have x := time_pos n (by decide : 0 < 1+0)
  refine ⟨z,0,0,(false,Stack.zero),⟨rfl,rfl⟩,?_,⟨∅,y,Stack.empty _⟩,by simp [Stack.zero]⟩
  change probe (z,e i+1,e j+1) _ _
  unfold probe Fork
  rw [ite_eq_right h,ite_eq_right q]
  exact ⟨x,x,rfl,x⟩

theorem Setup.compare (d : Setup K e χ S z m) (u : Exposed K S i)
    (v : i ∈ S ∧ j ∈ S ∧ χ i = χ j) :
    QueryOf probe (sparseTrial K L S) e n (cache z) z 0 (some i) (some j) (fee m n (e j+1)) := by
  have h : skip (z,e i+1,e j+1) ≠ true := by simp [skip]
  have q := d.admit.mpr v
  let r := Low.pack (z.1,e i,e j)
  let out := fullscan r
  obtain ⟨D,p,g⟩ := Low.scan (L:=L) d.physical d.anchor v.1 v.2.1 u
  let C := m (e j+1)
  have c₁ : (z.1.1.2 (e i)).1 ≤ C := d.bound _ v.1 _ v.2.1 v.2.2
  have c₂ : (z.1.1.2 (e j)).1 ≤ C := d.bound _ v.2.1 _ v.2.1 rfl
  have a : out.1 ≤ 2*C := (length_fullscan r).trans (by
    change (z.1.1.2 (e i)).1 + (z.1.1.2 (e j)).1 ≤ _
    omega)
  have x := time_pos n (by omega : 0 < 1+C)
  refine ⟨z,0,C,(true,out),⟨rfl,rfl⟩,?_,⟨D,p,g⟩,?_⟩
  · change probe (z,e i+1,e j+1) _ _
    unfold probe Fork
    rw [ite_eq_right h,ite_eq_left q]
    exact ⟨x,x,rfl,rfl,rfl,x,time_ge n (c₁.trans (by omega)),time_ge n (c₂.trans (by omega))⟩
  have b := Nat.mul_le_mul_right (ticks n) a
  rw [fee,ite_eq_right (Nat.succ_ne_zero _),Nat.mul_add]
  change 0 + C + out.1 + out.1 * ticks n ≤ 0 + (2*C*ticks n + 2*C*2)
  omega

theorem Setup.supplies (d : Setup K e χ S z m) :
    Supplies probe (sparseTrial K L S) e n (fee m n) (cache z) := by
  rintro _ _ ⟨rfl,rfl⟩ p q u v
  cases p with
  | none => exact skipped (Or.inl rfl)
  | some i =>
    cases q with
    | none => exact skipped (Or.inr rfl)
    | some j =>
      by_cases y : i ∈ S ∧ j ∈ S ∧ χ i = χ j
      · simpa [code] using d.compare (L:=L) (n:=n) (u i rfl) y
      exact d.blocked (u i rfl) (v j rfl) y

end NR15.Root.DNS.Sparse
