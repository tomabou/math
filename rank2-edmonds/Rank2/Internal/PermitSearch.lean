import Rank2.IndexQuery.Multi

/-! Search carrying an actual exclusion test as code. The predicate is
only evaluated at a leaf whose scalar comparison has already failed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys.Tree.Permit
open Matrix Run Code Polynomial Internal Local Finset Large Large.Flow
variable {n w h b : ℕ} {K I J : Type} [Field K] {g : Gauge K} [DecidableEq I]
  {t t₁ t₂ : Tree I} {e : I} {X : Matrix (Fin n) I K} {E : Finset I}
  [DecidableEq K] {u₀ : t.Bank n K} {i j : Fin n} {c : K}
  {A : Wire} {a : A K} {p : Code A (t.Input n)} {q : I → Code A Flag}

def probe (i j : Fin n) (q : I → Code A Flag) :
    (t : Tree I) → Code A (t.Input n) → Flow A A (Option I)
  | .null,_ => ret none
  | .leaf e,p => test (check (.leaf e) i j p) (ret none)
      (test (q e) (ret none) (ret (some e)))
  | .fork l r,p => test (check (.fork l r) i j p) (ret none) <|
      (probe i j q l (subL l r p)).bind fun
        | some e => ret (some e)
        | none => probe i j q r (subR l r p)

def work (b : ℕ) (E : Finset I) (t : Tree I) (o : Option I) :=
  toll E t o + (b+1)*((t.keys ∩ E).card + found o)

theorem work_le (b : ℕ) (E : Finset I) (t : Tree I) (o : Option I) :
    work b E t o ≤ (260*(t.depth+1)+(b+1))*(E.card+1) := by
  have he := card_le_card (inter_subset_right (s₁:=t.keys) (s₂:=E))
  have ho : found o ≤ 1 := by cases o <;> simp [found]
  rw [Nat.add_mul]
  exact Nat.add_le_add (toll_le ..) (Nat.mul_le_mul_left _ (Nat.add_le_add he ho))

theorem fork_bill (b : ℕ) {o : Option I} (hd : Disjoint t₁.keys t₂.keys)
    (hp : 0 < ((t₁.keys ∪ t₂.keys) ∩ E).card + found o) :
    129 + (work b E t₁ none + work b E t₂ o) ≤ work b E (fork t₁ t₂) o ∧
    129 + (work b E t₁ o + 0) ≤ work b E (fork t₁ t₂) o := by
  obtain ⟨h₁,h₂⟩ := charge hd hp
  have he : ((t₁.keys ∪ t₂.keys) ∩ E).card =
      (t₁.keys ∩ E).card + (t₂.keys ∩ E).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint
      (hd.mono inter_subset_left inter_subset_left)]
  simp only [work,keys,he,show found (none : Option I) = 0 from rfl,Nat.mul_add,Nat.mul_zero]
  omega

theorem first_bill (b : ℕ) (E : Finset I) (t : Tree I) (o : Option I) :
    129 ≤ work b E t o := by unfold work toll; omega

theorem failed_bill (b : ℕ) {o : Option I} (hp : 0 < (t.keys ∩ E).card + found o) :
    129 + (b+1+0) ≤ work b E t o := by
  have := Nat.mul_le_mul_left (b+1) hp
  unfold work toll;omega

end Rank2.Keys.Tree.Permit
