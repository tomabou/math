import Rank2.Large.Order
import Rank2.Large.Keys
import Rank2.Large.Ordinal

/-! The inverse of the two-key map is an array with one cell per key
pair. It is constructed by one pass over the labels. Distinct labels
never write the same cell. The numbering used to name labels depends
only on the finite address type. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Keys
open Run Code Finset Flow
variable {l : ℕ} {X U K : Type} [Fintype X] [Online.Address X] [Online.Numbered X] [Fintype U] [Online.Address U] [DecidableEq U]
  [Field K] [DecidableEq K] {W : Wire}

abbrev Directory (U : Type) := Table (U × U) Index

def slot (k : Keys X U l) (x : X) := (k.key false x,k.key true x)

omit [DecidableEq U] [Fintype X] [Fintype U] [Online.Address X] [Online.Numbered X] [Online.Address U] in
theorem slot_inj (k : Keys X U l) : Function.Injective k.slot :=
  fun _ _ h => k.both (congrArg Prod.fst h) (congrArg Prod.snd h)

def setup (k : Keys X U l) : List X → Code W (Directory U)
  | [] => .tab fun _ => .number (Online.Numbered.serial (none : Option X))
  | x::xs => .write (setup k xs) (.addr (k.slot x)) (.number (Online.Numbered.serial (some x)))

def directory (k : Keys X U l) : Code W (Directory U) := k.setup (Online.ordered univ)

def cost (X U : Type) [Fintype X] [Fintype U] :=
  Fintype.card U*Fintype.card U*3+Fintype.card X*3

def present (k : Keys X U l) (t : U × U → ℕ) (xs : List X) :=
  (∀ i, t i ≤ Fintype.card X) ∧ ∀ x ∈ xs, t (k.slot x) = Online.Numbered.serial (some x)

def Ready (k : Keys X U l) (t : U × U → ℕ) :=
  (∀ i, t i ≤ Fintype.card X) ∧ ∀ x, t (k.slot x) = Online.Numbered.serial (some x)

omit [Online.Address X] [Online.Address U] in
theorem setup_ok (k : Keys X U l) (h : K → ℕ) (e : W K) (xs : List X) :
    ∃ t, k.present t xs ∧ Meets ((k.setup xs).run h e) t
      (Fintype.card (U × U)*3+xs.length*3) 0 := by
  induction xs with
  | nil =>
    refine ⟨fun _ => Online.Numbered.serial (none : Option X),⟨fun _ => Online.Numbered.serial_bound _,by simp⟩,?_⟩
    rw [setup]
    exact Code.tab_meets (w := 1) fun _ => ⟨rfl,le_rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨t,⟨ht,ht'⟩,hm⟩ := ih
    let z := Function.update t (k.slot x) (Online.Numbered.serial (some x))
    refine ⟨z,⟨?_,?_⟩,?_⟩
    · intro i
      by_cases he : i = k.slot x
      · subst i; simpa [z] using Online.Numbered.serial_bound (some x)
      · simpa [z,he] using ht i
    · intro y hy
      by_cases he : y = x
      · subst y; simp [z]
      · have hc : k.slot y ≠ k.slot x := fun h => he (k.slot_inj h)
        simpa [z,hc] using ht' y ((List.mem_cons.mp hy).resolve_left he)
    · rw [setup,List.length_cons,Nat.succ_mul,← Nat.add_assoc]
      simpa only [Code.run,Run.bind_val,Run.bind_work,Run.bind_peak,Run.step,Meets,
        hm.1,Nat.max_zero,true_and,Nat.add_assoc,z] using
        And.intro (Nat.add_le_add_right hm.2.1 3) hm.2.2

omit [Online.Address U] in
theorem directory_ok (k : Keys X U l) (h : K → ℕ) (e : W K) :
    ∃ t, k.Ready t ∧ Meets (k.directory.run h e) t (cost X U) 0 := by
  obtain ⟨t,⟨ht,ht'⟩,hm⟩ := k.setup_ok h e (Online.ordered univ)
  rw [Online.length_ordered,card_univ,Fintype.card_prod] at hm
  exact ⟨t,⟨ht,fun x => ht' x (by simp)⟩,hm⟩

end Rank2.Large.Keys
