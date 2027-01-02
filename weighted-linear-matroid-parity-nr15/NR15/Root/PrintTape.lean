import NR15.Root.TwinProbe

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} 


variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

open Flag.Symbol.Sheet
variable {x x₀ x₁ x₂ : Sheet F} {L M₀ H₀ : Log F} {t : Tag F} {e : Hint F}

variable {r₀ r₁ r₂ : Stock F}

variable {z : Twins F} {pred : ℕ → Prop} {out : ℕ → Finset ℕ}

abbrev Message (F : Type) := Tag F × DNS.Stack
abbrev Plot (F : Type) := ℕ × Mem (Message F)

def record (u : Plot F) (t : Tag F) (s : DNS.Book) : Plot F :=
  (u.1+1,store u.2 u.1 (t,s.1))

def ShowsHint (x : Message F) (e : Hint F) :=
  x.1 = e.1 ∧ DNS.Stack.Lists x.2 e.2

structure More (a b : Plot F) (L : Log F) : Prop where
  length : b.1 = a.1+L.length
  old : ∀ i < a.1, b.2 i = a.2 i
  showAt : ∀ i (m : i < L.length), ShowsHint (b.2 (a.1+i)) L[i]

variable {u₀ u₁ u₂ : Plot F}

theorem More.nil (b : Plot F) : More b b [] :=
  ⟨rfl,fun _ _ => rfl,by simp⟩

theorem More.append (a : More u₀ u₁ L) (b : More u₁ u₂ M₀) :
    More u₀ u₂ (L++M₀) := by
  have e := a.length
  refine ⟨by rw [b.length,e,List.length_append,add_assoc],?_,?_⟩
  · exact fun i m => (b.old _ (by omega : i < u₁.1)).trans (a.old _ m)
  intro i m
  by_cases l : i < L.length
  · rw [b.old _ (by omega : u₀.1+i < u₁.1),List.getElem_append_left l]
    exact a.showAt i l
  rw [List.getElem_append_right (not_lt.mp l),
    show u₀.1+i = u₁.1+(i-L.length) by omega]
  exact b.showAt _ (by rw [List.length_append] at m; omega)

theorem write_one (u : Plot F) (t : Tag F) (b : DNS.Book.Good mark S) :
    More u (record u t mark) [(t,S)] := by
  refine ⟨rfl,fun i m => store_other _ _ m.ne,?_⟩
  intro i m
  have e : i = 0 := by simpa using m
  subst i
  simpa [record,ShowsHint] using b.lists

theorem More.cons (t : Tag F) (b : DNS.Book.Good mark S)
    (m : More (record u₀ t mark) u₁ L) :
    More u₀ u₁ ((t,S)::L) := (write_one u₀ t b).append m

theorem raises_merge (S T : Finset ℕ) (L : Log F) :
    raises S (raises T L) = raises (T ∪ S) L := by
  simp [raises,List.map_map,Function.comp_def,union_assoc]

theorem raises_append (S : Finset ℕ) (L M : Log F) :
    raises S (L++M) = raises S L ++ raises S M := by simp [raises]

end NR15.Root.Index
