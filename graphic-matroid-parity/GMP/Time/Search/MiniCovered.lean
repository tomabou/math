import GMP.Time.Search.MiniPending

/-!
# Local prefix connectivity through emitted contacts
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Local

def Included (R S : Rel) := ∀ i j, R i j → S i j
def Masked (k : ℕ) (R S : Rel) := ∀ i < k, ∀ j < k, R i j → S i j

theorem Included.refl (R : Rel) : Included R R := fun _ _ h => h
theorem Included.trans {R S T : Rel} (h : Included R S) (q : Included S T) : Included R T :=
  fun _ _ p => q _ _ (h _ _ p)

def Offered (b : System) (l : List Signal) : Rel :=
  fun i j => (true,b.day,i,j) ∈ l

def Covers (b : System) (R : Rel) (l : List Signal) :=
  ∀ i < b.k, ∀ j < b.k, b.edges i j → b.date i j = b.day →
    ∀ B : Rel, Equivalence B → Included R B →
      (∀ x y, Offered b l x y → b.priority x y ≤ b.priority i j → B x y) → B i j

def Spans (b : System) (R : Rel) (l : List Signal) (T : Rel) :=
  ∀ B : Rel, Equivalence B → Included R B → Included (Offered b l) B → Included T B

def ValidSignal (b : System) (p : Signal) :=
  let x := p.2.2.1
  let y := p.2.2.2
  x < b.k ∧ y < b.k ∧ b.edges x y ∧ b.date x y = p.2.1 ∧ (p.1 = true → p.2.1 = b.day)

structure Output (b : System) (R : Rel) (l : List Signal) (T : Rel) : Prop where
  good : Equivalence T
  monotone : Included R T
  emitted : Included (Offered b l) T
  legal : ∀ p ∈ l, ValidSignal b p
  cover : Covers b R l
  spans : Spans b R l T

variable {b : System} {R S T : Rel} {x y : ℕ} {l : List Signal}

theorem Output.stop (h : Equivalence R) (inside : ∀ i < b.k, ∀ j < b.k,
    b.edges i j → b.date i j = b.day → R i j) : Output b R [] R :=
  ⟨h,.refl _,by simp [Included,Offered],by simp,
    fun _ p _ q e d _ _ g _ => g _ _ (inside _ p _ q e d),fun _ _ e _ => e⟩

theorem Output.issuance (h : Output b R l T) (d : ℕ) (v : ValidSignal b (false,d,x,y)) :
    Output b R ((false,d,x,y)::l) T := by
  have eq : Offered b ((false,d,x,y)::l) = Offered b l := by
    funext i j
    simp [Offered]
  refine ⟨h.good,h.monotone,eq.symm ▸ h.emitted,?_,?_,?_⟩
  · intro p m
    rcases List.mem_cons.mp m with rfl|s
    · exact v
    exact h.legal _ s
  · unfold Covers
    rw [eq]
    exact h.cover
  unfold Spans
  rw [eq]
  exact h.spans

end Local

end GMP.Search.Mini

