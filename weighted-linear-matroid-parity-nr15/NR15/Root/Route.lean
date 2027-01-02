import NR15.Root.Bend

/-! Along a DFS path every earlier component forces every later one.
A back edge stores just one target depth. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run NR15.Run.Forest Finset
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {i j : I} {S T C D M : Finset I} {e : I → ℕ}
  {t : Trial K L} {a : I → Finset I} {p q : Option I} {k l u m : ℕ} {r : Mem ℕ}
  {s : Trail} {x : Desk}

theorem Cell.Good.tied {v : Cell} (h : Cell.Good t a e C v) : t.Forces C C := by
  obtain ⟨_,_,_,d,_⟩ := h
  exact d.tied

theorem Trial.Forces.link (p : t.Forces C D) (n : C.Nonempty)
    (s : t.target S) (m : C ⊆ S) : D ⊆ S := by
  obtain ⟨i,g⟩ := n
  exact p S s i g (m g)

namespace Trail

def On (e : I → ℕ) (r : Mem ℕ) (s : Trail) (S : Finset I) (u : ℕ) :=
  fib e r (s.1.2 u) ⊆ S

def Takes (e : I → ℕ) (r : Mem ℕ) (s : Trail) (S : Finset I) :=
  fib e r s.1.top ⊆ S

def Route (t : Trial K L) (e : I → ℕ) (r : Mem ℕ) (s : Trail) :=
  ∀ S, t.target S → ∀ j < s.1.1, ∀ i ≤ j, On e r s S i → On e r s S j

def Pending (t : Trial K L) (e : I → ℕ) (r : Mem ℕ) (s : Trail) (m : ℕ) :=
  m ≠ 0 → m < s.1.1 ∧ ∀ S, t.target S → Takes e r s S → On e r s S (m-1)

theorem initial_route (t : Trial K L) (e : I → ℕ) (r : Mem ℕ) : Route t e r fresh :=
  fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)

theorem inactive (t : Trial K L) (e : I → ℕ) (r : Mem ℕ) (s : Trail) :
    Pending t e r s 0 := fun u => (u rfl).elim

theorem Route.last (h : Route t e r s) (d : t.target S) (u : k < s.1.1)
    (v : On e r s S k) : Takes e r s S :=
  h S d (s.1.1-1) (by omega) k (by omega) v

theorem Route.down (h : Route t e r s) : Route t e r s.down :=
  fun _ z j b => h _ z j (lt_of_lt_of_le b (Nat.sub_le _ 1))

theorem Route.up (h : Route t e r s)
    (g : 0 < s.1.1 → ∀ S, t.target S → Takes e r s S → fib e r k ⊆ S) :
    Route t e r (s.up k) := by
  intro S d j u i m z
  rw [up_len] at u
  by_cases p : i = j
  · exact p ▸ z
  unfold On at z ⊢
  have b : i < s.1.1 := by omega
  rw [up_low _ _ b] at z
  by_cases f : j = s.1.1
  · subst j
    simpa [Trail.up,Stack.push] using g (by omega) _ d (h.last d b z)
  rw [up_low _ _ (by omega)]
  exact h _ d _ (by omega) _ m z

theorem Route.enter (c : Clean e r s) (n : 0 < s.1.1)
    (d : k ≠ s.1.top) (f : s.2 k ≠ 0)
    (g : t.Forces (fib e r s.1.top) (fib e r k)) : Pending t e r s (s.2 k) := by
  exact fun _ => ⟨c.cycle n f d.symm,fun _ z v => by
    unfold On
    rw [(c.stored k f).2]
    exact g.link (c.top n).live z v⟩

theorem Pending.round (h : Pending t e r s m) (r₀ : Route t e r s)
    (d : m ≠ 0) (s₀ : t.target S) :
    Takes e r s S ↔ Takes e r s.down S := by
  obtain ⟨n,p⟩ := h d
  exact ⟨fun v => r₀ S s₀ (s.1.1-1-1) (by omega) _ (by omega) (p _ s₀ v),
    fun v => r₀.last s₀ (k:=s.1.1-1-1) (by omega) v⟩

theorem Pending.couple (h : Pending t e r s m) (r₀ : Route t e r s)
    (d : m ≠ 0) (p : Endpoints s k l) (s₀ : t.target S) :
    fib e r k ⊆ S ↔ fib e r l ⊆ S := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.round r₀ d s₀
  exact (h.round r₀ d s₀).symm

theorem Pending.force (h : Pending t e r s m) (r₀ : Route t e r s)
    (d : m ≠ 0) (p : Endpoints s k l) (c : Clean e r s) (v : Desk.Valid t a e x r) :
    t.Forces (fib e r k) (fib e r l) := by
  intro S z i b u
  have n := (h d).1
  exact (h.couple r₀ d p z).mp ((v.data _ (p.isRoot c (by omega))).tied S z i b u)

end Trail
end NR15.Root.DNS
