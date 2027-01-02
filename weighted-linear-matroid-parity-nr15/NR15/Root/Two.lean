import NR15.Root.Unroll

/-! Stopping needs only the absence of a two-singleton improvement.
The root's compact labels do not need to refine arbitrary nonmaximal
real solutions into paths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slots
open NR53 Finset
open scoped symmDiff
variable {F J M : Type} [Field F] [AddCommGroup M] [Module F M]
  [Fintype J] [DecidableEq J] {Y : J → Type}
  {a b : ∀ i, Y i} {u : ∀ i, Y i → M}
  {rank : ∀ i, Y i → ℕ} {r p e g G : ℕ} {A : Mat F r p} {w : Fin p → ℤ}
  {D : Prices r e} {B K : Selection p} {S U : Selection r}
  {owner : Fin p → J} {L : ∀ i, Y i → Selection p} {raw : J → Selection p → M}
  {T : Selection r → (J → M) → F}

def Failed (T : Selection r → (J → M) → F) (u : ∀ i, Y i → M)
    (rank : ∀ i, Y i → ℕ) (U : Selection r) (a : ∀ i, Y i) :=
  ∀ V, V ⊆ U → (U \ V).card = 2 → ∀ b, Weak rank a b → T V (evaluate u b) = 0

theorem maximal_cut (m : Maximal (T U) u rank a)
    (h : Dictionary F owner raw u L rank) (x : Evaluation owner raw T A w D B S) :
    Cut A w D B S (answer B owner L a) U := by
  refine ⟨(x.ties U _).mp ?_,?_⟩
  · rw [delta]; exact h.unroll (x.linear U) m
  intro K k sub
  rw [delta] at sub
  have e := h.fixed (x.linear U) m sub ((x.ties U K).mpr k)
  rw [← delta B] at e
  ext i
  have z : i ∈ B ∆ K ↔ i ∈ B ∆ answer B owner L a := by rw [e]
  simp only [Finset.mem_symmDiff] at z
  tauto

theorem Failed.closes (stop : Failed T u rank U a)
    (m : Maximal (T U) u rank a) (f : Feasible A w D B S)
    (h : Dictionary F owner raw u L rank) (x : Evaluation owner raw T A w D B S) :
    Closed A w D B S (answer B owner L a) U := by
  apply (closed_test f (maximal_cut m h x).tie).mpr
  intro K V k d aug
  rw [delta] at d
  obtain ⟨b,r,z⟩ := h.enlarge (x.linear V) d ((x.ties V K).mpr k)
  exact z (stop V aug.2.1 aug.2.2 b r)

inductive Steps (T : Selection r → (J → M) → F) (u : ∀ i, Y i → M)
    (rank : ∀ i, Y i → ℕ) (S : Selection r) : Selection r → (∀ i, Y i) → ℕ → Prop
  | start {a : ∀ i, Y i} (m : Maximal (T S) u rank a) : Steps T u rank S S a 0
  | next {a b : ∀ i, Y i} {U V : Selection r} {g : ℕ} (prev : Steps T u rank S U a g)
      (sub : V ⊆ U) (two : (U \ V).card = 2) (rise : Weak rank a b)
      (valid : T V (evaluate u b) ≠ 0)
      (top : ∀ c, Weak rank a c → Weak rank b c → T V (evaluate u c) ≠ 0 → c = b) :
      Steps T u rank S V b (g+1)

theorem Steps.progress (s : Steps T u rank S U a g) :
    U ⊆ S ∧ (S \ U).card = 2*g ∧ Maximal (T U) u rank a := by
  induction s with
  | start m => exact ⟨Subset.refl _,by simp,m⟩
  | @next a b U V g _ sub two rise valid top ih =>
    have d := Subset.trans sub ih.1
    have := card_sdiff_add_card_eq_card ih.1
    have := card_sdiff_add_card_eq_card d
    have := card_sdiff_add_card_eq_card sub
    have := ih.2.1
    exact ⟨d,by omega,valid,fun c h => top c (rise.trans h) h⟩

theorem Steps.capped (s : Steps T u rank S U a g) (bound : g ≤ G)
    (stop : g < G → Failed T u rank U a)
    (f : Feasible A w D B S) (h : Dictionary F owner raw u L rank)
    (x : Evaluation owner raw T A w D B S) :
    Capped A w D B S (answer B owner L a) U G g :=
  ⟨maximal_cut s.progress.2.2 h x,s.progress.2.1,bound,
    fun l => (stop l).closes s.progress.2.2 f h x⟩

end NR15.Root.Slots
