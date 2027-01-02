import NR15.Root.Dictionary

/-! Lift candidate extremality and stopping to the numerical NR53
exchange relation and obtain exactly the capped commitment. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slots
open NR53 Finset Submodule
open scoped symmDiff
variable {F J I M : Type} [Field F] [AddCommGroup M] [Module F M]
  [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] {Y : J → Type}
  {a b : ∀ i, Y i} {u : ∀ i, Y i → M}
  {rank : ∀ i, Y i → ℕ} {i : J}
  {owner : I → J} {L : ∀ i, Y i → Finset I} {raw : J → Finset I → M}

theorem of_tiers (sites : ∀ i y j, j ∈ L i y → owner j = i)
    (t : ∀ i, Tier.Tiers F (raw i) Finset.card (L i)) :
    Dictionary F owner raw (fun i => raw i ∘ L i) L (fun i => Finset.card ∘ L i) := by
  refine ⟨sites,fun i y => ⟨1,one_ne_zero,by simp⟩,?_⟩
  intro i y D _ s
  have e := (t i).expand (y := D) (d := (L i y).card+1) (card_lt_card s)
  exact e

section
variable {r p e g G : ℕ} {A : Mat F r p} {w : Fin p → ℤ} {D : Prices r e}
  {B K : Selection p} {S U : Selection r}
  {owner : Fin p → J} {L : ∀ i, Y i → Selection p} {raw : J → Selection p → M}
  {T : Selection r → (J → M) → F}

structure Evaluation (owner : Fin p → J) (raw : J → Selection p → M)
    (T : Selection r → (J → M) → F) (A : Mat F r p) (w : Fin p → ℤ)
    (D : Prices r e) (B : Selection p) (S : Selection r) : Prop where
  linear : ∀ U, Separate F (T U)
  ties : ∀ U K, T U (response owner raw (B ∆ K)) ≠ 0 ↔ Tight A w D B S K U

structure Result (T : Selection r → (J → M) → F) (u : ∀ i, Y i → M)
    (rank : ∀ i, Y i → ℕ) (S U : Selection r) (a : ∀ i, Y i) (G g : ℕ) : Prop where
  top : Maximal (T U) u rank a
  count : (S \ U).card = 2*g
  bound : g ≤ G
  done : g < G → ∀ V, V ⊆ U → ∀ b, Weak rank a b → T V (evaluate u b) ≠ 0 → V = U

def answer (B : Selection p) (owner : Fin p → J) (L : ∀ i, Y i → Selection p)
    (a : ∀ i, Y i) : Selection p := B ∆ join owner L a

theorem delta (B : Selection p) (owner : Fin p → J) (L : ∀ i, Y i → Selection p)
    (a : ∀ i, Y i) : B ∆ answer B owner L a = join owner L a := by
  ext i; simp only [answer,Finset.mem_symmDiff]; tauto

theorem Result.capped (v : Result T u rank S U a G g)
    (h : Dictionary F owner raw u L rank)
    (x : Evaluation owner raw T A w D B S) :
    Capped A w D B S (answer B owner L a) U G g := by
  refine ⟨⟨(x.ties U _).mp ?_,?_⟩,v.count,v.bound,?_⟩
  · rw [delta]
    exact h.unroll (x.linear U) v.top
  · intro K k sub
    rw [delta] at sub
    have e := h.fixed (x.linear U) v.top sub ((x.ties U K).mpr k)
    rw [← delta B] at e
    ext i
    have z : i ∈ B ∆ K ↔ i ∈ B ∆ answer B owner L a := by rw [e]
    simp only [Finset.mem_symmDiff] at z
    tauto
  · intro low K V k sm sub
    rw [delta] at sub
    obtain ⟨b,r,z⟩ := h.enlarge (x.linear V) sub ((x.ties V K).mpr k)
    exact v.done low V sm b r z

end
end NR15.Root.Slots
