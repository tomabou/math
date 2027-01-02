import NR15.Root.WhiteStars

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


def picked (s : Stack) (m : Mask) := Stack.takeIf m s s.1
def rest (s : Stack) (m : Mask) := picked s (fun j => !(m j))
def divide (s : Stack) (m : Mask) := (picked s m,rest s m)
def shorter (q : Stack × Stack) := if q.1.1 ≤ q.2.1 then q else q.swap

theorem pay_divide {X J : Type} {a : J → X} {T : J → ℝ}
    {s : X → Stack} {m : X × ℕ → Bool} (f : Fixed F s) (g : Fixed F m)
    (b : Budget T) (w : ∀ i, ((s (a i)).1:ℝ) ≤ T i) :
    Paid F a (fun i => divide (s (a i)) (fun j => m (a i,j))) T :=
  (Stack.paid_take a f g b w).pair (Stack.paid_take a f (g.seq (show Fixed F (fun b : Bool => !b) by circuit)) b w)

def Parts (e : I → ℕ) (S : Finset I) (q : Stack × Stack) :=
  Stack.Lists q.1 (S.image e) ∧ Stack.Lists q.2 (Sᶜ.image e)

theorem selection {s : Stack} {m : Mask} (g : Stack.Lists s (names e))
    (v : Layers.Flag e S m) : Stack.Lists (picked s m) (S.image e) := by
  have q : S.image e = (names e).filter (fun i => m i = true) := by
    ext j
    constructor
    · intro t
      obtain ⟨i,u,rfl⟩ := mem_image.mp t
      exact mem_filter.mpr ⟨named e i,(v i).mpr u⟩
    intro t
    obtain ⟨r,h⟩ := mem_filter.mp t
    obtain ⟨i,_,rfl⟩ := mem_image.mp r
    exact mem_image_of_mem e ((v i).mp h)
  rw [q]
  exact take_lists g m

theorem parts {s : Stack} {m : Mask} (g : Stack.Lists s (names e))
    (v : Layers.Flag e S m) : Parts e S (divide s m) := by
  refine ⟨selection g v,selection (m:=fun j => !(m j)) g ?_⟩
  intro i
  simp [← v i]

theorem short [Nonempty I] (p : Prepared K h e χ U k x δ) (s : Splits K h δ χ x)
    {m : Mask} (v : Layers.Flag e S m) (u : Proper h K S) :
    ∃ A : Finset I, Proper h K A ∧ 2*A.card ≤ Fintype.card I ∧
      Parts e A (shorter (divide (listAll x) m)) ∧ cross x χ A = cross x χ S := by
  have q := parts p.all v
  have l := q.1.2.trans (card_image_of_injective _ p.inj)
  have r := q.2.2.trans (card_image_of_injective _ p.inj)
  have g := card_add_card_compl S
  unfold shorter
  split
  · refine ⟨S,u,by omega,q,rfl⟩
  · refine ⟨Sᶜ,proper_other s.skew u,by omega,⟨q.2,by simpa using q.1⟩,?_⟩
    rw [cross,cross,compl_compl,mul_comm]

end NR15.Root.DNS.Spine

