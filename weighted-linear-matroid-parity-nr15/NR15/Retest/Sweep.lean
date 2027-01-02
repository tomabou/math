import NR15.Retest.Facts

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}
variable {lo hi M : ℕ} {O : Finset ℕ}
variable {R : Probe F X}
variable {o L K J : Mem ℕ} {hit : ℕ → ℕ → Bool} {Y₀ : Type} {y : Y}
  {z : Z} {B : Mem Bool}
variable {b₀ : ℕ → ℕ → Bool}

/-- The external answers are required only on the requested prefixes. -/
def Supplied (S : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (hit : ℕ → ℕ → Bool)
    (t : ℕ) (p L : Mem ℕ) (b₀ : ℕ → ℕ → Bool) :=
  ∀ i ∈ rest S L, ∀ k < want w t p i, e i k = i → b₀ i k = hit i k

abbrev Line := ℕ × ℕ × Mem ℕ
def next (i : ℕ) (L : Mem ℕ) (m : ℕ) : Line := (i+1,0,store L i m)
def answer (w : Mem ℕ) (t : ℕ) (p : Mem ℕ) (i : ℕ) :=
  if t*w i ≤ p i then 1 else 0
def jump (w : Mem ℕ) (t : ℕ) (p : Mem ℕ) (i k : ℕ) (L : Mem ℕ) (v : Bool) :=
  if k < want w t p i then (if v then next i L (k+2) else (i,k+1,L))
  else next i L (answer w t p i)

def law (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (b₀ : ℕ → ℕ → Bool)
    (t : ℕ) (p : Mem ℕ) (B : Mem Bool) (s : Line) :=
  let i := s.1
  let k := s.2.1
  let L := s.2.2
  if B i && decide (L i = 0) then jump w t p i k L (look e b₀ L i k)
    else (i+1,0,L)

def Cut (S : Finset ℕ) (o : Mem ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ)
    (hit : ℕ → ℕ → Bool) (t : ℕ) (p L K : Mem ℕ) (i : ℕ) :=
  Good S o K ∧ Before S w e hit t p K i ∧ (∀ j, i ≤ j → K j = L j) ∧
    rest S K ⊆ rest S L

theorem Cut.put (D : DAG S H w e) (c : Cut S o w e hit t p L K i)
    (g : K i = 0) (v : m = 0 ∨ m = o i+1)
    (u : (t*w i ≤ p i → m ≠ 0) ∧ (m ≤ 1 → ∀ k < want w t p i, look e hit K i k = false)) :
    Cut S o w e hit t p L (store K i m) (i+1) := by
  refine ⟨c.1.set v,c.2.1.add D (fun _ => u),?_,?_⟩
  · intro j y;rw [store_other _ _ (by omega : j ≠ i),c.2.2.1 j (by omega)]
  intro j y
  obtain ⟨r,q⟩ := mem_filter.mp y
  apply c.2.2.2
  by_cases z : j = i
  · subst j;exact mem_filter.mpr ⟨r,g⟩
  rw [store_other _ _ z] at q; exact mem_filter.mpr ⟨r,q⟩

theorem Cut.omit (D : DAG S H w e) (c : Cut S o w e hit t p L K i)
    (r : Results S w e hit o) (v : i ∈ S → K i ≠ 0) :
    Cut S o w e hit t p L K (i+1) := by
  refine ⟨c.1,?_,fun j y => c.2.2.1 _ (by omega),c.2.2.2⟩
  intro j g l
  rcases (show j ≤ i by omega).eq_or_lt with v₀|v₀
  · subst j
    refine ⟨fun _ => v g,fun a k u => ?_⟩
    by_contra! y
    have x := u.trans_le (show want _ _ _ _ ≤ w i from min_le_left ..)
    have := (r.value g x (c.1.sound D g x (Bool.eq_true_of_not_eq_false y))).1
    have := c.1 _ g (v g)
    omega
  exact c.2.1 _ g v₀


end NR15.Sponsor
