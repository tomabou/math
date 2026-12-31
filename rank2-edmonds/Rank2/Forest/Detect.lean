import Rank2.Forest.SimilarityTest
import Rank2.Forest.Collected
import Rank2.Forest.Desk

/-!
# Charged selection of the differing link and scalar condition
Each comparison invokes a bounded number of sparse accesses, including
all reads at the frozen endpoint.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal Circuit Duo

variable {m w h s b : ℕ} {K J T U : Type} [Field K] [DecidableEq K]
    {P : Palette m J T K} {Q : Palette m J U K} {c : J} {e : Link m}
    {A : Wire} {g : Gauge K} {x : A K}
    {q : Reader A (Key m J T)} {r : Reader A (Key m J U)}

def paired (c : J) (q : Reader A (Key m J T)) (r : Reader A (Key m J U)) :
    Reader A (Key m J (Value m))
  | .core i j => r (.core i j)
  | .terminal i j => r (.terminal i j)
  | .frozen (.inl i) => q (.terminal i c)
  | .frozen (.inr (i,j)) => (edge c i j).eval q

def pairW (w : ℕ) := 108*(w+3)+1
def pairH (h : ℕ) := 108*(h+7)+2

theorem paired_ok (c : J) (hp : Supplies g q x P.read w h) (hq : Supplies g r x Q.read w h) :
    Supplies g (paired c q r) x (against c P Q).read (pairW w) (pairH h) := by
  have hw : w ≤ pairW w := by unfold pairW; omega
  have hh : h ≤ pairH h := by unfold pairH; omega
  rintro (⟨i,j⟩|⟨i,j⟩|(p|⟨i,j⟩))
  · exact (hq _).weaken hw hh
  · exact (hq _).weaken hw hh
  · exact (hp _).weaken hw hh
  · change Gives _ _ _ (orient P.C (probe P c) i j) _ _
    rw [←edge_value]
    exact Circuit.Sum.eval_bound hp edge_weight

def tint (c : J) (q : Desk A m J T s) (r : Desk A m J U s) : Desk A m J (Value m) s :=
  ⟨r.center,paired c q.base r.base,r.west,r.east⟩

theorem tint_open {q : Desk A m J T s} {r : Desk A m J U s} {σ : Fin s → Fin m}
    {y z : Fin m → K} (c : J) (hp : Open g q x P y σ w b h) (hq : Open g r x Q z σ w b h) :
    Open g (tint c q r) x (against c P Q) z σ (pairW w) b (pairH h) :=
  ⟨hq.center,paired_ok c hp.base hq.base,hq.west,hq.east⟩

abbrev Choice (m : ℕ) := Link m × Which

def posts : List Place := [false,true].product (List.finRange 2)

def variations : List Which := none :: (posts.product posts).map some

@[simp] theorem variations_size : variations.length = 17 := by decide

@[simp] theorem in_variations (u : Which) : u ∈ variations := by
  have hh : ∀ p : Place, p ∈ posts := by
    rintro ⟨b,i⟩
    cases b <;> simp [posts]
  cases u with
  | none => simp [variations]
  | some p => obtain ⟨i,j⟩ := p; simp [variations,hh]

def choices (l : List (Link m)) :=
  l.flatMap fun e => variations.map fun u : Which => (e,u)

theorem choices_length (l : List (Link m)) : (choices l).length = 17*l.length := by
  simp [choices,List.length_flatMap,Nat.mul_comm]

theorem mem_choices {l : List (Link m)} {u : Which} : (e,u) ∈ choices l ↔ e ∈ l := by
  simp [choices]

def check (c : J) (q : Reader A (Key m J T)) (r : Reader A (Key m J U))
    (a : Choice m) := Branch.nz ((compare c a.1 a.2).eval (paired c q r))

def checkW (w : ℕ) := 648*(pairW w+3)+4
def checkH (h : ℕ) := 648*(pairH h+7)+2

def proof (c : J) (P : Palette m J T K) (Q : Palette m J U K) (a : Choice m) :=
  (compare c a.1 a.2).value (against c P Q).read ≠ 0

open scoped Classical in
theorem check_ok (c : J) (hp : Supplies g q x P.read w h) (hq : Supplies g r x Q.read w h)
    (a : Choice m) :
    Run.Meets ((check c q r a).run (height g) x) (decide (proof c P Q a))
      (checkW w) (checkH h) := by
  have he := Circuit.Sum.flag_bound (paired_ok c hp hq) (compare_weight c a.1 a.2)
  unfold proof
  convert he using 1 <;> first | rfl | exact Bool.eq_iff_iff.mpr (by simp)

def detect (c : J) (q : Reader A (Key m J T)) (r : Reader A (Key m J U))
    (l : List (Link m)) := Flow.first (check c q r) (choices l)

def Outcome (c : J) (P : Palette m J T K) (Q : Palette m J U K) (l : List (Link m)) :
    Option (Choice m) → Prop
  | .none => ∀ e ∈ l, Similar e.tree P.C Q.C (probe P c) (probe Q c)
  | .some (e,u) => e ∈ l ∧ proof c P Q (e,u) ∧ Distinct c e P Q

def detectW (w n : ℕ) := 17*n*(checkW w+1)

theorem detected {l : List (Link m)}
    (hp : Supplies g q x P.read w h) (hq : Supplies g r x Q.read w h)
    (hs : ∀ e ∈ l, Safe e P.C (probe P c)) (ht : ∀ e ∈ l, Safe e Q.C (probe Q c)) :
    Selects g (detect c q r l) x (Outcome c P Q l) (detectW w l.length) (checkH h) := by
  classical
  have ha := Arrives.first (l := choices l) (fun a _ => check_ok c hp hq a)
  rw [choices_length] at ha
  refine Arrives.change ha ?_
  rintro (_|⟨e,u⟩) y ⟨he,hy⟩
  · refine ⟨?_,hy⟩
    intro e he'
    by_contra hn
    obtain ⟨u,hu⟩ := (compare_iff (hs _ he') (ht _ he')).mp hn
    exact of_decide_eq_false (he (e,u) (mem_choices.mpr he')) hu
  · have he' := mem_choices.mp he.1
    have hu := of_decide_eq_true he.2
    exact ⟨⟨he',hu,(compare_iff (hs _ he') (ht _ he')).mpr ⟨u,hu⟩⟩,hy⟩

end Rank2.Forest.Secant
