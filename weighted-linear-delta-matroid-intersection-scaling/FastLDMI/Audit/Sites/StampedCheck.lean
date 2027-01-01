import FastLDMI.Audit.Sites.StampedFresh
import FastLDMI.Audit.Sites.Split

/-!
A normalized site retains the exact dictionary on both branches. Its
column scan queries the length and inverse arrays, then runs the
charged inner loop. No membership test traverses the zone.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Sparse
variable [DecidableEq K] {l : List V} {D : Finset V}
    {P : List (Card V K)} {X : Card V K}

def probe (B : Matrix V V K) (X : Card V K) (j : V) :=
  let b := quick X.keys j
  let t := Audit.Scan.inner B X.label.site j X.keys.rows
  (⟨(!b.result) && t.result,b.time + steps [.jump] + t.time⟩ : Measured Bool)

theorem probe_exact (v : Indexed X.keys) (B : Matrix V V K) (j : V) :
    probe B X j = Audit.Scan.column B X.label.site X.keys.rows j := by
  rw [probe,v.quick_at,Audit.Scan.column]
  simp [Label.site,Card.label,steps]

def sweep (B : Matrix V V K) (X : Card V K) : List V → Measured Bool
  | [] => ⟨false,0⟩
  | j :: t =>
    let y := probe B X j
    let w := sweep B X t
    ⟨y.result || w.result,steps [.read,.read,.jump,.write,.write] + y.time + w.time⟩

theorem sweep_exact (v : Indexed X.keys) (B : Matrix V V K) (l : List V) :
    sweep B X l = Audit.Scan.outer B X.label.site X.keys.rows l := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [sweep,probe_exact v,ih,Audit.Scan.outer]

def normalizeCard (B : Matrix V V K) (l : List V) (D : Finset V) (X : Card V K) :=
  let t := sweep B X l
  let y := substitute D X.label
  let r := if t.result then X else ⟨X.keys,y.result.pivot,y.result.normal⟩
  (⟨r,steps [.read,.read,.write,.write]+t.time+y.time+steps [.read,.read,.jump,.write]⟩ :
    Measured (Card V K))

theorem normalizeCard_exact (v : Indexed X.keys) (B : Matrix V V K) (l : List V) (D : Finset V) :
    let t := normalizeCard B l D X
    t.result.keys = X.keys ∧ t.result.label = (normalize B l D X.label).result ∧
      t.time = (normalize B l D X.label).time := by
  simp only [normalizeCard,sweep_exact v,normalize,Card.label]
  split <;> exact ⟨rfl,rfl,trivial⟩

def cleanCards (B : Matrix V V K) (l : List V) (D : Finset V) :
    List (Card V K) → Measured (List (Card V K))
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | X::P =>
    let v := normalizeCard B l D X
    let r := cleanCards B l D P
    ⟨v.result::r.result,steps [.read,.jump,.read,.write,.write,.write]+v.time+r.time⟩

theorem cleanCards_exact (v : Cards P) (B : Matrix V V K) (l : List V) (D : Finset V) :
    let t := cleanCards B l D P
    Cards t.result ∧ labels t.result = (clean B l D (labels P)).result ∧
      t.time = (clean B l D (labels P)).time := by
  induction P with
  | nil => exact ⟨by simp [Cards,cleanCards],rfl,rfl⟩
  | cons X P ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp v
    obtain ⟨i,j,k⟩ := normalizeCard_exact a B l D
    obtain ⟨y,e,u⟩ := ih b
    simp only [cleanCards,Cards,List.forall_mem_cons,i,labels,List.map_cons,
      clean,j,k] at e u ⊢
    exact ⟨⟨a,y⟩,congrArg (List.cons _) e,congrArg (_+·) u⟩

end FastLDMI.Audit.Sites
