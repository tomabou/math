import FastLDMI.Arms.DNS.Block
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Scalar row oracle interface for the implication algorithm

The execution uses only `Operations`. Its two functions will be
instantiated by the concrete tests on the segment index.
-/

abbrev Pulse (V : Type) := Measured (Seg V × Option (Pin V))

structure Operations (V : Type) where
  seed : V → Seg V → Pulse V
  compare : V → V → Seg V → Pulse V

variable {G : Gauge V} {P Q : Pin V} {l r : List V}
    {p q : Option V} {T : Seg V}
variable {D : Operations V} {xs : List V} {r₀ : Pulse V}


def Attached (h : V → V) (B : Matrix V V K) (G : Gauge V) (l : List V) : Option (Pin V) → Prop
  | none => G.closed l
  | some P => Block h B G l P

def Matched (B : Matrix V V K) (G : Gauge V) (l : List V) (p q : Option V) :
    Option (Pin V) → Prop
  | none => G.closed l
  | some P => Bridge B G l p q P

structure Paid (B : Matrix V V K) (G : Gauge V) (l : List V) (k : ℕ)
    (T : Seg V) (cost : ℕ) (p : Pulse V) : Prop where
  index : Index B l k G.space p.result.1
  time : p.time+reserve l k p.result.1 ≤ reserve l k T + cost

structure Supplies (h : V → V) (B : Matrix V V K) (G : Gauge V) (xs : List V)
    (k : ℕ) (D : Operations V) : Prop where
  proper : ∀ u, G.accept u → u ⊂ G.space
  seed : ∀ T, Index B xs k G.space T → ∀ i ∈ G.space,
    Paid B G xs k T G.cost (D.seed i T) ∧ Attached h B G [i] (D.seed i T).result.2
  compare : ∀ T, Index B xs k G.space T → ∀ i ∈ G.space, ∀ j ∈ G.space,
    G.eligible i → G.eligible j → G.forces i j → G.forces j i →
    Paid B G xs k T G.cost (D.compare i j T) ∧
    Matched B G [i,j] (some i) (some j) (D.compare i j T).result.2

omit [DecidableEq V] in
theorem Matched.relay {v : Option (Pin V)} (m : Matched B G [i,j] p q v)
    (g : G.together l) (a : i ∈ l) (b : j ∈ l) : Matched B G l p q v := by
  cases v with
  | none =>
    change G.closed [i,j] at m
    exact g.close a (m i List.mem_cons_self)
  | some P =>
    change Bridge B G [i,j] p q P at m
    refine ⟨?_,?_,m.left,m.right,m.width⟩
    · intro x e
      have y := m.allowed x e
      refine ⟨?_,y.2⟩
      rcases List.mem_cons.mp y.1 with rfl|z
      · exact a
      rw [List.mem_singleton.mp z]; exact b
    exact fun _ w => (m.tasks i List.mem_cons_self).relay (g _ w i a)

def pulseFee := steps [.read,.jump,.read,.jump,.read,.read,.jump,.read,.write,.write]

def Operations.bring (D : Operations V) (T : Seg V) : Option V → Option V → Pulse V
  | none,q => ⟨(T,some ⟨q,[]⟩),pulseFee⟩
  | p,none => ⟨(T,some ⟨p,[]⟩),pulseFee⟩
  | some i,some j =>
    let u := D.compare i j T
    ⟨u.result,u.time+pulseFee⟩

theorem Supplies.bring (g : Supplies h B G xs k D) (e : Index B xs k G.space T)
    (a : G.allowed l p) (b : G.allowed r q) (m : ∀ x ∈ l ++ r, x ∈ G.space)
    (f : G.together (l ++ r)) :
    Paid B G xs k T (G.cost+10) (D.bring T p q) ∧
    Matched B G (l ++ r) p q (D.bring T p q).result.2 := by
  cases p with
  | none =>
    refine ⟨⟨e,?_⟩,?_,?_,Projects.empty _ _ _,Projects.refl _ _ _,Nat.zero_le _⟩
    · simp only [Operations.bring,show pulseFee = 10 by rfl];omega
    · intro i h;obtain ⟨u,v⟩ := b i h; exact ⟨List.mem_append_right _ u,v⟩
    · intro i _ j w; contradiction
  | some i =>
    cases q with
    | none =>
      refine ⟨⟨e,?_⟩,?_,?_,Projects.refl _ _ _,Projects.empty _ _ _,Nat.zero_le _⟩
      · simp only [Operations.bring,show pulseFee = 10 by rfl];omega
      · intro i h;obtain ⟨u,v⟩ := a i h; exact ⟨List.mem_append_left _ u,v⟩
      · intro i _ j w; contradiction
    | some j =>
      obtain ⟨x,y⟩ := a i rfl
      obtain ⟨u,v⟩ := b j rfl
      have w := List.mem_append_left r x
      have z := List.mem_append_right l u
      obtain ⟨t,p⟩ := g.compare T e _ (m _ w) _ (m _ z) y v (f _ w _ z) (f _ z _ w)
      refine ⟨⟨t.index,?_⟩,p.relay f w z⟩
      have h := t.time
      simp only [Operations.bring,show pulseFee = 10 by rfl]
      omega

end FastLDMI.Arms.DNS
