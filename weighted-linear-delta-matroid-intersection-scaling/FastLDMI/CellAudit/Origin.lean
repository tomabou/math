import FastLDMI.Global.Slate.Packet

/-! A finite tree of origins for every record of a dynamic cache. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Slate Global.Finder Global.Spoke
noncomputable section

variable {V W K : Type} [DecidableEq V] [DecidableEq W] [Field K]
  {σ : Solver K}

/-- The fixed solver is the only source of heavy subprograms. A composite
entry closes over a table of previously installed entries. -/
inductive Born (σ : Solver K) : Item V W K → Prop
  | leaf (v : Axis V) (q : V → ℤ) (h : V) :
      Born σ ⟨(newborn K v q h).val,none⟩
  | node (v : Axis V) (ω : Axis W) (p : Slate.Plan V W K)
      (D : List (W → K)) (u : V → Item V W K) (b : ∀ i, Born σ (u i)) :
      Born σ (Slate.save (Clay.accept (fin p.n) v ω (σ p.n) p.sheet D
        (fun i => (u i).cell)).val)

def Sound (σ : Solver K) (R : Register V W K) :=
  ∀ i n a, R i n = some a → Born σ a

def Supplied (σ : Solver K) (U : Type) [DecidableEq U] (Z : V → Cell V K) :=
  ∃ u : V → Item V U K, (∀ i, Born σ (u i)) ∧ Z = fun i => (u i).cell

variable {R : Register V W K}

theorem Sound.change (h : Sound σ R) (i : V) (n : ℕ) {t : Item V W K} (k : Born σ t) :
    Sound σ (Slate.change R i n (some t)) := by
  intro j m a e
  by_cases b : j = i
  · subst j
    by_cases d : m = n
    · subst m
      simp only [Slate.change,Function.update_self,Option.some.injEq] at e
      exact e ▸ k
    exact h i m a (by simpa only [Slate.change,Function.update_self,Function.update_of_ne d] using e)
  exact h j m a (by simpa only [Slate.change,Function.update_of_ne b] using e)

def selected (R : Register V W K) (f : Item V W K) (sizes : V → ℕ) (i : V) :=
  (R i (sizes i)).getD f

theorem Sound.load [Fintype V] (h : Sound σ R) (v : Axis V) (q : V → ℤ) (y : V) (sizes : V → ℕ) :
    Supplied σ W (Slate.load v q y sizes R).val := by
  let z : Item V W K := ⟨(newborn K v q y).val,none⟩
  refine ⟨selected R z sizes,?_,?_⟩
  · intro i
    rw [selected]
    cases e : R i (sizes i) with
    | none => exact Born.leaf _ _ _
    | some a => exact h _ _ a e
  funext i
  simp only [Slate.load,bind_val,tab_val,atHead,Pulse.read,find_val,selected]
  cases R i (sizes i) <;> rfl

end
end FastLDMI.CellAudit

/-! Both handles in a returned record come from the stated constructors, with the same solver. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Slate Global.Finder Global.Spoke
noncomputable section

variable {V W K : Type} [DecidableEq V] [DecidableEq W] [Field K]
  {σ : Solver K}

def Derived (σ : Solver K) (W : Type) [DecidableEq W] (z : Cell V K) :=
  (∃ i, z.matrix = instant V K ∧ z.support = writeLeaf i) ∨
  ∃ (v : Axis V) (p : Slate.Plan V W K) (Z : V → Cell V K) (D : List (W → K)),
    Supplied σ W Z ∧
    let a := Slate.fin p.n
    let w := p.sheet
    let t := (Clay.consult a v w (σ p.n) Z D).val
    let P := (Press.fast a w.k t.slots t.rates w.len t.device t.probe).val
    z.matrix = bundle a w.e w.k (Spoke.gather a w.e w.φ).val P w.sons
      (project v Z Cell.matrix).val ∧
    z.support = harvest a w.e w.ind t.device.lookup w.x.m (project v Z Cell.support).val

theorem Born.handles {x : Item V W K} (h : Born σ x) : Derived σ W x.cell := by
  cases h with
  | leaf v q i => exact Or.inl ⟨i,rfl,rfl⟩
  | node v ω p D u b =>
    exact Or.inr ⟨v,p,(fun i => (u i).cell),D,⟨u,b,rfl⟩,rfl,rfl⟩

theorem Supplied.handles {Z : V → Cell V K} (h : Supplied σ W Z) (i : V) :
    Derived σ W (Z i) := by
  obtain ⟨u,b,rfl⟩ := h
  exact (b i).handles

end
end FastLDMI.CellAudit
