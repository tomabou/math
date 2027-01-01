import FastLDMI.Blocking.Pipe.Tier.LiteAddresses

/-! Content-addressed views of immutable row pages. The auxiliary projection outside the ordinary set is never recopied on an in-band edit. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] {T₀ : Finset I}
variable {width depth : ℕ}

variable {s : Domain I} {l : List I}

structure Page (I K : Type) where
  data : I → K
  lit : Bool

namespace Page

def ofRow (H : Finset I) (x : I → K) : Page I K :=
  ⟨fun i => if i ∈ H then x i else 0,Lite.lit H x⟩

theorem access (h : i ∈ H) : (ofRow H x).data i = x i := if_pos h

theorem agree (h : ∀ i ∈ H, x i = y i) : ofRow H x = ofRow H y := by
  have l : Lite.lit H x = Lite.lit H y := by
    apply Bool.eq_iff_iff.mpr
    rw [lit_iff,lit_iff]
    exact ⟨fun ⟨i,u,v⟩ => ⟨i,u,(h i u) ▸ v⟩,fun ⟨i,u,v⟩ => ⟨i,u,(h i u).symm ▸ v⟩⟩
  simp only [ofRow,l]
  congr 1
  funext i
  split
  next e => exact h _ e
  rfl

/-- The list of addresses is already present. Two linear passes,
for data and support, use only entries with a supplied address. -/
def load (l : List I) (x : I → K) : Result (Page I K) :=
  let b := light l x
  let y := fun i => if i ∈ l.toFinset then x i else 0
  ⟨⟨y,b.value⟩,callWith 2+b.cost+produce 2+test1+
    l.length*(readNode 2+fetch1+fetch1+store1+pass1)⟩

theorem load_ok (o : Arms.Dag.Order I) (H : Finset I) (x : I → K) :
    (load (entries o H) x).value = ofRow H x ∧
      (load (entries o H) x).cost ≤ 32*(H.card+1) := by
  have h := light_use o H x
  simp only [load,ofRow,entries_set,h.1,entries_length]
  refine ⟨trivial,?_⟩
  have := h.2
  scalar_charges

end Page

structure Row (I K : Type) where
  base : (I → K)
  source : Bool
  pages : ℕ → Page I K

namespace Row

def ofRow (s : Domain I) (x : I → K) : Row I K :=
  ⟨erase s.ordinary x,lit s.sources x,fun k => Page.ofRow (s.tile k) x⟩

def read (s : Domain I) (r : Row I K) (i : I) :=
  if i ∈ s.ordinary then (r.pages (bandOf s.width i)).data i else r.base i

theorem read_ok (g : s.Valid) (x : I → K) : read s (ofRow s x) = x := by
  funext i
  unfold read
  split
  next h => exact Page.access (s.tile_of g h)
  next h => exact if_neg h

def bits (r : Row I K) : Report K := ⟨r.source,fun n => (r.pages n).lit⟩

theorem diagnose (g : s.Valid) (n : ℕ) (x : I → K) :
    ((((ofRow s x).bits.test n).value = false) ↔ spot o (s.remaining n) x = none) := by
  rw [no_spot,←Report.test_ok g]
  rfl

end Row

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

