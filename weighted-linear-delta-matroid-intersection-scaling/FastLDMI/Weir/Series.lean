import FastLDMI.Weir.Make

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Weir
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j : U} {x y : U → K} {g f : V → K} {v : V} {s t d a : Finset V}
    {A X Y : Site V K} {c N b n b' n' : ℕ} {z : Bool} {p : V}
    {C : Context U V K} {L M : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K} {T W : Folio U V K}
    {J : List U} {r : Record U K}

variable {w : Bridge C s f A t z} {j₀ : Tail C f A t a}
    {h : Correct C A L} {k : Correct C (full t f p) M}

variable {v₀ : Axis V} {o : Option (Pull V)} {w₁ : Carries C A L T c (v₀.len+1) b n}
  {w₂ : Carries C (full t f p) M W c (v₀.len+1) b' n'}
  {ch : 100 ≤ c} {bh : 1 ≤ b} {nh : 1 ≤ n}

variable {v₁ : Draw a (c*b'*(v₀.len+1)) o}

variable {room : Fintype.card U ≤ v₀.len}
    {pins : TJ.Sparse C.hub C.form s C.dummy C.mate}
    {wn : n' ≤ 10*(v₀.len+1)}


abbrev Flag (V K : Type) := Site V K → Pulse Bool
abbrev Method (U V K : Type) := Site V K → Bool → Pulse (Folio U V K)

def initial (U V K : Type) [Field K] : Pulse (Folio U V K) := do
  let u ← Pulse.ref []
  let v ← Pulse.ref []
  Lagoon.pack u v (fun _ => Pulse.join [] 0) (fun _ => Pulse.ref none)

def compile (d : Axis V) (B : Matrix V V K) (D : Flag V K) (G : Method U V K) :
    List (Site V K) → Pulse (Folio U V K)
  | [] => do
    let _ ← Pulse.ref false
    initial U V K
  | A::P => do
    let _ ← Pulse.ref true
    let X ← Pulse.ref A
    let _ ← Pulse.ref P
    let z ← D X
    let u ← G X z
    let v ← compile d B D G P
    Weir.join d z B X u v

variable {D : Flag V K} {G : Method U V K} {P₀ : List (Site V K)}
    {b₀ n₀ : Site V K → ℕ}

def charge (b₀ : Site V K → ℕ) : List (Site V K) → ℕ
  | [] => 1
  | A::P => amount (b₀ A) (charge b₀ P)

def count (n₀ : Site V K → ℕ) : List (Site V K) → ℕ
  | [] => 1
  | A::P => queries (n₀ A) (count n₀ P)

include ch

theorem base (p : V) (d : ∀ i ∈ s, f i = 0) :
    Provided C (full s f p) (compile v₀ C.form D G []) c (v₀.len+1)
      (charge b₀ []) (count n₀ []) := by
  rw [compile,charge,count]
  refine ⟨empty U V K,⟨empty_correct _ d,by simp [empty,special],rfl,.nil,?_,?_⟩,?_⟩
  · intro x
    exact ⟨⟨rfl,by simp [empty]⟩,show 1+1+2 ≤ c*1 by omega⟩
  · intro g _ 
    exact ⟨fun q => q.nonzero d,show 1 ≤ c*1 by omega⟩
  simp only [empty,initial,Lagoon.pack,Pulse.join,Pulse.bind_time,Pulse.ref_time,
    List.length_nil,add_zero,mul_one,mul_add]
  omega


end
end FastLDMI.Weir
