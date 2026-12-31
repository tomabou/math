import Rank2.HeightLang.Test

/-!
# Finite lists for integral expressions of bounded weight

Each output node can have either sign. This collapses arbitrary runs of
negations to a single sign. Multiplication by a weight-zero factor needs
no multiplication node, since that factor evaluates to zero or a sign.
All other binary nodes reduce the weight bound by at least one on each
side. The lists depend only on the number of input coordinates and
the weight bound, uniformly across fields.
-/
set_option autoImplicit false
namespace Rank2.Synth.FiniteHeight

def signed (l : List Tm) := l.flatMap fun t => [t,.neg t]

def pairs (l : List Tm) (b : ℕ) : List Tm :=
  l.flatMap fun s => l.flatMap fun t =>
    if s.weight+t.weight ≤ b then [.add s t,.mul s t]
    else [.add s t]

def layer (d : ℕ) : ℕ → List Tm
  | 0 => [.zero,.one]
  | b+1 =>
    [.zero,.one] ++ (List.range d).map Tm.var ++ pairs (signed (layer d b)) (b+1)

def terms (d b : ℕ) := signed (layer d b)

variable {d b w : ℕ} {s t : Tm} {l : List Tm}

theorem mem_signed : s ∈ signed l ↔ ∃ t ∈ l, s = t ∨ s = .neg t := by
  simp [signed]

theorem mem_terms (h : t ∈ layer d b) : t ∈ terms d b :=
  mem_signed.mpr ⟨t,h,Or.inl rfl⟩

theorem zero_mem (d b : ℕ) : .zero ∈ terms d b := by
  apply mem_terms
  cases b <;> simp [layer]

theorem one_mem (d b : ℕ) : .one ∈ terms d b := by
  apply mem_terms
  cases b <;> simp [layer]

theorem var_mem {i : ℕ} (hi : i < d) (hb : 1 ≤ b) : .var i ∈ terms d b := by
  apply mem_terms
  cases b with
  | zero => omega
  | succ b => simp [layer,hi]

theorem pair_mem (h : s ∈ pairs (terms d b) (b+1)) : s ∈ terms d (b+1) :=
  mem_terms (List.mem_append_right _ h)

theorem add_mem (hs : s ∈ terms d b) (ht : t ∈ terms d b) :
    .add s t ∈ terms d (b+1) := by
  apply pair_mem
  refine List.mem_flatMap.mpr ⟨s,hs,List.mem_flatMap.mpr ⟨t,ht,?_⟩⟩
  split <;> simp

theorem mul_mem (hs : s ∈ terms d b) (ht : t ∈ terms d b)
    (hb : s.weight+t.weight ≤ b+1) :
    .mul s t ∈ terms d (b+1) := by
  apply pair_mem
  refine List.mem_flatMap.mpr ⟨s,hs,List.mem_flatMap.mpr ⟨t,ht,?_⟩⟩
  simp [hb]

end Rank2.Synth.FiniteHeight
