import FastLDMI.Global.Spiral.Templates
import FastLDMI.Global.Spiral.Engine
import FastLDMI.Global.Spiral.Source
import FastLDMI.Global.Cache.Supply
import FastLDMI.Platter.Uniform
import FastLDMI.Window.Convoy.Supply

/-! # Fixed kernels and the two root procedures -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Label m i}

open Finder Cache.SizePlan


/-- This is the entire parameter list used to specialize the family.
The field is a parameter of its execution, never of the compiler. -/
structure Blueprint (ε : ℝ) where
  q : Arithmetic ε
  menu : MM.Bank
  ordinary : Compressed.Catalog
  tied : Tied.Compiler
  constant : ℝ
  certified : Compressed.Uniform ordinary constant ε

/-- The price functions are never inspected by a runtime computation. -/
structure Bounds (z : Blueprint ε) where
  product : ℕ → ℕ
  service : ℕ → ℕ
  lift : ℕ → ℕ
  pivot : ℕ → ℕ
  energy : ℕ → ℕ
  grid : Series product ε
  tie : Series service ε
  travel : Series lift ε
  rise : Series pivot ε
  funds : Series energy ε
  grid_ok : ∀ N, Platter.Grid.Program z.menu N (product N)
  tie_ok : ∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
      (ι : V ≃ Fin (Fintype.card V)) (N hstar c : ℕ), 0 < N → Fintype.card V ≤ N →
      ∀ s : Tied.Source K, s.Legal N hstar (pitch N) c →
      ∀ a, a ≤ hstar → a ≤ Fintype.card V →
        Tied.Verified (z.tied.task V K ι N s a) N (service N) c
  pivot_ok : ∀ (K : Type) [Field K] [DecidableEq K] (m i N u : ℕ) (data : Label m i)
      (h : Geometry m i N u data), ∃ e, e ≤ pivot N*N*data.M ∧
      Marked.Handles (Summit.positive z.q.kernels K m i N u data h) N data.M
        (largeLimit N) (energy N) e
  move_ok : ∀ (K : Type) [Field K] [DecidableEq K] (m i N u : ℕ) (data : Label m i)
      (h : Geometry m i N u data),
      let p := Gliding.Convoy.program z.q.kernels K m i N u data h
      Motion.Widths p data (List.finRange m) N u (lift N) ∧
      Motion.Travel p data (List.finRange m) N u (lift N)

theorem provide_for {T : Tied.Compiler → Prop} {R : Compressed.Catalog → Prop}
    (s : Tied.Supplies T) (r : Compressed.Supplies R) (h : 0 < ε) :
    ∃ z : Blueprint ε, T z.tied ∧ R z.ordinary ∧ Nonempty (Bounds z) := by
  obtain ⟨a,b,c,d,e,m⟩ := MM.matrix_kernels h
  let q : Arithmetic ε := ⟨a,b,c,d,e,m⟩
  obtain ⟨p,C,r₀,w⟩ := r ε h
  obtain ⟨B,f,u,v⟩ := Platter.Grid.available h
  obtain ⟨g,t₀,t,i,j⟩ := s ε h pitch pitch_profile (fun n _ => pitch_pos n)
  obtain ⟨l,k,y⟩ := Gliding.Convoy.valid q
  obtain ⟨r,u₀,w₀,z,o⟩ := Summit.valid q
  exact ⟨⟨q,B,p,g,C,w⟩,t₀,r₀,⟨⟨f,t,l,r,u₀,u,i,k,w₀,z,v,j,o,y⟩⟩⟩

theorem provide (s : Tied.Compiled) (r : Compressed.Available) (h : 0 < ε) :
    ∃ z : Blueprint ε, Nonempty (Bounds z) := by
  obtain ⟨z,_,_,w⟩ := provide_for (Tied.free s) (Compressed.free r) h
  exact ⟨z,w⟩

end
end FastLDMI.Global.Spiral
