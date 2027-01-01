import FastLDMI.Global.Sprint.Run

/-! # Reassembling numerical validity from the physical trace -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Sprint
open Numeric Distance Arbor Tier Polar Gliding Gliding.Canopy
noncomputable section
variable {T W I V K : Type} [Field K] [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq W] [DecidableEq I] [DecidableEq V]
  {B : Numeric.Tree T W} {P : Finset W} {S : Chart T I K}
  {U U' : Store (Axes T I) K} {D : MatrixD (Axes T I) W}
  {A G L : Square T I K} {x y : Store V K} {p : Motion.Decision V K}
  {m N n d j : ℕ} {k : ℤ} {R : V → Prop}
  {X Y H C : Matrix V V K} {M : Polar.Change V K} {Q : Arbor.Input V K}
  {a : Axis W} {v : Axis V} {ε γ : ℝ} {β : MM.Bank}

structure Ready (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W)
    (S : Chart T I K) (x : Store (Axes T I) K) (G : Square T I K) : Prop where
  sign : Matched S x.q
  normal : Tier.Normal (allRows T I) .empty All x
  made : ∃ L, Distance.Frame (twice B) S D x L ∧ G = Table.inBasis L (-(plant S).mat)

variable {H₁ : Square T I K} {E : MatrixD (Axes T I) W}
    {y₀ : Face T I K} {s : Pair (Axes T I) K}

theorem Ready.relabel (h : Ready B D S U G)
    (e : ∀ i j, j ∈ B.verts → E i j = D i j) : Ready B E S U G := by
  obtain ⟨a,b,L,r,u⟩ := h
  exact ⟨a,b,L,r.congr e,u⟩

theorem Ready.base (h : Ready B D y₀.chart U G) :
    Base B D y₀ U ∧ FullTable y₀ U G := by
  obtain ⟨a,b,L,r,u⟩ := h
  exact ⟨⟨⟨⟨_,r.forest⟩,a⟩,b,r.grid,r.placed⟩,L,r.forest,u⟩

theorem finalize (h : SetUp B S D U') (m : ℕ)
    (p : Tracks (allRows T I) (plant S) U 2 (U',G))
    (w : Reoriented (allRows T I) (plant S) U' G s) :
    Ready B D S s.1 s.2 ∧ Global.Shift m U s.1 2 := by
  obtain ⟨⟨_,o⟩,c⟩ := h
  obtain ⟨⟨L,t,e⟩,l,g⟩ := p
  obtain ⟨r,H,u,v⟩ := w
  have a := u.mirror
  have f := restore a t o.alt
  have p := placed a o.placed
  have q : Matched S s.1.q :=
    fun i z => (single_price a t (inl i) rfl).trans (c i z)
  have d := g.trans (u.shift univ)
  rw [Nat.cast_ofNat,add_zero] at d
  refine ⟨⟨q,r,H*L,⟨o.shape,o.alt,o.grid,f,p⟩,?_⟩,d.top m (by decide)⟩
  change G = _ at e
  rw [v,e,inBasis_mul]

end
end FastLDMI.Global.Sprint
