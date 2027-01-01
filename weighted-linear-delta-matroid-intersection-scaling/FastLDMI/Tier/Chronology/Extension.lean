import FastLDMI.Tier.Chronology.Append

/-! # Stability under a new exterior contact layer -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Chronology
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}

theorem localize (a : Merges g k) (w : Sectional.diagonal k X = A) :
    Sectional.diagonal g X = Sectional.diagonal g A := by
  ext i j
  by_cases h : g i = g j
  · rw [diagonal_in h,diagonal_in h,←w,diagonal_in (a h)]
  rw [diagonal_out h,diagonal_out h]

theorem Ledger.extend (d : Ledger s σ y X b₀ T G) (r : Sectional.diagonal G.m A = X) :
    Ledger s σ y A b₀ T G := by
  obtain ⟨w,o,a,c,u,m,t,z⟩ := d.history
  have good (i : ℕ) (h : i ≤ T.last.index) :
      Sectional.diagonal (w i).m A = Sectional.diagonal (w i).m X := by
    have j := m _ _ h le_rfl
    rw [a] at j
    exact localize (WeakPrice.Track.merge j) r
  refine ⟨d.last,d.leaves,w,o,a,?_,u,?_,t,z⟩
  · intro i h; rw [Prefix,good _ h];exact c i h
  intro i j h d
  rw [After,slab,Sectional.enter,good _ d,good _ (h.trans d)]
  exact m i j h d

def tick (g : V → V) (q : V → ℤ) (rows : V → V) (n : ℕ) : Moment V :=
  ⟨n,g,q,rows⟩

def base (l : List V) (m : V → V) (q : V → ℤ) : Agenda V :=
  let r := tick m q id 0
  ⟨r,l.map fun h => ⟨h,r⟩⟩

def seats (σ : V → V) := univ.filter (fun i => σ i = i)

def new (σ : V → V) (v : Axis V) (K : Type) [Field K] : Booklet V K :=
  ⟨1,v.indices.filter fun i => σ i = i,id⟩

theorem start (e : Clean σ y.m) (v : Axis V) (s : ℕ) :
    Ledger s σ y (0 : Matrix V V K) (new σ v K) (base v.indices y.m y.q)
      (origin (blank y)) := by
  let G := origin (blank y)
  have f : Between y.m (0 : Matrix V V K) := fun _ _ _ => rfl
  have u : Prefix (blank y) σ 0 G := WeakPrice.initial e f
  have a : Assigned σ (new σ v K) (tick y.m y.q id 0) G :=
    ⟨rfl,rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,by intro i k;simp [new,tick,k]⟩
  have d : Drift y.q G s := by
    refine ⟨?_,?_,by simp [G,origin]⟩
    · intro i j n
      exact (Respects.one y.q n).trans (le_add_of_nonneg_right (Int.ofNat_nonneg _))
    intro i j n
    change (1:Matrix V V K)⁻¹ i j ≠ 0 at n
    rw [inv_one] at n
    exact (Respects.one y.q n).trans (le_add_of_nonneg_right (Int.ofNat_nonneg _))
  refine ⟨a,?_,fun _ => G,rfl,rfl,fun _ _ => u,fun _ _ => d,
    fun _ _ _ _ => after_refl e d.unit _,?_,fun _ h => (Nat.not_succ_le_zero _ h).elim⟩
  · intro i
    refine ⟨⟨i,tick y.m y.q id 0⟩,List.mem_map.mpr ⟨i,?_,rfl⟩,rfl,rfl⟩
    exact v.contains i
  intro e h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨le_rfl,a⟩
end
end FastLDMI.Tier.Chronology
