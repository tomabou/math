import Rank2.UniformPre.Format

/-! Flattening changes only the row and column order. The shift
therefore holds simultaneously for all masks and all numeric points. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}
open Pencil Compress

noncomputable def numbering (m : ℕ) : Fin (4*m) ≃ Fin (Assembly.side m) :=
  (flatten m).symm.trans (Assembly.box m).symm

theorem rank_placed (R : Basic m K) (s : Support m) :
    Pencil.rank (placed R) s=Pencil.rank (Assembly.instanceOf R) s := by
  have he : symbolic (placed R) s=
      (symbolic (Assembly.instanceOf R) s).submatrix (numbering m) (numbering m) := by
    ext i j
    simp [symbolic,entry,placed,numbering,Assembly.instanceOf]
  unfold Pencil.rank fracRank
  rw [he,← Matrix.submatrix_map,Matrix.rank_submatrix]

theorem numeric_placed (R : Basic m K) (s : Support m) (t : Fin m → K) :
    numeric (placed R) s t=numeric (Assembly.instanceOf R) s t := by
  have he : atPoint (placed R) s t=
      (atPoint (Assembly.instanceOf R) s t).submatrix (numbering m) (numbering m) := by
    ext i j
    simp [atPoint,entry,placed,numbering,Assembly.instanceOf]
  unfold numeric
  rw [he,Matrix.rank_submatrix]

structure Shifted (a : Data n p m K) (z : ℕ × Reduced m K) : Prop where
  constant : (base a).rank=z.1
  rank : ∀ s : Support m, 2*m + Pencil.rank a s=z.1 + Pencil.rank z.2 s
  point : ∀ (s : Support m) (t : Fin m → K), 2*m + numeric a s t=z.1 + numeric z.2 s t

variable {a : Data n p m K} {z : ℕ × Reduced m K} {s₀ : Support m}

theorem Reduction.shifted {u : ℕ × Storage K m} (h : Reduction g b a u) :
    Shifted a (u.1,placed (decoded u.2)) := by
  refine ⟨h.baseRank,fun s => ?_,fun s t => ?_⟩
  · change _ = _ + Pencil.rank (placed (decoded u.2)) s
    rw [rank_placed]
    exact Assembly.shifted_rank h.universal s
  change _ = u.1 + numeric (placed (decoded u.2)) s t
  rw [numeric_placed,Assembly.numeric_eq,numeric,atPoint_formula]
  have ht := h.universal K (RingHom.id K) (scales (masked s t))
  simpa [Compress.Core.map,Compress.Core.value,Nat.mul_comm] using ht

theorem Shifted.recover (h : Shifted a z) (s : Support m) :
    z.1 + Pencil.rank z.2 s - 2*m = Pencil.rank a s := by
  have := h.rank s
  omega

theorem Shifted.first (h : Shifted a z) (hs : Pencil.First z.2 s₀) :
    Pencil.First a s₀ := by
  have ha := h.rank (Support.all m)
  refine ⟨?_,fun i hi => ?_⟩
  · have := h.rank s₀
    have := hs.1
    omega
  have := h.rank (Support.front s₀ i)
  have := hs.2 i hi
  omega

theorem Shifted.optimal (h : Shifted a z) (hs : Pencil.Optimal z.2 s₀) :
    Pencil.Optimal a s₀ := by
  have ha := h.rank (Support.all m)
  refine ⟨?_,fun i hi => ?_⟩
  · have := h.rank s₀
    have := hs.1
    omega
  have := h.rank (Support.drop s₀ i)
  have := hs.2 i hi
  omega

end Rank2.UniformPre
