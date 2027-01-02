import NR15.Flag.MixTwo
import NR15.Flag.LaceStep
/-! Colour permanence at reused addresses identifies the two
views of a closed or active arm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {P P' Q Q' R R' : Reg F N} {a b b₁ : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}

open Ordered Bundle Weave Crossing
variable {s : Fin N → ℤ} {uid : Fin N → ℕ} {Z : Beam.Surface F N}
    {d : Mem (Pulse.Event F)} {X : Mem Bundle.Packet} {z w w₀ : Mem ℕ}
    {Y : Lace.Vectors F N}


def permanent (X : Mem Bundle.Packet) (n : ℕ) :=
  ∀ i < n, support (X i) true ∩ support (X (i+1)) false ⊆ support (X (i+1)) true

theorem all_wanted {X : Bundle.Packet} : support X c ⊆ support X false := by
  intro i e
  obtain ⟨j,h,_,g⟩ := mem_pool.mp e
  exact mem_pool.mpr ⟨_,h,.inl rfl,g⟩

theorem recolor (p : permanent X n) (h : i < n)
    (v : Weave.Last X true t i j) : Weave.Last X false t i j := by
  rcases v with ⟨e,v⟩|⟨e,v⟩
  · exact .inl ⟨e,all_wanted v⟩
  exact .inr ⟨e,all_wanted v.1,fun m => v.2 (p i h ⟨v.1,m⟩)⟩

theorem archive_same (p : permanent X n) (a : Track d true n X z w)
    (b : Track d false n X z w₀) (l : t ≤ n) (m : j ∈ saved X c t) :
    archive X c Y t j = archive X false Y t j := by
  cases c
  · rfl
  obtain ⟨i,q,_⟩ := a.final_at l m
  have r : Weave.Last X false t i j := by
    rcases q with ⟨e,y⟩|⟨e,y⟩
    · exact .inl ⟨e,all_wanted y⟩
    exact recolor p (e.trans_le l) (.inr ⟨e,y⟩)
  rw [a.archived l q,b.archived l r]

def cabinet (X : Mem Bundle.Packet) (Y : Lace.Vectors F N) (t : ℕ) : Reg F N :=
  fun c i v => i ∈ saved X c t ∧ archive X c Y t i = v

def physical (s : Fin N → ℤ) (uid : Fin N → ℕ) (Z : Beam.Surface F N) : Reg F N :=
  fun c i v => ∃ q ∈ Z.dom, uid q = i ∧ Beam.want s c q ∧ Z.atRow q = v

def consistent (P : Reg F N) :=
  ∀ c e i v u, P c i v → P e i u → v = u

theorem Records.indexed (x : Records a P) (v : consistent P) : Indexed a P := by
  refine ⟨x,?_⟩
  intro c i u p e h
  obtain ⟨w,k⟩ := (x e i).mp h
  exact (v _ _ _ _ _ k p) ▸ k

theorem cabinet_consistent (p : permanent X n) (a : Track d true n X z w)
    (b : Track d false n X z w₀) (l : t ≤ n) : consistent (cabinet X Y t) := by
  rintro c e i _ _ ⟨v,rfl⟩ ⟨u,rfl⟩
  rw [archive_same p a b l v,archive_same p a b l u]

theorem physical_consistent (a : Function.Injective uid) : consistent (physical s uid Z) := by
  rintro c e i _ _ ⟨q,_,v,_,rfl⟩ ⟨l,_,u,_,rfl⟩
  rw [a (v.trans u.symm)]

end NR15.Flag.Aux.Mix
