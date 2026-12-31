import Rank2.UniformPre.Shape

/-! The square-product and elimination engines share one configuration.
Each call includes the shape-dependent plan emitted by the engine and
an additional allowance for setting up the fixed-size argument frame. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}

structure Ready (B : Config) (C : ℕ) (D s : ℝ) (N : ℕ) : Prop where
  positive : 0 < N
  products : UniformMM.Solves B C 1 1 1 s
  inverse : UniformElim.Solves B C D s

noncomputable def price (D s : ℝ) (N : ℕ) := 12 + ⌊D*(N : ℝ)^s⌋₊

def allowance (C N : ℕ) := C*N
def reserve (C N : ℕ) := C*(4*N)

def mm [DecidableEq K] (B : Config) (N : ℕ) (f : K → ℕ)
    (x : Array2 K n p) (y : Array2 K p q) : Run (Array2 K n q) :=
  tick 12 <| B.run N f x y

def ge [DecidableEq K] (B : Config) (N : ℕ) (f : K → ℕ) (x : Array2 K n p) :
    Run (ℕ × Array2 K p n) :=
  tick 12 <| UniformElim.run B N f x

theorem common {x : Array2 K n p} (ha : Small g b (graph x)) (hn : n ≤ N) (hp : p ≤ N) :
    ∃ d, Panel g d (vol N b) (graph x) := by
  obtain ⟨d,hd⟩ := Panel.common ha
  refine ⟨d,hd.mono ?_⟩
  simp only [Fintype.card_fin,vol]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hp)

variable {i : I ≃ Fin n} {j : J ≃ Fin p} {k : T ≃ Fin q}
    {A : Matrix I J K} {F : Matrix J T K}
    {x : Array2 K n p} {y : Array2 K p q} [DecidableEq K]

theorem Ready.mul [Fintype J] (e : Ready B C D s N) (hn : n ≤ N) (hp : p ≤ N) (hq : q ≤ N)
    (ha : Shows g b i j A x) (hf : Shows g c j k F y) :
    let d := prodH N (allowance C N) b c
    Post (mm B N (height g) x y) (price C s N) d (Shows g d i k (A*F)) := by
  obtain ⟨_,hx⟩ := common ha.raw hn hp
  obtain ⟨_,hy⟩ := common hf.raw hp hq
  have he : MM.side N 1=N := by simp [MM.side]
  have hr := e.products.run e.positive (he.symm ▸ hn) (he.symm ▸ hq) (he.symm ▸ hp) hx hy
  obtain ⟨hu,hw,hb,hl,_⟩ := hr
  have hs := Shows.of_raw i k (x:=(B.run N (height g) x y).val)
    (b:=vol N b+vol N c+C*N+2) (fun u v => hl.height_le u v)
  have hz := view_mul (x:=x) (y:=y) i j k hu
  rw [ha.eq,hf.eq] at hz
  rw [hz] at hs
  exact ⟨⟨hz, hs.low.mono (by unfold prodH allowance;omega)⟩,
    Nat.add_le_add_left (Nat.le_floor hw) 12,hb.trans (by unfold prodH allowance;omega)⟩

theorem Ready.solve [Fintype I] [Fintype J] (e : Ready B C D s N) (hn : n ≤ N) (hp : p ≤ N)
    (ha : Shows g b i j A x) :
    let d := solveH N (reserve C N) b
    Post (ge B N (height g) x) (price D s N) d
      (fun z => Elim.Pivot A z.1 (view j i z.2) ∧ Shows g d j i (view j i z.2) z.2) := by
  obtain ⟨hv,_,hw,hb,_⟩ := e.inverse.run e.positive hn hp ha.raw
  have hh := hv.small ha.raw (show Fintype.card (Fin n) ≤ N by simpa using hn)
  have hc := view_pivot i j hv
  rw [ha.eq] at hc
  exact ⟨⟨hc,(Shows.of_raw j i hh).mono (by unfold solveH;omega)⟩,
    Nat.add_le_add_left (Nat.le_floor hw) 12,hb.trans (by unfold solveH reserve;omega)⟩

theorem mm_same (B : Config) (N : ℕ) (x : Array2 K n p) (y : Array2 K p q) (f h : K → ℕ) :
    Same (mm B N f x y) (mm B N h x y) := by
  obtain ⟨hv,hw⟩ := UniformMM.run_same B N x y f h
  exact ⟨hv,congrArg (12+·) hw⟩

theorem ge_same (B : Config) (N : ℕ) (x : Array2 K n p) (f h : K → ℕ) :
    Same (ge B N f x) (ge B N h x) := by
  obtain ⟨hv,hw⟩ := UniformElim.run_same B N x f h
  exact ⟨hv,congrArg (12+·) hw⟩

end Rank2.UniformPre
