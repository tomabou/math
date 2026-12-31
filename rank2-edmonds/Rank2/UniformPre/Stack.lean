import Rank2.UniformPre.Arrays

/-! Make the three input matrices explicit. Each thin-factor read
includes decoding an index via the two intervals, selecting the
stored factor, then addressing both dimensions of that factor. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}

abbrev Stacked (K : Type) (n p m : ℕ) :=
  Array2 K n p × Array2 K n (track m) × Array2 K (track m) p

def readA (f : K → ℕ) (a : Data n p m K) (i : Fin n) (j : Fin p) : Run K :=
  let x := a.1 i j
  .step x 8 (f x)

def readU (f : K → ℕ) (a : Data n p m K) (i : Fin n) (j : Fin (track m)) : Run K :=
  let q := (stripe m).symm j
  let x := a.2.1 q.1 i q.2
  .step x 24 (f x)

def readV (f : K → ℕ) (a : Data n p m K) (i : Fin (track m)) (j : Fin p) : Run K :=
  let q := (stripe m).symm i
  let x := a.2.2 q.1 q.2 j
  .step x 24 (f x)

def stack (f : K → ℕ) (a : Data n p m K) : Run (Stacked K n p m) :=
  pass (table (readA f a)) fun x =>
  pass (table (readU f a)) fun y =>
  pass (table (readV f a)) fun z =>
    .step (x,y,z) 6

def stackW (N : ℕ) := 3*area N + 18

structure LaidOut (g : Gauge K) (b : ℕ) (a : Data n p m K) (u : Stacked K n p m) : Prop where
  base : Shows g b (plain n) (plain p) (Pencil.base a) u.1
  col : Shows g b (plain n) (stripe m) (Pencil.u a) u.2.1
  row : Shows g b (stripe m) (plain p) (Pencil.v a) u.2.2

variable {a : Data n p m K}

theorem stack_ok (hN : 0 < N) (hn : n ≤ N) (hp : p ≤ N) (hm : track m ≤ N)
    (ha : Pencil.InputBound g b a) :
    Post (stack (height g) a) (stackW N) b (LaidOut g b a) := by
  have h₀ : Post (table (readA (height g) a)) (area N) b
      (Shows g b (plain n) (plain p) (Pencil.base a)) := by
    apply Post.mono _ (table_bound hN hn hp (show 8 ≤ 75 by decide)) le_rfl
    exact table_ok fun i j => ⟨⟨rfl,ha.1 i j⟩,le_rfl,ha.1 i j⟩
  have h₁ : Post (table (readU (height g) a)) (area N) b
      (Shows g b (plain n) (stripe m) (Pencil.u a)) := by
    apply Post.mono _ (table_bound hN hn hm (show 24 ≤ 75 by decide)) le_rfl
    exact table_ok fun i j =>
      let h := ha.2.1 i ((stripe m).symm j)
      ⟨⟨rfl,h⟩,le_rfl,h⟩
  have h₂ : Post (table (readV (height g) a)) (area N) b
      (Shows g b (stripe m) (plain p) (Pencil.v a)) := by
    apply Post.mono _ (table_bound hN hm hp (show 24 ≤ 75 by decide)) le_rfl
    exact table_ok fun i j =>
      let h := ha.2.2 ((stripe m).symm i) j
      ⟨⟨rfl,h⟩,le_rfl,h⟩
  unfold stack
  apply Post.mono (w:=area N+4+(area N+4+(area N+4+6))) (b:=max b (max b (max b 0)))
    _ (by unfold stackW;omega) (by omega)
  apply h₀.pass
  intro x hx
  apply h₁.pass
  intro y hy
  apply h₂.pass
  intro z hz
  exact ⟨⟨hx,hy,hz⟩,le_rfl,le_rfl⟩

omit [Field K] in
theorem stack_same (a : Data n p m K) (f f' : K → ℕ) : Same (stack f a) (stack f' a) := by
  unfold stack
  apply Same.pass (table_same _)
  · intro x
    apply Same.pass (table_same _)
    · intro y
      apply Same.pass (table_same _)
      · intro z
        exact Same.refl _
      intro i j
      exact ⟨rfl,rfl⟩
    intro i j
    exact ⟨rfl,rfl⟩
  intro i j
  exact ⟨rfl,rfl⟩

end Rank2.UniformPre
