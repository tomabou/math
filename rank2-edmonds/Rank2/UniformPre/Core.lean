import Rank2.UniformPre.Row

/-! Three selected inverses and seven products. The same numerical
buffers satisfy the rank identity over every field extension. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}
open Compress
open Pencil (base u v)
variable {a : Data n p m K} {x : Stacked K n p m}
    {P : Array2 K p n} [DecidableEq K]

structure Storage (K : Type) (m : ℕ) where
  first : Square K m
  second : Square K m
  third : Square K m

def decoded (x : Storage K m) : Basic m K :=
  ⟨view (stripe m) (stripe m) x.first,view (stripe m) (stripe m) x.second,
   view (stripe m) (stripe m) x.third⟩

def compress (B : Config) (N : ℕ) (f : K → ℕ) (a : Data n p m K) :
    Run (ℕ × Storage K m) :=
  pass (stack f a) fun x =>
  pass (ge B N f x.1) fun piv =>
  pass (column B N f x piv.2) fun d =>
  pass (row B N f x piv.2) fun e =>
  pass (mm B N f x.2.2 d.2) fun z =>
    .step (piv.1,⟨d.1,e,z⟩) 9

def compressW (N w t : ℕ) :=
  stackW N+4+(t+4+(columnW N w t+4+(rowW N w t+4+(w+4+9))))

structure Reduction (g : Gauge K) (h : ℕ) (a : Data n p m K) (z : ℕ × Storage K m) : Prop where
  baseRank : (base a).rank=z.1
  universal : Universal (base a) (u a) (v a) z.1 (decoded z.2)
  short : (decoded z.2).Small g h

theorem Ready.compress_ok (e : Ready B C D s N)
    (hn : n ≤ N) (hp : p ≤ N) (hm : track m ≤ N) (ha : Pencil.InputBound g b a) :
    let H := allowance C N
    let G := reserve C N
    let h := prepareH N H G b
    Post (compress B N (height g) a) (compressW N (price C s N) (price D s N))
      h (Reduction g h a) := by
  let H := allowance C N
  let G := reserve C N
  let h := prepareH N H G b
  have h₁ : solveH N G b ≤ h := by unfold h prepareH;omega
  have h₂ : columnH N H G b ≤ h := by unfold h prepareH columnH;omega
  have h₃ : rowH N H G b ≤ h := by unfold h prepareH rowH;omega
  have h₄ : prodH N H b (prodH N H (solveH N G b) b) ≤ h := by unfold h prepareH;omega
  dsimp only [compress,compressW]
  apply link (stack_ok e.positive hn hp hm ha)
    ((show b ≤ solveH N G b by unfold solveH;omega).trans h₁)
  intro x hx
  apply link (e.solve hn hp hx.base) h₁
  rintro qp ⟨hP,hp'⟩
  apply link (e.column_ok hn hp hm hx hp') h₂
  rintro d ⟨_,_,hQ,hd,hpu⟩
  apply link (e.row_ok hn hp hm hx hp') h₃
  rintro v ⟨_,_,hW,hv⟩
  apply link (e.mul hm hp hm hx.row hpu) h₄
  intro z hz
  refine ⟨⟨hP.rank,?_,?_⟩,le_rfl,Nat.zero_le _⟩
  · have ht := Compress.universal hP hQ hW
    change Universal _ _ _ qp.1 (decoded ⟨d.1,v,z⟩)
    unfold decoded
    rw [hd.eq,hv.eq,hz.eq]
    exact ht
  change Compress.Core.Small (decoded ⟨d.1,v,z⟩) g h
  unfold decoded
  rw [hd.eq,hv.eq,hz.eq]
  exact ⟨hd.low.mono h₂,hv.low.mono h₃,hz.low.mono h₄⟩

theorem compress_same (B : Config) (N : ℕ) (f h : K → ℕ) (a : Data n p m K) :
    Same (compress B N f a) (compress B N h a) := by
  unfold compress
  apply (stack_same ..).pass
  intro x
  apply (ge_same ..).pass
  intro piv
  apply (column_same ..).pass
  intro d
  apply (row_same ..).pass
  intro e
  apply (mm_same ..).pass
  exact fun _ => Same.refl _

end Rank2.UniformPre
