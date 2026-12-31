import Rank2.UniformForest.BalancedRead

set_option autoImplicit false
namespace Rank2.UniformForest.Balanced
open Forest Forest.Vault Online

variable {I R : Type} {L G : I → Type} {V : I → Wire}
    {A : Wire} {l : List I} {view : R → I} {γ : ∀ i, G i → L i}
    {f : ∀ i, Flow A (fun _ : L i => V i)}
    {c b n h : ℕ}

open OnlineLocal

theorem depth (m : ℕ) : (Layers.binary (m+1)).val+1 = levels m := by
  rw [levels,Rank2.width,Nat.add_comm 1 m]
  exact congrArg (·+1) (Layers.binary_ok _).1

theorem levels_pos (m : ℕ) : 1 ≤ levels m := Nat.succ_pos _

theorem levels_mono {m n : ℕ} (hm : m ≤ n) : levels m ≤ levels n :=
  Nat.succ_le_succ (Nat.log_mono_right (Nat.add_le_add_left hm 1))

theorem binary_pay (m : ℕ) :
    (Layers.binary (m+1)).work + 128*levels m + 32 ≤ 16384*levels m := by
  have hs := (Layers.binary_ok (m+1)).2.work
  have hl : Sparse.levels (m+1) ≤ levels m+1 := by
    have h : m+1+1 ≤ 2*(m+1) := by omega
    have hy := Nat.log_mono_right (b:=2) h
    rw [Nat.mul_comm 2,Nat.log_mul_base (by decide) (by omega)] at hy
    unfold Sparse.levels levels Rank2.width
    rw [Nat.add_comm 1 m]
    omega
  have := levels_pos m
  unfold price at *
  omega

theorem replaceTime {K : Type} {N : ℕ} {B : Wire}
    {t : Run (Storage B K)} {r : Run (B K)}
    (e : Sim N c (b+1) B t r) {u : ℕ} (hu : u ≤ 16384*b) :
    Sim N c (2*b+1) B ⟨t.val,t.work+u,t.peak⟩ r := by
  refine ⟨e.rep,e.peak,?_⟩
  have hp := e.paid
  unfold Credit at *
  dsimp only
  have hx := hu.trans (Nat.mul_le_mul_right b (rate_large (N+r.work)))
  rw [Nat.mul_comm _ b] at hx
  rw [show c*r.work+(2*b+1) = c*r.work+(b+1)+b by omega,Nat.add_mul]
  exact Nat.add_le_add hp hx

@[macro_inline] def flat {B : Wire} {p : Code A B} (e : EC p c (b+1))
    (u : ℕ) (hu : u ≤ 16384*b) : EC p c (2*b+1) where
  run h x := let t := e.run h x; ⟨t.val,t.work+u,t.peak⟩
  ok h _ _ hx := replaceTime (e.ok h hx) hu
  same h g x := ⟨(e.same h g x).1,congrArg (·+u) (e.same h g x).2⟩

@[macro_inline] def read (d : Layout view l) (v : Box view γ l) (r : R)
    (hr : view r ∈ l) (hn : l.length ≤ n) :
    EC ((v.value A V).get _ hr).2 c (2*levels n+1) := by
  let s := Slice.full d
  let t := Layers.binary (s.size+1)
  have hs : t.val+1 = levels l.length := (depth s.size).trans (congrArg levels s.length)
  let P := fun h => Reader A V view r c h l
  have e := Eq.mp (congrArg P hs) (access A V r c (t.val+1)) s (levels_bound _) hr
  exact (flat e (t.work+128*(t.val+1)+32) (by rw [hs,←s.length];exact binary_pay _)).pad
    (by have := levels_mono hn;omega)
end Rank2.UniformForest.Balanced
