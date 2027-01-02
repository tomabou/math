import NR53.Coalesce

/-! Coalescing all parallel cuts in quadratic time on the bit arrays. -/
set_option autoImplicit false
namespace NR53.Phase
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {m : I → ℕ} {t : I → TreeData} {T : I → ℝ}

theorem paid_reroute (h : Budget T)
    (rows : ∀ i, ((m i:ℝ)+1)*((t i).1+1:ℝ) ≤ T i)
    (cols : ∀ i, ((t i).1:ℝ)*((t i).1+1:ℝ) ≤ T i) :
    Paid F (fun i => (m i,t i)) (fun i => reroute (m i) (t i)) T := by
  let x := fun i => (m i,t i)
  have u := Fixed.var (F := F) (X := ℕ × TreeData)
  have z := Fixed.var (F := F) (X := ((ℕ × TreeData) × ℕ) × ℕ)
  have a := z.fst.fst.snd
  have b := a.snd.snd.fst.get z.snd
  have v := Fixed.by_test (z.fst.snd.lt z.fst.fst.fst)
    ((b.get z.fst.snd).xor (b.get (.num 0))) ((Fixed.num 0).lt (a.snd.snd.snd.get z.snd))
  have g : Paid F x (fun i => tags (m i) (t i)) T :=
    Refine.paid u.snd.fst (u.fst.inc (.num 1)) v x h
      (fun i => by simpa only [x,Nat.cast_add,Nat.cast_one] using rows i)
  have s := Paid.input (F := F) (a := x) (T := T)
  have l := Fixed.var (F := F) (X := TreeData × Mem ℕ)
  have j := Fixed.var (F := F) (X := ((TreeData × Mem ℕ) × ℕ) × ℕ)
  have cell := Fixed.by_test ((j.fst.fst.snd.get j.snd).eq j.fst.snd)
    (j.fst.fst.fst.snd.snd.snd.get j.snd) (.num 0)
  have lengths := (s.snd.pair g).seq
    (l.fst.fst.tableSum l.fst.fst cell _ h cols)
  exact s.snd.fst.pair (s.snd.snd.fst.pair (s.snd.snd.snd.fst.pair lengths))

end NR53.Phase

namespace NR53.Bundle
open Phase Elim
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {s : ℝ} {x : I → Bundle F}

def clean (x : Bundle F) : Bundle F := (x.1,x.2.1,reroute x.m x.2.2)
def sweep (x : Bundle F) := clean x.collect

theorem paid_sweep (d : Dense F s (fun i => (x i).m) (fun i => (x i).t))
    (small : ∀ i, (x i).k ≤ (x i).h) :
    Paid F x (fun i => (x i).sweep) (fun i => rate s (x i)) := by
  let y := fun i => (x i).collect
  have p := paid_collect d small
  have h := d.budget.grow (fun i => rate_mono (x i) d.gt.le)
  have a (i) : (y i).m+1 ≤ (x i).cap := by
    change (x i).r+(x i).k+(x i).k+1 ≤ (x i).cap
    have := small i; unfold cap Bundle.m; omega
  have b (i) : (y i).2.2.1+1 ≤ (x i).span := by
    change (x i).2.2.1+1 ≤ (x i).span
    unfold span; omega
  have c (i) : (y i).2.2.1 ≤ (x i).cap := by
    change (x i).2.2.1 ≤ (x i).cap
    unfold cap; omega
  have t := (p.thenFixed fixed_m h |>.pair p.snd.snd).seq
    (paid_reroute h
      (fun i => by simpa only [Nat.cast_add,Nat.cast_one] using
        (rate_box (x i) d.gt.le (a i) (b i)).2.2)
      (fun i => by simpa only [Nat.cast_add,Nat.cast_one] using
        (rate_box (x i) d.gt.le (c i) (b i)).2.2))
  exact p.fst.pair (p.snd.fst.pair t)

end NR53.Bundle
