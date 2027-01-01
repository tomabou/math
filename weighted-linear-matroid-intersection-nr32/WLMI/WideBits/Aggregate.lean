import WLMI.WideBits.Greedy

/-! # Masked tensor sums through the actual tiled multiplication -/
noncomputable section
namespace WLMI.WideBits
open WLMI.Twin (tree Value Link base vec same inputLink inputValue asSum)
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.PivotBits WLMI.PivotBits.TraceCheck
open WLMI.ProductBits.Ordinary
variable {b r n h m g k : ℕ} {x : V} {a : Twin.Tree}

theorem feed_table {u : Fin h → V}
    (ht : ∀ i : Fin h, Feeds k a (.prod x (.nat i.val)) (u i)) :
    Feeds k (.table h a) x (.array u) := by
  refine ⟨table (fun i => (ht i).safe),?_⟩
  unfold out
  rw [observe,result_bind,Journal.erase_fill,Model.Log.eval_fill]
  simp only [Journal.erase,Model.Log.eval,Model.tableRun]
  exact congrArg Value.array (funext fun i => (ht i).eq)

theorem summed (x : Input ℚ r n) (E : Fin h → Fin m → Fin n) (w : Fin m → Bool)
    (hd : Table rational (Matrix.of x.1) b) (hf : Table rational (Matrix.of x.2.1) b) :
    Table rational (vectors (fun j => Reduce.aggregate x (E j) w)) (b+b+m) := by
  obtain ⟨p,hp,cp,ep⟩ := hd
  obtain ⟨q,hq,cq,eq⟩ := hf
  refine ⟨p*q,mul_ne_zero hp hq,rational.mono (Nat.le_add_right (b+b) m) (rational.times cp cq),
    fun i j => ?_⟩
  simp only [vectors,Matrix.of_apply,Reduce.aggregate,Finset.sum_apply,Finset.mul_sum]
  rw [show b+b+m = b+b+(Finset.univ : Finset (Fin m)).card by simp]
  refine rational.sum_bound Finset.univ (b:=b+b) ?_
  intro t _
  cases w t with
  | false =>
    simp only [Bool.false_eq_true,ite_false,Pi.zero_apply,mul_zero]
    exact rational.zero _
  | true =>
    simp only [ite_true,Reduce.tensor]
    rw [mul_mul_mul_comm]
    exact rational.times (ep _ _) (eq _ _)

abbrev ord (n m : ℕ) : Link (Fin m → Fin n) (Fin m → Fin n) := vec (Fin m) same
abbrev mask (m : ℕ) : Link (Fin m → Bool) (Fin m → Bool) := vec (Fin m) same
abbrev group (r n m : ℕ) := Twin.pair (inputLink ℚ r n) (Twin.pair (ord n m) (mask m))
abbrev pass (r n h m : ℕ) := Twin.pair (inputLink ℚ r n)
  (Twin.pair (vec (Fin h) (ord n m)) (mask m))

theorem aggregate (F : MM.Square) (hr : 0 < r) (hg : 0 < g)
    (z : Reduce.Group ℚ r n (g*r)) (hf : Table rational (Matrix.of z.1.2.1) b) :
    Feeds (fee F.rule r b) (tree (Reduce.aggregateCode (K:=ℚ) (n:=n) F hr hg).program)
      ((group r n (g*r)).repr z)
      ((vector (r*r)).repr (Reduce.aggregate z.1 z.2.1 z.2.2)) := by
  refine ⟨?_,TraceCheck.repr (p:=Reduce.aggregateCode F hr hg)
    (Twin.Proofs.WLMI.Reduce.aggregateCode (base (@Eq ℚ)) F hr hg) z⟩
  apply seq
  · apply table; intro i
    let X := Reduce.columns z.1.1 z.2.1 z.2.2 i
    let Y := Reduce.transposed z.1.2.1 z.2.1 i
    have hy : Table rational (Matrix.of Y) b :=
      (hf.select (fun j => z.2.1 (finProdFinEquiv (i,j)))).transpose
    apply Feeds.use (inputs X Y)
    · exact Feeds.plain rfl (TraceCheck.repr (p:=Reduce.tileCode)
        (Twin.Proofs.WLMI.Reduce.tileCode (base (@Eq ℚ))) (z,i))
    · exact square_one F hr le_rfl le_rfl le_rfl (.inr hy)
  · exact free rfl

end WLMI.WideBits
