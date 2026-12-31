import NR53.DelayFlow

/-! 読取りの追加料金を引き上げても、実行結果と予算の適否は変わらない。
費用の比較では、局所配列を通じて倍率が繰り返し掛からないことも確認する。 -/
set_option autoImplicit false
namespace NR53.Flow

private def Growth (k a b : ℕ) : Prop := a ≤ b ∧ b ≤ (1+k)*a

private theorem Growth.fixed (k a : ℕ) : Growth k a a :=
  ⟨le_rfl, Nat.le_mul_of_pos_left _ (by omega)⟩

private theorem Growth.add {k a b c d : ℕ} (h : Growth k a b) (g : Growth k c d) :
    Growth k (a+c) (b+d) :=
  ⟨Nat.add_le_add h.1 g.1, by rw [Nat.mul_add]; exact Nat.add_le_add h.2 g.2⟩

private theorem Growth.left {k a b : ℕ} (h : Growth k a b) (n : ℕ) : Growth k (n*a) (n*b) :=
  ⟨Nat.mul_le_mul_left n h.1, by rw [Nat.mul_left_comm (1+k)]; exact Nat.mul_le_mul_left n h.2⟩

private theorem Growth.unit (k q : ℕ) : Growth k (1+q) (1+max k q) :=
  ⟨by omega, by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega⟩

private def Same {Y : Type} (k : ℕ) (a b : Episode Y) : Prop :=
  b.val = a.val ∧ (b.valid ↔ a.valid) ∧ b.extra = max k a.extra ∧ Growth k a.ticks b.ticks

/-- 追加料金の下限を k に上げたときの、同じ入力に対する全実行の比較。 -/
theorem reserve_change {F X Y : Type} [Field F] [DecidableEq F]
    (p : Flow F X Y) (x : X) (q k : ℕ) :
    let a := p.run q x
    let b := p.run (max k q) x
    b.val = a.val ∧ (b.valid ↔ a.valid) ∧ b.extra = max k a.extra ∧
      a.ticks ≤ b.ticks ∧ b.ticks ≤ (1+k)*a.ticks := by
  change Same k (p.run q x) (p.run (max k q) x)
  induction p generalizing q with
  | core p =>
    obtain ⟨y,u,r,h⟩ := Scope.metered_trace p x
    simp only [Same,run,h,true_and]
    exact (Growth.fixed k u).add ((Growth.unit k q).left r)
  | install s g =>
    obtain ⟨u,r,h⟩ := s.exact_bill x.2.2.1
    have a := Growth.unit k q
    have b := (Growth.fixed k u).add (a.left r)
    have c := (Growth.fixed k 2).add (((a.add (.fixed k 1)).add (.fixed k 2)).left x.2.2.1)
    simp only [Same,run,newTable,h,copyToll,true_and]
    exact ⟨max_assoc ..,(b.add c).add (.fixed k 4)⟩
  | inside g s p =>
    obtain ⟨v,r,j,h⟩ := Scope.metered_trace p (x.1,fun i => (g.run (fun _ => ()) (x.1,i)).1)
    obtain ⟨u,w,e⟩ := s.exact_bill x.2.1
    have a := (Growth.unit k q).left (1+x.2.2)
    rw [Nat.mul_comm (1+x.2.2),Nat.mul_comm (1+x.2.2)] at a
    simp only [Same,run,localTable,h,e,true_and]
    have b := (Growth.fixed k r).add (a.left j)
    have c := (Growth.fixed k u).add (a.left w)
    exact (b.add c).add (.fixed k 4)
  | seq p u ip iu =>
    obtain ⟨v,d,e,a⟩ := ip x q
    obtain ⟨w,l,f,b⟩ := iu (p.run q x).val (p.run q x).extra
    simp only [Same,run,v,e]
    exact ⟨w,and_congr d l,f,a.add b⟩
  | pair p u ip iu =>
    obtain ⟨v,d,e,a⟩ := ip x q
    obtain ⟨w,l,f,b⟩ := iu x (p.run q x).extra
    simp only [Same,run,v,e,w,true_and]
    exact ⟨and_congr d l,f,a.add b⟩
  | branch t p u it ip iu =>
    obtain ⟨v,d,e,a⟩ := it x q
    simp only [Same,run,v,e]
    split
    · obtain ⟨w,l,f,b⟩ := ip x (t.run q x).extra
      exact ⟨w,and_congr d l,f,(a.add (.fixed k 1)).add b⟩
    · obtain ⟨w,l,f,b⟩ := iu x (t.run q x).extra
      exact ⟨w,and_congr d l,f,(a.add (.fixed k 1)).add b⟩
  | loop p ip =>
    simp only [run]
    generalize x.1.2 = n
    induction n with
    | zero => exact ⟨rfl,Iff.rfl,rfl,.fixed k 1⟩
    | succ n ih =>
      obtain ⟨v,d,e,a⟩ := ih
      let y := steps p.run q x.1.1 x.2 n
      obtain ⟨w,l,f,b⟩ := ip ((x.1.1,n),y.val) y.extra
      simp only [Same,steps,v,e]
      exact ⟨w,and_congr d l,f,(a.add b).add (.fixed k 2)⟩

end NR53.Flow
