import NR15.Tier.ArSpeed
import NR15.Tier.ArSlice
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}


/-- A block is used on a level exactly when the two binary search
boundaries are different. -/
abbrev Query (F : Type) := (((ℕ × Replace.Packet F) × Mem Bool) × Postorder.Split.Table) × ℕ

theorem pay_pair (b : ι → Search F)
    (v : ∀ i, (b i).1.1.1.1 ≤ N₀ i) (r : ∀ i, (b i).1.1.1.2.1 ≤ N₀ i) :
    Paid F b (fun i =>
      (boundary (b i).1.1.1.1 (b i).1.1.1.2 (b i).1.2 (b i).1.1.2 (b i).2.1 (b i).2.2,
       boundary (b i).1.1.1.1 (b i).1.1.1.2 (b i).1.2 (b i).1.1.2 ((b i).2.1+1) (b i).2.2))
      (fun i => coin (N₀ i)) := by
  have t : Fixed F (fun x : Search F => (x.1,x.2.1+1,x.2.2)) := by wireStep
  have b₀ : Budget (fun i => coin (N₀ i)) := fun _ => coin_pos _
  exact (pay_boundary b v r).pair ((t.paid b b₀).seq (pay_boundary _ v r))

theorem pay_sources
    (v : ∀ i, n₀ i ≤ N₀ i) (r : ∀ i, (f i).1 ≤ N₀ i)
    (h : Budget S) (z : ∀ i, ((a i).1:ℝ) * coin (N₀ i) ≤ S i) :
    Paid F (fun i => ((((n₀ i,f i),g i),a i),q₀ i))
      (fun i => sources (n₀ i) (f i) (a i) (g i) (q₀ i)) S := by
  let A := fun i => ((((n₀ i,f i),g i),a i),q₀ i)
  let B := fun i => (a i).1
  let T := fun i => coin (N₀ i)
  let step := fun i => enumerate (Active (n₀ i) (f i) (a i) (g i) (q₀ i))
  have e : Budget T := fun _ => coin_pos _
  have p : Fixed F (fun _ : Query F => (0,fun _ : ℕ => (0:ℕ))) :=
    (Fixed.num 0).pair (Fixed.num 0).empty
  refine Paid.loop (a:=A) (n:=B) (s:=step) h e 1 (by simpa [B,T] using z)
    Paid.input.fst.snd.fst (p.paid A h) ?_
  let Y := fun j : Tick B => ((A j.1,j.2.val),step j.1 j.2.val)
  let w := fun j : Tick B => T j.1
  have b : Budget w := fun _ => coin_pos _
  have o := Paid.input (F:=F) (a:=Y) (T:=w)
  have f₁ := (o.fst.fst.fst.pair (o.fst.fst.snd.pair o.fst.snd)).seq
    (pay_pair _ (fun j => v j.1) (fun j => r j.1))
  have f₂ : Fixed F (fun x : ((ℕ × Ids) × ℕ × ℕ) =>
    if decide (x.2.1 < x.2.2) then pushId x.1.1 x.1.2 else x.1.2) := by wireStep
  exact ((o.fst.snd.pair o.snd).pair f₁).thenFixed f₂ b

theorem pay_layers (δ₀ : 0 ≤ δ)
    (z : ∀ i, Permit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (Q₀ i) (f i) (a i) (p i) (g i))
    (q₀ : ι → ℕ) :
    Paid F (fun i => ((((n₀ i,f i),g i),a i),q₀ i))
      (fun i => layers (n₀ i) (f i) (a i) (g i) (q₀ i))
      (fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let A := fun i => ((((n₀ i,f i),g i),a i),q₀ i)
  let B := fun i => sources (n₀ i) (f i) (a i) (g i) (q₀ i)
  let K := fun i => (B i).1
  let T := fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)
  let U := fun i => coin (N₀ i)
  let c := fun i j => record (n₀ i) (f i) (a i) (g i) (q₀ i) ((B i).2 j)
  have e : Budget T := fun i => (z i).budget δ₀
  have l : Budget U := fun _ => coin_pos _
  have w (i) := (z i).space
  have b : Paid F A B T :=
    pay_sources (fun i => (w i).cols) (fun i => (w i).length) e (fun i => (z i).rows δ₀)
  have k : Fixed F (fun _ : Query F × Ids => ((0:ℕ),(0:ℕ),(0:ℕ))) := by wireStep
  refine b.fst.pair ((Paid.input.pair b).seq
    (Paid.tabulate (n:=K) (f:=c) e l 1 ?_ Paid.input.snd.fst
      (k.paid (fun i => (A i,B i)) e) ?_))
  · intro i
    obtain ⟨t,μ,y⟩ := z i
    have g : K i ≤ (a i).1 := (y.layers_ok (q₀ i)).le
    rw [Nat.cast_one,one_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g)
      (zero_le_one.trans (coin_pos _))).trans ((z i).rows δ₀)
  let X := fun j : Tick K => ((A j.1,B j.1),j.2.val)
  let O := fun j : Tick K => U j.1
  have u : Budget O := fun _ => coin_pos _
  have o := Paid.input (F:=F) (a:=X) (T:=O)
  have k₀ : Fixed F (fun z : (Query F × Ids) × ℕ => z.1.2.2 z.2) := by wireStep
  have addr := k₀.paid X u
  have i := o.fst.fst
  have s := (i.fst.pair (i.snd.pair addr)).seq
    (pay_pair _ (fun j => (w j.1).cols) (fun j => (w j.1).length))
  have t : Fixed F (fun z : ℕ × ℕ × ℕ => (z.1,z.2.1,z.2.2-1)) := by wireStep
  exact (addr.pair s).thenFixed t u

end NR15.Hull

