import NR15.Tier.LrPrep
import NR15.Tier.LrStrip
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair Matrix Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v N H Q : ℕ}
  {i j : Fin n} {Y : Type} {κ : Replace.Packet F} {m : Mem Bool} {μ : Fin n → Prop}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ} {α : ι → Y}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool} {y : ι → Schedule}
  {n₀ d₀ a₀ b₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {m₀ : ι → Bool}
  {w : ι → Mem ℤ} {X : ι → Grid F} {s : ι → Ids}


theorem Prepared.budget {n a b N H Q : ℕ} {y : Schedule} {k : Replace.Packet F}
    (s : Prepared n a b N H Q k y) (d : 0 ≤ δ) : Funding δ n N H Q := by
  obtain ⟨i,d₁,μ,m,h,_⟩ := s
  exact RoutePermit.funding (κ:=k) (m:=m) (d:=d₁) ⟨i,μ,h⟩ d

theorem pay_limit (p : Paid F α n₀ S) (q : Budget S)
    (l : ∀ i, (logFactor (n₀ i):ℝ) ≤ S i) :
    Paid F α (fun i => logFactor (n₀ i)+1) S := by
  have f : Fixed F (fun n : ℕ => (n:ℤ)) := by wireStep
  have g : Fixed F (fun n : ℕ => n + 1) := by wireStep
  exact ((p.thenFixed f q).seq (paid_log F n₀ q l)).thenFixed g q

theorem pay_stages (d : 0 < δ)
    (g : ∀ i, Prepared (n₀ i) (a₀ i) (b₀ i) (N₀ i) (h₀ i) (Q₀ i) (f i) (y i))
    (p : ∀ i, 0 < a₀ i) (m₀ : ι → Bool) (X : ι → Grid F) :
    Paid F (fun i => ((n₀ i,
        wrap (f i) (y i) (times (f i) (y i)) (h₀ i) (a₀ i) (b₀ i) (m₀ i)), X i))
      (fun i => repeatMotion (m₀ i) (logFactor (n₀ i)+1)
        (execute (f i) (times (f i) (y i)) (y i) (h₀ i) (a₀ i) (b₀ i) (m₀ i)) (X i))
      (fun i => price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let T := fun i => price δ (N₀ i) (h₀ i) (Q₀ i)
  let U := fun i => adjust δ (h₀ i) (sheet (N₀ i) (h₀ i) (Q₀ i))
  let l := fun i => logFactor (n₀ i)+1
  let c := fun i => (n₀ i,wrap (f i) (y i) (times (f i) (y i))
    (h₀ i) (a₀ i) (b₀ i) (m₀ i))
  let z₀ := fun i => (c i,X i)
  let z := fun i => ((l i,(c i).2),X i)
  let r := fun i t => Height.pos (m₀ i) (l i) t
  let state := fun i => scan (X i) fun t =>
    execute (f i) (times (f i) (y i)) (y i) (h₀ i) (a₀ i) (b₀ i) (m₀ i) (r i t)
  have w := fun i => (g i).budget d.le
  have q : Budget T := fun i => (w i).budget
  have u : Budget U := fun i => (w i).strip
  have k := Paid.input (F:=F) (a:=z₀) (T:=T)
  have t := pay_limit k.fst.fst q (fun i => (base_log (w i).bound).trans (w i).constant)
  apply ((t.pair k.fst.snd).pair k.snd).seq
  refine Paid.loop (a:=z) (n:=l) (s:=state) q u 1 (fun i => ?_) Paid.input.fst.fst Paid.input.snd ?_
  · simpa only [Nat.cast_one,one_mul] using outer_budget (w i).bound δ (h₀ i) (Q₀ i)
  let A := fun i : Tick l => ((z i.1,i.2.val),state i.1 i.2.val)
  let V := fun i : Tick l => U i.1
  have u₁ : Budget V := fun i => u i.1
  have w₁ := Paid.input (F:=F) (a:=A) (T:=V)
  have v := w₁.fst.fst.fst.snd
  have m₁ := w₁.fst.fst.fst.fst
  have e := pay_pos v.snd.snd.snd m₁ w₁.fst.snd u₁
  exact (v.pair (e.pair w₁.snd)).seq (pay_execute (ι:=Tick l) d
    (fun i => g i.1) (fun i => p i.1) (fun i => m₀ i.1)
    (fun i => r i.1 i.2.val) (fun i => state i.1 i.2.val))

end NR15.Spur

