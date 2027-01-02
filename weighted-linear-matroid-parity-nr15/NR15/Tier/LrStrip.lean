import NR15.Tier.LrWorker
import NR15.Tier.LrArithmetic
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


theorem pay_pos (r : Paid F α m₀ S) (v : Paid F α k₀ S) (w₀ : Paid F α t₀ S)
    (h : Budget S) :
    Paid F α (fun i => Height.pos (m₀ i) (k₀ i) (t₀ i)) S := by
  have f : Fixed F (fun x : Bool × ℕ × ℕ => Height.pos x.1 x.2.1 x.2.2) := by wireStep
  exact (r.pair (v.pair w₀)).thenFixed f h

theorem Prepared.funds {n a b N H Q : ℕ} {y : Schedule} {k : Replace.Packet F}
    (s : Prepared n a b N H Q k y)
    (d₀ : 0 ≤ δ) : 1 ≤ adjust δ H (sheet N H Q) := by
  obtain ⟨i,_,_,_,h,_⟩ := s
  letI : NeZero n := i
  exact sheet_count h.wide h.positive d₀ _

theorem pay_execute (d : 0 < δ)
    (g : ∀ i, Prepared (n₀ i) (a₀ i) (b₀ i) (N₀ i) (h₀ i) (Q₀ i) (f i) (y i))
    (p : ∀ i, 0 < a₀ i) (m₀ : ι → Bool) (q₀ : ι → ℕ) (X : ι → Grid F) :
    Paid F (fun i => (wrap (f i) (y i) (times (f i) (y i)) (h₀ i) (a₀ i) (b₀ i) (m₀ i),
          q₀ i,X i))
      (fun i => execute (f i) (times (f i) (y i)) (y i) (h₀ i) (a₀ i) (b₀ i) (m₀ i)
          (q₀ i) (X i))
      (fun i => adjust δ (h₀ i) (sheet (N₀ i) (h₀ i) (Q₀ i))) := by
  let l := fun i => (f i).1
  let z := fun i => (wrap (f i) (y i) (times (f i) (y i)) (h₀ i) (a₀ i) (b₀ i) (m₀ i),
          q₀ i,X i)
  let u := fun i r => Height.pos (m₀ i) (l i) r
  let c := fun i r => adjust δ (h₀ i) (unitFee (n₀ i) (a₀ i) (b₀ i)
    (N₀ i) (h₀ i) (f i) (y i) (q₀ i) (u i r))
  let state := fun i => scan (X i) fun r => groupStep (f i) (times (f i) (y i))
    (selected (f i) (y i) (q₀ i) (u i r)) (h₀ i) (a₀ i) (b₀ i) (u i r) (m₀ i)
  have c₁ (i r) : 1 ≤ c i r := ((g i).charge (q:=q₀ i) (t:=u i r) d.le).1
  refine Paid.amortized (n:=l) (s:=state) (U:=c) (fun i => (g i).funds d.le)
    (fun i r _ => c₁ i r) 1 (fun i => by simpa only [Nat.cast_one,one_mul] using (g i).bill (q:=q₀ i) (m₀ i) δ)
    Paid.input.fst.fst.fst.fst.fst Paid.input.snd.snd ?_
  let V := fun i : Tick l => c i.1 i.2.val
  have b : Budget V := fun i => c₁ i.1 i.2.val
  let A := fun i : Tick l => ((z i.1,i.2.val),state i.1 i.2.val)
  have h := Paid.input (F:=F) (a:=A) (T:=V)
  have x := h.fst.fst.fst
  have r := x.fst.fst.fst
  have e := x.snd.snd.snd
  have y₀ := pay_pos e r.fst h.fst.snd b
  exact pay_task (ι:=Tick l) (n₀:=fun i => n₀ i.1) (N₀:=fun i => N₀ i.1) (Q₀:=fun i => Q₀ i.1)
    d b r x.fst.fst.snd h.fst.fst.snd.fst y₀ x.fst.snd x.snd.fst.fst x.snd.fst.snd
    x.snd.snd.fst e h.snd (fun i => g i.1) (fun i => p i.1) (fun _ => le_rfl)

end NR15.Spur

