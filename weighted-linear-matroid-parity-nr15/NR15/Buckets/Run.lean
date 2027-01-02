import NR15.Buckets.Bill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Buckets

open NR53 NR15.Run NR15.WP NR15.Gate Finset
variable {F : Type} [Field F] [DecidableEq F] {X Y Z : Type} {I : Type*}
  {S : Finset ℕ} {i j k l n m q w b t u a d r v : ℕ} {g f p h : Mem ℕ}
  {δ τ C : ℝ} {e : Mem Bool} {β : Bool}
variable {x : Box} {α : Mem (ℕ × ℕ)}
open Root.Bands (count count_pos)
variable {kr : Batch.Kernel F X} {dr : Batch.Driver X} {sl : Span} {J : ListId}
  {η θ ρ W : ℝ} {dims : Batch.Dims}
variable {v₀ : Recipe X}

abbrev Sheet (X : Type) := (Batch.Driver X × Mem ℕ) × (ℕ × ℕ) × Data
def send (z : Sheet X) : Recipe X := (z.1,z.2.1,order z.2.2)

def cells (z : Sheet X) : ℕ :=
  z.2.1.2 * amount z.2.2.2 z.2.2.1 + many (send z) * z.2.1.2 * Batch.colTile z.1.1.1

def service (kr : Batch.Kernel F X) (δ : ℝ) (d : ℕ) : Row (Sheet X) (Table F) :=
  fun v y T => (amount v.2.2.2 v.2.2.1 + v.2.2.1 : ℕ) + (1:ℝ) ≤ T ∧ runs kr δ d (send v) y T

theorem bill_service (kr : Batch.Kernel F X) (s : 0 < δ) (d : ℕ) :
    Bill F (service kr δ d) := by
  apply Bill.uniform
  intro I a y T r
  have v := Paid.mono (Paid.pull (quick_order (F:=F)) (fun i => (a i).2.2)) (fun i => (r i).1)
  have z := Paid.input (F:=F) (a:=a) (T:=T)
  exact (z.fst.pair (z.snd.fst.pair (z.snd.snd.seq v))).seq ((bill_runs kr s d).paid (fun i => (r i).2))

variable {z : Sheet X}

theorem total (t₀ : 1 ≤ τ) :
    ∑ i ∈ range (many (send z)),
      2 * (z.2.1.2:ℝ) * (((send z).2.2 i).1 + (Batch.colTile z.1.1.1:ℝ)) * τ ≤
      2*(cells z:ℝ)*τ := by
  rw [← sum_mul,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
  let j := many (send z)
  have g : ∑ i ∈ range j, ((((send z).2.2 i).1):ℝ) ≤ amount z.2.2.2 z.2.2.1 :=
    by exact_mod_cast (pop_spread (α:=z.2.2.2) (n:=z.2.2.1) (m:=j))
  have a := zero_le_one.trans t₀
  apply mul_le_mul_of_nonneg_right _ a
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left g _) (by positivity)) ?_
  rw [cells];push_cast;ring_nf;exact le_rfl

theorem realized (kr : Batch.Kernel F X) (y : price δ d z.1.1.1 τ)
    (u : Batch.rowTile z.1.1.1 ≤ z.2.1.2) (p : 1 ≤ τ)
    (a₀ : (z.2.2.1:ℝ)+1+2*(cells z:ℝ)*τ ≤ C) :
    service kr δ d z (run kr (send z)) C := by
  have t₀ : 0 ≤ τ := zero_le_one.trans p
  have b₀ : 0 ≤ 2*(cells z:ℝ)*τ := by positivity
  refine ⟨?_,by linarith,rfl,_,fun _ _ => price.accept (v₀:=send z) y u p _,
    (total p).trans (by linarith)⟩
  have r : 0 < z.2.1.2 := by obtain ⟨_,_,_,_,v,_⟩ := y; exact v.row.trans_le u
  have h₀ : (amount z.2.2.2 z.2.2.1:ℝ) ≤ cells z := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ r).trans (Nat.le_add_right _ _)
  push_cast;nlinarith

theorem read (kr : Batch.Kernel F X) (z : Sheet X) (u : 0 < z.2.1.2)
    (l : k < z.2.1.1) (m : j < z.2.2.1)
    (a₀ : (z.2.2.2 j).1 ≤ k/z.2.1.2)
    (b₀ : k/z.2.1.2 < (z.2.2.2 j).1 + (z.2.2.2 j).2) :
    vec (run kr (send z) (k/z.2.1.2) j) (z.1.2 k) = kr.raw z.1.1 j (z.1.2 k) :=
  run_eq u l (spread_has m a₀ b₀)


end NR15.Buckets
