import NR53.WideLabTicketCost
import NR53.WideLabPackBound

/-! Charge both boundary lists and the permutation that combines them. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Notice
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}
variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {z₂ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns
variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}
variable {g₁ g₂ : V} {h₁ : ℕ}
open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}
variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}
variable {v₀ v₁ : Extension F}
variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}
open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f₀ : Module.Dual F (Fin m → F)}
variable {w₁ d₁ t₁ : ℤ}
open Branched
variable {d₀ : Desk F} {a₁ : Agenda.Plan} {σ : Fin m → Bool}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Recover.Tagged F (Fin n) (Fin p₁)}
  {Γ : V → Spin.Structure (Fin m)} {δ₀ : V → Act F m}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {n₀ : Notice F}
variable {z₃ : X → Notice F} {y₃ : X → ℕ}

theorem paid_plan (a : ι → Raw) (h : Budget T)
    (c : ∀ i, ((a i).count+1:ℝ) ≤ T i) (l : ∀ i, Pack.fee (a i).upper ≤ T i)
    (w : ∀ i, Pack.fee (a i).lower ≤ T i) :
    Paid F a (fun i => (a i).plan) T := by
  have b (i) : ((a i).count:ℝ) ≤ T i := (le_add_of_nonneg_right zero_le_one).trans (c i)
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have p := x.snd.fst.fst.seq ((Pack.paid_boundary _).mono l)
  have u := x.snd.fst.snd.seq ((Pack.paid_boundary _).mono w)
  let z := Fixed.var (F:=F) (X:=Raw)
  let K := z.fst.fst.fst.fst.inc z.fst.fst.fst.snd
  have y := (K.paid a h).pair (x.fst.fst.snd.snd.pair (x.snd.fst.fst.fst.fst.pair (p.pair u)))
  let f := Fixed.var (F:=F) (X:=(ℕ × Mem ℕ × ℕ × Mem Bool × Mem Bool) × ℕ)
  let j := f.fst.snd.fst.get f.snd
  let g := f.fst.snd.snd.fst
  let r := (j.lt g).by_test (f.fst.snd.snd.snd.fst.get j)
    (f.fst.snd.snd.snd.snd.get (j.dec g))
  have q := y.seq (Fixed.left.payTab (Fixed.bit false) r _ h b)
  let f₁ := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  have y₁ := ((K.paid a h).pair q).seq (Fixed.left.enumerate (f₁.fst.snd.get f₁.snd) _ h b)
  refine y₁.seq (Pack.paid_final _ h ?_)
  intro i
  exact le_trans (add_le_add_left (Nat.cast_le.mpr (show (parts _ _).1 ≤ (a i).count by
    rw [parts_count]
    exact (card_filter_le ..).trans_eq (card_range _))) _) (c i)

/-! A counted scan of the actual exchange list for every merged record. -/
theorem paid_removed (a : ι → Notice F × ℕ)
    (u : Budget T) (b : ∀ i, ((a i).1.active.1:ℝ) ≤ T i) :
    Paid F a (fun i => (a i).1.removed (a i).2 (a i).1.prior) T := by
  let q := Fixed.var (F:=F) (X:=Notice F × ℕ)
  let w := Fixed.var (F:=F) (X:=((Notice F × ℕ) × ℕ) × ℤ)
  let f := w.fst.fst.fst
  let j := f.snd.fst.snd.snd.get w.fst.snd
  let d := f.fst.fst.fst
  let z := (Raw.fixed_bit d w.fst.fst.snd j).branch (f.snd.fst.fst.get (d.snd.snd.get j)) (.int 0)
  apply (q.fst.snd.fst.snd.fst.payScan (.int 0) (w.snd.plus z) a u b).congr
  intro i
  rw [removed,Fin.sum_univ_eq_sum_range ((a i).1.addend (a i).2 (a i).1.prior)]
  induction (a i).1.active.1 with
  | zero => simp [scan]
  | succ n ih => rw [scan,ih,sum_range_succ];rfl

def mass (a : Notice F) : ℝ := a.active.1 + 1
def tally (a : Notice F) : ℝ := ((a.raw.count:ℝ)+1)*a.mass

theorem mass_pos (a : Notice F) : 1 ≤ a.mass := by simp [mass]

theorem paid_item (a : ι → Notice F × ℕ) :
    Paid F a (fun i => (a i).1.make (a i).2 ((a i).1.removed (a i).2 (a i).1.prior))
      (fun i => (a i).1.mass) := by
  have b : Budget (fun i => (a i).1.mass) := fun _ => mass_pos _
  let w := Fixed.var (F:=F) (X:=(Notice F × ℕ) × ℤ)
  exact (Paid.input.pair (paid_removed a b (fun i => by simp [mass]))).seq
    ((fixed_make w.fst.fst w.fst.snd w.snd).paid _ b)

theorem paid_times (a : ι → Notice F) :
    Paid F a (fun i => (a i).times) (fun i => (a i).tally) := by
  have b : Budget (fun i => (a i).tally) :=
    fun i => one_le_mul_of_one_le_of_one_le (by simp) (mass_pos _)
  let w := Fixed.var (F:=F) (X:=Notice F)
  exact Paid.tabulate (n:=fun i => (a i).raw.count) (base:=fun _ => (0,0))
    (f:=fun i o => (a i).make o ((a i).removed o (a i).prior))
    (U:=fun i => (a i).mass) b (fun _ => mass_pos _) 1 (fun i => by
      rw [Nat.cast_one,one_mul,tally]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (zero_le_one.trans (mass_pos _)))
    ((fixed_count w).paid a b) (((Fixed.int 0).pair (.int 0)).paid a b) (paid_item _)

/-! Produce the merged script and the dispatch bit from the same physical notice. -/
structure Fits (q : Notice F) (b : ℝ) : Prop where
  times : q.tally ≤ b
  upper : Pack.fee q.raw.upper ≤ b
  lower : Pack.fee q.raw.lower ≤ b
  grid : Raw.gridTime q.raw q.raw.plan ≤ b

theorem paid (a : ι → Notice F) (h : Budget T) (q : ∀ i, Fits (a i) (T i)) :
    Paid F a (fun i => ((a i).script,(a i).choices)) T := by
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have c (i) : ((a i).raw.count+1:ℝ) ≤ T i :=
    le_trans (le_mul_of_one_le_right (by positivity) (mass_pos (a i))) (q i).times
  have w (i) : ((a i).raw.span:ℝ) ≤ T i := by
    refine le_trans ?_ (q i).grid
    rw [Raw.gridTime]
    refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans (Raw.row_pos _)) (by simp))
    rw [Raw.rowTime]
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (Raw.seek_pos _))
  have r := x.fst.fst.fst
  have g := r.pair (r.seq (paid_plan _ h c (fun i => (q i).upper) (fun i => (q i).lower)))
  have s := g.seq ((Raw.paid_sheet _).mono (fun i => (q i).grid))
  let v := Fixed.var (F:=F) (X:=Notice F × ℕ)
  let t := Fixed.var (F:=F) (X:=Notice F)
  have m := t.fst.fst.fst.fst.snd.payTab (.int 0) (fixed_initial v.fst v.snd) a h w
  have y := (fixed_count t).payTab (.bit false) (fixed_test v.fst v.snd) a h
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (c i))
  exact (s.pair (((paid_times a).mono (fun i => (q i).times)).pair m)).pair y

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Notice
