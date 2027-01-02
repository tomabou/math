import NR15.Tier.MbLine
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Transmit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset NR15.Log NR15.Ruler NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m l b r d : ℕ} [NeZero n]
  {i j : Fin n} {x y : Fin n → F} {f g : Mem F}
  {A B G K D V₁ V₂ : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {z : Ledger F} {op : Sparse.Diagonal F} {X Y : Grid F}

variable {P : Type} {a : ι → P} {u v : ι → Grid F}
  {p q : ι → Log.Book F} {y : ι → Ledger F} {o : ι → Sparse.Diagonal F}
  {r₀ d₀ b₀ c₀ k₀ : ι → ℕ} {j₀ : ι → Grid F × Grid F}


structure Area (m d : ℕ) (t : ℝ) : Prop where
  m₀ : (m:ℝ) ≤ t
  d₀ : (d:ℝ) ≤ t
  pair : (m:ℝ) * d ≤ t

theorem Area.swap {t : ℝ} (h : Area m d t) : Area d m t :=
  ⟨h.d₀,h.m₀,(mul_comm ..).trans_le h.pair⟩

theorem pay_sway (t : Budget T) (pm : Paid F a r₀ T) (pd : Paid F a d₀ T)
    (po : Paid F a o T) (px : Paid F a u T) (c : ∀ i, Area (r₀ i) (d₀ i) (T i)) :
    Paid F a (fun i => sway (r₀ i) (d₀ i) (o i) (u i)) T := by
  let S := (ℕ × ℕ) × Sparse.Diagonal F × Grid F
  let f := fun y : (S × ℕ) × ℕ =>
    let x := y.1.1
    let k := y.1.2
    let i := y.2
    (x.2.1 i).2.1 * x.2.2 k i + (x.2.1 i).2.2 *
      (if (x.2.1 i).1 < x.1.2 then x.2.2 k (x.2.1 i).1 else 0)
  have e : Fixed F f := by unfold f;wireStep
  have w := Fixed.var (X:=S) (F:=F)
  exact ((pm.pair pd).pair (po.pair px)).seq
    (w.fst.fst.payRect w.fst.snd e _ t (fun i => ⟨(c i).m₀,(c i).d₀,(c i).pair⟩))

theorem pay_pass (t : Budget T) (pm : Paid F a r₀ T) (pd : Paid F a d₀ T)
    (po : Paid F a o T) (pp : Paid F a p T) (pq : Paid F a q T) (px : Paid F a u T)
    (c : ∀ i, Area (r₀ i) (d₀ i) (T i))
    (h : ∀ i, (p i).1 ≤ b₀ i * k₀ i ∧ (q i).1 ≤ b₀ i * k₀ i)
    (b : ∀ i, (r₀ i:ℝ) * (b₀ i * (k₀ i:ℝ) + 1) ≤ T i) :
    Paid F a (fun i => pass (r₀ i) (d₀ i) (o i) (p i) (q i) (u i)) T := by
  have s := Fixed.paid (Fixed.bit (F:=F) true) a t
  have l := undo_paid pm s pp px t (fun i => (h i).1) b
  have g := pay_sway t pm pd po l c
  exact act_paid pm s pq g t (fun i => (h i).2) b

end NR15.Transmit
