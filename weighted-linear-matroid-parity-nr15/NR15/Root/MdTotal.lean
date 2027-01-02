import NR15.Root.MdStrip
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



namespace Cut
namespace Lens

abbrev Line := Ids × Mem ℤ
abbrev Value (F : Type) := (Lens F × Line) × ℕ × ℕ
abbrev Row (F : Type) := (Lens F × ℕ × Mem Line) × ℕ × ℕ

def allLines (z : Lens F) :=
  tab ((0,fun _ => 0),fun _ => 0) z.rows.1 (fun j => z.line (z.rows.2 j))

def compare (x : Row F) (j : ℕ) (u : ℤ) :=
  max u (x.1.1.cost (x.1.2.2 j) x.2.1 x.2.2)

def best (x : Row F) := scan 0 (compare x) x.1.2.1

def debit (z : Lens F) (i t : ℕ) :=
  best ((z,z.rows.1,z.allLines),i,t)

variable {z : Lens F} {t : ℕ}

theorem range_ok (x : Row F) (L : ℤ) (p : 0 ≤ L)
    (h : ∀ j < x.1.2.1, x.1.1.cost (x.1.2.2 j) x.2.1 x.2.2 ≤ L)
    (t : L ≠ 0 → ∃ j < x.1.2.1, x.1.1.cost (x.1.2.2 j) x.2.1 x.2.2 = L) :
    best x = L := by
  have q (m : ℕ) (l : m ≤ x.1.2.1) :
      scan 0 (compare x) m ≤ L ∧
      0 ≤ scan 0 (compare x) m ∧
      ∀ j < m, x.1.1.cost (x.1.2.2 j) x.2.1 x.2.2 ≤ scan 0 (compare x) m := by
    induction m with
    | zero => exact ⟨p,le_rfl,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
    | succ m a =>
      obtain ⟨b,c,d⟩ := a (Nat.le_of_succ_le l)
      rw [scan,compare]
      refine ⟨max_le b (h _ l),c.trans (le_max_left _ _),?_⟩
      intro j t
      rcases (Nat.le_of_lt_succ t).eq_or_lt with t|t
      · subst j; exact le_max_right _ _
      exact (d j t).trans (le_max_left _ _)
  obtain ⟨k,m,u⟩ := q _ le_rfl
  refine le_antisymm k ?_
  by_cases l : L = 0
  · exact l.symm ▸ m
  obtain ⟨j,b,c⟩ := t l
  exact c.symm.trans_le (u _ b)

theorem Organized.debit_eq (e : Organized n z) (a : Fin n) (w : t ≤ z.depth) :
    z.debit a.val t = z.loss a.val t := by
  apply range_ok _ _ (e.nonnegative a w)
  · intro j m
    change z.cost (z.allLines j) a.val t ≤ z.loss a.val t
    rw [allLines,tab_in _ _ m]
    have l := ((enumerate_spec z.bits z.width).valid _ m).1
    exact e.le_loss a ⟨_,l.trans_eq e.width⟩ w
  intro h
  obtain ⟨j,u,k⟩ := e.witness a w h
  refine ⟨j,u,?_⟩
  change z.cost (z.allLines j) a.val t = _
  rw [allLines,tab_in _ _ u]; exact k

variable {J : Type*} {Λ : J → ℝ}

theorem paid_line (a : J → Lens F × ℕ) (v : Budget Λ)
    (t : ∀ i, ((a i).1.depth:ℝ) ≤ Λ i) :
    Paid F a (fun i => (a i).1.line (a i).2) Λ := by
  let X := Lens F × ℕ
  have m : Fixed F (fun x : X => x.1.depth) := by circuit
  have f : Fixed F (fun x : X × ℕ => x.1.1.zone x.2 x.1.2) := by circuit
  have g : Fixed F (fun x : X => fun _ : ℕ => (0:ℤ)) := by circuit
  have h : Fixed F (fun x : (X × ℕ) × Mem ℤ =>
    store x.2 (x.1.2+1) (x.2 x.1.2 +
      if x.1.1.1.zone x.1.2 x.1.1.2 then x.1.1.1.length x.1.2 else 0)) := by circuit
  exact (m.enumerate f a v t).pair (m.payScan g h a v t)

theorem paid_cost (a : J → Value F) (v : Budget Λ)
    (t : ∀ i, (logFactor (a i).1.2.1.1:ℝ) ≤ Λ i) :
    Paid F a (fun i => (a i).1.1.cost (a i).1.2 (a i).2.1 (a i).2.2) Λ := by
  let m := fun x : Value F => x.1.2.1.1
  let b := fun (x : Value F) j => x.1.1.zone (x.1.2.1.2 j) x.2.1
  have g := Front.Archive.pay_cut (F:=F) (m:=m) (p:=b) a
    (by unfold m; circuit) (by unfold b; circuit)
  have s : Fixed F (fun x : Value F × ℕ => x.1.1.2.2 x.1.2.2 -
      x.1.1.2.2 (min x.1.2.2 (if x.2 < x.1.1.2.1.1 then x.1.1.2.1.2 x.2
        else x.1.1.1.depth))) := by
    simp only [min_def]
    circuit
  exact (Paid.input.pair (g.mono t)).thenFixed s v

theorem paid_allLines (a : J → Lens F) (y : ∀ i, (a i).money ≤ Λ i) :
    Paid F a (fun i => ((a i).rows.1,(a i).allLines)) Λ := by
  have h : Budget Λ := fun i => (a i).stretch_one.trans ((a i).money_high.trans (y i))
  have d : ∀ i, ((a i).width:ℝ) ≤ Λ i :=
    fun i => (a i).width_ok.trans ((a i).money_high.trans (y i))
  let X := Lens F × Ids
  have m : Fixed F (fun x : Lens F => x.width) := by circuit
  have k : Fixed F (fun x : Lens F × ℕ => x.1.bits x.2) := by circuit
  have p : Paid F a (fun i => (a i).rows) Λ := m.enumerate k a h d
  refine p.fst.pair ?_
  apply (Paid.input.pair p).seq
  let U := fun i => (a i).stretch
  have b : Budget U := fun i => (a i).stretch_one
  have g : Fixed F (fun x : X => (((0,fun _ => 0),fun _ => 0) : Line)) := by circuit
  refine Paid.tabulate h b 1 ?_ Paid.input.snd.fst (g.paid _ h) ?_
  · intro i
    rw [Nat.cast_one,one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (by have := b i; linarith)).trans (y i)
  have f : Fixed F (fun x : X × ℕ => (x.1.1,x.1.2.2 x.2)) := by circuit
  let q := fun i : NR53.Tick (fun j => (a j).rows.1) => ((a i.1,(a i.1).rows),i.2.val)
  have v := f.paid q (fun i => b i.1)
  exact v.seq (paid_line _ (fun i => b i.1) (fun i => (a i.1).depth_ok))

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



namespace Cut
namespace Lens

variable {J : Type*} {Λ : J → ℝ}
variable {z : Lens F} {m : Mem ℕ}

theorem paid_best (x : J → Row F) (u : J → ℝ) (b : Budget u) (e : Budget Λ)
    (p : ∀ i, ((x i).1.2.1:ℝ)*u i ≤ Λ i)
    (w : ∀ i j, j < (x i).1.2.1 → (logFactor (((x i).1.2.2 j).1.1):ℝ) ≤ u i) :
    Paid F x (fun i => best (x i)) Λ := by
  let n := fun i => (x i).1.2.1
  let s := fun i => scan 0 (compare (x i))
  have g : Fixed F (fun _ : Row F => (0:ℤ)) := by circuit
  refine Paid.loop (s:=s) e b 1 (by simpa using p)
    (n:=n) Paid.input.fst.snd.fst (g.paid x e) ?_
  let A := (Row F × ℕ) × ℤ
  let v := fun j : NR53.Tick n => ((x j.1,j.2.val),s j.1 j.2.val)
  let T := fun j : NR53.Tick n => u j.1
  have a : Budget T := fun j => b j.1
  have k : Paid F v v T := Paid.input
  have f : Fixed F (fun y : A => ((y.1.1.1.1,y.1.1.1.2.2 y.1.2),y.1.1.2)) := by circuit
  have z := (k.thenFixed f a).seq (paid_cost _ a (fun j => w j.1 _ j.2.isLt))
  have l : Fixed F (fun y : ℤ × ℤ => max y.1 y.2) := by
    simp only [max_def]
    circuit
  exact (k.snd.pair z).thenFixed l a

def edits (z : Lens F) (m : Mem ℕ) (t : ℕ) : Mem ℤ :=
  scan (fun _ => 0) (fun j l =>
    if j ≤ m (z.pivot j) then store l (z.pivot j) (l (z.pivot j)+z.length j)
    else l) t

theorem edits_ok (i t : ℕ) :
    z.edits m t i = z.bonus i (min t (m i+1)) := by
  induction t with
  | zero => simp [edits,scan,bonus]
  | succ j h =>
    change (if j ≤ m (z.pivot j) then
      store (z.edits m j) (z.pivot j) (z.edits m j (z.pivot j)+z.length j)
      else z.edits m j) i = _
    rcases le_or_gt j (m i) with k|k
    · rw [min_eq_left (by omega)] at h ⊢
      by_cases e : z.pivot j = i
      · simp only [e,if_pos k,store_same,h,bonus,sum_range_succ,↓reduceIte]
      split <;> simp [store,e,Ne.symm e,h,bonus,sum_range_succ]
    rw [min_eq_right (by omega)] at h ⊢
    by_cases e : z.pivot j = i
    · rw [e,if_neg (not_le_of_gt k),h]
    split <;> simp [store,Ne.symm e,h]

def ledger (z : Lens F) (m : Mem ℕ) :=
  tab (0:ℤ) z.width (fun i =>
    2*z.edits m z.depth i - z.debit i (min z.depth (m i+1)))

theorem Organized.ledger_ok (e : Organized n z) (a : Fin n) :
    z.ledger m a.val = z.inc a.val (min z.depth (m a.val+1)) := by
  have p := a.isLt.trans_eq e.width.symm
  rw [ledger,tab_in _ _ p]
  exact congrArg₂ (· - ·) (congrArg (2 * ·) (edits_ok a.val z.depth))
    (e.debit_eq _ (min_le_left _ _))

def toll (z : Lens F) := z.money * logFactor z.depth

theorem fee_one (z : Lens F) : 1 ≤ (logFactor z.depth:ℝ) :=
  by exact_mod_cast logFactor_pos _
theorem money_le_toll (z : Lens F) : z.money ≤ z.toll :=
  le_mul_of_one_le_right (zero_le_one.trans (z.stretch_one.trans z.money_high)) z.fee_one

theorem paid_edits (x : J → Lens F × Mem ℕ) (e : Budget Λ)
    (p : ∀ i, ((x i).1.depth:ℝ) ≤ Λ i) :
    Paid F x (fun i => (x i).1.edits (x i).2 (x i).1.depth) Λ := by
  let A := Lens F × Mem ℕ
  have l : Fixed F (fun y : A => y.1.depth) := by circuit
  have z : Fixed F (fun y : A => fun _ : ℕ => (0:ℤ)) := by circuit
  have s : Fixed F (fun y : (A × ℕ) × Mem ℤ =>
    if y.1.2 ≤ y.1.1.2 (y.1.1.1.pivot y.1.2) then
      store y.2 (y.1.1.1.pivot y.1.2) (y.2 (y.1.1.1.pivot y.1.2)+y.1.1.1.length y.1.2)
    else y.2) := by circuit
  exact l.payScan z s x e p

theorem paid_ledger (x : J → Lens F × Mem ℕ)
    (p : ∀ i, (x i).1.toll ≤ Λ i) :
    Paid F x (fun i => (x i).1.ledger (x i).2) Λ := by
  let y := fun i => (x i).1
  have t : ∀ i, (y i).money ≤ Λ i := fun i => (y i).money_le_toll.trans (p i)
  have e : Budget Λ := fun i => (y i).stretch_one.trans ((y i).money_high.trans (t i))
  have k : Paid F x x Λ := Paid.input
  have z := k.fst.seq (paid_allLines y t)
  have q := paid_edits (F:=F) x e (fun i =>
    (y i).depth_ok.trans ((y i).money_high.trans (t i)))
  let A := ((Lens F × Mem ℕ) × (ℕ × Mem Line) × Mem ℤ)
  let a : J → A := fun i =>
    (x i,((y i).rows.1,(y i).allLines),(y i).edits (x i).2 (y i).depth)
  have h : Paid F x a Λ := k.pair (z.pair q)
  apply h.seq
  let n := fun i => (y i).width
  let V := fun i => ((y i).rows.1:ℝ)+1
  let W := fun i => (logFactor (y i).depth:ℝ)
  let U := fun i => V i * W i
  have hv : Budget V := fun i => le_add_of_nonneg_left (by positivity)
  have hw : Budget W := fun i => (y i).fee_one
  have hu : Budget U := hv.mul hw
  have g : Fixed F (fun _ : A => (0:ℤ)) := by circuit
  refine Paid.tabulate (n:=n) e hu 1 ?_ Paid.input.fst.fst.fst.fst (g.paid a e) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    unfold U
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (y i).width_ok (hv.nonneg i)) (hw.nonneg i)).trans (p i)
  let l := fun j : NR53.Tick n => (a j.1,j.2.val)
  let c := fun j : NR53.Tick n => U j.1
  have m : Budget c := fun j => hu j.1
  have f : Paid F l l c := Paid.input
  have d : Fixed F (fun o : A × ℕ =>
    ((o.1.1.1,o.1.2.1),o.2,min o.1.1.1.depth (o.1.1.2 o.2+1))) := by
    simp only [min_def]
    circuit
  have v := (f.thenFixed d m).seq (paid_best _ (fun j => W j.1)
    (fun j => hw j.1) m (fun j => mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (hw.nonneg j.1)) (by
      intro j k t
      change (logFactor (((y j.1).allLines k).1.1):ℝ) ≤ logFactor (y j.1).depth
      rw [allLines,tab_in _ _ t]
      exact Nat.cast_le.mpr (logFactor_mono (rank_le _ _))))
  have r : Fixed F (fun o : (A × ℕ) × ℤ => 2 * o.1.1.2.2 o.1.2 - o.2) := by
    simp only [two_mul]; circuit
  exact (f.pair v).thenFixed r m

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
