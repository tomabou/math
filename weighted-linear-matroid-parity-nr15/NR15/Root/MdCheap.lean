import NR15.Root.MdFrugal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Scale
open NR15.Spur
open NR53 NR53.Repair Matrix Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v N H M Q W : ℕ}
  {i j : Fin n} {Y : Type} {κ : Replace.Packet F} {m : Mem Bool} {μ : Fin n → Prop}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ} {α : ι → Y}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool} {y : ι → Schedule}
  {n₀ d₀ a₀ b₀ h₀ M₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {m₀ : ι → Bool}
  {w : ι → Mem ℤ} {X : ι → Grid F} {s : ι → Ids}


theorem pay_task (d : 0 < δ) (t : Budget S)
    (p : Paid F α f S) (r : Paid F α y S) (v : Paid F α q₀ S) (w₀ : Paid F α t₀ S)
    (l₀ : Paid F α (fun i => times (f i) (y i)) S)
    (h : Paid F α h₀ S) (a : Paid F α a₀ S) (b : Paid F α b₀ S)
    (e : Paid F α m₀ S) (x : Paid F α X S)
    (s : ∀ i, Prepared (n₀ i) (a₀ i) (b₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (f i) (y i))
    (j : ∀ i, 0 < a₀ i)
    (z : ∀ i, adjust δ (h₀ i) (unitFee (n₀ i) (a₀ i) (b₀ i) (N₀ i) (M₀ i)
          (f i) (y i) (q₀ i) (t₀ i)) ≤ S i) :
    Paid F α (fun i => runAt (task (f i) (y i) (times (f i) (y i))
      (h₀ i) (a₀ i) (b₀ i) (m₀ i) (q₀ i) (t₀ i) (X i))) S := by
  let c := fun i => task (f i) (y i) (times (f i) (y i)) (h₀ i)
    (a₀ i) (b₀ i) (m₀ i) (q₀ i) (t₀ i) (X i)
  let U := fun i => adjust δ (h₀ i) (unitFee (n₀ i) (a₀ i) (b₀ i) (N₀ i) (M₀ i) (f i) (y i) (q₀ i) (t₀ i))
  have l := fun i => (s i).charge (q:=q₀ i) (t:=t₀ i) d.le
  have cap : Budget U := fun i => (l i).1
  have Y := pay_members t p r v w₀ (fun i => (l i).2.trans (z i))
  have g : Paid F α c S :=
    (((p.pair l₀).pair Y).pair ((h.pair a).pair (b.pair w₀))).pair (e.pair x)
  exact g.seq ((pay_step (N₀:=N₀) (Q₀:=fun i => debt (n₀ i) (f i) (y i) (q₀ i) (t₀ i))
    d c cap (fun i => (s i).room d.le (j i))).mono z)

theorem pay_execute (d : 0 < δ)
    (g : ∀ i, Prepared (n₀ i) (a₀ i) (b₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (f i) (y i))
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
  let c := fun i r => adjust δ (h₀ i) (unitFee (n₀ i) (a₀ i) (b₀ i) (N₀ i) (M₀ i) (f i) (y i) (q₀ i) (u i r))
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
  exact pay_task (ι:=Tick l) (M₀:=fun i => M₀ i.1) (n₀:=fun i => n₀ i.1) (N₀:=fun i => N₀ i.1) (Q₀:=fun i => Q₀ i.1)
    d b r x.fst.fst.snd h.fst.fst.snd.fst y₀ x.fst.snd x.snd.fst.fst x.snd.fst.snd
    x.snd.snd.fst e h.snd (fun i => g i.1) (fun i => p i.1) (fun _ => le_rfl)

theorem pay_stages (d : 0 < δ)
    (g : ∀ i, Prepared (n₀ i) (a₀ i) (b₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (f i) (y i))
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

theorem pay_sweep (d : 0 < δ)
    (g : ∀ i, Prepared (n₀ i) (a₀ i) (b₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (f i) (y i))
    (m₀ : ι → Bool) (X : ι → Grid F) :
    Paid F (fun i => ((n₀ i,
        wrap (f i) (y i) (times (f i) (y i)) (h₀ i) (a₀ i) (b₀ i) (m₀ i)), X i))
      (fun i => sweep (n₀ i) (a₀ i) (b₀ i) (h₀ i) (f i) (y i) (times (f i) (y i)) (m₀ i) (X i))
      (fun i => price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let T := fun i => price δ (N₀ i) (h₀ i) (Q₀ i)
  let z := fun i => ((n₀ i,
    wrap (f i) (y i) (times (f i) (y i)) (h₀ i) (a₀ i) (b₀ i) (m₀ i)), X i)
  have p : Budget T := fun i => ((g i).budget d.le).budget
  have s : Fixed F (fun i : ℕ => decide (0 < i)) := by wireStep
  have e := Paid.input (F:=F) (a:=z) (T:=T)
  apply Paid.split (p:=fun i => decide (0 < a₀ i)) p
    (e.fst.snd.snd.fst.snd.thenFixed s p)
  · let A := {i : ι // decide (0 < a₀ i) = true}
    have w := pay_stages d (fun i : A => g i.val)
      (fun i => of_decide_eq_true i.property) (fun i => m₀ i.val) (fun i => X i.val)
    refine w.congr ?_
    intro i
    rw [sweep,ite_eq_left i.property]
  refine Paid.input.snd.congr ?_
  intro i
  rw [sweep,ite_eq_right i.property]


def RoutePermit (n d N H M Q : ℕ) (κ : Replace.Packet F) (m : Mem Bool) :=
  ∃ (_inst : NeZero n) (μ : Fin n → Prop), Plan n d N H M Q κ μ m
theorem widths (p : RoutePermit n d N H M Q κ m) : Widths n d N H κ := by
  obtain ⟨_,_,y⟩ := p
  obtain ⟨_,_,h⟩ := y.score
  exact h.toWidths

theorem RoutePermit.funding (p : RoutePermit n d N H M Q κ m) (s : 0 ≤ δ) :
    Funding δ n N H Q := by
  obtain ⟨i,_,y⟩ := p
  obtain ⟨_,_,h⟩ := y.score
  letI : NeZero n := i
  have v₀ := base_total_le s h.wide h.positive Q
  exact ⟨h.cols,(one_base _).trans v₀,sheet_count h.wide h.positive s Q,
    v₀,base_total s h.wide h.positive Q⟩

theorem RoutePermit.area (p : RoutePermit n d N H M Q κ m) (s : 0 ≤ δ) :
    Transmit.Area d n (price δ N H Q) := by
  have a := p.funding s
  have b := widths p
  refine ⟨(base_nat (b.rows.trans b.cols)).trans a.constant,
    (base_nat b.cols).trans a.constant,?_⟩
  have u : (d:ℝ) ≤ (H*H:ℝ) := by exact_mod_cast b.rank
  exact (mul_le_mul u (base_nat b.cols) (by positivity) (by positivity)).trans a.ceiling

theorem RoutePermit.count (p : RoutePermit n d N H M Q κ m) (s : 0 ≤ δ) :
    (κ.1:ℝ) * base N ≤ price δ N H Q := by
  have u : (κ.1:ℝ) ≤ (H*H:ℝ) := by exact_mod_cast (widths p).tall
  exact (mul_le_mul_of_nonneg_right u (zero_le_one.trans (one_base N))).trans (p.funding s).ceiling

theorem prepared (d : 0 ≤ δ)
    (h : ∀ i, RoutePermit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (f i) (g i)) :
    Paid F (fun i => ((n₀ i,f i),g i))
      (fun i => (plan (n₀ i) (f i) (g i),times (f i) (plan (n₀ i) (f i) (g i))))
      (fun i => price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let a := fun i => ((n₀ i,f i),g i)
  let T := fun i => price δ (N₀ i) (h₀ i) (Q₀ i)
  have q : Budget T := fun i => ((h i).funding d).budget
  have p : Budget (fun i => base (N₀ i)) := fun _ => one_base _
  have z := fun i => (h i).count d
  have v := fun i => base_nat (widths (h i)).count
  have b := pay_plan a q p z v (fun i => base_nat (widths (h i)).cols)
    (fun i => base_log (widths (h i)).cols)
  exact b.pair ((Paid.input.fst.snd.pair b).seq (pay_times _ q p z v))

theorem RoutePermit.left (p : RoutePermit n d N H M Q κ m) :
    Prepared n d n N H M Q κ (plan n κ m) := by
  obtain ⟨i,μ,y⟩ := p
  obtain ⟨W,e,h⟩ := y.score
  letI : NeZero n := i
  exact ⟨i,d,μ,m,W,y.enough,e,h,h.labels,Profile.left h.rows,y.black⟩

theorem RoutePermit.right (p : RoutePermit n d N H M Q κ m) :
    Prepared n n d N H M Q κ (plan n κ m) := by
  obtain ⟨i,μ,y⟩ := p
  obtain ⟨W,e,h⟩ := y.score
  letI : NeZero n := i
  exact ⟨i,d,μ,m,W,y.enough,e,h,h.labels,Profile.right h.rows,y.white⟩

theorem paid_engine (d : 0 < δ)
    (h : ∀ i, RoutePermit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (f i) (g i))
    (e : ι → Bool) (U : ι → Grid F × Grid F) :
    Paid F (fun i => ((((n₀ i,d₀ i),h₀ i),(f i,g i)),(e i,U i)))
      (fun i => response (n₀ i) (d₀ i) (h₀ i) (f i) (g i) (e i) (U i))
      (fun i => price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let T := fun i => price δ (N₀ i) (h₀ i) (Q₀ i)
  let A := fun i => ((((n₀ i,d₀ i),h₀ i),(f i,g i)),(e i,U i))
  have q : Budget T := fun i => ((h i).funding d.le).budget
  have s := fun i => (h i).area d.le
  have p := Paid.input (F:=F) (a:=A) (T:=T)
  have n := p.fst.fst.fst.fst
  have r := p.fst.fst.fst.snd
  have w₀ := p.fst.fst.snd
  have a := p.fst.snd
  have cv := ((n.pair a.fst).pair a.snd).seq (prepared d.le h)
  have b := (a.fst.pair cv.fst).pair cv.snd
  have l := n.pair (b.pair ((w₀.pair r).pair (n.pair p.snd.fst)))
  have y := (l.pair p.snd.snd.fst).seq (pay_sweep d (fun i => (h i).left) e _)
  have t₀ := Transmit.pay_mirror q n r y (fun i => (s i).swap)
  have v := n.pair (b.pair ((w₀.pair n).pair (r.pair p.snd.fst)))
  have c := (v.pair t₀).seq (pay_sweep d (fun i => (h i).right) e _)
  exact (Transmit.pay_mirror q r n c s).pair c


end NR15.Root.Scale
