import NR15.Root.MdSnowPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Half
open NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P

open NR15.Handoff
variable {e : Bool} {X : Grid F × Grid F}
  {R : ℕ → Matrix (Fin n) (Fin n) F} {V₀ : ℕ → Grid F × Grid F}


variable {o : Bool} {M : ℕ}

def Pane (o : Bool) (d n : ℕ) (K : Matrix (Fin n) (Fin n) F) (X : Grid F × Grid F) :=
  if o then Handoff.Table d n K X.1 else Handoff.Table n d K X.2

def singular (n d H : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (e : Bool)
    (U : Grid F × Grid F) :=
  let y := plan n κ m
  let w := times κ y
  (Spur.sweep n d n H κ y w e U.1,Spur.sweep n n d H κ y w e U.2)

theorem engine (h : Spur.Engine n d N H Q κ μ m) (e : Bool) (w₀ : Pane o d n K X) :
    Pane o d n (drive e (Shoal.charged κ μ) * K) (singular n d H κ m e X) := by
  cases o
  · exact h.sweep_ok h.labels (Profile.right h.rows) (e:=e) w₀
  exact h.sweep_ok h.labels (Profile.left h.rows) (e:=e) w₀

theorem drive_grid (w : Pane o d n K (V₀ 0))
    (f : ∀ t < l, ∀ K : Matrix (Fin n) (Fin n) F, Pane o d n K (V₀ t) →
      Pane o d n (drive e (R (Height.pos e l t)) * K) (V₀ (t+1))) :
    Pane o d n (drive e (series R l) * K) (V₀ l) := by
  cases e
  · suffices g : ∀ k ≤ l, Pane o d n ((series R k)⁻¹ * K) (V₀ k) from g l le_rfl
    intro k b₀
    induction k with
    | zero => simpa [series,Matrix.one_mul] using w
    | succ k ih =>
      rw [series_step,Matrix.mul_inv_rev,Matrix.mul_assoc]
      exact f k b₀ _ (ih (Nat.le_of_succ_le b₀))
  suffices g : ∀ k ≤ l, ∀ J : Matrix (Fin n) (Fin n) F, Pane o d n J (V₀ (l-k)) →
      Pane o d n (series R k * J) (V₀ l) from
    g l le_rfl K (by rwa [Nat.sub_self])
  intro k b₀
  induction k with
  | zero =>
    intro J u
    rw [show series R 0 = 1 from rfl,Matrix.one_mul]
    exact u
  | succ k ih =>
    intro J u
    have p := f (l-(k+1)) (by omega) J u
    rw [show Height.pos true l (l-(k+1)) = k from
      (by change l-(l-(k+1)+1) = k;omega),show l-(k+1)+1 = l-k by omega] at p
    rw [series_step,Matrix.mul_assoc]
    exact ih (Nat.le_of_succ_le b₀) _ p

def source (n d H : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) (e : Bool) (q : ℕ) :=
  singular n d H (bandPacket n κ D p₀ m q) m e

def advance (n d H : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) (e : Bool) (X : Grid F × Grid F) :=
  scan X (fun t => source n d H κ D p₀ m e (Height.pos e (logFactor n+1) t)) (logFactor n+1)

theorem given (h : Given n d N H Q κ D p₀ μ m) (e : Bool)
    (w : Pane o d n K X) :
    Pane o d n (drive e (Shoal.charged κ μ) * K)
      (advance n d H κ D p₀ m e X) := by
  rw [h.ordered_product]
  exact drive_grid (V₀:=scan X (fun t => source n d H κ D p₀ m e
    (Height.pos e (logFactor n+1) t))) w fun _ _ _ v =>
      engine ((h.layers_ok _).engine h) e v


open Perch

def firstPass (n d H M : ℕ) (κ : Replace.Packet F) (q : ℕ) (e : Bool) :=
  singular n d H (Perch.packet M κ q) (fun _ => true) e

def sweepAll (n d H M : ℕ) (κ : Replace.Packet F) (e : Bool) (X : Grid F × Grid F) :=
  scan X (fun t => firstPass n d H M κ (Height.pos e M t) e) M

theorem sent (v₀ : Perch.Tree n d N H M κ) (w : Pane o d n K X) :
    Pane o d n (drive e (Spur.series (Reel.step n κ) κ.1) * K)
      (sweepAll n d H M κ e X) := by
  rw [v₀.assembled]
  exact drive_grid (V₀:=scan X (fun t => firstPass n d H M κ (Height.pos e M t) e))
    w (fun _ _ _ a => engine (v₀.machine _) e a)

end NR15.Root.Half
end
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


theorem paid_singular (d : 0 < δ)
    (h : ∀ i, RoutePermit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (f i) (g i))
    (e : ι → Bool) (U : ι → Grid F × Grid F) :
    Paid F (fun i => ((((n₀ i,d₀ i),h₀ i),(f i,g i)),(e i,U i)))
      (fun i => Half.singular (n₀ i) (d₀ i) (h₀ i) (f i) (g i) (e i) (U i))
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
  have v := n.pair (b.pair ((w₀.pair n).pair (r.pair p.snd.fst)))
  have c := (v.pair p.snd.snd.snd).seq (pay_sweep d (fun i => (h i).right) e _)
  exact y.pair c

end NR15.Root.Scale
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Perch
open NR15.Spur NR15.Filtered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H M Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


variable {a₀ : ι → Replace.Packet F}
  {q₀ M₀ n₀ d₀ h₀ N₀ : ι → ℕ} {e : ι → Bool} {X : ι → Grid F × Grid F}

theorem pay_one_side (δ₀ : 0 < δ)
    (z : ∀ i, Admits (n₀ i) (d₀ i) (N₀ i) (h₀ i) (M₀ i) (a₀ i))
    (q₀ : ι → ℕ) (e : ι → Bool) (X : ι → Grid F × Grid F) :
    Paid F (fun i => (((n₀ i,d₀ i),h₀ i),((a₀ i,M₀ i,q₀ i),(e i,X i))))
      (fun i => Half.firstPass (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (q₀ i) (e i) (X i))
      (fun i => Spur.price δ (N₀ i) (h₀ i) (cap (h₀ i) (M₀ i) (a₀ i) (q₀ i))) := by
  let T := fun i => Spur.price δ (N₀ i) (h₀ i) (cap (h₀ i) (M₀ i) (a₀ i) (q₀ i))
  let A := fun i => (((n₀ i,d₀ i),h₀ i),((a₀ i,M₀ i,q₀ i),(e i,X i)))
  have q : Budget T := fun i => (z i).fund δ₀.le _
  have r := Paid.input (F:=F) (a:=A) (T:=T)
  have y := r.snd.fst.seq (pay_packet q (fun i => (z i).bound)
    (fun i => (z i).count δ₀.le _))
  let J := ((ℕ × ℕ) × ℕ) × ((Replace.Packet F × ℕ × ℕ) × Bool × Grid F × Grid F)
  have u : Fixed F (fun _ : J => (fun _ : ℕ => true)) := (Fixed.bit true).empty
  exact ((r.fst.pair (y.pair (u.paid A q))).pair r.snd.snd).seq
    (Scale.paid_singular δ₀ (fun i => (z i).plan (q₀ i)) e X)

theorem paid_one_side (δ₀ : 0 < δ)
    (z : ∀ i, Admits (n₀ i) (d₀ i) (N₀ i) (h₀ i) (M₀ i) (a₀ i))
    (e : ι → Bool) (X : ι → Grid F × Grid F) :
    Paid F (fun i => pack (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (e i) (X i))
      (fun i => Half.sweepAll (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (e i) (X i))
      (fun i => budget δ (N₀ i) (h₀ i) (M₀ i)) := by
  let A := fun i => pack (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (e i) (X i)
  let T := fun i => budget δ (N₀ i) (h₀ i) (M₀ i)
  let p := fun i t => Height.pos (e i) (M₀ i) t
  let U := fun i t => Spur.price δ (N₀ i) (h₀ i)
    (cap (h₀ i) (M₀ i) (a₀ i) (p i t))
  let s := fun i => scan (X i) fun t => Half.firstPass (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (p i t) (e i)
  have h : Budget T := fun i => (z i).large δ₀.le
  refine Paid.amortized (a:=A) (n:=M₀) (s:=s) (U:=U) h
    (fun i _ _ => (z i).fund δ₀.le _) 3 (fun i => by norm_cast; exact (z i).total δ (e i))
    Paid.input.snd.fst.snd Paid.input.snd.snd.snd ?_
  let B := fun i : Tick M₀ => ((A i.1,i.2.val),s i.1 i.2.val)
  let V := fun i : Tick M₀ => U i.1 i.2.val
  have q : Budget V := fun i => (z i.1).fund δ₀.le _
  have r := Paid.input (F:=F) (a:=B) (T:=V)
  have b := r.fst.fst
  have f := b.snd.fst
  have g := b.snd.snd.fst
  have w := pay_pos g f.snd r.fst.snd q
  exact (b.fst.pair ((f.fst.pair (f.snd.pair w)).pair (g.pair r.snd))).seq
    (pay_one_side (ι:=Tick M₀) δ₀ (fun i => z i.1) (fun i => p i.1 i.2.val)
      (fun i => e i.1) (fun i => s i.1 i.2.val))


end NR15.Root.Perch
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Allowance
open NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H M Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ M₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}



theorem pay_source (δ₀ : 0 < δ)
    (z : ∀ i, Permit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (f i) (a i) (p i) (g i))
    (e : ι → Bool) (q₀ : ι → ℕ) (U : ι → Grid F × Grid F) :
    Paid F (fun i => (pack (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i),q₀ i,e i,U i))
      (fun i => Half.source (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i) (e i) (q₀ i) (U i))
      (fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let X := fun i => (pack (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i),q₀ i,e i,U i)
  let T := fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)
  let L := fun i => layers (n₀ i) (f i) (a i) (g i) (q₀ i)
  let Y := fun i => ((n₀ i,f i),L i,p i)
  have u : Budget T := fun i => (z i).budget δ₀.le
  have t := Paid.input (F:=F) (a:=X) (T:=T)
  have k := t.fst.snd.fst
  have r := t.fst.fst.fst.fst.pair k.fst
  have l := (((r.pair t.fst.snd.snd).pair k.snd.fst).pair t.snd.fst).seq (pay_layers δ₀.le z q₀)
  have h : Paid F X Y T := r.pair (l.pair k.snd.snd)
  have w (i) := (z i).route (q₀ i)
  have c := h.seq (pay_compact Y u (fun i => by
    have g := Scale.widths (w i)
    exact box_le (Nat.mul_pos g.positive g.positive)
      (z i).pos g.tall g.cols (by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left ((base_nat le_rfl).trans (base_le _))
          (by positivity)).trans ((z i).ceiling δ₀.le))))
  exact ((t.fst.fst.pair (c.pair t.fst.snd.snd)).pair t.snd.snd).seq
    (Scale.paid_singular δ₀ w e U)

/-- A complete compressed forward or inverse product on the two thin
views, including the reduction to single-level pivot runs. -/
theorem paid_one_side (δ₀ : 0 < δ)
    (u : ∀ i, Permit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (f i) (a i) (p i) (g i))
    (e : ι → Bool) (X : ι → Grid F × Grid F) :
    Paid F (fun i => ((((n₀ i,d₀ i),h₀ i),((f i,a i,p i),g i)),(e i,X i)))
      (fun i => Half.advance (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i) (e i) (X i))
      (fun i => Hull.price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let T := fun i => Hull.price δ (N₀ i) (h₀ i) (Q₀ i)
  let W := fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)
  let l := fun i => logFactor (n₀ i)+1
  let c := fun i => pack (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i)
  let z₀ := fun i => (c i,e i,X i)
  let z := fun i => ((l i,c i,e i),X i)
  let r := fun i t => Height.pos (e i) (l i) t
  let state := fun i => scan (X i) fun t =>
    Half.source (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i) (e i) (r i t)
  have w : Budget W := fun i => (u i).budget δ₀.le
  have q : Budget T := fun i => (w i).trans ((u i).whole δ₀.le)
  have k := Paid.input (F:=F) (a:=z₀) (T:=T)
  have t := pay_limit k.fst.fst.fst.fst q (fun i =>
    (base_log (u i).space.cols).trans ((base_le _).trans
      (((u i).cost δ₀.le).trans ((u i).whole δ₀.le))))
  apply ((t.pair (k.fst.pair k.snd.fst)).pair k.snd.snd).seq
  refine Paid.loop (a:=z) (n:=l) (s:=state) q w 1 (fun i => ?_) Paid.input.fst.fst Paid.input.snd ?_
  · simpa only [Nat.cast_one,one_mul] using (u i).outer δ₀.le
  let A := fun i : Tick l => ((z i.1,i.2.val),state i.1 i.2.val)
  let V := fun i : Tick l => W i.1
  have u₁ : Budget V := fun i => w i.1
  have w₁ := Paid.input (F:=F) (a:=A) (T:=V)
  have v := w₁.fst.fst.fst.snd
  have m₁ := w₁.fst.fst.fst.fst
  have d := pay_pos v.snd m₁ w₁.fst.snd u₁
  exact (v.fst.pair (d.pair (v.snd.pair w₁.snd))).seq (pay_source (ι:=Tick l) δ₀
    (fun i => u i.1) (fun i => e i.1)
    (fun i => r i.1 i.2.val) (fun i => state i.1 i.2.val))



end NR15.Root.Allowance
