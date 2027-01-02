import NR15.Root.MdTaper
import NR15.Tier.ArPaid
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



def Permit (n d N H M Q : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p : Mem ℕ) (m : Mem Bool) : Prop :=
  ∃ (_ : NeZero n) (μ : Fin n → Prop) (W : ℕ),
    Hull.Given n d N H W κ D p μ m ∧
    0 < M ∧ M ≤ H ∧ HeightBound κ D μ M ∧
    M*W ≤ H*Q

theorem Permit.route (v : Permit n d N H M Q κ D p₀ m) (q : ℕ) :
    Scale.RoutePermit n d N H M Q (bandPacket n κ D p₀ m q) m := by
  obtain ⟨z,μ,W,r,p,g,d₁,t⟩ := v
  exact ⟨z,μ,Layered.track (r.layers_ok q) r p g d₁ t⟩
namespace Permit
variable (r : Permit n d N H M Q κ D p₀ m)
include r

theorem space : Space n d N H κ D := by
  obtain ⟨_,_,_,v,_⟩ := r
  exact v.toSpace

theorem pos : 0 < N := by
  obtain ⟨i,_,_,v,_⟩ := r
  exact (NeZero.pos n).trans_le v.cols

theorem ceiling (δ₀ : 0 ≤ δ) :
    (H*H:ℝ) * coin N ≤ Spur.price δ N H Q := by
  have p := r.pos
  have f : H*H*(logFactor N*(N+1)) ≤ amount N H Q := by
    have g : H*H*(N+1) ≤ 100000*N*(H*H+H*Q) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
    rw [Nat.mul_comm (logFactor N),← Nat.mul_assoc,amount]
    exact Nat.mul_le_mul g ((Nat.le_succ _).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  apply le_trans _ (grow δ₀ r.space.positive _)
  simpa only [coin,base,Nat.cast_mul,Nat.cast_add_one] using (Nat.cast_le (α:=ℝ)).mpr f

theorem cost (δ₀ : 0 ≤ δ) : coin N ≤ Spur.price δ N H Q := by
  have e : 1 ≤ (H*H:ℝ) := by exact_mod_cast (show 1 ≤ H*H from Nat.mul_pos r.space.positive r.space.positive)
  exact (le_mul_of_one_le_left (zero_le_one.trans (coin_pos _)) e).trans (r.ceiling δ₀)

theorem budget (δ₀ : 0 ≤ δ) : 1 ≤ Spur.price δ N H Q :=
  (coin_pos _).trans (r.cost δ₀)

theorem whole (δ₀ : 0 ≤ δ) : Spur.price δ N H Q ≤ Hull.price δ N H Q :=
  le_mul_of_one_le_left (zero_le_one.trans (r.budget δ₀)) (Nat.one_le_cast.mpr (Nat.succ_pos _))

theorem rows (δ₀ : 0 ≤ δ) : (D.1:ℝ)*coin N ≤ Spur.price δ N H Q :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast r.space.tall : (D.1:ℝ) ≤ H*H)
    (zero_le_one.trans (coin_pos _))).trans (r.ceiling δ₀)

theorem outer (δ₀ : 0 ≤ δ) :
    ((logFactor n+1:ℕ):ℝ)*Spur.price δ N H Q ≤ Hull.price δ N H Q :=
  mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.add_le_add_right (logFactor_mono r.space.cols) _))
    (zero_le_one.trans (r.budget δ₀))

end Permit

theorem pay_layers (δ₀ : 0 ≤ δ)
    (z : ∀ i, Permit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (f i) (a i) (p i) (g i))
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
    obtain ⟨t,μ,_,y,_⟩ := z i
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

theorem pay_band (δ₀ : 0 < δ)
    (z : ∀ i, Permit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (f i) (a i) (p i) (g i))
    (e : ι → Bool) (q₀ : ι → ℕ) (U : ι → Grid F × Grid F) :
    Paid F (fun i => (pack (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i),q₀ i,e i,U i))
      (fun i => act (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i) (e i) (q₀ i) (U i))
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
    (Scale.paid_engine δ₀ w e U)

/-- A complete compressed forward or inverse product on the two thin
views, including the reduction to single-level pivot runs. -/
theorem paid (δ₀ : 0 < δ)
    (u : ∀ i, Permit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (f i) (a i) (p i) (g i))
    (e : ι → Bool) (X : ι → Grid F × Grid F) :
    Paid F (fun i => ((((n₀ i,d₀ i),h₀ i),((f i,a i,p i),g i)),(e i,X i)))
      (fun i => Hull.response (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i) (e i) (X i))
      (fun i => Hull.price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let T := fun i => Hull.price δ (N₀ i) (h₀ i) (Q₀ i)
  let W := fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)
  let l := fun i => logFactor (n₀ i)+1
  let c := fun i => pack (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i)
  let z₀ := fun i => (c i,e i,X i)
  let z := fun i => ((l i,c i,e i),X i)
  let r := fun i t => Height.pos (e i) (l i) t
  let state := fun i => scan (X i) fun t =>
    act (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i) (e i) (r i t)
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
  exact (v.fst.pair (d.pair (v.snd.pair w₁.snd))).seq (pay_band (ι:=Tick l) δ₀
    (fun i => u i.1) (fun i => e i.1)
    (fun i => r i.1 i.2.val) (fun i => state i.1 i.2.val))


end NR15.Root.Allowance
