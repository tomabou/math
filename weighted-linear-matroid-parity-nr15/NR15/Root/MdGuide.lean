import NR15.Root.MdHorizon
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Match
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
  {n₀ h₀ M₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}



variable {b₀ : ι → Mem Bool} {m₀ : Mem Bool}
local notation "φ" => convert n (index n m₀) κ

theorem Valid.route (v : Valid n N H M Q m₀ κ D p₀ m) (q : ℕ) :
    Scale.RoutePermit n (Compact.count (index n m₀).1) N H M Q
      (convert n (index n m₀) (bandPacket n κ D p₀ m q)) (marks n (index n m₀) m) := by
  obtain ⟨s,μ,h⟩ := v
  have w := h.permit.route q
  rw [h.band_eq] at w
  exact w

def package (n : ℕ) (p : Index) (H : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) := (((n,p),H),((κ,D,p₀),m),marks n p m)

def perform (n : ℕ) (p : Index) (H : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) (e : Bool) (q : ℕ) :=
  Hull.act n (Compact.count p.1) H (convert n p κ) D (addresses n p p₀) (marks n p m) e q

theorem pay_layers (δ₀ : 0 ≤ δ)
    (z : ∀ i, Valid (n₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (b₀ i) (f i) (a i) (p i) (g i))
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
  have e : Budget T := fun i => (z i).permit.budget δ₀
  have l : Budget U := fun _ => coin_pos _
  have w (i) := (z i).permit.space
  have b : Paid F A B T :=
    pay_sources (fun i => (w i).cols) (fun i => (w i).length) e (fun i => (z i).permit.rows δ₀)
  have k : Fixed F (fun _ : Query F × Ids => ((0:ℕ),(0:ℕ),(0:ℕ))) := by wireStep
  refine b.fst.pair ((Paid.input.pair b).seq
    (Paid.tabulate (n:=K) (f:=c) e l 1 ?_ Paid.input.snd.fst
      (k.paid (fun i => (A i,B i)) e) ?_))
  · intro i
    have g : K i ≤ (a i).1 := (Compact.built _ _).bound
    rw [Nat.cast_one,one_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g)
      (zero_le_one.trans (coin_pos _))).trans ((z i).permit.rows δ₀)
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
    (z : ∀ i, Valid (n₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (b₀ i) (f i) (a i) (p i) (g i))
    (e : ι → Bool) (q₀ : ι → ℕ) (U : ι → Grid F × Grid F) :
    Paid F (fun i => (package (n₀ i) (index (n₀ i) (b₀ i)) (h₀ i) (f i) (a i) (p i) (g i),q₀ i,e i,U i))
      (fun i => perform (n₀ i) (index (n₀ i) (b₀ i)) (h₀ i) (f i) (a i) (p i) (g i) (e i) (q₀ i) (U i))
      (fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let X := fun i => (package (n₀ i) (index (n₀ i) (b₀ i)) (h₀ i) (f i) (a i) (p i) (g i),q₀ i,e i,U i)
  let T := fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)
  let L := fun i => layers (n₀ i) (f i) (a i) (g i) (q₀ i)
  let Y := fun i => ((n₀ i,f i),L i,p i)
  have u : Budget T := fun i => (z i).permit.budget δ₀.le
  have t := Paid.input (F:=F) (a:=X) (T:=T)
  have k := t.fst.snd.fst.fst
  have r := t.fst.fst.fst.fst.pair k.fst
  have l := (((r.pair t.fst.snd.fst.snd).pair k.snd.fst).pair t.snd.fst).seq (pay_layers δ₀.le z q₀)
  have h : Paid F X Y T := r.pair (l.pair k.snd.snd)
  have w (i) := (z i).route (q₀ i)
  have box (i) : Room (n₀ i) (L i).1 (T i) := by
    have g := Scale.widths (w i)
    have l : (L i).1 ≤ h₀ i*h₀ i := g.tall
    have b := box_le (u:=T i) (Nat.mul_pos g.positive g.positive)
      (z i).permit.pos l g.cols (by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left ((base_nat le_rfl).trans (base_le _))
          (by positivity)).trans ((z i).permit.ceiling δ₀.le))
    exact ⟨b.2.1,b.1,b.2.2⟩
  have c := h.seq (pay_compact Y u (fun i => ⟨(box i).2.1,(box i).1,(box i).2.2⟩))
  have g := t.fst.fst.fst
  have b := (g.fst.pair (g.snd.pair c)).seq
    (pay_convert _ u (fun i => by
      obtain ⟨s,_⟩ := z i
      exact NeZero.pos (n₀ i)) box)
  have H := (g.fst.pair g.snd.fst.fst.fst.fst).pair t.fst.fst.snd
  apply Paid.congr (((H.pair (b.pair t.fst.snd.snd)).pair t.snd.snd).seq
    (Scale.paid_engine δ₀ w e U))
  intro i
  obtain ⟨s,_,h⟩ := z i
  unfold perform Hull.act
  rw [h.band_eq]

/-- A complete compressed forward or inverse product on the two thin
views, including the reduction to single-level pivot runs. -/
theorem paid (δ₀ : 0 < δ)
    (u : ∀ i, Valid (n₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (b₀ i) (f i) (a i) (p i) (g i))
    (e : ι → Bool) (X : ι → Grid F × Grid F) :
    Paid F (fun i => (package (n₀ i) (index (n₀ i) (b₀ i)) (h₀ i) (f i) (a i) (p i) (g i),e i,X i))
      (fun i => Hull.response (n₀ i) (Compact.count (index (n₀ i) (b₀ i)).1) (h₀ i)
        (convert (n₀ i) (index (n₀ i) (b₀ i)) (f i)) (a i)
        (addresses (n₀ i) (index (n₀ i) (b₀ i)) (p i))
        (marks (n₀ i) (index (n₀ i) (b₀ i)) (g i)) (e i) (X i))
      (fun i => Hull.price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let T := fun i => Hull.price δ (N₀ i) (h₀ i) (Q₀ i)
  let W := fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)
  let l := fun i => logFactor (n₀ i)+1
  let c := fun i => package (n₀ i) (index (n₀ i) (b₀ i)) (h₀ i) (f i) (a i) (p i) (g i)
  let z₀ := fun i => (c i,e i,X i)
  let z := fun i => ((l i,c i,e i),X i)
  let r := fun i t => Height.pos (e i) (l i) t
  let state := fun i => scan (X i) fun t =>
    perform (n₀ i) (index (n₀ i) (b₀ i)) (h₀ i) (f i) (a i) (p i) (g i) (e i) (r i t)
  have w : Budget W := fun i => (u i).permit.budget δ₀.le
  have q : Budget T := fun i => (w i).trans ((u i).permit.whole δ₀.le)
  have k := Paid.input (F:=F) (a:=z₀) (T:=T)
  have t := pay_limit k.fst.fst.fst.fst q (fun i =>
    (base_log (u i).permit.space.cols).trans ((base_le _).trans
      (((u i).permit.cost δ₀.le).trans ((u i).permit.whole δ₀.le))))
  apply ((t.pair (k.fst.pair k.snd.fst)).pair k.snd.snd).seq
  refine Paid.loop (a:=z) (n:=l) (s:=state) q w 1 (fun i => ?_) Paid.input.fst.fst Paid.input.snd ?_
  · simpa only [Nat.cast_one,one_mul] using (u i).permit.outer δ₀.le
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



end NR15.Root.Match
